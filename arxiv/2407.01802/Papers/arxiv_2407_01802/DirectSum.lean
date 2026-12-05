module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Iyer, Anup Rao, "An XOR Lemma for
   Deterministic Communication Complexity", arXiv:2407.01802, https://arxiv.org/abs/2407.01802.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01802.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Direct-Sum Lower Bound and Rank Corollary (Theorem 1 and Corollary 2)

This module proves Theorem 1 (`\label{FKNN}`, `main.tex`, lines 31–33, originally due to Feder,
Kushilevitz, Naor, and Nisan) and Corollary 2 (`main.tex`, lines 38–40) of Siddharth Iyer and Anup
Rao, *"An XOR Lemma for Deterministic Communication Complexity"* (`arXiv:2407.01802`), from first
principles under standard Lean axioms:

* **Theorem 1 (`thm1_fknn`)**: for finite input domains with `2 ≤ |X| · |Y|` and any `n : ℕ`,
  `D(f^n) ≥ log₂ C(f^n) ≥ n · (√D(f) - log₂ log₂(|X| · |Y|))`.
* **Corollary 2 (`cor2_directProduct_rank`)**: for finite nonempty input domains and any `n : ℕ`,
  `D(f^n) ≥ n · (√D(f) - log₂ rk(f) - 1)`.
-/

public section

namespace Papers.arxiv_2407_01802

open Cslib Cslib.Communication PaperLib PaperLib.Communication Finset

section FractionalPacking

private lemma sum_prod_bool_fun (a₀ a₁ : ℝ) :
    ∀ n : ℕ, (∑ w : Fin n → Bool, ∏ i : Fin n, cond (w i) a₁ a₀) = (a₀ + a₁) ^ n
  | 0 => by simp
  | n + 1 => by
    let e : (Bool × (Fin n → Bool)) ≃ (Fin (n + 1) → Bool) :=
      Fin.consEquiv fun _ ↦ Bool
    rw [← Fintype.sum_equiv e _ _ fun p ↦ rfl]
    simp only [e, Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false, ← Finset.mul_sum, sum_prod_bool_fun a₀ a₁ n]
    ring

private lemma alpha_sum_pow_le_rectCoverNumber_directProduct {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) (S : Bool → Finset (X × Y)) (K : Bool → ℕ)
    (hK_pos : ∀ z, 1 ≤ K z)
    (hS_color : ∀ z, ∀ p ∈ S z, f p.1 p.2 = z)
    (hS_rect : ∀ z (pA : X → Bool) (pB : Y → Bool),
      (∀ x y, pA x = true → pB y = true → f x y = z) →
        #((S z).filter fun p ↦ pA p.1 && pB p.2) ≤ K z)
    (n : ℕ) :
    ((#(S false) : ℝ) / (K false : ℝ) + (#(S true) : ℝ) / (K true : ℝ)) ^ n ≤
      (rectCoverNumber (directProduct f n) : ℝ) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨r, C, hC, hr⟩ := exists_minimal_monochromaticCover (directProduct f n)
  have hr_nat : rectCoverNumber (directProduct f n) = r := by
    have hcoe : (rectCoverNumber (directProduct f n) : ℕ∞) = r :=
      (coe_rectCoverNumber (directProduct f n)).trans hr.symm
    exact_mod_cast hcoe
  rw [hr_nat]
  let packEquiv : ((Fin n → X) × (Fin n → Y)) ≃ (Fin n → X × Y) :=
    { toFun := fun xy i ↦ (xy.1 i, xy.2 i)
      invFun := fun g ↦ (fun i ↦ (g i).1, fun i ↦ (g i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let Tw (w : Fin n → Bool) : Finset ((Fin n → X) × (Fin n → Y)) :=
    (Fintype.piFinset fun i : Fin n ↦ S (w i)).map packEquiv.symm.toEmbedding
  have hTw_mem : ∀ w xy, xy ∈ Tw w ↔ ∀ i : Fin n, (xy.1 i, xy.2 i) ∈ S (w i) := by
    intro w xy
    simp only [Tw, Finset.mem_map_equiv, Equiv.symm_symm, Fintype.mem_piFinset]
    rfl
  have hTw_card : ∀ w, #(Tw w) = ∏ i : Fin n, #(S (w i)) := by
    intro w
    simp [Tw, Fintype.card_piFinset]
  have hTw_val : ∀ w xy, xy ∈ Tw w → directProduct f n xy.1 xy.2 = w := by
    intro w xy hxy
    funext i
    exact hS_color (w i) (xy.1 i, xy.2 i) ((hTw_mem w xy).mp hxy i)
  let hit (w : Fin n → Bool) (j : Fin r) : Finset ((Fin n → X) × (Fin n → Y)) :=
    (Tw w).filter fun xy ↦ xy.1 ∈ (C j).1 ∧ xy.2 ∈ (C j).2
  let Jw (w : Fin n → Bool) : Finset (Fin r) :=
    Finset.univ.filter fun j ↦ (hit w j).Nonempty
  have hdisj : (Set.univ : Set (Fin n → Bool)).PairwiseDisjoint Jw := by
    intro w₁ _ w₂ _ hne
    change Disjoint (Jw w₁) (Jw w₂)
    rw [Finset.disjoint_left]
    intro j hj₁ hj₂
    obtain ⟨xy₁, hxy₁⟩ := (Finset.mem_filter.mp hj₁).2
    obtain ⟨xy₂, hxy₂⟩ := (Finset.mem_filter.mp hj₂).2
    obtain ⟨hmem₁, hx₁, hy₁⟩ := Finset.mem_filter.mp hxy₁
    obtain ⟨hmem₂, hx₂, hy₂⟩ := Finset.mem_filter.mp hxy₂
    apply hne
    calc w₁ = directProduct f n xy₁.1 xy₁.2 := (hTw_val w₁ xy₁ hmem₁).symm
      _ = directProduct f n xy₂.1 xy₂.2 := hC.1 j xy₁.1 hx₁ xy₁.2 hy₁ xy₂.1 hx₂ xy₂.2 hy₂
      _ = w₂ := hTw_val w₂ xy₂ hmem₂
  have hhit_le : ∀ w j, j ∈ Jw w → #(hit w j) ≤ ∏ i : Fin n, K (w i) := by
    intro w j hj
    obtain ⟨xy₀, hxy₀⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hmem₀, hx₀, hy₀⟩ := Finset.mem_filter.mp hxy₀
    have hw₀ : directProduct f n xy₀.1 xy₀.2 = w := hTw_val w xy₀ hmem₀
    let Ui (i : Fin n) : Set X := (fun x ↦ x i) '' (C j).1
    let Vi (i : Fin n) : Set Y := (fun y ↦ y i) '' (C j).2
    let pUi (i : Fin n) (x : X) : Bool := decide (x ∈ Ui i)
    let pVi (i : Fin n) (y : Y) : Bool := decide (y ∈ Vi i)
    have hmono_i : ∀ i : Fin n, ∀ a ∈ Ui i, ∀ b ∈ Vi i, f a b = w i := by
      rintro i _ ⟨xa, hxa, rfl⟩ _ ⟨yb, hyb, rfl⟩
      have heq := hC.1 j xa hxa yb hyb xy₀.1 hx₀ xy₀.2 hy₀
      exact congrFun (heq.trans hw₀) i
    let subPi : Finset (Fin n → X × Y) :=
      Fintype.piFinset fun i : Fin n ↦ (S (w i)).filter fun p ↦ pUi i p.1 && pVi i p.2
    have hsub : (hit w j).map packEquiv.toEmbedding ⊆ subPi := by
      intro g hg
      obtain ⟨xy, hxy, rfl⟩ := Finset.mem_map.mp hg
      obtain ⟨hmem, hx, hy⟩ := Finset.mem_filter.mp hxy
      rw [Fintype.mem_piFinset]
      intro i
      have hxU : pUi i (xy.1 i) = true := decide_eq_true ⟨xy.1, hx, rfl⟩
      have hyV : pVi i (xy.2 i) = true := decide_eq_true ⟨xy.2, hy, rfl⟩
      refine Finset.mem_filter.mpr ⟨(hTw_mem w xy).mp hmem i, ?_⟩
      change (pUi i (xy.1 i) && pVi i (xy.2 i)) = true
      rw [hxU, hyV]
      rfl
    calc #(hit w j)
        = #((hit w j).map packEquiv.toEmbedding) := (Finset.card_map _).symm
      _ ≤ #subPi := Finset.card_le_card hsub
      _ = ∏ i : Fin n, #((S (w i)).filter fun p ↦ pUi i p.1 && pVi i p.2) :=
          Fintype.card_piFinset _
      _ ≤ ∏ i : Fin n, K (w i) :=
          Finset.prod_le_prod fun i _ ↦ hS_rect (w i) (pUi i) (pVi i) fun a b ha hb ↦
            hmono_i i a (of_decide_eq_true ha) b (of_decide_eq_true hb)
  have hJw_ge : ∀ w,
      (∏ i : Fin n, (#(S (w i)) : ℝ) / (K (w i) : ℝ)) ≤ (#(Jw w) : ℝ) := by
    intro w
    have hcov_w : Tw w ⊆ (Jw w).biUnion (hit w) := by
      intro xy hxy
      obtain ⟨j, hxj, hyj⟩ := hC.2 xy.1 xy.2
      have hj_hit : xy ∈ hit w j := Finset.mem_filter.mpr ⟨hxy, hxj, hyj⟩
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨xy, hj_hit⟩⟩,
        hj_hit⟩
    have hnat : ∏ i : Fin n, #(S (w i)) ≤ #(Jw w) * ∏ i : Fin n, K (w i) := by
      calc ∏ i : Fin n, #(S (w i))
          = #(Tw w) := (hTw_card w).symm
        _ ≤ #((Jw w).biUnion (hit w)) := Finset.card_le_card hcov_w
        _ ≤ ∑ j ∈ Jw w, #(hit w j) := Finset.card_biUnion_le
        _ ≤ ∑ _j ∈ Jw w, ∏ i : Fin n, K (w i) := Finset.sum_le_sum fun j hj ↦ hhit_le w j hj
        _ = #(Jw w) * ∏ i : Fin n, K (w i) := by simp
    have hK_prod_pos : (0 : ℝ) < ∏ i : Fin n, (K (w i) : ℝ) :=
      Finset.prod_pos fun i _ ↦ by exact_mod_cast hK_pos (w i)
    rw [Finset.prod_div_distrib, div_le_iff₀ hK_prod_pos]
    exact_mod_cast hnat
  have hsum_Jw : (∑ w : Fin n → Bool, #(Jw w)) ≤ r := by
    have hbi := Finset.card_biUnion (s := Finset.univ) (t := Jw) fun w₁ _ w₂ _ hne ↦
      hdisj trivial trivial hne
    calc (∑ w : Fin n → Bool, #(Jw w))
        = #(Finset.univ.biUnion Jw) := hbi.symm
      _ ≤ #(Finset.univ : Finset (Fin r)) := Finset.card_le_card (Finset.subset_univ _)
      _ = r := Finset.card_fin r
  calc ((#(S false) : ℝ) / (K false : ℝ) + (#(S true) : ℝ) / (K true : ℝ)) ^ n
      = ∑ w : Fin n → Bool, ∏ i : Fin n,
          cond (w i) ((#(S true) : ℝ) / (K true : ℝ)) ((#(S false) : ℝ) / (K false : ℝ)) :=
        (sum_prod_bool_fun _ _ n).symm
    _ = ∑ w : Fin n → Bool, ∏ i : Fin n, (#(S (w i)) : ℝ) / (K (w i) : ℝ) := by
        refine Finset.sum_congr rfl fun w _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        cases w i <;> rfl
    _ ≤ ∑ w : Fin n → Bool, (#(Jw w) : ℝ) := Finset.sum_le_sum fun w _ ↦ hJw_ge w
    _ ≤ r := by exact_mod_cast hsum_Jw

end FractionalPacking

section DualAndGreedy

private lemma exists_worst_subset_witness {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (z : Bool)
    (hne : (Finset.univ.filter fun p : X × Y ↦ f p.1 p.2 = z).Nonempty) :
    ∃ (Sz : Finset (X × Y)) (Kz : ℕ),
      let α : ℝ := (#Sz : ℝ) / (Kz : ℝ)
      1 ≤ Kz ∧ 1 ≤ α ∧
      (∀ p ∈ Sz, f p.1 p.2 = z) ∧
      (∀ (pA : X → Bool) (pB : Y → Bool),
        (∀ x y, pA x = true → pB y = true → f x y = z) →
          #(Sz.filter fun p ↦ pA p.1 && pB p.2) ≤ Kz) ∧
      (∀ S : Finset (X × Y), S.Nonempty → (∀ p ∈ S, f p.1 p.2 = z) →
        ∃ (A : Finset X) (B : Finset Y),
          (∀ x ∈ A, ∀ y ∈ B, f x y = z) ∧
            (#S : ℝ) / α ≤ #((S).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)) := by
  obtain ⟨Zz, hZz_mem⟩ : ∃ Zz : Finset (X × Y), ∀ p, p ∈ Zz ↔ f p.1 p.2 = z :=
    ⟨Finset.univ.filter fun p ↦ f p.1 p.2 = z, fun p ↦ by simp⟩
  have hZz_ne : Zz.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    exact ⟨p, (hZz_mem p).mpr (Finset.mem_filter.mp hp).2⟩
  obtain ⟨rects, hrects_mem⟩ :
      ∃ rects : Finset (Finset X × Finset Y),
        ∀ AB, AB ∈ rects ↔ ∀ x ∈ AB.1, ∀ y ∈ AB.2, f x y = z :=
    ⟨Finset.univ.filter fun AB ↦ ∀ x ∈ AB.1, ∀ y ∈ AB.2, f x y = z, fun AB ↦ by simp⟩
  have hrects_ne : rects.Nonempty :=
    ⟨(∅, ∅), (hrects_mem (∅, ∅)).mpr fun _ hx ↦ False.elim (by simp at hx)⟩
  obtain ⟨bestAB, hbest_mem, hbest_max⟩ :
      ∃ bestAB : Finset (X × Y) → Finset X × Finset Y,
        (∀ S, bestAB S ∈ rects) ∧
          ∀ (S : Finset (X × Y)) (AB : Finset X × Finset Y), AB ∈ rects →
            #(S.filter fun p ↦ p.1 ∈ AB.1 ∧ p.2 ∈ AB.2) ≤
              #(S.filter fun p ↦ p.1 ∈ (bestAB S).1 ∧ p.2 ∈ (bestAB S).2) := by
    choose bestAB hbest_mem hbest_max using fun S : Finset (X × Y) ↦
      Finset.exists_max_image rects (fun AB ↦ #(S.filter fun p ↦ p.1 ∈ AB.1 ∧ p.2 ∈ AB.2))
        hrects_ne
    exact ⟨bestAB, hbest_mem, hbest_max⟩
  obtain ⟨Kfn, hKfn_eq⟩ :
      ∃ Kfn : Finset (X × Y) → ℕ,
        ∀ S, Kfn S = #(S.filter fun p ↦ p.1 ∈ (bestAB S).1 ∧ p.2 ∈ (bestAB S).2) :=
    ⟨fun S ↦ #(S.filter fun p ↦ p.1 ∈ (bestAB S).1 ∧ p.2 ∈ (bestAB S).2), fun _ ↦ rfl⟩
  have hKfn_pos : ∀ S ⊆ Zz, S.Nonempty → 1 ≤ Kfn S := by
    intro S hS ⟨p₀, hp₀⟩
    have hp₀_z : f p₀.1 p₀.2 = z := (hZz_mem p₀).mp (hS hp₀)
    have hsing_mem : ({p₀.1}, {p₀.2}) ∈ rects := by
      refine (hrects_mem _).mpr fun x hx y hy ↦ ?_
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact hp₀_z
    have hp₀_in :
        p₀ ∈ S.filter (fun p ↦ p.1 ∈ ({p₀.1} : Finset X) ∧ p.2 ∈ ({p₀.2} : Finset Y)) :=
      Finset.mem_filter.mpr ⟨hp₀, Finset.mem_singleton_self _, Finset.mem_singleton_self _⟩
    rw [hKfn_eq]
    exact Nat.succ_le_of_lt
      ((Finset.card_pos.mpr ⟨p₀, hp₀_in⟩).trans_le (hbest_max S ({p₀.1}, {p₀.2}) hsing_mem))
  obtain ⟨neSubs, hneSubs_mem⟩ :
      ∃ neSubs : Finset (Finset (X × Y)), ∀ S, S ∈ neSubs ↔ S ⊆ Zz ∧ S.Nonempty :=
    ⟨Zz.powerset.filter Finset.Nonempty, fun S ↦ by simp⟩
  have hneSubs : neSubs.Nonempty := ⟨Zz, (hneSubs_mem Zz).mpr ⟨Subset.refl _, hZz_ne⟩⟩
  obtain ⟨Sz, hSz_mem, hSz_max⟩ :=
    Finset.exists_max_image neSubs (fun S ↦ (#S : ℝ) / (Kfn S : ℝ)) hneSubs
  obtain ⟨hSz_sub, hSz_ne⟩ := (hneSubs_mem Sz).mp hSz_mem
  have hKz_pos : 1 ≤ Kfn Sz := hKfn_pos Sz hSz_sub hSz_ne
  have hKz_le_card : Kfn Sz ≤ #Sz := by
    rw [hKfn_eq]
    exact Finset.card_filter_le _ _
  set α : ℝ := (#Sz : ℝ) / (Kfn Sz : ℝ)
  have hα_ge_one : 1 ≤ α := by
    dsimp [α]
    rw [one_le_div (by exact_mod_cast hKz_pos)]
    exact_mod_cast hKz_le_card
  refine ⟨Sz, Kfn Sz, hKz_pos, hα_ge_one, fun p hp ↦ (hZz_mem p).mp (hSz_sub hp),
    fun pA pB hAB ↦ ?_, fun S hS_ne hS_z ↦ ?_⟩
  · let Af : Finset X := Finset.univ.filter fun x ↦ pA x
    let Bf : Finset Y := Finset.univ.filter fun y ↦ pB y
    have hABf_mem : (Af, Bf) ∈ rects :=
      (hrects_mem _).mpr fun x hx y hy ↦
        hAB x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    have heq : (Sz.filter fun p ↦ pA p.1 && pB p.2) =
        (Sz.filter fun p ↦ p.1 ∈ Af ∧ p.2 ∈ Bf) := by
      ext p
      simp [Af, Bf]
    rw [heq, hKfn_eq]
    exact hbest_max Sz (Af, Bf) hABf_mem
  · have hS_sub : S ⊆ Zz := fun p hp ↦ (hZz_mem p).mpr (hS_z p hp)
    have hS_in : S ∈ neSubs := (hneSubs_mem S).mpr ⟨hS_sub, hS_ne⟩
    have hle_α : (#S : ℝ) / (Kfn S : ℝ) ≤ α := hSz_max S hS_in
    have hKS_pos : (0 : ℝ) < Kfn S := by exact_mod_cast hKfn_pos S hS_sub hS_ne
    have hα_pos : 0 < α := by linarith
    refine ⟨(bestAB S).1, (bestAB S).2, (hrects_mem _).mp (hbest_mem S), ?_⟩
    rw [← hKfn_eq, div_le_iff₀ hα_pos]
    have h1 := (div_le_iff₀ hKS_pos).mp hle_α
    linarith

private lemma single_rect_of_alpha_lt_two {X Y : Type*} [Finite X] [Finite Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (z : Bool) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 2)
    (hrect : ∀ S : Finset (X × Y), S.Nonempty → (∀ p ∈ S, f p.1 p.2 = z) →
      ∃ (A : Finset X) (B : Finset Y),
        (∀ x ∈ A, ∀ y ∈ B, f x y = z) ∧
          (#S : ℝ) / α ≤ #((S).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)) :
    ∃ (Az : Finset X) (Bz : Finset Y), ∀ x y, f x y = z ↔ x ∈ Az ∧ y ∈ Bz := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let Az : Finset X := Finset.univ.filter fun x ↦ ∃ y, f x y = z
  let Bz : Finset Y := Finset.univ.filter fun y ↦ ∃ x, f x y = z
  refine ⟨Az, Bz, fun x y ↦ ⟨fun hxy ↦ ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, y, hxy⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, x, hxy⟩⟩, fun ⟨hx, hy⟩ ↦ ?_⟩⟩
  obtain ⟨y₁, hy₁⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨x₂, hx₂⟩ := (Finset.mem_filter.mp hy).2
  by_cases heq : (x, y₁) = (x₂, y)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact hy₁
  · let S : Finset (X × Y) := {(x, y₁), (x₂, y)}
    have hS_card : #S = 2 := Finset.card_pair heq
    have hS_ne : S.Nonempty := ⟨(x, y₁), by simp [S]⟩
    have hS_z : ∀ p ∈ S, f p.1 p.2 = z := by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp2
      · exact hy₁
      · rw [Finset.mem_singleton.mp hp2]
        exact hx₂
    obtain ⟨A, B, hAB_mono, hAB_cov⟩ := hrect S hS_ne hS_z
    let hit := S.filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ B
    have hhit_gt_one : (1 : ℝ) < #hit := by
      have : (1 : ℝ) < (#S : ℝ) / α := by
        rw [hS_card, Nat.cast_ofNat, one_lt_div hα_pos]
        exact hα_lt
      exact this.trans_le hAB_cov
    have hhit_ge_two : 2 ≤ #hit := by
      have : 1 < #hit := by exact_mod_cast hhit_gt_one
      omega
    have hhit_eq : hit = S :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ S) (by omega)
    have h1 : (x, y₁) ∈ hit := by rw [hhit_eq]; simp [S]
    have h2 : (x₂, y) ∈ hit := by rw [hhit_eq]; simp [S]
    exact hAB_mono x (Finset.mem_filter.mp h1).2.1 y (Finset.mem_filter.mp h2).2.2

private lemma greedy_steps_cover {X Y : Type*} [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (z : Bool) {α : ℝ} (hα : 2 ≤ α)
    (hrect : ∀ S : Finset (X × Y), S.Nonempty → (∀ p ∈ S, f p.1 p.2 = z) →
      ∃ (A : Finset X) (B : Finset Y),
        (∀ x ∈ A, ∀ y ∈ B, f x y = z) ∧
          (#S : ℝ) / α ≤ #((S).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)) :
    ∀ k : ℕ, ∀ S : Finset (X × Y), (∀ p ∈ S, f p.1 p.2 = z) →
      (#S : ℝ) * (1 - 1 / α) ^ k ≤ α →
      ∃ (r : ℕ) (C : Fin r → Finset X × Finset Y),
        r ≤ k + ⌊α⌋₊ ∧
        (∀ i, ∀ x ∈ (C i).1, ∀ y ∈ (C i).2, f x y = z) ∧
        (∀ p ∈ S, ∃ i, p.1 ∈ (C i).1 ∧ p.2 ∈ (C i).2) := by
  have hfac_pos : 0 < 1 - 1 / α := by
    have : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hα
    linarith
  intro k
  induction k with
  | zero =>
    intro S hS_z hS_le
    simp only [pow_zero, mul_one, zero_add] at hS_le ⊢
    have hcard_le : #S ≤ ⌊α⌋₊ := Nat.le_floor hS_le
    let e := S.equivFin
    refine ⟨#S, fun i ↦ ({(e.symm i).1.1}, {(e.symm i).1.2}), hcard_le, ?_, ?_⟩
    · intro i x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact hS_z (e.symm i).1 (e.symm i).2
    · intro p hp
      exact ⟨e ⟨p, hp⟩, by simp, by simp⟩
  | succ k ih =>
    intro S hS_z hS_le
    by_cases hS_ne : S.Nonempty
    · obtain ⟨A, B, hAB_mono, hAB_cov⟩ := hrect S hS_ne hS_z
      let T : Finset (X × Y) := S.filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ B
      let S' : Finset (X × Y) := S \ T
      have hsub : T ⊆ S := Finset.filter_subset _ S
      have hcard_add : #S' + #T = #S := Finset.card_sdiff_add_card_eq_card hsub
      have hS'_le_step : (#S' : ℝ) ≤ (#S : ℝ) * (1 - 1 / α) := by
        have hsum_real : (#S' : ℝ) + #T = #S := by exact_mod_cast hcard_add
        have hdiv : (#S : ℝ) * (1 / α) ≤ #T := by simpa [div_eq_mul_inv] using hAB_cov
        linarith
      have hS'_inv : (#S' : ℝ) * (1 - 1 / α) ^ k ≤ α := by
        calc (#S' : ℝ) * (1 - 1 / α) ^ k
            ≤ (#S : ℝ) * (1 - 1 / α) * (1 - 1 / α) ^ k :=
              mul_le_mul_of_nonneg_right hS'_le_step (pow_nonneg hfac_pos.le k)
          _ = (#S : ℝ) * (1 - 1 / α) ^ (k + 1) := by rw [pow_succ']; ring
          _ ≤ α := hS_le
      obtain ⟨r', C', hr'_le, hC'_mono, hC'_cov⟩ :=
        ih S' (fun p hp ↦ hS_z p (Finset.sdiff_subset hp)) hS'_inv
      refine ⟨r' + 1, Fin.snoc C' (A, B), by omega, ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using hAB_mono
        | cast j => simpa using hC'_mono j
      · intro p hp
        by_cases hpT : p ∈ T
        · exact ⟨Fin.last r', by simpa using (Finset.mem_filter.mp hpT).2⟩
        · obtain ⟨j, hj⟩ := hC'_cov p (Finset.mem_sdiff.mpr ⟨hp, hpT⟩)
          exact ⟨j.castSucc, by simpa using hj⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hS_ne
      subst hS_ne
      exact ⟨0, Fin.elim0, by omega, fun i ↦ i.elim0, fun _ hp ↦ False.elim (by simp at hp)⟩

private lemma exists_z_cover_bound {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y]
    (f : X → Y → Bool) (z : Bool) {α : ℝ} (hα : 2 ≤ α)
    (hM_ge : α ≤ (Fintype.card X * Fintype.card Y : ℝ))
    (hrect : ∀ S : Finset (X × Y), S.Nonempty → (∀ p ∈ S, f p.1 p.2 = z) →
      ∃ (A : Finset X) (B : Finset Y),
        (∀ x ∈ A, ∀ y ∈ B, f x y = z) ∧
          (#S : ℝ) / α ≤ #((S).filter fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)) :
    ∃ (r : ℕ) (C : Fin r → Finset X × Finset Y),
      1 ≤ r ∧
      (r + 1 : ℝ) ≤ α * (Real.log (Fintype.card X * Fintype.card Y : ℝ) - Real.log α + 1) + 2 ∧
      (∀ i, ∀ x ∈ (C i).1, ∀ y ∈ (C i).2, f x y = z) ∧
      (∀ x y, f x y = z → ∃ i, x ∈ (C i).1 ∧ y ∈ (C i).2) := by
  set M : ℝ := Fintype.card X * Fintype.card Y
  have hα_pos : 0 < α := by linarith
  have hM_pos : 0 < M := by linarith
  let k : ℕ := ⌊α * Real.log (M / α)⌋₊ + 1
  have hlog_nonneg : 0 ≤ α * Real.log (M / α) :=
    mul_nonneg hα_pos.le (Real.log_nonneg ((one_le_div hα_pos).mpr hM_ge))
  have hk_gt : α * Real.log (M / α) < k := by
    dsimp [k]
    push_cast
    exact Nat.lt_floor_add_one _
  have hk_le : (k : ℝ) ≤ α * Real.log (M / α) + 1 := by
    dsimp [k]
    push_cast
    linarith [Nat.floor_le hlog_nonneg]
  have hpow_le : M * (1 - 1 / α) ^ k ≤ α := by
    have hfac_nonneg : 0 ≤ 1 - 1 / α := by
      have : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hα
      linarith
    have hexp_step : 1 - 1 / α ≤ Real.exp (-1 / α) := by
      have h := Real.add_one_le_exp (-(1 / α))
      have heq : (-1 / α : ℝ) = -(1 / α) := by ring
      rw [heq]
      linarith
    have hexp_pow : (1 - 1 / α) ^ k ≤ Real.exp (-((k : ℝ) / α)) := by
      calc (1 - 1 / α) ^ k
          ≤ (Real.exp (-1 / α)) ^ k := pow_le_pow_left₀ hfac_nonneg hexp_step k
        _ = Real.exp ((k : ℝ) * (-1 / α)) := (Real.exp_nat_mul (-1 / α) k).symm
        _ = Real.exp (-((k : ℝ) / α)) := by congr 1; ring
    have hexp_lt : Real.exp (-((k : ℝ) / α)) ≤ α / M := by
      have hdiv_gt : Real.log (M / α) < (k : ℝ) / α := (lt_div_iff₀ hα_pos).mpr (by linarith)
      calc Real.exp (-((k : ℝ) / α))
          ≤ Real.exp (-Real.log (M / α)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (Real.log (M / α)))⁻¹ := Real.exp_neg _
        _ = (M / α)⁻¹ := by rw [Real.exp_log (div_pos hM_pos hα_pos)]
        _ = α / M := inv_div M α
    calc M * (1 - 1 / α) ^ k
        ≤ M * (α / M) := mul_le_mul_of_nonneg_left (hexp_pow.trans hexp_lt) hM_pos.le
      _ = α := mul_div_cancel₀ α hM_pos.ne'
  let Zz : Finset (X × Y) := Finset.univ.filter fun p ↦ f p.1 p.2 = z
  have hZz_card : (#Zz : ℝ) ≤ M := by
    have hnat : #Zz ≤ Fintype.card X * Fintype.card Y :=
      (Zz.card_le_univ).trans_eq (by simp [Fintype.card_prod])
    dsimp [M]
    exact_mod_cast hnat
  have hZz_inv : (#Zz : ℝ) * (1 - 1 / α) ^ k ≤ α := by
    have hfac_nonneg : 0 ≤ 1 - 1 / α := by
      have : 1 / α ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hα
      linarith
    exact (mul_le_mul_of_nonneg_right hZz_card (pow_nonneg hfac_nonneg k)).trans hpow_le
  obtain ⟨r₀, C₀, hr₀_le, hC₀_mono, hC₀_cov⟩ :=
    greedy_steps_cover f z hα hrect k Zz (fun p hp ↦ (Finset.mem_filter.mp hp).2) hZz_inv
  -- Ensure `1 ≤ r` by padding with `(∅, ∅)` if `r₀ = 0`
  rcases Nat.eq_zero_or_pos r₀ with rfl | hr₀_pos
  · refine ⟨1, fun _ ↦ (∅, ∅), le_rfl, ?_,
      fun _ _ hx ↦ False.elim (by simp at hx),
      fun x y hxy ↦ ?_⟩
    · have hlog_ge : 0 ≤ Real.log M - Real.log α := by
        rw [← Real.log_div hM_pos.ne' hα_pos.ne']
        exact Real.log_nonneg ((one_le_div hα_pos).mpr hM_ge)
      push_cast
      nlinarith
    · obtain ⟨i, -⟩ := hC₀_cov (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)
      exact i.elim0
  · refine ⟨r₀, C₀, hr₀_pos, ?_, hC₀_mono,
      fun x y hxy ↦ hC₀_cov (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩)⟩
    have hr₀_real : (r₀ : ℝ) ≤ (k : ℝ) + α := by
      have h1 : (r₀ : ℝ) ≤ (k : ℝ) + ⌊α⌋₊ := by exact_mod_cast hr₀_le
      linarith [Nat.floor_le hα_pos.le]
    have hlog_div : Real.log (M / α) = Real.log M - Real.log α :=
      Real.log_div hM_pos.ne' hα_pos.ne'
    rw [hlog_div] at hk_le
    linarith

end DualAndGreedy

section FibonacciKN

private def fibCap (b : ℕ) : ℕ → ℕ
  | d =>
    if d < 2 then 0
    else if d < b + 2 then 1
    else fibCap b (d - (b + 1)) + fibCap b (d - (b + 2)) + 1
termination_by d => d

private lemma fibCap_eq_zero {b d : ℕ} (hd : d < 2) : fibCap b d = 0 := by
  rw [fibCap]
  simp [hd]

private lemma fibCap_eq_one {b d : ℕ} (hd2 : 2 ≤ d) (hdb : d < b + 2) : fibCap b d = 1 := by
  rw [fibCap]
  have hnot : ¬d < 2 := by omega
  simp [hnot, hdb]

private lemma fibCap_rec {b d : ℕ} (hdb : b + 2 ≤ d) :
    fibCap b d = fibCap b (d - (b + 1)) + fibCap b (d - (b + 2)) + 1 := by
  rw [fibCap]
  have h1 : ¬d < 2 := by omega
  have h2 : ¬d < b + 2 := by omega
  simp [h1, h2]

private lemma two_rpow_le_fibCap_succ {b : ℕ} (hb : 1 ≤ b) :
    ∀ d : ℕ, (2 : ℝ) ^ (((d : ℝ) - 1) / ((b : ℝ) + 3 / 2)) ≤ (fibCap b d + 1 : ℝ) := by
  set μ : ℝ := (b : ℝ) + 3 / 2
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    rcases lt_or_ge d 2 with hd2 | hd2
    · rw [fibCap_eq_zero hd2]
      have hd1 : (d : ℝ) ≤ 1 := by exact_mod_cast (by omega : d ≤ 1)
      have hexp : ((d : ℝ) - 1) / μ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hμ_pos.le
      calc (2 : ℝ) ^ (((d : ℝ) - 1) / μ)
          ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = ((0 : ℕ) + 1 : ℝ) := by norm_num
    · rcases lt_or_ge d (b + 2) with hdb | hdb
      · rw [fibCap_eq_one hd2 hdb]
        have hexp : ((d : ℝ) - 1) / μ ≤ 1 := by
          rw [div_le_one hμ_pos]
          have hle : (d : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast (by omega : d ≤ b + 1)
          dsimp [μ]
          linarith
        calc (2 : ℝ) ^ (((d : ℝ) - 1) / μ)
            ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = ((1 : ℕ) + 1 : ℝ) := by norm_num
      · rw [fibCap_rec hdb]
        have h1 := ih (d - (b + 1)) (by omega)
        have h2 := ih (d - (b + 2)) (by omega)
        set e₀ : ℝ := ((d : ℝ) - 1) / μ - 1
        set δ : ℝ := 1 / (2 * μ)
        have he1 : (((d - (b + 1) : ℕ) : ℝ) - 1) / μ = e₀ + δ := by
          rw [Nat.cast_sub (by omega : b + 1 ≤ d), Nat.cast_add, Nat.cast_one]
          dsimp [e₀, δ, μ]
          field_simp [hμ_pos.ne']
          ring
        have he2 : (((d - (b + 2) : ℕ) : ℝ) - 1) / μ = e₀ - δ := by
          rw [Nat.cast_sub (by omega : b + 2 ≤ d), Nat.cast_add, Nat.cast_ofNat]
          dsimp [e₀, δ, μ]
          field_simp [hμ_pos.ne']
          ring
        rw [he1] at h1
        rw [he2] at h2
        set t : ℝ := (2 : ℝ) ^ δ
        have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) δ
        have ht_sum : 2 ≤ t + t⁻¹ := by
          have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg (t - 1)
          have hmul : 2 * t ≤ (t + t⁻¹) * t := by
            rw [add_mul, inv_mul_cancel₀ ht_pos.ne']
            nlinarith
          exact le_of_mul_le_mul_right hmul ht_pos
        have hsum_rpow :
            (2 : ℝ) ^ (((d : ℝ) - 1) / μ) ≤ (2 : ℝ) ^ (e₀ + δ) + (2 : ℝ) ^ (e₀ - δ) := by
          have hp1 : (2 : ℝ) ^ (e₀ + δ) = (2 : ℝ) ^ e₀ * t :=
            Real.rpow_add (by norm_num) e₀ δ
          have hp2 : (2 : ℝ) ^ (e₀ - δ) = (2 : ℝ) ^ e₀ * t⁻¹ := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num)]
          rw [hp1, hp2, ← mul_add]
          calc (2 : ℝ) ^ (((d : ℝ) - 1) / μ)
              = (2 : ℝ) ^ (e₀ + 1) := by dsimp [e₀]; ring_nf
            _ = (2 : ℝ) ^ e₀ * 2 := by rw [Real.rpow_add (by norm_num), Real.rpow_one]
            _ ≤ (2 : ℝ) ^ e₀ * (t + t⁻¹) :=
                mul_le_mul_of_nonneg_left ht_sum (by positivity)
        push_cast
        linarith

private lemma protocol_of_covers_fibCap {X Y : Type*}
    (f : X → Y → Bool) {c₁ b : ℕ} (hc₁_pos : 1 ≤ c₁) (hc₁_pow : c₁ ≤ 2 ^ b)
    (C₁ : Fin c₁ → Finset X × Finset Y)
    (hC₁_mono : ∀ i, ∀ x ∈ (C₁ i).1, ∀ y ∈ (C₁ i).2, f x y = true)
    (hC₁_cov : ∀ x y, f x y = true → ∃ i, x ∈ (C₁ i).1 ∧ y ∈ (C₁ i).2) :
    ∀ d : ℕ, ∀ (AX : Finset X) (BY : Finset Y) (rem₀ : Finset (Finset X × Finset Y)),
      (∀ Q ∈ rem₀, ∀ x ∈ Q.1, ∀ y ∈ Q.2, f x y = false) →
      (∀ x ∈ AX, ∀ y ∈ BY, f x y = false → ∃ Q ∈ rem₀, x ∈ Q.1 ∧ y ∈ Q.2) →
      #rem₀ ≤ fibCap b d →
      ∃ p : Protocol AX BY Bool, p.run = (fun x y ↦ f x.1 y.1) ∧ p.depth ≤ d := by
  classical
  obtain ⟨emb⟩ : Nonempty (Fin c₁ ↪ BitString b) :=
    Function.Embedding.nonempty_of_card_le (by simpa [BitString.card] using hc₁_pow)
  let decode (w : BitString b) : Fin c₁ :=
    if h : ∃ i : Fin c₁, emb i = w then h.choose else ⟨0, hc₁_pos⟩
  have hdecode : ∀ i : Fin c₁, decode (emb i) = i := fun i ↦ by
    have hex : ∃ j : Fin c₁, emb j = emb i := ⟨i, rfl⟩
    simp only [decode, hex, ↓reduceDIte]
    exact emb.injective hex.choose_spec
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro AX BY rem₀ hrem_mono hrem_cov hrem_le
    rcases Nat.eq_zero_or_pos #rem₀ with h0 | hpos
    · refine ⟨.output true, ?_, by simp⟩
      funext x y
      simp only [Protocol.run_output]
      cases hval : f x.1 y.1
      · obtain ⟨Q, hQ_mem, -⟩ := hrem_cov x.1 x.2 y.1 y.2 hval
        rw [Finset.card_eq_zero] at h0
        simp [h0] at hQ_mem
      · rfl
    · have hd2 : 2 ≤ d := by
        by_contra hlt
        rw [fibCap_eq_zero (by omega)] at hrem_le
        omega
      rcases lt_or_ge d (b + 2) with hdb | hdb
      · rw [fibCap_eq_one hd2 hdb] at hrem_le
        have hcard1 : #rem₀ = 1 := by omega
        obtain ⟨Q₀, rfl⟩ := Finset.card_eq_one.mp hcard1
        let p : Protocol AX BY Bool :=
          .alice (fun x ↦ decide (x.1 ∈ Q₀.1)) (.output true)
            (.bob (fun y ↦ decide (y.1 ∈ Q₀.2)) (.output true) (.output false))
        refine ⟨p, ?_, ?_⟩
        · funext x y
          by_cases hx : x.1 ∈ Q₀.1
          · by_cases hy : y.1 ∈ Q₀.2
            · have hfalse := hrem_mono Q₀ (Finset.mem_singleton_self _) x.1 hx y.1 hy
              simp [p, hx, hy, hfalse]
            · cases hval : f x.1 y.1
              · obtain ⟨Q, hQ, _, hyQ⟩ := hrem_cov x.1 x.2 y.1 y.2 hval
                rw [Finset.mem_singleton] at hQ
                subst hQ
                exact (hy hyQ).elim
              · simp [p, hx, hy]
          · cases hval : f x.1 y.1
            · obtain ⟨Q, hQ, hxQ, _⟩ := hrem_cov x.1 x.2 y.1 y.2 hval
              rw [Finset.mem_singleton] at hQ
              subst hQ
              exact (hx hxQ).elim
            · simp [p, hx]
        · simp only [p, Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_output]
          omega
      · rw [fibCap_rec hdb] at hrem_le
        let dA := d - (b + 1)
        let dB := d - (b + 2)
        let rowHits (i : Fin c₁) : Finset (Finset X × Finset Y) :=
          rem₀.filter fun Q ↦ (AX.filter fun x ↦ x ∈ (C₁ i).1 ∧ x ∈ Q.1).Nonempty
        let colHits (i : Fin c₁) : Finset (Finset X × Finset Y) :=
          rem₀.filter fun Q ↦ (BY.filter fun y ↦ y ∈ (C₁ i).2 ∧ y ∈ Q.2).Nonempty
        have hgood_or : ∀ i : Fin c₁,
            #(rowHits i) ≤ fibCap b dA ∨ #(colHits i) ≤ fibCap b dB := by
          intro i
          have hdisj : Disjoint (rowHits i) (colHits i) := by
            rw [Finset.disjoint_left]
            intro Q hQr hQc
            obtain ⟨hQ_mem, ⟨x, hx⟩⟩ := Finset.mem_filter.mp hQr
            obtain ⟨-, ⟨y, hy⟩⟩ := Finset.mem_filter.mp hQc
            obtain ⟨_, hx1, hx0⟩ := Finset.mem_filter.mp hx
            obtain ⟨_, hy1, hy0⟩ := Finset.mem_filter.mp hy
            have ht := hC₁_mono i x hx1 y hy1
            have hf0 := hrem_mono Q hQ_mem x hx0 y hy0
            exact Bool.false_ne_true (hf0.symm.trans ht)
          have hle_rem : #(rowHits i) + #(colHits i) ≤ #rem₀ := by
            rw [← Finset.card_union_of_disjoint hdisj]
            exact Finset.card_le_card
              (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          change #rem₀ ≤ fibCap b dA + fibCap b dB + 1 at hrem_le
          omega
        -- Build subprotocols for every `i` on Alice's side and Bob's side
        have hAliceSub : ∀ i : Fin c₁, #(rowHits i) ≤ fibCap b dA →
            ∃ pA : Protocol AX BY Bool,
              (∀ x y, x.1 ∈ (C₁ i).1 → pA.run x y = f x.1 y.1) ∧ pA.depth ≤ dA := by
          intro i hi
          let AX' : Finset X := AX.filter (· ∈ (C₁ i).1)
          by_cases hAX' : AX'.Nonempty
          · obtain ⟨p', hp'_run, hp'_depth⟩ := ih dA (by omega) AX' BY (rowHits i)
              (fun Q hQ ↦ hrem_mono Q (Finset.mem_filter.mp hQ).1)
              (fun x hx y hy hxy ↦ by
                obtain ⟨hxAX, hxC₁⟩ := Finset.mem_filter.mp hx
                obtain ⟨Q, hQ_mem, hxQ, hyQ⟩ := hrem_cov x hxAX y hy hxy
                exact ⟨Q, Finset.mem_filter.mpr ⟨hQ_mem, ⟨x, Finset.mem_filter.mpr
                  ⟨hxAX, hxC₁, hxQ⟩⟩⟩, hxQ, hyQ⟩) hi
            obtain ⟨x₀, hx₀⟩ := hAX'
            let proj (x : AX) : AX' :=
              if hx : x.1 ∈ (C₁ i).1 then ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩ else ⟨x₀, hx₀⟩
            refine ⟨p'.comap proj id, fun x y hx ↦ ?_, by simpa using hp'_depth⟩
            have hrun := congrFun (congrFun hp'_run (proj x)) y
            simpa [proj, hx] using hrun
          · refine ⟨.output false, fun x y hx ↦ ?_, by simp⟩
            exfalso
            exact hAX' ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩
        have hBobSub : ∀ i : Fin c₁, #(colHits i) ≤ fibCap b dB →
            ∃ pB : Protocol AX BY Bool,
              (∀ x y, y.1 ∈ (C₁ i).2 → pB.run x y = f x.1 y.1) ∧ pB.depth ≤ dB := by
          intro i hi
          let BY' : Finset Y := BY.filter (· ∈ (C₁ i).2)
          by_cases hBY' : BY'.Nonempty
          · obtain ⟨p', hp'_run, hp'_depth⟩ := ih dB (by omega) AX BY' (colHits i)
              (fun Q hQ ↦ hrem_mono Q (Finset.mem_filter.mp hQ).1)
              (fun x hx y hy hxy ↦ by
                obtain ⟨hyBY, hyC₁⟩ := Finset.mem_filter.mp hy
                obtain ⟨Q, hQ_mem, hxQ, hyQ⟩ := hrem_cov x hx y hyBY hxy
                exact ⟨Q, Finset.mem_filter.mpr ⟨hQ_mem, ⟨y, Finset.mem_filter.mpr
                  ⟨hyBY, hyC₁, hyQ⟩⟩⟩, hxQ, hyQ⟩) hi
            obtain ⟨y₀, hy₀⟩ := hBY'
            let proj (y : BY) : BY' :=
              if hy : y.1 ∈ (C₁ i).2 then ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩⟩ else ⟨y₀, hy₀⟩
            refine ⟨p'.comap id proj, fun x y hy ↦ ?_, by simpa using hp'_depth⟩
            have hrun := congrFun (congrFun hp'_run x) (proj y)
            simpa [proj, hy] using hrun
          · refine ⟨.output false, fun x y hy ↦ ?_, by simp⟩
            exfalso
            exact hBY' ⟨y.1, Finset.mem_filter.mpr ⟨y.2, hy⟩⟩
        let pA_of (i : Fin c₁) : Protocol AX BY Bool :=
          if hi : #(rowHits i) ≤ fibCap b dA then (hAliceSub i hi).choose else .output false
        let pB_of (i : Fin c₁) : Protocol AX BY Bool :=
          if hi : #(colHits i) ≤ fibCap b dB then (hBobSub i hi).choose else .output false
        let aliceHas (x : AX) : Prop :=
          ∃ i : Fin c₁, #(rowHits i) ≤ fibCap b dA ∧ x.1 ∈ (C₁ i).1
        let bobHas (y : BY) : Prop :=
          ∃ i : Fin c₁, #(colHits i) ≤ fibCap b dB ∧ y.1 ∈ (C₁ i).2
        let aliceIdx (x : AX) : BitString b :=
          if h : aliceHas x then emb h.choose else fun _ ↦ false
        let bobIdx (y : BY) : BitString b :=
          if h : bobHas y then emb h.choose else fun _ ↦ false
        let branchA : Protocol AX BY Bool :=
          Protocol.aliceSend b aliceIdx fun w ↦ pA_of (decode w)
        let branchB : Protocol AX BY Bool :=
          Protocol.bobSend b bobIdx fun w ↦ pB_of (decode w)
        let fullP : Protocol AX BY Bool :=
          .alice (fun x ↦ decide (aliceHas x))
            (.bob (fun y ↦ decide (bobHas y)) (.output false) branchB)
            branchA
        refine ⟨fullP, ?_, ?_⟩
        · funext x y
          by_cases hA : aliceHas x
          · have hdec : decode (aliceIdx x) = hA.choose := by
              simp only [aliceIdx, hA, ↓reduceDIte, hdecode]
            simp only [fullP, Protocol.run_alice, decide_eq_true hA, Bool.cond_true, branchA,
              Protocol.run_aliceSend, hdec]
            dsimp only [pA_of]
            simp only [hA.choose_spec.1, ↓reduceDIte]
            exact (hAliceSub hA.choose hA.choose_spec.1).choose_spec.1 x y hA.choose_spec.2
          · by_cases hB : bobHas y
            · have hdec : decode (bobIdx y) = hB.choose := by
                simp only [bobIdx, hB, ↓reduceDIte, hdecode]
              simp only [fullP, Protocol.run_alice, decide_eq_false hA, Bool.cond_false,
                Protocol.run_bob, decide_eq_true hB, Bool.cond_true, branchB,
                Protocol.run_bobSend, hdec]
              dsimp only [pB_of]
              simp only [hB.choose_spec.1, ↓reduceDIte]
              exact (hBobSub hB.choose hB.choose_spec.1).choose_spec.1 x y hB.choose_spec.2
            · simp only [fullP, Protocol.run_alice, decide_eq_false hA, Bool.cond_false,
                Protocol.run_bob, decide_eq_false hB, Protocol.run_output]
              cases hval : f x.1 y.1
              · rfl
              · obtain ⟨i, hxi, hyi⟩ := hC₁_cov x.1 y.1 hval
                rcases hgood_or i with hiA | hiB
                · exact (hA ⟨i, hiA, hxi⟩).elim
                · exact (hB ⟨i, hiB, hyi⟩).elim
        · have hdepthA : branchA.depth ≤ b + dA := by
            refine Protocol.depth_aliceSend_le fun w ↦ ?_
            dsimp only [pA_of]
            split_ifs with hi
            · exact (hAliceSub (decode w) hi).choose_spec.2
            · simp
          have hdepthB : branchB.depth ≤ b + dB := by
            refine Protocol.depth_bobSend_le fun w ↦ ?_
            dsimp only [pB_of]
            split_ifs with hi
            · exact (hBobSub (decode w) hi).choose_spec.2
            · simp
          simp only [fullP, Protocol.depth_alice, Protocol.depth_bob, Protocol.depth_output]
          omega

private lemma detCommComplexity_le_of_covers {X Y : Type*} [Finite X] [Finite Y]
    (f : X → Y → Bool) {c₀ c₁ : ℕ} (hc₁ : 2 ≤ c₁)
    (C₀ : Fin c₀ → Finset X × Finset Y)
    (hC₀_mono : ∀ i, ∀ x ∈ (C₀ i).1, ∀ y ∈ (C₀ i).2, f x y = false)
    (hC₀_cov : ∀ x y, f x y = false → ∃ i, x ∈ (C₀ i).1 ∧ y ∈ (C₀ i).2)
    (C₁ : Fin c₁ → Finset X × Finset Y)
    (hC₁_mono : ∀ i, ∀ x ∈ (C₁ i).1, ∀ y ∈ (C₁ i).2, f x y = true)
    (hC₁_cov : ∀ x y, f x y = true → ∃ i, x ∈ (C₁ i).1 ∧ y ∈ (C₁ i).2) :
    (detCommComplexity f : ℝ) ≤
      (Real.logb 2 (c₁ : ℝ) + 5 / 2) * Real.logb 2 (c₀ + 1 : ℝ) + 2 := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  let b : ℕ := ⌈Real.logb 2 (c₁ : ℝ)⌉₊
  have hc₁_real_pos : (0 : ℝ) < c₁ := by positivity
  have hlog_c₁_ge_one : 1 ≤ Real.logb 2 (c₁ : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hc₁_real_pos]
    norm_num
    exact_mod_cast hc₁
  have hb_pos : 1 ≤ b := by
    have : (1 : ℝ) ≤ b := hlog_c₁_ge_one.trans (Nat.le_ceil _)
    exact_mod_cast this
  have hc₁_pow : c₁ ≤ 2 ^ b := by
    have hpow : (c₁ : ℝ) ≤ (2 : ℝ) ^ b := by
      calc (c₁ : ℝ) = (2 : ℝ) ^ Real.logb 2 (c₁ : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) hc₁_real_pos).symm
        _ ≤ (2 : ℝ) ^ (b : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
        _ = (2 : ℝ) ^ b := Real.rpow_natCast 2 b
    exact_mod_cast hpow
  set μ : ℝ := (b : ℝ) + 3 / 2
  have hμ_pos : 0 < μ := by dsimp [μ]; positivity
  have hlog_c₀_nonneg : 0 ≤ Real.logb 2 (c₀ + 1 : ℝ) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  let d : ℕ := ⌊μ * Real.logb 2 (c₀ + 1 : ℝ)⌋₊ + 2
  have hc₀_le_fib : c₀ ≤ fibCap b d := by
    have hd_sub : μ * Real.logb 2 (c₀ + 1 : ℝ) < (d : ℝ) - 1 := by
      dsimp [d]
      push_cast
      linarith [Nat.lt_floor_add_one (μ * Real.logb 2 (c₀ + 1 : ℝ))]
    have hexp_gt : Real.logb 2 (c₀ + 1 : ℝ) < ((d : ℝ) - 1) / μ :=
      (lt_div_iff₀ hμ_pos).mpr (by linarith)
    have hlt_fib : (c₀ + 1 : ℝ) < (fibCap b d + 1 : ℝ) := by
      calc (c₀ + 1 : ℝ)
          = (2 : ℝ) ^ Real.logb 2 (c₀ + 1 : ℝ) :=
            (Real.rpow_logb (by norm_num) (by norm_num) (by positivity)).symm
        _ < (2 : ℝ) ^ (((d : ℝ) - 1) / μ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_gt
        _ ≤ (fibCap b d + 1 : ℝ) := two_rpow_le_fibCap_succ hb_pos d
    have hlt_nat : c₀ + 1 < fibCap b d + 1 := by exact_mod_cast hlt_fib
    omega
  let rem₀ : Finset (Finset X × Finset Y) := Finset.univ.image C₀
  have hrem₀_card : #rem₀ ≤ fibCap b d :=
    (Finset.card_image_le.trans_eq (Finset.card_fin c₀)).trans hc₀_le_fib
  obtain ⟨p, hp_run, hp_depth⟩ :=
    protocol_of_covers_fibCap f (by omega) hc₁_pow C₁ hC₁_mono hC₁_cov d Finset.univ Finset.univ
      rem₀
      (fun Q hQ ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hQ
        exact hC₀_mono i)
      (fun x _ y _ hxy ↦ by
        obtain ⟨i, hxi, hyi⟩ := hC₀_cov x y hxy
        exact ⟨C₀ i, Finset.mem_image_of_mem C₀ (Finset.mem_univ i), hxi, hyi⟩)
      hrem₀_card
  let pFull : Protocol X Y Bool :=
    p.comap (fun x ↦ ⟨x, Finset.mem_univ x⟩) (fun y ↦ ⟨y, Finset.mem_univ y⟩)
  have hpFull_run : pFull.run = f := by
    funext x y
    simpa [pFull] using congrFun (congrFun hp_run ⟨x, Finset.mem_univ x⟩) ⟨y, Finset.mem_univ y⟩
  have hD_le_d : detCommComplexity f ≤ d := by
    have hle : Protocol.ecomplexityFun f ≤ (d : ℕ) :=
      Protocol.ecomplexityFun_le_iff.mpr ⟨pFull, hpFull_run, by simpa [pFull] using hp_depth⟩
    rw [← coe_detCommComplexity f] at hle
    exact_mod_cast hle
  have hb_lt : (b : ℝ) ≤ Real.logb 2 (c₁ : ℝ) + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  have hd_le : (d : ℝ) ≤ μ * Real.logb 2 (c₀ + 1 : ℝ) + 2 := by
    dsimp [d]
    push_cast
    linarith [Nat.floor_le (mul_nonneg hμ_pos.le hlog_c₀_nonneg)]
  calc (detCommComplexity f : ℝ)
      ≤ d := by exact_mod_cast hD_le_d
    _ ≤ μ * Real.logb 2 (c₀ + 1 : ℝ) + 2 := hd_le
    _ ≤ (Real.logb 2 (c₁ : ℝ) + 5 / 2) * Real.logb 2 (c₀ + 1 : ℝ) + 2 := by
        dsimp [μ]
        nlinarith

end FibonacciKN

section MainFKNN

private lemma trivial_protocol_bound_small_domain {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X → Y → Bool) (hM2 : 2 ≤ Fintype.card X * Fintype.card Y)
    (hL_le : Real.logb 2 (Fintype.card X * Fintype.card Y : ℝ) ≤ 128) :
    Real.sqrt (detCommComplexity f : ℝ) ≤
      2 + Real.logb 2 (Real.logb 2 (Fintype.card X * Fintype.card Y : ℝ)) := by
  set M_nat := Fintype.card X * Fintype.card Y
  set L : ℝ := Real.logb 2 (Fintype.card X * Fintype.card Y : ℝ)
  have hM_cast : (Fintype.card X * Fintype.card Y : ℝ) = (M_nat : ℝ) := (Nat.cast_mul _ _).symm
  have hM_pos : (0 : ℝ) < M_nat := by positivity
  have hL_ge_one : 1 ≤ L := by
    dsimp [L]
    rw [hM_cast, Real.le_logb_iff_rpow_le (by norm_num) hM_pos]
    norm_num
    exact_mod_cast hM2
  have hlogL_nonneg : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL_ge_one
  set s := min (Fintype.card X) (Fintype.card Y)
  have hs_pos : 1 ≤ s := by
    have hX_pos : 1 ≤ Fintype.card X := Nat.pos_of_mul_pos_right (zero_lt_two.trans_le hM2)
    have hY_pos : 1 ≤ Fintype.card Y := Nat.pos_of_mul_pos_left (zero_lt_two.trans_le hM2)
    exact le_min hX_pos hY_pos
  have hs_sq_le_M : s * s ≤ M_nat := by
    rcases min_cases (Fintype.card X) (Fintype.card Y) with ⟨hmin, hle⟩ | ⟨hmin, hle⟩
    · dsimp [s]; rw [hmin]; exact Nat.mul_le_mul_left _ hle
    · dsimp [s]; rw [hmin]; exact Nat.mul_le_mul_right _ hle.le
  have hD_le_clog : detCommComplexity f ≤ Nat.clog 2 s + 1 := by
    have hle : Protocol.ecomplexityFun f ≤ (Nat.clog 2 s + 1 : ℕ) := by
      rcases min_cases (Fintype.card X) (Fintype.card Y) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · dsimp [s]; rw [hmin]; exact Protocol.ecomplexityFun_le_clog_card_succ f
      · dsimp [s]; rw [hmin]; exact Protocol.ecomplexityFun_le_clog_card_succ_right f
    rw [← coe_detCommComplexity f] at hle
    exact_mod_cast hle
  suffices hsq : (detCommComplexity f : ℝ) ≤ (2 + Real.logb 2 L) ^ 2 by
    exact Real.sqrt_le_iff.mpr ⟨by linarith, hsq⟩
  rcases eq_or_lt_of_le hs_pos with hs1 | hs_gt1
  · -- `min(|X|, |Y|) = 1` implies `clog 2 1 + 1 = 1 ≤ 4 ≤ (2 + log₂ L)²`
    have hD1 : detCommComplexity f ≤ 1 := by simpa [← hs1] using hD_le_clog
    have hD1_real : (detCommComplexity f : ℝ) ≤ 1 := by exact_mod_cast hD1
    nlinarith
  · -- `s ≥ 2`, so `M ≥ 4` and `L ≥ 2`
    have hM4 : 4 ≤ M_nat := by nlinarith
    have hL2 : 2 ≤ L := by
      dsimp [L]
      rw [hM_cast, Real.le_logb_iff_rpow_le (by norm_num) hM_pos]
      norm_num
      exact_mod_cast hM4
    have hlogL_ge : ∀ a b : ℝ, 0 < a → (2 : ℝ) ^ b ≤ a → b ≤ Real.logb 2 a := fun a b ha hpow ↦
      (Real.le_logb_iff_rpow_le (by norm_num) ha).mpr hpow
    have hD_of_L_le : ∀ k : ℕ, L ≤ 2 * k → detCommComplexity f ≤ k + 1 := by
      intro k hk
      have hs_le_pow : s ≤ 2 ^ k := by
        have hM_le : (M_nat : ℝ) ≤ (2 : ℝ) ^ (2 * k : ℝ) := by
          calc (M_nat : ℝ) = (2 : ℝ) ^ L := by
                dsimp [L]
                rw [hM_cast, Real.rpow_logb (by norm_num) (by norm_num) hM_pos]
            _ ≤ (2 : ℝ) ^ (2 * k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk
        have hs_sq_real : ((s : ℝ) ^ 2) ≤ ((2 : ℝ) ^ k) ^ 2 := by
          have h1 : ((s : ℝ) ^ 2) ≤ M_nat := by
            rw [sq]
            exact_mod_cast hs_sq_le_M
          have h2 : (2 : ℝ) ^ (2 * k : ℝ) = ((2 : ℝ) ^ k) ^ 2 := by
            rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast, Real.rpow_ofNat]
          linarith
        have hs_real : (s : ℝ) ≤ (2 : ℝ) ^ k :=
          le_of_sq_le_sq hs_sq_real (by positivity)
        exact_mod_cast hs_real
      exact hD_le_clog.trans (Nat.add_le_add_right (Nat.clog_le_of_le_pow hs_le_pow) 1)
    rcases le_or_gt L 4 with hL | hL
    · have hD : (detCommComplexity f : ℝ) ≤ 3 := by
        exact_mod_cast hD_of_L_le 2 (by norm_num; linarith)
      have hl : 1 ≤ Real.logb 2 L := hlogL_ge L 1 (by positivity) (by norm_num; exact hL2)
      nlinarith
    rcases le_or_gt L 8 with hL8 | hL8
    · have hD : (detCommComplexity f : ℝ) ≤ 5 := by
        exact_mod_cast hD_of_L_le 4 (by norm_num; linarith)
      have hl : 2 ≤ Real.logb 2 L := hlogL_ge L 2 (by positivity) (by norm_num; linarith)
      nlinarith
    rcases le_or_gt L 16 with hL16 | hL16
    · have hD : (detCommComplexity f : ℝ) ≤ 9 := by
        exact_mod_cast hD_of_L_le 8 (by norm_num; linarith)
      have hl : 3 ≤ Real.logb 2 L := hlogL_ge L 3 (by positivity) (by norm_num; linarith)
      nlinarith
    rcases le_or_gt L 32 with hL32 | hL32
    · have hD : (detCommComplexity f : ℝ) ≤ 17 := by
        exact_mod_cast hD_of_L_le 16 (by norm_num; linarith)
      have hl : 4 ≤ Real.logb 2 L := hlogL_ge L 4 (by positivity) (by norm_num; linarith)
      nlinarith
    rcases le_or_gt L 64 with hL64 | hL64
    · have hD : (detCommComplexity f : ℝ) ≤ 33 := by
        exact_mod_cast hD_of_L_le 32 (by norm_num; linarith)
      have hl : 5 ≤ Real.logb 2 L := hlogL_ge L 5 (by positivity) (by norm_num; linarith)
      nlinarith
    rcases le_or_gt L 96 with hL96 | hL96
    · have hD : (detCommComplexity f : ℝ) ≤ 49 := by
        exact_mod_cast hD_of_L_le 48 (by norm_num; linarith)
      have hl : 6 ≤ Real.logb 2 L := hlogL_ge L 6 (by positivity) (by norm_num; linarith)
      nlinarith
    · have hD : (detCommComplexity f : ℝ) ≤ 65 := by
        exact_mod_cast hD_of_L_le 64 (by norm_num; linarith)
      have hl : (13 / 2 : ℝ) ≤ Real.logb 2 L := by
        rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
        have hsq13 : ((2 : ℝ) ^ (13 / 2 : ℝ)) ^ 2 ≤ L ^ 2 := by
          have hpow13 : ((2 : ℝ) ^ (13 / 2 : ℝ)) ^ 2 = 8192 := by
            rw [← Real.rpow_ofNat, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          rw [hpow13]
          nlinarith
        exact le_of_sq_le_sq hsq13 (by positivity)
      nlinarith

private lemma sqrt_le_of_cover_bounds {D M L α₀ α₁ : ℝ} {c₀ c₁ : ℕ}
    (hc₁_pos : 1 ≤ c₁) (hα₀_ge2 : 2 ≤ α₀) (hα₁_ge2 : 2 ≤ α₁) (hL_big : 128 < L)
    (hlog_sum_ge2 : 2 ≤ Real.logb 2 (α₀ + α₁))
    (hM_eq : Real.log M = Real.log 2 * L)
    (hc₀_bound : (c₀ + 1 : ℝ) ≤ α₀ * (Real.log M - Real.log α₀ + 1) + 2)
    (hc₁_bound : (c₁ + 1 : ℝ) ≤ α₁ * (Real.log M - Real.log α₁ + 1) + 2)
    (hD_kn : D ≤ (Real.logb 2 (c₁ : ℝ) + 5 / 2) * Real.logb 2 (c₀ + 1 : ℝ) + 2) :
    Real.sqrt D ≤ Real.logb 2 (α₀ + α₁) + Real.logb 2 L := by
  have hln2_lt : Real.log 2 < 6932 / 10000 := Real.log_two_lt_d9.trans (by norm_num)
  have hln2_gt : (3 / 5 : ℝ) < Real.log 2 := by
    have h15 : Real.exp (1 / 5 : ℝ) ≤ 5 / 4 := by
      have h := Real.add_one_le_exp (-1 / 5 : ℝ)
      have hpos := Real.exp_pos (1 / 5 : ℝ)
      have hmul : Real.exp (1 / 5 : ℝ) * Real.exp (-1 / 5 : ℝ) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have h35 : Real.exp (3 / 5 : ℝ) < 2 := by
      have heq : Real.exp (3 / 5 : ℝ) = Real.exp (1 / 5 : ℝ) ^ 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [heq]
      calc Real.exp (1 / 5 : ℝ) ^ 3
          ≤ (5 / 4 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos _).le h15 3
        _ < 2 := by norm_num
    exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr h35
  have hML : Real.log M ≤ (6932 / 10000 : ℝ) * L :=
    hM_eq.trans_le (mul_le_mul_of_nonneg_right hln2_lt.le (by linarith))
  have hc₀_705 : (c₀ + 1 : ℝ) ≤ (705 / 1000 : ℝ) * α₀ * L := by
    have hlogα₀ : Real.log 2 ≤ Real.log α₀ := Real.log_le_log (by norm_num) hα₀_ge2
    have h1 : Real.log M - Real.log α₀ + 1 ≤ (6932 / 10000 : ℝ) * L + (2 / 5 : ℝ) := by linarith
    have h2 : α₀ * (Real.log M - Real.log α₀ + 1) ≤ α₀ * ((6932 / 10000 : ℝ) * L + 2 / 5) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (0 : ℝ) ≤ (α₀ - 2) * (L - 128) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hc₁_705 : (c₁ + 1 : ℝ) ≤ (705 / 1000 : ℝ) * α₁ * L := by
    have hlogα₁ : Real.log 2 ≤ Real.log α₁ := Real.log_le_log (by norm_num) hα₁_ge2
    have h1 : Real.log M - Real.log α₁ + 1 ≤ (6932 / 10000 : ℝ) * L + (2 / 5 : ℝ) := by linarith
    have h2 : α₁ * (Real.log M - Real.log α₁ + 1) ≤ α₁ * ((6932 / 10000 : ℝ) * L + 2 / 5) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    have h4 : (0 : ℝ) ≤ (α₁ - 2) * (L - 128) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  set X_tgt : ℝ := Real.logb 2 (α₀ + α₁) + Real.logb 2 L
  have hlogL_gt7 : 7 < Real.logb 2 L := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)]
    norm_num
    exact hL_big
  have hX_gt9 : 9 < X_tgt := by dsimp [X_tgt]; linarith
  have hprod_c : (c₀ + 1 : ℝ) * (c₁ + 1 : ℝ) ≤ (1 / 8 : ℝ) * ((α₀ + α₁) * L) ^ 2 := by
    have hamgm : α₀ * α₁ ≤ (1 / 4 : ℝ) * (α₀ + α₁) ^ 2 := by
      have hsq : 0 ≤ (α₀ - α₁) ^ 2 := sq_nonneg (α₀ - α₁)
      linarith [show (α₀ + α₁) ^ 2 - (α₀ - α₁) ^ 2 = 4 * (α₀ * α₁) by ring]
    calc (c₀ + 1 : ℝ) * (c₁ + 1 : ℝ)
        ≤ ((705 / 1000 : ℝ) * α₀ * L) * ((705 / 1000 : ℝ) * α₁ * L) :=
          mul_le_mul hc₀_705 hc₁_705 (by positivity) (by positivity)
      _ = (497025 / 1000000 : ℝ) * (α₀ * α₁) * L ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ((1 / 4 : ℝ) * (α₀ + α₁) ^ 2) * L ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg L)
          exact mul_le_mul (by norm_num) hamgm (by positivity) (by norm_num)
      _ = (1 / 8 : ℝ) * ((α₀ + α₁) * L) ^ 2 := by ring
  have hlog_prod : Real.logb 2 (c₀ + 1 : ℝ) + Real.logb 2 (c₁ + 1 : ℝ) ≤ 2 * X_tgt - 3 := by
    rw [← Real.logb_mul (by positivity) (by positivity)]
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hprod_c
    have h2 : Real.logb 2 ((1 / 8 : ℝ) * ((α₀ + α₁) * L) ^ 2) = 2 * X_tgt - 3 := by
      rw [Real.logb_mul (by norm_num) (by positivity),
        Real.logb_pow, Real.logb_mul (by positivity) (by positivity)]
      have h8 : Real.logb 2 (1 / 8 : ℝ) = -3 := by
        have : (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) := by norm_num
        rw [this, Real.logb_rpow (by norm_num) (by norm_num)]
      rw [h8]
      dsimp [X_tgt]
      ring
    linarith
  set U : ℝ := Real.logb 2 (c₁ : ℝ) + 5 / 2
  set V : ℝ := Real.logb 2 (c₀ + 1 : ℝ)
  have hU_le : U ≤ Real.logb 2 (c₁ + 1 : ℝ) + 5 / 2 := by
    dsimp [U]
    linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (by positivity) (by linarith : (c₁ : ℝ) ≤ c₁ + 1)]
  have hUV_sum : U + V ≤ 2 * X_tgt - 1 / 2 := by linarith
  have hUV_prod : 4 * (U * V) ≤ (U + V) ^ 2 := by
    have hsq : 0 ≤ (U - V) ^ 2 := sq_nonneg (U - V)
    linarith [show (U + V) ^ 2 - (U - V) ^ 2 = 4 * (U * V) by ring]
  have hU_nonneg : 0 ≤ U := by
    dsimp [U]
    linarith [Real.logb_nonneg (by norm_num : (1 : ℝ) < 2)
      (by exact_mod_cast hc₁_pos : (1 : ℝ) ≤ c₁)]
  have hV_nonneg : 0 ≤ V := Real.logb_nonneg (by norm_num) (by linarith)
  have hUV_nonneg : 0 ≤ U + V := by linarith
  have hD_lt_Xsq : D ≤ X_tgt ^ 2 := by
    have hsq_le : (U + V) ^ 2 ≤ (2 * X_tgt - 1 / 2) ^ 2 :=
      pow_le_pow_left₀ hUV_nonneg hUV_sum 2
    have hexp : (2 * X_tgt - 1 / 2) ^ 2 = 4 * X_tgt ^ 2 - 2 * X_tgt + 1 / 4 := by ring
    linarith
  exact Real.sqrt_le_iff.mpr ⟨by linarith, hD_lt_Xsq⟩

/-- **Theorem 1 (Feder–Kushilevitz–Naor–Nisan Direct-Sum Bound)** (`main.tex`, lines 31–33): for
any `f : X → Y → Bool` on finite input types with `2 ≤ |X| · |Y|` and any
`n : ℕ`,
`D(f^n) ≥ log₂ C(f^n) ≥ n · (√D(f) - log₂ log₂(|X| · |Y|))`. -/
theorem thm1_fknn {X Y : Type*} [Fintype X] [Fintype Y] (f : X → Y → Bool) (n : ℕ)
    (hcard : 2 ≤ Fintype.card X * Fintype.card Y) :
    (n : ℝ) *
        (Real.sqrt (detCommComplexity f : ℝ) -
          Real.logb 2 (Real.logb 2 (Fintype.card X * Fintype.card Y : ℝ))) ≤
      Real.logb 2 (rectCoverNumber (directProduct f n) : ℝ) ∧
      Real.logb 2 (rectCoverNumber (directProduct f n) : ℝ) ≤
        (detCommComplexity (directProduct f n) : ℝ) := by
  have hX_pos : 0 < Fintype.card X := Nat.pos_of_mul_pos_right (zero_lt_two.trans_le hcard)
  have hY_pos : 0 < Fintype.card Y := Nat.pos_of_mul_pos_left (zero_lt_two.trans_le hcard)
  have : Nonempty X := Fintype.card_pos_iff.mp hX_pos
  have : Nonempty Y := Fintype.card_pos_iff.mp hY_pos
  refine ⟨?_, logb_rectCoverNumber_le_detCommComplexity (directProduct f n)⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h1 : 1 ≤ rectCoverNumber (directProduct f 0) :=
      monochromaticCoverNumber_toNat_pos (directProduct f 0)
    simp only [Nat.cast_zero, zero_mul]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h1)
  · classical
    set M_nat := Fintype.card X * Fintype.card Y
    set M : ℝ := Fintype.card X * Fintype.card Y
    have hM_eq : M = (M_nat : ℝ) := (Nat.cast_mul _ _).symm
    set L : ℝ := Real.logb 2 M
    have hM_pos : 0 < M := by rw [hM_eq]; positivity
    have hL_ge_one : 1 ≤ L := by
      dsimp [L]
      rw [Real.le_logb_iff_rpow_le (by norm_num) hM_pos, hM_eq]
      norm_num
      exact_mod_cast hcard
    have hlogL_nonneg : 0 ≤ Real.logb 2 L := Real.logb_nonneg (by norm_num) hL_ge_one
    set Cn := rectCoverNumber (directProduct f n)
    have hCn_pos_nat : 1 ≤ Cn := monochromaticCoverNumber_toNat_pos (directProduct f n)
    have hCn_pos : (0 : ℝ) < Cn := by exact_mod_cast hCn_pos_nat
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    suffices hper_coord :
        Real.sqrt (detCommComplexity f : ℝ) - Real.logb 2 L ≤ Real.logb 2 (Cn : ℝ) / (n : ℝ) by
      exact (le_div_iff₀' (by positivity)).mp hper_coord
    have hlogCn_nonneg : 0 ≤ Real.logb 2 (Cn : ℝ) / (n : ℝ) :=
      div_nonneg (Real.logb_nonneg (by norm_num) (by exact_mod_cast hCn_pos_nat)) (by positivity)
    let Z₀ : Finset (X × Y) := Finset.univ.filter fun p ↦ f p.1 p.2 = false
    let Z₁ : Finset (X × Y) := Finset.univ.filter fun p ↦ f p.1 p.2 = true
    by_cases hZ₀ : Z₀.Nonempty
    · by_cases hZ₁ : Z₁.Nonempty
      · -- Non-constant `f`: extract dual witnesses for `false` and `true`
        obtain ⟨S₀, K₀, hK₀_pos, hα₀_ge1, hS₀_col, hS₀_rect, hrect₀⟩ :=
          exists_worst_subset_witness f false hZ₀
        obtain ⟨S₁, K₁, hK₁_pos, hα₁_ge1, hS₁_col, hS₁_rect, hrect₁⟩ :=
          exists_worst_subset_witness f true hZ₁
        set α₀ : ℝ := (#S₀ : ℝ) / (K₀ : ℝ)
        set α₁ : ℝ := (#S₁ : ℝ) / (K₁ : ℝ)
        let Sfn : Bool → Finset (X × Y) := fun b ↦ cond b S₁ S₀
        let Kfn : Bool → ℕ := fun b ↦ cond b K₁ K₀
        have hpow_le_Cn : (α₀ + α₁) ^ n ≤ (Cn : ℝ) :=
          alpha_sum_pow_le_rectCoverNumber_directProduct f Sfn Kfn
            (fun b ↦ by cases b <;> assumption)
            (fun b ↦ by cases b <;> assumption)
            (fun b ↦ by cases b <;> assumption) n
        have hlog_alpha_le : Real.logb 2 (α₀ + α₁) ≤ Real.logb 2 (Cn : ℝ) / (n : ℝ) := by
          rw [le_div_iff₀' (by positivity), ← Real.logb_pow]
          exact Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow_le_Cn
        suffices hsqrt_le :
            Real.sqrt (detCommComplexity f : ℝ) ≤ Real.logb 2 (α₀ + α₁) + Real.logb 2 L by
          linarith
        -- Case split on whether either `α_z < 2`
        by_cases hsmall : α₀ < 2 ∨ α₁ < 2
        · rcases lt_or_ge α₀ 2 with hα₀_lt2 | hα₀_ge2
          · obtain ⟨A₀, B₀, hiff₀⟩ :=
              single_rect_of_alpha_lt_two f false (by linarith) hα₀_lt2 hrect₀
            rcases lt_or_ge α₁ 2 with hα₁_lt2 | hα₁_ge2
            · -- Both `α₀ < 2` and `α₁ < 2`: `D(f) ≤ 1`
              obtain ⟨A₁, B₁, hiff₁⟩ :=
                single_rect_of_alpha_lt_two f true (by linarith) hα₁_lt2 hrect₁
              have hdisj_or : Disjoint A₀ A₁ ∨ Disjoint B₀ B₁ := by
                by_contra hnot
                push Not at hnot
                obtain ⟨hnotA, hnotB⟩ := hnot
                obtain ⟨x, hx0, hx1⟩ := Finset.not_disjoint_iff.mp hnotA
                obtain ⟨y, hy0, hy1⟩ := Finset.not_disjoint_iff.mp hnotB
                have hf0 := (hiff₀ x y).mpr ⟨hx0, hy0⟩
                have hf1 := (hiff₁ x y).mpr ⟨hx1, hy1⟩
                exact Bool.false_ne_true (hf0.symm.trans hf1)
              have hD1 : detCommComplexity f ≤ 1 := by
                have hle : Protocol.ecomplexityFun f ≤ (1 : ℕ) := by
                  rcases hdisj_or with hdisjA | hdisjB
                  · refine Protocol.ecomplexityFun_le_iff.mpr
                      ⟨.alice (fun x ↦ decide (x ∈ A₁)) (.output false) (.output true), ?_,
                        by simp⟩
                    funext x y
                    cases hval : f x y
                    · have hx0 := ((hiff₀ x y).mp hval).1
                      have hx1 : x ∉ A₁ := Finset.disjoint_left.mp hdisjA hx0
                      simp [hx1]
                    · have hx1 := ((hiff₁ x y).mp hval).1
                      simp [hx1]
                  · refine Protocol.ecomplexityFun_le_iff.mpr
                      ⟨.bob (fun y ↦ decide (y ∈ B₁)) (.output false) (.output true), ?_,
                        by simp⟩
                    funext x y
                    cases hval : f x y
                    · have hy0 := ((hiff₀ x y).mp hval).2
                      have hy1 : y ∉ B₁ := Finset.disjoint_left.mp hdisjB hy0
                      simp [hy1]
                    · have hy1 := ((hiff₁ x y).mp hval).2
                      simp [hy1]
                rw [← coe_detCommComplexity f] at hle
                exact_mod_cast hle
              have hsqrt1 : Real.sqrt (detCommComplexity f : ℝ) ≤ 1 :=
                Real.sqrt_le_one.mpr (by exact_mod_cast hD1)
              have hlog2 : 1 ≤ Real.logb 2 (α₀ + α₁) := by
                rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
                norm_num
                linarith
              linarith
            · -- `α₀ < 2 ≤ α₁`: `D(f) ≤ 2` and `α₀ + α₁ ≥ 3`
              have hD2 : detCommComplexity f ≤ 2 := by
                let p : Protocol X Y Bool :=
                  .alice (fun x ↦ decide (x ∈ A₀)) (.output true)
                    (.bob (fun y ↦ decide (y ∈ B₀)) (.output true) (.output false))
                have hrun : p.run = f := by
                  funext x y
                  cases hval : f x y
                  · obtain ⟨hx, hy⟩ := (hiff₀ x y).mp hval
                    simp [p, hx, hy]
                  · have hnot : ¬(x ∈ A₀ ∧ y ∈ B₀) := fun h ↦
                      Bool.false_ne_true (((hiff₀ x y).mpr h).symm.trans hval)
                    by_cases hx : x ∈ A₀
                    · have hy : y ∉ B₀ := fun hy ↦ hnot ⟨hx, hy⟩
                      simp [p, hx, hy]
                    · simp [p, hx]
                have hle : Protocol.ecomplexityFun f ≤ (2 : ℕ) :=
                  Protocol.ecomplexityFun_le_iff.mpr ⟨p, hrun, by simp [p]⟩
                rw [← coe_detCommComplexity f] at hle
                exact_mod_cast hle
              have hsqrt_le_32 : Real.sqrt (detCommComplexity f : ℝ) ≤ 3 / 2 :=
                Real.sqrt_le_iff.mpr ⟨by norm_num, by
                  have : (detCommComplexity f : ℝ) ≤ 2 := by exact_mod_cast hD2
                  linarith⟩
              have hlog_ge_32 : (3 / 2 : ℝ) ≤ Real.logb 2 (α₀ + α₁) := by
                rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
                have hsq8 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (α₀ + α₁) ^ 2 := by
                  have hp : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
                    rw [← Real.rpow_ofNat, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                    norm_num
                  rw [hp]
                  nlinarith
                exact le_of_sq_le_sq hsq8 (by linarith)
              linarith
          · -- `2 ≤ α₀` and `α₁ < 2`: `D(f) ≤ 2` and `α₀ + α₁ ≥ 3`
            have hα₁_lt2 : α₁ < 2 := hsmall.resolve_left (not_lt.mpr hα₀_ge2)
            obtain ⟨A₁, B₁, hiff₁⟩ :=
              single_rect_of_alpha_lt_two f true (by linarith) hα₁_lt2 hrect₁
            have hD2 : detCommComplexity f ≤ 2 := by
              let p : Protocol X Y Bool :=
                .alice (fun x ↦ decide (x ∈ A₁)) (.output false)
                  (.bob (fun y ↦ decide (y ∈ B₁)) (.output false) (.output true))
              have hrun : p.run = f := by
                funext x y
                cases hval : f x y
                · have hnot : ¬(x ∈ A₁ ∧ y ∈ B₁) := fun h ↦
                    Bool.false_ne_true (hval.symm.trans ((hiff₁ x y).mpr h))
                  by_cases hx : x ∈ A₁
                  · have hy : y ∉ B₁ := fun hy ↦ hnot ⟨hx, hy⟩
                    simp [p, hx, hy]
                  · simp [p, hx]
                · obtain ⟨hx, hy⟩ := (hiff₁ x y).mp hval
                  simp [p, hx, hy]
              have hle : Protocol.ecomplexityFun f ≤ (2 : ℕ) :=
                Protocol.ecomplexityFun_le_iff.mpr ⟨p, hrun, by simp [p]⟩
              rw [← coe_detCommComplexity f] at hle
              exact_mod_cast hle
            have hsqrt_le_32 : Real.sqrt (detCommComplexity f : ℝ) ≤ 3 / 2 :=
              Real.sqrt_le_iff.mpr ⟨by norm_num, by
                have : (detCommComplexity f : ℝ) ≤ 2 := by exact_mod_cast hD2
                linarith⟩
            have hlog_ge_32 : (3 / 2 : ℝ) ≤ Real.logb 2 (α₀ + α₁) := by
              rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
              have hsq8 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ (α₀ + α₁) ^ 2 := by
                have hp : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
                  rw [← Real.rpow_ofNat, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
                  norm_num
                rw [hp]
                nlinarith
              exact le_of_sq_le_sq hsq8 (by linarith)
            linarith
        · -- Both `α₀ ≥ 2` and `α₁ ≥ 2`
          push Not at hsmall
          obtain ⟨hα₀_ge2, hα₁_ge2⟩ := hsmall
          have hlog_sum_ge2 : 2 ≤ Real.logb 2 (α₀ + α₁) := by
            rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]
            norm_num
            linarith
          rcases le_or_gt L 128 with hL_small | hL_big
          · have htriv := trivial_protocol_bound_small_domain f hcard hL_small
            linarith
          · -- Large domain `L > 128`: apply greedy cover + Fibonacci KN Theorem 2.11
            have hα₀_le_M : α₀ ≤ M := by
              have h1 : #S₀ ≤ M_nat :=
                S₀.card_le_univ.trans_eq (by simp [M_nat, Fintype.card_prod])
              have h2 : (#S₀ : ℝ) ≤ M := by rw [hM_eq]; exact_mod_cast h1
              calc α₀ = (#S₀ : ℝ) / (K₀ : ℝ) := rfl
                _ ≤ #S₀ := div_le_self (by positivity) (by exact_mod_cast hK₀_pos)
                _ ≤ M := h2
            have hα₁_le_M : α₁ ≤ M := by
              have h1 : #S₁ ≤ M_nat :=
                S₁.card_le_univ.trans_eq (by simp [M_nat, Fintype.card_prod])
              have h2 : (#S₁ : ℝ) ≤ M := by rw [hM_eq]; exact_mod_cast h1
              calc α₁ = (#S₁ : ℝ) / (K₁ : ℝ) := rfl
                _ ≤ #S₁ := div_le_self (by positivity) (by exact_mod_cast hK₁_pos)
                _ ≤ M := h2
            obtain ⟨c₀, C₀, hc₀_pos, hc₀_bound, hC₀_mono, hC₀_cov⟩ :=
              exists_z_cover_bound f false hα₀_ge2 hα₀_le_M hrect₀
            obtain ⟨c₁, C₁, hc₁_pos, hc₁_bound, hC₁_mono, hC₁_cov⟩ :=
              exists_z_cover_bound f true hα₁_ge2 hα₁_le_M hrect₁
            -- If `c₁ = 1`, `f⁻¹(true) = (C₁ 0).1 ×ˢ (C₁ 0).2` gives `D(f) ≤ 2` immediately!
            rcases eq_or_lt_of_le hc₁_pos with hc₁_eq1 | hc₁_gt1
            · let i₀ : Fin c₁ := ⟨0, by omega⟩
              let p : Protocol X Y Bool :=
                .alice (fun x ↦ decide (x ∈ (C₁ i₀).1)) (.output false)
                  (.bob (fun y ↦ decide (y ∈ (C₁ i₀).2)) (.output false) (.output true))
              have hrun : p.run = f := by
                funext x y
                cases hval : f x y
                · have hnot : ¬(x ∈ (C₁ i₀).1 ∧ y ∈ (C₁ i₀).2) := fun ⟨hx, hy⟩ ↦
                    Bool.false_ne_true (hval.symm.trans (hC₁_mono i₀ x hx y hy))
                  by_cases hx : x ∈ (C₁ i₀).1
                  · have hy : y ∉ (C₁ i₀).2 := fun hy ↦ hnot ⟨hx, hy⟩
                    simp [p, hx, hy]
                  · simp [p, hx]
                · obtain ⟨i, hx, hy⟩ := hC₁_cov x y hval
                  have hi : i = i₀ := Fin.ext (by omega)
                  subst hi
                  simp [p, hx, hy]
              have hD2 : (detCommComplexity f : ℝ) ≤ 2 := by
                have hle : Protocol.ecomplexityFun f ≤ (2 : ℕ) :=
                  Protocol.ecomplexityFun_le_iff.mpr ⟨p, hrun, by simp [p]⟩
                rw [← coe_detCommComplexity f] at hle
                exact_mod_cast hle
              have hsqrt2 : Real.sqrt (detCommComplexity f : ℝ) ≤ 2 :=
                Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
              linarith
            · -- `2 ≤ c₁`: combine `detCommComplexity_le_of_covers` with AM-GM
              have hD_kn :=
                detCommComplexity_le_of_covers f hc₁_gt1 C₀ hC₀_mono hC₀_cov C₁ hC₁_mono hC₁_cov
              have hlogM_eq : Real.log M = Real.log 2 * L := by
                dsimp [L]
                rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
              exact sqrt_le_of_cover_bounds hc₁_pos hα₀_ge2 hα₁_ge2 hL_big hlog_sum_ge2
                hlogM_eq hc₀_bound hc₁_bound hD_kn
      · -- `Z₁ = ∅`: `f` is identically `false`, so `D(f) = 0`
        have hf_false : f = fun _ _ ↦ false := by
          funext x y
          cases hval : f x y
          · rfl
          · exfalso
            exact hZ₁ ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩⟩
        have hD0 : detCommComplexity f = 0 := by
          have hle : Protocol.ecomplexityFun f ≤ (0 : ℕ) :=
            Protocol.ecomplexityFun_le_iff.mpr ⟨.output false, by funext x y; simp [hf_false],
              by simp⟩
          rw [← coe_detCommComplexity f] at hle
          have : detCommComplexity f ≤ 0 := by exact_mod_cast hle
          omega
        simp only [hD0, Nat.cast_zero, Real.sqrt_zero]
        linarith
    · -- `Z₀ = ∅`: `f` is identically `true`, so `D(f) = 0`
      have hf_true : f = fun _ _ ↦ true := by
        funext x y
        cases hval : f x y
        · exfalso
          exact hZ₀ ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩⟩
        · rfl
      have hD0 : detCommComplexity f = 0 := by
        have hle : Protocol.ecomplexityFun f ≤ (0 : ℕ) :=
          Protocol.ecomplexityFun_le_iff.mpr ⟨.output true, by funext x y; simp [hf_true],
            by simp⟩
        rw [← coe_detCommComplexity f] at hle
        have : detCommComplexity f ≤ 0 := by exact_mod_cast hle
        omega
      simp only [hD0, Nat.cast_zero, Real.sqrt_zero]
      linarith

/-- **Corollary 2** (`main.tex`, lines 38–40): for every Boolean function `f : X → Y → Bool` on
finite nonempty domains and every `n : ℕ`,
`D(f^n) ≥ n · (√D(f) - log₂ rk(f) - 1)`. -/
theorem cor2_directProduct_rank {X Y : Type*} [Finite X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (f : X → Y → Bool) (n : ℕ) :
    (n : ℝ) * (Real.sqrt (detCommComplexity f : ℝ) - Real.logb 2 (signRank f : ℝ) - 1) ≤
      (detCommComplexity (directProduct f n) : ℝ) := by
  classical
  let := Fintype.ofFinite X
  -- Deduplicate identical rows and columns (`main.tex`, line 36)
  let Rows : Finset (Y → Bool) := Finset.univ.image f
  let repX (r : Rows) : X := (Finset.mem_image.mp r.2).choose
  have hrepX : ∀ r : Rows, f (repX r) = r.1 := fun r ↦ (Finset.mem_image.mp r.2).choose_spec.2
  let projX (x : X) : Rows := ⟨f x, Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
  let f₁ : Rows → Y → Bool := fun r y ↦ f (repX r) y
  let Cols : Finset (Rows → Bool) := Finset.univ.image fun y r ↦ f₁ r y
  let repY (c : Cols) : Y := (Finset.mem_image.mp c.2).choose
  have hrepY : ∀ c : Cols, (fun r ↦ f₁ r (repY c)) = c.1 :=
    fun c ↦ (Finset.mem_image.mp c.2).choose_spec.2
  let projY (y : Y) : Cols := ⟨fun r ↦ f₁ r y, Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩
  let fDedup : Rows → Cols → Bool := fun r c ↦ f (repX r) (repY c)
  have hf_factor : f = fun x y ↦ fDedup (projX x) (projY y) := by
    funext x y
    have h1 : f₁ (projX x) (repY (projY y)) = f₁ (projX x) y :=
      congrFun (hrepY (projY y)) (projX x)
    have h2 : f₁ (projX x) y = f x y := congrFun (hrepX (projX x)) y
    exact (h1.trans h2).symm
  have hD_eq : detCommComplexity f = detCommComplexity fDedup := by
    apply congrArg ENat.toNat
    apply le_antisymm
    · conv_lhs => rw [hf_factor]
      exact Protocol.ecomplexityFun_comap_le fDedup projX projY
    · exact Protocol.ecomplexityFun_comap_le f repX repY
  have hDn_eq : detCommComplexity (directProduct f n) =
      detCommComplexity (directProduct fDedup n) := by
    apply congrArg ENat.toNat
    apply le_antisymm
    · have hfn : directProduct f n =
          fun x y ↦ directProduct fDedup n (fun i ↦ projX (x i)) (fun i ↦ projY (y i)) := by
        funext x y i
        exact congrFun (congrFun hf_factor (x i)) (y i)
      conv_lhs => rw [hfn]
      exact Protocol.ecomplexityFun_comap_le (directProduct fDedup n)
        (fun (x : Fin n → X) i ↦ projX (x i)) (fun (y : Fin n → Y) i ↦ projY (y i))
    · exact Protocol.ecomplexityFun_comap_le (directProduct f n)
        (fun (r : Fin n → Rows) i ↦ repX (r i)) (fun (c : Fin n → Cols) i ↦ repY (c i))
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  have : Nonempty Rows := ⟨projX x₀⟩
  have : Nonempty Cols := ⟨projY y₀⟩
  have hr_pos_nat : 1 ≤ signRank f := one_le_signRank f
  have hr_pos : (0 : ℝ) < signRank f := by exact_mod_cast hr_pos_nat
  have hlog_r_nonneg : 0 ≤ Real.logb 2 (signRank f : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hr_pos_nat)
  rcases lt_or_ge (Fintype.card Rows * Fintype.card Cols) 2 with hcard1 | hcard2
  · -- `|Rows| * |Cols| ≤ 1`: `fDedup` is constant, so `D(f) = 0`
    have hR1 : Fintype.card Rows ≤ 1 := by
      have : 0 < Fintype.card Cols := Fintype.card_pos
      nlinarith
    have hC1 : Fintype.card Cols ≤ 1 := by
      have : 0 < Fintype.card Rows := Fintype.card_pos
      nlinarith
    have hsubR : Subsingleton Rows := Fintype.card_le_one_iff_subsingleton.mp hR1
    have hsubC : Subsingleton Cols := Fintype.card_le_one_iff_subsingleton.mp hC1
    have hD0 : detCommComplexity fDedup = 0 := by
      have hle : Protocol.ecomplexityFun fDedup ≤ (0 : ℕ) :=
        Protocol.ecomplexityFun_le_iff.mpr ⟨.output (fDedup (projX x₀) (projY y₀)),
          by
            funext r c
            simp [Subsingleton.elim r (projX x₀), Subsingleton.elim c (projY y₀)],
          by simp⟩
      rw [← coe_detCommComplexity fDedup] at hle
      have : detCommComplexity fDedup ≤ 0 := by exact_mod_cast hle
      omega
    rw [hD_eq, hD0]
    simp only [Nat.cast_zero, Real.sqrt_zero, zero_sub]
    have hneg : (n : ℝ) * (-Real.logb 2 (signRank f : ℝ) - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact hneg.trans (by positivity)
  · -- `2 ≤ |Rows| * |Cols| ≤ 2 ^ (2 * rk(f))`: apply Theorem 1 to `fDedup`
    have hf₁_rank : signRank f₁ ≤ signRank f := by
      let π : (X → ℝ) →ₗ[ℝ] (Rows → ℝ) := LinearMap.funLeft ℝ ℝ repX
      have hrange : LinearMap.range (signMatrix ℝ f₁).mulVecLin =
          (LinearMap.range (signMatrix ℝ f).mulVecLin).map π := by
        ext v
        simp only [LinearMap.mem_range, Submodule.mem_map]
        exact ⟨fun ⟨u, hu⟩ ↦ ⟨(signMatrix ℝ f).mulVecLin u, ⟨u, rfl⟩,
            by rw [← hu]; ext r; simp [π, f₁, Matrix.mulVec, dotProduct]⟩,
          fun ⟨_, ⟨u, rfl⟩, hv⟩ ↦ ⟨u, by rw [← hv]; ext r; simp [π, f₁, Matrix.mulVec, dotProduct]⟩⟩
      have : Module.Finite ℝ (LinearMap.range (signMatrix ℝ f).mulVecLin) :=
        Module.Finite.range _
      have hrank_le : (signMatrix ℝ f₁).rank ≤ (signMatrix ℝ f).rank := by
        rw [Matrix.rank, Matrix.rank, hrange]
        exact Submodule.finrank_map_le π _
      exact hrank_le
    have hRows_le : Fintype.card Rows ≤ 2 ^ signRank f := by
      rw [Fintype.card_coe]
      exact card_rows_le_two_pow_rank_signMatrix ℝ f
    have hCols_le : Fintype.card Cols ≤ 2 ^ signRank f := by
      rw [Fintype.card_coe]
      exact (card_cols_le_two_pow_rank_signMatrix ℝ f₁).trans
        (Nat.pow_le_pow_right (by norm_num) hf₁_rank)
    have hprod_le : Fintype.card Rows * Fintype.card Cols ≤ 2 ^ (2 * signRank f) := by
      calc Fintype.card Rows * Fintype.card Cols
          ≤ 2 ^ signRank f * 2 ^ signRank f := Nat.mul_le_mul hRows_le hCols_le
        _ = 2 ^ (2 * signRank f) := by rw [← pow_add, two_mul]
    have hlog_le : Real.logb 2 (Fintype.card Rows * Fintype.card Cols : ℝ) ≤
        2 * (signRank f : ℝ) := by
      calc Real.logb 2 (Fintype.card Rows * Fintype.card Cols : ℝ)
          ≤ Real.logb 2 ((2 : ℝ) ^ (2 * signRank f)) :=
            Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (zero_lt_two.trans_le hcard2))
              (by exact_mod_cast hprod_le)
        _ = 2 * (signRank f : ℝ) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul,
              Nat.cast_ofNat]
    have hloglog_le :
        Real.logb 2 (Real.logb 2 (Fintype.card Rows * Fintype.card Cols : ℝ)) ≤
          Real.logb 2 (signRank f : ℝ) + 1 := by
      have hL_ge1 : 1 ≤ Real.logb 2 (Fintype.card Rows * Fintype.card Cols : ℝ) := by
        rw [Real.le_logb_iff_rpow_le (by norm_num)
          (by exact_mod_cast (zero_lt_two.trans_le hcard2))]
        have hcast : (2 : ℝ) ≤ (Fintype.card Rows * Fintype.card Cols : ℝ) := by
          exact_mod_cast hcard2
        linarith [show ((2 : ℝ) ^ (1 : ℝ)) = 2 by norm_num]
      calc Real.logb 2 (Real.logb 2 (Fintype.card Rows * Fintype.card Cols : ℝ))
          ≤ Real.logb 2 (2 * (signRank f : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num) (by linarith) hlog_le
        _ = Real.logb 2 2 + Real.logb 2 (signRank f : ℝ) :=
            Real.logb_mul (by norm_num) hr_pos.ne'
        _ = Real.logb 2 (signRank f : ℝ) + 1 := by
            rw [Real.logb_self_eq_one (by norm_num)]
            ring
    obtain ⟨h1, h2⟩ := thm1_fknn fDedup n hcard2
    rw [← hD_eq] at h1
    rw [← hDn_eq] at h2
    have hsub :
        Real.sqrt (detCommComplexity f : ℝ) - Real.logb 2 (signRank f : ℝ) - 1 ≤
          Real.sqrt (detCommComplexity f : ℝ) -
            Real.logb 2 (Real.logb 2 (Fintype.card Rows * Fintype.card Cols : ℝ)) := by
      linarith
    exact (mul_le_mul_of_nonneg_left hsub (by positivity)).trans (h1.trans h2)

end MainFKNN

end Papers.arxiv_2407_01802
