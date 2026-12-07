module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Bal, Louis DeBiasio, Ella
   Oren-Dahan, "On the multicolor Ramsey numbers of balanced double stars", arXiv:2403.05677 (v1),
   https://arxiv.org/abs/2403.05677v1, DOI: https://doi.org/10.1016/j.disc.2025.114748. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Configuration.AffinePlane
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows

import Papers.arxiv_2403_05677.AffineExamples
import Papers.arxiv_2403_05677.CoordBlockingChar23
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Coordinate Affine-Plane Half-Order and Characteristic-2 Denniston Arc Bounds

Supplementary divisibility-free coordinate affine-plane constructions for Section 4
(`main.tex:709–727`) of Bal, DeBiasio, and Oren-Dahan, *On the multicolor Ramsey numbers of
balanced double stars* (`arXiv:2403.05677v1`), proved strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_05677.affinePlane_coord_half_order_ramsey_lower`: over any finite field `K`
  of cardinality `r - 1` (in any characteristic), `(r - 1) * k + 1 ≤ R_r(G)` for `k = (r - 2) / 2`
  and every connected graph `G` on `k + 2` vertices (via the complement of all `r - 1` dual-conic
  lines, covering e.g. `(r, k) = (12, 5)`).
- `Papers.arxiv_2403_05677.affinePlane_coord_char2_denniston_ramsey_lower`: over any finite field
  `K` of characteristic `2` and cardinality `r - 1`, `(r - 1) * k + 1 ≤ R_r(G)` for every additive
  subgroup `H : AddSubgroup K` with `1 < Nat.card H < Fintype.card K` and `k = Nat.card H - 1`
  (Denniston's `((d - 1)q + d, d)`-arc construction for all `d = 2^a ∣ r - 1` with `1 < d < r - 1`).
- `Papers.arxiv_2403_05677.affinePlane_coord_char2_k3_ramsey_lower`: specialization to `k = 3`
  (via a `4`-element additive subgroup) for every characteristic-`2` finite field `K` of
  cardinality `r - 1 ≥ 5` (covering `r = 9, 17, 33, ...`).
-/

public section

namespace Papers.arxiv_2403_05677

open SimpleGraph

section CoordHalfOrder

private lemma card_le_two_mul_image_of_fiber_le_two {α β : Type*} [DecidableEq β]
    (U : Finset α) (f : α → β)
    (hfib : ∀ a ∈ U, (U.filter fun x ↦ f x = f a).card ≤ 2) :
    U.card ≤ 2 * (U.image f).card := by
  classical
  have hsum : U.card = ∑ b ∈ U.image f, (U.filter fun x ↦ f x = b).card := by
    rw [Finset.card_eq_sum_ones,
      ← Finset.sum_fiberwise_of_maps_to (g := f) (t := U.image f)
        (fun _ hx ↦ Finset.mem_image_of_mem f hx)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.card_eq_sum_ones]
  have hle : ∑ b ∈ U.image f, (U.filter fun x ↦ f x = b).card ≤ ∑ _ ∈ U.image f, 2 := by
    refine Finset.sum_le_sum fun b hb ↦ ?_
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    exact hfib a ha
  rw [Finset.sum_const, smul_eq_mul] at hle
  omega

/-- Coordinate affine-plane half-order dual-conic complement theorem: over any finite field `K` of
cardinality `r - 1` (in any characteristic), for `k = (r - 2) / 2` (so `k = (q - 1) / 2` for odd
`q = r - 1`, covering `(r, k) = (12, 5)`, and `k = q / 2 - 1` for even `q`), every connected graph
`G` on `k + 2` vertices satisfies `(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_coord_half_order_ramsey_lower {K : Type*} [Field K] [Fintype K]
    {r k : ℕ} (hcard : Fintype.card K = r - 1) (hk : k = (r - 2) / 2)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  set q := r - 1
  have hord : Configuration.AffinePlane.order (K × K) (Configuration.AffinePlaneLine K) = q := by
    rw [Configuration.affineOrder_coord_eq_card, Nat.card_eq_fintype_card, hcard]
  have hq2 : 2 ≤ q := by
    rw [← hord]; exact Configuration.AffinePlane.two_le_order
  have hk_lt_q : k < q := by omega
  have hk_eq : k = q * (k / q) + k := by rw [Nat.div_eq_of_lt hk_lt_q]; ring
  let B : Finset (K × K) := Finset.univ.filter fun p : K × K ↦ ∃ t : K, t ^ 2 + p.1 * t + p.2 = 0
  let B1 : Finset (K × K) := Finset.univ.image fun t : K ↦ (-2 * t, t ^ 2)
  let R : K × K → Finset K := fun p ↦ Finset.univ.filter fun t : K ↦ t ^ 2 + p.1 * t + p.2 = 0
  have hB1_card : B1.card ≤ q := by
    have hle := Finset.card_image_le (f := fun t : K ↦ (-2 * t, t ^ 2)) (s := Finset.univ)
    rw [Finset.card_univ, hcard] at hle
    exact hle
  have hR_ge1 : ∀ p ∈ B, 1 ≤ (R p).card := fun p hp ↦ by
    rcases (Finset.mem_filter.mp hp).2 with ⟨t, ht⟩
    exact Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  have hR_ge2 : ∀ p ∈ B \ B1, 2 ≤ (R p).card := fun p hp ↦ by
    rcases Finset.mem_sdiff.mp hp with ⟨hpB, hpB1⟩
    rcases (Finset.mem_filter.mp hpB).2 with ⟨t0, ht0⟩
    let t1 : K := -(p.1 + t0)
    have hne : t0 ≠ t1 := by
      intro heq
      dsimp only [t1] at heq
      apply hpB1
      have h0 : p.1 + 2 * t0 = 0 := by
        calc p.1 + 2 * t0 = t0 - -(p.1 + t0) := by ring
          _ = t0 - t0 := by rw [← heq]
          _ = 0 := sub_self t0
      have hx : p.1 = -2 * t0 := by
        calc p.1 = (p.1 + 2 * t0) - 2 * t0 := by ring
          _ = 0 - 2 * t0 := by rw [h0]
          _ = -2 * t0 := by ring
      have hy : p.2 = -(t0 ^ 2 + p.1 * t0) := eq_neg_of_add_eq_zero_right ht0
      refine Finset.mem_image.mpr ⟨t0, Finset.mem_univ _, Prod.ext ?_ ?_⟩
      · exact hx.symm
      · change t0 ^ 2 = p.2; rw [hy, hx]; ring
    have ht1 : t1 ^ 2 + p.1 * t1 + p.2 = 0 := by
      dsimp only [t1]
      calc (-(p.1 + t0)) ^ 2 + p.1 * -(p.1 + t0) + p.2 = t0 ^ 2 + p.1 * t0 + p.2 := by ring
        _ = 0 := ht0
    have hsub : {t0, t1} ⊆ R p := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have hc2 : ({t0, t1} : Finset K).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
    exact hc2 ▸ Finset.card_le_card hsub
  have hsum_eq : ∑ p : K × K, (R p).card = q * q := by
    have hswap : ∑ p : K × K, (R p).card =
        ∑ t : K, (Finset.univ.filter fun p : K × K ↦ t ^ 2 + p.1 * t + p.2 = 0).card := by
      simp only [R, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hinner : ∀ t : K,
        (Finset.univ.filter fun p : K × K ↦ t ^ 2 + p.1 * t + p.2 = 0).card = q := fun t ↦ by
      let g : K → K × K := fun x ↦ (x, -(t ^ 2 + x * t))
      have hfib : Finset.univ.filter (fun p : K × K ↦ t ^ 2 + p.1 * t + p.2 = 0) =
          Finset.univ.image g := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, g]
        constructor
        · intro h
          refine ⟨p.1, Prod.ext rfl ?_⟩
          change -(t ^ 2 + p.1 * t) = p.2
          calc -(t ^ 2 + p.1 * t) = p.2 - (t ^ 2 + p.1 * t + p.2) := by ring
            _ = p.2 - 0 := by rw [h]
            _ = p.2 := sub_zero p.2
        · rintro ⟨x, rfl⟩
          ring
      rw [hfib, Finset.card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.fst h),
        Finset.card_univ, hcard]
    simp [hinner, Finset.card_univ, hcard]
  have hB_sum_le : ∑ p ∈ B, (R p).card ≤ q * q := by
    rw [← hsum_eq]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
  have hB_sum_ge : 2 * (B \ B1).card + (B ∩ B1).card ≤ ∑ p ∈ B, (R p).card := by
    have hsplit : ∑ p ∈ B \ (B ∩ B1), (R p).card + ∑ p ∈ B ∩ B1, (R p).card =
        ∑ p ∈ B, (R p).card := Finset.sum_sdiff Finset.inter_subset_left
    have hsdiff : B \ (B ∩ B1) = B \ B1 := by
      rw [Finset.inter_comm B B1, Finset.sdiff_inter_self_right B B1]
    rw [hsdiff] at hsplit
    have h1 : 2 * (B \ B1).card ≤ ∑ p ∈ B \ B1, (R p).card := by
      calc 2 * (B \ B1).card = ∑ _ ∈ B \ B1, 2 := by rw [Finset.sum_const, smul_eq_mul]; ring
        _ ≤ ∑ p ∈ B \ B1, (R p).card := Finset.sum_le_sum hR_ge2
    have h2 : (B ∩ B1).card ≤ ∑ p ∈ B ∩ B1, (R p).card := by
      calc (B ∩ B1).card = ∑ _ ∈ B ∩ B1, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ ≤ ∑ p ∈ B ∩ B1, (R p).card :=
          Finset.sum_le_sum fun p hp ↦ hR_ge1 p (Finset.mem_inter.mp hp).1
    omega
  have hB_part : (B \ B1).card + (B ∩ B1).card = B.card := Finset.card_sdiff_add_card_inter B B1
  have hB1_inter : (B ∩ B1).card ≤ q :=
    (Finset.card_le_card Finset.inter_subset_right).trans hB1_card
  have hB2_le : 2 * B.card ≤ q * (q + 1) := by nlinarith
  have hT_all_card : q * k ≤ (Finset.univ \ B).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      hcard]
    have hB_le_qq : B.card ≤ q * q := by
      have := Finset.card_le_univ B
      simpa [Fintype.card_prod, hcard] using this
    have hk2 : 2 * k ≤ q - 1 := by omega
    zify [hB_le_qq, show 1 ≤ q by omega] at hB2_le hk2 ⊢
    nlinarith
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hT_all_card
  refine affinePlane_weighted_subset_bound hord rfl hG hW T k hk_eq hTcard ?_
  rintro S ⟨l, hl⟩
  have hScard : S.card = q := by
    have hpc := Configuration.AffinePlane.pointCount_eq (P := K × K) l
    rw [hord] at hpc
    have hnat : Nat.card {p : K × K // p ∈ l} = q := hpc
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
    have hSeq : S = Finset.univ.filter fun p : K × K ↦ p ∈ l := by
      ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hl]
    rw [hSeq]; convert hnat
  obtain ⟨a, b, d, hab, hlin⟩ := coord_affineLine_linear_iff l
  have hSB_bound : q - 1 ≤ 2 * (S ∩ B).card := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
      let x0 : K := d / a
      let f : K → K × K := fun t ↦ (x0, -(t ^ 2 + x0 * t))
      have hf_mem : ∀ t : K, f t ∈ S ∩ B := fun t ↦ by
        refine Finset.mem_inter.mpr ⟨(hl _).mpr ((hlin _).mpr ?_), ?_⟩
        · dsimp only [f, x0]; rw [hb, zero_mul, add_zero]; field_simp [ha]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, by dsimp only [f]; ring⟩⟩
      have hfib : ∀ t1 ∈ (Finset.univ : Finset K),
          (Finset.univ.filter fun t2 : K ↦ f t2 = f t1).card ≤ 2 := fun t1 _ ↦ by
        have hsub : (Finset.univ.filter fun t2 : K ↦ f t2 = f t1) ⊆ {t1, -x0 - t1} := by
          intro t2 ht2
          have hy := congrArg Prod.snd (Finset.mem_filter.mp ht2).2
          dsimp only [f] at hy
          have hfac : (t2 - t1) * (t2 + t1 + x0) = 0 := by
            calc (t2 - t1) * (t2 + t1 + x0)
                = -(t1 ^ 2 + x0 * t1) - -(t2 ^ 2 + x0 * t2) := by ring
              _ = -(t1 ^ 2 + x0 * t1) - -(t1 ^ 2 + x0 * t1) := by rw [← hy]
              _ = 0 := sub_self _
          rcases mul_eq_zero.mp hfac with h1 | h2
          · rw [sub_eq_zero.mp h1]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
            calc t2 = (t2 + t1 + x0) + (-x0 - t1) := by ring
              _ = 0 + (-x0 - t1) := by rw [h2]
              _ = -x0 - t1 := zero_add _
        refine (Finset.card_le_card hsub).trans ?_
        exact (Finset.card_insert_le _ _).trans (by simp)
      have him := card_le_two_mul_image_of_fiber_le_two Finset.univ f hfib
      rw [Finset.card_univ, hcard] at him
      have hsub_im : Finset.univ.image f ⊆ S ∩ B := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
        exact hf_mem t
      have hcard_im := Finset.card_le_card hsub_im
      omega
    · let m : K := -a / b
      let c : K := d / b
      have hl_eq : ∀ p : K × K, p ∈ l ↔ p.2 = m * p.1 + c := fun p ↦ by
        rw [hlin p]
        dsimp only [m, c]
        constructor
        · intro h
          have hbp : b * p.2 = d - a * p.1 := by
            calc b * p.2 = (a * p.1 + b * p.2) - a * p.1 := by ring
              _ = d - a * p.1 := by rw [h]
          field_simp [hb]
          calc p.2 * b = b * p.2 := mul_comm _ _
            _ = d - a * p.1 := hbp
            _ = -(a * p.1) + d := by ring
        · intro h
          have hmul : b * p.2 = b * (-a / b * p.1 + d / b) := congrArg (b * ·) h
          have hsimp : b * (-a / b * p.1 + d / b) = -a * p.1 + d := by field_simp [hb]
          calc a * p.1 + b * p.2 = a * p.1 + (-a * p.1 + d) := by rw [hmul, hsimp]
            _ = d := by ring
      by_cases hc : c = -(m ^ 2)
      · have hsub : S ⊆ B := fun p hp ↦ by
          have hp2 := (hl_eq p).mp ((hl p).mp hp)
          rw [hc] at hp2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨-m, by rw [hp2]; ring⟩⟩
        have hinter : S ∩ B = S := Finset.inter_eq_left.mpr hsub
        rw [hinter, hScard]
        omega
      · let U : Finset K := Finset.univ.erase (-m)
        let g : K → K × K := fun t ↦
          (-(t ^ 2 + c) / (t + m), m * (-(t ^ 2 + c) / (t + m)) + c)
        have hg_mem : ∀ t ∈ U, g t ∈ S ∩ B := fun t ht ↦ by
          have htm : t + m ≠ 0 := by
            intro h0
            apply Finset.ne_of_mem_erase ht
            exact eq_neg_of_add_eq_zero_left h0
          refine Finset.mem_inter.mpr ⟨(hl _).mpr ((hl_eq _).mpr rfl), ?_⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨t, ?_⟩⟩
          dsimp only [g]
          field_simp [htm]
          ring
        have hfib : ∀ t1 ∈ U, (U.filter fun t2 : K ↦ g t2 = g t1).card ≤ 2 := fun t1 ht1 ↦ by
          have ht1m : t1 + m ≠ 0 := by
            intro h0
            exact (Finset.ne_of_mem_erase ht1) (eq_neg_of_add_eq_zero_left h0)
          let t2_other : K := (c - m * t1) / (t1 + m)
          have hsub : (U.filter fun t2 : K ↦ g t2 = g t1) ⊆ {t1, t2_other} := by
            intro t2 ht2
            rcases Finset.mem_filter.mp ht2 with ⟨ht2U, heq⟩
            have ht2m : t2 + m ≠ 0 := by
              intro h0
              exact (Finset.ne_of_mem_erase ht2U) (eq_neg_of_add_eq_zero_left h0)
            have hx := congrArg Prod.fst heq
            dsimp only [g] at hx
            have hcross : -(t2 ^ 2 + c) * (t1 + m) = -(t1 ^ 2 + c) * (t2 + m) := by
              have hmul := congrArg (fun z ↦ z * ((t2 + m) * (t1 + m))) hx
              field_simp [ht1m, ht2m] at hmul
              calc -(t2 ^ 2 + c) * (t1 + m) = -((t2 ^ 2 + c) * (t1 + m)) := by ring
                _ = -((t2 + m) * (t1 ^ 2 + c)) := hmul
                _ = -(t1 ^ 2 + c) * (t2 + m) := by ring
            have hfac : (t2 - t1) * (t2 * (t1 + m) - (c - m * t1)) = 0 := by
              calc (t2 - t1) * (t2 * (t1 + m) - (c - m * t1))
                  = -(t1 ^ 2 + c) * (t2 + m) - -(t2 ^ 2 + c) * (t1 + m) := by ring
                _ = -(t1 ^ 2 + c) * (t2 + m) - -(t1 ^ 2 + c) * (t2 + m) := by rw [← hcross]
                _ = 0 := sub_self _
            rcases mul_eq_zero.mp hfac with h1 | h2
            · rw [sub_eq_zero.mp h1]
              exact Finset.mem_insert_self _ _
            · have ht2_eq : t2 = t2_other := by
                dsimp only [t2_other]
                field_simp [ht1m]
                exact sub_eq_zero.mp h2
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ht2_eq)
          refine (Finset.card_le_card hsub).trans ?_
          exact (Finset.card_insert_le _ _).trans (by simp)
        have him := card_le_two_mul_image_of_fiber_le_two U g hfib
        have hUcard : U.card = q - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
        have hsub_im : U.image g ⊆ S ∩ B := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
          exact hg_mem t ht
        have hcard_im := Finset.card_le_card hsub_im
        omega
  have hdisj : Disjoint (S ∩ T) (S ∩ B) := by
    rw [Finset.disjoint_left]
    intro p hpT hpB
    exact (Finset.mem_sdiff.mp (hTsub (Finset.mem_inter.mp hpT).2)).2
      (Finset.mem_inter.mp hpB).2
  have hunion : (S ∩ T) ∪ (S ∩ B) ⊆ S :=
    Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
  have hsum : (S ∩ T).card + (S ∩ B).card ≤ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hunion
  omega

end CoordHalfOrder

section CoordDennistonChar2

private lemma exists_anisotropic_coeff_char2 {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) (hq3 : 3 ≤ Fintype.card K) :
    ∃ α : K, ∀ x : K, x ^ 2 + α * x + 1 ≠ 0 := by
  classical
  let f : Kˣ → K := fun u ↦ (u : K) + ((u⁻¹ : Kˣ) : K)
  let U : Finset Kˣ := Finset.univ.erase 1
  have hfib : ∀ u ∈ U, 2 ≤ (U.filter fun v : Kˣ ↦ f v = f u).card := fun u hu ↦ by
    have hu1 : u ≠ 1 := Finset.ne_of_mem_erase hu
    have hu_inv : u ≠ u⁻¹ := by
      intro heq
      have hsq : ((u : K) - 1) ^ 2 = 0 := by
        have h1 : (u : K) * (u : K) = 1 := by
          have := congrArg (fun z : Kˣ ↦ (u : K) * (z : K)) heq
          simpa using this
        calc ((u : K) - 1) ^ 2 = (u : K) * (u : K) - 2 * (u : K) + 1 := by ring
          _ = 1 - 0 * (u : K) + 1 := by rw [h1, h2]
          _ = (2 : K) := by ring
          _ = 0 := h2
      exact hu1 (Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)))
    have hinv_mem : u⁻¹ ∈ U := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h1
      exact hu1 (by simpa using congrArg Inv.inv h1)
    have hfeq : f u⁻¹ = f u := by simp only [f, inv_inv, add_comm]
    have hsub : {u, u⁻¹} ⊆ U.filter fun v : Kˣ ↦ f v = f u := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hu, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hinv_mem, hfeq⟩
    have hc2 : ({u, u⁻¹} : Finset Kˣ).card = 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hu_inv]), Finset.card_singleton]
    exact hc2 ▸ Finset.card_le_card hsub
  have hsum_ge : 2 * (U.image f).card ≤ U.card := by
    have hsum : U.card = ∑ y ∈ U.image f, (U.filter fun v : Kˣ ↦ f v = y).card := by
      rw [Finset.card_eq_sum_ones,
        ← Finset.sum_fiberwise_of_maps_to (g := f) (t := U.image f)
          (fun _ hx ↦ Finset.mem_image_of_mem f hx)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.card_eq_sum_ones]
    have hle : ∑ _ ∈ U.image f, 2 ≤ ∑ y ∈ U.image f, (U.filter fun v : Kˣ ↦ f v = y).card := by
      refine Finset.sum_le_sum fun y hy ↦ ?_
      rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
      exact hfib u hu
    rw [Finset.sum_const, smul_eq_mul] at hle
    omega
  have hUcard : U.card = Fintype.card K - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_units]
    omega
  have him_lt : (Finset.univ.image f).card < Fintype.card K := by
    have hsub : Finset.univ.image f ⊆ insert (0 : K) (U.image f) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      by_cases hv : v = 1
      · subst hv
        have hf1 : f 1 = 0 := by
          change (1 : K) + (1 : K) = 0
          calc (1 : K) + 1 = (2 : K) := by ring
            _ = 0 := h2
        rw [hf1]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩)
    have hc_le : (Finset.univ.image f).card ≤ 1 + (U.image f).card :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by omega))
    omega
  have hdiff : (Finset.univ \ Finset.univ.image f).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    omega
  obtain ⟨α, hα⟩ := hdiff
  have hα_not : α ∉ Finset.univ.image f := (Finset.mem_sdiff.mp hα).2
  refine ⟨α, fun x hx0 ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, zero_add] at hx0
    exact one_ne_zero hx0
  · let u : Kˣ := Units.mk0 x hx
    apply hα_not
    refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
    have hf_eq : f u = (x : K) + x⁻¹ := by simp [f, u]
    rw [hf_eq]
    have hmul : x * (x + x⁻¹ - α) = 0 := by
      have hsub : x * (x + x⁻¹ - α) = x ^ 2 - α * x + 1 := by
        calc x * (x + x⁻¹ - α) = x ^ 2 + x * x⁻¹ - α * x := by ring
          _ = x ^ 2 + 1 - α * x := by rw [mul_inv_cancel₀ hx]
          _ = x ^ 2 - α * x + 1 := by ring
      have hneg : -α = α := by
        have : α + α = 0 := by
          calc α + α = (2 : K) * α := by ring
            _ = 0 := by rw [h2, zero_mul]
        exact neg_eq_iff_add_eq_zero.mpr this
      rw [hsub]
      calc x ^ 2 - α * x + 1 = x ^ 2 + (-α) * x + 1 := by ring
        _ = x ^ 2 + α * x + 1 := by rw [hneg]
        _ = 0 := hx0
    have hzero : x + x⁻¹ - α = 0 := (mul_eq_zero.mp hmul).resolve_left hx
    exact sub_eq_zero.mp hzero

private lemma sq_inj_char2 {K : Type*} [Field K] (h2 : (2 : K) = 0) :
    Function.Injective (fun x : K ↦ x ^ 2) := by
  intro x y hxy
  dsimp only at hxy
  have hsq : (x - y) ^ 2 = 0 := by
    have h2xy : (2 : K) * x * y = 0 := by rw [h2, zero_mul, zero_mul]
    calc (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
      _ = y ^ 2 - 2 * x * y + y ^ 2 := by rw [hxy]
      _ = y ^ 2 - 0 + y ^ 2 := by rw [h2xy]
      _ = (2 : K) * y ^ 2 := by ring
      _ = 0 := by rw [h2, zero_mul]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- Coordinate affine-plane characteristic-`2` Denniston maximal-arc theorem: over any finite
field `K` of characteristic `2` and cardinality `r - 1`, for every additive subgroup
`H : AddSubgroup K` with `1 < Nat.card H` and `Nat.card H < Fintype.card K`, setting
`k := Nat.card H - 1` (covering `k = 2^a - 1` for all `2^a ∣ r - 1` with `1 < 2^a < r - 1`),
every connected graph `G` on `k + 2` vertices satisfies `(r - 1) * k + 1 ≤ R_r(G)`. -/
theorem affinePlane_coord_char2_denniston_ramsey_lower {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {r k : ℕ} (hcard : Fintype.card K = r - 1)
    (H : AddSubgroup K) (hH1 : 1 < Nat.card H) (hHq : Nat.card H < Fintype.card K)
    (hk : k = Nat.card H - 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = k + 2) :
    (r - 1) * k + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  set q := r - 1
  have hord : Configuration.AffinePlane.order (K × K) (Configuration.AffinePlaneLine K) = q := by
    rw [Configuration.affineOrder_coord_eq_card, Nat.card_eq_fintype_card, hcard]
  have hq3 : 3 ≤ Fintype.card K := by omega
  obtain ⟨α, hα⟩ := exists_anisotropic_coeff_char2 h2 hq3
  let Q : K × K → K := fun p ↦ p.1 ^ 2 + α * p.1 * p.2 + p.2 ^ 2
  have hQ_zero : ∀ p : K × K, Q p = 0 ↔ p = (0, 0) := fun p ↦ ⟨fun hp ↦ by
    by_cases hp2 : p.2 = 0
    · have hp1 : p.1 = 0 := by
        have hsq : p.1 ^ 2 = 0 := by simpa [Q, hp2] using hp
        exact sq_eq_zero_iff.mp hsq
      exact Prod.ext hp1 hp2
    · exfalso
      apply hα (p.1 / p.2)
      have hmul : p.2 ^ 2 * ((p.1 / p.2) ^ 2 + α * (p.1 / p.2) + 1) = Q p := by
        dsimp only [Q]
        field_simp [hp2]
      rw [hp] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hp2), by
    rintro rfl
    simp [Q]⟩
  have hneg_eq : ∀ x : K, -x = x := fun x ↦ by
    have : x + x = 0 := by
      calc x + x = (2 : K) * x := by ring
        _ = 0 := by rw [h2, zero_mul]
    exact neg_eq_iff_add_eq_zero.mpr this
  let T_all : Finset (K × K) := Finset.univ.filter fun p : K × K ↦ Q p ∈ H
  have hsq_mem_card : ∀ c : K, c ≠ 0 →
      (Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ 2 * c ∈ H).card = Nat.card H - 1 := by
    intro c hc
    let φ : K → K := fun x ↦ x ^ 2 * c
    have hφ_inj : Function.Injective φ := fun x y hxy ↦
      sq_inj_char2 h2 (mul_right_cancel₀ hc hxy)
    have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, rfl⟩
    let Hset : Finset K := Finset.univ.filter fun y : K ↦ y ∈ H
    have hHset_card : Hset.card = Nat.card H := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have h0_mem : (0 : K) ∈ Hset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, H.zero_mem⟩
    have him_eq : (Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ 2 * c ∈ H).image φ =
        Hset.erase 0 := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, Hset]
      constructor
      · rintro ⟨x, ⟨hx0, hxH⟩, rfl⟩
        exact ⟨mul_ne_zero (pow_ne_zero 2 hx0) hc, hxH⟩
      · rintro ⟨hy0, hyH⟩
        obtain ⟨x, rfl⟩ := hφ_bij.2 y
        refine ⟨x, ⟨fun hx0 ↦ hy0 (by simp [φ, hx0]), hyH⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ hφ_inj, him_eq, Finset.card_erase_of_mem h0_mem,
      hHset_card]
  have hT_all_card : q * k ≤ T_all.card := by
    let T_nz : Finset (K × K) := T_all.erase (0, 0)
    have h0_mem : (0, 0) ∈ T_all := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [Q, H.zero_mem]⟩
    let dir : K × K → Option K := fun p ↦ if p.1 = 0 then none else some (p.2 / p.1)
    have hfib_none : (T_nz.filter fun p ↦ dir p = none).card = Nat.card H - 1 := by
      let g : K → K × K := fun y ↦ (0, y)
      have hg_inj : Function.Injective g := fun _ _ h ↦ congrArg Prod.snd h
      have hset : T_nz.filter (fun p ↦ dir p = none) =
          (Finset.univ.filter fun y : K ↦ y ≠ 0 ∧ y ^ 2 * 1 ∈ H).image g := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          Finset.mem_image, T_nz, T_all, dir, g]
        constructor
        · rintro ⟨⟨hp0, hpH⟩, hdir⟩
          split_ifs at hdir with hp1
          refine ⟨p.2, ⟨fun hy ↦ hp0 (Prod.ext hp1 hy), ?_⟩, Prod.ext hp1.symm rfl⟩
          have hQ0 : Q p = p.2 ^ 2 * 1 := by simp [Q, hp1]
          rwa [← hQ0]
        · rintro ⟨y, ⟨hy0, hyH⟩, rfl⟩
          refine ⟨⟨fun h ↦ hy0 (congrArg Prod.snd h), ?_⟩, by simp⟩
          have hQ0 : Q (0, y) = y ^ 2 * 1 := by simp [Q]
          rwa [hQ0]
      rw [hset, Finset.card_image_of_injective _ hg_inj]
      exact hsq_mem_card 1 one_ne_zero
    have hfib_some : ∀ m : K,
        (T_nz.filter fun p ↦ dir p = some m).card = Nat.card H - 1 := fun m ↦ by
      let c : K := 1 + α * m + m ^ 2
      have hc : c ≠ 0 := by
        have hm : m ^ 2 + α * m + 1 ≠ 0 := hα m
        dsimp only [c]
        intro h0
        apply hm
        calc m ^ 2 + α * m + 1 = 1 + α * m + m ^ 2 := by ring
          _ = 0 := h0
      let g : K → K × K := fun x ↦ (x, m * x)
      have hg_inj : Function.Injective g := fun _ _ h ↦ congrArg Prod.fst h
      have hset : T_nz.filter (fun p ↦ dir p = some m) =
          (Finset.univ.filter fun x : K ↦ x ≠ 0 ∧ x ^ 2 * c ∈ H).image g := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and,
          Finset.mem_image, T_nz, T_all, dir, g]
        constructor
        · rintro ⟨⟨hp0, hpH⟩, hdir⟩
          split_ifs at hdir with hp1
          have hm_eq : p.2 / p.1 = m := Option.some.inj hdir
          have hp2 : p.2 = m * p.1 := by
            calc p.2 = (p.2 / p.1) * p.1 := (div_mul_cancel₀ p.2 hp1).symm
              _ = m * p.1 := by rw [hm_eq]
          refine ⟨p.1, ⟨hp1, ?_⟩, Prod.ext rfl hp2.symm⟩
          have hQ : Q p = p.1 ^ 2 * c := by dsimp only [Q, c]; rw [hp2]; ring
          rwa [← hQ]
        · rintro ⟨x, ⟨hx0, hxH⟩, rfl⟩
          refine ⟨⟨fun h ↦ hx0 (congrArg Prod.fst h), ?_⟩, ?_⟩
          · have hQ : Q (x, m * x) = x ^ 2 * c := by dsimp only [Q, c]; ring
            rwa [hQ]
          · change (if x = 0 then none else some (m * x / x)) = some m
            rw [ite_eq_right hx0, mul_div_cancel_right₀ m hx0]
      rw [hset, Finset.card_image_of_injective _ hg_inj]
      exact hsq_mem_card c hc
    have hsum_dir : T_nz.card = ∑ d : Option K, (T_nz.filter fun p ↦ dir p = d).card := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to
        (g := dir) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.card_eq_sum_ones]
    have hsum_some : ∑ i : K, (T_nz.filter fun p ↦ dir p = some i).card = q * (Nat.card H - 1) := by
      have hcongr : ∑ i : K, (T_nz.filter fun p ↦ dir p = some i).card =
          ∑ _ : K, (Nat.card H - 1) := Finset.sum_congr rfl fun i _ ↦ hfib_some i
      rw [hcongr, Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
    have hTnz_card : T_nz.card = (q + 1) * (Nat.card H - 1) := by
      rw [hsum_dir, Fintype.sum_option, hfib_none, hsum_some]
      ring
    have hTall : T_all.card = T_nz.card + 1 := Finset.card_erase_add_one h0_mem |>.symm
    rw [hTall, hTnz_card, hk]
    nlinarith
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hT_all_card
  have hk_lt_q : k < q := by omega
  have hk_eq : k = q * (k / q) + k := by rw [Nat.div_eq_of_lt hk_lt_q]; ring
  refine affinePlane_weighted_subset_bound hord rfl hG hW T k hk_eq hTcard ?_
  rintro S ⟨l, hl⟩
  obtain ⟨a, b, d, hab, hlin⟩ := coord_affineLine_linear_iff l
  have hline_param : ∃ p0 v : K × K, v ≠ (0, 0) ∧
      (∀ t : K, p0 + t • v ∈ S) ∧
      (∀ p ∈ S, ∃ t : K, p = p0 + t • v) := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
      refine ⟨(d / a, 0), (0, 1), fun h ↦ one_ne_zero (congrArg Prod.snd h), ?_, ?_⟩
      · intro t
        refine (hl _).mpr ((hlin _).mpr ?_)
        simp only [Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.fst_add, Prod.snd_add,
          add_zero, zero_add]
        rw [hb, zero_mul, add_zero]
        field_simp [ha]
      · intro p hp
        have hpx := (hlin p).mp ((hl p).mp hp)
        rw [hb, zero_mul, add_zero] at hpx
        refine ⟨p.2, Prod.ext ?_ (by simp)⟩
        change p.1 = d / a + p.2 * 0
        rw [mul_zero, add_zero]
        field_simp [ha]
        rw [mul_comm, hpx]
    · refine ⟨(0, d / b), (1, -a / b), fun h ↦ one_ne_zero (congrArg Prod.fst h), ?_, ?_⟩
      · intro t
        refine (hl _).mpr ((hlin _).mpr ?_)
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.fst_add, Prod.snd_add, zero_add]
        field_simp [hb]
        ring
      · intro p hp
        have hpx := (hlin p).mp ((hl p).mp hp)
        refine ⟨p.1, Prod.ext (by simp) ?_⟩
        change p.2 = d / b + p.1 * (-a / b)
        field_simp [hb]
        calc p.2 * b = b * p.2 := mul_comm _ _
          _ = (a * p.1 + b * p.2) - a * p.1 := by ring
          _ = d - a * p.1 := by rw [hpx]
          _ = d + -(p.1 * a) := by ring
  obtain ⟨p0, v, hv0, hv_mem, hv_surj⟩ := hline_param
  let qv : K := Q v
  have hqv : qv ≠ 0 := fun h ↦ hv0 ((hQ_zero v).mp h)
  let B_coeff : K := α * (p0.1 * v.2 + p0.2 * v.1)
  let β : K := B_coeff / qv
  let γ : K := Q p0 / qv
  let H' : AddSubgroup K := H.comap (AddMonoidHom.mulLeft qv)
  have hH'_card : Nat.card H' = Nat.card H := by
    let φ : K →+ K := AddMonoidHom.mulLeft qv
    have hφ_bij : Function.Bijective φ := by
      refine ⟨fun x y hxy ↦ mul_left_cancel₀ hqv hxy, fun y ↦ ⟨y / qv, ?_⟩⟩
      change qv * (y / qv) = y
      exact mul_div_cancel₀ y hqv
    let e : H' ≃ H :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨hφ_bij.surjective y |>.choose, by
          change φ (hφ_bij.surjective y |>.choose) ∈ H
          rw [hφ_bij.surjective y |>.choose_spec]
          exact hy⟩
        left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (hφ_bij.injective
          (hφ_bij.surjective (φ x) |>.choose_spec))
        right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (hφ_bij.surjective y |>.choose_spec) }
    exact Nat.card_congr e
  have hQ_poly : ∀ t : K, Q (p0 + t • v) = qv * (t ^ 2 + β * t + γ) := fun t ↦ by
    have h2ab : (2 : K) * (p0.1 * v.1) = 0 := by rw [h2, zero_mul]
    have h2cd : (2 : K) * (p0.2 * v.2) = 0 := by rw [h2, zero_mul]
    have hQexp : Q (p0 + t • v) = qv * t ^ 2 + B_coeff * t + Q p0 := by
      calc Q (p0 + t • v)
          = qv * t ^ 2 + B_coeff * t + Q p0 +
              (2 * (p0.1 * v.1) + 2 * (p0.2 * v.2)) * t := by
            change (p0.1 + t * v.1) ^ 2 + α * (p0.1 + t * v.1) * (p0.2 + t * v.2) +
                (p0.2 + t * v.2) ^ 2 =
              (v.1 ^ 2 + α * v.1 * v.2 + v.2 ^ 2) * t ^ 2 +
                α * (p0.1 * v.2 + p0.2 * v.1) * t +
                (p0.1 ^ 2 + α * p0.1 * p0.2 + p0.2 ^ 2) +
                (2 * (p0.1 * v.1) + 2 * (p0.2 * v.2)) * t
            ring
        _ = qv * t ^ 2 + B_coeff * t + Q p0 := by
            rw [h2ab, h2cd, add_zero, zero_mul, add_zero]
    rw [hQexp]
    dsimp only [β, γ]
    field_simp [hqv]
  let A : Finset K := Finset.univ.filter fun t : K ↦ t ^ 2 + β * t + γ ∈ H'
  have hSA_le : (S ∩ T).card ≤ A.card := by
    let ι : K → K × K := fun t ↦ p0 + t • v
    have hsub : S ∩ T ⊆ A.image ι := by
      intro p hp
      rcases Finset.mem_inter.mp hp with ⟨hpS, hpT⟩
      obtain ⟨t, rfl⟩ := hv_surj p hpS
      refine Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      change qv * (t ^ 2 + β * t + γ) ∈ H
      rw [← hQ_poly t]
      exact (Finset.mem_filter.mp (hTsub hpT)).2
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hA_le : A.card ≤ Nat.card H := by
    by_cases hβ : β = 0
    · have hinj : Function.Injective fun t : K ↦ t ^ 2 + β * t + γ := fun t1 t2 h ↦ by
        dsimp only at h
        simp only [hβ, zero_mul, add_zero] at h
        exact sq_inj_char2 h2 (add_right_cancel h)
      have him : A.image (fun t : K ↦ t ^ 2 + β * t + γ) ⊆
          Finset.univ.filter fun y : K ↦ y ∈ H' := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
      rw [← Finset.card_image_of_injective A hinj]
      refine (Finset.card_le_card him).trans ?_
      rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card, hH'_card]
    · have hline_nz : ∀ t : K, p0 + t • v ≠ (0, 0) := fun t h0 ↦ by
        have hp0_eq : p0 = (-t) • v := by rw [eq_neg_of_add_eq_zero_left h0, neg_smul]
        have hp0_eq' : p0 = t • v := by
          rw [hp0_eq]
          ext <;> simp [hneg_eq]
        have hp01 : p0.1 = t * v.1 := by rw [hp0_eq']; simp
        have hp02 : p0.2 = t * v.2 := by rw [hp0_eq']; simp
        apply hβ
        dsimp only [β, B_coeff]
        rw [hp01, hp02]
        have hzero : α * ((t * v.1) * v.2 + (t * v.2) * v.1) = 0 := by
          have : (t * v.1) * v.2 + (t * v.2) * v.1 = (2 : K) * (t * v.1 * v.2) := by ring
          rw [this, h2, zero_mul, mul_zero]
        rw [hzero, zero_div]
      have hpoly_nz : ∀ t : K, t ^ 2 + β * t + γ ≠ 0 := fun t h0 ↦ by
        have hQ0 : Q (p0 + t • v) = 0 := by rw [hQ_poly t, h0, mul_zero]
        exact hline_nz t ((hQ_zero _).mp hQ0)
      let ψ : K →+ K :=
        { toFun := fun t ↦ t ^ 2 + β * t
          map_zero' := by simp
          map_add' := fun x y ↦ by
            have h2xy : (2 : K) * x * y = 0 := by rw [h2, zero_mul, zero_mul]
            calc (x + y) ^ 2 + β * (x + y)
                = (x ^ 2 + β * x) + (y ^ 2 + β * y) + 2 * x * y := by ring
              _ = (x ^ 2 + β * x) + (y ^ 2 + β * y) := by rw [h2xy, add_zero] }
      by_cases hAne : A.Nonempty
      · obtain ⟨t0, ht0⟩ := hAne
        let y0 : K := ψ t0
        have hy0_mem : y0 + γ ∈ H' := (Finset.mem_filter.mp ht0).2
        let Ksub : AddSubgroup K := H' ⊓ ψ.range
        have hKsub_lt : Ksub < H' := by
          refine lt_of_le_of_ne inf_le_left fun heq ↦ ?_
          have hmem_range : y0 + γ ∈ ψ.range := by
            have : y0 + γ ∈ Ksub := heq ▸ hy0_mem
            exact (AddSubgroup.mem_inf.mp this).2
          obtain ⟨t1, ht1⟩ := hmem_range
          apply hpoly_nz (t1 - t0)
          have hψ_sub : ψ (t1 - t0) = ψ t1 - ψ t0 := ψ.map_sub t1 t0
          change ψ (t1 - t0) + γ = 0
          rw [hψ_sub, ht1]
          have hneg_y0 : -y0 = y0 := hneg_eq y0
          calc (y0 + γ) - y0 + γ = (y0 + γ) + (-y0 + γ) := by ring
            _ = y0 + γ + (y0 + γ) := by rw [hneg_y0]
            _ = (2 : K) * (y0 + γ) := by ring
            _ = 0 := by rw [h2, zero_mul]
        have hKsub_dvd : Nat.card Ksub ∣ Nat.card H' := AddSubgroup.card_dvd_of_le inf_le_left
        have hKsub_lt_card : Nat.card Ksub < Nat.card H' := by
          have hle : (Ksub : Set K) ⊆ (H' : Set K) := inf_le_left
          have hss : (Ksub : Set K) ⊂ (H' : Set K) :=
            ssubset_iff_subset_ne.mpr ⟨hle, fun h ↦ hKsub_lt.ne (SetLike.coe_injective h)⟩
          exact Set.ncard_lt_ncard hss |>.trans_eq (by simp [Set.ncard_eq_toFinset_card'])
        have h2Ksub_le : 2 * Nat.card Ksub ≤ Nat.card H' := by
          rcases hKsub_dvd with ⟨m, hm⟩
          have hm1 : 1 < m := by nlinarith [Nat.card_pos (α := Ksub)]
          nlinarith
        let mapA : K → K := fun t ↦ ψ t - y0
        have hmapA_mem : ∀ t ∈ A, mapA t ∈ Ksub := fun t ht ↦ by
          refine AddSubgroup.mem_inf.mpr ⟨?_, ?_⟩
          · have htH' : ψ t + γ ∈ H' := (Finset.mem_filter.mp ht).2
            have heq : mapA t = (ψ t + γ) - (y0 + γ) := by dsimp only [mapA]; ring
            rw [heq]
            exact H'.sub_mem htH' hy0_mem
          · exact ψ.range.sub_mem ⟨t, rfl⟩ ⟨t0, rfl⟩
        have hfibA : ∀ t1 ∈ A, (A.filter fun t2 : K ↦ mapA t2 = mapA t1).card ≤ 2 :=
            fun t1 _ ↦ by
          have hsub : (A.filter fun t2 : K ↦ mapA t2 = mapA t1) ⊆ {t1, t1 + β} := by
            intro t2 ht2
            have heq := (Finset.mem_filter.mp ht2).2
            have hψ_eq : ψ t2 = ψ t1 := sub_left_inj.mp heq
            have hfac : (t2 - t1) * (t2 + t1 + β) = 0 := by
              have hdiff : ψ t2 - ψ t1 = (t2 - t1) * (t2 + t1 + β) := by
                change (t2 ^ 2 + β * t2) - (t1 ^ 2 + β * t1) = (t2 - t1) * (t2 + t1 + β)
                ring
              rw [← hdiff, hψ_eq, sub_self]
            rcases mul_eq_zero.mp hfac with h1 | h2f
            · rw [sub_eq_zero.mp h1]
              exact Finset.mem_insert_self _ _
            · have ht2_eq : t2 = t1 + β := by
                have hneg : t2 = -(t1 + β) :=
                  eq_neg_of_add_eq_zero_left (by rw [← add_assoc]; exact h2f)
                rw [hneg, hneg_eq]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ht2_eq)
          refine (Finset.card_le_card hsub).trans ?_
          exact (Finset.card_insert_le _ _).trans (by simp)
        have hA2 := card_le_two_mul_image_of_fiber_le_two A mapA hfibA
        have him_sub : A.image mapA ⊆ Finset.univ.filter fun y : K ↦ y ∈ Ksub := by
          intro y hy
          rcases Finset.mem_image.mp hy with ⟨t, ht, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmapA_mem t ht⟩
        have him_le : (A.image mapA).card ≤ Nat.card Ksub := by
          refine (Finset.card_le_card him_sub).trans ?_
          rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.card_empty]
        exact Nat.zero_le _
  omega

/-- Specialization of `affinePlane_coord_char2_denniston_ramsey_lower` to `k = 3`: over any
finite field `K` of characteristic `2` and cardinality `r - 1 ≥ 5` (i.e., order `2^d ≥ 8`,
covering `r = 9, 17, 33, ...`), every connected graph `G` on `5` vertices satisfies
`(r - 1) * 3 + 1 ≤ R_r(G)`. -/
theorem affinePlane_coord_char2_k3_ramsey_lower {K : Type*} [Field K] [Fintype K]
    (h2 : (2 : K) = 0) {r : ℕ} (hcard : Fintype.card K = r - 1) (hr5 : 5 ≤ r - 1)
    {W : Type*} [Fintype W] {G : SimpleGraph W} (hG : G.Connected)
    (hW : Fintype.card W = 5) :
    (r - 1) * 3 + 1 ≤ edgeRamseyNumber (fun _ : Fin r ↦ G) := by
  classical
  have hdiff : (Finset.univ \ ({0, 1} : Finset K)).Nonempty := by
    rw [← Finset.card_pos]
    have hsub : ({0, 1} : Finset K) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard]
    have hc2 : ({0, 1} : Finset K).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    omega
  obtain ⟨a, ha_mem⟩ := hdiff
  have ha01 : a ∉ ({0, 1} : Finset K) := (Finset.mem_sdiff.mp ha_mem).2
  have ha0 : a ≠ 0 := fun h ↦ ha01 (by simp [h])
  have ha1 : a ≠ 1 := fun h ↦ ha01 (by simp [h])
  have h1a0 : 1 + a ≠ 0 := fun h ↦ by
    apply ha1
    calc a = (1 + a) - 1 := by ring
      _ = 0 - 1 := by rw [h]
      _ = -1 := by ring
      _ = 1 := by
        have : (-1 : K) + 1 = 0 := neg_add_cancel 1
        have h11 : (1 : K) + 1 = 0 := by
          calc (1 : K) + 1 = 2 := by ring
            _ = 0 := h2
        calc (-1 : K) = (-1 : K) + (1 + 1) := by rw [h11, add_zero]
          _ = ((-1 : K) + 1) + 1 := by ring
          _ = 0 + 1 := by rw [this]
          _ = 1 := zero_add 1
  have h1a1 : 1 + a ≠ 1 := fun h ↦ ha0 (by
    calc a = (1 + a) - 1 := by ring
      _ = 1 - 1 := by rw [h]
      _ = 0 := sub_self 1)
  have h1aa : 1 + a ≠ a := fun h ↦ one_ne_zero (by
    calc (1 : K) = (1 + a) - a := by ring
      _ = a - a := by rw [h]
      _ = 0 := sub_self a)
  have hself : ∀ x : K, x + x = 0 := fun x ↦ by
    calc x + x = (2 : K) * x := by ring
      _ = 0 := by rw [h2, zero_mul]
  have hneg : ∀ x : K, -x = x := fun x ↦ neg_eq_iff_add_eq_zero.mpr (hself x)
  let S : Finset K := {0, 1, a, 1 + a}
  have hScard : S.card = 4 := by
    dsimp only [S]
    rw [Finset.card_insert_of_notMem (by simp [ha0.symm, h1a0.symm]),
      Finset.card_insert_of_notMem (by simp [ha1.symm, h1a1.symm]),
      Finset.card_insert_of_notMem (by simp [h1aa.symm]),
      Finset.card_singleton]
  let H : AddSubgroup K :=
    { carrier := (S : Set K)
      zero_mem' := by simp [S]
      add_mem' := by
        intro x y hx hy
        have h1_1a : (1 : K) + (1 + a) = a := by
          calc (1 : K) + (1 + a) = (1 + 1) + a := by ring
            _ = 0 + a := by rw [hself 1]
            _ = a := zero_add a
        have ha_1a : a + (1 + a) = 1 := by
          calc a + (1 + a) = 1 + (a + a) := by ring
            _ = 1 + 0 := by rw [hself a]
            _ = 1 := add_zero 1
        simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
        rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;> rw [hx, hy]
        · exact Or.inl (add_zero 0)
        · exact Or.inr (Or.inl (zero_add 1))
        · exact Or.inr (Or.inr (Or.inl (zero_add a)))
        · exact Or.inr (Or.inr (Or.inr (zero_add (1 + a))))
        · exact Or.inr (Or.inl (add_zero 1))
        · exact Or.inl (hself 1)
        · exact Or.inr (Or.inr (Or.inr rfl))
        · exact Or.inr (Or.inr (Or.inl h1_1a))
        · exact Or.inr (Or.inr (Or.inl (add_zero a)))
        · exact Or.inr (Or.inr (Or.inr (add_comm a 1)))
        · exact Or.inl (hself a)
        · exact Or.inr (Or.inl ha_1a)
        · exact Or.inr (Or.inr (Or.inr (add_zero (1 + a))))
        · exact Or.inr (Or.inr (Or.inl (by rw [add_comm (1 + a) 1, h1_1a])))
        · exact Or.inr (Or.inl (by rw [add_comm (1 + a) a, ha_1a]))
        · exact Or.inl (hself (1 + a))
      neg_mem' := by
        intro x hx
        rw [hneg x]
        exact hx }
  have hHcard : Nat.card H = 4 := by
    have hset : (Finset.univ.filter fun x : K ↦ x ∈ H) = S := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset, hScard]
  exact affinePlane_coord_char2_denniston_ramsey_lower h2 hcard H (by omega) (by omega)
    (by omega) hG hW

end CoordDennistonChar2

end Papers.arxiv_2403_05677
