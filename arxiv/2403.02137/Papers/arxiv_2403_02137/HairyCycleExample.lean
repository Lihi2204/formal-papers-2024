module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Remco van der Hofstad, Manish Pandey, "Are
   giants in random digraphs `almost' local?", arXiv:2403.02137,
   https://arxiv.org/abs/2403.02137, DOI: https://doi.org/10.1214/25-ECP694. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02137.HairyLineAndCycle

/-!
# Hairy-Cycle Local Convergence, Uniform Integrability, and Giant Hypotheses

This module proves that the deterministic hairy-cycle sequence `hairyCycleModel n _ :=
hairyCycleDigraph n` on `Unit` with `Measure.dirac ()` satisfies all hypotheses of Theorems 1.2,
1.3, 1.4, 1.5, and 1.6 simultaneously with limiting measure `hairyMixMeasure`:

1. `hairyCycle_isRandomDigraph` (`IsRandomDigraph`)
2. `hairyCycle_tendstoFBLocalInProb` (`TendstoFBLocalInProb`)
3. `hairyCycle_isLocallyTreeLike` (`IsLocallyTreeLike`)
4. `hairyCycle_almostLocalGiantCond` (`AlmostLocalGiantCond`)
5. `hairyCycle_uniformIntegrable_inDeg` and `hairyCycle_uniformIntegrable_outDeg`
   (`UniformIntegrable`)

## Main declarations

- `Papers.«arxiv-2403.02137».hairyCycleModel`
- `Papers.«arxiv-2403.02137».hairyCycle_isRandomDigraph`
- `Papers.«arxiv-2403.02137».hairyCycle_tendstoFBLocalInProb`
- `Papers.«arxiv-2403.02137».hairyCycle_isLocallyTreeLike`
- `Papers.«arxiv-2403.02137».hairyCycle_almostLocalGiantCond`
- `Papers.«arxiv-2403.02137».hairyCycle_uniformIntegrable_inDeg`
- `Papers.«arxiv-2403.02137».hairyCycle_uniformIntegrable_outDeg`

## Source correspondence

- Grounded joint non-vacuity and refutation model for `arXiv:2403.02137v1` Theorems 1.2, 1.3,
  1.4, 1.5, and 1.6.
-/

public section

namespace Papers.arxiv_2403_02137

open Filter Finset Function MeasureTheory Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section HairyCycleLocalConv

private def hcSpineVertex (n a : ℕ) (hn : 4 ≤ n) (k : ℤ) : Fin n :=
  ⟨(((a : ℤ) + k) % (n / 2 : ℕ)).toNat, by
    have hm : 0 < ((n / 2 : ℕ) : ℤ) := by omega
    have hlt := Int.emod_lt_of_pos ((a : ℤ) + k) hm
    have hnn := Int.emod_nonneg ((a : ℤ) + k) hm.ne'
    omega⟩

private def hcLeafVertex (n a : ℕ) (hn : 4 ≤ n) (k : ℤ) : Fin n :=
  ⟨(((a : ℤ) + k) % (n / 2 : ℕ)).toNat + n / 2, by
    have hm : 0 < ((n / 2 : ℕ) : ℤ) := by omega
    have hlt := Int.emod_lt_of_pos ((a : ℤ) + k) hm
    have hnn := Int.emod_nonneg ((a : ℤ) + k) hm.ne'
    omega⟩

private def hcEmb (n a : ℕ) (hn : 4 ≤ n) (p : ℤ × Bool) : Fin n :=
  if p.2 then hcLeafVertex n a hn p.1 else hcSpineVertex n a hn p.1

private lemma toNat_emod_cast_eq (n : ℕ) (hn : 4 ≤ n) (x : ℤ) :
    ((x % ((n / 2 : ℕ) : ℤ)).toNat : ℤ) = x % ((n / 2 : ℕ) : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

private def hcEmb_hom (n a : ℕ) (hn : 4 ≤ n) :
    hairyLine.Hom (hairyCycleDigraph n) where
  toFun := hcEmb n a hn
  map_rel' := by
    intro u v huv
    rw [hairyLine_adj_iff] at huv
    rcases huv with ⟨hu2, ⟨hv2, hv1⟩ | ⟨hv2, hv1⟩⟩
    · have hm0 : 0 < ((n / 2 : ℕ) : ℤ) := by omega
      have hlt := Int.emod_lt_of_pos ((a : ℤ) + u.1) hm0
      have hnn := Int.emod_nonneg ((a : ℤ) + u.1) hm0.ne'
      rw [hairyCycle_adj_iff]
      refine ⟨hn, ?_, .inl ?_⟩
      · simp only [hcEmb, hu2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex]; omega
      · simp only [hcEmb, hu2, hv2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex, hv1]
        apply Int.ofNat.inj
        simp only [Int.ofNat_eq_natCast, Int.natCast_emod, Nat.cast_add, Nat.cast_one,
          toNat_emod_cast_eq n hn]
        rw [← add_assoc (a : ℤ) u.1 1, Int.add_emod ((a : ℤ) + u.1) 1]
        conv_rhs => rw [Int.add_emod, Int.emod_emod]
    · have hm0 : 0 < ((n / 2 : ℕ) : ℤ) := by omega
      have hlt := Int.emod_lt_of_pos ((a : ℤ) + u.1) hm0
      have hnn := Int.emod_nonneg ((a : ℤ) + u.1) hm0.ne'
      rw [hairyCycle_adj_iff]
      refine ⟨hn, ?_, .inr ?_⟩
      · simp only [hcEmb, hu2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex]; omega
      · simp only [hcEmb, hu2, hv2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex, hcLeafVertex,
          hv1]

private lemma hc_emod_inj {m r : ℕ} (hm : 2 * r ≤ m) (hr : 1 ≤ r) (a : ℕ) {k₁ k₂ : ℤ}
    (hk1 : -(r : ℤ) < k₁ ∧ k₁ < r) (hk2 : -(r : ℤ) < k₂ ∧ k₂ < r)
    (heq : ((a : ℤ) + k₁) % (m : ℤ) = ((a : ℤ) + k₂) % (m : ℤ)) : k₁ = k₂ := by
  have hm_pos : (0 : ℤ) < m := by omega
  have hdvd : (m : ℤ) ∣ k₁ - k₂ := by
    rw [show k₁ - k₂ = (a + k₁) - (a + k₂) by ring]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp heq)
  obtain ⟨q, hq⟩ := hdvd
  rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
  · have : k₁ - k₂ ≤ -(m : ℤ) := by nlinarith
    omega
  · linarith
  · have : (m : ℤ) ≤ k₁ - k₂ := by nlinarith
    omega

private lemma hcEmb_ball_coord_bounds {v₀ p : ℤ × Bool} {r : ℕ} (hv0 : v₀.1 = 0)
    (hp : p ∈ fbBallSet hairyLine v₀ r) : -(r : ℤ) < p.1 ∧ p.1 < r := by
  rcases p with ⟨k, b⟩
  rcases v₀ with ⟨i₀, b₀⟩
  dsimp only at hv0; subst hv0
  rw [mem_fbBallSet_iff, min_lt_iff] at hp
  rcases hp with hp | hp
  · cases b₀ <;> cases b
    · rw [hairyLine_edist_spine_spine] at hp
      split_ifs at hp with hle
      · rw [Nat.cast_lt] at hp; omega
      · simp at hp
    · rw [hairyLine_edist_leaf] at hp
      split_ifs at hp with heq <;> [simp at heq; simp at hp]
    · rw [hairyLine_edist_spine_leaf] at hp
      split_ifs at hp with hle
      · rw [Nat.cast_lt] at hp; omega
      · simp at hp
    · rw [hairyLine_edist_leaf] at hp
      split_ifs at hp with heq
      · cases heq; rw [← Nat.cast_zero, Nat.cast_lt] at hp; omega
      · simp at hp
  · cases b₀ <;> cases b
    · rw [hairyLine_edist_spine_spine] at hp
      split_ifs at hp with hle
      · rw [Nat.cast_lt] at hp; omega
      · simp at hp
    · rw [hairyLine_edist_spine_leaf] at hp
      split_ifs at hp with hle
      · rw [Nat.cast_lt] at hp; omega
      · simp at hp
    · rw [hairyLine_edist_leaf] at hp
      split_ifs at hp with heq <;> [simp at heq; simp at hp]
    · rw [hairyLine_edist_leaf] at hp
      split_ifs at hp with heq
      · cases heq; rw [← Nat.cast_zero, Nat.cast_lt] at hp; omega
      · simp at hp

private lemma hcEmb_adj_iff {n a r : ℕ} (hn : 4 ≤ n) (hr : 1 ≤ r) (hm : 2 * r ≤ n / 2)
    {p₁ p₂ : ℤ × Bool} (hp1 : -(r : ℤ) < p₁.1 ∧ p₁.1 < r) (hp2 : -(r : ℤ) < p₂.1 ∧ p₂.1 < r) :
    (hairyCycleDigraph n).Adj (hcEmb n a hn p₁) (hcEmb n a hn p₂) ↔ hairyLine.Adj p₁ p₂ := by
  refine ⟨fun hadj ↦ ?_, fun hadj ↦ (hcEmb_hom n a hn).map_rel hadj⟩
  rw [hairyCycle_adj_iff] at hadj; rw [hairyLine_adj_iff]
  have hm_pos : (0 : ℤ) < (n / 2 : ℕ) := by omega
  have h1 : p₁.2 = false := by
    cases hb1 : p₁.2
    · rfl
    · simp only [hcEmb, hb1, ↓reduceIte, hcLeafVertex] at hadj; omega
  refine ⟨h1, ?_⟩
  cases h2 : p₂.2
  · left; refine ⟨rfl, ?_⟩
    simp only [hcEmb, h1, h2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex] at hadj
    rcases hadj.2.2 with hmod | hge
    · have hmod' := congrArg (Nat.cast (R := ℤ)) hmod
      rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one,
        toNat_emod_cast_eq n hn, toNat_emod_cast_eq n hn] at hmod'
      have hadj_eq : ((a : ℤ) + p₂.1) % ((n / 2 : ℕ) : ℤ) =
          ((a : ℤ) + (p₁.1 + 1)) % ((n / 2 : ℕ) : ℤ) := by
        rw [hmod', ← add_assoc (a : ℤ) p₁.1 1, Int.add_emod ((a : ℤ) + p₁.1) 1]
        conv_lhs => rw [Int.add_emod, Int.emod_emod]
      have hdvd : ((n / 2 : ℕ) : ℤ) ∣ p₂.1 - (p₁.1 + 1) := by
        rw [show p₂.1 - (p₁.1 + 1) = (a + p₂.1) - (a + (p₁.1 + 1)) by ring]
        exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hadj_eq)
      obtain ⟨q, hq⟩ := hdvd
      rcases lt_trichotomy q 0 with hq_neg | rfl | hq_pos
      · have : p₂.1 - (p₁.1 + 1) ≤ -((n / 2 : ℕ) : ℤ) := by nlinarith
        omega
      · linarith
      · have : ((n / 2 : ℕ) : ℤ) ≤ p₂.1 - (p₁.1 + 1) := by nlinarith
        omega
    · have hlt := Int.emod_lt_of_pos ((a : ℤ) + p₂.1) hm_pos; omega
  · right; refine ⟨rfl, ?_⟩
    simp only [hcEmb, h1, h2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex, hcLeafVertex] at hadj
    rcases hadj.2.2 with hmod | hge
    · have hlt := Nat.mod_lt ((((a : ℤ) + p₁.1) % ((n / 2 : ℕ) : ℤ)).toNat + 1)
        (by omega : 0 < n / 2)
      omega
    · have hadj_eq : ((a : ℤ) + p₂.1) % ((n / 2 : ℕ) : ℤ) =
          ((a : ℤ) + p₁.1) % ((n / 2 : ℕ) : ℤ) := by
        have heq' := congrArg (Nat.cast (R := ℤ)) (by
          omega : (((a : ℤ) + p₂.1) % ((n / 2 : ℕ) : ℤ)).toNat =
            (((a : ℤ) + p₁.1) % ((n / 2 : ℕ) : ℤ)).toNat)
        rwa [toNat_emod_cast_eq n hn, toNat_emod_cast_eq n hn] at heq'
      exact hc_emod_inj hm hr a hp2 hp1 hadj_eq

private lemma hairyCycle_ballClass_eq_of_four_mul_le {n r a : ℕ} (hr : 1 ≤ r) (h4r : 4 * r ≤ n)
    (ha : a < n / 2) (bRoot : Bool) :
    ballClass r hr (finToRootedDigraphSpace (hairyCycleDigraph n)
      (hcEmb n a (by omega) (0, bRoot))) =
      ballClass r hr (if bRoot then leafRoot else spineRoot) := by
  have hn : 4 ≤ n := by omega
  have hm : 2 * r ≤ n / 2 := by omega
  have hm0 : 0 < n / 2 := by omega
  let vH : ℤ × Bool := (0, bRoot)
  let vC : Fin n := hcEmb n a hn vH
  have hc0 : hcSpineVertex n a hn 0 = ⟨a, by omega⟩ := Fin.ext (by
    dsimp [hcSpineVertex]
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha), Int.toNat_natCast])
  have hleaf0 : hcLeafVertex n a hn 0 = ⟨a + n / 2, by omega⟩ := Fin.ext (by
    dsimp [hcLeafVertex]
    rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha), Int.toNat_natCast])
  have hroot_eq : ballClass r hr (if bRoot then leafRoot else spineRoot) =
      ballClass r hr (toRootedDigraphSpace hairyLine vH (hairyLine_isBallFinite vH)) := by
    cases bRoot <;> simp [vH, spineRoot_def, leafRoot_def]
  rw [hroot_eq, finToRootedDigraphSpace_def, ballClass_eq_iff_fbBall_iso]
  have him : (hcEmb n a hn '' fbBallSet hairyLine vH r) = fbBallSet (hairyCycleDigraph n) vC r := by
    ext u; simp only [Set.mem_image, mem_fbBallSet_iff, min_lt_iff]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hhom : (hairyCycleDigraph n).edist (hcEmb n a hn p) vC ≤ hairyLine.edist p vH :=
        (hcEmb_hom n a hn).edist_le p vH
      have hhom' : (hairyCycleDigraph n).edist vC (hcEmb n a hn p) ≤ hairyLine.edist vH p :=
        (hcEmb_hom n a hn).edist_le vH p
      rcases hp with hp | hp
      · exact .inl (hhom.trans_lt hp)
      · exact .inr (hhom'.trans_lt hp)
    · rintro (hu | hu)
      · have hne : (hairyCycleDigraph n).edist u vC ≠ ⊤ := hu.ne_top
        obtain ⟨p, hp⟩ := (hairyCycleDigraph n).exists_arrowWalk_length_eq_edist_of_ne_top hne
        have hp_lt : p.length < r := Nat.cast_lt.mp (hp.symm ▸ hu)
        by_cases hp0 : p.length = 0
        · refine ⟨vH, .inl ?_, ?_⟩
          · simp only [Digraph.edist_self]; exact_mod_cast hr
          · exact (hairyCycle_walk_inv p).1 hp0
        · have hmod_inv : ∀ u1 l : ℕ, u1 < n / 2 → (u1 + l) % (n / 2) = a →
              (((a : ℤ) + -(l : ℤ)) % ((n / 2 : ℕ) : ℤ)).toNat = u1 := fun u1 l hu1 hml ↦ by
            have ha_mod : ((a : ℤ) % ((n / 2 : ℕ) : ℤ)) = (a : ℤ) :=
              Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast ha)
            have hl : (((u1 + l : ℕ) : ℤ) % ((n / 2 : ℕ) : ℤ)) = (a : ℤ) := by
              rw [← Int.natCast_emod]; exact_mod_cast hml
            have h1 : (((a : ℤ) + -(l : ℤ)) % ((n / 2 : ℕ) : ℤ)) = (u1 : ℤ) := by
              rw [Int.add_emod, ha_mod, ← hl, ← Int.add_emod,
                show ((u1 + l : ℕ) : ℤ) + -(l : ℤ) = u1 by push_cast; ring,
                Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hu1)]
            rw [h1]; exact Int.toNat_natCast u1
          cases hb : bRoot
          · have hvH : vH = (0, false) := by simp [vH, hb]
            have hvC : vC = hcSpineVertex n a hn 0 := by simp [vC, vH, hb, hcEmb]
            have hc0_val : vC.1 = a := by rw [hvC, hc0]
            have hinv := (hairyCycle_walk_inv p).2 (Nat.pos_of_ne_zero hp0)
            rcases hinv.2.2 with ⟨_, hml⟩ | ⟨hge, _⟩
            · refine ⟨(-(p.length : ℤ), false), .inl ?_, Fin.ext ?_⟩
              · rw [hvH, hairyLine_edist_spine_spine]; split_ifs
                · have hsub : (0 - -(p.length : ℤ)).toNat = p.length := by omega
                  rw [hsub, Nat.cast_lt]; exact hp_lt
                · omega
              · simp only [hcEmb, Bool.false_eq_true, ↓reduceIte, hcSpineVertex]
                exact hmod_inv u.1 p.length hinv.2.1 (hc0_val ▸ hml)
            · rw [hc0_val] at hge; omega
          · have hvH : vH = (0, true) := by simp [vH, hb]
            have hvC : vC = hcLeafVertex n a hn 0 := by simp [vC, vH, hb, hcEmb]
            have hleaf_val : vC.1 = a + n / 2 := by rw [hvC, hleaf0]
            have hinv := (hairyCycle_walk_inv p).2 (Nat.pos_of_ne_zero hp0)
            rcases hinv.2.2 with ⟨hlt, _⟩ | ⟨_, _, hml⟩
            · rw [hleaf_val] at hlt; omega
            · refine ⟨(-((p.length - 1 : ℕ) : ℤ), false), .inl ?_, Fin.ext ?_⟩
              · rw [hvH, hairyLine_edist_spine_leaf]; split_ifs
                · have hsub : (0 - -((p.length - 1 : ℕ) : ℤ)).toNat + 1 = p.length := by omega
                  rw [hsub, Nat.cast_lt]; exact hp_lt
                · omega
              · simp only [hcEmb, Bool.false_eq_true, ↓reduceIte, hcSpineVertex]
                exact hmod_inv u.1 (p.length - 1) hinv.2.1 (by rw [hleaf_val] at hml; omega)
      · have hne : (hairyCycleDigraph n).edist vC u ≠ ⊤ := hu.ne_top
        obtain ⟨p, hp⟩ := (hairyCycleDigraph n).exists_arrowWalk_length_eq_edist_of_ne_top hne
        have hp_lt : p.length < r := Nat.cast_lt.mp (hp.symm ▸ hu)
        by_cases hp0 : p.length = 0
        · refine ⟨vH, .inr ?_, ?_⟩
          · simp only [Digraph.edist_self]; exact_mod_cast hr
          · exact ((hairyCycle_walk_inv p).1 hp0).symm
        · cases hb : bRoot
          · have hvH : vH = (0, false) := by simp [vH, hb]
            have hvC : vC = hcSpineVertex n a hn 0 := by simp [vC, vH, hb, hcEmb]
            have hc0_val : vC.1 = a := by rw [hvC, hc0]
            have hinv := (hairyCycle_walk_inv p).2 (Nat.pos_of_ne_zero hp0)
            rw [hc0_val] at hinv
            rcases hinv.2.2 with ⟨_, hml⟩ | ⟨hu_ge, _, hml⟩
            · refine ⟨((p.length : ℤ), false), .inr ?_, Fin.ext ?_⟩
              · rw [hvH, hairyLine_edist_spine_spine]; split_ifs
                · have hsub : ((p.length : ℤ) - 0).toNat = p.length := by omega
                  rw [hsub, Nat.cast_lt]; exact hp_lt
                · omega
              · simp only [hcEmb, hcSpineVertex, Bool.false_eq_true, ↓reduceIte]
                apply Int.ofNat.inj
                simp only [Int.ofNat_eq_natCast, toNat_emod_cast_eq n hn, ← hml,
                  Int.natCast_emod, Nat.cast_add]
            · refine ⟨(((p.length - 1 : ℕ) : ℤ), true), .inr ?_, Fin.ext ?_⟩
              · rw [hvH, hairyLine_edist_spine_leaf]; split_ifs
                · have hsub : (((p.length - 1 : ℕ) : ℤ) - 0).toNat + 1 = p.length := by omega
                  rw [hsub, Nat.cast_lt]; exact hp_lt
                · omega
              · simp only [hcEmb, hcLeafVertex, ↓reduceIte]
                have hmod_nat : (((a : ℤ) + ((p.length - 1 : ℕ) : ℤ)) %
                    ((n / 2 : ℕ) : ℤ)).toNat = (a + (p.length - 1)) % (n / 2) := by
                  apply Int.ofNat.inj
                  simp only [Int.ofNat_eq_natCast, toNat_emod_cast_eq n hn, Int.natCast_emod,
                    Nat.cast_add]
                rw [hmod_nat, hml]; omega
          · have hvC : vC = hcLeafVertex n a hn 0 := by simp [vC, vH, hb, hcEmb]
            have hleaf_val : vC.1 = a + n / 2 := by rw [hvC, hleaf0]
            have hinv := (hairyCycle_walk_inv p).2 (Nat.pos_of_ne_zero hp0)
            rw [hleaf_val] at hinv; omega
  have hinj : Set.InjOn (hcEmb n a hn) (fbBallSet hairyLine vH r) := by
    intro p₁ hp1 p₂ hp2 heq
    have hb1 := hcEmb_ball_coord_bounds rfl hp1
    have hb2 := hcEmb_ball_coord_bounds rfl hp2
    cases h1 : p₁.2 <;> cases h2 : p₂.2
    · simp only [hcEmb, h1, h2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex, Fin.ext_iff] at heq
      have he : ((a : ℤ) + p₁.1) % ((n / 2 : ℕ) : ℤ) =
          ((a : ℤ) + p₂.1) % ((n / 2 : ℕ) : ℤ) := by
        have he' := congrArg (Nat.cast (R := ℤ)) heq
        rwa [toNat_emod_cast_eq n hn, toNat_emod_cast_eq n hn] at he'
      exact Prod.ext (hc_emod_inj hm hr a hb1 hb2 he) (h1.trans h2.symm)
    · simp only [hcEmb, h1, h2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex, hcLeafVertex,
        Fin.ext_iff] at heq
      have hlt := Int.emod_lt_of_pos ((a : ℤ) + p₁.1) (by omega : (0 : ℤ) < (n / 2 : ℕ)); omega
    · simp only [hcEmb, h1, h2, Bool.false_eq_true, ↓reduceIte, hcSpineVertex, hcLeafVertex,
        Fin.ext_iff] at heq
      have hlt := Int.emod_lt_of_pos ((a : ℤ) + p₂.1) (by omega : (0 : ℤ) < (n / 2 : ℕ)); omega
    · simp only [hcEmb, h1, h2, ↓reduceIte, hcLeafVertex, Fin.ext_iff] at heq
      have he : ((a : ℤ) + p₁.1) % ((n / 2 : ℕ) : ℤ) =
          ((a : ℤ) + p₂.1) % ((n / 2 : ℕ) : ℤ) := by
        have he' := congrArg (Nat.cast (R := ℤ)) (by
          omega : (((a : ℤ) + p₁.1) % ((n / 2 : ℕ) : ℤ)).toNat =
            (((a : ℤ) + p₂.1) % ((n / 2 : ℕ) : ℤ)).toNat)
        rwa [toNat_emod_cast_eq n hn, toNat_emod_cast_eq n hn] at he'
      exact Prod.ext (hc_emod_inj hm hr a hb1 hb2 he) (h1.trans h2.symm)
  let eIm := Equiv.Set.imageOfInjOn (hcEmb n a hn) (fbBallSet hairyLine vH r) hinj
  let eSet : ↥(hcEmb n a hn '' fbBallSet hairyLine vH r) ≃
      ↥(fbBallSet (hairyCycleDigraph n) vC r) :=
    { toFun := fun x ↦ ⟨x.1, him ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, him.symm ▸ y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  let eqv := eIm.trans eSet
  rw [isPointedDigraphIso_iff]
  refine ⟨{
    toIso :=
      { toFun := eqv.symm
        invFun := eqv
        left_inv := eqv.apply_symm_apply
        right_inv := eqv.symm_apply_apply
        map_rel_iff' := by
          intro x y
          simp only [Digraph.induce_adj]
          have hxf : (hcEmb n a hn) (eqv.symm x).1 = x.1 :=
            congrArg Subtype.val (Equiv.apply_symm_apply eqv x)
          have hyf : (hcEmb n a hn) (eqv.symm y).1 = y.1 :=
            congrArg Subtype.val (Equiv.apply_symm_apply eqv y)
          rw [← hxf, ← hyf]
          exact (hcEmb_adj_iff hn hr hm (hcEmb_ball_coord_bounds rfl (eqv.symm x).2)
            (hcEmb_ball_coord_bounds rfl (eqv.symm y).2)).symm }
    map_root' := eqv.symm_apply_eq.mpr (Subtype.ext (by
      simp only [eqv, Equiv.trans_apply, eSet, eIm, fbBallRoot_coe]
      change hcEmb n a _ (0, bRoot) = hcEmb n a hn (fbBallRoot hairyLine vH hr).1
      rw [fbBallRoot_coe])) }⟩

/-- Deterministic hairy-cycle sequence `n ↦ hairyCycleDigraph n` viewed on `Ω = Unit`. -/
def hairyCycleModel : (n : ℕ) → Unit → Digraph (Fin n) := fun n _ ↦ hairyCycleDigraph n

lemma hairyCycleModel_def (n : ℕ) (ω : Unit) :
    hairyCycleModel n ω = hairyCycleDigraph n := by rfl

theorem hairyCycle_isRandomDigraph (n : ℕ) :
    IsRandomDigraph (hairyCycleModel n) := by
  rw [isRandomDigraph_def]; intro _ _; trivial

theorem hairyCycle_tendstoFBLocalInProb :
    TendstoFBLocalInProb (Measure.dirac ()) hairyCycleModel hairyMixMeasure := by
  rw [tendstoFBLocalInProb_def]; intro f
  rw [tendstoInProb_iff_measureReal]; intro ε hε
  obtain ⟨δ_s, hδ_s_pos, hδ_s⟩ := Metric.continuousAt_iff.mp
    (f.continuous.continuousAt (x := spineRoot)) (ε / 4) (by positivity)
  obtain ⟨δ_l, hδ_l_pos, hδ_l⟩ := Metric.continuousAt_iff.mp
    (f.continuous.continuousAt (x := leafRoot)) (ε / 4) (by positivity)
  let r : ℕ := max 1 (max (Nat.ceil (1 / δ_s) + 1) (Nat.ceil (1 / δ_l) + 1))
  have hr1 : 1 ≤ r := le_max_left _ _
  have h1_s : 1 / (r : ℝ) < δ_s := by
    have hr_gt : 1 / δ_s < (r : ℝ) := by
      have : 1 / δ_s ≤ Nat.ceil (1 / δ_s) := Nat.le_ceil _
      have hr' : Nat.ceil (1 / δ_s) + 1 ≤ r := le_trans (le_max_left _ _) (le_max_right _ _)
      have : (Nat.ceil (1 / δ_s) : ℝ) + 1 ≤ r := by exact_mod_cast hr'
      linarith
    exact (div_lt_comm₀ (by positivity) hδ_s_pos).mpr hr_gt
  have h1_l : 1 / (r : ℝ) < δ_l := by
    have hr_gt : 1 / δ_l < (r : ℝ) := by
      have : 1 / δ_l ≤ Nat.ceil (1 / δ_l) := Nat.le_ceil _
      have hr' : Nat.ceil (1 / δ_l) + 1 ≤ r := le_trans (le_max_right _ _) (le_max_right _ _)
      have : (Nat.ceil (1 / δ_l) : ℝ) + 1 ≤ r := by exact_mod_cast hr'
      linarith
    exact (div_lt_comm₀ (by positivity) hδ_l_pos).mpr hr_gt
  let N₀ : ℕ := max (4 * r) (Nat.ceil ((4 * (‖f‖ + 1)) / ε) + 1)
  have htend : ∀ n ≥ N₀,
      |empiricalLocalMean (hairyCycleDigraph n) f -
        ∫ x, f x ∂(hairyMixMeasure : Measure RootedDigraphSpace)| < ε := fun n hn ↦ by
    have hn4r : 4 * r ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hn4 : 4 ≤ n := by omega
    rw [hairyMixMeasure_integral f f.continuous.measurable, empiricalLocalMean_def]
    let m := n / 2
    have hsplit : ∑ v : Fin n, f (finToRootedDigraphSpace (hairyCycleDigraph n) v) =
        (∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v)) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v)) +
        (∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 2 * m ≤ v.1),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v)) := by
      have hdis1 : Disjoint (Finset.univ.filter fun v : Fin n ↦ v.1 < m)
          (Finset.univ.filter fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m) :=
        Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega
      have hdis2 : Disjoint ((Finset.univ.filter fun v : Fin n ↦ v.1 < m) ∪
          Finset.univ.filter fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m)
          (Finset.univ.filter fun v : Fin n ↦ 2 * m ≤ v.1) :=
        Finset.disjoint_left.mpr fun v hv h2 ↦ by
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hv h2
          omega
      have huniv : ((Finset.univ.filter fun v : Fin n ↦ v.1 < m) ∪
          Finset.univ.filter fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m) ∪
          Finset.univ.filter fun v : Fin n ↦ 2 * m ≤ v.1 = Finset.univ := by
        ext v; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        omega
      rw [← Finset.sum_union hdis1, ← Finset.sum_union hdis2, huniv]
    have hcard_s : (Finset.univ.filter fun v : Fin n ↦ v.1 < m).card = m := by
      refine Finset.card_bij (fun v _ ↦ v.1)
        (fun v hv ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hv).2)
        (fun _ _ _ _ h ↦ Fin.ext h)
        (fun a ha ↦ ⟨⟨a, by have := Finset.mem_range.mp ha; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩) |>.trans
        (Finset.card_range m)
    have hcard_l : (Finset.univ.filter fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m).card = m := by
      refine (Finset.card_bij (fun v _ ↦ v.1 - m)
        (fun v hv ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hv).2; omega))
        (fun _ hv1 _ hv2 h ↦ by
          have h1 := (Finset.mem_filter.mp hv1).2; have h2 := (Finset.mem_filter.mp hv2).2
          exact Fin.ext (by omega)) ?_).trans (Finset.card_range m)
      intro a ha
      have ha' := Finset.mem_range.mp ha
      exact ⟨⟨a + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        by dsimp; omega⟩
    have hcard_r : (Finset.univ.filter fun v : Fin n ↦ 2 * m ≤ v.1).card ≤ 1 := by
      rw [Finset.card_le_one]; intro x hx y hy
      have hx' := (Finset.mem_filter.mp hx).2; have hy' := (Finset.mem_filter.mp hy).2
      exact Fin.ext (by omega)
    have hs_err : ∀ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m),
        |f (finToRootedDigraphSpace (hairyCycleDigraph n) v) - f spineRoot| < ε / 4 := by
      intro v hv
      have hva := (Finset.mem_filter.mp hv).2
      have hveq : v = hcEmb n v.1 hn4 (0, false) := Fin.ext (by
        dsimp [hcEmb, hcSpineVertex]
        rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _)
          (by exact_mod_cast (hva : v.1 < n / 2)), Int.toNat_natCast])
      have hbc := hairyCycle_ballClass_eq_of_four_mul_le hr1 hn4r hva false
      rw [← hveq] at hbc
      have hdist := (dist_lt_of_ballClass_eq hr1 (by simpa using hbc)).trans h1_s
      simpa [Real.dist_eq] using hδ_s hdist
    have hl_err : ∀ v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
        |f (finToRootedDigraphSpace (hairyCycleDigraph n) v) - f leafRoot| < ε / 4 := by
      intro v hv
      have hva := (Finset.mem_filter.mp hv).2
      have hveq : v = hcEmb n (v.1 - m) hn4 (0, true) := Fin.ext (by
        dsimp [hcEmb, hcLeafVertex]
        rw [add_zero, Int.emod_eq_of_lt (Nat.cast_nonneg _)
          (by exact_mod_cast (by omega : v.1 - m < n / 2)), Int.toNat_natCast]
        omega)
      have hbc := hairyCycle_ballClass_eq_of_four_mul_le hr1 hn4r (by omega : v.1 - m < m) true
      rw [← hveq] at hbc
      have hdist := (dist_lt_of_ballClass_eq hr1 (by simpa using hbc)).trans h1_l
      simpa [Real.dist_eq] using hδ_l hdist
    have hfs : |f spineRoot| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm spineRoot
    have hfl : |f leafRoot| ≤ ‖f‖ := by
      simpa [Real.norm_eq_abs] using f.norm_coe_le_norm leafRoot
    have hm_le : (m : ℝ) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : m ≤ n))
    have hn_big : (4 * (‖f‖ + 1)) / ε ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by
        exact_mod_cast (le_trans (Nat.le_add_right _ 1) (le_trans (le_max_right _ _) hn)))
    have hf_n : (n : ℝ)⁻¹ * (‖f‖ + 1) ≤ ε / 4 := by
      rw [inv_mul_eq_div, div_le_iff₀ hn_pos]
      have h1 := (div_le_iff₀ hε).mp hn_big
      linarith
    have hm_diff : |(m : ℝ) / (n : ℝ) - 1 / 2| ≤ 1 / (2 * (n : ℝ)) := by
      rw [abs_le]
      have hlo : (n : ℝ) ≤ 2 * m + 1 := by exact_mod_cast (by omega : n ≤ 2 * m + 1)
      have hhi : 2 * (m : ℝ) ≤ n := by exact_mod_cast (by omega : 2 * m ≤ n)
      constructor
      · rw [neg_le_sub_iff_le_add]; field_simp; linarith
      · rw [sub_le_iff_le_add]; field_simp; linarith
    have hm_bound : |((m : ℝ) / (n : ℝ) - 1 / 2) * (f spineRoot + f leafRoot)| ≤
        (n : ℝ)⁻¹ * ‖f‖ := by
      rw [abs_mul]
      calc |(m : ℝ) / (n : ℝ) - 1 / 2| * |f spineRoot + f leafRoot|
          ≤ (1 / (2 * (n : ℝ))) * (2 * ‖f‖) :=
            mul_le_mul hm_diff ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _)
              (by positivity)
        _ = (n : ℝ)⁻¹ * ‖f‖ := by field_simp [hn_pos.ne']
    have hS_bound :
        |(n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v) -
          (m : ℝ) / (n : ℝ) * f spineRoot| ≤ ε / 4 := by
      rw [show (m : ℝ) / (n : ℝ) * f spineRoot =
          (n : ℝ)⁻¹ * ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m), f spineRoot by
        simp [hcard_s, div_eq_inv_mul]; ring, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (n : ℝ)⁻¹ * |∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m),
              (f (finToRootedDigraphSpace (hairyCycleDigraph n) v) - f spineRoot)|
          ≤ (n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m),
              |f (finToRootedDigraphSpace (hairyCycleDigraph n) v) - f spineRoot| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m), (ε / 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ (hs_err v hv).le)
              (inv_nonneg.mpr hn_pos.le)
        _ = (m : ℝ) / (n : ℝ) * (ε / 4) := by simp [hcard_s, div_eq_inv_mul]; ring
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = ε / 4 := one_mul _
    have hL_bound :
        |(n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v) -
          (m : ℝ) / (n : ℝ) * f leafRoot| ≤ ε / 4 := by
      rw [show (m : ℝ) / (n : ℝ) * f leafRoot =
          (n : ℝ)⁻¹ * ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
            f leafRoot by simp [hcard_l, div_eq_inv_mul]; ring,
        ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      calc (n : ℝ)⁻¹ * |∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
              (f (finToRootedDigraphSpace (hairyCycleDigraph n) v) - f leafRoot)|
          ≤ (n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
              |f (finToRootedDigraphSpace (hairyCycleDigraph n) v) - f leafRoot| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
        _ ≤ (n : ℝ)⁻¹ * ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
              (ε / 4) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v hv ↦ (hl_err v hv).le)
              (inv_nonneg.mpr hn_pos.le)
        _ = (m : ℝ) / (n : ℝ) * (ε / 4) := by simp [hcard_l, div_eq_inv_mul]; ring
        _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = ε / 4 := one_mul _
    have hR_bound :
        |(n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 2 * m ≤ v.1),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v)| ≤ (n : ℝ)⁻¹ * ‖f‖ := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hn_pos.le)
      calc |∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 2 * m ≤ v.1),
              f (finToRootedDigraphSpace (hairyCycleDigraph n) v)|
          ≤ ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 2 * m ≤ v.1),
              |f (finToRootedDigraphSpace (hairyCycleDigraph n) v)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v ∈ Finset.univ.filter (fun v : Fin n ↦ 2 * m ≤ v.1), ‖f‖ :=
            Finset.sum_le_sum fun v _ ↦ by
              simpa [Real.norm_eq_abs] using f.norm_coe_le_norm _
        _ ≤ 1 * ‖f‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_r) (norm_nonneg f)
        _ = ‖f‖ := one_mul _
    have htri := abs_add_le
      (((n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v) - (m : ℝ) / (n : ℝ) * f spineRoot) +
        ((n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v) - (m : ℝ) / (n : ℝ) * f leafRoot) +
        ((n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 2 * m ≤ v.1),
          f (finToRootedDigraphSpace (hairyCycleDigraph n) v)))
      (((m : ℝ) / (n : ℝ) - 1 / 2) * (f spineRoot + f leafRoot))
    have hsum_eq :
        (((n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ v.1 < m),
            f (finToRootedDigraphSpace (hairyCycleDigraph n) v) -
            (m : ℝ) / (n : ℝ) * f spineRoot) +
          ((n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ m ≤ v.1 ∧ v.1 < 2 * m),
            f (finToRootedDigraphSpace (hairyCycleDigraph n) v) -
            (m : ℝ) / (n : ℝ) * f leafRoot) +
          ((n : ℝ)⁻¹ * ∑ v ∈ Finset.univ.filter (fun v : Fin n ↦ 2 * m ≤ v.1),
            f (finToRootedDigraphSpace (hairyCycleDigraph n) v))) +
          ((m : ℝ) / (n : ℝ) - 1 / 2) * (f spineRoot + f leafRoot) =
        (n : ℝ)⁻¹ * ∑ v : Fin n, f (finToRootedDigraphSpace (hairyCycleDigraph n) v) -
          (1 / 2 * f spineRoot + 1 / 2 * f leafRoot) := by
      rw [hsplit]; ring
    rw [hsum_eq] at htri
    have htri1 := (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hS_bound hL_bound)) hR_bound)
    have hfn_lt : (n : ℝ)⁻¹ * ‖f‖ < ε / 4 := by
      have hpos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
      linarith
    linarith
  exact tendsto_atTop_of_eventually_const (i₀ := N₀) fun n hn ↦ by
    have hempty : {ω : Unit | ε ≤ |empiricalLocalMean (hairyCycleModel n ω) f -
        ∫ x, f x ∂(hairyMixMeasure : Measure RootedDigraphSpace)|} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      rw [hairyCycleModel_def]; exact htend n hn
    simp [hempty]

theorem hairyCycle_isLocallyTreeLike :
    IsLocallyTreeLike (Measure.dirac ()) hairyCycleModel hairyMixMeasure :=
  (isLocallyTreeLike_def _ _ _).mpr ⟨hairyCycle_tendstoFBLocalInProb, hairyMixMeasure_acyclic_univ⟩

theorem hairyCycle_almostLocalGiantCond :
    AlmostLocalGiantCond (Measure.dirac ()) hairyCycleModel := by
  rw [almostLocalGiantCond_def]
  refine tendsto_atTop_of_eventually_const (i₀ := 2) fun k hk ↦ ?_
  have hzero : (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ *
      ∫ ω : Unit, (largePairCount (hairyCycleModel n ω) k : ℝ) ∂(Measure.dirac ())) =
      fun _ ↦ 0 := by
    ext n; simp [hairyCycleModel_def, hairyCycle_largePairCount_zero n hk]
  rw [hzero]; simp

private lemma uniformIntegrable_of_bound {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {X : ι → α → ℝ} (hXm : ∀ i, AEStronglyMeasurable (X i) μ) (C : ℝ≥0)
    (hX : ∀ i a, ‖X i a‖ ≤ (C : ℝ)) : UniformIntegrable X 1 μ := by
  refine MeasureTheory.uniformIntegrable_of le_rfl ENNReal.one_ne_top hXm fun _ _ ↦
    ⟨C + 1, fun i ↦ ?_⟩
  have h0 : ({a : α | (C + 1 : ℝ≥0) ≤ ‖X i a‖₊} : Set α) = ∅ := by
    ext a; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have ha : (‖X i a‖₊ : ℝ) ≤ C := by simpa [coe_nnNorm] using hX i a
    exact NNReal.coe_lt_coe.mp (ha.trans_lt (by push_cast; linarith))
  simp [h0]

theorem hairyCycle_uniformIntegrable_inDeg :
    UniformIntegrable (randInDeg hairyCycleModel) 1 (Measure.prod (Measure.dirac ()) rootLaw) := by
  refine uniformIntegrable_of_bound (C := (1 : ℝ≥0)) (fun n ↦ ?_) (fun n p ↦ ?_)
  · exact (measurable_randInDeg (G := hairyCycleModel)
      hairyCycle_isRandomDigraph n).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (randInDeg_nonneg hairyCycleModel n p)]
    cases n with
    | zero => simp
    | succ m =>
      rw [randInDeg_apply_of_ne_zero, hairyCycleModel_def]
      exact_mod_cast hairyCycle_inDegree_le_one (m + 1) _

theorem hairyCycle_uniformIntegrable_outDeg :
    UniformIntegrable (randOutDeg hairyCycleModel) 1
      (Measure.prod (Measure.dirac ()) rootLaw) := by
  refine uniformIntegrable_of_bound (C := (2 : ℝ≥0)) (fun n ↦ ?_) (fun n p ↦ ?_)
  · exact (measurable_randOutDeg (G := hairyCycleModel)
      hairyCycle_isRandomDigraph n).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (randOutDeg_nonneg hairyCycleModel n p)]
    cases n with
    | zero => simp
    | succ m =>
      rw [randOutDeg_apply_of_ne_zero, hairyCycleModel_def]
      exact_mod_cast hairyCycle_outDegree_le_two (m + 1) _

end HairyCycleLocalConv

end Papers.arxiv_2403_02137
