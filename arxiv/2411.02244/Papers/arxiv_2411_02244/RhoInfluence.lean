module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoyang Chen, Lvzhou Li, Jingquan Luo,
   "Tolerant Quantum Junta Testing", arXiv:2411.02244, https://arxiv.org/abs/2411.02244.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02244.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.Hypergraph.BaranyaiRegular
import Papers.arxiv_2411_02244.PauliInfluence

/-!
# Random `ρ`-Biased Subset Influence & Legal Covers (`arXiv:2411.02244`, Sec. 4.1 & App. A)

This module proves the Baranyai-based legal cover packing lemma and the `ρ`-subset influence
comparison inequality of `arXiv:2411.02244`:

## Main results

* `lemma_legal_collection` (`main.tex` Lemma `lemma:legal collection`, Baranyai 1974 / Blais
  et al. 2019): existence and tightness of a legal collection of `s'`-covers of an `s`-element
  set `S` of size `⌊C(s, s') / ⌈s / s'⌉⌋`, derived from
  `Hypergraph.baranyai_partition` in `PaperLib.Combinatorics.Hypergraph.BaranyaiRegular`.
* `rhoSubsetPMF_apply` and `rhoSubsetPMF_expect_influence`: exact point masses and expectation
  identity connecting `rhoSubsetPMF` and `rhoSubsetInfluence`.
* `lemma_rho_influence_and_influence` (`main.tex` Lemma `lemma:rho influence and influence`,
  Appendix A): `(ρ / 3) Inf_U[φ_ℐ(S)] ≤ E_{S' ~_ρ S}[Inf_U[φ_ℐ(S')]] ≤ Inf_U[φ_ℐ(S)]`.
-/

public section

namespace Papers.arxiv_2411_02244

open Finset Cslib.Probability.PMF
open scoped ENNReal

/-! ### 1. Legal Collections of Covers (`main.tex` Lemma `lemma:legal collection`) -/

/-- Exact integer formula for `⌈s / s'⌉` when `1 ≤ s'`. -/
private lemma nat_ceil_div_eq {s s' : ℕ} (hs' : 1 ≤ s') :
    Nat.ceil ((s : ℝ) / (s' : ℝ)) = (s + s' - 1) / s' := by
  have hs'_pos : (0 : ℝ) < (s' : ℝ) := by exact_mod_cast hs'
  apply le_antisymm
  · rw [Nat.ceil_le, div_le_iff₀ hs'_pos]
    have hnat : s ≤ ((s + s' - 1) / s') * s' := by
      have hdiv := Nat.div_add_mod (s + s' - 1) s'
      rw [mul_comm] at hdiv
      have hmod : (s + s' - 1) % s' < s' := Nat.mod_lt _ hs'
      omega
    exact_mod_cast hnat
  · by_contra hlt
    push Not at hlt
    have hlt' : Nat.ceil ((s : ℝ) / (s' : ℝ)) + 1 ≤ (s + s' - 1) / s' := hlt
    have hmul : (Nat.ceil ((s : ℝ) / (s' : ℝ)) + 1) * s' ≤ s + s' - 1 := by
      calc (Nat.ceil ((s : ℝ) / (s' : ℝ)) + 1) * s'
          ≤ ((s + s' - 1) / s') * s' := Nat.mul_le_mul_right s' hlt'
        _ ≤ s + s' - 1 := Nat.div_mul_le_self _ _
    have hceil : (s : ℝ) / (s' : ℝ) ≤ (Nat.ceil ((s : ℝ) / (s' : ℝ)) : ℝ) := Nat.le_ceil _
    have hreal : (s : ℝ) ≤ (Nat.ceil ((s : ℝ) / (s' : ℝ)) : ℝ) * (s' : ℝ) :=
      (div_le_iff₀ hs'_pos).mp hceil
    have hnat : s ≤ Nat.ceil ((s : ℝ) / (s' : ℝ)) * s' := by exact_mod_cast hreal
    rw [add_mul, one_mul] at hmul
    omega

/-- Upper bound (tightness) for `main.tex` Lemma `lemma:legal collection`: any legal collection
of `s'`-covers of `S` has size at most `⌊C(|S|, s') / ⌈|S| / s'⌉⌋`. -/
theorem card_le_of_isLegalCollectionOfCovers {α : Type*} [DecidableEq α]
    (S : Finset α) {s' : ℕ} (hs' : 1 ≤ s') (hss' : s' ≤ S.card)
    {𝒞 : Finset (Finset (Finset α))} (h𝒞 : IsLegalCollectionOfCovers S s' 𝒞) :
    𝒞.card ≤ Nat.choose S.card s' / Nat.ceil ((S.card : ℝ) / (s' : ℝ)) := by
  rw [isLegalCollectionOfCovers_iff] at h𝒞
  rcases h𝒞 with ⟨hcov, hdisj⟩
  have hceil_pos : 0 < Nat.ceil ((S.card : ℝ) / (s' : ℝ)) := by
    rw [nat_ceil_div_eq hs']
    exact Nat.div_pos (by omega) hs'
  have hcover_lb : ∀ C ∈ 𝒞, Nat.ceil ((S.card : ℝ) / (s' : ℝ)) ≤ C.card := by
    intro C hC
    rcases isCover_iff.mp (hcov C hC) with ⟨hsub, hunion⟩
    have hcard_le : S.card ≤ C.card * s' := by
      calc S.card
          = (C.biUnion id).card := by rw [hunion]
        _ ≤ ∑ Y ∈ C, Y.card := Finset.card_biUnion_le
        _ = ∑ _Y ∈ C, s' := Finset.sum_congr rfl fun Y hY =>
              (Finset.mem_powersetCard.mp (hsub hY)).2
        _ = C.card * s' := by simp
    have hs'_pos : (0 : ℝ) < (s' : ℝ) := by exact_mod_cast hs'
    rw [Nat.ceil_le, div_le_iff₀ hs'_pos]
    exact_mod_cast hcard_le
  have hbiUnion_sub : 𝒞.biUnion id ⊆ S.powersetCard s' := by
    intro Y hY
    rcases Finset.mem_biUnion.mp hY with ⟨C, hC, hYC⟩
    exact (isCover_iff.mp (hcov C hC)).1 hYC
  have hsum_le : 𝒞.card * Nat.ceil ((S.card : ℝ) / (s' : ℝ)) ≤ Nat.choose S.card s' := by
    calc 𝒞.card * Nat.ceil ((S.card : ℝ) / (s' : ℝ))
        = ∑ _C ∈ 𝒞, Nat.ceil ((S.card : ℝ) / (s' : ℝ)) := by simp
      _ ≤ ∑ C ∈ 𝒞, C.card := Finset.sum_le_sum hcover_lb
      _ = (𝒞.biUnion id).card := (Finset.card_biUnion (fun C₁ hC₁ C₂ hC₂ hne =>
            hdisj hC₁ hC₂ hne)).symm
      _ ≤ (S.powersetCard s').card := Finset.card_le_card hbiUnion_sub
      _ = Nat.choose S.card s' := Finset.card_powersetCard s' S
  exact (Nat.le_div_iff_mul_le hceil_pos).mpr hsum_le

/-- **Existence and tightness of a legal collection of covers** (`main.tex` Lemma
`lemma:legal collection`, Baranyai 1974 / Blais et al. 2019): for any set `S` of `s` elements
and `1 ≤ s' ≤ s`, there exists a legal collection of `s'`-covers of `S` of size at least
`⌊C(s, s') / ⌈s / s'⌉⌋`, and no legal collection can exceed this bound. -/
theorem lemma_legal_collection {α : Type*} [DecidableEq α]
    (S : Finset α) {s' : ℕ} (hs' : 1 ≤ s') (hss' : s' ≤ S.card) :
    (∃ 𝒞 : Finset (Finset (Finset α)),
      IsLegalCollectionOfCovers S s' 𝒞 ∧
        Nat.choose S.card s' / Nat.ceil ((S.card : ℝ) / (s' : ℝ)) ≤ 𝒞.card) ∧
    (∀ 𝒞 : Finset (Finset (Finset α)),
      IsLegalCollectionOfCovers S s' 𝒞 →
        𝒞.card ≤ Nat.choose S.card s' / Nat.ceil ((S.card : ℝ) / (s' : ℝ))) := by
  refine ⟨?_, fun 𝒞 h𝒞 => card_le_of_isLegalCollectionOfCovers S hs' hss' h𝒞⟩
  set s : ℕ := S.card
  set m : ℕ := Nat.ceil ((s : ℝ) / (s' : ℝ))
  have hm_eq : m = (s + s' - 1) / s' := nat_ceil_div_eq hs'
  have hm_pos : 1 ≤ m := by
    rw [hm_eq]
    exact Nat.div_pos (by omega) hs'
  have hm_mul : s ≤ s' * m := by
    have hs'_pos : (0 : ℝ) < (s' : ℝ) := by exact_mod_cast hs'
    have hceil : (s : ℝ) / (s' : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
    have hreal : (s : ℝ) ≤ (s' : ℝ) * (m : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ hs'_pos).mp hceil
    exact_mod_cast hreal
  set r : ℕ := Nat.choose s s' / m
  set rem : ℕ := Nat.choose s s' % m
  let a : Fin (r + 1) → ℕ := fun j => if j.val < r then m else rem
  have ha : ∑ j : Fin (r + 1), a j = Nat.choose s s' := by
    rw [Fin.sum_univ_castSucc]
    have hinit : ∀ j : Fin r, a j.castSucc = m := fun j => by simp [a, j.isLt]
    have hlast : a (Fin.last r) = rem := by simp [a]
    simp_rw [hinit, hlast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [mul_comm]
    exact Nat.div_add_mod (Nat.choose s s') m
  obtain ⟨E, hUnion, hDisj, hCard, hDeg⟩ := Hypergraph.baranyai_partition s s' (r + 1) a ha
  -- Transport `E 0, ..., E (r - 1)` from `Fin s` to `S`
  let e : Fin s ≃ S := (S.equivFinOfCardEq rfl).symm
  let emb : Fin s ↪ α := e.toEmbedding.trans (Function.Embedding.subtype _)
  let mapSet : Finset (Fin s) ↪ Finset α := (Finset.mapEmbedding emb).toEmbedding
  let mapCov : Finset (Finset (Fin s)) ↪ Finset (Finset α) :=
    (Finset.mapEmbedding mapSet).toEmbedding
  let cov (j : Fin r) : Finset (Finset α) := mapCov (E j.castSucc)
  have hcov_inj : Function.Injective cov := by
    intro j₁ j₂ hEq
    have hEq' : E j₁.castSucc = E j₂.castSucc := mapCov.injective hEq
    by_contra hne
    have hne' : j₁.castSucc ≠ j₂.castSucc := fun h => hne (Fin.castSucc_inj.mp h)
    have hd : Disjoint (E j₁.castSucc) (E j₂.castSucc) := hDisj hne'
    rw [hEq', disjoint_self] at hd
    have hc := hCard j₂.castSucc
    rw [Finset.bot_eq_empty] at hd
    rw [hd, Finset.card_empty] at hc
    simp only [a, Fin.val_castSucc, j₂.isLt, ↓reduceIte] at hc
    omega
  let 𝒞 : Finset (Finset (Finset α)) := (Finset.univ : Finset (Fin r)).image cov
  refine ⟨𝒞, ?_, ?_⟩
  · rw [isLegalCollectionOfCovers_iff]
    refine ⟨?_, ?_⟩
    · intro C hC
      rcases Finset.mem_image.mp hC with ⟨j, _, rfl⟩
      rw [isCover_iff]
      refine ⟨?_, ?_⟩
      · intro Y hY
        rcases Finset.mem_map.mp hY with ⟨X, hXE, rfl⟩
        have hXpow : X ∈ (Finset.univ : Finset (Fin s)).powersetCard s' := by
          rw [hUnion]
          exact Finset.mem_biUnion.mpr ⟨j.castSucc, Finset.mem_univ _, hXE⟩
        have hXcard : X.card = s' := (Finset.mem_powersetCard.mp hXpow).2
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro x hx
          rcases Finset.mem_map.mp hx with ⟨v, _, rfl⟩
          exact (e v).2
        · simpa [mapSet] using hXcard
      · ext x
        simp only [Finset.mem_biUnion, id_eq]
        constructor
        · rintro ⟨Y, hY, hxY⟩
          rcases Finset.mem_map.mp hY with ⟨X, _, rfl⟩
          rcases Finset.mem_map.mp hxY with ⟨v, _, rfl⟩
          exact (e v).2
        · intro hxS
          let v : Fin s := e.symm ⟨x, hxS⟩
          have hv_deg := (hDeg j.castSucc v).1
          have hq_ge1 : (1 : ℚ) ≤ ((s' * a j.castSucc : ℚ) / (s : ℚ)) := by
            have hs_pos : (0 : ℚ) < (s : ℚ) := by exact_mod_cast (show 0 < s by omega)
            rw [le_div_iff₀ hs_pos, one_mul]
            have ha_eq : a j.castSucc = m := by simp [a, j.isLt]
            rw [ha_eq]
            exact_mod_cast hm_mul
          have hfl : (1 : ℤ) ≤ ⌊(s' * a j.castSucc : ℚ) / (s : ℚ)⌋ :=
            Int.le_floor.mpr (by exact_mod_cast hq_ge1)
          have hpos : 0 < ((E j.castSucc).filter (v ∈ ·)).card := by omega
          obtain ⟨X, hXfilt⟩ := Finset.card_pos.mp hpos
          rcases Finset.mem_filter.mp hXfilt with ⟨hXE, hvX⟩
          refine ⟨mapSet X, Finset.mem_map.mpr ⟨X, hXE, rfl⟩, ?_⟩
          refine Finset.mem_map.mpr ⟨v, hvX, ?_⟩
          simp [emb, v]
    · intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨j₂, _, rfl⟩
      have hjne : j₁.castSucc ≠ j₂.castSucc := fun h =>
        hne (congrArg cov (Fin.castSucc_inj.mp h))
      have hd : Disjoint (E j₁.castSucc) (E j₂.castSucc) := hDisj hjne
      rw [Finset.disjoint_left] at hd ⊢
      intro Y hY₁ hY₂
      rcases Finset.mem_map.mp hY₁ with ⟨X₁, hX₁, rfl⟩
      rcases Finset.mem_map.mp hY₂ with ⟨X₂, hX₂, hEq⟩
      exact hd hX₁ (mapSet.injective hEq ▸ hX₂)
  · rw [Finset.card_image_of_injective _ hcov_inj, Finset.card_univ, Fintype.card_fin]

/-- Arithmetic inequality `⌊C(s, s') / ⌈s / s'⌉⌋ ≥ (1/3) C(s - 1, s' - 1)` for all
`1 ≤ s' ≤ s` (`main.tex` Appendix A, line 667). -/
private lemma legal_cover_count_ge_one_third_choose {s s' : ℕ} (hs' : 1 ≤ s') (hss' : s' ≤ s) :
    (1 / 3 : ℝ) * (Nat.choose (s - 1) (s' - 1) : ℝ) ≤
      (Nat.choose s s' / Nat.ceil ((s : ℝ) / (s' : ℝ)) : ℕ) := by
  have hceil_eq : Nat.ceil ((s : ℝ) / (s' : ℝ)) = (s + s' - 1) / s' := nat_ceil_div_eq hs'
  rw [hceil_eq]
  set m : ℕ := (s + s' - 1) / s'
  have hm_pos : 1 ≤ m := Nat.div_pos (by omega) hs'
  have hm_le : m * s' ≤ s + s' - 1 := Nat.div_mul_le_self _ _
  -- Special boundary cases `s' = 1` and `s' = s`
  by_cases h1 : s' = 1
  · subst h1
    have hm_val : m = s := by simp [m]
    rw [hm_val, Nat.choose_one_right, Nat.div_self (by omega), Nat.choose_zero_right]
    norm_num
  · by_cases htop : s' = s
    · subst htop
      have hm_val : m = 1 := by
        have hlt : 2 * s' - 1 < 2 * s' := by omega
        have hge : 1 * s' ≤ s' + s' - 1 := by omega
        have : (s' + s' - 1) / s' = 1 := by
          apply le_antisymm
          · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hs').mpr (by omega))
          · exact Nat.div_pos (by omega) hs'
        simpa [m] using this
      rw [hm_val, Nat.choose_self, Nat.choose_self, Nat.div_one]
      norm_num
    · -- Interior case: `2 ≤ s' < s`, so `B = C(s - 1, s' - 1) ≥ 2`
      set B : ℕ := Nat.choose (s - 1) (s' - 1)
      have hB_ge : 2 ≤ B := by
        have hle : s' ≤ s - 1 := by omega
        have hmon : Nat.choose s' (s' - 1) ≤ B := Nat.choose_le_choose (s' - 1) hle
        have hval : Nat.choose s' (s' - 1) = s' := by
          rw [Nat.choose_symm (by omega), Nat.choose_one_right]
        omega
      have hid : s' * Nat.choose s s' = s * B := by
        have h := Nat.add_one_mul_choose_eq (s - 1) (s' - 1)
        have hs_eq : s - 1 + 1 = s := by omega
        have hs'_eq : s' - 1 + 1 = s' := by omega
        rw [hs_eq, hs'_eq] at h
        rw [mul_comm (Nat.choose s s') s'] at h
        exact h.symm
      -- Show `B ≤ 3 * (Nat.choose s s' / m)` in `ℕ`, i.e., `B / 3 ≤ Nat.choose s s' / m`
      -- Specifically: `m * s' < 2 * s` (since `s' < s` and `m * s' ≤ s + s' - 1 < 2 * s`),
      -- so `2 * Nat.choose s s' > m * B`, hence `2 * (Nat.choose s s' / m) + 1 ≥ B`,
      -- and for `B ≥ 2` this implies `3 * (Nat.choose s s' / m) ≥ B`!
      have hms_lt : m * s' < 2 * s := by omega
      have h2C_gt : m * B < 2 * Nat.choose s s' := by
        have hmul : s' * (m * B) < s' * (2 * Nat.choose s s') := by
          calc s' * (m * B)
              = (m * s') * B := by ring
            _ < (2 * s) * B := Nat.mul_lt_mul_of_pos_right hms_lt (by omega)
            _ = 2 * (s * B) := by ring
            _ = 2 * (s' * Nat.choose s s') := by rw [← hid]
            _ = s' * (2 * Nat.choose s s') := by ring
        exact Nat.lt_of_mul_lt_mul_left hmul
      set q : ℕ := Nat.choose s s' / m
      have hdiv : Nat.choose s s' < (q + 1) * m := by
        have hlt := Nat.lt_div_mul_add (a := Nat.choose s s') (b := m) (by omega)
        rw [add_mul, one_mul]
        exact hlt
      have hB_lt : B < 2 * (q + 1) := by
        have : m * B < m * (2 * (q + 1)) := by
          calc m * B < 2 * Nat.choose s s' := h2C_gt
            _ < 2 * ((q + 1) * m) := Nat.mul_lt_mul_of_pos_left hdiv (by norm_num)
            _ = m * (2 * (q + 1)) := by ring
        exact Nat.lt_of_mul_lt_mul_left this
      have h3q_ge : B ≤ 3 * q := by omega
      have h3q_real : (B : ℝ) ≤ 3 * (q : ℝ) := by exact_mod_cast h3q_ge
      linarith

/-! ### 2. `ρ`-Biased Subset PMF and `lemma:rho influence and influence` -/

/-- Point mass of `rhoSubsetPMF S ρ` at any finite subset `T`. -/
theorem rhoSubsetPMF_apply {α : Type*} [DecidableEq α] (S : Finset α)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (T : Finset α) :
    rhoSubsetPMF S ρ hρ0 hρ1 T =
      if T ⊆ S then ENNReal.ofReal (ρ ^ T.card * (1 - ρ) ^ (S.card - T.card)) else 0 := by
  rw [rhoSubsetPMF_eq_map, PMF.map_apply, tsum_fintype]
  by_cases hTS : T ⊆ S
  · simp only [hTS, ↓reduceIte]
    let f₀ : S → Bool := fun i => decide (i.1 ∈ T)
    have hchar : ∀ f : S → Bool,
        (T = (S.attach.filter (fun i => f i = true)).map ⟨Subtype.val, Subtype.val_injective⟩) ↔
          f = f₀ := by
      intro f
      constructor
      · intro h
        funext ⟨x, hx⟩
        have hmem : x ∈ T ↔ f ⟨x, hx⟩ = true := by
          rw [h]
          simp [hx]
        by_cases hfx : f ⟨x, hx⟩ = true
        · simp [f₀, hfx, hmem.mpr hfx]
        · have hnot : x ∉ T := fun hm => hfx (hmem.mp hm)
          have hfb : f ⟨x, hx⟩ = false := Bool.eq_false_iff.mpr hfx
          simp [f₀, hfb, hnot]
      · intro h
        subst h
        ext x
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk, f₀, decide_eq_true_eq]
        constructor
        · intro hxT
          exact ⟨⟨x, hTS hxT⟩, hxT, rfl⟩
        · rintro ⟨⟨y, _⟩, hyT, rfl⟩
          exact hyT
    rw [Finset.sum_eq_single f₀]
    · have hEqT : (S.attach.filter (fun i => f₀ i = true)).map
          ⟨Subtype.val, Subtype.val_injective⟩ = T := ((hchar f₀).mpr rfl).symm
      simp only [hEqT, ↓reduceIte, pi_apply]
      let TS : Finset S := Finset.univ.filter fun i : S => i.1 ∈ T
      have hcardTS : TS.card = T.card := by
        have hmap : TS.map ⟨Subtype.val, Subtype.val_injective⟩ = T := by
          ext x
          simp only [TS, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk]
          exact ⟨by rintro ⟨⟨y, _⟩, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hTS hx⟩, hx, rfl⟩⟩
        rw [← hmap, Finset.card_map]
      have hprod : (∏ i : S, bernoulliPMF ρ hρ0 hρ1 (f₀ i)) =
          (∏ _i ∈ TS, ENNReal.ofReal ρ) * (∏ _i ∈ TSᶜ, ENNReal.ofReal (1 - ρ)) := by
        rw [← Finset.prod_mul_prod_compl TS (fun i : S => bernoulliPMF ρ hρ0 hρ1 (f₀ i))]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hmem : i.1 ∈ T := (Finset.mem_filter.mp hi).2
          simp [f₀, hmem]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hnot : i.1 ∉ T := by simpa [TS] using Finset.mem_compl.mp hi
          simp [f₀, hnot]
      rw [hprod, Finset.prod_const, Finset.prod_const, Finset.card_compl, Fintype.card_coe, hcardTS]
      have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
      rw [← ENNReal.ofReal_pow hρ0, ← ENNReal.ofReal_pow h1ρ,
        ← ENNReal.ofReal_mul (pow_nonneg hρ0 _)]
    · intro f _ hf
      have hne : ¬ (T = (S.attach.filter (fun i => f i = true)).map
          ⟨Subtype.val, Subtype.val_injective⟩) := mt (hchar f).mp hf
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ f₀) h
  · simp only [hTS, ↓reduceIte]
    refine Finset.sum_eq_zero fun f _ => ?_
    have hne : ¬ (T = (S.attach.filter (fun i => f i = true)).map
        ⟨Subtype.val, Subtype.val_injective⟩) := by
      intro h
      apply hTS
      intro x hx
      rw [h] at hx
      rcases Finset.mem_map.mp hx with ⟨⟨y, hyS⟩, _, rfl⟩
      exact hyS
    simp [hne]

/-- The expectation of `Inf_U[φ_ℐ(S')]` under `S' ~_ρ S` equals `rhoSubsetInfluence U part S ρ`. -/
theorem rhoSubsetPMF_expect_influence {n l : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (part : Fin n → Fin l)
    (S : Finset (Fin l)) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∑ T : Finset (Fin l),
        (rhoSubsetPMF S ρ hρ0 hρ1 T).toReal * influence U (partUnion part T) =
      rhoSubsetInfluence U part S ρ := by
  rw [rhoSubsetInfluence_eq_sum]
  symm
  refine (Finset.sum_congr rfl fun T hT => ?_).trans
    (Finset.sum_subset (Finset.subset_univ _) ?_)
  · have hTS : T ⊆ S := Finset.mem_powerset.mp hT
    have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
    simp only [rhoSubsetPMF_apply, hTS, ↓reduceIte]
    rw [ENNReal.toReal_ofReal (by positivity)]
  · intro T _ hT
    have hnot : ¬ T ⊆ S := by simpa [Finset.mem_powerset] using hT
    simp [rhoSubsetPMF_apply, hnot]

/-- **Lemma `lemma:rho influence and influence`** (`main.tex:480-483` & Appendix A):
for any partition `part : Fin n → Fin l`, subset `S ⊆ [l]`, `ρ ∈ [0, 1]`, and operator `U`,
`(ρ / 3) Inf_U[φ_ℐ(S)] ≤ E_{S' ~_ρ S}[Inf_U[φ_ℐ(S')]] ≤ Inf_U[φ_ℐ(S)]`. -/
theorem lemma_rho_influence_and_influence {n l : ℕ}
    (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (part : Fin n → Fin l)
    (S : Finset (Fin l)) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    (ρ / 3) * influence U (partUnion part S) ≤ rhoSubsetInfluence U part S ρ ∧
      rhoSubsetInfluence U part S ρ ≤ influence U (partUnion part S) := by
  have h1ρ : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ1
  constructor
  · -- Lower bound: group `S.powerset` by cardinality `s' ∈ {0, ..., |S|}`
    by_cases hSempty : S = ∅
    · subst hSempty
      have hpu : partUnion part ∅ = ∅ := by ext i; simp
      rw [hpu, influence_empty, mul_zero, rhoSubsetInfluence_eq_sum]
      simp [hpu]
    · have hs_pos : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hSempty)
      set s : ℕ := S.card
      -- Partition `S.powerset` by `s' ∈ range (s + 1)`
      have hpow_part :
          S.powerset = (Finset.range (s + 1)).biUnion (fun s' => S.powersetCard s') := by
        ext T
        simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
          Finset.mem_powersetCard]
        constructor
        · intro hTS
          exact ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card hTS), hTS, rfl⟩
        · rintro ⟨_, _, hTS, _⟩
          exact hTS
      have hpow_disj : Set.PairwiseDisjoint (Finset.range (s + 1) : Set ℕ)
          (fun s' => S.powersetCard s') := by
        intro a _ b _ hab
        change Disjoint (S.powersetCard a) (S.powersetCard b)
        rw [Finset.disjoint_left]
        intro T hTa hTb
        exact hab ((Finset.mem_powersetCard.mp hTa).2.symm.trans (Finset.mem_powersetCard.mp hTb).2)
      have hsum_by_card : rhoSubsetInfluence U part S ρ =
          ∑ s' ∈ Finset.range (s + 1),
            ρ ^ s' * (1 - ρ) ^ (s - s') *
              ∑ T ∈ S.powersetCard s', influence U (partUnion part T) := by
        rw [rhoSubsetInfluence_eq_sum, hpow_part, Finset.sum_biUnion hpow_disj]
        refine Finset.sum_congr rfl fun s' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [(Finset.mem_powersetCard.mp hT).2]
      -- Drop the `s' = 0` term (which is `0`) and shift index to `j = s' - 1 ∈ range s`
      have hlayer_lb : ∀ s' : ℕ, 1 ≤ s' → s' ≤ s →
          (1 / 3 : ℝ) * (Nat.choose (s - 1) (s' - 1) : ℝ) * influence U (partUnion part S) ≤
            ∑ T ∈ S.powersetCard s', influence U (partUnion part T) := by
        intro s' hs' hss'
        obtain ⟨⟨𝒞, h𝒞_legal, h𝒞_card⟩, _⟩ := lemma_legal_collection S hs' hss'
        rcases isLegalCollectionOfCovers_iff.mp h𝒞_legal with ⟨hcov, hdisj⟩
        have hcover_ge : ∀ C ∈ 𝒞,
            influence U (partUnion part S) ≤ ∑ T ∈ C, influence U (partUnion part T) := by
          intro C hC
          have hunion : (C.biUnion fun T => partUnion part T) = partUnion part S := by
            ext i
            simp only [Finset.mem_biUnion, mem_partUnion_iff]
            have hbiU := (isCover_iff.mp (hcov C hC)).2
            rw [← hbiU]
            simp
          rw [← hunion]
          exact influence_biUnion_le U C (fun T => partUnion part T)
        have hbiU_sub : 𝒞.biUnion id ⊆ S.powersetCard s' := by
          intro T hT
          rcases Finset.mem_biUnion.mp hT with ⟨C, hC, hTC⟩
          exact (isCover_iff.mp (hcov C hC)).1 hTC
        have h1 : (𝒞.card : ℝ) * influence U (partUnion part S) ≤
            ∑ T ∈ S.powersetCard s', influence U (partUnion part T) := by
          calc (𝒞.card : ℝ) * influence U (partUnion part S)
              = ∑ _C ∈ 𝒞, influence U (partUnion part S) := by simp
            _ ≤ ∑ C ∈ 𝒞, ∑ T ∈ C, influence U (partUnion part T) := Finset.sum_le_sum hcover_ge
            _ = ∑ T ∈ 𝒞.biUnion id, influence U (partUnion part T) :=
                  (Finset.sum_biUnion (fun C₁ hC₁ C₂ hC₂ hne => hdisj hC₁ hC₂ hne)).symm
            _ ≤ ∑ T ∈ S.powersetCard s', influence U (partUnion part T) :=
                  Finset.sum_le_sum_of_subset_of_nonneg hbiU_sub fun _ _ _ => influence_nonneg _ _
        have h2 : (1 / 3 : ℝ) * (Nat.choose (s - 1) (s' - 1) : ℝ) ≤ (𝒞.card : ℝ) :=
          (legal_cover_count_ge_one_third_choose hs' hss').trans (by exact_mod_cast h𝒞_card)
        exact (mul_le_mul_of_nonneg_right h2 (influence_nonneg _ _)).trans h1
      -- Sum over `s' = 1, ..., s` and apply the binomial theorem
      rw [hsum_by_card, Finset.sum_range_succ']
      have hzero_term : ρ ^ 0 * (1 - ρ) ^ (s - 0) *
          ∑ T ∈ S.powersetCard 0, influence U (partUnion part T) = 0 := by
        have hpu : partUnion part ∅ = ∅ := by ext i; simp
        simp [hpu]
      rw [hzero_term, add_zero]
      have hbinom : ∑ j ∈ Finset.range s,
          (Nat.choose (s - 1) j : ℝ) * ρ ^ j * (1 - ρ) ^ (s - 1 - j) = 1 := by
        have hadd := add_pow ρ (1 - ρ) (s - 1)
        rw [add_sub_cancel, one_pow] at hadd
        rw [show Finset.range s = Finset.range (s - 1 + 1) by congr 1; omega]
        convert hadd.symm using 1
        refine Finset.sum_congr rfl fun j _ => by ring
      calc (ρ / 3) * influence U (partUnion part S)
          = (ρ / 3) * influence U (partUnion part S) *
              ∑ j ∈ Finset.range s,
                (Nat.choose (s - 1) j : ℝ) * ρ ^ j * (1 - ρ) ^ (s - 1 - j) := by
              rw [hbinom, mul_one]
        _ = ∑ j ∈ Finset.range s,
              ρ ^ (j + 1) * (1 - ρ) ^ (s - (j + 1)) *
                ((1 / 3 : ℝ) * (Nat.choose (s - 1) j : ℝ) * influence U (partUnion part S)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hjlt : j < s := Finset.mem_range.mp hj
              rw [show s - (j + 1) = s - 1 - j by omega, pow_succ]
              ring
        _ ≤ ∑ j ∈ Finset.range s,
              ρ ^ (j + 1) * (1 - ρ) ^ (s - (j + 1)) *
                ∑ T ∈ S.powersetCard (j + 1), influence U (partUnion part T) := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hjlt : j < s := Finset.mem_range.mp hj
              exact mul_le_mul_of_nonneg_left (hlayer_lb (j + 1) (by omega) (by omega))
                (by positivity)
  · -- Upper bound by monotonicity of influence and sum of binomial weights = 1
    rw [rhoSubsetInfluence_eq_sum]
    have hsum_wt : ∑ T ∈ S.powerset, ρ ^ T.card * (1 - ρ) ^ (S.card - T.card) = 1 := by
      have htot := (rhoSubsetPMF S ρ hρ0 hρ1).tsum_coe
      rw [tsum_fintype] at htot
      have h1 : (∑ T : Finset (Fin l), (rhoSubsetPMF S ρ hρ0 hρ1 T).toReal) = 1 := by
        rw [← ENNReal.toReal_sum (fun T _ => PMF.apply_ne_top _ _), htot, ENNReal.toReal_one]
      trans (∑ T : Finset (Fin l), (rhoSubsetPMF S ρ hρ0 hρ1 T).toReal)
      · refine (Finset.sum_congr rfl fun T hT => ?_).trans
          (Finset.sum_subset (Finset.subset_univ _) ?_)
        · have hTS : T ⊆ S := Finset.mem_powerset.mp hT
          simp only [rhoSubsetPMF_apply, hTS, ↓reduceIte]
          rw [ENNReal.toReal_ofReal (by positivity)]
        · intro T _ hT
          have hnot : ¬ T ⊆ S := by simpa [Finset.mem_powerset] using hT
          simp [rhoSubsetPMF_apply, hnot]
      · exact h1
    calc ∑ T ∈ S.powerset, ρ ^ T.card * (1 - ρ) ^ (S.card - T.card) *
            influence U (partUnion part T)
        ≤ ∑ T ∈ S.powerset, ρ ^ T.card * (1 - ρ) ^ (S.card - T.card) *
            influence U (partUnion part S) := by
          refine Finset.sum_le_sum fun T hT => ?_
          have hsub : partUnion part T ⊆ partUnion part S := by
            intro i hi
            exact mem_partUnion_iff.mpr (Finset.mem_powerset.mp hT (mem_partUnion_iff.mp hi))
          exact mul_le_mul_of_nonneg_left (influence_mono U hsub) (by positivity)
      _ = (∑ T ∈ S.powerset, ρ ^ T.card * (1 - ρ) ^ (S.card - T.card)) *
            influence U (partUnion part S) := (Finset.sum_mul _ _ _).symm
      _ = influence U (partUnion part S) := by rw [hsum_wt, one_mul]

end Papers.arxiv_2411_02244
