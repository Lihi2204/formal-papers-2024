module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2405_14723.ContinuousComparison
public import Papers.arxiv_2405_14723.Model

/-!
# Causal Chains, Parameter Monotonicity, Locality, Measurability, and Symmetries

This module establishes the deterministic structural properties of the two-color competing growth
model `Papers.arxiv_2405_14723.stateAt` defined in `Papers.arxiv-2405.14723.Model`:

1. **Causal chains and blocking criteria (`CausalChains`)**:
   - `exists_red_chain_of_stateAt_eq_red`, `exists_blue_chain_of_stateAt_eq_blue`: backward
     causal chains of red/blue infections with strictly increasing tick times and no opposite-color
     contamination.
   - `stateAt_ne_red_of_forall_ne_red`, `stateAt_ne_blue_of_forall_ne_blue`,
     `stateAt_eq_blue_of_no_red_step`, `stateAt_eq_red_of_no_blue_step`: local barrier criteria.
   - `isChain_abs_snd_sub_le_of_subset_ballL1`, `hvHorizLen_le_of_subset_ballL1`,
     `hvHorizLen_le_div_of_subset_ballL1`: continuous comparison length bounds along causal chains
     in `ballL1 ρ`.
2. **Monotonicity, speed-of-light locality, and measurability
   (`MonotonicityLocalityMeasurability`)**:
   - Monotonicity in initial configuration (`stateAt_mono_config`, `eventuallyBlue_anti_config`,
     `eventuallyRed_mono_config`), tie-breaking coins (`stateAt_mono_coin`,
     `eventuallyBlue_anti_coin`, `eventuallyRed_mono_coin`), and red step period `r`
     (`stateAt_antitone_r`, `eventuallyBlue_mono_r`, `eventuallyRed_anti_r`).
   - Finite-speed-of-light box locality (`stateAt_eqOn_rectBox_of_agree`,
     `stateAt_eq_of_agree_on_box`).
   - Discrete measurable structure on `SiteColor` and product measurability of `stateAt`,
     `eventuallyBlue`, `eventuallyRed`, `eventuallyNonempty`, and `foreverEmpty`.
3. **Lattice symmetries (`Symmetries`)**:
   - Translation (`stateAt_translate`), horizontal/vertical axis reflections (`stateAt_reflectY`,
     `stateAt_reflectX`), and eventual-event equivariance under translations, reflections, and
     color-swap duality (`eventuallyRed_iff_eventuallyBlue_colorSwap`,
     `eventuallyBlue_iff_eventuallyRed_colorSwap`, `foreverEmpty_iff_foreverEmpty_colorSwap`).
4. **Non-vacuity witnesses (`CausalLocalityWitnesses`)**:
   - `exists_strict_antitone_r_and_chain_witness`: strict separation for `stateAt_antitone_r`
     and explicit causal blue chain extraction.

## Source correspondence

Corresponds to `main.tex`:
- Section 1 (lines 253-277) and Section 3 (`\label{sec:blue wins}`, line 510; see also
  line 756): monotonicity in initial configuration, coin flips, and `r`.
- Causal path / blocking chains and comparison length bounds (Sections 2-4):
  `exists_red_chain_of_stateAt_eq_red`, `exists_blue_chain_of_stateAt_eq_blue`,
  `hvHorizLen_le_div_of_subset_ballL1`.
- Lattice symmetries and color-swap duality (Section 4, line 1212): `stateAt_translate`,
  `stateAt_reflectX`, `stateAt_reflectY`, `eventuallyRed_iff_eventuallyBlue_colorSwap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_14723

section CausalChains

private lemma red_chain_nat_aux (B R : Finset (ℤ × ℤ)) {r : ℝ} (hr : 0 < r)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) :
    ∀ (K : ℕ) (x : ℤ × ℤ), stateAt B R r ω coin ((K : ℝ) * r) x = .red →
      ∃ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
        ω (γ.head hγ) = .red ∧ γ.getLast hγ = x ∧
        γ.IsChain (fun u v ↦ u - v ∈ R) ∧ γ.length - 1 ≤ K ∧
        ∃ ks : Fin γ.length → ℕ,
          ks ⟨0, List.length_pos_iff_ne_nil.mpr hγ⟩ = 0 ∧ StrictMono ks ∧
          (∀ i : Fin γ.length, ks i ≤ K) ∧
          (∀ i : Fin γ.length, stateAt B R r ω coin ((ks i : ℝ) * r) (γ[i]) = .red) ∧
          (∀ i : Fin γ.length, ∀ s : ℝ, 0 ≤ s → s < (ks i : ℝ) * r →
            stateAt B R r ω coin s (γ[i]) = .empty) ∧
          (∀ z ∈ γ, ∀ s : ℝ, stateAt B R r ω coin s z ≠ .blue) := by
  classical
  intro K
  induction K using Nat.strong_induction_on with
  | ind K ih =>
    intro x hx
    have hex : ∃ m : ℕ, stateAt B R r ω coin ((m : ℝ) * r) x = .red := ⟨K, hx⟩
    let k := Nat.find hex
    have hk_red : stateAt B R r ω coin ((k : ℝ) * r) x = .red := Nat.find_spec hex
    have hk_le : k ≤ K := Nat.find_le hx
    have hx_no_blue : ∀ s : ℝ, stateAt B R r ω coin s x ≠ .blue := by
      intro s hb
      by_cases hs : s ≤ 0
      · rw [stateAt_of_nonpos B R hr _ _ hs] at hb
        have h0 : stateAt B R r ω coin 0 x = .blue := by simpa using hb
        have h1 := stateAt_mono_time hr (mul_nonneg (Nat.cast_nonneg k) hr.le)
          (by rw [h0]; decide)
        rw [h0, hk_red] at h1
        exact absurd h1 (by decide)
      · have hs0 : 0 ≤ s := (not_le.mp hs).le
        have h1 := stateAt_mono_time hr (le_max_left s ((k : ℝ) * r)) (by rw [hb]; decide)
        have h2 := stateAt_mono_time hr (le_max_right s ((k : ℝ) * r)) (by rw [hk_red]; decide)
        rw [hb] at h1; rw [hk_red] at h2; rw [h1] at h2
        exact absurd h2 (by decide)
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have hωx : ω x = .red := by simpa [hk0] using hk_red
      refine ⟨[x], List.cons_ne_nil x [], by simpa using hωx, by simp,
        List.isChain_singleton x, by simp, fun _ ↦ 0, rfl, ?_, fun _ ↦ Nat.zero_le K,
        fun _ ↦ by simpa using hωx, fun _ s _ hs ↦ by simp at hs; linarith, ?_⟩
      · intro i j hij
        have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
        have hj0 : j.1 = 0 := Nat.lt_one_iff.mp j.2
        omega
      · intro z hz s; rw [List.mem_singleton] at hz; subst hz; exact hx_no_blue s
    · have hk1_ne : stateAt B R r ω coin (((k - 1 : ℕ) : ℝ) * r) x ≠ .red :=
        Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)
      have hjb_ne : stateJustBefore B R r ω coin ((k : ℝ) * r) x ≠ .red :=
        mt (stateJustBefore_red_iff_pred hr hk_pos).mp hk1_ne
      have hk_step := hk_red
      rw [stateAt_eq_growthTick_stateJustBefore B R hr, growthTick_eq_red_iff] at hk_step
      rcases hk_step with hjb_r | ⟨hjb_emp, _, ⟨y, hyR, hjb_y⟩, _⟩
      · exact absurd hjb_r hjb_ne
      · have hy_prev : stateAt B R r ω coin (((k - 1 : ℕ) : ℝ) * r) (x + y) = .red :=
          (stateJustBefore_red_iff_pred hr hk_pos).mp hjb_y
        have hk1_lt : k - 1 < K := lt_of_lt_of_le (Nat.sub_lt hk_pos zero_lt_one) hk_le
        obtain ⟨γ', hγ', hhead', hlast', hch', hlen', ks', hk0', hkmono', hkb', hkred', hkemp',
          hnb'⟩ := ih (k - 1) hk1_lt (x + y) hy_prev
        let γ := γ' ++ [x]
        have hγ : γ ≠ [] := List.append_ne_nil_of_right_ne_nil γ' (List.cons_ne_nil x [])
        let ks : Fin γ.length → ℕ :=
          fun i ↦ if hi : i.1 < γ'.length then ks' ⟨i.1, hi⟩ else k
        have hlen_pos : 0 < γ'.length := List.length_pos_iff_ne_nil.mpr hγ'
        refine ⟨γ, hγ, ?_, ?_, ?_, ?_, ks, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simpa [γ, List.head_append_of_ne_nil hγ'] using hhead'
        · simp [γ]
        · rw [List.isChain_iff_getElem]
          intro i hi
          have hi' : i + 1 < γ'.length + 1 := by simpa [γ] using hi
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | heq
          · have hi_lt : i < γ'.length := Nat.lt_of_succ_lt hlt
            simpa [γ, List.getElem_append_left hi_lt, List.getElem_append_left hlt] using
              (List.isChain_iff_getElem.mp hch') i hlt
          · have hi_eq : i = γ'.length - 1 := by omega
            have hi_lt : i < γ'.length := by omega
            have hi1_eq : i + 1 = γ'.length := by omega
            rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
            simp only [hi1_eq, Nat.sub_self, List.getElem_singleton]
            have hgl : γ'[i] = γ'.getLast hγ' := by
              rw [List.getLast_eq_getElem]; congr 1
            rw [hgl, hlast']; simpa [add_sub_cancel_left] using hyR
        · have : γ.length = γ'.length + 1 := by simp [γ]
          omega
        · dsimp only [ks]
          simp [hlen_pos, hk0']
        · intro i j hij
          dsimp only [ks]
          by_cases hj : j.1 < γ'.length
          · have hi : i.1 < γ'.length := lt_trans hij hj
            simp only [hi, hj, ↓reduceDIte]
            exact hkmono' (Fin.mk_lt_mk.mpr hij)
          · have hi : i.1 < γ'.length := by
              have hjle : j.1 ≤ γ'.length := by
                have := j.2; simp only [γ, List.length_append, List.length_singleton] at this; omega
              omega
            simp only [hi, hj, ↓reduceDIte]
            exact lt_of_le_of_lt (hkb' ⟨i.1, hi⟩) (Nat.sub_lt hk_pos zero_lt_one)
        · intro i
          dsimp only [ks]
          split_ifs with hi
          · exact le_trans (hkb' ⟨i.1, hi⟩) (le_trans (Nat.sub_le k 1) hk_le)
          · exact hk_le
        · intro i
          dsimp only [ks]
          by_cases hi : i.1 < γ'.length
          · simp only [hi, ↓reduceDIte]
            simpa [γ, List.getElem_append_left hi] using hkred' ⟨i.1, hi⟩
          · have hi_eq : i.1 = γ'.length := by
              have := i.2; simp only [γ, List.length_append, List.length_singleton] at this; omega
            have hγi : γ[i] = x := by
              have hle : γ'.length ≤ i.1 := by omega
              change (γ' ++ [x])[i.1] = x
              rw [List.getElem_append_right hle]; simp [hi_eq]
            simp only [hi, ↓reduceDIte, hγi]; exact hk_red
        · intro i s hs0 hs_lt
          dsimp only [ks] at hs_lt ⊢
          by_cases hi : i.1 < γ'.length
          · simp only [hi, ↓reduceDIte] at hs_lt ⊢
            simpa [γ, List.getElem_append_left hi] using hkemp' ⟨i.1, hi⟩ s hs0 hs_lt
          · have hi_eq : i.1 = γ'.length := by
              have := i.2; simp only [γ, List.length_append, List.length_singleton] at this; omega
            have hγi : γ[i] = x := by
              have hle : γ'.length ≤ i.1 := by omega
              change (γ' ++ [x])[i.1] = x
              rw [List.getElem_append_right hle]; simp [hi_eq]
            simp only [hi, ↓reduceDIte] at hs_lt ⊢; rw [hγi]
            by_contra hne
            have hjb := stateJustBefore_eq_stateAt_of_ne_empty hr hs_lt hne
            rw [hjb_emp] at hjb; exact absurd hjb.symm hne
        · intro z hz s
          rcases List.mem_append.mp hz with hz' | hz_sing
          · exact hnb' z hz' s
          · rw [List.mem_singleton] at hz_sing; subst hz_sing; exact hx_no_blue s

/-- Backward causal chain of red infections ending at `(x, t)` whenever
`stateAt B R r ω coin t x = .red`. -/
theorem exists_red_chain_of_stateAt_eq_red {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {t : ℝ} (ht : 0 ≤ t) {x : ℤ × ℤ}
    (hx : stateAt B R r ω coin t x = .red) :
    ∃ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      ω (γ.head hγ) = .red ∧ γ.getLast hγ = x ∧
      γ.IsChain (fun u v ↦ u - v ∈ R) ∧ γ.length - 1 ≤ ⌊t / r⌋₊ ∧
      ∃ ks : Fin γ.length → ℕ,
        ks ⟨0, List.length_pos_iff_ne_nil.mpr hγ⟩ = 0 ∧ StrictMono ks ∧
        (∀ i : Fin γ.length, (ks i : ℝ) * r ≤ t) ∧
        (∀ i : Fin γ.length, stateAt B R r ω coin ((ks i : ℝ) * r) (γ[i]) = .red) ∧
        (∀ i : Fin γ.length, ∀ s : ℝ, 0 ≤ s → s < (ks i : ℝ) * r →
          stateAt B R r ω coin s (γ[i]) = .empty) ∧
        (∀ z ∈ γ, ∀ s : ℝ, stateAt B R r ω coin s z ≠ .blue) := by
  have hxfl := (stateAt_eq_red_iff_floor hr ht).mp hx
  obtain ⟨γ, hγ, hhead, hlast, hch, hlen, ks, hk0, hkmono, hkb, hkred, hkemp, hnb⟩ :=
    red_chain_nat_aux B R hr ω coin ⌊t / r⌋₊ x hxfl
  refine ⟨γ, hγ, hhead, hlast, hch, hlen, ks, hk0, hkmono, fun i ↦ ?_, hkred, hkemp, hnb⟩
  have hle : (ks i : ℝ) ≤ (⌊t / r⌋₊ : ℝ) := by exact_mod_cast hkb i
  exact le_trans (mul_le_mul_of_nonneg_right hle hr.le)
    ((le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg ht hr.le)))

/-- Backward causal chain of blue infections ending at `(x, t)` whenever
`stateAt B R r ω coin t x = .blue`. -/
theorem exists_blue_chain_of_stateAt_eq_blue {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {t : ℝ} (ht : 0 ≤ t) {x : ℤ × ℤ}
    (hx : stateAt B R r ω coin t x = .blue) :
    ∃ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
      ω (γ.head hγ) = .blue ∧ γ.getLast hγ = x ∧
      γ.IsChain (fun u v ↦ u - v ∈ B) ∧ γ.length - 1 ≤ ⌊t⌋₊ ∧
      ∃ ns : Fin γ.length → ℕ,
        ns ⟨0, List.length_pos_iff_ne_nil.mpr hγ⟩ = 0 ∧ StrictMono ns ∧
        (∀ i : Fin γ.length, (ns i : ℝ) ≤ t) ∧
        (∀ i : Fin γ.length, stateAt B R r ω coin (ns i : ℝ) (γ[i]) = .blue) ∧
        (∀ i : Fin γ.length, ∀ s : ℝ, 0 ≤ s → s < (ns i : ℝ) →
          stateAt B R r ω coin s (γ[i]) = .empty) ∧
        (∀ z ∈ γ, ∀ s : ℝ, stateAt B R r ω coin s z ≠ .red) := by
  have hsw (s : ℝ) (z : ℤ × ℤ) := stateAt_colorSwap_div (B := B) (R := R) hr ω coin s z
  obtain ⟨γ', hγ', hhead, hlast, hch, hlen, ks, hk0, hkmono, hkb, hkred, hkemp, hnb⟩ :=
    exists_red_chain_of_stateAt_eq_red (one_div_pos.mpr hr) (div_nonneg ht hr.le)
      (by rw [hsw, hx, SiteColor.swap_blue])
  let γ := γ'.map Prod.swap; have hγ : γ ≠ [] := by simpa [γ] using hγ'
  rw [show (t / r) / (1 / r) = t by field_simp [hr.ne']] at hlen
  refine ⟨γ, hγ, by simpa [γ] using hhead, by simp [γ, hlast], ?_, by simpa [γ] using hlen,
    fun i ↦ ks ⟨i.1, by simpa [γ] using i.2⟩, hk0, fun _ _ hij ↦ hkmono hij, ?_, ?_, ?_, ?_⟩
  · rw [List.isChain_iff_getElem]; intro i hi
    have hi' : i + 1 < γ'.length := by simpa [γ] using hi
    have hi0 : i < γ'.length := Nat.lt_of_succ_lt hi'
    simp only [γ, List.getElem_map]
    rcases Finset.mem_image.mp ((List.isChain_iff_getElem.mp hch) i hi') with ⟨b, hbB, hbeq⟩
    rwa [show (γ'[i]).swap - (γ'[i + 1]).swap = (γ'[i] - γ'[i + 1]).swap by ext <;> simp,
      ← hbeq, Prod.swap_swap]
  · intro i; have hi := hkb ⟨i.1, by simpa [γ] using i.2⟩
    rwa [mul_one_div, div_le_div_iff_of_pos_right hr] at hi
  · intro i; have hi' : i.1 < γ'.length := by simpa [γ] using i.2
    let idx : Fin γ'.length := ⟨i.1, hi'⟩
    have hsi := hsw (ks idx : ℝ) (γ'[idx]).swap
    rw [Prod.swap_swap, (mul_one_div (ks idx : ℝ) r).symm, hkred idx, eq_comm,
      SiteColor.swap_eq_red_iff] at hsi
    simpa [γ, idx] using hsi
  · intro i s hs0 hlt; have hi' : i.1 < γ'.length := by simpa [γ] using i.2
    let idx : Fin γ'.length := ⟨i.1, hi'⟩
    have hsi := hsw s (γ'[idx]).swap
    rw [Prod.swap_swap, hkemp idx (s / r) (div_nonneg hs0 hr.le)
      (by rw [mul_one_div]; exact div_lt_div_of_pos_right hlt hr), eq_comm,
      SiteColor.swap_eq_empty_iff] at hsi
    simpa [γ, idx] using hsi
  · intro z hz s hred; simp only [γ, List.mem_map] at hz; rcases hz with ⟨w, hw, rfl⟩
    have hsi := hsw s w.swap; rw [Prod.swap_swap, hred, SiteColor.swap_red] at hsi
    exact hnb w hw (s / r) hsi

lemma stateAt_ne_red_of_forall_ne_red {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {t : ℝ} {x : ℤ × ℤ} (hinit : ω x ≠ .red)
    (hnbhd : ∀ y ∈ R, ∀ s : ℝ, 0 ≤ s → s < t → stateAt B R r ω coin s (x + y) ≠ .red) :
    stateAt B R r ω coin t x ≠ .red := by
  intro hred; by_cases ht0 : t ≤ 0
  · rw [stateAt_of_nonpos B R hr _ _ ht0] at hred; exact hinit hred
  obtain ⟨γ, hγ, hhead, hlast, hch, _, ks, _, hkmono, hkb, hkred, _, _⟩ :=
    exists_red_chain_of_stateAt_eq_red hr (lt_of_not_ge ht0).le hred
  by_cases hlen : γ.length = 1
  · have hhl : γ.head hγ = γ.getLast hγ := by
      rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    rw [hhl, hlast] at hhead; exact hinit hhead
  · have hpos2 : 1 < γ.length :=
      Nat.lt_of_le_of_ne (List.length_pos_iff_ne_nil.mpr hγ) (Ne.symm hlen)
    let j := γ.length - 2; have hj : j + 1 < γ.length := by omega
    have hstep := (List.isChain_iff_getElem.mp hch) j hj
    rw [show γ[j + 1] = x by rw [← hlast, List.getLast_eq_getElem]; congr 1; omega] at hstep
    exact hnbhd (γ[j] - x) hstep ((ks ⟨j, by omega⟩ : ℝ) * r) (by positivity) (lt_of_lt_of_le
      ((mul_lt_mul_iff_left₀ hr).mpr (by exact_mod_cast hkmono (Fin.mk_lt_mk.mpr (by omega))))
      (hkb ⟨j + 1, hj⟩)) ((show x + (γ[j] - x) = γ[j] by abel).symm ▸ hkred ⟨j, by omega⟩)

lemma stateAt_ne_blue_of_forall_ne_blue {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {t : ℝ} {x : ℤ × ℤ} (hinit : ω x ≠ .blue)
    (hnbhd : ∀ b ∈ B, ∀ s : ℝ, 0 ≤ s → s < t → stateAt B R r ω coin s (x + b) ≠ .blue) :
    stateAt B R r ω coin t x ≠ .blue := by
  intro hblue; refine stateAt_ne_red_of_forall_ne_red (one_div_pos.mpr hr)
    (ω := fun z ↦ (ω z.swap).swap) (x := x.swap) (by simp [hinit]) ?_
    (by rw [stateAt_colorSwap_div hr, hblue, SiteColor.swap_blue])
  intro b' hb' s hs0 hst hred_s; rcases Finset.mem_image.mp hb' with ⟨b, hbB, rfl⟩
  have hsw := stateAt_colorSwap_div (B := B) (R := R) hr ω coin (s * r) (x + b)
  rw [mul_div_cancel_right₀ _ hr.ne'] at hsw
  rw [← Prod.swap_add, hsw, SiteColor.swap_eq_red_iff] at hred_s
  exact hnbhd b hbB (s * r) (mul_nonneg hs0 hr.le) ((lt_div_iff₀ hr).mp hst) hred_s

lemma stateAt_eq_blue_of_no_red_step {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {n : ℕ} (hn : 1 ≤ n)
    {s t : ℝ} (hs : s < (n : ℝ)) (ht : (n : ℝ) ≤ t) {x b : ℤ × ℤ} (hb : b ∈ B)
    (hblue : stateAt B R r ω coin s (x + b) = .blue) (hinit : ω x ≠ .red)
    (hnoRed : ∀ y ∈ R, ∀ s' : ℝ, 0 ≤ s' → s' < (n : ℝ) →
      stateAt B R r ω coin s' (x + y) ≠ .red) : stateAt B R r ω coin t x = .blue := by
  have hne := stateAt_ne_empty_of_blue_step hr hn hs le_rfl hb hblue
  have hnr := stateAt_ne_red_of_forall_ne_red hr hinit hnoRed
  have hbn : stateAt B R r ω coin (n : ℝ) x = .blue := by
    cases h : stateAt B R r ω coin (n : ℝ) x <;> simp_all
  rw [stateAt_mono_time hr ht (by rw [hbn]; decide), hbn]

lemma stateAt_eq_red_of_no_blue_step {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {k : ℕ} (hk : 1 ≤ k)
    {s t : ℝ} (hs : s < (k : ℝ) * r) (ht : (k : ℝ) * r ≤ t) {x y : ℤ × ℤ} (hy : y ∈ R)
    (hred : stateAt B R r ω coin s (x + y) = .red) (hinit : ω x ≠ .blue)
    (hnoBlue : ∀ b ∈ B, ∀ s' : ℝ, 0 ≤ s' → s' < (k : ℝ) * r →
      stateAt B R r ω coin s' (x + b) ≠ .blue) : stateAt B R r ω coin t x = .red := by
  have h := stateAt_eq_blue_of_no_red_step (one_div_pos.mpr hr) hk (s := s / r) (t := t / r)
    (by rwa [div_lt_iff₀ hr]) (by rwa [le_div_iff₀ hr]) (Finset.mem_image_of_mem _ hy)
    (by rw [← Prod.swap_add, stateAt_colorSwap_div hr, hred, SiteColor.swap_red])
    (by simpa using mt SiteColor.swap_eq_red_iff.mp hinit) fun b' hb' s' hs0 hlt' hred' ↦ by
      rcases Finset.mem_image.mp hb' with ⟨b, hbB, rfl⟩
      have hsw := stateAt_colorSwap_div (B := B) (R := R) hr ω coin (s' * r) (x + b)
      rw [mul_div_cancel_right₀ _ hr.ne'] at hsw
      rw [← Prod.swap_add, hsw, SiteColor.swap_eq_red_iff] at hred'
      exact hnoBlue b hbB (s' * r) (mul_nonneg hs0 hr.le) (mul_lt_mul_of_pos_right hlt' hr) hred'
  rw [stateAt_colorSwap_div hr] at h; exact SiteColor.swap_eq_blue_iff.mp h

lemma isChain_abs_snd_sub_le_of_subset_ballL1 {S : Finset (ℤ × ℤ)} {ρ : ℕ} (hS : S ⊆ ballL1 ρ)
    {γ : List (ℤ × ℤ)} (hch : List.IsChain (fun u v ↦ u - v ∈ S) γ) :
    List.IsChain (fun u v : ℤ × ℤ ↦ |v.2 - u.2| ≤ (ρ : ℤ)) γ := hch.imp fun {u v} huv ↦ by
  have hmem := mem_ballL1_abs_iff.mp (hS huv)
  have hab : |v.2 - u.2| = |u.2 - v.2| := abs_sub_comm _ _
  have hu := abs_nonneg (u.1 - v.1); simp only [Prod.fst_sub, Prod.snd_sub] at hmem; linarith

lemma hvHorizLen_le_of_subset_ballL1 {S : Finset (ℤ × ℤ)} {ρ : ℕ} (hS : S ⊆ ballL1 ρ)
    {γ : List (ℤ × ℤ)} (hch : List.IsChain (fun u v ↦ u - v ∈ S) γ) :
    hvHorizLen (γ.map fun z ↦ ((z.1 : ℝ), (z.2 : ℝ))) ≤ ((γ.length - 1 : ℕ) : ℝ) * (ρ : ℝ) := by
  have hchR : (γ.map fun z ↦ ((z.1 : ℝ), (z.2 : ℝ))).IsChain
      (fun u v : ℝ × ℝ ↦ |v.1 - u.1| ≤ (ρ : ℝ)) := by
    rw [List.isChain_iff_getElem]; intro i hi; simp only [List.length_map, List.getElem_map] at hi ⊢
    have hmem : |(γ[i].1 : ℤ) - γ[i + 1].1| + |γ[i].2 - γ[i + 1].2| ≤ (ρ : ℤ) :=
      mem_ballL1_abs_iff.mp (hS ((List.isChain_iff_getElem.mp hch) i hi))
    have h0 := abs_nonneg (γ[i].2 - γ[i + 1].2)
    exact_mod_cast show |γ[i + 1].1 - γ[i].1| ≤ (ρ : ℤ) by rw [abs_sub_comm]; linarith
  simpa using hvHorizLen_le_mul_of_isChain hchR

lemma hvHorizLen_le_div_of_subset_ballL1 {S : Finset (ℤ × ℤ)} {ρ : ℕ} (hS : S ⊆ ballL1 ρ)
    {γ : List (ℤ × ℤ)} (hch : List.IsChain (fun u v ↦ u - v ∈ S) γ)
    {t r : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (hlen : γ.length - 1 ≤ ⌊t / r⌋₊) :
    hvHorizLen (γ.map fun z ↦ ((z.1 : ℝ), (z.2 : ℝ))) ≤ (t / r) * (ρ : ℝ) :=
  le_trans (hvHorizLen_le_of_subset_ballL1 hS hch) (mul_le_mul_of_nonneg_right
    (le_trans (by exact_mod_cast hlen) (Nat.floor_le (div_nonneg ht hr.le))) (Nat.cast_nonneg ρ))

end CausalChains

section MonotonicityLocalityMeasurability

/-- Discrete measurable space on `SiteColor` (`⊤`), making all singletons measurable. -/
instance : MeasurableSpace SiteColor := ⊤
/-- Every singleton in `SiteColor` is measurable. -/
instance : MeasurableSingletonClass SiteColor := ⟨fun _ ↦ trivial⟩

/-- `stateAt` is monotone in the initial configuration (`ω₁ ≤ ω₂`). -/
lemma stateAt_mono_config (B R : Finset (ℤ × ℤ)) (r : ℝ) {ω₁ ω₂ : ℤ × ℤ → SiteColor}
    (hω : ω₁ ≤ ω₂) (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt B R r ω₁ coin t ≤ stateAt B R r ω₂ coin t := by
  rw [stateAt_def, stateAt_def]
  suffices h : ∀ (l : List ℝ) (σ₁ σ₂ : ℤ × ℤ → SiteColor), σ₁ ≤ σ₂ →
      l.foldl (fun σ τ ↦ growthTick B R r coin τ σ) σ₁ ≤
      l.foldl (fun σ τ ↦ growthTick B R r coin τ σ) σ₂ from h _ _ _ hω
  intro l; induction l with
  | nil => intro _ _ h; exact h
  | cons τ _ ih => intro _ _ h; exact ih _ _ (growthTick_mono_config B R r coin τ h)

/-- `stateAt` is monotone in the tie-breaking coin flips (`coin₁ ≤ coin₂`). -/
lemma stateAt_mono_coin (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    {coin₁ coin₂ : ℤ × ℤ → Bool} (hc : coin₁ ≤ coin₂) (t : ℝ) :
    stateAt B R r ω coin₁ t ≤ stateAt B R r ω coin₂ t := by
  rw [stateAt_def, stateAt_def]
  suffices h : ∀ (l : List ℝ) (σ₁ σ₂ : ℤ × ℤ → SiteColor), σ₁ ≤ σ₂ →
      l.foldl (fun σ τ ↦ growthTick B R r coin₁ τ σ) σ₁ ≤
      l.foldl (fun σ τ ↦ growthTick B R r coin₂ τ σ) σ₂ from h _ _ _ le_rfl
  intro l; induction l with
  | nil => intro _ _ h; exact h
  | cons τ _ ih =>
    intro σ₁ σ₂ h
    simp only [List.foldl_cons]
    exact ih _ _ (le_trans (growthTick_mono_config B R r coin₁ τ h)
      (growthTick_mono_coin B R r hc τ σ₂))

lemma eventuallyBlue_anti_config {B R : Finset (ℤ × ℤ)} {r : ℝ} {ω₁ ω₂ : ℤ × ℤ → SiteColor}
    (hω : ω₁ ≤ ω₂) {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} (h : eventuallyBlue B R r ω₂ coin x) :
    eventuallyBlue B R r ω₁ coin x :=
  let ⟨t, ht, hb⟩ := h
  ⟨t, ht, SiteColor.le_blue_iff.mp (hb ▸ stateAt_mono_config B R r hω coin t x)⟩
lemma eventuallyRed_mono_config {B R : Finset (ℤ × ℤ)} {r : ℝ} {ω₁ ω₂ : ℤ × ℤ → SiteColor}
    (hω : ω₁ ≤ ω₂) {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} (h : eventuallyRed B R r ω₁ coin x) :
    eventuallyRed B R r ω₂ coin x :=
  let ⟨t, ht, hr'⟩ := h
  ⟨t, ht, SiteColor.red_le_iff.mp (hr' ▸ stateAt_mono_config B R r hω coin t x)⟩
lemma eventuallyBlue_anti_coin {B R : Finset (ℤ × ℤ)} {r : ℝ} {ω : ℤ × ℤ → SiteColor}
    {coin₁ coin₂ : ℤ × ℤ → Bool} (hc : coin₁ ≤ coin₂) {x : ℤ × ℤ}
    (h : eventuallyBlue B R r ω coin₂ x) : eventuallyBlue B R r ω coin₁ x :=
  let ⟨t, ht, hb⟩ := h
  ⟨t, ht, SiteColor.le_blue_iff.mp (hb ▸ stateAt_mono_coin B R r ω hc t x)⟩
lemma eventuallyRed_mono_coin {B R : Finset (ℤ × ℤ)} {r : ℝ} {ω : ℤ × ℤ → SiteColor}
    {coin₁ coin₂ : ℤ × ℤ → Bool} (hc : coin₁ ≤ coin₂) {x : ℤ × ℤ}
    (h : eventuallyRed B R r ω coin₁ x) : eventuallyRed B R r ω coin₂ x :=
  let ⟨t, ht, hr'⟩ := h
  ⟨t, ht, SiteColor.red_le_iff.mp (hr' ▸ stateAt_mono_coin B R r ω hc t x)⟩

private lemma red_transfer_of_blue_lt {B R : Finset (ℤ × ℤ)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hlt : r₁ < r₂) {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {s : ℝ} (hs0 : 0 ≤ s)
    (hblue : ∀ m : ℕ, (m : ℝ) < s → ∀ y : ℤ × ℤ,
      stateAt B R r₁ ω coin (m : ℝ) y = .blue → stateAt B R r₂ ω coin (m : ℝ) y = .blue)
    {z : ℤ × ℤ} (hred : stateAt B R r₂ ω coin s z = .red) : stateAt B R r₁ ω coin s z = .red := by
  obtain ⟨γ, hγ, hhead, hlast, hch, _, ks, hk0, hkmono, hkb, _, hkemp, _⟩ :=
    exists_red_chain_of_stateAt_eq_red (lt_trans hr₁ hlt) hs0 hred
  have hstep : ∀ (i : ℕ) (hi : i < γ.length),
      stateAt B R r₁ ω coin ((ks ⟨i, hi⟩ : ℝ) * r₁) (γ[i]) = .red := by
    intro i; induction i with
    | zero => intro hi; rw [hk0]; simpa [List.head_eq_getElem] using hhead
    | succ j ih =>
      intro hj1; have hj : j < γ.length := Nat.lt_of_succ_lt hj1; let k := ks ⟨j + 1, hj1⟩
      have hk_lt_m : (⟨j, hj⟩ : Fin γ.length) < ⟨j + 1, hj1⟩ :=
        Fin.mk_lt_mk.mpr (Nat.lt_succ_self j)
      have hk_pos : 1 ≤ k := (by have := hkmono hk_lt_m; omega); let t₁ : ℝ := (k : ℝ) * r₁
      have ht₁_lt_r₂ : t₁ < (k : ℝ) * r₂ := mul_lt_mul_of_pos_left hlt (by exact_mod_cast hk_pos)
      have ht₁_lt_s : t₁ < s := lt_of_lt_of_le ht₁_lt_r₂ (hkb ⟨j + 1, hj1⟩)
      have hjb_prev : stateJustBefore B R r₁ ω coin t₁ (γ[j + 1] + (γ[j] - γ[j + 1])) = .red := by
        have hlt_k : ((ks ⟨j, hj⟩ : ℕ) : ℝ) < (k : ℝ) := by
          exact_mod_cast (hkmono hk_lt_m : ks ⟨j, hj⟩ < k)
        rw [show γ[j + 1] + (γ[j] - γ[j + 1]) = γ[j] by abel,
          stateJustBefore_eq_stateAt_of_ne_empty hr₁ ((mul_lt_mul_iff_left₀ hr₁).mpr hlt_k)
            (by rw [ih hj]; decide), ih hj]
      have hne_t₁ : stateAt B R r₁ ω coin t₁ (γ[j + 1]) ≠ .empty := fun he ↦ by
        rw [stateAt_eq_growthTick_stateJustBefore B R hr₁, growthTick_eq_empty_iff] at he
        exact he.2.2 ⟨isRedTick_nat r₁ hk_pos, _, (List.isChain_iff_getElem.mp hch) j hj1, hjb_prev⟩
      cases hval : stateAt B R r₁ ω coin t₁ (γ[j + 1])
      · exfalso; have hval_b : stateAt B R r₁ ω coin t₁ (γ[j + 1]) = .blue := hval
        rw [stateAt_eq_growthTick_stateJustBefore B R hr₁, growthTick_eq_blue_iff] at hval
        rcases hval with hjb_b | ⟨_, ⟨n, _, hnt₁⟩, _, _⟩
        · obtain ⟨m, hm_lt, hbm⟩ := blue_at_nat_lt_of_stateJustBefore_eq_blue hr₁
            (mul_pos (by exact_mod_cast hk_pos) hr₁) hjb_b
          have hemp := hkemp ⟨j + 1, hj1⟩ (m : ℝ) (Nat.cast_nonneg m) (lt_trans hm_lt ht₁_lt_r₂)
          simp only [Fin.getElem_fin] at hemp
          rw [hblue m (lt_trans hm_lt ht₁_lt_s) (γ[j + 1]) hbm] at hemp
          exact absurd hemp (by decide)
        · have hemp := hkemp ⟨j + 1, hj1⟩ (n : ℝ) (Nat.cast_nonneg n) (hnt₁ ▸ ht₁_lt_r₂)
          simp only [Fin.getElem_fin] at hemp
          rw [hblue n (hnt₁ ▸ ht₁_lt_s) (γ[j + 1]) (hnt₁ ▸ hval_b)] at hemp
          exact absurd hemp (by decide)
      · exact absurd hval hne_t₁
      · rfl
  have hlast_idx : γ.length - 1 < γ.length := Nat.sub_lt (List.length_pos_iff_ne_nil.mpr hγ) one_pos
  have hred_last := hstep (γ.length - 1) hlast_idx
  rw [← hlast, List.getLast_eq_getElem, stateAt_mono_time hr₁ (le_trans (mul_le_mul_of_nonneg_left
    hlt.le (Nat.cast_nonneg _)) (hkb ⟨γ.length - 1, hlast_idx⟩)) (by rw [hred_last]; decide),
    hred_last]

private lemma blue_transfer_nat {B R : Finset (ℤ × ℤ)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hlt : r₁ < r₂)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) : ∀ n : ℕ, ∀ y : ℤ × ℤ,
      stateAt B R r₁ ω coin (n : ℝ) y = .blue → stateAt B R r₂ ω coin (n : ℝ) y = .blue := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro y hb; rcases Nat.eq_zero_or_pos n with rfl | hn; · simpa using hb
    have hr₂ : 0 < r₂ := lt_trans hr₁ hlt; have hn1 : n - 1 < n := Nat.sub_lt hn zero_lt_one
    have hn1_lt : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hb_orig : stateAt B R r₁ ω coin (n : ℝ) y = .blue := hb
    rw [stateAt_eq_growthTick_stateJustBefore B R hr₁, growthTick_eq_blue_iff] at hb
    have hne₂ : stateAt B R r₂ ω coin (n : ℝ) y ≠ .empty := by
      rcases hb with hjb_b | ⟨_, _, ⟨b, hbB, hjbb⟩, _⟩
      · rw [stateJustBefore_blue_iff_pred hr₁ hn] at hjb_b
        have h2 := ih (n - 1) hn1 y hjb_b
        rw [stateAt_mono_time hr₂ hn1_lt.le (by rw [h2]; decide), h2]; decide
      · rw [stateJustBefore_blue_iff_pred hr₁ hn] at hjbb
        exact stateAt_ne_empty_of_blue_step hr₂ hn hn1_lt le_rfl hbB (ih (n - 1) hn1 (y + b) hjbb)
    cases hval : stateAt B R r₂ ω coin (n : ℝ) y
    · rfl
    · exact absurd hval hne₂
    · exfalso; have hred₁ := red_transfer_of_blue_lt hr₁ hlt (Nat.cast_nonneg n)
        (fun m hm ↦ ih m (by exact_mod_cast hm)) hval
      rw [hb_orig] at hred₁; exact absurd hred₁ (by decide)

/-- `stateAt` is antitone in the red step period `r` (`r₁ ≤ r₂ → stateAt r₂ ≤ stateAt r₁`). -/
theorem stateAt_antitone_r {B R : Finset (ℤ × ℤ)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (t : ℝ) :
    stateAt B R r₂ ω coin t ≤ stateAt B R r₁ ω coin t := by
  rcases eq_or_lt_of_le hr with rfl | hlt; · exact le_rfl
  have hr₂ : 0 < r₂ := lt_trans hr₁ hlt; intro x; by_cases ht0 : t ≤ 0
  · rw [stateAt_of_nonpos B R hr₂ _ _ ht0, stateAt_of_nonpos B R hr₁ _ _ ht0]
  have ht : 0 ≤ t := (lt_of_not_ge ht0).le
  have hblue_all := blue_transfer_nat (B := B) (R := R) hr₁ hlt ω coin
  by_cases h1b : stateAt B R r₁ ω coin t x = .blue
  · rw [stateAt_eq_blue_iff_floor hr₁ ht] at h1b
    simp [(stateAt_eq_blue_iff_floor hr₂ ht).mpr (hblue_all ⌊t⌋₊ x h1b)]
  by_cases h2r : stateAt B R r₂ ω coin t x = .red
  · have h1r := red_transfer_of_blue_lt hr₁ hlt ht (fun m _ ↦ hblue_all m) h2r; simp [h1r, h2r]
  exact le_trans (SiteColor.le_empty_iff.mpr h2r) (SiteColor.empty_le_iff.mpr h1b)

lemma eventuallyBlue_mono_r {B R : Finset (ℤ × ℤ)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ}
    (h : eventuallyBlue B R r₁ ω coin x) : eventuallyBlue B R r₂ ω coin x :=
  let ⟨t, ht, hb⟩ := h
  ⟨t, ht, SiteColor.le_blue_iff.mp (hb ▸ stateAt_antitone_r hr₁ hr ω coin t x)⟩

lemma eventuallyRed_anti_r {B R : Finset (ℤ × ℤ)} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ}
    (h : eventuallyRed B R r₂ ω coin x) : eventuallyRed B R r₁ ω coin x :=
  let ⟨t, ht, hr'⟩ := h
  ⟨t, ht, SiteColor.red_le_iff.mp (hr' ▸ stateAt_antitone_r hr₁ hr ω coin t x)⟩

private noncomputable def countPred (P : ℝ → Prop) : List ℝ → ℕ
  | [] => 0
  | τ :: rest => (by classical exact (if P τ then 1 else 0) + countPred P rest)

private lemma countPred_cons {P : ℝ → Prop} (τ : ℝ) (l : List ℝ) :
    countPred P (τ :: l) = countPred P [τ] + countPred P l := by
  change (by classical exact if P τ then 1 else 0) + countPred P l =
    ((by classical exact if P τ then 1 else 0) + 0) + countPred P l; rw [Nat.add_zero]

private lemma countPred_singleton_pos {P : ℝ → Prop} {τ : ℝ} (h : P τ) : countPred P [τ] = 1 := by
  change (by classical exact if P τ then 1 else 0) + 0 = 1; classical simp [h]

private lemma countPred_le_card {P : ℝ → Prop} :
    ∀ (l : List ℝ), l.Nodup → ∀ (S : Finset ℝ), (∀ τ ∈ l, P τ → τ ∈ S) → countPred P l ≤ S.card
  | [], _, _, _ => by simp [countPred]
  | τ :: rest, hl, S, hS => by
    rw [List.nodup_cons] at hl; rw [countPred_cons]; by_cases hP : P τ
    · rw [countPred_singleton_pos hP]
      have hrest := countPred_le_card rest hl.2 (S.erase τ) fun u hu hPu ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hl.1 (h ▸ hu), hS u (List.mem_cons_of_mem τ hu) hPu⟩
      have hcard := Finset.card_erase_add_one (hS τ List.mem_cons_self hP); omega
    · rw [show countPred P [τ] = 0 by
        change (by classical exact if P τ then 1 else 0) + 0 = 0; classical simp [hP], Nat.zero_add]
      exact countPred_le_card rest hl.2 S fun u hu hPu ↦ hS u (List.mem_cons_of_mem τ hu) hPu

private lemma foldl_growthTick_eqOn_rectBox {B R : Finset (ℤ × ℤ)} {r : ℝ} {bx by_ rx ry : ℕ}
    (hB : B ⊆ rectBox (-(bx : ℤ)) bx (-(by_ : ℤ)) by_)
    (hR : R ⊆ rectBox (-(rx : ℤ)) rx (-(ry : ℤ)) ry) {coin₁ coin₂ : ℤ × ℤ → Bool} :
    ∀ (l : List ℝ) (dx dy : ℕ),
      countPred isBlueTick l * bx + countPred (isRedTick r) l * rx ≤ dx →
      countPred isBlueTick l * by_ + countPred (isRedTick r) l * ry ≤ dy →
      ∀ (xLo xHi yLo yHi : ℤ) (σ₁ σ₂ : ℤ × ℤ → SiteColor),
      (∀ z ∈ rectBox (xLo - (dx : ℤ)) (xHi + (dx : ℤ)) (yLo - (dy : ℤ)) (yHi + (dy : ℤ)),
        σ₁ z = σ₂ z ∧ coin₁ z = coin₂ z) → ∀ z ∈ rectBox xLo xHi yLo yHi,
        (l.foldl (fun σ τ ↦ growthTick B R r coin₁ τ σ) σ₁) z =
        (l.foldl (fun σ τ ↦ growthTick B R r coin₂ τ σ) σ₂) z
  | [], _, _, _, _, _, _, _, _, _, _, h, z, hz => by
    rw [List.foldl_nil, List.foldl_nil]
    exact (h z (rectBox_subset_rectBox (by omega) (by omega) (by omega) (by omega) hz)).1
  | τ :: rest, dx, dy, hdx, hdy, xLo, xHi, yLo, yHi, σ₁, σ₂, h, z, hz => by
    simp only [List.foldl_cons]
    let dxR := countPred isBlueTick rest * bx + countPred (isRedTick r) rest * rx
    let dyR := countPred isBlueTick rest * by_ + countPred (isRedTick r) rest * ry
    let δx := countPred isBlueTick [τ] * bx + countPred (isRedTick r) [τ] * rx
    let δy := countPred isBlueTick [τ] * by_ + countPred (isRedTick r) [τ] * ry
    have hsum_x : dxR + δx ≤ dx := by
      rw [countPred_cons (l := rest), countPred_cons (l := rest), Nat.add_mul, Nat.add_mul] at hdx
      dsimp only [dxR, δx]; omega
    have hsum_y : dyR + δy ≤ dy := by
      rw [countPred_cons (l := rest), countPred_cons (l := rest), Nat.add_mul, Nat.add_mul] at hdy
      dsimp only [dyR, δy]; omega
    refine foldl_growthTick_eqOn_rectBox hB hR rest dxR dyR le_rfl le_rfl xLo xHi yLo yHi _ _
      (fun w hw ↦ ?_) z hz
    have hwm := mem_rectBox_iff.mp hw
    have hw_sub : rectBox (w.1 - (δx : ℤ)) (w.1 + (δx : ℤ)) (w.2 - (δy : ℤ)) (w.2 + (δy : ℤ)) ⊆
        rectBox (xLo - (dx : ℤ)) (xHi + (dx : ℤ)) (yLo - (dy : ℤ)) (yHi + (dy : ℤ)) :=
      rectBox_subset_rectBox (by omega) (by omega) (by omega) (by omega)
    have hw0 := h w (hw_sub (by rw [mem_rectBox_iff]; omega))
    have hB' : (isBlueTick τ ∧ ∃ b ∈ B, σ₁ (w + b) = .blue) ↔
        (isBlueTick τ ∧ ∃ b ∈ B, σ₂ (w + b) = .blue) :=
      and_congr_right fun ht ↦ exists_congr fun b ↦ and_congr_right fun hb ↦ by
        have hbm := mem_rectBox_iff.mp (hB hb)
        have hbx : bx ≤ δx := (by dsimp only [δx]; rw [countPred_singleton_pos ht]; omega)
        have hby : by_ ≤ δy := (by dsimp only [δy]; rw [countPred_singleton_pos ht]; omega)
        rw [(h (w + b) (hw_sub (by rw [mem_rectBox_iff]; simp; omega))).1]
    have hR' : (isRedTick r τ ∧ ∃ y ∈ R, σ₁ (w + y) = .red) ↔
        (isRedTick r τ ∧ ∃ y ∈ R, σ₂ (w + y) = .red) :=
      and_congr_right fun ht ↦ exists_congr fun y ↦ and_congr_right fun hy ↦ by
        have hym := mem_rectBox_iff.mp (hR hy)
        have hrx : rx ≤ δx := (by dsimp only [δx]; rw [countPred_singleton_pos ht]; omega)
        have hry : ry ≤ δy := (by dsimp only [δy]; rw [countPred_singleton_pos ht]; omega)
        rw [(h (w + y) (hw_sub (by rw [mem_rectBox_iff]; simp; omega))).1]
    refine ⟨?_, hw0.2⟩
    classical rw [growthTick_def, growthTick_def]; simp only [hw0.1, hw0.2, hB', hR']

private lemma countPred_blue_le {r t : ℝ} (hr : 0 < r) :
    countPred isBlueTick (eventTimes r t) ≤ ⌊t⌋₊ :=
  le_trans (countPred_le_card (eventTimes r t) (eventTimes_nodup r t)
    ((Finset.Icc 1 ⌊t⌋₊).image (fun n : ℕ ↦ (n : ℝ))) fun _ hτ ⟨n, hn, hnt⟩ ↦
      Finset.mem_image.mpr ⟨n, Finset.mem_Icc.mpr
        ⟨hn, Nat.le_floor (hnt ▸ ((mem_eventTimes_iff_le hr).mp hτ).1)⟩, hnt⟩)
    (le_trans Finset.card_image_le (by simp [Nat.card_Icc]))

private lemma countPred_red_le {r t : ℝ} (hr : 0 < r) :
    countPred (isRedTick r) (eventTimes r t) ≤ ⌊t / r⌋₊ :=
  le_trans (countPred_le_card (eventTimes r t) (eventTimes_nodup r t)
    ((Finset.Icc 1 ⌊t / r⌋₊).image (fun k : ℕ ↦ (k : ℝ) * r)) fun _ hτ ⟨k, hk, hkr⟩ ↦
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
        ⟨hk, Nat.le_floor ((le_div_iff₀ hr).mpr (hkr ▸ ((mem_eventTimes_iff_le hr).mp hτ).1))⟩,
        hkr⟩)
    (le_trans Finset.card_image_le (by simp [Nat.card_Icc]))

/-- Speed-of-light box locality on `rectBox xLo xHi yLo yHi`. -/
theorem stateAt_eqOn_rectBox_of_agree {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {bx by_ rx ry : ℕ} (hB : B ⊆ rectBox (-(bx : ℤ)) bx (-(by_ : ℤ)) by_)
    (hR : R ⊆ rectBox (-(rx : ℤ)) rx (-(ry : ℤ)) ry)
    {ω₁ ω₂ : ℤ × ℤ → SiteColor} {coin₁ coin₂ : ℤ × ℤ → Bool} {t : ℝ} {xLo xHi yLo yHi : ℤ}
    (hagree : ∀ z ∈ rectBox (xLo - ((⌊t⌋₊ * bx + ⌊t / r⌋₊ * rx : ℕ) : ℤ))
        (xHi + ((⌊t⌋₊ * bx + ⌊t / r⌋₊ * rx : ℕ) : ℤ))
        (yLo - ((⌊t⌋₊ * by_ + ⌊t / r⌋₊ * ry : ℕ) : ℤ))
        (yHi + ((⌊t⌋₊ * by_ + ⌊t / r⌋₊ * ry : ℕ) : ℤ)),
      ω₁ z = ω₂ z ∧ coin₁ z = coin₂ z) :
    ∀ x ∈ rectBox xLo xHi yLo yHi, stateAt B R r ω₁ coin₁ t x = stateAt B R r ω₂ coin₂ t x :=
  have hbc := countPred_blue_le (r := r) (t := t) hr
  have hrc := countPred_red_le (r := r) (t := t) hr
  foldl_growthTick_eqOn_rectBox hB hR (eventTimes r t)
    (⌊t⌋₊ * bx + ⌊t / r⌋₊ * rx) (⌊t⌋₊ * by_ + ⌊t / r⌋₊ * ry) (by gcongr) (by gcongr)
    xLo xHi yLo yHi ω₁ ω₂ hagree

/-- Pointwise speed-of-light box locality around a single site `x`. -/
theorem stateAt_eq_of_agree_on_box {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {bx by_ rx ry : ℕ} (hB : B ⊆ rectBox (-(bx : ℤ)) bx (-(by_ : ℤ)) by_)
    (hR : R ⊆ rectBox (-(rx : ℤ)) rx (-(ry : ℤ)) ry)
    {ω₁ ω₂ : ℤ × ℤ → SiteColor} {coin₁ coin₂ : ℤ × ℤ → Bool} {t : ℝ} {x : ℤ × ℤ}
    (hagree : ∀ z ∈ rectBox (x.1 - ((⌊t⌋₊ * bx + ⌊t / r⌋₊ * rx : ℕ) : ℤ))
        (x.1 + ((⌊t⌋₊ * bx + ⌊t / r⌋₊ * rx : ℕ) : ℤ))
        (x.2 - ((⌊t⌋₊ * by_ + ⌊t / r⌋₊ * ry : ℕ) : ℤ))
        (x.2 + ((⌊t⌋₊ * by_ + ⌊t / r⌋₊ * ry : ℕ) : ℤ)),
      ω₁ z = ω₂ z ∧ coin₁ z = coin₂ z) :
    stateAt B R r ω₁ coin₁ t x = stateAt B R r ω₂ coin₂ t x :=
  stateAt_eqOn_rectBox_of_agree hr hB hR hagree x (by rw [mem_rectBox_iff]; omega)

private lemma countPred_le_length {P : ℝ → Prop} : ∀ l : List ℝ, countPred P l ≤ l.length
  | [] => by simp [countPred]
  | τ :: rest => by
    rw [countPred_cons, List.length_cons]
    have h1 : countPred P [τ] ≤ 1 := by
      change (by classical exact if P τ then 1 else 0) + 0 ≤ 1
      classical split_ifs <;> omega
    have h2 := countPred_le_length (P := P) rest
    omega

private lemma measurable_of_factors_finset (S : Finset (ℤ × ℤ))
    {f : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) → SiteColor}
    (hf : ∃ g : (↥S → SiteColor × Bool) → SiteColor,
      ∀ p, f p = g (fun z ↦ (p.1 z.1, p.2 z.1))) : Measurable f := by
  rcases hf with ⟨g, hg⟩
  rw [show f = g ∘ fun p (z : ↥S) ↦ (p.1 z.1, p.2 z.1) from funext hg]
  have hg : Measurable g := fun s _ ↦ (Set.toFinite (g ⁻¹' s)).countable.measurableSet
  exact hg.comp (measurable_pi_iff.mpr fun (z : ↥S) ↦
    ((measurable_pi_apply z.1).comp measurable_fst).prodMk
      ((measurable_pi_apply z.1).comp measurable_snd))

/-- Time-`t` site color `(ω, coin) ↦ stateAt B R r ω coin t x` is measurable. -/
theorem measurable_stateAt (B R : Finset (ℤ × ℤ)) (r t : ℝ) (x : ℤ × ℤ) :
    Measurable fun p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦ stateAt B R r p.1 p.2 t x := by
  classical
  have hbox (S : Finset (ℤ × ℤ)) : S ⊆ rectBox (-((S.sup fun v ↦ v.1.natAbs : ℕ) : ℤ))
      ((S.sup fun v ↦ v.1.natAbs : ℕ) : ℤ) (-((S.sup fun v ↦ v.2.natAbs : ℕ) : ℤ))
      ((S.sup fun v ↦ v.2.natAbs : ℕ) : ℤ) := fun v hv ↦ by
    have h1 := Finset.le_sup (f := fun v : ℤ × ℤ ↦ v.1.natAbs) hv
    have h2 := Finset.le_sup (f := fun v : ℤ × ℤ ↦ v.2.natAbs) hv; rw [mem_rectBox_iff]; omega
  by_cases hr : 0 < r
  · let dx := ⌊t⌋₊ * (B.sup fun v ↦ v.1.natAbs) + ⌊t / r⌋₊ * (R.sup fun v ↦ v.1.natAbs)
    let dy := ⌊t⌋₊ * (B.sup fun v ↦ v.2.natAbs) + ⌊t / r⌋₊ * (R.sup fun v ↦ v.2.natAbs)
    let S := rectBox (x.1 - (dx : ℤ)) (x.1 + (dx : ℤ)) (x.2 - (dy : ℤ)) (x.2 + (dy : ℤ))
    refine measurable_of_factors_finset S ⟨fun q ↦ stateAt B R r
      (fun z ↦ if h : z ∈ S then (q ⟨z, h⟩).1 else .empty)
      (fun z ↦ if h : z ∈ S then (q ⟨z, h⟩).2 else false) t x, fun p ↦ ?_⟩
    exact stateAt_eq_of_agree_on_box hr (hbox B) (hbox R) fun z hz ↦ by
      have hz' : z ∈ S := hz; exact ⟨by simp [hz'], by simp [hz']⟩
  · let L := (eventTimes r t).length
    let dx := L * (B.sup fun v ↦ v.1.natAbs) + L * (R.sup fun v ↦ v.1.natAbs)
    let dy := L * (B.sup fun v ↦ v.2.natAbs) + L * (R.sup fun v ↦ v.2.natAbs)
    let S := rectBox (x.1 - (dx : ℤ)) (x.1 + (dx : ℤ)) (x.2 - (dy : ℤ)) (x.2 + (dy : ℤ))
    have hbx : countPred isBlueTick (eventTimes r t) * (B.sup fun v ↦ v.1.natAbs) +
        countPred (isRedTick r) (eventTimes r t) * (R.sup fun v ↦ v.1.natAbs) ≤ dx := by
      have h1 := countPred_le_length (P := isBlueTick) (eventTimes r t)
      have h2 := countPred_le_length (P := isRedTick r) (eventTimes r t); dsimp only [dx, L]; gcongr
    have hby : countPred isBlueTick (eventTimes r t) * (B.sup fun v ↦ v.2.natAbs) +
        countPred (isRedTick r) (eventTimes r t) * (R.sup fun v ↦ v.2.natAbs) ≤ dy := by
      have h1 := countPred_le_length (P := isBlueTick) (eventTimes r t)
      have h2 := countPred_le_length (P := isRedTick r) (eventTimes r t); dsimp only [dy, L]; gcongr
    refine measurable_of_factors_finset S ⟨fun q ↦ stateAt B R r
      (fun z ↦ if h : z ∈ S then (q ⟨z, h⟩).1 else .empty)
      (fun z ↦ if h : z ∈ S then (q ⟨z, h⟩).2 else false) t x, fun p ↦ ?_⟩
    dsimp only; rw [stateAt_def, stateAt_def]
    exact foldl_growthTick_eqOn_rectBox (hbox B) (hbox R) (eventTimes r t) dx dy hbx hby
      x.1 x.1 x.2 x.2 _ _ (fun z hz ↦ by
        have hz' : z ∈ S := hz; exact ⟨by simp [hz'], by simp [hz']⟩)
      x (by rw [mem_rectBox_iff]; omega)

lemma measurableSet_stateAt_eq (B R : Finset (ℤ × ℤ)) (r t : ℝ) (x : ℤ × ℤ) (c : SiteColor) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | stateAt B R r p.1 p.2 t x = c} :=
  (measurableSet_singleton c).preimage (measurable_stateAt B R r t x)
lemma measurableSet_eventuallyBlue (B R : Finset (ℤ × ℤ)) {r : ℝ} (hr : 0 < r) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      eventuallyBlue B R r p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | eventuallyBlue B R r p.1 p.2 x} =
      ⋃ N : ℕ, {p | stateAt B R r p.1 p.2 (N : ℝ) x = .blue} by
    ext p; simp [eventuallyBlue_iff_exists_nat hr]]
  exact MeasurableSet.iUnion fun N ↦ measurableSet_stateAt_eq B R r (N : ℝ) x .blue
lemma measurableSet_eventuallyRed (B R : Finset (ℤ × ℤ)) {r : ℝ} (hr : 0 < r) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      eventuallyRed B R r p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | eventuallyRed B R r p.1 p.2 x} =
      ⋃ K : ℕ, {p | stateAt B R r p.1 p.2 ((K : ℝ) * r) x = .red} by
    ext p; simp [eventuallyRed_iff_exists_nat hr]]
  exact MeasurableSet.iUnion fun K ↦ measurableSet_stateAt_eq B R r ((K : ℝ) * r) x .red
lemma measurableSet_eventuallyNonempty (B R : Finset (ℤ × ℤ)) {r : ℝ} (hr : 0 < r) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) |
      eventuallyNonempty B R r p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | eventuallyNonempty B R r p.1 p.2 x} =
      {p | eventuallyBlue B R r p.1 p.2 x} ∪ {p | eventuallyRed B R r p.1 p.2 x} by
    ext p; exact eventuallyNonempty_iff_eventuallyBlue_or_eventuallyRed B R r p.1 p.2 x]
  exact (measurableSet_eventuallyBlue B R hr x).union (measurableSet_eventuallyRed B R hr x)
lemma measurableSet_foreverEmpty (B R : Finset (ℤ × ℤ)) {r : ℝ} (hr : 0 < r) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | foreverEmpty B R r p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) | foreverEmpty B R r p.1 p.2 x} =
      {p | eventuallyNonempty B R r p.1 p.2 x}ᶜ by
    ext p; exact foreverEmpty_iff_not_eventuallyNonempty B R r p.1 p.2 x]
  exact (measurableSet_eventuallyNonempty B R hr x).compl

end MonotonicityLocalityMeasurability

section Symmetries

private lemma stateAt_reindex {B R : Finset (ℤ × ℤ)} {f g df : ℤ × ℤ → ℤ × ℤ}
    (hfg : ∀ z, f (g z) = z) (hgf : ∀ z, g (f z) = z) (hf_add : ∀ z w, f z + df w = f (z + w))
    (r : ℝ) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool) (t : ℝ) (x : ℤ × ℤ) :
    stateAt (B.image df) (R.image df) r (fun z ↦ ω (g z)) (fun z ↦ coin (g z)) t (f x) =
      stateAt B R r ω coin t x := by
  have htick : ∀ τ σ z,
      growthTick (B.image df) (R.image df) r (fun w ↦ coin (g w)) τ (fun w ↦ σ (g w)) (f z) =
      growthTick B R r coin τ σ z := by
    intro τ σ z
    have hB : (∃ b' ∈ B.image df, σ (g (f z + b')) = .blue) ↔ (∃ b ∈ B, σ (z + b) = .blue) :=
      ⟨fun ⟨_, hb', h⟩ ↦ let ⟨b, hbB, heq⟩ := Finset.mem_image.mp hb'
        ⟨b, hbB, by rwa [← heq, hf_add, hgf] at h⟩,
       fun ⟨b, hbB, h⟩ ↦ ⟨df b, Finset.mem_image_of_mem _ hbB, by rwa [hf_add, hgf]⟩⟩
    have hR : (∃ y' ∈ R.image df, σ (g (f z + y')) = .red) ↔ (∃ y ∈ R, σ (z + y) = .red) :=
      ⟨fun ⟨_, hy', h⟩ ↦ let ⟨y, hyR, heq⟩ := Finset.mem_image.mp hy'
        ⟨y, hyR, by rwa [← heq, hf_add, hgf] at h⟩,
       fun ⟨y, hyR, h⟩ ↦ ⟨df y, Finset.mem_image_of_mem _ hyR, by rwa [hf_add, hgf]⟩⟩
    cases h : growthTick B R r coin τ σ z
    · rw [growthTick_eq_blue_iff] at h ⊢; simp_rw [hgf, hB, hR]; exact h
    · rw [growthTick_eq_empty_iff] at h ⊢; simp_rw [hgf, hB, hR]; exact h
    · rw [growthTick_eq_red_iff] at h ⊢; simp_rw [hgf, hB, hR]; exact h
  have hfold : ∀ (l : List ℝ) (σ : ℤ × ℤ → SiteColor),
      (l.foldl (fun σ' τ ↦ growthTick (B.image df) (R.image df) r (fun w ↦ coin (g w)) τ σ')
        (fun w ↦ σ (g w))) =
      fun w ↦ (l.foldl (fun σ' τ ↦ growthTick B R r coin τ σ') σ) (g w) := by
    intro l; induction l with
    | nil => intro _; rfl
    | cons τ _ ih => intro σ; simp only [List.foldl_cons]; rw [show growthTick (B.image df)
        (R.image df) r (fun w ↦ coin (g w)) τ (fun w ↦ σ (g w)) =
        fun w ↦ growthTick B R r coin τ σ (g w) from funext fun w ↦ by
          simpa [hfg] using htick τ σ (g w), ih]
  rw [stateAt_def, stateAt_def, hfold]; dsimp only; rw [hgf]

lemma stateAt_translate (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (v : ℤ × ℤ) (t : ℝ) (x : ℤ × ℤ) :
    stateAt B R r (fun z ↦ ω (z + v)) (fun z ↦ coin (z + v)) t x =
      stateAt B R r ω coin t (x + v) := by
  simpa using stateAt_reindex (B := B) (R := R) (f := (· - v)) (g := (· + v)) (df := id)
    (fun z ↦ add_sub_cancel_right z v) (fun z ↦ sub_add_cancel z v)
    (fun z w ↦ by simp only [id_eq]; abel) r ω coin t (x + v)
lemma stateAt_reflectY (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) (x : ℤ × ℤ) :
    stateAt (B.image reflectY) (R.image reflectY) r
      (fun z ↦ ω (reflectY z)) (fun z ↦ coin (reflectY z)) t (reflectY x) =
      stateAt B R r ω coin t x := stateAt_reindex reflectY_reflectY reflectY_reflectY
  (fun z w ↦ (reflectY_add z w).symm) r ω coin t x
lemma stateAt_reflectX (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℝ) (x : ℤ × ℤ) :
    stateAt (B.image reflectX) (R.image reflectX) r
      (fun z ↦ ω (reflectX z)) (fun z ↦ coin (reflectX z)) t (reflectX x) =
      stateAt B R r ω coin t x := stateAt_reindex reflectX_reflectX reflectX_reflectX
  (fun z w ↦ (reflectX_add z w).symm) r ω coin t x
lemma eventuallyRed_iff_eventuallyBlue_colorSwap {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    eventuallyRed B R r ω coin x ↔ eventuallyBlue (R.image Prod.swap) (B.image Prod.swap)
      (1 / r) (fun z ↦ (ω z.swap).swap) (fun z ↦ !coin z.swap) x.swap :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨t / r, div_nonneg ht hr.le, by rw [stateAt_colorSwap_div hr, h]; rfl⟩,
   fun ⟨s, hs, h⟩ ↦ ⟨s * r, mul_nonneg hs hr.le, by
     have h' := stateAt_colorSwap_div (B := B) (R := R) hr ω coin (s * r) x
     rw [mul_div_cancel_right₀ _ hr.ne', h] at h'; exact SiteColor.swap_eq_blue_iff.mp h'.symm⟩⟩
lemma eventuallyBlue_iff_eventuallyRed_colorSwap {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    eventuallyBlue B R r ω coin x ↔ eventuallyRed (R.image Prod.swap) (B.image Prod.swap)
      (1 / r) (fun z ↦ (ω z.swap).swap) (fun z ↦ !coin z.swap) x.swap :=
  ⟨fun ⟨t, ht, h⟩ ↦ ⟨t / r, div_nonneg ht hr.le, by rw [stateAt_colorSwap_div hr, h]; rfl⟩,
   fun ⟨s, hs, h⟩ ↦ ⟨s * r, mul_nonneg hs hr.le, by
     have h' := stateAt_colorSwap_div (B := B) (R := R) hr ω coin (s * r) x
     rw [mul_div_cancel_right₀ _ hr.ne', h] at h'; exact SiteColor.swap_eq_red_iff.mp h'.symm⟩⟩
lemma foreverEmpty_iff_foreverEmpty_colorSwap {B R : Finset (ℤ × ℤ)} {r : ℝ} (hr : 0 < r)
    {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    foreverEmpty B R r ω coin x ↔ foreverEmpty (R.image Prod.swap) (B.image Prod.swap)
      (1 / r) (fun z ↦ (ω z.swap).swap) (fun z ↦ !coin z.swap) x.swap :=
  ⟨fun h s hs ↦ by
     have hsw := stateAt_colorSwap_div (B := B) (R := R) hr ω coin (s * r) x
     rw [mul_div_cancel_right₀ _ hr.ne', h (s * r) (mul_nonneg hs hr.le)] at hsw; simpa using hsw,
   fun h t ht ↦ by
     have hsw := stateAt_colorSwap_div (B := B) (R := R) hr ω coin t x
     rw [h (t / r) (div_nonneg ht hr.le)] at hsw; exact SiteColor.swap_eq_empty_iff.mp hsw.symm⟩

lemma eventuallyBlue_translate_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (v x : ℤ × ℤ) :
    eventuallyBlue B R r (fun z ↦ ω (z + v)) (fun z ↦ coin (z + v)) x ↔
      eventuallyBlue B R r ω coin (x + v) := by simp only [eventuallyBlue_def, stateAt_translate]
lemma eventuallyRed_translate_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (v x : ℤ × ℤ) :
    eventuallyRed B R r (fun z ↦ ω (z + v)) (fun z ↦ coin (z + v)) x ↔
      eventuallyRed B R r ω coin (x + v) := by simp only [eventuallyRed_def, stateAt_translate]
lemma foreverEmpty_translate_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (v x : ℤ × ℤ) :
    foreverEmpty B R r (fun z ↦ ω (z + v)) (fun z ↦ coin (z + v)) x ↔
      foreverEmpty B R r ω coin (x + v) := by simp only [foreverEmpty_def, stateAt_translate]
lemma eventuallyNonempty_translate_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (v x : ℤ × ℤ) :
    eventuallyNonempty B R r (fun z ↦ ω (z + v)) (fun z ↦ coin (z + v)) x ↔
      eventuallyNonempty B R r ω coin (x + v) := by
  simp only [eventuallyNonempty_def, stateAt_translate]
lemma eventuallyBlue_reflectY_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyBlue (B.image reflectY) (R.image reflectY) r (fun z ↦ ω (reflectY z))
        (fun z ↦ coin (reflectY z)) (reflectY x) ↔ eventuallyBlue B R r ω coin x := by
  simp only [eventuallyBlue_def, stateAt_reflectY]
lemma eventuallyRed_reflectY_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyRed (B.image reflectY) (R.image reflectY) r (fun z ↦ ω (reflectY z))
        (fun z ↦ coin (reflectY z)) (reflectY x) ↔ eventuallyRed B R r ω coin x := by
  simp only [eventuallyRed_def, stateAt_reflectY]
lemma foreverEmpty_reflectY_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    foreverEmpty (B.image reflectY) (R.image reflectY) r (fun z ↦ ω (reflectY z))
        (fun z ↦ coin (reflectY z)) (reflectY x) ↔ foreverEmpty B R r ω coin x := by
  simp only [foreverEmpty_def, stateAt_reflectY]
lemma eventuallyBlue_reflectX_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyBlue (B.image reflectX) (R.image reflectX) r (fun z ↦ ω (reflectX z))
        (fun z ↦ coin (reflectX z)) (reflectX x) ↔ eventuallyBlue B R r ω coin x := by
  simp only [eventuallyBlue_def, stateAt_reflectX]
lemma eventuallyRed_reflectX_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    eventuallyRed (B.image reflectX) (R.image reflectX) r (fun z ↦ ω (reflectX z))
        (fun z ↦ coin (reflectX z)) (reflectX x) ↔ eventuallyRed B R r ω coin x := by
  simp only [eventuallyRed_def, stateAt_reflectX]
lemma foreverEmpty_reflectX_iff (B R : Finset (ℤ × ℤ)) (r : ℝ) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (x : ℤ × ℤ) :
    foreverEmpty (B.image reflectX) (R.image reflectX) r (fun z ↦ ω (reflectX z))
        (fun z ↦ coin (reflectX z)) (reflectX x) ↔ foreverEmpty B R r ω coin x := by
  simp only [foreverEmpty_def, stateAt_reflectX]
lemma eventuallyNonempty_iff_eventuallyNonempty_colorSwap {B R : Finset (ℤ × ℤ)} {r : ℝ}
    (hr : 0 < r) {ω : ℤ × ℤ → SiteColor} {coin : ℤ × ℤ → Bool} {x : ℤ × ℤ} :
    eventuallyNonempty B R r ω coin x ↔
      eventuallyNonempty (R.image Prod.swap) (B.image Prod.swap) (1 / r)
        (fun z ↦ (ω z.swap).swap) (fun z ↦ !coin z.swap) x.swap := by
  rw [eventuallyNonempty_iff_eventuallyBlue_or_eventuallyRed,
    eventuallyNonempty_iff_eventuallyBlue_or_eventuallyRed,
    eventuallyBlue_iff_eventuallyRed_colorSwap hr,
    eventuallyRed_iff_eventuallyBlue_colorSwap hr, or_comm]

end Symmetries

section CausalLocalityWitnesses

/-- Concrete witness for strict monotonicity in `r` (`stateAt_antitone_r`) and backward causal
chain extraction (`exists_blue_chain_of_stateAt_eq_blue`): slowing red from `r = 1` to `r = 2`
allows blue at `(2, 0)` to capture `(1, 0)` at `t = 1` and `(0, 0)` at `t = 2`, whereas at `r = 1`
the tie-breaking coin `true` lets red at `(1, 1)` capture `(1, 0)` and then `(0, 0)`. -/
theorem exists_strict_antitone_r_and_chain_witness :
    ∃ (B R : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor) (coin : ℤ × ℤ → Bool),
      stateAt B R 2 ω coin 2 (0, 0) < stateAt B R 1 ω coin 2 (0, 0) ∧
      ∃ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
        ω (γ.head hγ) = .blue ∧ γ.getLast hγ = (0, 0) ∧ γ.IsChain (fun u v ↦ u - v ∈ B) := by
  let B : Finset (ℤ × ℤ) := {unitE1}
  let R : Finset (ℤ × ℤ) := {unitE1, unitE2}
  let ω : ℤ × ℤ → SiteColor :=
    fun z ↦ if z = (2, 0) then .blue else if z = (1, 1) then .red else .empty
  let coin : ℤ × ℤ → Bool := fun _ ↦ true
  have hev1 : eventTimes 1 1 = [1] := by
    apply (eventTimes_pairwise_lt 1 1).eq_of_mem_iff (List.pairwise_singleton _ _)
    intro τ; rw [mem_eventTimes_iff_le one_pos, List.mem_singleton]
    refine ⟨fun ⟨hle, ht⟩ ↦ ?_,
      by rintro rfl; exact ⟨le_rfl, Or.inl (by simpa using isBlueTick_nat le_rfl)⟩⟩
    rcases ht with ⟨n, hn, rfl⟩ | ⟨k, hk, rfl⟩
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
    · have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; linarith
  have hev2_1 : eventTimes 2 1 = [1] := by
    apply (eventTimes_pairwise_lt 2 1).eq_of_mem_iff (List.pairwise_singleton _ _)
    intro τ; rw [mem_eventTimes_iff_le two_pos, List.mem_singleton]
    refine ⟨fun ⟨hle, ht⟩ ↦ ?_,
      by rintro rfl; exact ⟨le_rfl, Or.inl (by simpa using isBlueTick_nat le_rfl)⟩⟩
    rcases ht with ⟨n, hn, rfl⟩ | ⟨k, hk, rfl⟩
    · have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith
    · have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; linarith
  have h1_at1 : stateAt B R 1 ω coin 1 (1, 0) = .red := by
    rw [stateAt_def, hev1, List.foldl_cons, List.foldl_nil, growthTick_eq_red_iff]
    refine Or.inr ⟨by simp [ω], ⟨1, le_rfl, by norm_num⟩,
      ⟨unitE2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), by simp [ω, unitE2_def]⟩,
      Or.inr rfl⟩
  have h1_at2 : stateAt B R 1 ω coin 2 (0, 0) = .red := by
    exact stateAt_eq_red_of_no_blue_step one_pos (k := 2) (by norm_num) (s := 1) (t := 2)
      (by norm_num) (by norm_num : ((2 : ℕ) : ℝ) * 1 ≤ 2) (Finset.mem_insert_self _ _)
      (by simpa [unitE1_def] using h1_at1) (by simp [ω]) fun b hb s' hs0 hs_lt ↦ by
        rw [Finset.mem_singleton] at hb; subst hb
        have hnot : ∀ s' : ℝ, stateAt B R 1 ω coin s' (1, 0) ≠ .blue := fun s' hbs ↦ by
          by_cases hs' : s' ≤ 0
          · rw [stateAt_of_nonpos B R one_pos _ _ hs'] at hbs; simp [ω] at hbs
          · have h1 := stateAt_mono_time one_pos (le_max_left s' 1) (by rw [hbs]; decide)
            have h2 := stateAt_mono_time one_pos (le_max_right s' 1) (by rw [h1_at1]; decide)
            rw [hbs] at h1; rw [h1_at1] at h2; rw [h1] at h2; exact absurd h2 (by decide)
        simpa [unitE1_def] using hnot s'
  have h2_at1 : stateAt B R 2 ω coin 1 (1, 0) = .blue := by
    rw [stateAt_def, hev2_1, List.foldl_cons, List.foldl_nil, growthTick_eq_blue_iff]
    refine Or.inr ⟨by simp [ω], by simpa using isBlueTick_nat le_rfl,
      ⟨unitE1, Finset.mem_singleton_self _, by simp [ω, unitE1_def]⟩, Or.inl ?_⟩
    rintro ⟨⟨k, hk, hkr⟩, _⟩; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h2_at2 : stateAt B R 2 ω coin 2 (0, 0) = .blue := by
    refine stateAt_eq_blue_of_no_red_step two_pos (n := 2) (by norm_num) (s := 1) (t := 2)
      (by norm_num) (by norm_num) (Finset.mem_singleton_self _) (by simpa [unitE1_def] using h2_at1)
      (by simp [ω]) fun y hy s' hs0 hs_lt hred ↦ ?_
    obtain ⟨γ, hγ, hhead, hlast, _, hlen, _⟩ :=
      exists_red_chain_of_stateAt_eq_red two_pos hs0 hred
    have hfl : ⌊s' / 2⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by rw [div_lt_one two_pos]; exact_mod_cast hs_lt)
    have hlen1 : γ.length = 1 := by have := List.length_pos_iff_ne_nil.mpr hγ; omega
    have hhl : γ.head hγ = γ.getLast hγ := by
      rw [List.head_eq_getElem, List.getLast_eq_getElem]; congr 1; omega
    rw [hhl, hlast] at hhead
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · simp [ω, unitE1_def] at hhead
    · rw [Finset.mem_singleton] at hy'; subst hy'; simp [ω, unitE2_def] at hhead
  obtain ⟨γ, hγ, hhead, hlast, hch, _⟩ :=
    exists_blue_chain_of_stateAt_eq_blue two_pos (by norm_num) h2_at2
  exact ⟨B, R, ω, coin, by rw [h2_at2, h1_at2]; decide, γ, hγ, hhead, hlast, hch⟩

end CausalLocalityWitnesses

end Papers.arxiv_2405_14723
