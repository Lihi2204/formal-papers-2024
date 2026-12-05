module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi--Qiang Chen, Yuchen Ding, "On a problem
   of Nathanson on non-minimal additive complements", arXiv:2407.04388,
   https://arxiv.org/abs/2407.04388. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.MinimalComplement.Enumeration

/-!
# Gap Criterion for Non-Minimal Additive Complements (`arXiv:2407.04388`, Sections 1–2)

Formalization of the gap criterion of Chen and Ding (`arXiv:2407.04388`, Theorem 1 and Section 2)
and its specialization to Chen–Yang's Theorem B(b), showing that a positive integer set whose
positive complement has an unbounded subsequence of consecutive gaps with boundedly many
complement elements between successive gap endpoints admits no minimal additive complement in
$\mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2407_04388.chen_ding_theorem1`: if $W = \{1 = w_1 < w_2 < \cdots\}$ and
  $\overline{W} = \mathbb{Z}^+ \setminus W = \{\overline{w_1} < \overline{w_2} < \cdots\}$ admit a
  strictly increasing subsequence $(i_t)$ with
  $\overline{w_{i_t + 1}} - \overline{w_{i_t}} \to +\infty$ and
  $\limsup_t |\overline{W} \cap (\overline{w_{i_t}}, \overline{w_{i_{t+1}}})| < \infty$, then `W`
  admits no minimal additive complement in `ℤ`.
- `Papers.arxiv_2407_04388.chen_yang_theoremB_b`: specialization to the full sequence (`idx = id`)
  when $\overline{w_{i + 1}} - \overline{w_i} \to +\infty$.

## Source correspondence

All references are to `main.tex` (`arXiv:2407.04388`, submitted
2024-07-05):
- Section 1 (`\label{THMB}`(b), lines 143–156): `Papers.arxiv_2407_04388.chen_yang_theoremB_b`.
- Section 1 (`\label{thm1}`, lines 175–186) & Section 2 (`Proof of Theorem 1`, lines 298–483):
  `Papers.arxiv_2407_04388.chen_ding_theorem1`.

## Formalization Notes

None.
-/

@[expose] public section

/-- Compatibility alias for `PaperLib.MinimalAddComplement.HasMinimalAddComplement`. -/
abbrev _root_.MinimalComplement.HasMinimalAddComplement {G : Type*} [Add G] (W : Set G) : Prop :=
  PaperLib.MinimalAddComplement.HasMinimalAddComplement W

namespace Papers.arxiv_2407_04388

section GapCriterion

private lemma strictMono_int_tendsto_atTop {f : ℕ → ℤ} (hf : StrictMono f) :
    Filter.Tendsto f Filter.atTop Filter.atTop := by
  have hbound : ∀ n : ℕ, f 0 + (n : ℤ) ≤ f n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : f n < f (n + 1) := hf (Nat.lt_succ_self n)
      omega
  rw [Filter.tendsto_atTop_atTop]
  intro M
  refine ⟨(M - f 0).toNat, fun n hn ↦ ?_⟩
  have hnZ : M - f 0 ≤ (n : ℤ) := by omega
  have hb := hbound n
  omega

private lemma strictAnti_int_tendsto_atBot {c : ℕ → ℤ} (hc : StrictAnti c) :
    Filter.Tendsto c Filter.atTop Filter.atBot := by
  have hbound : ∀ n : ℕ, c n ≤ c 0 - (n : ℤ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : c (n + 1) < c n := hc (Nat.lt_succ_self n)
      omega
  rw [Filter.tendsto_atTop_atBot]
  intro M
  refine ⟨(c 0 - M).toNat, fun n hn ↦ ?_⟩
  have hnZ : c 0 - M ≤ (n : ℤ) := by omega
  have hb := hbound n
  omega

private lemma exists_strictAnti_seq_below (C : Set ℤ) (hC : ¬ BddBelow C) (B : ℤ) :
    ∃ c : ℕ → ℤ, StrictAnti c ∧ ∀ s, c s ∈ C ∧ c s < B := by
  classical
  have hstep : ∀ b : ℤ, ∃ x ∈ C, x < b := fun b ↦ by
    by_contra h
    push Not at h
    exact hC ⟨b, h⟩
  let next : ℤ → ℤ := fun b ↦ (hstep b).choose
  have hnext_mem : ∀ b, next b ∈ C := fun b ↦ (hstep b).choose_spec.1
  have hnext_lt : ∀ b, next b < b := fun b ↦ (hstep b).choose_spec.2
  let c : ℕ → ℤ := Nat.rec (next B) (fun _ prev ↦ next prev)
  have hc_anti : StrictAnti c := strictAnti_nat_of_succ_lt fun n ↦ hnext_lt (c n)
  refine ⟨c, hc_anti, fun s ↦ ?_⟩
  induction s with
  | zero => exact ⟨hnext_mem B, hnext_lt B⟩
  | succ s ih => exact ⟨hnext_mem (c s), (hnext_lt (c s)).trans ih.2⟩

private lemma limsup_enat_lt_top_elim {u : ℕ → ℕ∞}
    (hu : Filter.limsup u Filter.atTop < ⊤) :
    ∃ K tW : ℕ, ∀ t ≥ tW, u t ≤ K := by
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp hu.ne
  have hlt : Filter.limsup u Filter.atTop < ((K + 1 : ℕ) : ℕ∞) := by
    rw [← hK]
    exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self K)
  have hev : ∀ᶠ t in Filter.atTop, u t < ((K + 1 : ℕ) : ℕ∞) :=
    Filter.eventually_lt_of_limsup_lt hlt ⟨⊤, Filter.Eventually.of_forall fun _ ↦ le_top⟩
  obtain ⟨tW, htW⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, tW, fun t ht ↦ ?_⟩
  have htu : u t < ((K + 1 : ℕ) : ℕ∞) := htW t ht
  cases hut : u t with
  | top => simp [hut] at htu
  | coe m =>
    rw [hut] at htu
    exact ENat.natCast_le_natCast.mpr (Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp htu))

private lemma exists_infinite_eq_of_liminf_lt_top {g : ℕ → ℕ}
    (hg : Filter.liminf (fun s ↦ (g s : ℕ∞)) Filter.atTop < ⊤) :
    ∃ h : ℕ, {s : ℕ | g s = h}.Infinite := by
  obtain ⟨K, hK⟩ := ENat.ne_top_iff_exists.mp hg.ne
  have hlt : Filter.liminf (fun s ↦ (g s : ℕ∞)) Filter.atTop < ((K + 1 : ℕ) : ℕ∞) := by
    rw [← hK]
    exact ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self K)
  have hfreq : ∃ᶠ s in Filter.atTop, g s ≤ K := by
    have h1 := Filter.frequently_lt_of_liminf_lt (h := hlt)
    exact h1.mono fun s hs ↦ Nat.lt_succ_iff.mp (ENat.natCast_lt_natCast.mp hs)
  have hinf : {s : ℕ | g s ≤ K}.Infinite := by
    refine Set.infinite_iff_exists_gt.mpr fun a ↦ ?_
    obtain ⟨b, hb1, hb2⟩ := Filter.frequently_atTop.mp hfreq (a + 1)
    exact ⟨b, hb2, by omega⟩
  by_contra hfin_all
  push Not at hfin_all
  have hfin_uni : (⋃ k ∈ (Finset.range (K + 1) : Set ℕ), {s : ℕ | g s = k}).Finite :=
    (Finset.range (K + 1)).finite_toSet.biUnion fun k _ ↦ hfin_all k
  have hsub : {s : ℕ | g s ≤ K} ⊆
      ⋃ k ∈ (Finset.range (K + 1) : Set ℕ), {s : ℕ | g s = k} := by
    intro s hs
    exact Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hs))) rfl
  exact hinf (hfin_uni.subset hsub)

private lemma contradiction_of_infinite_window {C W : Set ℤ}
    (hC : PaperLib.MinimalAddComplement.IsMinimalAddComplement C W)
    {c : ℕ → ℤ} (hc_anti : StrictAnti c) (hc_mem : ∀ s, c s ∈ C)
    {S : Set ℕ} (hS : S.Infinite)
    {K : ℕ} {B : ℕ → Set ℤ} (hB : ∀ᶠ s in Filter.atTop, (B s).encard ≤ (K + 1 : ℕ∞))
    (hwitness : ∀ s₀ ∈ S, ∀ n₀ : ℤ, (∃ w₀ ∈ W, n₀ = c s₀ + w₀) →
      (∀ c' ∈ C, c' ≠ c s₀ → ∀ w' ∈ W, n₀ ≠ c' + w') →
      ∀ᶠ s in Filter.atTop, s ∈ S → n₀ - c s ∈ B s) :
    False := by
  classical
  have huniq_all := (PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_exists_unique.mp hC).2
  have hprop : ∀ s₀ : ℕ, ∃ n₀ : ℤ, ∃ N₀ : ℕ, s₀ ∈ S →
      (∃ w₀ ∈ W, n₀ = c s₀ + w₀) ∧
      (∀ c' ∈ C, c' ≠ c s₀ → ∀ w' ∈ W, n₀ ≠ c' + w') ∧
      ∀ s ≥ N₀, s ∈ S → n₀ - c s ∈ B s := by
    intro s₀
    by_cases hs₀ : s₀ ∈ S
    · obtain ⟨n₀, w₀, hw₀, hn₀, huniq⟩ := huniq_all (c s₀) (hc_mem s₀)
      obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
        (hwitness s₀ hs₀ n₀ ⟨w₀, hw₀, hn₀⟩ huniq)
      exact ⟨n₀, N₀, fun _ ↦ ⟨⟨w₀, hw₀, hn₀⟩, huniq, hN₀⟩⟩
    · exact ⟨0, 0, fun h ↦ (hs₀ h).elim⟩
  choose n N hspec using hprop
  obtain ⟨J, hJS, hJcard⟩ := hS.exists_subset_card_eq (K + 2)
  obtain ⟨NB, hNB⟩ := Filter.eventually_atTop.mp hB
  let M : ℕ := max NB (J.sup N)
  obtain ⟨s, hsS, hsgt⟩ := Set.infinite_iff_exists_gt.mp hS M
  have hs_NB : NB ≤ s := (le_max_left NB (J.sup N)).trans hsgt.le
  have hcard_lt : (B s).encard < (J : Set ℕ).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, hJcard]
    refine (hNB s hs_NB).trans_lt ?_
    exact_mod_cast Nat.lt_succ_self (K + 1)
  have hmaps : Set.MapsTo (fun s₀ ↦ n s₀ - c s) (J : Set ℕ) (B s) := by
    intro s₀ hs₀J
    have hs₀S : s₀ ∈ S := hJS hs₀J
    have hs_N : N s₀ ≤ s :=
      ((Finset.le_sup (f := N) hs₀J).trans (le_max_right NB (J.sup N))).trans hsgt.le
    exact (hspec s₀ hs₀S).2.2 s hs_N hsS
  obtain ⟨s₁, hs₁J, s₂, hs₂J, hne, heq⟩ :=
    Set.exists_ne_map_eq_of_encard_lt_of_maps_to hcard_lt hmaps
  have hn_eq : n s₁ = n s₂ := sub_left_inj.mp heq
  have hc_ne : c s₂ ≠ c s₁ := hc_anti.injective.ne hne.symm
  obtain ⟨⟨w₂, hw₂, hn₂⟩, _, _⟩ := hspec s₂ (hJS hs₂J)
  obtain ⟨_, huniq₁, _⟩ := hspec s₁ (hJS hs₁J)
  exact huniq₁ (c s₂) (hc_mem s₂) hc_ne w₂ hw₂ (hn_eq.trans hn₂)

/-- **Chen–Ding gap criterion**: Let `W ⊆ ℤ` have strictly increasing enumeration `w : ℕ → ℤ`
with `w 0 = 1`, and let `wbar : ℕ → ℤ` strictly enumerate `{n : ℤ | 0 < n} \ W`. If there exists
a strictly increasing index sequence `idx : ℕ → ℕ` such that
`wbar (idx t + 1) - wbar (idx t) → +∞` as `t → ∞` while
`limsup_{t → ∞} |({n : ℤ | 0 < n} \ W) ∩ (wbar (idx t), wbar (idx (t + 1)))| < ∞`, then `W` has
no minimal additive complement in `ℤ`. -/
theorem chen_ding_theorem1 {W : Set ℤ} {w wbar : ℕ → ℤ} {idx : ℕ → ℕ}
    (hw : StrictMono w) (hw0 : w 0 = 1) (hWr : Set.range w = W)
    (hwbar : StrictMono wbar)
    (hWbar : Set.range wbar = {n : ℤ | 0 < n} \ W)
    (hidx : StrictMono idx)
    (hgap : Filter.Tendsto (fun t ↦ wbar (idx t + 1) - wbar (idx t))
      Filter.atTop Filter.atTop)
    (hcard : Filter.limsup (fun t ↦
      (({n : ℤ | 0 < n} \ W) ∩ Set.Ioo (wbar (idx t)) (wbar (idx (t + 1)))).encard)
      Filter.atTop < ⊤) :
    ¬ MinimalComplement.HasMinimalAddComplement W := by
  classical
  rintro ⟨C, hC⟩
  have hCW : PaperLib.MinimalAddComplement.IsAddComplement C W :=
    (PaperLib.MinimalAddComplement.isMinimalAddComplement_iff_exists_unique.mp hC).1
  have hW_bdd : BddBelow W := by
    refine ⟨1, fun x hx ↦ ?_⟩
    rw [← hWr] at hx
    obtain ⟨k, rfl⟩ := hx
    exact hw0 ▸ hw.monotone (Nat.zero_le k)
  have hC_unb : ¬ BddBelow C := hCW.not_bddBelow_left hW_bdd
  obtain ⟨c, hc_anti, hc_spec⟩ := exists_strictAnti_seq_below C hC_unb (-wbar (idx 0 + 1))
  have hc_mem : ∀ s, c s ∈ C := fun s ↦ (hc_spec s).1
  have hc_lt : ∀ s, c s < -wbar (idx 0 + 1) := fun s ↦ (hc_spec s).2
  have hc_bot : Filter.Tendsto c Filter.atTop Filter.atBot :=
    strictAnti_int_tendsto_atBot hc_anti
  let Wbar : Set ℤ := {n : ℤ | 0 < n} \ W
  have hwbar_idx_top : Filter.Tendsto (fun u ↦ wbar (idx u + 1)) Filter.atTop Filter.atTop :=
    strictMono_int_tendsto_atTop
      (fun a b hab ↦ hwbar (Nat.add_lt_add_right (hidx hab) 1))
  have hu_ex : ∀ s : ℕ, ∃ u : ℕ, -c s < wbar (idx u + 1) := fun s ↦ by
    obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (hwbar_idx_top (Filter.Ioi_mem_atTop (-c s)))
    exact ⟨U, hU U le_rfl⟩
  let u : ℕ → ℕ := fun s ↦ Nat.find (hu_ex s)
  have hu_pos : ∀ s, 1 ≤ u s := fun s ↦ by
    by_contra h0
    have hu0 : u s = 0 := by omega
    have hgt : -c s < wbar (idx 0 + 1) := hu0 ▸ Nat.find_spec (hu_ex s)
    have hcs := hc_lt s
    omega
  have hu_upper : ∀ s, -c s < wbar (idx (u s) + 1) := fun s ↦ Nat.find_spec (hu_ex s)
  have hu_lower : ∀ s, wbar (idx (u s - 1) + 1) ≤ -c s := fun s ↦ by
    have hlt : u s - 1 < u s := Nat.sub_lt (hu_pos s) Nat.one_pos
    exact not_lt.mp (Nat.find_min (hu_ex s) hlt)
  have hu_top : Filter.Tendsto u Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro U
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hc_bot (Filter.Iic_mem_atBot (-wbar (idx U + 1))))
    refine ⟨N, fun s hs ↦ ?_⟩
    by_contra hlt
    have hleU : u s ≤ U := (not_le.mp hlt).le
    have hw_le : wbar (idx (u s) + 1) ≤ wbar (idx U + 1) :=
      hwbar.monotone (Nat.add_le_add_right (hidx.monotone hleU) 1)
    have hcs : c s ≤ -wbar (idx U + 1) := hN s hs
    have hus := hu_upper s
    omega
  obtain ⟨K, tW, htW⟩ := limsup_enat_lt_top_elim hcard
  let Bwin : ℕ → Set ℤ := fun t ↦ Wbar ∩ Set.Ioo (wbar (idx t)) (wbar (idx (t + 1) + 1))
  have hBwin_card : ∀ t ≥ tW, (Bwin t).encard ≤ (K + 1 : ℕ∞) := by
    intro t ht
    have hsub : Bwin t ⊆
        (Wbar ∩ Set.Ioo (wbar (idx t)) (wbar (idx (t + 1)))) ∪ {wbar (idx (t + 1))} := by
      rintro x ⟨hxWbar, hxlo, hxhi⟩
      have hxr : x ∈ Set.range wbar := hWbar.symm ▸ hxWbar
      obtain ⟨m, rfl⟩ := hxr
      have hm_hi : m < idx (t + 1) + 1 := hwbar.lt_iff_lt.mp hxhi
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm_hi) with hlt | rfl
      · exact Or.inl ⟨hxWbar, hxlo, hwbar hlt⟩
      · exact Or.inr rfl
    refine (Set.encard_le_encard hsub).trans ?_
    refine (Set.encard_union_le _ _).trans ?_
    rw [Set.encard_singleton]
    exact add_le_add (htW t ht) le_rfl
  let g₁ : ℕ → ℕ := fun s ↦ (-c s - wbar (idx (u s - 1) + 1)).toNat
  let g₂ : ℕ → ℕ := fun s ↦ (c s + wbar (idx (u s) + 1)).toNat
  have hg₁_eq : ∀ s, (g₁ s : ℤ) = -c s - wbar (idx (u s - 1) + 1) := fun s ↦
    Int.toNat_of_nonneg (sub_nonneg.mpr (hu_lower s))
  have hg₂_eq : ∀ s, (g₂ s : ℤ) = c s + wbar (idx (u s) + 1) := fun s ↦
    Int.toNat_of_nonneg (by have hus := hu_upper s; omega)
  have hB_u_pred : ∀ᶠ s in Filter.atTop, (Bwin (u s - 1)).encard ≤ (K + 1 : ℕ∞) :=
    Filter.Eventually.mono (hu_top (Filter.Ici_mem_atTop (tW + 1))) fun s hs ↦ by
      have hs' : tW + 1 ≤ u s := Set.mem_Ici.mp hs
      exact hBwin_card (u s - 1) (by omega)
  have hB_u : ∀ᶠ s in Filter.atTop, (Bwin (u s)).encard ≤ (K + 1 : ℕ∞) :=
    Filter.Eventually.mono (hu_top (Filter.Ici_mem_atTop tW)) fun s hs ↦ hBwin_card (u s) hs
  have hnotW : ∀ s₀ s : ℕ, s₀ < s → ∀ n₀ : ℤ,
      (∀ c' ∈ C, c' ≠ c s₀ → ∀ w' ∈ W, n₀ ≠ c' + w') → n₀ - c s ∉ W := by
    intro s₀ s hlt n₀ huniq hw'
    have hne : c s ≠ c s₀ := (hc_anti hlt).ne
    exact huniq (c s) (hc_mem s) hne (n₀ - c s) hw' (by omega)
  by_cases hcase1 : Filter.liminf (fun s ↦ (g₁ s : ℕ∞)) Filter.atTop < ⊤
  · obtain ⟨h, hS₁⟩ := exists_infinite_eq_of_liminf_lt_top hcase1
    refine contradiction_of_infinite_window hC hc_anti hc_mem hS₁ hB_u_pred
      fun s₀ hs₀ n₀ _ huniq ↦ ?_
    have hev_cs : ∀ᶠ s in Filter.atTop, c s < n₀ := hc_bot (Filter.Iio_mem_atBot n₀)
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      (hgap (Filter.Ioi_mem_atTop (|n₀| + (h : ℤ))))
    have hev_u : ∀ᶠ s in Filter.atTop, T₀ + 1 ≤ u s := hu_top (Filter.Ici_mem_atTop (T₀ + 1))
    have hev_gt : ∀ᶠ s in Filter.atTop, s₀ < s := Filter.eventually_gt_atTop s₀
    filter_upwards [hev_cs, hev_u, hev_gt] with s hcs huT hs₀s hsS
    have hh : -c s - wbar (idx (u s - 1) + 1) = (h : ℤ) := by
      rw [← hg₁_eq s]
      exact congrArg (Nat.cast : ℕ → ℤ) hsS
    have hup : 1 ≤ u s := hu_pos s
    have hgap1 : |n₀| + (h : ℤ) < wbar (idx (u s - 1) + 1) - wbar (idx (u s - 1)) :=
      hT₀ (u s - 1) (by omega)
    have hgap2 : |n₀| + (h : ℤ) < wbar (idx (u s) + 1) - wbar (idx (u s)) :=
      hT₀ (u s) (by omega)
    have hw_idx_le : wbar (idx (u s - 1) + 1) ≤ wbar (idx (u s)) :=
      hwbar.monotone (Nat.succ_le_of_lt (hidx (Nat.sub_lt hup Nat.one_pos)))
    have hlow : wbar (idx (u s - 1)) < n₀ - c s := by
      have h1 := hu_lower s
      have h2 := neg_le_abs n₀
      omega
    have hhi : n₀ - c s < wbar (idx (u s) + 1) := by
      have h1 := le_abs_self n₀
      omega
    have hu_succ : u s - 1 + 1 = u s := Nat.sub_add_cancel hup
    refine ⟨⟨Set.mem_ofPred_eq.mpr (sub_pos.mpr hcs), hnotW s₀ s hs₀s n₀ huniq⟩, hlow, ?_⟩
    simpa only [hu_succ] using hhi
  · by_cases hcase2 : Filter.liminf (fun s ↦ (g₂ s : ℕ∞)) Filter.atTop < ⊤
    · obtain ⟨ℓ, hS₂⟩ := exists_infinite_eq_of_liminf_lt_top hcase2
      refine contradiction_of_infinite_window hC hc_anti hc_mem hS₂ hB_u
        fun s₀ hs₀ n₀ _ huniq ↦ ?_
      have hev_cs : ∀ᶠ s in Filter.atTop, c s < n₀ := hc_bot (Filter.Iio_mem_atBot n₀)
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
        (hgap (Filter.Ioi_mem_atTop (|n₀| + (ℓ : ℤ))))
      have hev_u : ∀ᶠ s in Filter.atTop, T₀ ≤ u s := hu_top (Filter.Ici_mem_atTop T₀)
      have hev_gt : ∀ᶠ s in Filter.atTop, s₀ < s := Filter.eventually_gt_atTop s₀
      filter_upwards [hev_cs, hev_u, hev_gt] with s hcs huT hs₀s hsS
      have hℓ : c s + wbar (idx (u s) + 1) = (ℓ : ℤ) := by
        rw [← hg₂_eq s]
        exact congrArg (Nat.cast : ℕ → ℤ) hsS
      have hgap1 : |n₀| + (ℓ : ℤ) < wbar (idx (u s) + 1) - wbar (idx (u s)) :=
        hT₀ (u s) huT
      have hgap2 : |n₀| + (ℓ : ℤ) < wbar (idx (u s + 1) + 1) - wbar (idx (u s + 1)) :=
        hT₀ (u s + 1) (by omega)
      have hw_idx_le : wbar (idx (u s) + 1) ≤ wbar (idx (u s + 1)) :=
        hwbar.monotone (Nat.succ_le_of_lt (hidx (Nat.lt_succ_self (u s))))
      have hlow : wbar (idx (u s)) < n₀ - c s := by
        have h1 := neg_le_abs n₀
        omega
      have hhi : n₀ - c s < wbar (idx (u s + 1) + 1) := by
        have h1 := hu_upper s
        have h2 := le_abs_self n₀
        omega
      exact ⟨⟨Set.mem_ofPred_eq.mpr (sub_pos.mpr hcs), hnotW s₀ s hs₀s n₀ huniq⟩, hlow, hhi⟩
    · have htop1 : Filter.liminf (fun s ↦ (g₁ s : ℕ∞)) Filter.atTop = ⊤ :=
        top_le_iff.mp (not_lt.mp hcase1)
      have htop2 : Filter.liminf (fun s ↦ (g₂ s : ℕ∞)) Filter.atTop = ⊤ :=
        top_le_iff.mp (not_lt.mp hcase2)
      refine contradiction_of_infinite_window hC hc_anti hc_mem Set.infinite_univ hB_u_pred
        fun s₀ _ n₀ _ huniq ↦ ?_
      have hev_cs : ∀ᶠ s in Filter.atTop, c s < n₀ := hc_bot (Filter.Iio_mem_atBot n₀)
      have hev_g1 : ∀ᶠ s in Filter.atTop, (n₀.natAbs : ℕ∞) < (g₁ s : ℕ∞) :=
        Filter.eventually_lt_of_lt_liminf (htop1 ▸ ENat.natCast_lt_top n₀.natAbs)
      have hev_g2 : ∀ᶠ s in Filter.atTop, (n₀.natAbs : ℕ∞) < (g₂ s : ℕ∞) :=
        Filter.eventually_lt_of_lt_liminf (htop2 ▸ ENat.natCast_lt_top n₀.natAbs)
      have hev_gt : ∀ᶠ s in Filter.atTop, s₀ < s := Filter.eventually_gt_atTop s₀
      filter_upwards [hev_cs, hev_g1, hev_g2, hev_gt] with s hcs hg1 hg2 hs₀s _
      have hg1Z : |n₀| < -c s - wbar (idx (u s - 1) + 1) := by
        rw [← hg₁_eq s, ← Int.natCast_natAbs n₀]
        exact Int.ofNat_lt.mpr (ENat.natCast_lt_natCast.mp hg1)
      have hg2Z : |n₀| < c s + wbar (idx (u s) + 1) := by
        rw [← hg₂_eq s, ← Int.natCast_natAbs n₀]
        exact Int.ofNat_lt.mpr (ENat.natCast_lt_natCast.mp hg2)
      have hw_lt : wbar (idx (u s - 1)) < wbar (idx (u s - 1) + 1) :=
        hwbar (Nat.lt_succ_self _)
      have hlow : wbar (idx (u s - 1)) < n₀ - c s := by
        have h1 := neg_le_abs n₀
        omega
      have hhi : n₀ - c s < wbar (idx (u s) + 1) := by
        have h1 := le_abs_self n₀
        omega
      have hu_succ : u s - 1 + 1 = u s := Nat.sub_add_cancel (hu_pos s)
      refine ⟨⟨Set.mem_ofPred_eq.mpr (sub_pos.mpr hcs), hnotW s₀ s hs₀s n₀ huniq⟩, hlow, ?_⟩
      simpa only [hu_succ] using hhi

/-- **Chen–Yang complement-gap criterion**: If `W ⊆ ℤ` has strictly increasing enumeration
`w : ℕ → ℤ` with `w 0 = 1`, `wbar : ℕ → ℤ` strictly enumerates `{n : ℤ | 0 < n} \ W`, and
`wbar (i + 1) - wbar i → +∞` as `i → ∞`, then `W` has no minimal additive complement in `ℤ`. -/
theorem chen_yang_theoremB_b {W : Set ℤ} {w wbar : ℕ → ℤ}
    (hw : StrictMono w) (hw0 : w 0 = 1) (hWr : Set.range w = W)
    (hwbar : StrictMono wbar)
    (hWbar : Set.range wbar = {n : ℤ | 0 < n} \ W)
    (hgap : Filter.Tendsto (fun i ↦ wbar (i + 1) - wbar i) Filter.atTop Filter.atTop) :
    ¬ MinimalComplement.HasMinimalAddComplement W := by
  refine chen_ding_theorem1 hw hw0 hWr hwbar hWbar strictMono_id hgap ?_
  have hempty : ∀ t : ℕ,
      ({n : ℤ | 0 < n} \ W) ∩ Set.Ioo (wbar (id t)) (wbar (id (t + 1))) = ∅ := by
    intro t
    refine Set.eq_empty_iff_forall_notMem.mpr fun x ⟨hx, hxlo, hxhi⟩ ↦ ?_
    dsimp only [id_eq] at hxlo hxhi
    have hxr : x ∈ Set.range wbar := hWbar.symm ▸ hx
    obtain ⟨m, rfl⟩ := hxr
    have h1 : t < m := hwbar.lt_iff_lt.mp hxlo
    have h2 : m < t + 1 := hwbar.lt_iff_lt.mp hxhi
    omega
  simp_rw [hempty, Set.encard_empty, Filter.limsup_const]
  exact ENat.zero_ne_top.lt_top

end GapCriterion

end Papers.arxiv_2407_04388
