module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Ghandeharizadeh, Sandy Irani, Jenny
   Lam, Jason Yap, "CAMP: A Cost Adaptive Multi-Queue Eviction Policy for Key-Value Stores",
   arXiv:2411.01246, https://arxiv.org/abs/2411.01246, DOI:
   https://doi.org/10.1145/2663165.2663317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01246.CAMP

import Mathlib.Tactic.Linarith

/-!
# Evolving Access-Pattern Eviction Guarantee (Section 3.1)

This module formalizes the evolving-workload eviction guarantee of Section 3.1 in
`main.tex` (lines 793–795, `arXiv:2411.01246`):
after Trace File 1 finishes in state `s₁`, once subsequent non-overlapping requests contain a set
`S` of distinct items having the maximum rounded cost-to-size ratio whose total size reaches the
cache capacity `C`, CAMP has evicted every key-value pair from `s₁.cache`.

## Main results

* `Papers.arxiv_2411_01246.camp_evicts_old_trace_of_max_ratio_size_ge`: complete eviction of
  stale Trace File 1 items once newer maximum-ratio items reach total size `C`.
-/

public section

namespace Papers.arxiv_2411_01246

universe u

variable {α : Type u} [DecidableEq α]

/-- During `gdsEvictLoop` with `lruMinSelector`, if an item `x` remains in the cache after
eviction and `y ∈ M` has strictly larger lexicographic key `(H, lastUsed)` than `x`, then `y`
also remains in the cache after eviction. -/
private theorem gdsEvictLoop_preserves_higher_key {size : α → ℝ} {C : ℝ}
    {M : Finset α} {L : ℝ} {H : α → ℝ} {t : α → ℕ} {p x y : α}
    (hx : x ∈ (gdsEvictLoop size C (lruMinSelector α) M L H t p).1)
    (hyM : y ∈ M) (hlt : toLex (H x, t x) < toLex (H y, t y)) :
    y ∈ (gdsEvictLoop size C (lruMinSelector α) M L H t p).1 := by
  induction hn : M.card using Nat.strong_induction_on generalizing M L with
  | ind n ih =>
    by_cases hroom : usedSize size M + size p ≤ C
    · rw [gdsEvictLoop_of_le hroom]
      exact hyM
    · have hgt : C < usedSize size M + size p := lt_of_not_ge hroom
      have hne : M.Nonempty := ⟨y, hyM⟩
      rw [gdsEvictLoop_of_gt hgt hne] at hx ⊢
      set q := (lruMinSelector α).choose M hne H t
      have hqM : q ∈ M := (lruMinSelector α).choose_mem M hne H t
      have hsub := gdsEvictLoop_subset (size := size) (C := C) (sel := lruMinSelector α)
        (M.erase q) (H q) H t p
      have hxM : x ∈ M := Finset.mem_of_mem_erase (hsub hx)
      have hqy : y ≠ q := by
        intro heq
        rw [heq] at hlt
        have hle := lruMinSelector_le_lex M hne H t hxM
        exact not_lt_of_ge hle hlt
      have hy_er : y ∈ M.erase q := Finset.mem_erase.2 ⟨hqy, hyM⟩
      exact ih (M.erase q).card (hn ▸ Finset.card_erase_lt_of_mem hqM) hx hy_er rfl

/-- An item not in `s.cache` and never requested in `reqs` never enters the cache. -/
private theorem gdsRun_notMem_of_notMem {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {x : α} {reqs : List α} {s : GdsState α} (hxr : x ∉ reqs) (hxc : x ∉ s.cache) :
    x ∉ (gdsRun size cost C sel s reqs).cache := by
  induction reqs generalizing s with
  | nil => rw [gdsRun_nil]; exact hxc
  | cons r rs ih =>
    rw [gdsRun_cons]
    have hxr_ne : x ≠ r := fun h ↦ hxr (h ▸ List.mem_cons_self)
    apply ih (fun h ↦ hxr (List.mem_cons_of_mem r h))
    by_cases hr : r ∈ s.cache
    · rw [gdsStep_of_mem hr]; exact hxc
    · rw [gdsStep_of_notMem hr]
      simp only [Finset.mem_insert, hxr_ne, false_or]
      intro hmem
      exact hxc (gdsEvictLoop_subset s.cache s.level s.prio s.lastUsed r hmem)

/-- If an unrequested item `x` survives `reqs` in GDS with LRU tie-breaking, then every item `y`
requested during `reqs` whose ratio equals `R_max` (dominating `x`'s priority) also survives in
the final cache. -/
private theorem gdsLru_survives_max_ratio {size cost : α → ℝ} {C : ℝ} {R_max : ℝ}
    (hsize_pos : ∀ q, 0 < size q) (hcost : ∀ q, 0 ≤ cost q) (hfit : ∀ q, size q ≤ C)
    {s : GdsState α} (hs : GdsInv size cost C s) {x : α} (hx_init : x ∈ s.cache)
    (hx_hi : s.prio x ≤ s.level + R_max)
    {reqs : List α} (hx_not_req : x ∉ reqs)
    (hx_final : x ∈ (gdsRun size cost C (lruMinSelector α) s reqs).cache) :
    ∀ y ∈ reqs, cost y / size y = R_max →
      y ∈ (gdsRun size cost C (lruMinSelector α) s reqs).cache := by
  suffices hstrong : ∀ (T : Finset α),
      (∀ y ∈ T, y ∈ s.cache ∧ toLex (s.prio x, s.lastUsed x) < toLex (s.prio y, s.lastUsed y)) →
      (∀ y ∈ T, y ∈ (gdsRun size cost C (lruMinSelector α) s reqs).cache) ∧
      (∀ y ∈ reqs, cost y / size y = R_max →
        y ∈ (gdsRun size cost C (lruMinSelector α) s reqs).cache) by
    exact (hstrong ∅ (fun _ h ↦ absurd h (Finset.notMem_empty _))).2
  induction reqs generalizing s with
  | nil =>
    intro T hT
    rw [gdsRun_nil]
    exact ⟨fun y hy ↦ (hT y hy).1, fun _ hy ↦ absurd hy List.not_mem_nil⟩
  | cons p ps ih =>
    intro T hT
    rw [gdsRun_cons] at hx_final ⊢
    have hxp : x ≠ p := fun h ↦ hx_not_req (h ▸ List.mem_cons_self)
    have hx_not_ps : x ∉ ps := fun h ↦ hx_not_req (List.mem_cons_of_mem p h)
    set s' := gdsStep size cost C (lruMinSelector α) s p
    have hs' : GdsInv size cost C s' :=
      (gdsStep_inv_and_valid (sel := lruMinSelector α) (hsize_pos p) (hcost p) (hfit p) hs).1
    have hL_mono : s.level ≤ s'.level := gdsStep_level_mono (sel := lruMinSelector α) (hfit p) hs
    have hx_s' : x ∈ s'.cache := by
      by_contra hx_not
      exact gdsRun_notMem_of_notMem hx_not_ps hx_not hx_final
    have hx_prio' : s'.prio x = s.prio x := by
      by_cases hp : p ∈ s.cache
      · simp only [s', gdsStep_of_mem hp, Function.update_of_ne hxp]
      · simp only [s', gdsStep_of_notMem hp, Function.update_of_ne hxp]
    have hx_lu' : s'.lastUsed x = s.lastUsed x := by
      by_cases hp : p ∈ s.cache
      · simp only [s', gdsStep_of_mem hp, Function.update_of_ne hxp]
      · simp only [s', gdsStep_of_notMem hp, Function.update_of_ne hxp]
    have hx_hi' : s'.prio x ≤ s'.level + R_max := by linarith
    have hT_surv : ∀ y ∈ T,
        y ∈ s'.cache ∧ toLex (s'.prio x, s'.lastUsed x) < toLex (s'.prio y, s'.lastUsed y) := by
      intro y hyT
      obtain ⟨hy_cache, hy_lt⟩ := hT y hyT
      by_cases hyp : y = p
      · subst hyp
        have hy_in' : y ∈ s'.cache := by
          by_cases hp : y ∈ s.cache
          · rw [show s' = gdsStep size cost C (lruMinSelector α) s y from rfl, gdsStep_of_mem hp]
            exact hp
          · rw [show s' = gdsStep size cost C (lruMinSelector α) s y from rfl,
              gdsStep_of_notMem hp]
            exact Finset.mem_insert_self y _
        have hy_prio' : s.prio y ≤ s'.prio y := by
          have hhi_y := (hs.prio_bounds y hy_cache).2
          by_cases hp : y ∈ s.cache
          · simp only [s', gdsStep_of_mem hp, Function.update_self]
            exact hhi_y
          · simp only [s', gdsStep_of_notMem hp, Function.update_self]
            have hLm : s.level ≤ (gdsEvictLoop size C (lruMinSelector α) s.cache s.level
                s.prio s.lastUsed y).2 :=
              (gdsEvictLoop_spec (sel := lruMinSelector α) (t := s.lastUsed) (hfit y)
                hs.prio_bounds).2.1
            linarith
        have hy_lu' : s.lastUsed x < s'.lastUsed y := by
          have hlt_clk := hs.lastUsed_lt_clock x hx_init
          by_cases hp : y ∈ s.cache
          · simp only [s', gdsStep_of_mem hp, Function.update_self, hlt_clk]
          · simp only [s', gdsStep_of_notMem hp, Function.update_self, hlt_clk]
        refine ⟨hy_in', ?_⟩
        rw [hx_prio', hx_lu', Prod.Lex.lt_iff]
        rw [Prod.Lex.lt_iff] at hy_lt
        rcases hy_lt with hlt | ⟨heq, _⟩
        · exact Or.inl (lt_of_lt_of_le hlt hy_prio')
        · rcases lt_or_eq_of_le hy_prio' with hlt' | heq'
          · exact Or.inl (heq ▸ hlt')
          · exact Or.inr ⟨heq.trans heq', hy_lu'⟩
      · have hy_prio' : s'.prio y = s.prio y := by
          by_cases hp : p ∈ s.cache
          · simp only [s', gdsStep_of_mem hp, Function.update_of_ne hyp]
          · simp only [s', gdsStep_of_notMem hp, Function.update_of_ne hyp]
        have hy_lu' : s'.lastUsed y = s.lastUsed y := by
          by_cases hp : p ∈ s.cache
          · simp only [s', gdsStep_of_mem hp, Function.update_of_ne hyp]
          · simp only [s', gdsStep_of_notMem hp, Function.update_of_ne hyp]
        refine ⟨?_, by rw [hx_prio', hx_lu', hy_prio', hy_lu']; exact hy_lt⟩
        by_cases hp : p ∈ s.cache
        · rw [show s' = gdsStep size cost C (lruMinSelector α) s p from rfl, gdsStep_of_mem hp]
          exact hy_cache
        · rw [show s' = gdsStep size cost C (lruMinSelector α) s p from rfl, gdsStep_of_notMem hp]
          refine Finset.mem_insert_of_mem ?_
          have hx_loop :
              x ∈ (gdsEvictLoop size C (lruMinSelector α) s.cache s.level s.prio s.lastUsed p).1 :=
            by
            rw [show s' = gdsStep size cost C (lruMinSelector α) s p from rfl,
              gdsStep_of_notMem hp] at hx_s'
            exact Finset.mem_of_mem_insert_of_ne hx_s' hxp
          exact gdsEvictLoop_preserves_higher_key hx_loop hy_cache hy_lt
    by_cases hp_max : cost p / size p = R_max
    · have hp_in' : p ∈ s'.cache := by
        by_cases hp : p ∈ s.cache
        · rw [show s' = gdsStep size cost C (lruMinSelector α) s p from rfl, gdsStep_of_mem hp]
          exact hp
        · rw [show s' = gdsStep size cost C (lruMinSelector α) s p from rfl, gdsStep_of_notMem hp]
          exact Finset.mem_insert_self p _
      have hp_lt' : toLex (s'.prio x, s'.lastUsed x) < toLex (s'.prio p, s'.lastUsed p) := by
        have hp_prio' : s'.prio p = s'.level + R_max := by
          by_cases hp : p ∈ s.cache
          · simp only [s', gdsStep_of_mem hp, Function.update_self, hp_max]
          · simp only [s', gdsStep_of_notMem hp, Function.update_self, hp_max]
        have hp_lu' : s'.lastUsed p = s.clock := by
          by_cases hp : p ∈ s.cache
          · simp only [s', gdsStep_of_mem hp, Function.update_self]
          · simp only [s', gdsStep_of_notMem hp, Function.update_self]
        rw [Prod.Lex.lt_iff, hp_prio', hp_lu', hx_lu']
        rcases lt_or_eq_of_le hx_hi' with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hs.lastUsed_lt_clock x hx_init⟩
      have hrec := ih hs' hx_s' hx_hi' hx_not_ps hx_final (insert p T) (by
        intro y hy
        rcases Finset.mem_insert.1 hy with rfl | hyT
        · exact ⟨hp_in', hp_lt'⟩
        · exact hT_surv y hyT)
      refine ⟨fun y hyT ↦ hrec.1 y (Finset.mem_insert_of_mem hyT), ?_⟩
      intro y hy hratio_y
      rcases List.mem_cons.1 hy with rfl | hyps
      · exact hrec.1 y (Finset.mem_insert_self y T)
      · exact hrec.2 y hyps hratio_y
    · have hrec := ih hs' hx_s' hx_hi' hx_not_ps hx_final T hT_surv
      refine ⟨hrec.1, ?_⟩
      intro y hy hratio_y
      rcases List.mem_cons.1 hy with rfl | hyps
      · exact absurd hratio_y hp_max
      · exact hrec.2 y hyps hratio_y

/-- **Section 3.1 evolving access-pattern eviction guarantee** (`main.tex:793-795`):
once Trace File 1 ends in state `s₁` (whose cached items all have rounded cost-to-size ratio at
most `R_max`), if subsequent requests `reqs₂` never reference any item from `s₁.cache` and
include a set `S` of distinct items of maximum rounded ratio `R_max` whose combined size reaches
the cache capacity `C`, then CAMP evicts **every** item from `s₁.cache`. -/
theorem camp_evicts_old_trace_of_max_ratio_size_ge {p_prec R_max : ℕ} {ratio : α → ℕ}
    {scale C : ℝ} {size : α → ℝ}
    (hscale : 0 < scale) (hsize_pos : ∀ q, 0 < size q) (hfit : ∀ q, size q ≤ C)
    {s₁ : CampState α} (hs₁ : CampInv p_prec ratio scale size C s₁)
    (hmax : ∀ x ∈ s₁.cache, campRound p_prec (ratio x) ≤ R_max)
    {reqs₂ : List α} (hdisj : ∀ r ∈ reqs₂, r ∉ s₁.cache)
    {S : Finset α} (hS_req : ∀ y ∈ S, y ∈ reqs₂)
    (hS_max : ∀ y ∈ S, campRound p_prec (ratio y) = R_max)
    (hS_size : C ≤ usedSize size S) :
    ∀ x ∈ s₁.cache, x ∉ (campRun p_prec ratio scale size C s₁ reqs₂).cache := by
  intro x hx_s₁ hx_final
  have hsim := campRun_inv_and_simulates_gds hscale hsize_pos hfit hs₁ reqs₂
  set s₂ := campRun p_prec ratio scale size C s₁ reqs₂
  have hx_not_req : x ∉ reqs₂ := fun h ↦ hdisj x h hx_s₁
  have hx_gds_final : x ∈ (gdsRun size (roundedCost p_prec ratio scale size) C (lruMinSelector α)
      s₁.toGdsState reqs₂).cache := by
    rw [← hsim.2.1]
    exact hx_final
  have hx_hi : s₁.prio x ≤ s₁.level + (R_max : ℝ) / scale := by
    have hhi : s₁.prio x ≤ s₁.level + roundedCost p_prec ratio scale size x / size x :=
      (hs₁.gds_inv.prio_bounds x hx_s₁).2
    rw [roundedCost_div_size (ne_of_gt (hsize_pos x))] at hhi
    have hle_R : (campRound p_prec (ratio x) : ℝ) / scale ≤ (R_max : ℝ) / scale :=
      div_le_div_of_nonneg_right (by exact_mod_cast hmax x hx_s₁) (le_of_lt hscale)
    linarith
  have hsurv := gdsLru_survives_max_ratio (R_max := (R_max : ℝ) / scale)
    hsize_pos (roundedCost_nonneg hscale fun q ↦ le_of_lt (hsize_pos q)) hfit
    hs₁.gds_inv hx_s₁ hx_hi hx_not_req hx_gds_final
  have hS_sub : S ⊆ s₂.cache := by
    intro y hy
    have hratio_y : roundedCost p_prec ratio scale size y / size y = (R_max : ℝ) / scale := by
      rw [roundedCost_div_size (ne_of_gt (hsize_pos y)), hS_max y hy]
    have hy_gds := hsurv y (hS_req y hy) hratio_y
    rw [← hsim.2.1] at hy_gds
    exact hy_gds
  have hx_not_S : x ∉ S := fun h ↦ hx_not_req (hS_req x h)
  have hins_sub : insert x S ⊆ s₂.cache := Finset.insert_subset hx_final hS_sub
  have hcap_le : usedSize size s₂.cache ≤ C := hsim.1.gds_inv.cache_valid
  have hcap_gt : C < usedSize size s₂.cache := by
    calc
      C < size x + usedSize size S := by linarith [hsize_pos x]
      _ = usedSize size (insert x S) := (usedSize_insert_of_notMem hx_not_S).symm
      _ ≤ usedSize size s₂.cache := usedSize_mono (fun q ↦ le_of_lt (hsize_pos q)) hins_sub
  linarith

end Papers.arxiv_2411_01246
