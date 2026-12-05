module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.StateTransitions

import Mathlib.Tactic.FinCases

/-!
# Case 2 Transition Infrastructure

Reusable frame-preservation, doctor-map, special-configuration, and border-transition lemmas
supporting all subcases of Case 2 of Alice's winning $4$-coloring strategy on $P_4 \square P_n$
(`arXiv:2412.17668v1`, Section 3).

## Main declarations

- Row/direction and extension helpers: `flipRow_not_zero`, `flipRow_not_one`, `flipRow_not_two`,
  `flipRow_not_three`, `case2_stepDir_eq_one_or_neg_one`, `colAt_of_ext`,
  `case2_not_colEmpty_of_ext`, `two_step_ext`, `not_isSafeVertex_of_one_colored`
- Doctor and border preservation: `ValidGridState.cleanDocs_valid_of_case2`, `case2_add_patient`,
  `hasValidBorderConfig_of_case2_step`, `leftBorder_prop5_of_case2_step`
- Special-configuration preservation and master transitions: `special_preserve_of_case2`,
  `case2_step_std`, `case2_step_single_right`

## Source correspondence

Supports Case 2 of Theorem 1 in `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in
P_4 × P_n`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Coordinates, Extensions, and Doctor-Map Helpers -/

section Helpers

lemma flipRow_not_zero (hf : Bool) : flipRow (!hf) 0 = flipRow hf 3 := by cases hf <;> rfl
lemma flipRow_not_one (hf : Bool) : flipRow (!hf) 1 = flipRow hf 2 := by cases hf <;> rfl
lemma flipRow_not_two (hf : Bool) : flipRow (!hf) 2 = flipRow hf 1 := by cases hf <;> rfl
lemma flipRow_not_three (hf : Bool) : flipRow (!hf) 3 = flipRow hf 0 := by cases hf <;> rfl

lemma flipRow_true_zero : flipRow true 0 = 3 := rfl
lemma flipRow_true_one : flipRow true 1 = 2 := rfl
lemma flipRow_true_two : flipRow true 2 = 1 := rfl
lemma flipRow_true_three : flipRow true 3 = 0 := rfl

lemma case2_stepDir_eq_one_or_neg_one (isRight : Bool) :
    stepDir isRight = 1 ∨ stepDir isRight = -1 := by
  cases isRight <;> simp

lemma colAt_of_ext {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u a, c₀ u = some a → c₂ u = some a) {r : Fin 4} {k : ℤ} {a : Fin 4}
    (h : colAt c₀ r k = some a) : colAt c₂ r k = some a := by
  have hb := colAt_eq_some_imp_bounds h
  rw [colAt_of_bounds c₀ r hb.1 hb.2] at h
  rw [colAt_of_bounds c₂ r hb.1 hb.2]
  exact hext _ _ h

lemma case2_not_colEmpty_of_ext {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u a, c₀ u = some a → c₂ u = some a) {k : ℤ}
    (hne : ¬ ColEmpty c₀ k) : ¬ ColEmpty c₂ k := fun hemp ↦ hne fun r ↦ by
  cases h0 : colAt c₀ r k with
  | none => rfl
  | some a =>
    have h2 := hemp r; rw [colAt_of_ext hext h0] at h2; cases h2

lemma colAt_eq_of_agree {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {jB jA : Fin n} (hagree : ∀ (r : Fin 4) (k : Fin n), k ≠ jB → k ≠ jA → c₂ (r, k) = c₀ (r, k))
    (r : Fin 4) {k : ℤ} (hkB : k ≠ (jB : ℤ)) (hkA : k ≠ (jA : ℤ)) :
    colAt c₂ r k = colAt c₀ r k := by
  by_cases hb : 0 ≤ k ∧ k < n
  · rw [colAt_of_bounds c₂ r hb.1 hb.2, colAt_of_bounds c₀ r hb.1 hb.2]
    exact hagree r ⟨k.toNat, by omega⟩
      (fun h ↦ hkB (by have := congrArg Fin.val h; dsimp at this; omega))
      (fun h ↦ hkA (by have := congrArg Fin.val h; dsimp at this; omega))
  · push Not at hb
    by_cases hlt : k < 0
    · rw [colAt_of_lt_zero c₂ r hlt, colAt_of_lt_zero c₀ r hlt]
    · have hge : (n : ℤ) ≤ k := hb (by omega)
      rw [colAt_of_ge c₂ r hge, colAt_of_ge c₀ r hge]

lemma colEmpty_of_agree {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {jB jA : Fin n} (hagree : ∀ (r : Fin 4) (k : Fin n), k ≠ jB → k ≠ jA → c₂ (r, k) = c₀ (r, k))
    {k : ℤ} (hkB : k ≠ (jB : ℤ)) (hkA : k ≠ (jA : ℤ)) (hemp : ColEmpty c₀ k) :
    ColEmpty c₂ k := fun r ↦ by
  rw [colAt_eq_of_agree hagree r hkB hkA]; exact hemp r

lemma two_step_ext {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hc : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c)
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ ∧
    (∀ u a, c u = some a → c₂ u = some a) ∧
    (∀ (r : Fin 4) (k : Fin n), k ≠ vB.2 → k ≠ vA.2 → c₂ (r, k) = c (r, k)) := by
  have hc₁ := hc.update_of_isLegalColorMove hB
  refine ⟨hc₁.update_of_isLegalColorMove hA, fun u a hu ↦ ?_, fun r k hkB hkA ↦ ?_⟩
  · have huB : u ≠ vB := fun h ↦ by subst h; rw [hB.1] at hu; cases hu
    have huA : u ≠ vA := fun h ↦ by
      subst h; have h1 := hA.1; rw [Function.update_of_ne huB, hu] at h1; cases h1
    rw [Function.update_of_ne huA, Function.update_of_ne huB, hu]
  · have hA' : (r, k) ≠ vA := fun h ↦ hkA (congrArg Prod.snd h)
    have hB' : (r, k) ≠ vB := fun h ↦ hkB (congrArg Prod.snd h)
    rw [Function.update_of_ne hA', Function.update_of_ne hB']

private lemma degree_pathGraph_eq_two_of_interior {n : ℕ} {k : Fin n}
    (h0 : 0 < k.val) (hn : k.val + 1 < n) : (pathGraph n).degree k = 2 := by
  rw [← card_neighborFinset_eq_degree]
  let kl : Fin n := ⟨k.val - 1, by omega⟩
  let kr : Fin n := ⟨k.val + 1, hn⟩
  have heq : (pathGraph n).neighborFinset k = {kl, kr} := by
    ext x; rw [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · exact Or.inr (Fin.ext (by dsimp [kr]; omega))
      · exact Or.inl (Fin.ext (by dsimp [kl]; omega))
    · rintro (rfl | rfl)
      · exact Or.inr (by dsimp [kl]; omega)
      · exact Or.inl (by dsimp [kr])
  have hne : kl ≠ kr := fun h ↦ by have := congrArg Fin.val h; dsimp [kl, kr] at this; omega
  rw [heq, Finset.card_pair hne]

/-- An uncolored strictly interior vertex of $P_4 \square P_n$ with at most one colored neighbor is
not safe. -/
lemma not_isSafeVertex_of_one_colored {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {k : Fin n} (hr : r = 1 ∨ r = 2) (h0 : 0 < k.val) (hn : k.val + 1 < n)
    (hnone : c (r, k) = none)
    (hone : ∃ u₀ : Fin 4 × Fin n, ∀ u : Fin 4 × Fin n,
      (pathGraph 4 □ pathGraph n).Adj (r, k) u → u ≠ u₀ → c u = none) :
    ¬ IsSafeVertex c (r, k) := by
  obtain ⟨u₀, hu₀⟩ := hone
  rintro (hsome | hdeg | ⟨u₁, u₂, a, hne, h1, h2, hc1, hc2⟩ |
    ⟨u₁, u₂, _, _, _, a₁, a₂, _, _, h12, _, _, _, _, _, h1, h2, _, _, _, hc1, hc2, _⟩)
  · rw [hnone] at hsome; simp at hsome
  · have hr0 : 0 < r.val := by rcases hr with rfl | rfl <;> decide
    have hrn : r.val + 1 < 4 := by rcases hr with rfl | rfl <;> decide
    have hd4 : (pathGraph 4 □ pathGraph n).degree (r, k) = 4 := by
      rw [degree_boxProd, degree_pathGraph_eq_two_of_interior hr0 hrn,
        degree_pathGraph_eq_two_of_interior h0 hn]
    omega
  · by_cases hu1 : u₁ = u₀
    · have hu2 : u₂ ≠ u₀ := fun h ↦ hne (hu1.trans h.symm)
      rw [hu₀ u₂ h2 hu2] at hc2; cases hc2
    · rw [hu₀ u₁ h1 hu1] at hc1; cases hc1
  · have hne : u₁ ≠ u₂ := fun h ↦ h12 (Option.some.inj (hc1.symm.trans (h ▸ hc2)))
    by_cases hu1 : u₁ = u₀
    · have hu2 : u₂ ≠ u₀ := fun h ↦ hne (hu1.trans h.symm)
      rw [hu₀ u₂ h2 hu2] at hc2; cases hc2
    · rw [hu₀ u₁ h1 hu1] at hc1; cases hc1

lemma ValidGridState.cleanDocs_valid_of_case2 {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {specials : List SpecialConfig}
    (h : ValidGridState c docs specials) {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hA_nd : ¬ IsDoctor docs vA)
    (hB_ok : ∀ p d₁ d₂, docs p = some (d₁, d₂) → (vB = d₁ ∨ vB = d₂) →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) p) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    ValidDoctorMap c₂ (cleanDocs c₂ docs) ∧
    (∀ v, IsSoundVertex (cleanDocs c₂ docs) v → InBlock c₂ v.2) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨hc₂, hext, _⟩ := two_step_ext h.proper hB hA
  refine ⟨validDoctorMap_cleanDocs_of_extend hc₂ hext h.validDocs fun p d₁ d₂ hp hns ↦ ?_,
    fun v hv ↦ ?_⟩
  · obtain ⟨_, _, _, _, hd1, hd2, _, _⟩ := h.validDocs.1 p d₁ d₂ hp
    have hnd : ∀ d, (d = d₁ ∨ d = d₂) → c d = none → c₂ d = none := fun d hd hcd ↦ by
      have hdA : d ≠ vA := fun heq ↦ hA_nd ⟨p, d₁, d₂, hp, heq ▸ hd⟩
      have hdB : d ≠ vB := fun heq ↦ hns (hB_ok p d₁ d₂ hp (heq ▸ hd))
      dsimp only [c₂]; rw [Function.update_of_ne hdA, Function.update_of_ne hdB, hcd]
    exact ⟨hnd d₁ (Or.inl rfl) hd1, hnd d₂ (Or.inr rfl) hd2⟩
  · obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hv
    have hp := ((cleanDocs_eq_some_iff c₂ docs v d₁ d₂).mp hd).2
    exact (h.sound_inBlock (by simp [hp])).mono hext

/-- Conditionally adds a new sound patient `p` with doctors `(d₁, d₂)` to `cleanDocs c₂ docs`
when `p` is not already safe under `c₂`. -/
lemma case2_add_patient {n : ℕ}
    {c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (hvd : ValidDoctorMap c₂ (cleanDocs c₂ docs))
    (hsound_in : ∀ v, IsSoundVertex (cleanDocs c₂ docs) v → InBlock c₂ v.2)
    {p d₁ d₂ : Fin 4 × Fin n} (hp_in : InBlock c₂ p.2) (hp_none : docs p = none)
    (hne : d₁ ≠ d₂)
    (hadj₁ : (pathGraph 4 □ pathGraph n).Adj p d₁)
    (hadj₂ : (pathGraph 4 □ pathGraph n).Adj p d₂)
    (hc₁ : c₂ d₁ = none) (hc₂ : c₂ d₂ = none)
    (hs₁ : IsSafeVertex c₂ d₁) (hs₂ : IsSafeVertex c₂ d₂)
    (hnd₁ : ¬ IsDoctor (cleanDocs c₂ docs) d₁)
    (hnd₂ : ¬ IsDoctor (cleanDocs c₂ docs) d₂) :
    ∃ docs₁ : DoctorMap n,
      ValidDoctorMap c₂ docs₁ ∧
      (∀ v, IsSoundVertex docs₁ v → InBlock c₂ v.2) ∧
      (∀ q x, docs q = some x → ¬ IsSafeVertex c₂ q → docs₁ q = some x) ∧
      (∀ v, IsDoctor docs₁ v → IsDoctor docs v ∨ v = d₁ ∨ v = d₂) ∧
      (IsSafeVertex c₂ p ∨ IsSoundVertex docs₁ p) := by
  by_cases hsp : IsSafeVertex c₂ p
  · refine ⟨cleanDocs c₂ docs, hvd, hsound_in, fun q ⟨x₁, x₂⟩ hq hns ↦
      (cleanDocs_eq_some_iff c₂ docs q x₁ x₂).mpr ⟨hns, hq⟩,
      fun v hv ↦ Or.inl (isDoctor_cleanDocs_imp hv), Or.inl hsp⟩
  · let docs₁ := Function.update (cleanDocs c₂ docs) p (some (d₁, d₂))
    refine ⟨docs₁, ?_, ?_, ?_, ?_, Or.inr (by simp [docs₁])⟩
    · exact validDoctorMap_update_some hvd hsp hne hadj₁ hadj₂ hc₁ hc₂ hs₁ hs₂
        (fun h' ↦ hnd₁ (isDoctor_update_none_imp h'))
        (fun h' ↦ hnd₂ (isDoctor_update_none_imp h'))
    · intro v hv; by_cases hvp : v = p
      · exact hvp ▸ hp_in
      · dsimp only [docs₁] at hv; rw [isSoundVertex_iff, Function.update_of_ne hvp] at hv
        exact hsound_in v hv
    · intro q ⟨x₁, x₂⟩ hq hns
      have hqp : q ≠ p := fun h ↦ by subst h; rw [hp_none] at hq; cases hq
      dsimp only [docs₁]; rw [Function.update_of_ne hqp]
      exact (cleanDocs_eq_some_iff c₂ docs q x₁ x₂).mpr ⟨hns, hq⟩
    · rintro v ⟨q, x₁, x₂, hq, hv⟩
      by_cases hqp : q = p
      · subst hqp; simp only [docs₁, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩; exact Or.inr hv
      · dsimp only [docs₁] at hq; rw [Function.update_of_ne hqp] at hq
        exact Or.inl (isDoctor_cleanDocs_imp ⟨q, x₁, x₂, hq, hv⟩)

end Helpers

/-! ### 2. Universal Border and Special-Configuration Preservation -/

section Preservation

private lemma flipRow_one_adj_cases (hf : Bool) {ru : Fin 4}
    (hr : (pathGraph 4).Adj (flipRow hf 1) ru) :
    ru = flipRow hf 0 ∨ ru = flipRow hf 2 := by
  rw [← flipRow_flipRow hf ru]
  have h := (flipRow_adj_iff hf 1 (flipRow hf ru)).mp (by simpa using hr)
  generalize flipRow hf ru = m at h ⊢
  fin_cases m <;> simp [pathGraph_adj] at h ⊢

private lemma not_isSafe_mid_three_none {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {k : Fin n} (h0 : 0 < k.val) (hn : k.val + 1 < n)
    (hself : colAt c (flipRow hf 1) k = none)
    {r_none : Fin 4} (hr_none : r_none = 0 ∨ r_none = 2)
    (hvn : colAt c (flipRow hf r_none) k = none)
    (hhl : colAt c (flipRow hf 1) ((k : ℤ) - 1) = none)
    (hhr : colAt c (flipRow hf 1) ((k : ℤ) + 1) = none) :
    ¬ IsSafeVertex c (flipRow hf 1, k) := by
  let r_other : Fin 4 := if r_none = 0 then 2 else 0
  refine not_isSafeVertex_of_one_colored (by cases hf <;> decide) h0 hn
    (by rwa [← colAt_fin c]) ⟨(flipRow hf r_other, k), fun ⟨ru, ju⟩ hadj hne ↦ ?_⟩
  rcases boxProd_adj.mp hadj with ⟨hr, hcol⟩ | ⟨hj_adj, hrow⟩
  · dsimp at hcol; subst hcol
    rcases flipRow_one_adj_cases hf hr with rfl | rfl
    · rcases hr_none with rfl | rfl
      · rwa [← colAt_fin c]
      · exact False.elim (hne rfl)
    · rcases hr_none with rfl | rfl
      · exact False.elim (hne rfl)
      · rwa [← colAt_fin c]
  · dsimp at hrow; rw [← hrow, ← colAt_fin c]
    rcases pathGraph_adj.mp hj_adj with hlt | hgt
    · rwa [show (ju : ℤ) = (k : ℤ) + 1 by dsimp at hlt; omega]
    · rwa [show (ju : ℤ) = (k : ℤ) - 1 by dsimp at hgt; omega]

private lemma not_isSafe_mid_horiz_one {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {k : Fin n} (h0 : 0 < k.val) (hn : k.val + 1 < n)
    (hself : colAt c (flipRow hf 1) k = none)
    (h0n : colAt c (flipRow hf 0) k = none) (h2n : colAt c (flipRow hf 2) k = none)
    (hhl : colAt c (flipRow hf 1) ((k : ℤ) - 1) = none) :
    ¬ IsSafeVertex c (flipRow hf 1, k) := by
  refine not_isSafeVertex_of_one_colored (by cases hf <;> decide) h0 hn
    (by rwa [← colAt_fin c]) ⟨(flipRow hf 1, ⟨k.val + 1, hn⟩), fun ⟨ru, ju⟩ hadj hne ↦ ?_⟩
  rcases boxProd_adj.mp hadj with ⟨hr, hcol⟩ | ⟨hj_adj, hrow⟩
  · dsimp at hcol; subst hcol
    rcases flipRow_one_adj_cases hf hr with rfl | rfl <;> rwa [← colAt_fin c]
  · dsimp at hrow; rw [← hrow]
    rcases pathGraph_adj.mp hj_adj with hlt | hgt
    · exact False.elim (hne (Prod.ext hrow.symm (Fin.ext (by dsimp at hlt ⊢; omega))))
    · rw [← colAt_fin c, show (ju : ℤ) = (k : ℤ) - 1 by dsimp at hgt; omega]; exact hhl

/-- Universal border preservation for any border column `k ∉ {vB.2, vA.2}` after a Case 2 step. -/
lemma hasValidBorderConfig_of_case2_step {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs docs₁ : DoctorMap n}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hc : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c)
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB) (hA_nd : ¬ IsDoctor docs vA)
    {k : Fin n} {dir : Bool} (hkB : k ≠ vB.2) (hkA : k ≠ vA.2)
    (hk_dir : IsBorderInDir (Function.update (Function.update c vB (some aB)) vA (some aA)) k dir)
    (hdocs_k : ∀ r x, docs (r, k) = some x →
      ¬ IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, k) →
      docs₁ (r, k) = some x)
    (hnd_k : ∀ r, IsDoctor docs₁ (r, k) → IsDoctor docs (r, k))
    (hbc : HasValidBorderConfig c docs k dir) :
    HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
      docs₁ k dir := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨hc₂, hext, hagree⟩ := two_step_ext hc hB hA
  have hcolk : ∀ r, colAt c₂ r k = colAt c r k := fun r ↦ by
    rw [colAt_fin, colAt_fin]; exact hagree r k hkB hkA
  rcases hbc with ⟨hf, a, h0, h2, hd1, hd3, hne⟩ | ⟨hf, a, h2, h1, hprev⟩ |
    ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe, hdoc⟩ |
    ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ | ⟨hf, a, b, e, hab, hae, hbe, h0, h3, h2, h1, hp2, hne⟩
  · exact Or.inl ⟨hf, a, (hcolk _).trans h0, (hcolk _).trans h2,
      fun h' ↦ hd1 (hnd_k _ h'), fun h' ↦ hd3 (hnd_k _ h'),
      fun b hb1 hb3 ↦ hne b ((hcolk _).symm.trans hb1) ((hcolk _).symm.trans hb3)⟩
  · exact Or.inr (Or.inl ⟨hf, a, (hcolk _).trans h2, (hcolk _).trans h1,
      hprev.imp (colAt_of_ext hext) id⟩)
  · let jPrev : Fin n := ⟨((k : ℤ) - stepDir dir).toNat, by omega⟩
    have hjPrev_val : (jPrev : ℤ) = (k : ℤ) - stepDir dir := Int.toNat_of_nonneg hb.1
    have hjPrev_ne : jPrev ≠ k := fun heq ↦ by
      have := congrArg Fin.val heq
      rcases case2_stepDir_eq_one_or_neg_one dir with hd | hd <;> omega
    have hprev_doc : IsDoctor docs (flipRow hf 1, jPrev) :=
      hdoc.elim (fun hd ↦ ⟨_, _, _, hd, Or.inl rfl⟩) (fun hd ↦ ⟨_, _, _, hd, Or.inr rfl⟩)
    have hprev_neA : (flipRow hf 1, jPrev) ≠ vA := fun heq ↦ hA_nd (heq ▸ hprev_doc)
    have hprev_neB : (flipRow hf 1, jPrev) ≠ vB := fun heq ↦ hnoDoc (by
      rw [isCase1DoctorTrigger_iff]
      rcases hdoc with hd | hd
      · exact ⟨(flipRow hf 1, k), _, _, hd, Or.inl heq.symm, Or.inl (heq ▸ hjPrev_ne)⟩
      · exact ⟨(flipRow hf 1, k), _, _, hd, Or.inr heq.symm, Or.inl (heq ▸ hjPrev_ne)⟩)
    have hm1₂ : colAt c₂ (flipRow hf 1) ((k : ℤ) - stepDir dir) = none := by
      rw [← hjPrev_val, colAt_fin] at hm1 ⊢
      dsimp only [c₂]; rw [Function.update_of_ne hprev_neA, Function.update_of_ne hprev_neB, hm1]
    have hemp_next : ColEmpty c₂ ((k : ℤ) + stepDir dir) := by
      cases dir
      · intro r; have := hk_dir.2.2 r; rwa [stepDir_false, ← sub_eq_add_neg]
      · intro r; have := hk_dir.2.2.1 r; rwa [stepDir_true]
    have hk_bounds : 0 < k.val ∧ k.val + 1 < n := by
      cases dir
      · rw [stepDir_false] at hb; exact ⟨hk_dir.2.1, by omega⟩
      · rw [stepDir_true] at hb; exact ⟨by omega, by have := hk_dir.2.1; omega⟩
    have hnsafe : ¬ IsSafeVertex c₂ (flipRow hf 1, k) := by
      have hhl : colAt c₂ (flipRow hf 1) ((k : ℤ) - 1) = none := by
        cases dir
        · simpa [stepDir_false, sub_eq_add_neg] using hemp_next (flipRow hf 1)
        · simpa [stepDir_true] using hm1₂
      have hhr : colAt c₂ (flipRow hf 1) ((k : ℤ) + 1) = none := by
        cases dir
        · simpa [stepDir_false] using hm1₂
        · simpa [stepDir_true] using hemp_next (flipRow hf 1)
      exact not_isSafe_mid_three_none hk_bounds.1 hk_bounds.2 ((hcolk _).trans h1)
        (Or.inr rfl) ((hcolk _).trans h2) hhl hhr
    refine Or.inr (Or.inr (Or.inl ⟨hb, hf, a, (hcolk _).trans h0, (hcolk _).trans h3,
      (hcolk _).trans h1, (hcolk _).trans h2, colAt_of_ext hext hm2, hm1₂,
      hsafe.mono hc₂ hext, hdoc.imp (fun hd ↦ hdocs_k _ _ hd hnsafe)
        (fun hd ↦ hdocs_k _ _ hd hnsafe)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hf, a, b, hab, (hcolk _).trans h3, (hcolk _).trans h2, (hcolk _).trans h1,
        colAt_of_ext hext hm2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, b, e, hab, hae, hbe,
      (hcolk _).trans h0, (hcolk _).trans h3, (hcolk _).trans h2, (hcolk _).trans h1,
      colAt_of_ext hext hp2, case2_not_colEmpty_of_ext hext hne⟩)))

/-- Property (5) preservation for any left border column `k ∉ {vB.2, vA.2}` after a Case 2 step. -/
lemma leftBorder_prop5_of_case2_step {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs docs₁ : DoctorMap n}
    {specials specials₁ : List SpecialConfig} {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (h : ValidGridState c docs specials)
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB) (hA_nd : ¬ IsDoctor docs vA)
    {k : Fin n} (hkB : k ≠ vB.2) (hkA : k ≠ vA.2)
    (hklb : IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) k)
    (hdocs_k : ∀ r x, docs (r, k) = some x →
      ¬ IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, k) →
      docs₁ (r, k) = some x)
    (hnd_k : ∀ r, IsDoctor docs₁ (r, k) → IsDoctor docs (r, k))
    (hlam_k : ∀ sp ∈ specials, sp.kind.IsLambda → sp.col = k.val →
      ∃ sp' ∈ specials₁, sp'.kind.IsLambda ∧ sp'.col = k.val) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    IsBetaBorder c₂ k false ∨ IsGammaBorder c₂ docs₁ k false ∨
      IsDeltaBorder c₂ k false ∨ IsPiBorder c₂ k false ∨
      (∃ sp ∈ specials₁, sp.kind.IsLambda ∧ sp.col = k.val) ∨
      (∃ (hf : Bool) (a : Fin 4),
        colAt c₂ (flipRow hf 0) k = some a ∧ colAt c₂ (flipRow hf 2) k = some a ∧
        colAt c₂ (flipRow hf 1) k = none ∧ colAt c₂ (flipRow hf 3) k = none ∧
        ¬ IsDoctor docs₁ (flipRow hf 1, k) ∧ ¬ IsDoctor docs₁ (flipRow hf 3, k)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨hc₂, hext, hagree⟩ := two_step_ext h.proper hB hA
  have hklb₀ := isLeftBorder_of_ext_ne hext hagree hkB hkA hklb
  have hcolk : ∀ r, colAt c₂ r k = colAt c r k := fun r ↦ by
    rw [colAt_fin, colAt_fin]; exact hagree r k hkB hkA
  rcases h.leftBorder_prop5 hklb₀ with hbeta | hgamma | hdelta | hpi |
    ⟨sp, hmem, hlam, hcol⟩ | ⟨hf, a, h0, h2, h1, h3, hd1, hd3⟩
  · rcases hbeta with ⟨hf, a, h2, h1, hprev⟩
    exact Or.inl ⟨hf, a, (hcolk _).trans h2, (hcolk _).trans h1,
      hprev.imp (colAt_of_ext hext) id⟩
  · have hbc := hasValidBorderConfig_of_case2_step h.proper hB hA hnoDoc hA_nd hkB hkA
      ((isBorderInDir_false c₂ k).mpr hklb) hdocs_k hnd_k (Or.inr (Or.inr (Or.inl hgamma)))
    rcases hbc with hα | hβ | hγ | hδ | hπ
    · rcases hgamma with ⟨_, hf, _, _, _, h1, h2, _⟩
      rcases hα with ⟨hf', a', _, h2', _⟩
      exfalso; rw [hcolk] at h2'
      cases hf <;> cases hf' <;>
        simp only [flipRow_false, flipRow_true_one, flipRow_true_two] at h1 h2 h2'
      · rw [h2] at h2'; cases h2'
      · rw [h1] at h2'; cases h2'
      · rw [h1] at h2'; cases h2'
      · rw [h2] at h2'; cases h2'
    · exact Or.inl hβ
    · exact Or.inr (Or.inl hγ)
    · exact Or.inr (Or.inr (Or.inl hδ))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hπ)))
  · rcases hdelta with ⟨hf, a, b, hab, h3, h2, h1, hm2⟩
    exact Or.inr (Or.inr (Or.inl ⟨hf, a, b, hab, (hcolk _).trans h3, (hcolk _).trans h2,
      (hcolk _).trans h1, colAt_of_ext hext hm2⟩))
  · rcases hpi with ⟨hf, a, b, e, hab, hae, hbe, h0, h3, h2, h1, hp2, hne⟩
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, a, b, e, hab, hae, hbe, (hcolk _).trans h0,
      (hcolk _).trans h3, (hcolk _).trans h2, (hcolk _).trans h1,
      colAt_of_ext hext hp2, case2_not_colEmpty_of_ext hext hne⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hlam_k sp hmem hlam hcol)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, (hcolk _).trans h0, (hcolk _).trans h2,
      (hcolk _).trans h1, (hcolk _).trans h3, fun h' ↦ hd1 (hnd_k _ h'),
      fun h' ↦ hd3 (hnd_k _ h')⟩))))

private lemma lambda_col2_upgrade {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA a : Fin 4} {hf : Bool} {s : ℕ}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hm2 : (s : ℤ) - 2 = (vB.2 : ℤ)) (hneA : vA.2 ≠ vB.2)
    (hm0 : colAt c (flipRow hf 0) ((s : ℤ) - 2) = none)
    (hm1 : colAt c (flipRow hf 1) ((s : ℤ) - 2) = some a)
    (hm2n : colAt c (flipRow hf 2) ((s : ℤ) - 2) = none)
    (hm3 : colAt c (flipRow hf 3) ((s : ℤ) - 2) = some a) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    (colAt c₂ (flipRow hf 0) ((s : ℤ) - 2) = none ∧
      ∃ e : Fin 4, e ≠ a ∧ colAt c₂ (flipRow hf 2) ((s : ℤ) - 2) = some e) ∨
    (colAt c₂ (flipRow hf 2) ((s : ℤ) - 2) = none ∧
      ∃ e : Fin 4, e ≠ a ∧ colAt c₂ (flipRow hf 0) ((s : ℤ) - 2) = some e) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  rcases vB with ⟨rB, jB⟩
  have hm0' : c (flipRow hf 0, jB) = none := by rw [← colAt_fin c, ← hm2]; exact hm0
  have hm1' : c (flipRow hf 1, jB) = some a := by rw [← colAt_fin c, ← hm2]; exact hm1
  have hm2' : c (flipRow hf 2, jB) = none := by rw [← colAt_fin c, ← hm2]; exact hm2n
  have hm3' : c (flipRow hf 3, jB) = some a := by rw [← colAt_fin c, ← hm2]; exact hm3
  have hvB_row : rB = flipRow hf 0 ∨ rB = flipRow hf 2 := by
    have hvB0 : c (rB, jB) = none := hB.1
    rw [← flipRow_flipRow hf rB] at hvB0 ⊢
    generalize flipRow hf rB = kr at hvB0 ⊢
    fin_cases kr
    · exact Or.inl rfl
    · change c (flipRow hf 1, jB) = none at hvB0; rw [hm1'] at hvB0; cases hvB0
    · exact Or.inr rfl
    · change c (flipRow hf 3, jB) = none at hvB0; rw [hm3'] at hvB0; cases hvB0
  have haB_ne : aB ≠ a := by
    rcases hvB_row with rfl | rfl <;> intro heq <;> subst heq
    · exact hB.2 (flipRow hf 1, jB)
        (boxProd_adj_left.mpr ((flipRow_adj_iff hf 0 1).mpr (by rw [pathGraph_adj]; decide))) hm1'
    · exact hB.2 (flipRow hf 1, jB)
        (boxProd_adj_left.mpr ((flipRow_adj_iff hf 2 1).mpr (by rw [pathGraph_adj]; decide))) hm1'
  have hcolB : ∀ r, colAt c₂ r ((s : ℤ) - 2) =
      if r = rB then some aB else c (r, jB) := fun r ↦ by
    rw [hm2, colAt_fin]; dsimp only [c₂]
    have hne_vA : (r, jB) ≠ vA := fun h' ↦ hneA (congrArg Prod.snd h').symm
    rw [Function.update_of_ne hne_vA]
    split_ifs with hr
    · subst hr; exact Function.update_self (r, jB) (some aB) c
    · exact Function.update_of_ne (fun h' ↦ hr (Prod.mk.inj h').1) (some aB) c
  rcases hvB_row with rfl | rfl
  · refine Or.inr ⟨?_, aB, haB_ne, ?_⟩
    · rw [hcolB]; split_ifs with h'
      · have := (flipRow_inj hf).mp h'; simp at this
      · exact hm2'
    · rw [hcolB]; simp
  · refine Or.inl ⟨?_, aB, haB_ne, ?_⟩
    · rw [hcolB]; split_ifs with h'
      · have := (flipRow_inj hf).mp h'; simp at this
      · exact hm0'
    · rw [hcolB]; simp

/-- Special-configuration preservation across any Case 2 move: every non-hit `sp ∈ specials`
either remains valid, becomes a dissolvable `.D` at `sp.col + 3 = vA.2`, upgrades
`.L/.LP ↦ .L2/.LP2` when `vA.2 = vB.2 - 1`, or is ready to dissolve when `vA.2 = vB.2 + 1`. -/
lemma special_preserve_of_case2 {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs docs₁ : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hB_ne : ¬ ColEmpty c vB.2) (hA_nd : ¬ IsDoctor docs vA)
    (hA_eq_nsc : vA.2 = vB.2 → ¬ IsSingleColBlock c vB.2)
    (hjA : vA.2 = vB.2 ∨ (ColEmpty c vA.2 ∧ ((vA.2 : ℤ) = (vB.2 : ℤ) + 1 ∨
      (vA.2 : ℤ) = (vB.2 : ℤ) - 1)))
    (hdocs_mono : ∀ q x, docs q = some x →
      ¬ IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) q →
      q.2 ≠ vB.2 → docs₁ q = some x)
    (hnd_D : ∀ sp ∈ specials, sp.kind = .D → ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
      ((v.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (v.2 : ℤ) = (sp.col : ℤ) + 2) → IsDoctor docs v)
    (hnd_L : ∀ sp ∈ specials, sp.kind.IsLambda → ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
      ((v.2 : ℤ) = (sp.col : ℤ) ∨ (v.2 : ℤ) = (sp.col : ℤ) - 2) → IsDoctor docs v)
    {sp : SpecialConfig} (hmem : sp ∈ specials) (hnoHit : ¬ sp.HitsCase1 c vB) :
    let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
    sp.Valid c₂ docs₁ ∨
    (sp.kind = .D ∧ (sp.col : ℤ) + 3 = (vA.2 : ℤ) ∧
      ((∃ v : Fin 4 × Fin n, sp.sickCoord = (v.1, (v.2 : ℤ)) ∧
          (IsSafeVertex c₂ v ∨ IsSoundVertex docs₁ v)) ∨
        DeltaDissolvable c₂ docs₁ sp)) ∨
    (sp.kind = .L ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧ (vA.2 : ℤ) = (vB.2 : ℤ) - 1 ∧
      ({ sp with kind := .L2 } : SpecialConfig).Valid c₂ docs₁) ∨
    (sp.kind = .LP ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧ (vA.2 : ℤ) = (vB.2 : ℤ) - 1 ∧
      ({ sp with kind := .LP2 } : SpecialConfig).Valid c₂ docs₁) ∨
    ((sp.kind = .L ∨ sp.kind = .LP) ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧
      (vA.2 : ℤ) = (vB.2 : ℤ) + 1) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨hc₂, hext, hagree⟩ := two_step_ext h.proper hB hA
  have hv := h.validSpecials hmem
  have hcol_neA : ∀ {k : ℤ}, ¬ ColEmpty c k → k ≠ (vB.2 : ℤ) → k ≠ (vA.2 : ℤ) := fun hne hkB hkA ↦
    hjA.elim (fun heq ↦ hkB (by rw [hkA, heq])) (fun ⟨hemp, _⟩ ↦ hne (hkA ▸ hemp))
  have hcA_some : colAt c₂ vA.1 (vA.2 : ℤ) = some aA := by
    rw [colAt_fin]; dsimp only [c₂]; simp
  have hA_ne₂ : ¬ ColEmpty c₂ (vA.2 : ℤ) := not_colEmpty_of_colAt_eq_some hcA_some
  cases hk : sp.kind
  · rw [SpecialConfig.valid_D_iff hk] at hv
    rw [SpecialConfig.hitsCase1_D_iff hk] at hnoHit; push Not at hnoHit
    obtain ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3, hd0, hd2⟩ := hv
    have h1A := hcol_neA (not_colEmpty_of_colAt_eq_some h11) hnoHit.1.symm
    have h2A := hcol_neA (not_colEmpty_of_colAt_eq_some h12) hnoHit.2.symm
    have h3B : (sp.col : ℤ) + 3 ≠ (vB.2 : ℤ) := fun heq ↦ hB_ne (heq ▸ he3)
    have hnd2 : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col + 2, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col + 2, by omega⟩) := fun r hnd h1 ↦
      hnd (hnd_D sp hmem hk _ h1 (Or.inr (by simp)))
    have h1eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.1.symm h1A
    have h2eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.2.symm h2A
    by_cases h3A : (sp.col : ℤ) + 3 = (vA.2 : ℤ)
    · refine Or.inr (Or.inl ⟨rfl, h3A, ?_⟩)
      let p : Fin 4 × Fin n := (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩)
      by_cases hdone : IsSafeVertex c₂ p ∨ IsSoundVertex docs₁ p
      · exact Or.inl ⟨p, by simp [SpecialConfig.sickCoord_of_D hk, p], hdone⟩
      · push Not at hdone
        have hnsound₀ : ¬ IsSoundVertex docs p := fun hs ↦ by
          obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
          have hne_p : p.2 ≠ vB.2 := fun heq ↦
            hnoHit.1 (by have := congrArg Fin.val heq; dsimp [p] at this; omega)
          have h1 := hdocs_mono p x hx hdone.1 hne_p
          exact hdone.2 (by simp [h1])
        have hnd31₀ := h.not_isDoctor_delta_r3 hmem hk (hb := hb) hnsound₀
        have hnd31 : ¬ IsDoctor docs₁ (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩) :=
          fun h1 ↦ hnd31₀ (hnd_D sp hmem hk _ h1 (Or.inl (by simp)))
        exact Or.inr ⟨hk, hb, a, b, hab, colAt_of_ext hext h0, colAt_of_ext hext h2,
          (h1eq _).trans h01, (h1eq _).trans h11, (h1eq _).trans h21, (h1eq _).trans h31,
          (h2eq _).trans h02, (h2eq _).trans h12, (h2eq _).trans h22, (h2eq _).trans h32,
          h3A ▸ hA_ne₂, hnd31, hnd2 _ hd2⟩
    · exact Or.inl ((SpecialConfig.valid_D_iff hk).mpr ⟨hb, a, b, hab,
        colAt_of_ext hext h0, colAt_of_ext hext h2,
        (h1eq _).trans h01, (h1eq _).trans h11, (h1eq _).trans h21, (h1eq _).trans h31,
        (h2eq _).trans h02, (h2eq _).trans h12, (h2eq _).trans h22, (h2eq _).trans h32,
        colEmpty_of_agree hagree h3B h3A he3, hnd2 _ hd0, hnd2 _ hd2⟩)
  · rw [SpecialConfig.valid_DP_iff hk] at hv
    rw [SpecialConfig.hitsCase1_DP_iff hk] at hnoHit; push Not at hnoHit
    obtain ⟨hb, a, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, h22, h32, h13, hd0, hd1⟩ := hv
    have hd_cases := case2_stepDir_eq_one_or_neg_one sp.isRight
    let jPrev : Fin n := ⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, by omega⟩
    let j0 : Fin n := ⟨sp.col, by rcases hd_cases with hd | hd <;> omega⟩
    let j1 : Fin n := ⟨((sp.col : ℤ) + stepDir sp.isRight).toNat, by
      rcases hd_cases with hd | hd <;> omega⟩
    have hjPrev_v : (jPrev : ℤ) = (sp.col : ℤ) - stepDir sp.isRight := Int.toNat_of_nonneg hb.1
    have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight :=
      Int.toNat_of_nonneg (by rcases hd_cases with hd | hd <;> omega)
    have h0A := hcol_neA (not_colEmpty_of_colAt_eq_some h0) hnoHit.2.1.symm
    have h1A := hcol_neA (not_colEmpty_of_colAt_eq_some h21) hnoHit.2.2.1.symm
    have h2A := hcol_neA (not_colEmpty_of_colAt_eq_some h02) hnoHit.2.2.2.symm
    have h0eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.2.1.symm h0A
    have h1eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.2.2.1.symm h1A
    have h2eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.2.2.2.symm h2A
    have hm1_neB : (flipRow sp.hflip 1, jPrev) ≠ vB := fun heq ↦
      hnoHit.1 (by rw [← heq]) (by rw [← heq]; exact hjPrev_v)
    have hm1_neA : (flipRow sp.hflip 1, jPrev) ≠ vA := fun heq ↦
      hA_nd (hd0.elim (fun hd ↦ ⟨_, _, _, hd, Or.inl heq.symm⟩)
        (fun hd ↦ ⟨_, _, _, hd, Or.inr heq.symm⟩))
    have hm1₂ : colAt c₂ (flipRow sp.hflip 1) ((sp.col : ℤ) - stepDir sp.isRight) = none := by
      rw [← hjPrev_v, colAt_fin] at hm1 ⊢
      dsimp only [c₂]; rw [Function.update_of_ne hm1_neA, Function.update_of_ne hm1_neB, hm1]
    have hns0 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j0) := by
      refine not_isSafe_mid_three_none (by dsimp [j0]; rcases hd_cases with hd | hd <;> omega)
        (by dsimp [j0]; rcases hd_cases with hd | hd <;> omega) ((h0eq _).trans h1)
        (Or.inr rfl) ((h0eq _).trans h2) ?_ ?_
      · rcases hd_cases with hd | hd
        · rwa [show (j0 : ℤ) - 1 = (sp.col : ℤ) - stepDir sp.isRight by dsimp [j0]; omega]
        · rw [show (j0 : ℤ) - 1 = (sp.col : ℤ) + stepDir sp.isRight by dsimp [j0]; omega]
          exact (h1eq _).trans h11
      · rcases hd_cases with hd | hd
        · rw [show (j0 : ℤ) + 1 = (sp.col : ℤ) + stepDir sp.isRight by dsimp [j0]; omega]
          exact (h1eq _).trans h11
        · rwa [show (j0 : ℤ) + 1 = (sp.col : ℤ) - stepDir sp.isRight by dsimp [j0]; omega]
    have hns1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j1) := by
      refine not_isSafe_mid_three_none (by rcases hd_cases with hd | hd <;> omega)
        (by rcases hd_cases with hd | hd <;> omega)
        (by rw [hj1_v]; exact (h1eq _).trans h11) (Or.inl rfl)
        (by rw [hj1_v]; exact (h1eq _).trans h01) ?_ ?_
      · rcases hd_cases with hd | hd
        · rw [show (j1 : ℤ) - 1 = (sp.col : ℤ) by omega]; exact (h0eq _).trans h1
        · rw [show (j1 : ℤ) - 1 = (sp.col : ℤ) + 2 * stepDir sp.isRight by omega]
          exact (h2eq _).trans h12
      · rcases hd_cases with hd | hd
        · rw [show (j1 : ℤ) + 1 = (sp.col : ℤ) + 2 * stepDir sp.isRight by omega]
          exact (h2eq _).trans h12
        · rw [show (j1 : ℤ) + 1 = (sp.col : ℤ) by omega]; exact (h0eq _).trans h1
    have h0_neB : j0 ≠ vB.2 := fun heq ↦ hnoHit.2.1 (by rw [← heq])
    have h1_neB : j1 ≠ vB.2 := fun heq ↦ hnoHit.2.2.1 (by rw [← heq, hj1_v])
    exact Or.inl ((SpecialConfig.valid_DP_iff hk).mpr ⟨hb, a, colAt_of_ext hext hm2, hm1₂,
      hsafe.mono hc₂ hext, (h0eq _).trans h0, (h0eq _).trans h3, (h0eq _).trans h1,
      (h0eq _).trans h2, (h1eq _).trans h01, (h1eq _).trans h11, (h1eq _).trans h21,
      (h1eq _).trans h31, (h2eq _).trans h02, (h2eq _).trans h12, (h2eq _).trans h22,
      (h2eq _).trans h32, colAt_of_ext hext h13,
      hd0.imp (fun hd ↦ hdocs_mono _ _ hd hns0 h0_neB) (fun hd ↦ hdocs_mono _ _ hd hns0 h0_neB),
      hd1.imp (fun hd ↦ hdocs_mono _ _ hd hns1 h1_neB) (fun hd ↦ hdocs_mono _ _ hd hns1 h1_neB)⟩)
  · rw [SpecialConfig.valid_DP2_iff hk] at hv
    rw [SpecialConfig.hitsCase1_DP2_iff hk] at hnoHit; push Not at hnoHit
    obtain ⟨hb, a, b, hab, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, hd0⟩ := hv
    have hd_cases := case2_stepDir_eq_one_or_neg_one sp.isRight
    let jPrev : Fin n := ⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, by omega⟩
    let j0 : Fin n := ⟨sp.col, by rcases hd_cases with hd | hd <;> omega⟩
    have hjPrev_v : (jPrev : ℤ) = (sp.col : ℤ) - stepDir sp.isRight := Int.toNat_of_nonneg hb.1
    have h0A := hcol_neA (not_colEmpty_of_colAt_eq_some h0) hnoHit.2.1.symm
    have h1A := hcol_neA (not_colEmpty_of_colAt_eq_some h21) hnoHit.2.2.symm
    have h0eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.2.1.symm h0A
    have h1eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.2.2.symm h1A
    have hm1_neB : (flipRow sp.hflip 1, jPrev) ≠ vB := fun heq ↦
      hnoHit.1 (by rw [← heq]) (by rw [← heq]; exact hjPrev_v)
    have hm1_neA : (flipRow sp.hflip 1, jPrev) ≠ vA := fun heq ↦
      hA_nd (hd0.elim (fun hd ↦ ⟨_, _, _, hd, Or.inl heq.symm⟩)
        (fun hd ↦ ⟨_, _, _, hd, Or.inr heq.symm⟩))
    have hm1₂ : colAt c₂ (flipRow sp.hflip 1) ((sp.col : ℤ) - stepDir sp.isRight) = none := by
      rw [← hjPrev_v, colAt_fin] at hm1 ⊢
      dsimp only [c₂]; rw [Function.update_of_ne hm1_neA, Function.update_of_ne hm1_neB, hm1]
    have hns0 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j0) := by
      refine not_isSafe_mid_three_none (by dsimp [j0]; rcases hd_cases with hd | hd <;> omega)
        (by dsimp [j0]; rcases hd_cases with hd | hd <;> omega) ((h0eq _).trans h1)
        (Or.inr rfl) ((h0eq _).trans h2) ?_ ?_
      · rcases hd_cases with hd | hd
        · rwa [show (j0 : ℤ) - 1 = (sp.col : ℤ) - stepDir sp.isRight by dsimp [j0]; omega]
        · rw [show (j0 : ℤ) - 1 = (sp.col : ℤ) + stepDir sp.isRight by dsimp [j0]; omega]
          exact (h1eq _).trans h11
      · rcases hd_cases with hd | hd
        · rw [show (j0 : ℤ) + 1 = (sp.col : ℤ) + stepDir sp.isRight by dsimp [j0]; omega]
          exact (h1eq _).trans h11
        · rwa [show (j0 : ℤ) + 1 = (sp.col : ℤ) - stepDir sp.isRight by dsimp [j0]; omega]
    have h0_neB : j0 ≠ vB.2 := fun heq ↦ hnoHit.2.1 (by rw [← heq])
    exact Or.inl ((SpecialConfig.valid_DP2_iff hk).mpr ⟨hb, a, b, hab, colAt_of_ext hext hm2, hm1₂,
      hsafe.mono hc₂ hext, (h0eq _).trans h0, (h0eq _).trans h3, (h0eq _).trans h1,
      (h0eq _).trans h2, (h1eq _).trans h01, (h1eq _).trans h11, (h1eq _).trans h21,
      (h1eq _).trans h31, colAt_of_ext hext h02, colAt_of_ext hext h12,
      hd0.imp (fun hd ↦ hdocs_mono _ _ hd hns0 h0_neB) (fun hd ↦ hdocs_mono _ _ hd hns0 h0_neB)⟩)
  · rw [SpecialConfig.valid_L_iff hk] at hv
    rw [SpecialConfig.hitsCase1_L_iff hk] at hnoHit; push Not at hnoHit
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, e, heb, hp1⟩ := hv
    have hnd_s : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col, by omega⟩) := fun r hnd h1' ↦
      hnd (hnd_L sp hmem (by simp [hk]) _ h1' (Or.inl rfl))
    have hnd_m2 : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col - 2, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col - 2, by omega⟩) := fun r hnd h1' ↦
      hnd (hnd_L sp hmem (by simp [hk]) _ h1' (Or.inr (by dsimp; omega)))
    have h0A := hcol_neA (not_colEmpty_of_colAt_eq_some h0) hnoHit.1.symm
    have h0eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.1.symm h0A
    by_cases hm2B : (sp.col : ℤ) - 2 = (vB.2 : ℤ)
    · have hsc : IsSingleColBlock c vB.2 := hnoHit.2.2 hm2B.symm
      have h2le : 2 ≤ vB.2.val := h.two_le_of_isLeftBorder hsc.1
      rcases hjA with hAeq | ⟨_, hAp | hAm⟩
      · exact False.elim (hA_eq_nsc hAeq hsc)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, hm2B, hAp⟩)))
      · refine Or.inr (Or.inr (Or.inl ⟨rfl, hm2B, hAm, ?_⟩))
        rw [SpecialConfig.valid_L2_iff rfl]
        have hm1A : (sp.col : ℤ) - 1 ≠ (vA.2 : ℤ) := by omega
        have hneA_B : vA.2 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
        exact ⟨⟨by dsimp; omega, hb.2⟩, a, b, hab, (h0eq _).trans h0, (h0eq _).trans h2,
          (h0eq _).trans h3, (h0eq _).trans h1, colEmpty_of_agree hagree hnoHit.2.1.symm hm1A hemp,
          colAt_of_ext hext hm1, colAt_of_ext hext hm3, hnd_s _ hd1, hnd_m2 _ hd0, hnd_m2 _ hd2,
          by rwa [show (sp.col : ℤ) - 3 = (vA.2 : ℤ) by omega],
          lambda_col2_upgrade hB hm2B hneA_B hm0 hm1 hm2 hm3, e, heb, colAt_of_ext hext hp1⟩
    · have hm1A : (sp.col : ℤ) - 1 ≠ (vA.2 : ℤ) := by
        rcases hjA with hAeq | ⟨_, hAp | hAm⟩
        · exact fun heq ↦ hnoHit.2.1 (by rw [← hAeq, ← heq])
        · omega
        · omega
      have hm2A := hcol_neA (not_colEmpty_of_colAt_eq_some hm1) hm2B
      have hm2eq := fun r ↦ colAt_eq_of_agree hagree r hm2B hm2A
      exact Or.inl ((SpecialConfig.valid_L_iff hk).mpr ⟨hb, a, b, hab, (h0eq _).trans h0,
        (h0eq _).trans h2, (h0eq _).trans h3, (h0eq _).trans h1,
        colEmpty_of_agree hagree hnoHit.2.1.symm hm1A hemp,
        colAt_of_ext hext hm1, colAt_of_ext hext hm3, hnd_s _ hd1, hnd_m2 _ hd0, hnd_m2 _ hd2,
        (hm2eq _).trans hm0, (hm2eq _).trans hm2, e, heb, colAt_of_ext hext hp1⟩)
  · rw [SpecialConfig.valid_L2_iff hk] at hv
    rw [SpecialConfig.hitsCase1_L2_iff hk] at hnoHit; push Not at hnoHit
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, e, heb, hp1⟩ := hv
    have hm2B : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun heq ↦ by
      have hsc := hnoHit.2.2 heq.symm
      exact hne3 (by rw [show (sp.col : ℤ) - 3 = (vB.2 : ℤ) - 1 by omega]; exact hsc.1.2.2)
    have h0A := hcol_neA (not_colEmpty_of_colAt_eq_some h0) hnoHit.1.symm
    have hm1A : (sp.col : ℤ) - 1 ≠ (vA.2 : ℤ) := by
      rcases hjA with hAeq | ⟨_, hAp | hAm⟩
      · exact fun heq ↦ hnoHit.2.1 (by rw [← hAeq, ← heq])
      · exact fun heq ↦ hm2B (by omega)
      · exact fun heq ↦ hnoHit.1 (by omega)
    have hm2A := hcol_neA (not_colEmpty_of_colAt_eq_some hm1) hm2B
    have h0eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.1.symm h0A
    have hm2eq := fun r ↦ colAt_eq_of_agree hagree r hm2B hm2A
    have hnd_s : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col, by omega⟩) := fun r hnd h1' ↦
      hnd (hnd_L sp hmem (by simp [hk]) _ h1' (Or.inl rfl))
    have hnd_m2 : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col - 2, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col - 2, by omega⟩) := fun r hnd h1' ↦
      hnd (hnd_L sp hmem (by simp [hk]) _ h1' (Or.inr (by dsimp; omega)))
    exact Or.inl ((SpecialConfig.valid_L2_iff hk).mpr ⟨hb, a, b, hab, (h0eq _).trans h0,
      (h0eq _).trans h2, (h0eq _).trans h3, (h0eq _).trans h1,
      colEmpty_of_agree hagree hnoHit.2.1.symm hm1A hemp,
      colAt_of_ext hext hm1, colAt_of_ext hext hm3, hnd_s _ hd1, hnd_m2 _ hd0, hnd_m2 _ hd2,
      case2_not_colEmpty_of_ext hext hne3,
      hcol2.imp (fun ⟨x0, e', hea, x2⟩ ↦ ⟨(hm2eq _).trans x0, e', hea, colAt_of_ext hext x2⟩)
        (fun ⟨x2, e', hea, x0⟩ ↦ ⟨(hm2eq _).trans x2, e', hea, colAt_of_ext hext x0⟩),
      e, heb, colAt_of_ext hext hp1⟩)
  · rw [SpecialConfig.valid_LP_iff hk] at hv
    rw [SpecialConfig.hitsCase1_LP_iff hk] at hnoHit; push Not at hnoHit
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := hv
    have hnd_s : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col, by omega⟩) := fun r hnd h1' ↦
      hnd (hnd_L sp hmem (by simp [hk]) _ h1' (Or.inl rfl))
    have hnd_m2 : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col - 2, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col - 2, by omega⟩) := fun r hnd h1' ↦
      hnd (hnd_L sp hmem (by simp [hk]) _ h1' (Or.inr (by dsimp; omega)))
    have h0A := hcol_neA (not_colEmpty_of_colAt_eq_some h0) hnoHit.2.1.symm
    have hp1A := hcol_neA (not_colEmpty_of_colAt_eq_some hp3) hnoHit.1.symm
    have h0eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.2.1.symm h0A
    have hp1eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.1.symm hp1A
    let j1 : Fin n := ⟨sp.col + 1, by omega⟩
    have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + 1 := by simp [j1]
    have hns_p1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j1) :=
      not_isSafe_mid_horiz_one (by dsimp [j1]; omega) (by dsimp [j1]; omega)
        (by rw [hj1_v]; exact (hp1eq _).trans hp1)
        (by rw [hj1_v]; exact (hp1eq _).trans hp0)
        (by rw [hj1_v]; exact (hp1eq _).trans hp2)
        (by rw [show (j1 : ℤ) - 1 = (sp.col : ℤ) by omega]; exact (h0eq _).trans h1)
    have hj1_neB : j1 ≠ vB.2 := fun heq ↦ hnoHit.1 (by rw [← heq, hj1_v])
    have hdocs1₂ := hdocs1.imp (fun hd ↦ hdocs_mono _ _ hd hns_p1 hj1_neB)
      (fun hd ↦ hdocs_mono _ _ hd hns_p1 hj1_neB)
    by_cases hm2B : (sp.col : ℤ) - 2 = (vB.2 : ℤ)
    · have hsc : IsSingleColBlock c vB.2 := hnoHit.2.2.2 hm2B.symm
      have h2le : 2 ≤ vB.2.val := h.two_le_of_isLeftBorder hsc.1
      rcases hjA with hAeq | ⟨_, hAp | hAm⟩
      · exact False.elim (hA_eq_nsc hAeq hsc)
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, hm2B, hAp⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hm2B, hAm, ?_⟩)))
        rw [SpecialConfig.valid_LP2_iff rfl]
        have hm1A : (sp.col : ℤ) - 1 ≠ (vA.2 : ℤ) := by omega
        have hneA_B : vA.2 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
        exact ⟨⟨by dsimp; omega, hb.2⟩, a, b, hab, (h0eq _).trans h0, (h0eq _).trans h2,
          (h0eq _).trans h3, (h0eq _).trans h1,
          colEmpty_of_agree hagree hnoHit.2.2.1.symm hm1A hemp,
          colAt_of_ext hext hm1, colAt_of_ext hext hm3, hnd_s _ hd1, hnd_m2 _ hd0, hnd_m2 _ hd2,
          by rwa [show (sp.col : ℤ) - 3 = (vA.2 : ℤ) by omega],
          lambda_col2_upgrade hB hm2B hneA_B hm0 hm1 hm2 hm3,
          (hp1eq _).trans hp0, (hp1eq _).trans hp1, (hp1eq _).trans hp2, (hp1eq _).trans hp3,
          hsafe.mono hc₂ hext, hdocs1₂⟩
    · have hm1A : (sp.col : ℤ) - 1 ≠ (vA.2 : ℤ) := by
        rcases hjA with hAeq | ⟨_, hAp | hAm⟩
        · exact fun heq ↦ hnoHit.2.2.1 (by rw [← hAeq, ← heq])
        · exact fun heq ↦ hm2B (by omega)
        · exact fun heq ↦ hnoHit.2.1 (by omega)
      have hm2A := hcol_neA (not_colEmpty_of_colAt_eq_some hm1) hm2B
      have hm2eq := fun r ↦ colAt_eq_of_agree hagree r hm2B hm2A
      exact Or.inl ((SpecialConfig.valid_LP_iff hk).mpr ⟨hb, a, b, hab, (h0eq _).trans h0,
        (h0eq _).trans h2, (h0eq _).trans h3, (h0eq _).trans h1,
        colEmpty_of_agree hagree hnoHit.2.2.1.symm hm1A hemp,
        colAt_of_ext hext hm1, colAt_of_ext hext hm3, hnd_s _ hd1, hnd_m2 _ hd0, hnd_m2 _ hd2,
        (hm2eq _).trans hm0, (hm2eq _).trans hm2,
        (hp1eq _).trans hp0, (hp1eq _).trans hp1, (hp1eq _).trans hp2, (hp1eq _).trans hp3,
        hsafe.mono hc₂ hext, hdocs1₂⟩)
  · rw [SpecialConfig.valid_LP2_iff hk] at hv
    rw [SpecialConfig.hitsCase1_LP2_iff hk] at hnoHit; push Not at hnoHit
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := hv
    have hm2B : (sp.col : ℤ) - 2 ≠ (vB.2 : ℤ) := fun heq ↦ by
      have hsc := hnoHit.2.2.2 heq.symm
      exact hne3 (by rw [show (sp.col : ℤ) - 3 = (vB.2 : ℤ) - 1 by omega]; exact hsc.1.2.2)
    have h0A := hcol_neA (not_colEmpty_of_colAt_eq_some h0) hnoHit.2.1.symm
    have hp1A := hcol_neA (not_colEmpty_of_colAt_eq_some hp3) hnoHit.1.symm
    have hm1A : (sp.col : ℤ) - 1 ≠ (vA.2 : ℤ) := by
      rcases hjA with hAeq | ⟨_, hAp | hAm⟩
      · exact fun heq ↦ hnoHit.2.2.1 (by rw [← hAeq, ← heq])
      · exact fun heq ↦ hm2B (by omega)
      · exact fun heq ↦ hnoHit.2.1 (by omega)
    have hm2A := hcol_neA (not_colEmpty_of_colAt_eq_some hm1) hm2B
    have h0eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.2.1.symm h0A
    have hp1eq := fun r ↦ colAt_eq_of_agree hagree r hnoHit.1.symm hp1A
    have hm2eq := fun r ↦ colAt_eq_of_agree hagree r hm2B hm2A
    have hnd_s : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col, by omega⟩) := fun r hnd h1' ↦
      hnd (hnd_L sp hmem (by simp [hk]) _ h1' (Or.inl rfl))
    have hnd_m2 : ∀ r, ¬ IsDoctor docs (r, ⟨sp.col - 2, by omega⟩) →
        ¬ IsDoctor docs₁ (r, ⟨sp.col - 2, by omega⟩) := fun r hnd h1' ↦
      hnd (hnd_L sp hmem (by simp [hk]) _ h1' (Or.inr (by dsimp; omega)))
    let j1 : Fin n := ⟨sp.col + 1, by omega⟩
    have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + 1 := by simp [j1]
    have hns_p1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j1) :=
      not_isSafe_mid_horiz_one (by dsimp [j1]; omega) (by dsimp [j1]; omega)
        (by rw [hj1_v]; exact (hp1eq _).trans hp1)
        (by rw [hj1_v]; exact (hp1eq _).trans hp0)
        (by rw [hj1_v]; exact (hp1eq _).trans hp2)
        (by rw [show (j1 : ℤ) - 1 = (sp.col : ℤ) by omega]; exact (h0eq _).trans h1)
    have hj1_neB : j1 ≠ vB.2 := fun heq ↦ hnoHit.1 (by rw [← heq, hj1_v])
    exact Or.inl ((SpecialConfig.valid_LP2_iff hk).mpr ⟨hb, a, b, hab, (h0eq _).trans h0,
      (h0eq _).trans h2, (h0eq _).trans h3, (h0eq _).trans h1,
      colEmpty_of_agree hagree hnoHit.2.2.1.symm hm1A hemp,
      colAt_of_ext hext hm1, colAt_of_ext hext hm3, hnd_s _ hd1, hnd_m2 _ hd0, hnd_m2 _ hd2,
      case2_not_colEmpty_of_ext hext hne3,
      hcol2.imp (fun ⟨x0, e', hea, x2⟩ ↦ ⟨(hm2eq _).trans x0, e', hea, colAt_of_ext hext x2⟩)
        (fun ⟨x2, e', hea, x0⟩ ↦ ⟨(hm2eq _).trans x2, e', hea, colAt_of_ext hext x0⟩),
      (hp1eq _).trans hp0, (hp1eq _).trans hp1, (hp1eq _).trans hp2, (hp1eq _).trans hp3,
      hsafe.mono hc₂ hext,
      hdocs1.imp (fun hd ↦ hdocs_mono _ _ hd hns_p1 hj1_neB)
        (fun hd ↦ hdocs_mono _ _ hd hns_p1 hj1_neB)⟩)

end Preservation

/-! ### 3. Master Case 2 Transition Theorems -/

section MasterTransitions

/-- Non-$\Lambda$ clauses of Property (5) for a left border column `k`. -/
abbrev LeftBorderProp5Core {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (k : Fin n) : Prop :=
  IsBetaBorder c k false ∨ IsGammaBorder c docs k false ∨
    IsDeltaBorder c k false ∨ IsPiBorder c k false ∨
    (∃ (hf : Bool) (a : Fin 4),
      colAt c (flipRow hf 0) k = some a ∧ colAt c (flipRow hf 2) k = some a ∧
      colAt c (flipRow hf 1) k = none ∧ colAt c (flipRow hf 3) k = none ∧
      ¬ IsDoctor docs (flipRow hf 1, k) ∧ ¬ IsDoctor docs (flipRow hf 3, k))

private lemma leftBorderProp5Core_of_docs_interior {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs₁ docs₂ : DoctorMap n} {k : Fin n}
    (hemp : ColEmpty c ((k : ℤ) - 1))
    (hmono : ∀ v x, docs₁ v = some x → docs₂ v = some x)
    (hint : ∀ v, IsDoctor docs₂ v → IsDoctor docs₁ v ∨
      (¬ ColEmpty c ((v.2 : ℤ) - 1) ∧ ¬ ColEmpty c ((v.2 : ℤ) + 1)))
    (h : LeftBorderProp5Core c docs₁ k) : LeftBorderProp5Core c docs₂ k := by
  have hnd : ∀ r, ¬ IsDoctor docs₁ (r, k) → ¬ IsDoctor docs₂ (r, k) := fun r h1 h2 ↦
    (hint (r, k) h2).elim h1 fun ⟨hl, _⟩ ↦ hl hemp
  rcases h with hβ | ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hs, hd⟩ | hδ | hπ |
    ⟨hf, a, h0, h2, h1, h3, hd1, hd3⟩
  · exact Or.inl hβ
  · exact Or.inr (Or.inl ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hs,
      hd.imp (hmono _ _) (hmono _ _)⟩)
  · exact Or.inr (Or.inr (Or.inl hδ))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hπ)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, h0, h2, h1, h3, hnd _ hd1, hnd _ hd3⟩)))

private lemma leftBorderProp5Core_to_prop5 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} {k : Fin n}
    (h : LeftBorderProp5Core c docs k) :
    IsBetaBorder c k false ∨ IsGammaBorder c docs k false ∨
      IsDeltaBorder c k false ∨ IsPiBorder c k false ∨
      (∃ sp ∈ specials, sp.kind.IsLambda ∧ sp.col = k.val) ∨
      (∃ (hf : Bool) (a : Fin 4),
        colAt c (flipRow hf 0) k = some a ∧ colAt c (flipRow hf 2) k = some a ∧
        colAt c (flipRow hf 1) k = none ∧ colAt c (flipRow hf 3) k = none ∧
        ¬ IsDoctor docs (flipRow hf 1, k) ∧ ¬ IsDoctor docs (flipRow hf 3, k)) := by
  rcases h with hβ | hγ | hδ | hπ | hα
  · exact Or.inl hβ
  · exact Or.inr (Or.inl hγ)
  · exact Or.inr (Or.inr (Or.inl hδ))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hπ)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hα))))

/-- Master transition theorem for standard Case 2 moves where Alice plays in `vB.2` or
`vB.2 + stepDir isRight`: upgrades any adjacent `.L/.LP` at `vB.2 + 2` to `.L2/.LP2`,
automatically dissolves any `.D` at `vA.2 - 3` via `exists_dissolve_deltas`, and restores
`AliceRestores`. -/
theorem case2_step_std {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hA_nd : ¬ IsDoctor docs vA)
    (hj : IsBorderInDir c vB.2 isRight)
    (hA_eq_nsc : vA.2 = vB.2 → ¬ IsSingleColBlock c vB.2)
    (hjA : vA.2 = vB.2 ∨ (ColEmpty c vA.2 ∧ (vA.2 : ℤ) = (vB.2 : ℤ) + stepDir isRight))
    (docs₁ : DoctorMap n)
    (hvd₁ : ValidDoctorMap (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁)
    (hsound_in₁ : ∀ v, IsSoundVertex docs₁ v →
      InBlock (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2)
    (hdocs_mono : ∀ q x, docs q = some x →
      ¬ IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) q →
      q.2 ≠ vB.2 → docs₁ q = some x)
    (hnew_doc : ∀ v, IsDoctor docs₁ v → IsDoctor docs v ∨
      ((¬ IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2 ∧
        ¬ IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2) ∧
       (∀ sp ∈ specials, sp.kind = .D →
         (v.2 : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (v.2 : ℤ) ≠ (sp.col : ℤ) + 2) ∧
       (∀ sp ∈ specials, sp.kind.IsLambda →
         (v.2 : ℤ) ≠ (sp.col : ℤ) ∧ (v.2 : ℤ) ≠ (sp.col : ℤ) - 2)))
    (hblock_j : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2) ∨
      IsSoundVertex docs₁ (r, vB.2))
    (hblock_jA : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2) ∨
      IsSoundVertex docs₁ (r, vA.2))
    (hborder_jR :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vB.2 true)
    (hborder_jL :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vB.2 false ∧
      LeftBorderProp5Core (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vB.2)
    (hborder_jAR :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vA.2 true)
    (hborder_jAL :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vA.2 false ∧
      LeftBorderProp5Core (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vA.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨hc₂, hext, hagree⟩ := two_step_ext h.proper hB hA
  have hjA' : vA.2 = vB.2 ∨ (ColEmpty c vA.2 ∧ ((vA.2 : ℤ) = (vB.2 : ℤ) + 1 ∨
      (vA.2 : ℤ) = (vB.2 : ℤ) - 1)) :=
    hjA.imp id fun ⟨hemp, hst⟩ ↦ ⟨hemp, by
      rcases case2_stepDir_eq_one_or_neg_one isRight with hd | hd <;> [left; right] <;> omega⟩
  have hnd_D : ∀ sp ∈ specials, sp.kind = .D → ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
      ((v.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (v.2 : ℤ) = (sp.col : ℤ) + 2) → IsDoctor docs v :=
    fun sp hm hk v hv hcol ↦ (hnew_doc v hv).elim id fun ⟨_, hD, _⟩ ↦
      hcol.elim (fun h1 ↦ False.elim ((hD sp hm hk).1 h1))
        (fun h2 ↦ False.elim ((hD sp hm hk).2 h2))
  have hnd_L : ∀ sp ∈ specials, sp.kind.IsLambda → ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
      ((v.2 : ℤ) = (sp.col : ℤ) ∨ (v.2 : ℤ) = (sp.col : ℤ) - 2) → IsDoctor docs v :=
    fun sp hm hl v hv hcol ↦ (hnew_doc v hv).elim id fun ⟨_, _, hL⟩ ↦
      hcol.elim (fun h1 ↦ False.elim ((hL sp hm hl).1 h1))
        (fun h2 ↦ False.elim ((hL sp hm hl).2 h2))
  have hnot_p1 : ∀ sp ∈ specials, (sp.kind = .L ∨ sp.kind = .LP) →
      (sp.col : ℤ) - 2 = (vB.2 : ℤ) → (vA.2 : ℤ) ≠ (vB.2 : ℤ) + 1 := by
    intro sp hm hk hm2 hAp
    have hsc : IsSingleColBlock c vB.2 := by
      have hnh := hnoSpec sp hm
      rcases hk with hL | hLP
      · rw [SpecialConfig.hitsCase1_L_iff hL] at hnh; push Not at hnh; exact hnh.2.2 hm2.symm
      · rw [SpecialConfig.hitsCase1_LP_iff hLP] at hnh; push Not at hnh; exact hnh.2.2.2 hm2.symm
    cases isRight
    · rcases hjA with hAeq | ⟨_, hst⟩
      · have := congrArg Fin.val hAeq; omega
      · rw [stepDir_false] at hst; omega
    · exact hj.2.2.2 ⟨hsc.1.2.1, hsc.1.2.2⟩
  let stepKeep (sp : SpecialConfig) : Option SpecialConfig :=
    if sp.kind = .L ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧ (vA.2 : ℤ) = (vB.2 : ℤ) - 1 then
      some { sp with kind := .L2 }
    else if sp.kind = .LP ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧ (vA.2 : ℤ) = (vB.2 : ℤ) - 1 then
      some { sp with kind := .LP2 }
    else if sp.kind = .D ∧ (sp.col : ℤ) + 3 = (vA.2 : ℤ) then none
    else some sp
  let S_keep : List SpecialConfig := specials.filterMap stepKeep
  let S_dis : List SpecialConfig :=
    specials.filter fun sp ↦ decide (sp.kind = .D ∧ (sp.col : ℤ) + 3 = (vA.2 : ℤ) ∧
      DeltaDissolvable c₂ docs₁ sp)
  have hkeep_valid : ∀ sp' ∈ S_keep, sp'.Valid c₂ docs₁ := by
    intro sp' hm'
    obtain ⟨sp, hm, hst⟩ := List.mem_filterMap.mp hm'
    have hpr := special_preserve_of_case2 h hB hA hj.not_colEmpty hA_nd hA_eq_nsc hjA'
      hdocs_mono hnd_D hnd_L hm (hnoSpec sp hm)
    dsimp only [stepKeep] at hst
    split_ifs at hst with h1 h2 h3
    · simp only [Option.some.injEq] at hst; subst hst
      rcases hpr with hv | ⟨hk, _⟩ | ⟨_, _, _, hv⟩ | ⟨hk, _⟩ | ⟨_, _, hAp⟩
      · exfalso; rw [SpecialConfig.valid_L_iff h1.1] at hv
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hm0, hm2, _⟩ := hv
        have hvB_eq : c₂ vB = some aB := by
          dsimp only [c₂]; rw [Function.update_of_ne (fun heq ↦ by
            have := congrArg (fun x : Fin 4 × Fin n ↦ x.2.val) heq; omega), Function.update_self]
        have h10 := (SpecialConfig.valid_L_iff h1.1).mp (h.validSpecials hm)
        obtain ⟨_, a', _, _, _, _, _, _, _, hm1', hm3', _⟩ := h10
        have h0' : c₂ (flipRow sp.hflip 0, vB.2) = none := by rwa [← colAt_fin c₂, ← h1.2.1]
        have h2' : c₂ (flipRow sp.hflip 2, vB.2) = none := by rwa [← colAt_fin c₂, ← h1.2.1]
        have h1' : c (flipRow sp.hflip 1, vB.2) = some a' := by rwa [← colAt_fin c, ← h1.2.1]
        have h3' : c (flipRow sp.hflip 3, vB.2) = some a' := by rwa [← colAt_fin c, ← h1.2.1]
        have hB0 : c vB = none := hB.1
        rcases vB with ⟨rB, jB⟩; dsimp only at hvB_eq h0' h2' h1' h3' hB0
        have hkr : rB = flipRow sp.hflip 0 ∨ rB = flipRow sp.hflip 1 ∨
            rB = flipRow sp.hflip 2 ∨ rB = flipRow sp.hflip 3 := by
          rw [← flipRow_flipRow sp.hflip rB]; generalize flipRow sp.hflip rB = q
          fin_cases q <;> simp
        rcases hkr with rfl | rfl | rfl | rfl
        · rw [h0'] at hvB_eq; cases hvB_eq
        · rw [h1'] at hB0; cases hB0
        · rw [h2'] at hvB_eq; cases hvB_eq
        · rw [h3'] at hB0; cases hB0
      · rw [h1.1] at hk; cases hk
      · exact hv
      · rw [h1.1] at hk; cases hk
      · omega
    · simp only [Option.some.injEq] at hst; subst hst
      rcases hpr with hv | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨_, _, _, hv⟩ | ⟨_, _, hAp⟩
      · exfalso; rw [SpecialConfig.valid_LP_iff h2.1] at hv
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hm0, hm2, _⟩ := hv
        have hvB_eq : c₂ vB = some aB := by
          dsimp only [c₂]; rw [Function.update_of_ne (fun heq ↦ by
            have := congrArg (fun x : Fin 4 × Fin n ↦ x.2.val) heq; omega), Function.update_self]
        have h10 := (SpecialConfig.valid_LP_iff h2.1).mp (h.validSpecials hm)
        obtain ⟨_, a', _, _, _, _, _, _, _, hm1', hm3', _⟩ := h10
        have h0' : c₂ (flipRow sp.hflip 0, vB.2) = none := by rwa [← colAt_fin c₂, ← h2.2.1]
        have h2' : c₂ (flipRow sp.hflip 2, vB.2) = none := by rwa [← colAt_fin c₂, ← h2.2.1]
        have h1' : c (flipRow sp.hflip 1, vB.2) = some a' := by rwa [← colAt_fin c, ← h2.2.1]
        have h3' : c (flipRow sp.hflip 3, vB.2) = some a' := by rwa [← colAt_fin c, ← h2.2.1]
        have hB0 : c vB = none := hB.1
        rcases vB with ⟨rB, jB⟩; dsimp only at hvB_eq h0' h2' h1' h3' hB0
        have hkr : rB = flipRow sp.hflip 0 ∨ rB = flipRow sp.hflip 1 ∨
            rB = flipRow sp.hflip 2 ∨ rB = flipRow sp.hflip 3 := by
          rw [← flipRow_flipRow sp.hflip rB]; generalize flipRow sp.hflip rB = q
          fin_cases q <;> simp
        rcases hkr with rfl | rfl | rfl | rfl
        · rw [h0'] at hvB_eq; cases hvB_eq
        · rw [h1'] at hB0; cases hB0
        · rw [h2'] at hvB_eq; cases hvB_eq
        · rw [h3'] at hB0; cases hB0
      · rw [h2.1] at hk; cases hk
      · rw [h2.1] at hk; cases hk
      · exact hv
      · omega
    · simp only [Option.some.injEq] at hst; subst hst
      rcases hpr with hv | ⟨hk, h3A, _⟩ | ⟨hk, hm2, hAm, _⟩ | ⟨hk, hm2, hAm, _⟩ | ⟨hk, hm2, hAp⟩
      · exact hv
      · exact False.elim (h3 ⟨hk, h3A⟩)
      · exact False.elim (h1 ⟨hk, hm2, hAm⟩)
      · exact False.elim (h2 ⟨hk, hm2, hAm⟩)
      · exact False.elim (hnot_p1 sp hm hk hm2 hAp)
  have hdis_ok : ∀ sp ∈ S_dis, sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp := fun sp hm ↦ by
    have hf := (List.mem_filter.mp hm).2
    exact Or.inr (of_decide_eq_true hf).2.2
  obtain ⟨docs₂, S_rem, hvd₂, hval_rem, hsub_rem, hmono₂, hsick_dis, hsound₂, hint₂⟩ :=
    exists_dissolve_deltas hvd₁ S_dis hdis_ok
  refine ⟨vA, aA, docs₂, S_keep ++ S_rem, hA, hc₂, hvd₂, ?_, ?_, ?_, ?_, ?_, ?_,
    fun hn ↦ hext _ _ (h.anchor hn)⟩
  · intro v hv
    rcases hsound₂ v hv with hv1 | ⟨sp, hm, hdis, hsc⟩
    · exact hsound_in₁ v hv1
    · obtain ⟨hk, _, _, b, _, _, _, _, h11, _⟩ := hdis
      rw [SpecialConfig.sickCoord_of_D hk] at hsc
      have hv2 : (v.2 : ℤ) = (sp.col : ℤ) + 1 := (Prod.mk.inj hsc).2.symm
      exact Or.inl (by rw [hv2]; exact not_colEmpty_of_colAt_eq_some h11)
  · intro sp hm; rcases List.mem_append.mp hm with hmk | hmr
    · exact (hkeep_valid sp hmk).of_docs_interior hmono₂ hint₂
    · exact hval_rem sp hmr
  · intro r k hbk
    have lift_ss : ∀ v, (IsSafeVertex c₂ v ∨ IsSoundVertex docs₁ v) →
        IsSafeVertex c₂ v ∨ IsSoundVertex docs₂ v ∨ IsSickVertex (S_keep ++ S_rem) v :=
      fun v hv ↦ hv.imp id fun hs ↦ Or.inl (by
        obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs; simp [hmono₂ v x hx])
    by_cases hkB : k = vB.2
    · subst hkB; exact lift_ss _ (hblock_j r)
    · by_cases hkA : k = vA.2
      · subst hkA; exact lift_ss _ (hblock_jA r)
      · by_cases hbk₀ : InBlock c k
        · rcases h.block_status r hbk₀ with hsafe | hsound | ⟨sp, hmem, hsc⟩
          · exact Or.inl (hsafe.mono hc₂ hext)
          · by_cases hs : IsSafeVertex c₂ (r, k)
            · exact Or.inl hs
            · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsound
              exact Or.inr (Or.inl (by simp [hmono₂ _ _ (hdocs_mono _ _ hx hs hkB)]))
          · have hpr := special_preserve_of_case2 h hB hA hj.not_colEmpty hA_nd hA_eq_nsc hjA'
              hdocs_mono hnd_D hnd_L hmem (hnoSpec sp hmem)
            have hstep_sick : ∀ (sp' : SpecialConfig), stepKeep sp = some sp' →
                sp'.sickCoord = sp.sickCoord → IsSickVertex (S_keep ++ S_rem) (r, k) :=
              fun sp' hsk hsc' ↦ ⟨sp', List.mem_append_left S_rem
                (List.mem_filterMap.mpr ⟨sp, hmem, hsk⟩), hsc'.trans hsc⟩
            by_cases h1 : sp.kind = .L ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧
                (vA.2 : ℤ) = (vB.2 : ℤ) - 1
            · exact Or.inr (Or.inr (hstep_sick { sp with kind := .L2 }
                (by dsimp only [stepKeep]; split_ifs; rfl)
                (by rw [SpecialConfig.sickCoord_of_L2 rfl, SpecialConfig.sickCoord_of_L h1.1])))
            · by_cases h2 : sp.kind = .LP ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧
                  (vA.2 : ℤ) = (vB.2 : ℤ) - 1
              · exact Or.inr (Or.inr (hstep_sick { sp with kind := .LP2 }
                  (by dsimp only [stepKeep]; split_ifs; rfl)
                  (by rw [SpecialConfig.sickCoord_of_LP2 rfl,
                    SpecialConfig.sickCoord_of_LP h2.1])))
              · by_cases h3 : sp.kind = .D ∧ (sp.col : ℤ) + 3 = (vA.2 : ℤ)
                · rcases hpr with hv | ⟨_, _, ⟨v, hscv, hss⟩ | hdis⟩ | ⟨hk, _⟩ | ⟨hk, _⟩ | ⟨hk, _⟩
                  · exfalso; rw [SpecialConfig.valid_D_iff h3.1] at hv
                    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he3, _⟩ := hv
                    have hcA := he3 vA.1; rw [h3.2, colAt_fin] at hcA
                    simp only [Function.update_self] at hcA; cases hcA
                  · have hveq : v = (r, k) := by
                      rw [hsc] at hscv; exact Prod.ext (Prod.mk.inj hscv).1.symm
                        (Fin.ext (by have := (Prod.mk.inj hscv).2; omega))
                    exact lift_ss (r, k) (hveq ▸ hss)
                  · have hmem_dis : sp ∈ S_dis := List.mem_filter.mpr
                      ⟨hmem, decide_eq_true ⟨h3.1, h3.2, hdis⟩⟩
                    exact (hsick_dis (r, k) ⟨sp, hmem_dis, hsc⟩).imp id fun h' ↦
                      h'.imp id fun ⟨q, hq, hqs⟩ ↦ ⟨q, List.mem_append_right S_keep hq, hqs⟩
                  · rw [h3.1] at hk; cases hk
                  · rw [h3.1] at hk; cases hk
                  · rcases hk with hk | hk <;> rw [h3.1] at hk <;> cases hk
                · exact Or.inr (Or.inr (hstep_sick sp
                    (by dsimp only [stepKeep]; split_ifs; rfl) rfl))
        · have hk_emp : ColEmpty c k := by by_contra hne; exact hbk₀ (Or.inl hne)
          have hk_emp₂ : ColEmpty c₂ k := fun r' ↦ by
            rw [colAt_fin]; dsimp only [c₂]
            rw [hagree r' k hkB hkA, ← colAt_fin c]; exact hk_emp r'
          rcases hbk with hne | ⟨hlast, _, _⟩
          · exact False.elim (hne hk_emp₂)
          · exact Or.inl (isSafeVertex_of_col_border c₂ (Or.inr hlast))
  · intro k hrb
    refine HasValidBorderConfig.of_docs_interior (by simpa [stepDir_true] using hrb.2.2.1)
      hmono₂ hint₂ ?_
    by_cases hkB : k = vB.2
    · exact hkB ▸ hborder_jR (hkB ▸ hrb)
    · by_cases hkA : k = vA.2
      · exact hkA ▸ hborder_jAR (hkA ▸ hrb)
      · have hbc₀ : HasValidBorderConfig c docs k true :=
          (isRightBorder_of_ext_ne hext hagree hkB hkA hrb).elim h.rightBorder_valid
            (fun hsc ↦ Or.inl (h.isSingleColBlock_isAlphaBorder hsc))
        exact hasValidBorderConfig_of_case2_step h.proper hB hA hnoDoc hA_nd hkB hkA
          ((isBorderInDir_true c₂ k).mpr hrb)
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB)
          (fun r hr ↦ (hnew_doc (r, k) hr).elim id fun ⟨⟨_, hnr⟩, _⟩ ↦ False.elim (hnr hrb)) hbc₀
  · intro k hlb
    refine HasValidBorderConfig.of_docs_interior
      (by simpa [stepDir_false, sub_eq_add_neg] using hlb.2.2) hmono₂ hint₂ ?_
    by_cases hkB : k = vB.2
    · exact hkB ▸ (hborder_jL (hkB ▸ hlb)).1
    · by_cases hkA : k = vA.2
      · exact hkA ▸ (hborder_jAL (hkA ▸ hlb)).1
      · exact hasValidBorderConfig_of_case2_step h.proper hB hA hnoDoc hA_nd hkB hkA
          ((isBorderInDir_false c₂ k).mpr hlb)
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB)
          (fun r hr ↦ (hnew_doc (r, k) hr).elim id fun ⟨⟨hnl, _⟩, _⟩ ↦ False.elim (hnl hlb))
          (h.leftBorder_valid (isLeftBorder_of_ext_ne hext hagree hkB hkA hlb))
  · intro k hlb
    by_cases hkB : k = vB.2
    · exact leftBorderProp5Core_to_prop5 (leftBorderProp5Core_of_docs_interior hlb.2.2 hmono₂ hint₂
        (hkB ▸ (hborder_jL (hkB ▸ hlb)).2))
    · by_cases hkA : k = vA.2
      · exact leftBorderProp5Core_to_prop5
          (leftBorderProp5Core_of_docs_interior hlb.2.2 hmono₂ hint₂
            (hkA ▸ (hborder_jAL (hkA ▸ hlb)).2))
      · have hlam_k : ∀ sp ∈ specials, sp.kind.IsLambda → sp.col = k.val →
            ∃ sp' ∈ S_keep ++ S_rem, sp'.kind.IsLambda ∧ sp'.col = k.val := by
          intro sp hm hl hcol
          by_cases h1 : sp.kind = .L ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧
              (vA.2 : ℤ) = (vB.2 : ℤ) - 1
          · exact ⟨{ sp with kind := .L2 }, List.mem_append_left S_rem
              (List.mem_filterMap.mpr ⟨sp, hm, by dsimp only [stepKeep]; split_ifs; rfl⟩),
              SpecialKind.isLambda_L2, hcol⟩
          · by_cases h2 : sp.kind = .LP ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ) ∧
                (vA.2 : ℤ) = (vB.2 : ℤ) - 1
            · exact ⟨{ sp with kind := .LP2 }, List.mem_append_left S_rem
                (List.mem_filterMap.mpr ⟨sp, hm, by dsimp only [stepKeep]; split_ifs; rfl⟩),
                SpecialKind.isLambda_LP2, hcol⟩
            · have h3 : ¬ (sp.kind = .D ∧ (sp.col : ℤ) + 3 = (vA.2 : ℤ)) :=
                fun ⟨hk, _⟩ ↦ by rw [hk] at hl; exact SpecialKind.isLambda_D hl
              exact ⟨sp, List.mem_append_left S_rem
                (List.mem_filterMap.mpr ⟨sp, hm, by dsimp only [stepKeep]; split_ifs; rfl⟩),
                hl, hcol⟩
        have hp5 := leftBorder_prop5_of_case2_step h hB hA hnoDoc hA_nd hkB hkA hlb
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB)
          (fun r hr ↦ (hnew_doc (r, k) hr).elim id fun ⟨⟨hnl, _⟩, _⟩ ↦ False.elim (hnl hlb))
          hlam_k
        rcases hp5 with hβ | hγ | hδ | hπ | hlam | hα
        · exact Or.inl hβ
        · exact leftBorderProp5Core_to_prop5 (leftBorderProp5Core_of_docs_interior hlb.2.2 hmono₂
            hint₂ (Or.inr (Or.inl hγ)))
        · exact Or.inr (Or.inr (Or.inl hδ))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hπ)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hlam))))
        · exact leftBorderProp5Core_to_prop5 (leftBorderProp5Core_of_docs_interior hlb.2.2 hmono₂
            hint₂ (Or.inr (Or.inr (Or.inr (Or.inr hα)))))

/-- Master transition theorem for single-column-block rightward moves (Cases $2\alpha' 3$–$6$):
Bob plays in single-column block `vB.2`, Alice plays in empty column `vA.2 = vB.2 + 1`, any
existing `.L/.LP` at `vB.2 + 2` dissolves, and `newSpecs` (e.g. `.L`/`.LP` and optional `.D`) are
added. -/
theorem case2_step_single_right {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hA_nd : ¬ IsDoctor docs vA)
    (hsc : IsSingleColBlock c vB.2)
    (hjA_emp : ColEmpty c vA.2) (hjA_eq : (vA.2 : ℤ) = (vB.2 : ℤ) + 1)
    (docs₁ : DoctorMap n) (newSpecs : List SpecialConfig)
    (hvd₁ : ValidDoctorMap (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁)
    (hsound_in₁ : ∀ v, IsSoundVertex docs₁ v →
      InBlock (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2)
    (hnew_specs : ∀ sp ∈ newSpecs,
      sp.Valid (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁)
    (hdocs_mono : ∀ q x, docs q = some x →
      ¬ IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) q →
      q.2 ≠ vB.2 → docs₁ q = some x)
    (hnew_doc : ∀ v, IsDoctor docs₁ v → IsDoctor docs v ∨
      ((¬ IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2 ∧
        ¬ IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2) ∧
       (∀ sp ∈ specials, sp.kind = .D →
         (v.2 : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (v.2 : ℤ) ≠ (sp.col : ℤ) + 2) ∧
       (∀ sp ∈ specials, sp.kind.IsLambda →
         (v.2 : ℤ) ≠ (sp.col : ℤ) ∧ (v.2 : ℤ) ≠ (sp.col : ℤ) - 2)))
    (hblock_j : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vB.2) ∨
      IsSoundVertex docs₁ (r, vB.2))
    (hblock_jA : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2) ∨
      IsSoundVertex docs₁ (r, vA.2) ∨ IsSickVertex newSpecs (r, vA.2))
    (hborder_jR :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vB.2 true)
    (hborder_jL :
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vB.2 false ∧
      ∃ sp ∈ newSpecs, sp.kind.IsLambda ∧ sp.col = vB.2.val)
    (hborder_jAR :
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2 →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ vA.2 true)
    (hborder_jAL :
      ¬ IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  classical
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨hc₂, hext, hagree⟩ := two_step_ext h.proper hB hA
  have hne_AB : vA.2 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hnd_D : ∀ sp ∈ specials, sp.kind = .D → ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
      ((v.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (v.2 : ℤ) = (sp.col : ℤ) + 2) → IsDoctor docs v :=
    fun sp hm hk v hv hcol ↦ (hnew_doc v hv).elim id fun ⟨_, hD, _⟩ ↦
      hcol.elim (fun h1 ↦ False.elim ((hD sp hm hk).1 h1))
        (fun h2 ↦ False.elim ((hD sp hm hk).2 h2))
  have hnd_L : ∀ sp ∈ specials, sp.kind.IsLambda → ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v →
      ((v.2 : ℤ) = (sp.col : ℤ) ∨ (v.2 : ℤ) = (sp.col : ℤ) - 2) → IsDoctor docs v :=
    fun sp hm hl v hv hcol ↦ (hnew_doc v hv).elim id fun ⟨_, _, hL⟩ ↦
      hcol.elim (fun h1 ↦ False.elim ((hL sp hm hl).1 h1))
        (fun h2 ↦ False.elim ((hL sp hm hl).2 h2))
  let S_old : List SpecialConfig :=
    specials.filter fun sp ↦ !decide ((sp.kind = .L ∨ sp.kind = .LP) ∧
      (sp.col : ℤ) - 2 = (vB.2 : ℤ))
  have hno_D_hit : ∀ sp ∈ specials, sp.kind = .D → (sp.col : ℤ) + 3 ≠ (vA.2 : ℤ) := by
    intro sp hm hk h3A
    have hnh := hnoSpec sp hm; rw [SpecialConfig.hitsCase1_D_iff hk] at hnh; push Not at hnh
    exact hnh.2 (by omega)
  refine ⟨vA, aA, docs₁, newSpecs ++ S_old, hA, hc₂, hvd₁, hsound_in₁, ?_, ?_, ?_, ?_, ?_,
    fun hn ↦ hext _ _ (h.anchor hn)⟩
  · intro sp hm; rcases List.mem_append.mp hm with hmn | hmo
    · exact hnew_specs sp hmn
    · obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hmo
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hkeep
      have hpr := special_preserve_of_case2 h hB hA hsc.1.not_colEmpty hA_nd
        (fun heq ↦ False.elim (hne_AB heq)) (Or.inr ⟨hjA_emp, Or.inl hjA_eq⟩)
        hdocs_mono hnd_D hnd_L hmem (hnoSpec sp hmem)
      rcases hpr with hv | ⟨hk, h3A, _⟩ | ⟨_, _, hAm, _⟩ | ⟨_, _, hAm, _⟩ | ⟨hk, hm2, _⟩
      · exact hv
      · exact False.elim (hno_D_hit sp hmem hk h3A)
      · omega
      · omega
      · exact False.elim (hkeep ⟨hk, hm2⟩)
  · intro r k hbk
    by_cases hkB : k = vB.2
    · subst hkB; exact (hblock_j r).imp id Or.inl
    · by_cases hkA : k = vA.2
      · subst hkA
        exact (hblock_jA r).imp id fun h' ↦ h'.imp id fun ⟨sp, hm, hsc'⟩ ↦
          ⟨sp, List.mem_append_left S_old hm, hsc'⟩
      · by_cases hbk₀ : InBlock c k
        · rcases h.block_status r hbk₀ with hsafe | hsound | ⟨sp, hmem, hsc'⟩
          · exact Or.inl (hsafe.mono hc₂ hext)
          · by_cases hs : IsSafeVertex c₂ (r, k)
            · exact Or.inl hs
            · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsound
              exact Or.inr (Or.inl (by simp [hdocs_mono _ _ hx hs hkB]))
          · by_cases hdrop : (sp.kind = .L ∨ sp.kind = .LP) ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ)
            · exfalso
              have hsc_col : (k : ℤ) = (sp.col : ℤ) - 1 := by
                rcases hdrop.1 with hk | hk
                · rw [SpecialConfig.sickCoord_of_L hk] at hsc'; exact (Prod.mk.inj hsc').2.symm
                · rw [SpecialConfig.sickCoord_of_LP hk] at hsc'; exact (Prod.mk.inj hsc').2.symm
              exact hkA (Fin.ext (by omega))
            · exact Or.inr (Or.inr ⟨sp, List.mem_append_right newSpecs
                (List.mem_filter.mpr ⟨hmem, by simp [hdrop]⟩), hsc'⟩)
        · have hk_emp : ColEmpty c k := by by_contra hne; exact hbk₀ (Or.inl hne)
          have hk_emp₂ : ColEmpty c₂ k := fun r' ↦ by
            rw [colAt_fin]; dsimp only [c₂]
            rw [hagree r' k hkB hkA, ← colAt_fin c]; exact hk_emp r'
          rcases hbk with hne | ⟨hlast, _, _⟩
          · exact False.elim (hne hk_emp₂)
          · exact Or.inl (isSafeVertex_of_col_border c₂ (Or.inr hlast))
  · intro k hrb
    by_cases hkB : k = vB.2
    · exact hkB ▸ hborder_jR (hkB ▸ hrb)
    · by_cases hkA : k = vA.2
      · exact hkA ▸ hborder_jAR (hkA ▸ hrb)
      · have hbc₀ : HasValidBorderConfig c docs k true :=
          (isRightBorder_of_ext_ne hext hagree hkB hkA hrb).elim h.rightBorder_valid
            (fun hsc' ↦ Or.inl (h.isSingleColBlock_isAlphaBorder hsc'))
        exact hasValidBorderConfig_of_case2_step h.proper hB hA hnoDoc hA_nd hkB hkA
          ((isBorderInDir_true c₂ k).mpr hrb)
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB)
          (fun r hr ↦ (hnew_doc (r, k) hr).elim id fun ⟨⟨_, hnr⟩, _⟩ ↦ False.elim (hnr hrb)) hbc₀
  · intro k hlb
    by_cases hkB : k = vB.2
    · exact hkB ▸ (hborder_jL (hkB ▸ hlb)).1
    · by_cases hkA : k = vA.2
      · exact False.elim (hborder_jAL (hkA ▸ hlb))
      · exact hasValidBorderConfig_of_case2_step h.proper hB hA hnoDoc hA_nd hkB hkA
          ((isBorderInDir_false c₂ k).mpr hlb)
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB)
          (fun r hr ↦ (hnew_doc (r, k) hr).elim id fun ⟨⟨hnl, _⟩, _⟩ ↦ False.elim (hnl hlb))
          (h.leftBorder_valid (isLeftBorder_of_ext_ne hext hagree hkB hkA hlb))
  · intro k hlb
    by_cases hkB : k = vB.2
    · obtain ⟨sp, hms, hlam, hcol⟩ := (hborder_jL (hkB ▸ hlb)).2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨sp, List.mem_append_left S_old hms, hlam, hkB ▸ hcol⟩))))
    · by_cases hkA : k = vA.2
      · exact False.elim (hborder_jAL (hkA ▸ hlb))
      · refine leftBorder_prop5_of_case2_step h hB hA hnoDoc hA_nd hkB hkA hlb
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB)
          (fun r hr ↦ (hnew_doc (r, k) hr).elim id fun ⟨⟨hnl, _⟩, _⟩ ↦ False.elim (hnl hlb)) ?_
        intro sp hm hl hcol
        have hkeep : ¬ ((sp.kind = .L ∨ sp.kind = .LP) ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ)) := by
          rintro ⟨_, hm2⟩
          have hcA : colAt c₂ vA.1 ((k : ℤ) - 1) = some aA := by
            rw [show (k : ℤ) - 1 = (vA.2 : ℤ) by omega, colAt_fin]; dsimp only [c₂]; simp
          have := hlb.2.2 vA.1; rw [hcA] at this; cases this
        exact ⟨sp, List.mem_append_right newSpecs
          (List.mem_filter.mpr ⟨hm, by simp [hkeep]⟩), hl, hcol⟩

end MasterTransitions

end Papers.arxiv_2412_17668
