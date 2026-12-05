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
# Case 1 Frame Preservation and Two-Move Transition Assembly

Shared coordinate, extension, unsafety, border-frame preservation, special-configuration survival,
and two-move state-assembly infrastructure for Case 1 of Alice's winning $4$-coloring strategy on
$P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3).

## Main declarations

- Coordinate and extension helpers: `fin4_eq_cases`, `stepDir_eq_cases`, `flipRow_not_eq`,
  `case1_adj_flipRow_01`, `adj_flipRow_10`, `case1_adj_flipRow_12`, `adj_flipRow_21`,
  `case1_adj_flipRow_23`, `adj_flipRow_32`, `boxProd_adj_horiz_step`, `boxProd_adj_horiz_dir`,
  `ext_of_move`, `case1_ext_of_two_moves`, `colAt_mono`, `colAt_eq_of_two_moves`,
  `colAt_eq_of_ne_col`, `not_colEmpty_of_ext`, `colEmpty_of_ext_rev`,
  `not_isSafeVertex_of_two_uncol_distinct`, `not_isSafeVertex_of_three_uncol`,
  `ValidDoctorMap.not_isDoctor_of_not_safe`, `ValidGridState.gamma_of_sound_on_border`,
  `ValidGridState.not_border_of_doctor_of_interior`
- Border, special-config, and state assembly: `hasValidBorderConfig_of_ext_col_eq`,
  `leftBorder_prop5_of_ext_col_eq`, `aliceRestores_of_step`, `specialConfig_survives_of_disjoint`

## Source correspondence

Supports Section 3 (`Case 1`) of `arXiv:2412.17668v1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph
open scoped Finset

/-! ### 1. Basic Two-Move Extension and Coordinate Lemmas -/

section BasicTwoMove

lemma fin4_eq_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  fin_cases k <;> simp

lemma stepDir_eq_cases (b : Bool) : stepDir b = 1 ∨ stepDir b = -1 := by
  cases b <;> simp

lemma flipRow_not_eq (hf : Bool) (r : Fin 4) :
    flipRow (!hf) r = flipRow hf ⟨3 - r.val, by omega⟩ := by
  cases hf <;> fin_cases r <;> rfl

lemma case1_adj_flipRow_01 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 0) (flipRow hf 1) :=
  (flipRow_adj_iff hf 0 1).mpr (by rw [pathGraph_adj]; decide)

lemma adj_flipRow_10 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 1) (flipRow hf 0) :=
  (flipRow_adj_iff hf 1 0).mpr (by rw [pathGraph_adj]; decide)

lemma case1_adj_flipRow_12 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 1) (flipRow hf 2) :=
  (flipRow_adj_iff hf 1 2).mpr (by rw [pathGraph_adj]; decide)

lemma adj_flipRow_21 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 2) (flipRow hf 1) :=
  (flipRow_adj_iff hf 2 1).mpr (by rw [pathGraph_adj]; decide)

lemma case1_adj_flipRow_23 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 2) (flipRow hf 3) :=
  (flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide)

lemma adj_flipRow_32 (hf : Bool) : (pathGraph 4).Adj (flipRow hf 3) (flipRow hf 2) :=
  (flipRow_adj_iff hf 3 2).mpr (by rw [pathGraph_adj]; decide)

lemma boxProd_adj_horiz_step {n : ℕ} (r : Fin 4) {j₁ j₂ : Fin n}
    (hstep : (j₂ : ℤ) = (j₁ : ℤ) + 1 ∨ (j₂ : ℤ) = (j₁ : ℤ) - 1) :
    (pathGraph 4 □ pathGraph n).Adj (r, j₁) (r, j₂) :=
  boxProd_adj_right.mpr (pathGraph_adj.mpr (by omega))

lemma boxProd_adj_horiz_dir {n : ℕ} (r : Fin 4) {j₁ j₂ : Fin n} (dir : Bool)
    (hstep : (j₂ : ℤ) = (j₁ : ℤ) + stepDir dir ∨ (j₂ : ℤ) = (j₁ : ℤ) - stepDir dir) :
    (pathGraph 4 □ pathGraph n).Adj (r, j₁) (r, j₂) := by
  refine boxProd_adj_horiz_step r ?_
  cases dir <;> simp only [stepDir_true, stepDir_false] at hstep <;> omega

lemma ext_of_move {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {v : Fin 4 × Fin n} {a : Fin 4}
    (hm : (pathGraph 4 □ pathGraph n).IsLegalColorMove c v a) :
    ∀ u x, c u = some x → Function.update c v (some a) u = some x := fun u x hu ↦ by
  have hne : u ≠ v := fun h ↦ by rw [h, hm.eq_none] at hu; cases hu
  rwa [Function.update_of_ne hne]

lemma case1_ext_of_two_moves {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA) :
    ∀ u x, c u = some x →
      Function.update (Function.update c vB (some aB)) vA (some aA) u = some x :=
  fun u x hu ↦ ext_of_move hA u x (ext_of_move hB u x hu)

lemma colAt_mono {n : ℕ} {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u x, c₀ u = some x → c₁ u = some x) {r : Fin 4} {k : ℤ} {x : Fin 4}
    (h : colAt c₀ r k = some x) : colAt c₁ r k = some x := by
  have hb := colAt_eq_some_imp_bounds h
  rw [colAt_of_bounds c₀ r hb.1 hb.2] at h
  rw [colAt_of_bounds c₁ r hb.1 hb.2]
  exact hext _ _ h

lemma colAt_eq_of_two_moves {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {r : Fin 4} {k : ℤ}
    (hB : r ≠ vB.1 ∨ k ≠ (vB.2 : ℤ)) (hA : r ≠ vA.1 ∨ k ≠ (vA.2 : ℤ)) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) r k = colAt c r k := by
  rw [colAt_update, colAt_update]
  have h1 : ¬ (r = vA.1 ∧ k = (vA.2 : ℤ)) := fun h ↦ hA.elim (· h.1) (· h.2)
  have h2 : ¬ (r = vB.1 ∧ k = (vB.2 : ℤ)) := fun h ↦ hB.elim (· h.1) (· h.2)
  simp [h1, h2]

lemma colAt_eq_of_ne_col {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4} {r : Fin 4} {k : ℤ}
    (hkB : k ≠ (vB.2 : ℤ)) (hkA : k ≠ (vA.2 : ℤ)) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) r k = colAt c r k :=
  colAt_eq_of_two_moves (Or.inr hkB) (Or.inr hkA)

lemma not_colEmpty_of_ext {n : ℕ} {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u x, c₀ u = some x → c₁ u = some x) {k : ℤ} (h : ¬ ColEmpty c₀ k) :
    ¬ ColEmpty c₁ k := fun hemp ↦ h fun r ↦ by
  cases h0 : colAt c₀ r k with
  | none => rfl
  | some x => have h1 := colAt_mono hext h0; rw [hemp r] at h1; cases h1

lemma colEmpty_of_ext_rev {n : ℕ} {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u x, c₀ u = some x → c₁ u = some x) {k : ℤ} (h : ColEmpty c₁ k) :
    ColEmpty c₀ k := by
  by_contra hne; exact not_colEmpty_of_ext hext hne h

lemma colAt_eq_none_of_ext_rev {n : ℕ} {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u x, c₀ u = some x → c₁ u = some x) {r : Fin 4} {k : ℤ}
    (h : colAt c₁ r k = none) : colAt c₀ r k = none := by
  cases h0 : colAt c₀ r k with
  | none => rfl
  | some x => have h1 := colAt_mono hext h0; rw [h] at h1; cases h1

lemma vA_ne_vB_of_moves {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA) :
    vA ≠ vB := fun h ↦ by
  have hn := hA.eq_none; rw [h, Function.update_self] at hn; cases hn

lemma flipRow_eq_one_or_two (hf : Bool) {r : Fin 4} (hr : r = 1 ∨ r = 2) :
    flipRow hf r = 1 ∨ flipRow hf r = 2 := by
  cases hf <;> rcases hr with rfl | rfl <;> decide

lemma degree_eq_four_of_interior {n : ℕ} {r : Fin 4} {j : Fin n}
    (hr : r = 1 ∨ r = 2) (hj0 : 0 < j.val) (hjn : j.val + 1 < n) :
    (pathGraph 4 □ pathGraph n).degree (r, j) = 4 := by
  rw [degree_boxProd]; dsimp only
  have h1 : (pathGraph 4).degree r = 2 := by rcases hr with rfl | rfl <;> decide
  have h2 : (pathGraph n).degree j = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (pathGraph n).neighborFinset j =
        {⟨j.val - 1, by omega⟩, ⟨j.val + 1, by omega⟩} := by
      ext x; simp only [mem_neighborFinset, pathGraph_adj, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    rw [hset, Finset.card_pair]
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  omega

/-- An uncolored interior vertex `(r, j)` with two distinct uncolored neighbors and no two
distinct same-color neighbors is not safe. -/
lemma not_isSafeVertex_of_two_uncol_distinct {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {j : Fin n} (hr : r = 1 ∨ r = 2) (hj0 : 0 < j.val) (hjn : j.val + 1 < n)
    (hnone : c (r, j) = none)
    (hu : ∃ w₁ w₂ : Fin 4 × Fin n, w₁ ≠ w₂ ∧
      (pathGraph 4 □ pathGraph n).Adj (r, j) w₁ ∧
      (pathGraph 4 □ pathGraph n).Adj (r, j) w₂ ∧ c w₁ = none ∧ c w₂ = none)
    (hdist : ∀ u₁ u₂ : Fin 4 × Fin n, ∀ a : Fin 4, u₁ ≠ u₂ →
      (pathGraph 4 □ pathGraph n).Adj (r, j) u₁ →
      (pathGraph 4 □ pathGraph n).Adj (r, j) u₂ →
      c u₁ = some a → c u₂ ≠ some a) :
    ¬ IsSafeVertex c (r, j) := by
  rintro (hsome | hdeg | ⟨u₁, u₂, a, hne, h1, h2, hc1, hc2⟩ |
    ⟨u₁, u₂, u₃, _w, _z, a₁, a₂, a₃, _a₄, h12, h13, h23, _, _, _,
      hu₁, hu₂, hu₃, _, _, hc₁, hc₂, hc₃, _, _⟩)
  · rw [hnone] at hsome; simp at hsome
  · have := degree_eq_four_of_interior hr hj0 hjn; omega
  · exact hdist u₁ u₂ a hne h1 h2 hc1 hc2
  · obtain ⟨w₁, w₂, hwne, hadj₁, hadj₂, hcw₁, hcw₂⟩ := hu
    have h12' : u₁ ≠ u₂ := fun h ↦ h12 (Option.some.inj (hc₁.symm.trans (h ▸ hc₂)))
    have h13' : u₁ ≠ u₃ := fun h ↦ h13 (Option.some.inj (hc₁.symm.trans (h ▸ hc₃)))
    have h23' : u₂ ≠ u₃ := fun h ↦ h23 (Option.some.inj (hc₂.symm.trans (h ▸ hc₃)))
    have hne_w : ∀ u x, c u = some x → ∀ w, c w = none → u ≠ w := fun u x hcx w hcw h ↦ by
      rw [h, hcw] at hcx; cases hcx
    let S : Finset (Fin 4 × Fin n) := {u₁, u₂, u₃, w₁, w₂}
    have hsub : S ⊆ (pathGraph 4 □ pathGraph n).neighborFinset (r, j) := fun x hx ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [mem_neighborFinset]; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
    have hcard : S.card = 5 := by
      simp [S, h12', h13', h23', hwne,
        hne_w u₁ a₁ hc₁ w₁ hcw₁, hne_w u₁ a₁ hc₁ w₂ hcw₂,
        hne_w u₂ a₂ hc₂ w₁ hcw₁, hne_w u₂ a₂ hc₂ w₂ hcw₂,
        hne_w u₃ a₃ hc₃ w₁ hcw₁, hne_w u₃ a₃ hc₃ w₂ hcw₂]
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, degree_eq_four_of_interior hr hj0 hjn] at hle
    omega

/-- An uncolored interior vertex with three distinct uncolored neighbors is not safe. -/
lemma not_isSafeVertex_of_three_uncol {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {j : Fin n} (hr : r = 1 ∨ r = 2) (hj0 : 0 < j.val) (hjn : j.val + 1 < n)
    (hnone : c (r, j) = none)
    {w₁ w₂ w₃ : Fin 4 × Fin n} (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (ha₁ : (pathGraph 4 □ pathGraph n).Adj (r, j) w₁)
    (ha₂ : (pathGraph 4 □ pathGraph n).Adj (r, j) w₂)
    (ha₃ : (pathGraph 4 □ pathGraph n).Adj (r, j) w₃)
    (hc₁ : c w₁ = none) (hc₂ : c w₂ = none) (hc₃ : c w₃ = none) :
    ¬ IsSafeVertex c (r, j) := by
  refine not_isSafeVertex_of_two_uncol_distinct hr hj0 hjn hnone ⟨w₁, w₂, h12, ha₁, ha₂, hc₁, hc₂⟩
    fun u₁ u₂ a hne hu₁ hu₂ hcu₁ hcu₂ ↦ ?_
  have hne_w : ∀ u, c u = some a → ∀ w, c w = none → u ≠ w := fun u hcu w hcw h ↦ by
    rw [h, hcw] at hcu; cases hcu
  let S : Finset (Fin 4 × Fin n) := {u₁, u₂, w₁, w₂, w₃}
  have hsub : S ⊆ (pathGraph 4 □ pathGraph n).neighborFinset (r, j) := fun x hx ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [mem_neighborFinset]; rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : S.card = 5 := by
    simp [S, hne, h12, h13, h23,
      hne_w u₁ hcu₁ w₁ hc₁, hne_w u₁ hcu₁ w₂ hc₂, hne_w u₁ hcu₁ w₃ hc₃,
      hne_w u₂ hcu₂ w₁ hc₁, hne_w u₂ hcu₂ w₂ hc₂, hne_w u₂ hcu₂ w₃ hc₃]
  have hle := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree, degree_eq_four_of_interior hr hj0 hjn] at hle
  omega

/-- No unsafe vertex is a doctor in a valid doctor map. -/
lemma ValidDoctorMap.not_isDoctor_of_not_safe {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} (hv : ValidDoctorMap c docs) {v : Fin 4 × Fin n}
    (hns : ¬ IsSafeVertex c v) : ¬ IsDoctor docs v := by
  rintro ⟨p, d₁, d₂, hp, rfl | rfl⟩
  · exact hns (hv.1 p v d₂ hp).2.2.2.2.2.2.1
  · exact hns (hv.1 p d₁ v hp).2.2.2.2.2.2.2

/-- Every vertex of a `γ`-border other than `(flipRow hf 1, j)` is safe. -/
lemma isSafeVertex_of_gamma_ne {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {j : Fin n} {isRight hf : Bool} {a : Fin 4}
    (h0 : colAt c (flipRow hf 0) j = some a) (h3 : colAt c (flipRow hf 3) j = some a)
    (hm2 : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a)
    {r : Fin 4} (hr : r ≠ flipRow hf 1) : IsSafeVertex c (r, j) := by
  rw [← flipRow_flipRow hf r] at hr ⊢
  rcases fin4_eq_cases (flipRow hf r) with h' | h' | h' | h' <;> rw [h'] at hr ⊢
  · rw [colAt_fin] at h0; exact isSafeVertex_of_isSome (by simp [h0])
  · exact False.elim (hr rfl)
  · exact isSafeVertex_of_flip_corner (r₁ := 2) (r₂ := 3) (s := -stepDir isRight)
      (by rw [pathGraph_adj]; decide) (by cases isRight <;> simp) h3
      (by rwa [← sub_eq_add_neg])
  · rw [colAt_fin] at h3; exact isSafeVertex_of_isSome (by simp [h3])

/-- In a `ValidGridState`, any sound vertex on a border column `j` implies `IsGammaBorder`. -/
lemma ValidGridState.gamma_of_sound_on_border {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} {isRight : Bool} (hj : IsBorderInDir c j isRight) {r : Fin 4}
    (hs : IsSoundVertex docs (r, j)) : IsGammaBorder c docs j isRight := by
  obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hs
  have hns : ¬ IsSafeVertex c (r, j) := (h.validDocs.1 (r, j) d₁ d₂ hd).1
  rcases h.border_valid hj with ⟨hf, a, h0, h2, _, _, hne⟩ | hbeta | hgamma | hdelta | hpi
  · exfalso
    have hnd : ∀ v : Fin 4 × Fin n, ¬ IsDoctor (fun _ : Fin 4 × Fin n ↦ none) v := by
      rintro v ⟨_, _, _, hq, _⟩; cases hq
    exact hns ((observation_border_safe_or_sound (docs := fun _ ↦ none) (isRight := isRight)
      (Or.inl ⟨hf, a, h0, h2, hnd _, hnd _, hne⟩) r).resolve_right (by simp))
  · exfalso; exact hns ((observation_border_safe_or_sound (docs := fun _ ↦ none)
      (Or.inr (Or.inl hbeta)) r).resolve_right (by simp))
  · exact hgamma
  · exfalso; exact hns ((observation_border_safe_or_sound (docs := fun _ ↦ none)
      (Or.inr (Or.inr (Or.inr (Or.inl hdelta)))) r).resolve_right (by simp))
  · exfalso; exact hns ((observation_border_safe_or_sound (docs := fun _ ↦ none)
      (Or.inr (Or.inr (Or.inr (Or.inr hpi)))) r).resolve_right (by simp))

/-- In a `ValidGridState`, no vertex on a border column is a doctor of a patient in a non-border
column. -/
lemma ValidGridState.not_border_of_doctor_of_interior {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {specials : List SpecialConfig}
    (h : ValidGridState c docs specials) {p d₁ d₂ v : Fin 4 × Fin n}
    (hp : docs p = some (d₁, d₂)) (hv : v = d₁ ∨ v = d₂)
    (hpn : ¬ IsLeftBorder c p.2 ∧ ¬ IsRightBorder c p.2) :
    ¬ IsLeftBorder c v.2 ∧ ¬ IsRightBorder c v.2 := by
  have hdir : ∀ isRight : Bool, ¬ IsBorderInDir c v.2 isRight := fun isRight hbv ↦ by
    have hdoc : IsDoctor docs v := ⟨p, d₁, d₂, hp, hv⟩
    rcases h.border_valid hbv with ⟨hf, a, h0, h2, hd1, hd3, _⟩ | hbeta |
      ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, _, hgd⟩ | hdelta | hpi
    · rcases v with ⟨rv, jv⟩
      rw [← flipRow_flipRow hf rv] at hdoc
      rcases fin4_eq_cases (flipRow hf rv) with hk | hk | hk | hk <;> rw [hk] at hdoc
      · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h0; simp [h0]) hdoc
      · exact hd1 hdoc
      · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h2; simp [h2]) hdoc
      · exact hd3 hdoc
    · exact h.not_isDoctor_of_beta hbv hbeta v.1 hdoc
    · rcases v with ⟨rv, jv⟩; dsimp only at hdoc hbv h0 h3 h1 h2 hm2 hm1 hgd
      have hrv : rv = flipRow hf 2 := by
        by_contra hne
        rw [← flipRow_flipRow hf rv] at hdoc hne
        rcases fin4_eq_cases (flipRow hf rv) with hk | hk | hk | hk <;> rw [hk] at hdoc hne
        · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h0; simp [h0]) hdoc
        · exact h.validDocs.not_isDoctor_of_not_safe
            (hgd.elim (fun hx ↦ (h.validDocs.1 _ _ _ hx).1)
              (fun hx ↦ (h.validDocs.1 _ _ _ hx).1)) hdoc
        · exact hne rfl
        · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h3; simp [h3]) hdoc
      subst hrv
      have hpeq : p = (flipRow hf 1, jv) := by
        rcases hgd with hg | hg
        · exact h.validDocs.2 p _ d₁ d₂ _ _ hp hg
            (hv.elim (fun h1 ↦ Or.inr (Or.inl h1.symm)) (fun h2 ↦ Or.inr (Or.inr (Or.inr h2.symm))))
        · exact h.validDocs.2 p _ d₁ d₂ _ _ hp hg
            (hv.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr (Or.inr (Or.inl h2.symm))))
      rw [hpeq] at hpn
      cases isRight
      · exact hpn.1 hbv
      · exact hpn.2 hbv
    · exact h.not_isDoctor_of_delta hbv hdelta v.1 hdoc
    · exact h.not_isDoctor_of_pi hpi v.1 hdoc
  exact ⟨hdir false, hdir true⟩

end BasicTwoMove

/-! ### 2. Border, Property (5), and Special-Config Frame Preservation -/

section BorderAndSpecialFrame

/-- A valid border configuration on column `j` facing `isRight` survives along any proper
extension `c₂` leaving column `j` unchanged and `j + stepDir isRight` empty, provided `docs₂`
is valid, preserves doctor assignments on unsafe patients of column `j`, and creates no new
doctors on column `j`. -/
lemma hasValidBorderConfig_of_ext_col_eq {n : ℕ}
    {c c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs docs₂ : DoctorMap n}
    {j : Fin n} {isRight : Bool}
    (hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂)
    (hext : ∀ u x, c u = some x → c₂ u = some x)
    (hvd : ValidDoctorMap c docs) (hvd₂ : ValidDoctorMap c₂ docs₂)
    (hcol_eq : ∀ r : Fin 4, c₂ (r, j) = c (r, j))
    (hemp : ColEmpty c₂ ((j : ℤ) + stepDir isRight))
    (hkeep : ∀ (r : Fin 4) (x : (Fin 4 × Fin n) × (Fin 4 × Fin n)),
      docs (r, j) = some x → ¬ IsSafeVertex c₂ (r, j) → docs₂ (r, j) = some x)
    (hdoc_j : ∀ r : Fin 4, IsDoctor docs₂ (r, j) → IsDoctor docs (r, j))
    (hbc : HasValidBorderConfig c docs j isRight) :
    HasValidBorderConfig c₂ docs₂ j isRight := by
  have hc_j : ∀ r : Fin 4, colAt c₂ r j = colAt c r j := fun r ↦ by
    rw [colAt_fin, colAt_fin, hcol_eq]
  rcases hbc with ⟨hf, a, h0, h2, hd1, hd3, hne⟩ | ⟨hf, a, h2, h1, hprev⟩ |
    ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe, hdoc⟩ | ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ |
    ⟨hf, a, b, e, hab, hae, hbe, h0, h3, h2, h1, hp2, hne⟩
  · exact Or.inl ⟨hf, a, (hc_j _).trans h0, (hc_j _).trans h2,
      fun h' ↦ hd1 (hdoc_j _ h'), fun h' ↦ hd3 (hdoc_j _ h'),
      fun b hb1 hb3 ↦ hne b ((hc_j _).symm.trans hb1) ((hc_j _).symm.trans hb3)⟩
  · exact Or.inr (Or.inl ⟨hf, a, (hc_j _).trans h2, (hc_j _).trans h1,
      hprev.imp (colAt_mono hext) id⟩)
  · have hns0 : ¬ IsSafeVertex c (flipRow hf 1, j) :=
      hdoc.elim (fun hx ↦ (hvd.1 _ _ _ hx).1) (fun hx ↦ (hvd.1 _ _ _ hx).1)
    have hj_int : 0 < j.val ∧ j.val + 1 < n := by
      by_contra hnot; exact hns0 (isSafeVertex_of_col_border c (by dsimp only; omega))
    have hnb_next : 0 ≤ (j : ℤ) + stepDir isRight ∧ (j : ℤ) + stepDir isRight < n := by
      cases isRight <;> simp only [stepDir_true, stepDir_false] <;> omega
    let jPrev : Fin n := ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩
    let jNext : Fin n := ⟨((j : ℤ) + stepDir isRight).toNat, by omega⟩
    have hjPrev_val : (jPrev : ℤ) = (j : ℤ) - stepDir isRight := Int.toNat_of_nonneg hb.1
    have hjNext_val : (jNext : ℤ) = (j : ℤ) + stepDir isRight := Int.toNat_of_nonneg hnb_next.1
    have hc₂_1 : c₂ (flipRow hf 1, j) = none := by rw [hcol_eq, ← colAt_fin c]; exact h1
    have hc₂_2 : c₂ (flipRow hf 2, j) = none := by rw [hcol_eq, ← colAt_fin c]; exact h2
    have hc₂_0 : c₂ (flipRow hf 0, j) = some a := by rw [hcol_eq, ← colAt_fin c]; exact h0
    have hc₂_next : c₂ (flipRow hf 1, jNext) = none := by
      rw [← colAt_fin c₂, hjNext_val]; exact hemp _
    have hm2' : colAt c₂ (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a := colAt_mono hext hm2
    have hprev_ne_a : c₂ (flipRow hf 1, jPrev) ≠ some a := by
      rw [← colAt_fin c₂, hjPrev_val]
      exact colAt_adj_vert_ne hc₂ (adj_flipRow_21 hf) hm2'
    have hns₂ : ¬ IsSafeVertex c₂ (flipRow hf 1, j) := by
      refine not_isSafeVertex_of_two_uncol_distinct (flipRow_eq_one_or_two hf (Or.inl rfl))
        hj_int.1 hj_int.2 hc₂_1 ⟨(flipRow hf 2, j), (flipRow hf 1, jNext),
          fun heq ↦ by
            have := congrArg Fin.val (Prod.mk.inj heq).2
            cases isRight <;> simp only [stepDir_true, stepDir_false] at hjNext_val <;> omega,
          boxProd_adj_left.mpr (case1_adj_flipRow_12 hf),
          boxProd_adj_horiz_dir _ isRight (Or.inl hjNext_val), hc₂_2, hc₂_next⟩
        fun u₁ u₂ x hne hu₁ hu₂ hcu₁ hcu₂ ↦ ?_
      have hmem : ∀ u : Fin 4 × Fin n, (pathGraph 4 □ pathGraph n).Adj (flipRow hf 1, j) u →
          c₂ u = some x → u = (flipRow hf 0, j) ∨ u = (flipRow hf 1, jPrev) :=
        fun ⟨ru, ju⟩ hadj hcx ↦ by
          rcases boxProd_adj.mp hadj with ⟨hr, hcol⟩ | ⟨hj_a, hrow⟩
          · dsimp only at hr hcol; subst hcol
            have hru : ru = flipRow hf 0 ∨ ru = flipRow hf 2 := by
              rw [← flipRow_flipRow hf ru] at hr ⊢
              have hr' := (flipRow_adj_iff hf 1 (flipRow hf ru)).mp hr
              rcases fin4_eq_cases (flipRow hf ru) with hm | hm | hm | hm <;>
                rw [hm] at hr' ⊢ <;> simp [pathGraph_adj] at hr' ⊢
            rcases hru with rfl | rfl
            · exact Or.inl rfl
            · rw [hc₂_2] at hcx; cases hcx
          · dsimp only at hj_a hrow; subst hrow
            have hju : ju = jPrev ∨ ju = jNext := by
              rcases pathGraph_adj.mp hj_a with hlt | hgt <;>
                rcases stepDir_eq_cases isRight with hd | hd
              · exact Or.inr (Fin.ext ((Nat.cast_inj (R := ℤ)).mp (by rw [hjNext_val]; omega)))
              · exact Or.inl (Fin.ext ((Nat.cast_inj (R := ℤ)).mp (by rw [hjPrev_val]; omega)))
              · exact Or.inl (Fin.ext ((Nat.cast_inj (R := ℤ)).mp (by rw [hjPrev_val]; omega)))
              · exact Or.inr (Fin.ext ((Nat.cast_inj (R := ℤ)).mp (by rw [hjNext_val]; omega)))
            rcases hju with rfl | rfl
            · exact Or.inr rfl
            · rw [hc₂_next] at hcx; cases hcx
      rcases hmem u₁ hu₁ hcu₁ with rfl | rfl <;> rcases hmem u₂ hu₂ hcu₂ with rfl | rfl
      · exact hne rfl
      · rw [hc₂_0] at hcu₁; exact hprev_ne_a (Option.some.inj hcu₁ ▸ hcu₂)
      · rw [hc₂_0] at hcu₂; exact hprev_ne_a (Option.some.inj hcu₂ ▸ hcu₁)
      · exact hne rfl
    have hdoc₂ : docs₂ (flipRow hf 1, j) = some ((flipRow hf 1, jPrev), (flipRow hf 2, j)) ∨
        docs₂ (flipRow hf 1, j) = some ((flipRow hf 2, j), (flipRow hf 1, jPrev)) :=
      hdoc.imp (fun hd ↦ hkeep _ _ hd hns₂) (fun hd ↦ hkeep _ _ hd hns₂)
    have hm1' : colAt c₂ (flipRow hf 1) ((j : ℤ) - stepDir isRight) = none := by
      rw [← hjPrev_val, colAt_fin]
      rcases hdoc₂ with hd | hd
      · exact (hvd₂.1 _ _ _ hd).2.2.2.2.1
      · exact (hvd₂.1 _ _ _ hd).2.2.2.2.2.1
    exact Or.inr (Or.inr (Or.inl ⟨hb, hf, a, (hc_j _).trans h0, (hc_j _).trans h3,
      (hc_j _).trans h1, (hc_j _).trans h2, hm2', hm1', hsafe.mono hc₂ hext, hdoc₂⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨hf, a, b, hab, (hc_j _).trans h3, (hc_j _).trans h2, (hc_j _).trans h1,
        colAt_mono hext hm2⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hf, a, b, e, hab, hae, hbe, (hc_j _).trans h0, (hc_j _).trans h3,
        (hc_j _).trans h2, (hc_j _).trans h1, colAt_mono hext hp2,
        not_colEmpty_of_ext hext hne⟩)))

/-- Property (5) on an untouched left border `j` survives along a proper extension `c₂`. -/
lemma leftBorder_prop5_of_ext_col_eq {n : ℕ}
    {c c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs docs₂ : DoctorMap n}
    {specials specials₂ : List SpecialConfig} {j : Fin n}
    (h : ValidGridState c docs specials)
    (hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂)
    (hext : ∀ u x, c u = some x → c₂ u = some x)
    (hvd₂ : ValidDoctorMap c₂ docs₂)
    (hcol_eq : ∀ r : Fin 4, c₂ (r, j) = c (r, j))
    (hlb₀ : IsLeftBorder c j) (hlb₂ : IsLeftBorder c₂ j)
    (hkeep : ∀ (r : Fin 4) (x : (Fin 4 × Fin n) × (Fin 4 × Fin n)),
      docs (r, j) = some x → ¬ IsSafeVertex c₂ (r, j) → docs₂ (r, j) = some x)
    (hdoc_j : ∀ r : Fin 4, IsDoctor docs₂ (r, j) → IsDoctor docs (r, j))
    (hlam_keep : ∀ sp ∈ specials, sp.kind.IsLambda → sp.col = j.val →
      ∃ sp' ∈ specials₂, sp'.kind.IsLambda ∧ sp'.col = j.val) :
    IsBetaBorder c₂ j false ∨ IsGammaBorder c₂ docs₂ j false ∨
      IsDeltaBorder c₂ j false ∨ IsPiBorder c₂ j false ∨
      (∃ sp ∈ specials₂, sp.kind.IsLambda ∧ sp.col = j.val) ∨
      (∃ (hf : Bool) (a : Fin 4),
        colAt c₂ (flipRow hf 0) j = some a ∧ colAt c₂ (flipRow hf 2) j = some a ∧
        colAt c₂ (flipRow hf 1) j = none ∧ colAt c₂ (flipRow hf 3) j = none ∧
        ¬ IsDoctor docs₂ (flipRow hf 1, j) ∧ ¬ IsDoctor docs₂ (flipRow hf 3, j)) := by
  have hc_j : ∀ r : Fin 4, colAt c₂ r j = colAt c r j := fun r ↦ by
    rw [colAt_fin, colAt_fin, hcol_eq]
  have hemp : ColEmpty c₂ ((j : ℤ) + stepDir false) := by
    simpa [stepDir_false, sub_eq_add_neg] using hlb₂.2.2
  rcases h.leftBorder_prop5 hlb₀ with ⟨hf, a, h2, h1, hprev⟩ | hgamma |
    ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ | ⟨hf, a, b, e, hab, hae, hbe, h0, h3, h2, h1, hp2, hne⟩ |
    ⟨sp, hm, hkl, hcol⟩ | ⟨hf, a, h0, h2, h1, h3, hd1, hd3⟩
  · exact Or.inl ⟨hf, a, (hc_j _).trans h2, (hc_j _).trans h1, hprev.imp (colAt_mono hext) id⟩
  · rcases hasValidBorderConfig_of_ext_col_eq hc₂ hext h.validDocs hvd₂ hcol_eq hemp hkeep hdoc_j
      (Or.inr (Or.inr (Or.inl hgamma))) with ⟨hf', a', _, h2', _, _, _⟩ | hβ | hγ | hδ | hπ
    · exfalso
      rcases hgamma with ⟨_, hf, _, _, _, h1, h2, _, _, _, _⟩
      have h1' := (hc_j (flipRow hf 1)).trans h1
      have h2'c := (hc_j (flipRow hf 2)).trans h2
      have hrow : ∀ r : Fin 4, (r = 1 ∨ r = 2) → colAt c₂ r j = none := fun r hr ↦ by
        cases hf <;> rcases hr with rfl | rfl <;> simp_all
      rw [hrow _ (flipRow_eq_one_or_two hf' (Or.inr rfl))] at h2'; cases h2'
    · exact Or.inl hβ
    · exact Or.inr (Or.inl hγ)
    · exact Or.inr (Or.inr (Or.inl hδ))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hπ)))
  · exact Or.inr (Or.inr (Or.inl ⟨hf, a, b, hab, (hc_j _).trans h3, (hc_j _).trans h2,
      (hc_j _).trans h1, colAt_mono hext hm2⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, a, b, e, hab, hae, hbe, (hc_j _).trans h0,
      (hc_j _).trans h3, (hc_j _).trans h2, (hc_j _).trans h1, colAt_mono hext hp2,
      not_colEmpty_of_ext hext hne⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hlam_keep sp hm hkl hcol)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, (hc_j _).trans h0, (hc_j _).trans h2,
      (hc_j _).trans h1, (hc_j _).trans h3, fun h' ↦ hd1 (hdoc_j _ h'),
      fun h' ↦ hd3 (hdoc_j _ h')⟩))))

/-- A `Λ`-family special configuration in `S₁` always leaves a `Λ`-family special configuration at
the same column after `exists_dissolve_deltas`. -/
private lemma lambda_survives_dissolve_deltas {n : ℕ}
    {c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs₁ docs₂ : DoctorMap n}
    {S₁ specials₂ : List SpecialConfig}
    (hsound₁ : ∀ v, IsSoundVertex docs₁ v → InBlock c₂ v.2)
    (hS₁ : ∀ sp ∈ S₁, sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp)
    (hval₂ : ∀ sp ∈ specials₂, sp.Valid c₂ docs₂)
    (hsick₂ : ∀ v, IsSickVertex S₁ v →
      IsSafeVertex c₂ v ∨ IsSoundVertex docs₂ v ∨ IsSickVertex specials₂ v)
    (hprov₂ : ∀ v, IsSoundVertex docs₂ v → IsSoundVertex docs₁ v ∨
      ∃ sp ∈ S₁, DeltaDissolvable c₂ docs₁ sp ∧ sp.sickCoord = (v.1, (v.2 : ℤ)))
    {sp : SpecialConfig} (hm : sp ∈ S₁) (hkl : sp.kind.IsLambda) :
    ∃ sp' ∈ specials₂, sp'.kind.IsLambda ∧ sp'.col = sp.col := by
  have hspv : sp.Valid c₂ docs₁ := (hS₁ sp hm).resolve_right fun hd ↦ by
    have hk := hd.1; rw [hk] at hkl; exact SpecialKind.isLambda_D hkl
  have hinfo : 2 ≤ sp.col ∧ sp.col + 1 < n ∧ ColEmpty c₂ ((sp.col : ℤ) - 1) ∧
      ∃ a : Fin 4, colAt c₂ (flipRow sp.hflip 2) sp.col = some a ∧
        colAt c₂ (flipRow sp.hflip 2) ((sp.col : ℤ) - 2) ≠ some a := by
    cases hk : sp.kind <;> rw [hk] at hkl
    · exact False.elim (SpecialKind.isLambda_D hkl)
    · exact False.elim (SpecialKind.isLambda_DP hkl)
    · exact False.elim (SpecialKind.isLambda_DP2 hkl)
    · rw [SpecialConfig.valid_L_iff hk] at hspv
      obtain ⟨hb, a, _, _, _, h2, _, _, hemp, _, _, _, _, _, _, hm2, _⟩ := hspv
      exact ⟨hb.1, hb.2, hemp, a, h2, by rw [hm2]; simp⟩
    · rw [SpecialConfig.valid_L2_iff hk] at hspv
      obtain ⟨hb, a, _, _, _, h2, _, _, hemp, _, _, _, _, _, _, hcol2, _⟩ := hspv
      refine ⟨by omega, hb.2, hemp, a, h2, ?_⟩
      rcases hcol2 with ⟨_, e, hea, hm2⟩ | ⟨hm2, _⟩
      · rw [hm2]; exact fun h ↦ hea (Option.some.inj h)
      · rw [hm2]; simp
    · rw [SpecialConfig.valid_LP_iff hk] at hspv
      obtain ⟨hb, a, _, _, _, h2, _, _, hemp, _, _, _, _, _, _, hm2, _⟩ := hspv
      exact ⟨hb.1, by omega, hemp, a, h2, by rw [hm2]; simp⟩
    · rw [SpecialConfig.valid_LP2_iff hk] at hspv
      obtain ⟨hb, a, _, _, _, h2, _, _, hemp, _, _, _, _, _, _, hcol2, _⟩ := hspv
      refine ⟨by omega, by omega, hemp, a, h2, ?_⟩
      rcases hcol2 with ⟨_, e, hea, hm2⟩ | ⟨hm2, _⟩
      · rw [hm2]; exact fun h ↦ hea (Option.some.inj h)
      · rw [hm2]; simp
  obtain ⟨h2le, hlt, hemp, a, hc_r, hc_l⟩ := hinfo
  let jm1 : Fin n := ⟨sp.col - 1, by omega⟩
  let j0 : Fin n := ⟨sp.col, by omega⟩
  let jm2 : Fin n := ⟨sp.col - 2, by omega⟩
  let v : Fin 4 × Fin n := (flipRow sp.hflip 2, jm1)
  have hjm1_val : (jm1 : ℤ) = (sp.col : ℤ) - 1 := by dsimp [jm1]; omega
  have hjm2_val : (jm2 : ℤ) = (sp.col : ℤ) - 2 := by dsimp [jm2]; omega
  have hv_sick : IsSickVertex S₁ v := by
    refine ⟨sp, hm, ?_⟩
    cases hk : sp.kind <;> rw [hk] at hkl
    · exact False.elim (SpecialKind.isLambda_D hkl)
    · exact False.elim (SpecialKind.isLambda_DP hkl)
    · exact False.elim (SpecialKind.isLambda_DP2 hkl)
    · rw [SpecialConfig.sickCoord_of_L hk]; exact Prod.ext rfl hjm1_val.symm
    · rw [SpecialConfig.sickCoord_of_L2 hk]; exact Prod.ext rfl hjm1_val.symm
    · rw [SpecialConfig.sickCoord_of_LP hk]; exact Prod.ext rfl hjm1_val.symm
    · rw [SpecialConfig.sickCoord_of_LP2 hk]; exact Prod.ext rfl hjm1_val.symm
  have hv_emp : ∀ r : Fin 4, c₂ (r, jm1) = none := fun r ↦ by
    rw [← colAt_fin c₂, hjm1_val]; exact hemp r
  have hv_nsafe : ¬ IsSafeVertex c₂ v := by
    refine not_isSafeVertex_of_two_uncol_distinct (flipRow_eq_one_or_two sp.hflip (Or.inr rfl))
      (by dsimp [jm1]; omega) (by dsimp [jm1]; omega) (hv_emp _)
      ⟨(flipRow sp.hflip 1, jm1), (flipRow sp.hflip 3, jm1),
        fun heq ↦ by have := (flipRow_inj sp.hflip).mp (Prod.mk.inj heq).1; simp at this,
        boxProd_adj_left.mpr (adj_flipRow_21 sp.hflip),
        boxProd_adj_left.mpr (case1_adj_flipRow_23 sp.hflip), hv_emp _, hv_emp _⟩
      fun u₁ u₂ x hne hu₁ hu₂ hcu₁ hcu₂ ↦ ?_
    have hmem : ∀ u, (pathGraph 4 □ pathGraph n).Adj v u → c₂ u = some x →
        u = (flipRow sp.hflip 2, jm2) ∨ u = (flipRow sp.hflip 2, j0) := fun ⟨ru, ju⟩ hadj hcx ↦ by
      rcases boxProd_adj.mp hadj with ⟨_, hcol⟩ | ⟨hj_a, hrow⟩
      · dsimp only [v] at hcol; subst hcol; rw [hv_emp] at hcx; cases hcx
      · dsimp only [v] at hj_a hrow; subst hrow
        rcases pathGraph_adj.mp hj_a with h1 | h2
        · exact Or.inr (Prod.ext rfl (Fin.ext (by dsimp [jm1, j0] at h1 ⊢; omega)))
        · exact Or.inl (Prod.ext rfl (Fin.ext (by dsimp [jm1, jm2] at h2 ⊢; omega)))
    have hcr : c₂ (flipRow sp.hflip 2, j0) = some a := by rw [← colAt_fin c₂]; exact hc_r
    have hcl : c₂ (flipRow sp.hflip 2, jm2) ≠ some a := by rw [← colAt_fin c₂, hjm2_val]; exact hc_l
    rcases hmem u₁ hu₁ hcu₁ with rfl | rfl <;> rcases hmem u₂ hu₂ hcu₂ with rfl | rfl
    · exact hne rfl
    · rw [hcr] at hcu₂; exact hcl (Option.some.inj hcu₂ ▸ hcu₁)
    · rw [hcr] at hcu₁; exact hcl (Option.some.inj hcu₁ ▸ hcu₂)
    · exact hne rfl
  have hv_nsound : ¬ IsSoundVertex docs₂ v := fun hs ↦ by
    rcases hprov₂ v hs with hs1 | ⟨sp', _, hdis, hsc⟩
    · rcases hsound₁ v hs1 with hne | ⟨hlast, _, _⟩
      · exact hne (by simpa [v, hjm1_val] using hemp)
      · dsimp [v, jm1] at hlast; omega
    · obtain ⟨hk', _, _, b', _, _, _, _, h11', _⟩ := hdis
      rw [SpecialConfig.sickCoord_of_D hk'] at hsc
      have hcol_eq : (sp'.col : ℤ) + 1 = (sp.col : ℤ) - 1 := by
        have := (Prod.mk.inj hsc).2; dsimp [v] at this; omega
      rw [hcol_eq, hemp _] at h11'; cases h11'
  obtain ⟨sp', hm', hsc'⟩ := ((hsick₂ v hv_sick).resolve_left hv_nsafe).resolve_left hv_nsound
  have hv' := hval₂ sp' hm'
  cases hk' : sp'.kind
  · rw [SpecialConfig.sickCoord_of_D hk'] at hsc'; rw [SpecialConfig.valid_D_iff hk'] at hv'
    obtain ⟨_, _, b', _, _, _, _, h11', _⟩ := hv'
    have hcol_eq : (sp'.col : ℤ) + 1 = (sp.col : ℤ) - 1 := by
      have := (Prod.mk.inj hsc').2; dsimp [v] at this; omega
    rw [hcol_eq, hemp _] at h11'; cases h11'
  · rw [SpecialConfig.sickCoord_of_DP hk'] at hsc'; rw [SpecialConfig.valid_DP_iff hk'] at hv'
    obtain ⟨_, a', _, _, _, _, _, _, _, _, _, _, _, h02', _⟩ := hv'
    have hcol_eq : (sp'.col : ℤ) + 2 * stepDir sp'.isRight = (sp.col : ℤ) - 1 := by
      have := (Prod.mk.inj hsc').2; dsimp [v] at this; omega
    rw [hcol_eq, hemp _] at h02'; cases h02'
  · rw [SpecialConfig.sickCoord_of_DP2 hk'] at hsc'; rw [SpecialConfig.valid_DP2_iff hk'] at hv'
    obtain ⟨_, a', _, _, _, _, _, _, _, _, _, _, _, h21', _⟩ := hv'
    have hcol_eq : (sp'.col : ℤ) + stepDir sp'.isRight = (sp.col : ℤ) - 1 := by
      have := (Prod.mk.inj hsc').2; dsimp [v] at this; omega
    rw [hcol_eq, hemp _] at h21'; cases h21'
  all_goals
    have hkl' : sp'.kind.IsLambda := by simp [hk']
    have hcol_eq : (sp'.col : ℤ) - 1 = (sp.col : ℤ) - 1 := by
      have hsc2 : sp'.sickCoord = (flipRow sp'.hflip 2, (sp'.col : ℤ) - 1) := by
        first
        | exact SpecialConfig.sickCoord_of_L hk'
        | exact SpecialConfig.sickCoord_of_L2 hk'
        | exact SpecialConfig.sickCoord_of_LP hk'
        | exact SpecialConfig.sickCoord_of_LP2 hk'
      rw [hsc2] at hsc'; have := (Prod.mk.inj hsc').2; dsimp [v] at this; omega
    exact ⟨sp', hm', hkl', by omega⟩

/-- Master two-move assembly theorem producing `AliceRestores (Function.update c vB (some aB))`
by dissolving any newly triggered `.D` configurations via `exists_dissolve_deltas` and checking
only the modified columns `vB.2, vA.2` and local status/special-config obligations. -/
theorem aliceRestores_of_step {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (docs₁ : DoctorMap n) (S₁ : List SpecialConfig)
    (hvd₁ : ValidDoctorMap (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁)
    (hsound₁ : ∀ v, IsSoundVertex docs₁ v →
      InBlock (Function.update (Function.update c vB (some aB)) vA (some aA)) v.2)
    (hS₁ : ∀ sp ∈ S₁,
      sp.Valid (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁ ∨
      DeltaDissolvable (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁ sp)
    (hstatus_old : ∀ (r : Fin 4) (j : Fin n), InBlock c j →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, j) ∨
      IsSoundVertex docs₁ (r, j) ∨ IsSickVertex S₁ (r, j))
    (hstatus_new : ∀ (r : Fin 4) (j : Fin n),
      (j = vB.2 ∨ j = vA.2) → ¬ InBlock c j →
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, j) ∨
      IsSoundVertex docs₁ (r, j) ∨ IsSickVertex S₁ (r, j))
    (hkeep_docs : ∀ (r : Fin 4) (j : Fin n) (x : (Fin 4 × Fin n) × (Fin 4 × Fin n)),
      j ≠ vB.2 → j ≠ vA.2 →
      (IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j ∨
        IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j) →
      docs (r, j) = some x →
      ¬ IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, j) →
      docs₁ (r, j) = some x)
    (hdoc_border : ∀ (r : Fin 4) (j : Fin n), j ≠ vB.2 → j ≠ vA.2 →
      (IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j ∨
        IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j) →
      IsDoctor docs₁ (r, j) → IsDoctor docs (r, j))
    (hrb_mod : ∀ j : Fin n, (j = vB.2 ∨ j = vA.2) →
      IsRightBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ j true)
    (hlb_mod : ∀ j : Fin n, (j = vB.2 ∨ j = vA.2) →
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j →
      HasValidBorderConfig (Function.update (Function.update c vB (some aB)) vA (some aA))
        docs₁ j false)
    (hprop5_mod : ∀ j : Fin n, (j = vB.2 ∨ j = vA.2) →
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j →
      IsBetaBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j false ∨
      IsGammaBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) docs₁ j false ∨
      IsDeltaBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j false ∨
      IsPiBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j false ∨
      (∃ sp ∈ S₁, sp.kind.IsLambda ∧ sp.col = j.val) ∨
      (∃ (hf : Bool) (a : Fin 4),
        colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) (flipRow hf 0) j =
          some a ∧
        colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) (flipRow hf 2) j =
          some a ∧
        colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) (flipRow hf 1) j =
          none ∧
        colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) (flipRow hf 3) j =
          none ∧
        ¬ IsDoctor docs₁ (flipRow hf 1, j) ∧ ¬ IsDoctor docs₁ (flipRow hf 3, j)))
    (hlam_keep : ∀ (j : Fin n), j ≠ vB.2 → j ≠ vA.2 →
      IsLeftBorder (Function.update (Function.update c vB (some aB)) vA (some aA)) j →
      ∀ sp ∈ specials, sp.kind.IsLambda → sp.col = j.val →
        ∃ sp' ∈ S₁, sp'.kind.IsLambda ∧ sp'.col = j.val) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₁ := Function.update c vB (some aB)
  let c₂ := Function.update c₁ vA (some aA)
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := case1_ext_of_two_moves hB hA
  have hagree : ∀ (r : Fin 4) (j : Fin n), j ≠ vB.2 → j ≠ vA.2 → c₂ (r, j) = c (r, j) :=
    fun r j hjB hjA ↦ by
      have h1 : (r, j) ≠ vA := fun h' ↦ hjA (congrArg Prod.snd h')
      have h2 : (r, j) ≠ vB := fun h' ↦ hjB (congrArg Prod.snd h')
      dsimp only [c₂, c₁]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
  obtain ⟨docs₂, specials₂, hvd₂, hval₂, _, hmono₂, hsick₂, hprov₂, hint₂⟩ :=
    exists_dissolve_deltas hvd₁ S₁ hS₁
  have hdoc₂_not_border : ∀ (r : Fin 4) (j : Fin n),
      (ColEmpty c₂ ((j : ℤ) - 1) ∨ ColEmpty c₂ ((j : ℤ) + 1)) →
      IsDoctor docs₂ (r, j) → IsDoctor docs₁ (r, j) := fun r j hemp hd ↦
    (hint₂ (r, j) hd).resolve_right fun ⟨hl, hr⟩ ↦ hemp.elim hl hr
  have hlam₂ : ∀ sp ∈ S₁, sp.kind.IsLambda →
      ∃ sp' ∈ specials₂, sp'.kind.IsLambda ∧ sp'.col = sp.col := fun sp hm hkl ↦
    lambda_survives_dissolve_deltas hsound₁ hS₁ hval₂ hsick₂ hprov₂ hm hkl
  have hlift_status : ∀ v, (IsSafeVertex c₂ v ∨ IsSoundVertex docs₁ v ∨ IsSickVertex S₁ v) →
      IsSafeVertex c₂ v ∨ IsSoundVertex docs₂ v ∨ IsSickVertex specials₂ v := by
    rintro v (hs | hsd | hsk)
    · exact Or.inl hs
    · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsd
      exact Or.inr (Or.inl (by simp [hmono₂ v x hx]))
    · exact hsick₂ v hsk
  refine ⟨vA, aA, docs₂, specials₂, hA, hc₂, hvd₂, ?_, hval₂, ?_, ?_, ?_, ?_,
    fun hn ↦ hext _ _ (h.anchor hn)⟩
  · intro v hv
    rcases hprov₂ v hv with hs1 | ⟨sp, _, hdis, hsc⟩
    · exact hsound₁ v hs1
    · obtain ⟨hk, _, _, b, _, _, _, _, h11, _⟩ := hdis
      rw [SpecialConfig.sickCoord_of_D hk] at hsc
      have hcol : (v.2 : ℤ) = (sp.col : ℤ) + 1 := (Prod.mk.inj hsc).2.symm
      exact Or.inl (not_colEmpty_of_colAt_eq_some (hcol ▸ h11))
  · intro r j hbj
    by_cases hbj0 : InBlock c j
    · exact hlift_status (r, j) (hstatus_old r j hbj0)
    · by_cases hmod : j = vB.2 ∨ j = vA.2
      · exact hlift_status (r, j) (hstatus_new r j hmod hbj0)
      · push Not at hmod
        rcases hbj with hne | ⟨hlast, _, _⟩
        · exfalso; refine hbj0 (Or.inl fun hemp ↦ hne fun r' ↦ ?_)
          rw [colAt_fin c₂, hagree r' j hmod.1 hmod.2, ← colAt_fin c]; exact hemp r'
        · exact Or.inl (isSafeVertex_of_col_border c₂ (Or.inr hlast))
  · intro j hrb
    have hemp : ColEmpty c₂ ((j : ℤ) + stepDir true) := by
      rw [stepDir_true]; exact hrb.2.2.1
    refine HasValidBorderConfig.of_docs_interior hemp hmono₂ hint₂ ?_
    by_cases hmod : j = vB.2 ∨ j = vA.2
    · exact hrb_mod j hmod hrb
    · push Not at hmod
      have hbc₀ : HasValidBorderConfig c docs j true :=
        (isRightBorder_of_ext_ne hext hagree hmod.1 hmod.2 hrb).elim
          (fun hrb0 ↦ h.rightBorder_valid hrb0)
          (fun hsc0 ↦ Or.inl (h.isSingleColBlock_isAlphaBorder hsc0))
      exact hasValidBorderConfig_of_ext_col_eq hc₂ hext h.validDocs hvd₁
        (fun r ↦ hagree r j hmod.1 hmod.2) hemp
        (fun r x ↦ hkeep_docs r j x hmod.1 hmod.2 (Or.inr hrb))
        (fun r ↦ hdoc_border r j hmod.1 hmod.2 (Or.inr hrb)) hbc₀
  · intro j hlb
    have hemp : ColEmpty c₂ ((j : ℤ) + stepDir false) := by
      rw [stepDir_false, ← sub_eq_add_neg]; exact hlb.2.2
    refine HasValidBorderConfig.of_docs_interior hemp hmono₂ hint₂ ?_
    by_cases hmod : j = vB.2 ∨ j = vA.2
    · exact hlb_mod j hmod hlb
    · push Not at hmod
      have hlb0 := isLeftBorder_of_ext_ne hext hagree hmod.1 hmod.2 hlb
      exact hasValidBorderConfig_of_ext_col_eq hc₂ hext h.validDocs hvd₁
        (fun r ↦ hagree r j hmod.1 hmod.2) hemp
        (fun r x ↦ hkeep_docs r j x hmod.1 hmod.2 (Or.inl hlb))
        (fun r ↦ hdoc_border r j hmod.1 hmod.2 (Or.inl hlb)) (h.leftBorder_valid hlb0)
  · intro j hlb
    have hemp_l : ColEmpty c₂ ((j : ℤ) - 1) := hlb.2.2
    by_cases hmod : j = vB.2 ∨ j = vA.2
    · rcases hprop5_mod j hmod hlb with hβ | hγ | hδ | hπ | ⟨sp, hm, hkl, hcol⟩ |
        ⟨hf, a, h0, h2, h1, h3, hd1, hd3⟩
      · exact Or.inl hβ
      · rcases hγ with ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hs, hd⟩
        exact Or.inr (Or.inl ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hs,
          hd.imp (hmono₂ _ _) (hmono₂ _ _)⟩)
      · exact Or.inr (Or.inr (Or.inl hδ))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hπ)))
      · obtain ⟨sp', hm', hkl', hcol'⟩ := hlam₂ sp hm hkl
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sp', hm', hkl', hcol'.trans hcol⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, h0, h2, h1, h3,
          fun h' ↦ hd1 (hdoc₂_not_border _ j (Or.inl hemp_l) h'),
          fun h' ↦ hd3 (hdoc₂_not_border _ j (Or.inl hemp_l) h')⟩))))
    · push Not at hmod
      have hlb0 := isLeftBorder_of_ext_ne hext hagree hmod.1 hmod.2 hlb
      exact leftBorder_prop5_of_ext_col_eq h hc₂ hext hvd₂
        (fun r ↦ hagree r j hmod.1 hmod.2) hlb0 hlb
        (fun r x hd hns ↦ hmono₂ _ _ (hkeep_docs r j x hmod.1 hmod.2 (Or.inl hlb) hd hns))
        (fun r hd ↦ hdoc_border r j hmod.1 hmod.2 (Or.inl hlb)
          (hdoc₂_not_border r j (Or.inl hemp_l) hd))
        (fun sp hm hkl hcol ↦ by
          obtain ⟨sp₁, hm₁, hkl₁, hcol₁⟩ := hlam_keep j hmod.1 hmod.2 hlb sp hm hkl hcol
          obtain ⟨sp₂, hm₂, hkl₂, hcol₂⟩ := hlam₂ sp₁ hm₁ hkl₁
          exact ⟨sp₂, hm₂, hkl₂, hcol₂.trans hcol₁⟩)

/-- General survival lemma for an untouched special configuration `sp ∈ specials` across a proper
extension `c₂` with valid doctor map `docs₁`. -/
lemma specialConfig_survives_of_disjoint {n : ℕ}
    {c c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs docs₁ : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    (hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂)
    (hext : ∀ u x, c u = some x → c₂ u = some x)
    (hkeep : ∀ v x, docs v = some x → ¬ IsSafeVertex c₂ v → docs₁ v = some x)
    (hdoc_emp : ∀ v : Fin 4 × Fin n,
      (ColEmpty c₂ ((v.2 : ℤ) - 1) ∨ ColEmpty c₂ ((v.2 : ℤ) + 1)) →
      IsDoctor docs₁ v → IsDoctor docs v)
    {sp : SpecialConfig} (hm : sp ∈ specials)
    (hmiss : ∀ (r : Fin 4) (j : Fin n), c (r, j) = none → (c₂ (r, j)).isSome →
      ¬ sp.HitsCase1 c (r, j) ∧ ¬ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2))
    (hdoc_delta : sp.kind = .D → ∀ hb : sp.col + 3 < n,
      ¬ ColEmpty c₂ ((sp.col : ℤ) + 3) →
      ¬ IsSafeVertex c₂ (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) →
      ¬ IsSoundVertex docs₁ (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) →
      ¬ IsDoctor docs₁ (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩) ∧
      ¬ IsDoctor docs₁ (flipRow sp.hflip 2, ⟨sp.col + 2, by omega⟩)) :
    sp.Valid c₂ docs₁ ∨ DeltaDissolvable c₂ docs₁ sp ∨
      (sp.kind = .D ∧ ¬ ColEmpty c₂ ((sp.col : ℤ) + 3) ∧ ∃ hb : sp.col + 3 < n,
        IsSafeVertex c₂ (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) ∨
        IsSoundVertex docs₁ (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩)) := by
  have hsp := h.validSpecials hm
  have hnone_pres : ∀ (r : Fin 4) (k : ℤ), colAt c r k = none →
      (∀ (j : Fin n), (j : ℤ) = k → sp.HitsCase1 c (r, j) ∨
        (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2)) →
      colAt c₂ r k = none := fun r k h0 hhit ↦ by
    cases h2 : colAt c₂ r k with
    | none => rfl
    | some x =>
      have hb := colAt_eq_some_imp_bounds h2
      let j : Fin n := ⟨k.toNat, by omega⟩
      have hjv : (j : ℤ) = k := Int.toNat_of_nonneg hb.1
      have hc0 : c (r, j) = none := by rw [← colAt_fin c, hjv]; exact h0
      have hc2 : (c₂ (r, j)).isSome := by rw [← colAt_fin c₂, hjv, h2]; rfl
      have hm' := hmiss r j hc0 hc2
      exact False.elim ((hhit j hjv).elim hm'.1 hm'.2)
  cases hk : sp.kind
  · rw [SpecialConfig.valid_D_iff hk] at hsp ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3, hd0, hd2⟩ := hsp
    have hhit12 : ∀ (r : Fin 4) (k : ℤ), (k = (sp.col : ℤ) + 1 ∨ k = (sp.col : ℤ) + 2) →
        ∀ j : Fin n, (j : ℤ) = k →
          sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r k hk12 j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_D_iff hk).mpr (hjv.symm ▸ hk12))
    have h0' := colAt_mono hext h0; have h2' := colAt_mono hext h2
    have h01' := hnone_pres _ _ h01 (hhit12 _ _ (Or.inl rfl))
    have h11' := colAt_mono hext h11
    have h21' := hnone_pres _ _ h21 (hhit12 _ _ (Or.inl rfl))
    have h31' := hnone_pres _ _ h31 (hhit12 _ _ (Or.inl rfl))
    have h02' := hnone_pres _ _ h02 (hhit12 _ _ (Or.inr rfl))
    have h12' := colAt_mono hext h12
    have h22' := hnone_pres _ _ h22 (hhit12 _ _ (Or.inr rfl))
    have h32' := colAt_mono hext h32
    by_cases he3' : ColEmpty c₂ ((sp.col : ℤ) + 3)
    · refine Or.inl ⟨hb, a, b, hab, h0', h2', h01', h11', h21', h31', h02', h12', h22', h32',
        he3', ?_, ?_⟩
      · intro hd; exact hd0 (hdoc_emp _ (Or.inr (by simpa [Nat.cast_add, add_assoc] using he3')) hd)
      · intro hd; exact hd2 (hdoc_emp _ (Or.inr (by simpa [Nat.cast_add, add_assoc] using he3')) hd)
    · by_cases hdone : IsSafeVertex c₂ (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) ∨
          IsSoundVertex docs₁ (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, he3', hb, hdone⟩)
      · push Not at hdone
        obtain ⟨hnd31, hnd22⟩ := hdoc_delta hk hb he3' hdone.1 hdone.2
        exact Or.inr (Or.inl ⟨hk, hb, a, b, hab, h0', h2', h01', h11', h21', h31',
          h02', h12', h22', h32', he3', hnd31, hnd22⟩)
  · rw [SpecialConfig.valid_DP_iff hk] at hsp ⊢
    obtain ⟨hb, a, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, h22, h32, h13, hd0, hd1⟩ := hsp
    have hd_cases := stepDir_eq_cases sp.isRight
    have hjPrev_lt : ((sp.col : ℤ) - stepDir sp.isRight).toNat < n := by omega
    have hj0_lt : sp.col < n := by rcases hd_cases with h' | h' <;> omega
    have hj1_lt : ((sp.col : ℤ) + stepDir sp.isRight).toNat < n := by
      rcases hd_cases with h' | h' <;> omega
    have hj2_lt : ((sp.col : ℤ) + 2 * stepDir sp.isRight).toNat < n := by
      rcases hd_cases with h' | h' <;> omega
    let jPrev : Fin n := ⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, hjPrev_lt⟩
    let j0 : Fin n := ⟨sp.col, hj0_lt⟩
    let j1 : Fin n := ⟨((sp.col : ℤ) + stepDir sp.isRight).toNat, hj1_lt⟩
    let j2 : Fin n := ⟨((sp.col : ℤ) + 2 * stepDir sp.isRight).toNat, hj2_lt⟩
    have hjPrev_v : (jPrev : ℤ) = (sp.col : ℤ) - stepDir sp.isRight := Int.toNat_of_nonneg hb.1
    have hj0_v : (j0 : ℤ) = (sp.col : ℤ) := rfl
    have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight :=
      Int.toNat_of_nonneg (by rcases hd_cases with h' | h' <;> omega)
    have hj2_v : (j2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight :=
      Int.toNat_of_nonneg (by rcases hd_cases with h' | h' <;> omega)
    have hhit : ∀ r k, ((r = flipRow sp.hflip 1 ∧ k = (sp.col : ℤ) - stepDir sp.isRight) ∨
        k = (sp.col : ℤ) ∨ k = (sp.col : ℤ) + stepDir sp.isRight ∨
        k = (sp.col : ℤ) + 2 * stepDir sp.isRight) →
        ∀ j : Fin n, (j : ℤ) = k →
          sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun _ _ hk' _ hjv ↦
        Or.inl ((SpecialConfig.hitsCase1_DP_iff hk).mpr (by simpa [hjv] using hk'))
    have hm1' := hnone_pres _ _ hm1 (hhit _ _ (Or.inl ⟨rfl, rfl⟩))
    have h1' := hnone_pres _ _ h1 (hhit _ _ (Or.inr (Or.inl rfl)))
    have h2' := hnone_pres _ _ h2 (hhit _ _ (Or.inr (Or.inl rfl)))
    have h01' := hnone_pres _ _ h01 (hhit _ _ (Or.inr (Or.inr (Or.inl rfl))))
    have h11' := hnone_pres _ _ h11 (hhit _ _ (Or.inr (Or.inr (Or.inl rfl))))
    have h31' := hnone_pres _ _ h31 (hhit _ _ (Or.inr (Or.inr (Or.inl rfl))))
    have h12' := hnone_pres _ _ h12 (hhit _ _ (Or.inr (Or.inr (Or.inr rfl))))
    have h22' := hnone_pres _ _ h22 (hhit _ _ (Or.inr (Or.inr (Or.inr rfl))))
    have h32' := hnone_pres _ _ h32 (hhit _ _ (Or.inr (Or.inr (Or.inr rfl))))
    have hns_j0 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j0) := by
      refine not_isSafeVertex_of_three_uncol (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
        (by rcases hd_cases with h' | h' <;> omega) (by rcases hd_cases with h' | h' <;> omega)
        (by rw [← colAt_fin c₂]; exact h1')
        (w₁ := (flipRow sp.hflip 2, j0)) (w₂ := (flipRow sp.hflip 1, jPrev))
        (w₃ := (flipRow sp.hflip 1, j1))
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (boxProd_adj_left.mpr (case1_adj_flipRow_12 sp.hflip))
        (boxProd_adj_horiz_dir _ sp.isRight (Or.inr (by omega)))
        (boxProd_adj_horiz_dir _ sp.isRight (Or.inl (by omega)))
        (by rw [← colAt_fin c₂]; exact h2')
        (by rw [← colAt_fin c₂, hjPrev_v]; exact hm1')
        (by rw [← colAt_fin c₂, hj1_v]; exact h11')
    have hns_j1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j1) := by
      refine not_isSafeVertex_of_three_uncol (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
        (by rcases hd_cases with h' | h' <;> omega) (by rcases hd_cases with h' | h' <;> omega)
        (by rw [← colAt_fin c₂, hj1_v]; exact h11')
        (w₁ := (flipRow sp.hflip 0, j1)) (w₂ := (flipRow sp.hflip 1, j0))
        (w₃ := (flipRow sp.hflip 1, j2))
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
        (boxProd_adj_horiz_dir _ sp.isRight (Or.inr (by omega)))
        (boxProd_adj_horiz_dir _ sp.isRight (Or.inl (by omega)))
        (by rw [← colAt_fin c₂, hj1_v]; exact h01')
        (by rw [← colAt_fin c₂]; exact h1')
        (by rw [← colAt_fin c₂, hj2_v]; exact h12')
    exact Or.inl ⟨hb, a, colAt_mono hext hm2, hm1', hsafe.mono hc₂ hext,
      colAt_mono hext h0, colAt_mono hext h3, h1', h2', h01', h11', colAt_mono hext h21, h31',
      colAt_mono hext h02, h12', h22', h32', colAt_mono hext h13,
      hd0.imp (fun hd ↦ hkeep _ _ hd hns_j0) (fun hd ↦ hkeep _ _ hd hns_j0),
      hd1.imp (fun hd ↦ hkeep _ _ hd hns_j1) (fun hd ↦ hkeep _ _ hd hns_j1)⟩
  · rw [SpecialConfig.valid_DP2_iff hk] at hsp ⊢
    obtain ⟨hb, a, b, hab, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, hd0⟩ := hsp
    have hd_cases := stepDir_eq_cases sp.isRight
    have hjPrev_lt : ((sp.col : ℤ) - stepDir sp.isRight).toNat < n := by omega
    have hj0_lt : sp.col < n := by rcases hd_cases with h' | h' <;> omega
    have hj1_lt : ((sp.col : ℤ) + stepDir sp.isRight).toNat < n := by
      rcases hd_cases with h' | h' <;> omega
    let jPrev : Fin n := ⟨((sp.col : ℤ) - stepDir sp.isRight).toNat, hjPrev_lt⟩
    let j0 : Fin n := ⟨sp.col, hj0_lt⟩
    let j1 : Fin n := ⟨((sp.col : ℤ) + stepDir sp.isRight).toNat, hj1_lt⟩
    have hjPrev_v : (jPrev : ℤ) = (sp.col : ℤ) - stepDir sp.isRight := Int.toNat_of_nonneg hb.1
    have hj0_v : (j0 : ℤ) = (sp.col : ℤ) := rfl
    have hj1_v : (j1 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight :=
      Int.toNat_of_nonneg (by rcases hd_cases with h' | h' <;> omega)
    have hhit : ∀ r k, ((r = flipRow sp.hflip 1 ∧ k = (sp.col : ℤ) - stepDir sp.isRight) ∨
        k = (sp.col : ℤ) ∨ k = (sp.col : ℤ) + stepDir sp.isRight) →
        ∀ j : Fin n, (j : ℤ) = k →
          sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun _ _ hk' _ hjv ↦
        Or.inl ((SpecialConfig.hitsCase1_DP2_iff hk).mpr (by simpa [hjv] using hk'))
    have hm1' := hnone_pres _ _ hm1 (hhit _ _ (Or.inl ⟨rfl, rfl⟩))
    have h1' := hnone_pres _ _ h1 (hhit _ _ (Or.inr (Or.inl rfl)))
    have h2' := hnone_pres _ _ h2 (hhit _ _ (Or.inr (Or.inl rfl)))
    have h01' := hnone_pres _ _ h01 (hhit _ _ (Or.inr (Or.inr rfl)))
    have h11' := hnone_pres _ _ h11 (hhit _ _ (Or.inr (Or.inr rfl)))
    have h31' := hnone_pres _ _ h31 (hhit _ _ (Or.inr (Or.inr rfl)))
    have hns_j0 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j0) := by
      refine not_isSafeVertex_of_three_uncol (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
        (by rcases hd_cases with h' | h' <;> omega) (by rcases hd_cases with h' | h' <;> omega)
        (by rw [← colAt_fin c₂]; exact h1')
        (w₁ := (flipRow sp.hflip 2, j0)) (w₂ := (flipRow sp.hflip 1, jPrev))
        (w₃ := (flipRow sp.hflip 1, j1))
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (fun h' ↦ by
          have := congrArg Fin.val (Prod.mk.inj h').2; rcases hd_cases with d' | d' <;> omega)
        (boxProd_adj_left.mpr (case1_adj_flipRow_12 sp.hflip))
        (boxProd_adj_horiz_dir _ sp.isRight (Or.inr (by omega)))
        (boxProd_adj_horiz_dir _ sp.isRight (Or.inl (by omega)))
        (by rw [← colAt_fin c₂]; exact h2')
        (by rw [← colAt_fin c₂, hjPrev_v]; exact hm1')
        (by rw [← colAt_fin c₂, hj1_v]; exact h11')
    exact Or.inl ⟨hb, a, b, hab, colAt_mono hext hm2, hm1', hsafe.mono hc₂ hext,
      colAt_mono hext h0, colAt_mono hext h3, h1', h2', h01', h11', colAt_mono hext h21, h31',
      colAt_mono hext h02, colAt_mono hext h12,
      hd0.imp (fun hd ↦ hkeep _ _ hd hns_j0) (fun hd ↦ hkeep _ _ hd hns_j0)⟩
  · rw [SpecialConfig.valid_L_iff hk] at hsp ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, e, heb, hp1⟩ := hsp
    have hkl : sp.kind.IsLambda := by simp [hk]
    have hhit_j : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_L_iff hk).mpr (Or.inl hjv))
    have hhit_m1 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) - 1 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_L_iff hk).mpr (Or.inr (Or.inl hjv)))
    have hhit_m2 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) - 2 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun _ _ hjv ↦ Or.inr ⟨hkl, hjv⟩
    have hemp' : ColEmpty c₂ ((sp.col : ℤ) - 1) := fun r ↦ hnone_pres r _ (hemp r) (hhit_m1 r)
    exact Or.inl ⟨hb, a, b, hab, colAt_mono hext h0, colAt_mono hext h2, colAt_mono hext h3,
      hnone_pres _ _ h1 (hhit_j _), hemp', colAt_mono hext hm1, colAt_mono hext hm3,
      fun h' ↦ hd1 (hdoc_emp _ (Or.inl hemp') h'),
      fun h' ↦ hd0 (hdoc_emp _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) h'),
      fun h' ↦ hd2 (hdoc_emp _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) h'),
      hnone_pres _ _ hm0 (hhit_m2 _), hnone_pres _ _ hm2 (hhit_m2 _), e, heb, colAt_mono hext hp1⟩
  · rw [SpecialConfig.valid_L2_iff hk] at hsp ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, e, heb, hp1⟩ := hsp
    have hkl : sp.kind.IsLambda := by simp [hk]
    have hhit_j : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_L2_iff hk).mpr (Or.inl hjv))
    have hhit_m1 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) - 1 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_L2_iff hk).mpr (Or.inr (Or.inl hjv)))
    have hhit_m2 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) - 2 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun _ _ hjv ↦ Or.inr ⟨hkl, hjv⟩
    have hemp' : ColEmpty c₂ ((sp.col : ℤ) - 1) := fun r ↦ hnone_pres r _ (hemp r) (hhit_m1 r)
    exact Or.inl ⟨hb, a, b, hab, colAt_mono hext h0, colAt_mono hext h2, colAt_mono hext h3,
      hnone_pres _ _ h1 (hhit_j _), hemp', colAt_mono hext hm1, colAt_mono hext hm3,
      fun h' ↦ hd1 (hdoc_emp _ (Or.inl hemp') h'),
      fun h' ↦ hd0 (hdoc_emp _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) h'),
      fun h' ↦ hd2 (hdoc_emp _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) h'),
      not_colEmpty_of_ext hext hne3,
      hcol2.imp
        (fun ⟨hm0, e', hea, hm2⟩ ↦ ⟨hnone_pres _ _ hm0 (hhit_m2 _), e', hea, colAt_mono hext hm2⟩)
        (fun ⟨hm2, e', hea, hm0⟩ ↦ ⟨hnone_pres _ _ hm2 (hhit_m2 _), e', hea, colAt_mono hext hm0⟩),
      e, heb, colAt_mono hext hp1⟩
  · rw [SpecialConfig.valid_LP_iff hk] at hsp ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := hsp
    have hkl : sp.kind.IsLambda := by simp [hk]
    have hhit_p1 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) + 1 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_LP_iff hk).mpr (Or.inl hjv))
    have hhit_j : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_LP_iff hk).mpr (Or.inr (Or.inl hjv)))
    have hhit_m1 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) - 1 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_LP_iff hk).mpr (Or.inr (Or.inr (Or.inl hjv))))
    have hhit_m2 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) - 2 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun _ _ hjv ↦ Or.inr ⟨hkl, hjv⟩
    have h1' := hnone_pres _ _ h1 (hhit_j _)
    have hemp' : ColEmpty c₂ ((sp.col : ℤ) - 1) := fun r ↦ hnone_pres r _ (hemp r) (hhit_m1 r)
    have hp0' := hnone_pres _ _ hp0 (hhit_p1 _)
    have hp1' := hnone_pres _ _ hp1 (hhit_p1 _)
    have hp2' := hnone_pres _ _ hp2 (hhit_p1 _)
    let j0 : Fin n := ⟨sp.col, by omega⟩
    let j1 : Fin n := ⟨sp.col + 1, by omega⟩
    have hns_j1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j1) := by
      refine not_isSafeVertex_of_three_uncol (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
        (by dsimp [j1]; omega) (by dsimp [j1]; omega)
        (by rw [← colAt_fin c₂]; simpa [j1, Nat.cast_add] using hp1')
        (w₁ := (flipRow sp.hflip 0, j1)) (w₂ := (flipRow sp.hflip 2, j1))
        (w₃ := (flipRow sp.hflip 1, j0))
        (fun h' ↦ by have := (flipRow_inj sp.hflip).mp (Prod.mk.inj h').1; simp at this)
        (fun h' ↦ by have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0, j1] at this; omega)
        (fun h' ↦ by have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0, j1] at this; omega)
        (boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
        (boxProd_adj_left.mpr (case1_adj_flipRow_12 sp.hflip))
        (boxProd_adj_horiz_step _ (Or.inr (by dsimp [j0, j1]; omega)))
        (by rw [← colAt_fin c₂]; simpa [j1, Nat.cast_add] using hp0')
        (by rw [← colAt_fin c₂]; simpa [j1, Nat.cast_add] using hp2')
        (by rw [← colAt_fin c₂]; exact h1')
    exact Or.inl ⟨hb, a, b, hab, colAt_mono hext h0, colAt_mono hext h2, colAt_mono hext h3,
      h1', hemp', colAt_mono hext hm1, colAt_mono hext hm3,
      fun h' ↦ hd1 (hdoc_emp _ (Or.inl hemp') h'),
      fun h' ↦ hd0 (hdoc_emp _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) h'),
      fun h' ↦ hd2 (hdoc_emp _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) h'),
      hnone_pres _ _ hm0 (hhit_m2 _), hnone_pres _ _ hm2 (hhit_m2 _),
      hp0', hp1', hp2', colAt_mono hext hp3, hsafe.mono hc₂ hext,
      hdocs1.imp (fun hd ↦ hkeep _ _ hd hns_j1) (fun hd ↦ hkeep _ _ hd hns_j1)⟩
  · rw [SpecialConfig.valid_LP2_iff hk] at hsp ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := hsp
    have hkl : sp.kind.IsLambda := by simp [hk]
    have hhit_p1 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) + 1 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_LP2_iff hk).mpr (Or.inl hjv))
    have hhit_j : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_LP2_iff hk).mpr (Or.inr (Or.inl hjv)))
    have hhit_m1 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) - 1 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun r j hjv ↦ Or.inl ((SpecialConfig.hitsCase1_LP2_iff hk).mpr (Or.inr (Or.inr (Or.inl hjv))))
    have hhit_m2 : ∀ r (j : Fin n), (j : ℤ) = (sp.col : ℤ) - 2 →
        sp.HitsCase1 c (r, j) ∨ (sp.kind.IsLambda ∧ (j : ℤ) = (sp.col : ℤ) - 2) :=
      fun _ _ hjv ↦ Or.inr ⟨hkl, hjv⟩
    have h1' := hnone_pres _ _ h1 (hhit_j _)
    have hemp' : ColEmpty c₂ ((sp.col : ℤ) - 1) := fun r ↦ hnone_pres r _ (hemp r) (hhit_m1 r)
    have hp0' := hnone_pres _ _ hp0 (hhit_p1 _)
    have hp1' := hnone_pres _ _ hp1 (hhit_p1 _)
    have hp2' := hnone_pres _ _ hp2 (hhit_p1 _)
    let j0 : Fin n := ⟨sp.col, by omega⟩
    let j1 : Fin n := ⟨sp.col + 1, by omega⟩
    have hns_j1 : ¬ IsSafeVertex c₂ (flipRow sp.hflip 1, j1) := by
      refine not_isSafeVertex_of_three_uncol (flipRow_eq_one_or_two sp.hflip (Or.inl rfl))
        (by dsimp [j1]; omega) (by dsimp [j1]; omega)
        (by rw [← colAt_fin c₂]; simpa [j1, Nat.cast_add] using hp1')
        (w₁ := (flipRow sp.hflip 0, j1)) (w₂ := (flipRow sp.hflip 2, j1))
        (w₃ := (flipRow sp.hflip 1, j0))
        (fun h' ↦ by have := (flipRow_inj sp.hflip).mp (Prod.mk.inj h').1; simp at this)
        (fun h' ↦ by have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0, j1] at this; omega)
        (fun h' ↦ by have := congrArg Fin.val (Prod.mk.inj h').2; dsimp [j0, j1] at this; omega)
        (boxProd_adj_left.mpr (adj_flipRow_10 sp.hflip))
        (boxProd_adj_left.mpr (case1_adj_flipRow_12 sp.hflip))
        (boxProd_adj_horiz_step _ (Or.inr (by dsimp [j0, j1]; omega)))
        (by rw [← colAt_fin c₂]; simpa [j1, Nat.cast_add] using hp0')
        (by rw [← colAt_fin c₂]; simpa [j1, Nat.cast_add] using hp2')
        (by rw [← colAt_fin c₂]; exact h1')
    exact Or.inl ⟨hb, a, b, hab, colAt_mono hext h0, colAt_mono hext h2, colAt_mono hext h3,
      h1', hemp', colAt_mono hext hm1, colAt_mono hext hm3,
      fun h' ↦ hd1 (hdoc_emp _ (Or.inl hemp') h'),
      fun h' ↦ hd0 (hdoc_emp _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) h'),
      fun h' ↦ hd2 (hdoc_emp _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega])) h'),
      not_colEmpty_of_ext hext hne3,
      hcol2.imp
        (fun ⟨hm0, e', hea, hm2⟩ ↦ ⟨hnone_pres _ _ hm0 (hhit_m2 _), e', hea, colAt_mono hext hm2⟩)
        (fun ⟨hm2, e', hea, hm0⟩ ↦ ⟨hnone_pres _ _ hm2 (hhit_m2 _), e', hea, colAt_mono hext hm0⟩),
      hp0', hp1', hp2', colAt_mono hext hp3, hsafe.mono hc₂ hext,
      hdocs1.imp (fun hd ↦ hkeep _ _ hd hns_j1) (fun hd ↦ hkeep _ _ hd hns_j1)⟩

end BorderAndSpecialFrame

end Papers.arxiv_2412_17668
