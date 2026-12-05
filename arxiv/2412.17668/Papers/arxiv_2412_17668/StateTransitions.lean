module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Configurations

import Mathlib.Tactic.FinCases

/-!
# Grid State Transitions, Doctor Non-Membership, and Frame Preservation

Reusable transition infrastructure for Alice's winning $4$-coloring strategy on $P_4 \square P_n$
(`arXiv:2412.17668v1`, Section 3): `AliceRestores`, `ValidGridState` projections, directional
border geometry, single-column block characterization, doctor non-membership theorems on empty
columns and borders, rotated safe-vertex constructors, doctor-map update lemmas, and automatic
dissolution of $\Delta$ configurations when their adjacent empty column becomes occupied.

## Main declarations

- Target predicate and projections: `AliceRestores`, `IsBorderInDir`, `ValidGridState.proper`,
  `ValidGridState.validDocs`, `ValidGridState.sound_inBlock`, `ValidGridState.validSpecials`,
  `ValidGridState.block_status`, `ValidGridState.rightBorder_valid`,
  `ValidGridState.leftBorder_valid`, `ValidGridState.border_valid`,
  `ValidGridState.leftBorder_prop5`, `ValidGridState.anchor`
- Boundary and single-column geometry: `ValidGridState.not_colEmpty_zero`,
  `IsLeftBorder.not_colEmpty`, `IsRightBorder.not_colEmpty`,
  `ValidGridState.two_le_of_isLeftBorder`, `ValidGridState.three_le_of_isFreeLeftBorder`,
  `ValidGridState.border_step_bounds`, `ValidGridState.isSingleColBlock_alpha`,
  `ValidGridState.hasValidBorderConfig_of_adj_empty`,
  `ValidGridState.hasValidBorderConfig_across_empty`
- Doctor non-membership and safe-vertex constructors: `ValidGridState.not_isDoctor_of_neighbors`,
  `ValidGridState.not_isDoctor_of_not_inBlock`, `ValidGridState.not_isDoctor_of_beta`,
  `ValidGridState.not_isDoctor_of_delta`, `ValidGridState.not_isDoctor_of_pi`,
  `ValidDoctorMap.not_isDoctor_cleanDocs_of_safe_patient`,
  `ValidDoctorMap.not_isDoctor_update_none_of_patient`, `isSafeVertex_or_sound_cleanDocs`,
  `isSafeVertex_of_flip_row`, `isSafeVertex_of_flip_vert`, `isSafeVertex_of_flip_vert_two`,
  `isSafeVertex_of_flip_horiz`, `isSafeVertex_of_flip_corner`
- Frame preservation and $\Delta$ dissolution: `isLeftBorder_of_ext_ne`,
  `isRightBorder_of_ext_ne`, `SpecialConfig.Valid.of_docs_interior`,
  `HasValidBorderConfig.of_docs_interior`, `DeltaDissolvable`, `exists_dissolve_deltas`

## Source correspondence

Supports the proof of Theorem 1 in `arXiv:2412.17668v1`, Section 3 (`Graph coloring game in
P_4 × P_n`), capturing the recurring border, doctor, and special-configuration invariants used
across Cases 1, 2, and 3.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph
open scoped Finset

/-! ### 1. Target Predicate, Projections, and Border Geometry -/

section ProjectionsAndGeometry

/-- Existential witness that from partial coloring `c₁` (immediately after Bob's move), Alice has
a legal color move `(vA, aA)` restoring `ValidGridState` for some `(docs₂, specials₂)`. -/
def AliceRestores {n : ℕ} (c₁ : Fin 4 × Fin n → Option (Fin 4)) : Prop :=
  ∃ (vA : Fin 4 × Fin n) (aA : Fin 4) (docs₂ : DoctorMap n) (specials₂ : List SpecialConfig),
    (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA aA ∧
    ValidGridState (Function.update c₁ vA (some aA)) docs₂ specials₂

lemma aliceRestores_iff {n : ℕ} (c₁ : Fin 4 × Fin n → Option (Fin 4)) :
    AliceRestores c₁ ↔
      ∃ (vA : Fin 4 × Fin n) (aA : Fin 4) (docs₂ : DoctorMap n) (specials₂ : List SpecialConfig),
        (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ vA aA ∧
        ValidGridState (Function.update c₁ vA (some aA)) docs₂ specials₂ := Iff.rfl

/-- Column `j` is a right border if `isRight = true`, and a left border if `isRight = false`. -/
def IsBorderInDir {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n)
    (isRight : Bool) : Prop :=
  if isRight then IsRightBorder c j else IsLeftBorder c j

@[simp] lemma isBorderInDir_true {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n) :
    IsBorderInDir c j true ↔ IsRightBorder c j := Iff.rfl

@[simp] lemma isBorderInDir_false {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (j : Fin n) :
    IsBorderInDir c j false ↔ IsLeftBorder c j := Iff.rfl

lemma ValidGridState.proper {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials) :
    (pathGraph 4 □ pathGraph n).IsProperPartialColoring c := h.1

lemma ValidGridState.validDocs {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials) :
    ValidDoctorMap c docs := h.2.1

lemma ValidGridState.sound_inBlock {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials) {v : Fin 4 × Fin n}
    (hs : IsSoundVertex docs v) : InBlock c v.2 := h.2.2.1 v hs

lemma ValidGridState.validSpecials {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hsp : sp ∈ specials) : sp.Valid c docs := h.2.2.2.1 sp hsp

lemma ValidGridState.block_status {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials) (r : Fin 4) {j : Fin n}
    (hb : InBlock c j) :
    IsSafeVertex c (r, j) ∨ IsSoundVertex docs (r, j) ∨ IsSickVertex specials (r, j) :=
  h.2.2.2.2.1 r j hb

lemma ValidGridState.rightBorder_valid {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} (hj : IsRightBorder c j) : HasValidBorderConfig c docs j true :=
  h.2.2.2.2.2.1 j hj

lemma ValidGridState.leftBorder_valid {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} (hj : IsLeftBorder c j) : HasValidBorderConfig c docs j false :=
  h.2.2.2.2.2.2.1 j hj

lemma ValidGridState.border_valid {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} {isRight : Bool} (hj : IsBorderInDir c j isRight) :
    HasValidBorderConfig c docs j isRight := by
  cases isRight
  · exact h.leftBorder_valid hj
  · exact h.rightBorder_valid hj

lemma ValidGridState.leftBorder_prop5 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} (hj : IsLeftBorder c j) :
    IsBetaBorder c j false ∨ IsGammaBorder c docs j false ∨
      IsDeltaBorder c j false ∨ IsPiBorder c j false ∨
      (∃ sp ∈ specials, sp.kind.IsLambda ∧ sp.col = j.val) ∨
      (∃ (hf : Bool) (a : Fin 4),
        colAt c (flipRow hf 0) j = some a ∧ colAt c (flipRow hf 2) j = some a ∧
        colAt c (flipRow hf 1) j = none ∧ colAt c (flipRow hf 3) j = none ∧
        ¬ IsDoctor docs (flipRow hf 1, j) ∧ ¬ IsDoctor docs (flipRow hf 3, j)) :=
  h.2.2.2.2.2.2.2.1 j hj

lemma ValidGridState.anchor {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials) (hn : 0 < n) :
    c (2, ⟨0, hn⟩) = some 0 := h.2.2.2.2.2.2.2.2 hn

lemma ValidGridState.not_colEmpty_zero {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    (hn : 0 < n) : ¬ ColEmpty c 0 := by
  have h20 : colAt c 2 (0 : ℤ) = some 0 := by
    have ha := h.anchor hn; rw [colAt_of_bounds c 2 (le_refl 0) (by omega)]; exact ha
  exact not_colEmpty_of_colAt_eq_some h20

lemma IsLeftBorder.not_colEmpty {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (hj : IsLeftBorder c j) : ¬ ColEmpty c j :=
  hj.1.elim id fun ⟨_, _, hprev⟩ ↦ False.elim (hprev hj.2.2)

lemma IsRightBorder.not_colEmpty {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (hj : IsRightBorder c j) : ¬ ColEmpty c j :=
  hj.1.elim id fun ⟨hlast, _, _⟩ ↦ by have := hj.2.1; omega

lemma IsBorderInDir.not_colEmpty {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    {isRight : Bool} (hj : IsBorderInDir c j isRight) : ¬ ColEmpty c j := by
  cases isRight
  · exact IsLeftBorder.not_colEmpty hj
  · exact IsRightBorder.not_colEmpty hj

lemma ValidGridState.two_le_of_isLeftBorder {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} (hj : IsLeftBorder c j) : 2 ≤ j.val := by
  have h0 : ¬ ColEmpty c 0 := h.not_colEmpty_zero (Nat.zero_lt_of_lt j.isLt)
  have hpos := hj.2.1
  by_contra hlt
  have hj1 : j.val = 1 := by omega
  have hemp : ColEmpty c 0 := by
    have := hj.2.2; rwa [show (j : ℤ) - 1 = 0 by omega] at this
  exact h0 hemp

lemma ValidGridState.three_le_of_isFreeLeftBorder {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} (hj : IsLeftBorder c j) (hfree : IsFreeBorder c j false) : 3 ≤ j.val := by
  have h2 := h.two_le_of_isLeftBorder hj
  have h0 : ¬ ColEmpty c 0 := h.not_colEmpty_zero (by omega)
  by_contra hlt
  have hj2 : j.val = 2 := by omega
  have hemp : ColEmpty c 0 := by
    have := hfree.2.2.2.2.2
    simp only [stepDir_false] at this
    rwa [show (j : ℤ) + 2 * (-1) = 0 by omega] at this
  exact h0 hemp

/-- Every border `j` facing `isRight` has both `j + d` and `j + 2d` strictly in `[0, n)` with
`j + d` empty; if it is not free then `j + 2d` is nonempty; and if it is a free left border then
`j - 3 ≥ 0`. -/
lemma ValidGridState.border_step_bounds {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} {isRight : Bool} (hj : IsBorderInDir c j isRight) :
    let d := stepDir isRight
    (0 ≤ (j : ℤ) + d ∧ (j : ℤ) + d < n) ∧
    (0 ≤ (j : ℤ) + 2 * d ∧ (j : ℤ) + 2 * d < n) ∧
    ColEmpty c ((j : ℤ) + d) ∧
    (¬ IsFreeBorder c j isRight → ¬ ColEmpty c ((j : ℤ) + 2 * d)) ∧
    (IsFreeBorder c j isRight → isRight = false → 0 ≤ (j : ℤ) + 3 * d) := by
  cases isRight
  · have h2 := h.two_le_of_isLeftBorder hj
    have hemp : ColEmpty c ((j : ℤ) + stepDir false) := by
      simpa [stepDir_false, sub_eq_add_neg] using hj.2.2
    refine ⟨⟨by simp; omega, by simp; omega⟩,
      ⟨by simp; omega, by simp; omega⟩, hemp, ?_, ?_⟩
    · intro hnf hemp2
      exact hnf ⟨by simp; omega, by simp; omega,
        by simp; omega, by simp; omega, hemp, hemp2⟩
    · intro hfree _
      have h3 := h.three_le_of_isFreeLeftBorder hj hfree
      simp; omega
  · have h2 := hj.2.1
    have hemp : ColEmpty c ((j : ℤ) + stepDir true) := by simpa [stepDir_true] using hj.2.2.1
    refine ⟨⟨by simp; omega, by simp; omega⟩,
      ⟨by simp; omega, by simp; omega⟩, hemp, ?_, fun _ hc ↦ by cases hc⟩
    intro hnf hemp2
    exact hnf ⟨by simp; omega, by simp; omega,
      by simp; omega, by simp; omega, hemp, hemp2⟩

/-- In a `ValidGridState`, every single-column block `j` is in Configuration $\alpha$ with two
uncolored non-doctor vertices. -/
lemma ValidGridState.isSingleColBlock_alpha {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} (hs : IsSingleColBlock c j) :
    ∃ (hf : Bool) (a : Fin 4),
      colAt c (flipRow hf 0) j = some a ∧ colAt c (flipRow hf 2) j = some a ∧
      colAt c (flipRow hf 1) j = none ∧ colAt c (flipRow hf 3) j = none ∧
      ¬ IsDoctor docs (flipRow hf 1, j) ∧ ¬ IsDoctor docs (flipRow hf 3, j) := by
  have hemp_next : ColEmpty c ((j : ℤ) + 1) := by
    by_cases hlt : j.val + 1 < n
    · have hnb := hs.2 hlt
      by_contra hne
      exact hnb (Or.inl (by simpa [Nat.cast_add, Nat.cast_one] using hne))
    · exact colEmpty_of_ge c (by omega)
  have hnext_none : ∀ r : Fin 4, colAt c r ((j : ℤ) - stepDir false) = none := fun r ↦ by
    simpa [stepDir_false] using hemp_next r
  rcases h.leftBorder_prop5 hs.1 with hbeta | hgamma | hdelta | hpi | hlam | halpha
  · rcases hbeta with ⟨hf, a, _, _, hprev | ⟨hc, _⟩⟩
    · rw [hnext_none] at hprev; cases hprev
    · cases hc
  · rcases hgamma with ⟨_, hf, a, _, _, _, _, hm2, _⟩
    rw [hnext_none] at hm2; cases hm2
  · rcases hdelta with ⟨hf, a, b, _, _, _, _, hm2⟩
    rw [hnext_none] at hm2; cases hm2
  · rcases hpi with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hne⟩
    exact False.elim (hne fun r ↦ hnext_none r)
  · rcases hlam with ⟨sp, hmem, hkind, hcol⟩
    have hv := h.validSpecials hmem
    have hcolz : (sp.col : ℤ) = (j : ℤ) := by omega
    cases hk : sp.kind <;> rw [hk] at hkind
    · exact absurd hkind SpecialKind.isLambda_D
    · exact absurd hkind SpecialKind.isLambda_DP
    · exact absurd hkind SpecialKind.isLambda_DP2
    · rw [SpecialConfig.valid_L_iff hk] at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, e, _, hp1⟩ := hv
      rw [hcolz] at hp1; have := hemp_next (flipRow sp.hflip 1); rw [this] at hp1; cases hp1
    · rw [SpecialConfig.valid_L2_iff hk] at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1⟩ := hv
      rw [hcolz] at hp1; have := hemp_next (flipRow sp.hflip 1); rw [this] at hp1; cases hp1
    · rw [SpecialConfig.valid_LP_iff hk] at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp3, _⟩ := hv
      rw [hcolz] at hp3; have := hemp_next (flipRow sp.hflip 3); rw [this] at hp3; cases hp3
    · rw [SpecialConfig.valid_LP2_iff hk] at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp3, _, _⟩ := hv
      rw [hcolz] at hp3; have := hemp_next (flipRow sp.hflip 3); rw [this] at hp3; cases hp3
  · exact halpha

lemma ValidGridState.isSingleColBlock_isAlphaBorder {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} (hs : IsSingleColBlock c j) : IsAlphaBorder c docs j := by
  obtain ⟨hf, a, h0, h2, h1, h3, hd1, hd3⟩ := h.isSingleColBlock_alpha hs
  exact ⟨hf, a, h0, h2, hd1, hd3, fun b hb ↦ by rw [h1] at hb; cases hb⟩

/-- Any nonempty column `j` adjacent in direction `isRight` to an empty column `k` outside blocks
satisfies `HasValidBorderConfig c docs j isRight` (either as an ordinary border in direction
`isRight`, or as a single-column block in Configuration $\alpha$ when `isRight = true`). -/
lemma ValidGridState.hasValidBorderConfig_of_adj_empty {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {specials : List SpecialConfig}
    (h : ValidGridState c docs specials) {j k : Fin n} {isRight : Bool}
    (hj_ne : ¬ ColEmpty c j) (hk_emp : ColEmpty c k) (hk_nb : ¬ InBlock c k)
    (hstep : (j : ℤ) + stepDir isRight = (k : ℤ)) :
    HasValidBorderConfig c docs j isRight := by
  cases isRight
  · have hjk : (j : ℤ) - 1 = (k : ℤ) := by simpa [stepDir_false, sub_eq_add_neg] using hstep
    have hlb : IsLeftBorder c j := ⟨Or.inl hj_ne, by omega, hjk.symm ▸ hk_emp⟩
    exact h.leftBorder_valid hlb
  · have hjk : (j : ℤ) + 1 = (k : ℤ) := by simpa [stepDir_true] using hstep
    have hk_not_last : k.val + 1 < n := by
      by_contra hge
      have hlast : k.val + 1 = n := by omega
      have hprev : ¬ ColEmpty c ((k : ℤ) - 1) := by
        rwa [show (k : ℤ) - 1 = (j : ℤ) by omega]
      exact hk_nb (Or.inr ⟨hlast, by omega, hprev⟩)
    by_cases hleft : 0 < j.val ∧ ColEmpty c ((j : ℤ) - 1)
    · have hsc : IsSingleColBlock c j := ⟨⟨Or.inl hj_ne, hleft.1, hleft.2⟩, fun hlt ↦ by
        have hkeq : (⟨j.val + 1, hlt⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rwa [hkeq]⟩
      exact Or.inl (h.isSingleColBlock_isAlphaBorder hsc)
    · have hrb : IsRightBorder c j := ⟨Or.inl hj_ne, by omega, hjk.symm ▸ hk_emp, hleft⟩
      exact h.rightBorder_valid hrb

/-- Across the single empty column `j + d` of a non-free border `j` facing `isRight`, the opposing
column `j + 2d` satisfies `HasValidBorderConfig c docs j₂ (!isRight)`. -/
lemma ValidGridState.hasValidBorderConfig_across_empty {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {specials : List SpecialConfig}
    (h : ValidGridState c docs specials) {j : Fin n} {isRight : Bool}
    (hj : IsBorderInDir c j isRight) (hnf : ¬ IsFreeBorder c j isRight) :
    ∃ (hb : 0 ≤ (j : ℤ) + 2 * stepDir isRight ∧ (j : ℤ) + 2 * stepDir isRight < n),
      let j₂ : Fin n := ⟨((j : ℤ) + 2 * stepDir isRight).toNat, by omega⟩
      ¬ ColEmpty c j₂ ∧ HasValidBorderConfig c docs j₂ (!isRight) := by
  obtain ⟨hb1, hb2, hemp1, hne2, _⟩ := h.border_step_bounds hj
  let k : Fin n := ⟨((j : ℤ) + stepDir isRight).toNat, by omega⟩
  let j₂ : Fin n := ⟨((j : ℤ) + 2 * stepDir isRight).toNat, by omega⟩
  have hk_val : (k : ℤ) = (j : ℤ) + stepDir isRight := Int.toNat_of_nonneg hb1.1
  have hj₂_val : (j₂ : ℤ) = (j : ℤ) + 2 * stepDir isRight := Int.toNat_of_nonneg hb2.1
  have hk_emp : ColEmpty c k := by rwa [hk_val]
  have hj₂_ne : ¬ ColEmpty c j₂ := by rw [hj₂_val]; exact hne2 hnf
  have hk_nb : ¬ InBlock c k := by
    rintro (hne | ⟨hlast, _, _⟩)
    · exact hne hk_emp
    · cases isRight <;> simp only [stepDir_true, stepDir_false] at hk_val hj₂_val <;> omega
  have hstep : (j₂ : ℤ) + stepDir (!isRight) = (k : ℤ) := by
    cases isRight <;>
      simp only [Bool.not_false, Bool.not_true, stepDir_true, stepDir_false] at hk_val hj₂_val ⊢ <;>
      omega
  exact ⟨hb2, hj₂_ne, h.hasValidBorderConfig_of_adj_empty hj₂_ne hk_emp hk_nb hstep⟩

end ProjectionsAndGeometry

/-! ### 2. Safe-Vertex Constructors and Doctor Non-Membership -/

section SafeAndDoctors

lemma isSafeVertex_of_flip_row {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (hf : Bool) {r : Fin 4} (j : Fin n) (hr : r = 0 ∨ r = 3) :
    IsSafeVertex c (flipRow hf r, j) :=
  isSafeVertex_of_row_border c ((flipRow_border_iff hf r).mpr hr)

lemma isSafeVertex_of_flip_vert {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {j : Fin n} {a : Fin 4}
    (h0 : colAt c (flipRow hf 0) j = some a) (h2 : colAt c (flipRow hf 2) j = some a) :
    IsSafeVertex c (flipRow hf 1, j) := by
  rw [colAt_fin] at h0 h2
  exact isSafeVertex_of_two_same_color
    (fun h ↦ by have := (flipRow_inj hf).mp (Prod.mk.inj h).1; simp at this)
    (boxProd_adj_left.mpr ((flipRow_adj_iff hf 1 0).mpr (by rw [pathGraph_adj]; decide)))
    (boxProd_adj_left.mpr ((flipRow_adj_iff hf 1 2).mpr (by rw [pathGraph_adj]; decide))) h0 h2

lemma isSafeVertex_of_flip_vert_two {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {j : Fin n} {a : Fin 4}
    (h1 : colAt c (flipRow hf 1) j = some a) (h3 : colAt c (flipRow hf 3) j = some a) :
    IsSafeVertex c (flipRow hf 2, j) := by
  rw [colAt_fin] at h1 h3
  exact isSafeVertex_of_two_same_color
    (fun h ↦ by have := (flipRow_inj hf).mp (Prod.mk.inj h).1; simp at this)
    (boxProd_adj_left.mpr ((flipRow_adj_iff hf 2 1).mpr (by rw [pathGraph_adj]; decide)))
    (boxProd_adj_left.mpr ((flipRow_adj_iff hf 2 3).mpr (by rw [pathGraph_adj]; decide))) h1 h3

lemma isSafeVertex_of_flip_horiz {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {j : Fin n} {isRight : Bool} {a : Fin 4}
    (hm : colAt c r ((j : ℤ) - stepDir isRight) = some a)
    (hp : colAt c r ((j : ℤ) + stepDir isRight) = some a) :
    IsSafeVertex c (r, j) := by
  have hbm := colAt_eq_some_imp_bounds hm; have hbp := colAt_eq_some_imp_bounds hp
  rw [colAt_of_bounds c r hbm.1 hbm.2] at hm; rw [colAt_of_bounds c r hbp.1 hbp.2] at hp
  let jm : Fin n := ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩
  let jp : Fin n := ⟨((j : ℤ) + stepDir isRight).toNat, by omega⟩
  have hmv : (jm : ℤ) = (j : ℤ) - stepDir isRight := Int.toNat_of_nonneg hbm.1
  have hpv : (jp : ℤ) = (j : ℤ) + stepDir isRight := Int.toNat_of_nonneg hbp.1
  have hne : (r, jm) ≠ (r, jp) := fun h ↦ by
    have := congrArg Fin.val (Prod.mk.inj h).2
    cases isRight <;> simp only [stepDir_true, stepDir_false] at hmv hpv <;> omega
  have hadjm : (pathGraph 4 □ pathGraph n).Adj (r, j) (r, jm) :=
    boxProd_adj_right.mpr (pathGraph_adj.mpr (by
      cases isRight <;> simp only [stepDir_true, stepDir_false] at hmv <;> omega))
  have hadjp : (pathGraph 4 □ pathGraph n).Adj (r, j) (r, jp) :=
    boxProd_adj_right.mpr (pathGraph_adj.mpr (by
      cases isRight <;> simp only [stepDir_true, stepDir_false] at hpv <;> omega))
  exact isSafeVertex_of_two_same_color hne hadjm hadjp hm hp

lemma isSafeVertex_of_flip_corner {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {r₁ r₂ : Fin 4} {j : Fin n} {s : ℤ} {a : Fin 4}
    (hadj : (pathGraph 4).Adj r₁ r₂) (hs : s = 1 ∨ s = -1)
    (hvert : colAt c (flipRow hf r₂) j = some a)
    (hhoriz : colAt c (flipRow hf r₁) ((j : ℤ) + s) = some a) :
    IsSafeVertex c (flipRow hf r₁, j) := by
  have hb := colAt_eq_some_imp_bounds hhoriz
  rw [colAt_of_bounds c _ hb.1 hb.2] at hhoriz; rw [colAt_fin] at hvert
  let j' : Fin n := ⟨((j : ℤ) + s).toNat, by omega⟩
  have hj'v : (j' : ℤ) = (j : ℤ) + s := Int.toNat_of_nonneg hb.1
  have hne : (flipRow hf r₂, j) ≠ (flipRow hf r₁, j') := fun h ↦ by
    have := congrArg Fin.val (Prod.mk.inj h).2; rcases hs with rfl | rfl <;> omega
  have hadj_h : (pathGraph 4 □ pathGraph n).Adj (flipRow hf r₁, j) (flipRow hf r₁, j') :=
    boxProd_adj_right.mpr (pathGraph_adj.mpr (by rcases hs with rfl | rfl <;> omega))
  exact isSafeVertex_of_two_same_color hne
    (boxProd_adj_left.mpr ((flipRow_adj_iff hf r₁ r₂).mpr hadj)) hadj_h hvert hhoriz

/-- If every neighbor `u` of `v` is either safe or outside all blocks, then `v` cannot be a doctor
in any `ValidGridState`. -/
lemma ValidGridState.not_isDoctor_of_neighbors {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {v : Fin 4 × Fin n}
    (hnb : ∀ u : Fin 4 × Fin n, (pathGraph 4 □ pathGraph n).Adj v u →
      IsSafeVertex c u ∨ ¬ InBlock c u.2) : ¬ IsDoctor docs v := by
  rintro ⟨p, d₁, d₂, hp, rfl | rfl⟩
  · obtain ⟨hns, _, hadj, _⟩ := h.validDocs.1 p v d₂ hp
    exact (hnb p hadj.symm).elim hns fun hnot ↦ hnot (h.sound_inBlock (by simp [hp]))
  · obtain ⟨hns, _, _, hadj, _⟩ := h.validDocs.1 p d₁ v hp
    exact (hnb p hadj.symm).elim hns fun hnot ↦ hnot (h.sound_inBlock (by simp [hp]))

/-- No vertex in an empty column outside all blocks is a doctor of any patient. -/
lemma ValidGridState.not_isDoctor_of_not_inBlock {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {v : Fin 4 × Fin n} (hnb : ¬ InBlock c v.2) : ¬ IsDoctor docs v := by
  have hv_emp : ColEmpty c v.2 := by by_contra hne; exact hnb (Or.inl hne)
  rintro ⟨p, d₁, d₂, hp, hveq⟩
  obtain ⟨hns, _, hadj₁, hadj₂, _, _, _, _⟩ := h.validDocs.1 p d₁ d₂ hp
  have hadj : (pathGraph 4 □ pathGraph n).Adj p v := hveq.elim (· ▸ hadj₁) (· ▸ hadj₂)
  have hp_in : InBlock c p.2 := h.sound_inBlock (by simp [hp])
  rcases boxProd_adj.mp hadj with ⟨_, hcol⟩ | ⟨hj_adj, hrow⟩
  · exact hnb (hcol ▸ hp_in)
  · have hp_ne : ¬ ColEmpty c p.2 := by
      rcases hp_in with hne | ⟨hlast, _, hprev⟩
      · exact hne
      · rcases pathGraph_adj.mp hj_adj with h1 | h2
        · omega
        · exact False.elim (hprev (by rwa [show (p.2 : ℤ) - 1 = (v.2 : ℤ) by omega]))
    have hdir : ∃ isRight : Bool, (p.2 : ℤ) + stepDir isRight = (v.2 : ℤ) := by
      rcases pathGraph_adj.mp hj_adj with h1 | h2
      · exact ⟨true, by simp; omega⟩
      · exact ⟨false, by simp; omega⟩
    obtain ⟨isRight, hstep⟩ := hdir
    have hbc := h.hasValidBorderConfig_of_adj_empty hp_ne hv_emp hnb hstep
    rcases hbc with ⟨hf, a, h0, h2, _, _, _⟩ | ⟨hf, a, h2, h1, hprev⟩ |
      ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe, hdoc⟩ | ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ |
      ⟨hf, a, b, e, hab, hae, hbe, h0, h3, h2, h1, hp2, hne⟩
    · rcases p with ⟨rp, jp⟩
      rw [← flipRow_flipRow hf rp] at hns
      generalize flipRow hf rp = k at hns
      fin_cases k
      · rw [colAt_fin] at h0; exact hns (isSafeVertex_of_isSome (by simp [h0]))
      · exact hns (isSafeVertex_of_flip_vert h0 h2)
      · rw [colAt_fin] at h2; exact hns (isSafeVertex_of_isSome (by simp [h2]))
      · exact hns (isSafeVertex_of_flip_row c hf jp (Or.inr rfl))
    · exact hns ((observation_border_safe_or_sound (docs := fun _ ↦ none)
        (Or.inr (Or.inl ⟨hf, a, h2, h1, hprev⟩)) p.1).resolve_right (by simp))
    · have hp_eq : p.1 = flipRow hf 1 := by
        by_contra hne
        rcases p with ⟨rp, jp⟩; dsimp at hne
        rw [← flipRow_flipRow hf rp] at hns hne
        generalize flipRow hf rp = k at hns hne
        fin_cases k
        · rw [colAt_fin] at h0; exact hns (isSafeVertex_of_isSome (by simp [h0]))
        · exact hne rfl
        · exact hns (isSafeVertex_of_flip_corner
            (r₁ := 2) (r₂ := 3) (s := -stepDir isRight)
            (by rw [pathGraph_adj]; decide)
            (by cases isRight <;> simp) h3
            (by rwa [← sub_eq_add_neg]))
        · rw [colAt_fin] at h3; exact hns (isSafeVertex_of_isSome (by simp [h3]))
      rcases p with ⟨rp, jp⟩; dsimp only at hp_eq hstep; subst hp_eq
      rcases hdoc with hd | hd <;> rw [hd] at hp <;>
        simp only [Option.some.injEq, Prod.mk.injEq] at hp <;>
        rcases hp with ⟨rfl, rfl⟩ <;> rcases hveq with rfl | rfl <;>
        (dsimp at hstep; cases isRight <;> simp only [stepDir_true, stepDir_false] at hstep hb ⊢ <;>
          omega)
    · exact hns ((observation_border_safe_or_sound (docs := fun _ ↦ none)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, a, b, hab, h3, h2, h1, hm2⟩))))
        p.1).resolve_right (by simp))
    · exact hns ((observation_border_safe_or_sound (docs := fun _ ↦ none)
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, a, b, e, hab, hae, hbe,
          h0, h3, h2, h1, hp2, hne⟩))))
        p.1).resolve_right (by simp))

/-- No vertex of a border in Configuration $\beta$ is a doctor. -/
lemma ValidGridState.not_isDoctor_of_beta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} {isRight : Bool} (hj : IsBorderInDir c j isRight)
    (hbeta : IsBetaBorder c j isRight) (r : Fin 4) : ¬ IsDoctor docs (r, j) := by
  obtain ⟨hf, a, h2, h1, hprev⟩ := hbeta
  obtain ⟨_, hb2, hemp1, _, _⟩ := h.border_step_bounds hj
  by_cases hr2 : r = flipRow hf 2
  · subst hr2; exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h2; simp [h2])
  · have hcol_safe : ∀ r' : Fin 4, IsSafeVertex c (r', j) := fun r' ↦
      (observation_border_safe_or_sound (docs := fun _ ↦ none)
        (Or.inr (Or.inl ⟨hf, a, h2, h1, hprev⟩)) r').resolve_right (by simp)
    refine h.not_isDoctor_of_neighbors fun ⟨ru, ju⟩ hadj ↦ ?_
    rcases boxProd_adj.mp hadj with ⟨_, hcol⟩ | ⟨hj_adj, hrow⟩
    · dsimp at hcol; subst hcol; exact Or.inl (hcol_safe ru)
    · dsimp only at hj_adj hrow; subst hrow
      have hdir : (ju : ℤ) = (j : ℤ) + stepDir isRight ∨
          (ju : ℤ) = (j : ℤ) - stepDir isRight := by
        rcases pathGraph_adj.mp hj_adj with hlt | hgt <;>
          cases isRight <;> simp only [stepDir_true, stepDir_false] <;> omega
      rcases hdir with hnext | hprev_u
      · refine Or.inr fun hbu ↦ hbu.elim (fun hne ↦ hne (hnext.symm ▸ hemp1))
          fun ⟨hlast, _, _⟩ ↦ by
            dsimp only at hlast
            cases isRight <;> simp only [stepDir_true, stepDir_false] at hnext hb2 <;> omega
      · rw [← flipRow_flipRow hf r] at hr2 ⊢; generalize flipRow hf r = k at hr2 ⊢
        fin_cases k
        · exact Or.inl (isSafeVertex_of_flip_row c hf ju (Or.inl rfl))
        · rcases hprev with hp | ⟨rfl, hj0⟩
          · rw [← hprev_u, colAt_fin] at hp
            exact Or.inl (isSafeVertex_of_isSome (by simp [hp]))
          · exfalso; simp only [stepDir_true] at hprev_u; omega
        · exact False.elim (hr2 rfl)
        · exact Or.inl (isSafeVertex_of_flip_row c hf ju (Or.inr rfl))

/-- No vertex of a border in Configuration $\delta$ is a doctor. -/
lemma ValidGridState.not_isDoctor_of_delta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} {isRight : Bool} (hj : IsBorderInDir c j isRight)
    (hdelta : IsDeltaBorder c j isRight) (r : Fin 4) : ¬ IsDoctor docs (r, j) := by
  obtain ⟨hf, a, b, hab, h3, h2, h1, hm2⟩ := hdelta
  rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k
  fin_cases k
  · refine h.not_isDoctor_of_neighbors fun ⟨ru, ju⟩ hadj ↦ ?_
    rcases boxProd_adj.mp hadj with ⟨hr, hcol⟩ | ⟨_, hrow⟩
    · dsimp at hcol; subst hcol
      have hu1 : ru = flipRow hf 1 := by
        rw [← flipRow_flipRow hf ru]
        have := (flipRow_adj_iff hf 0 (flipRow hf ru)).mp (by simpa using hr)
        generalize flipRow hf ru = m at this ⊢; fin_cases m <;> simp [pathGraph_adj] at this ⊢
      subst hu1; rw [colAt_fin] at h1; exact Or.inl (isSafeVertex_of_isSome (by simp [h1]))
    · dsimp at hrow; rw [← hrow]; exact Or.inl (isSafeVertex_of_flip_row c hf ju (Or.inl rfl))
  · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h1; simp [h1])
  · refine h.not_isDoctor_of_neighbors fun ⟨ru, ju⟩ hadj ↦ ?_
    rcases boxProd_adj.mp hadj with ⟨_, hcol⟩ | ⟨hj_adj, hrow⟩
    · dsimp at hcol; subst hcol
      exact Or.inl ((observation_border_safe_or_sound (docs := fun _ ↦ none)
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, a, b, hab, h3, h2, h1, hm2⟩)))) ru).resolve_right
        (by simp))
    · dsimp only at hj_adj hrow; rw [← hrow]
      have hdir : (ju : ℤ) = (j : ℤ) + stepDir isRight ∨
          (ju : ℤ) = (j : ℤ) - stepDir isRight := by
        rcases pathGraph_adj.mp hj_adj with hlt | hgt <;>
          cases isRight <;> simp only [stepDir_true, stepDir_false] <;> omega
      rcases hdir with hnext | hprev
      · obtain ⟨_, hb2, hemp1, _, _⟩ := h.border_step_bounds hj
        refine Or.inr fun hbu ↦ hbu.elim (fun hne ↦ hne (hnext.symm ▸ hemp1))
          fun ⟨hlast, _, _⟩ ↦ by
            dsimp only at hlast
            cases isRight <;> simp only [stepDir_true, stepDir_false] at hnext hb2 <;> omega
      · rw [← hprev, colAt_fin] at hm2
        exact Or.inl (isSafeVertex_of_isSome (by simp [hm2]))
  · exact h.validDocs.not_isDoctor_of_isSome (by rw [colAt_fin] at h3; simp [h3])

/-- No vertex of a border in Configuration $\pi$ is a doctor. -/
lemma ValidGridState.not_isDoctor_of_pi {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j : Fin n} {isRight : Bool} (hpi : IsPiBorder c j isRight) (r : Fin 4) :
    ¬ IsDoctor docs (r, j) := by
  obtain ⟨hf, a, b, e, _, _, _, h0, h3, h2, h1, _, _⟩ := hpi
  rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k
  fin_cases k <;> rw [colAt_fin] at h0 h1 h2 h3 <;>
    exact h.validDocs.not_isDoctor_of_isSome (by simp [h0, h1, h2, h3])

lemma ValidDoctorMap.not_isDoctor_cleanDocs_of_safe_patient {n : ℕ}
    {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (hvalid : ValidDoctorMap c₀ docs) {p d₁ d₂ : Fin 4 × Fin n}
    (hp : docs p = some (d₁, d₂)) (hsafe : IsSafeVertex c₁ p) :
    ¬ IsDoctor (cleanDocs c₁ docs) d₁ ∧ ¬ IsDoctor (cleanDocs c₁ docs) d₂ := by
  constructor <;> rintro ⟨q, x₁, x₂, hq, hd⟩
  · obtain ⟨hns, hdq⟩ := (cleanDocs_eq_some_iff c₁ docs q x₁ x₂).mp hq
    have hqp : p = q := hvalid.2 p q d₁ d₂ x₁ x₂ hp hdq
      (hd.elim Or.inl (Or.inr ∘ Or.inl))
    exact hns (hqp ▸ hsafe)
  · obtain ⟨hns, hdq⟩ := (cleanDocs_eq_some_iff c₁ docs q x₁ x₂).mp hq
    have hqp : p = q := hvalid.2 p q d₁ d₂ x₁ x₂ hp hdq
      (hd.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
    exact hns (hqp ▸ hsafe)

lemma ValidDoctorMap.not_isDoctor_update_none_of_patient {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    (hvalid : ValidDoctorMap c docs) {p d₁ d₂ : Fin 4 × Fin n}
    (hp : docs p = some (d₁, d₂)) :
    ¬ IsDoctor (Function.update docs p none) d₁ ∧
    ¬ IsDoctor (Function.update docs p none) d₂ := by
  constructor <;> rintro ⟨q, x₁, x₂, hq, hd⟩
  · have hne : q ≠ p := fun h ↦ by subst h; simp at hq
    rw [Function.update_of_ne hne] at hq
    exact hne (hvalid.2 p q d₁ d₂ x₁ x₂ hp hq (hd.elim Or.inl (Or.inr ∘ Or.inl))).symm
  · have hne : q ≠ p := fun h ↦ by subst h; simp at hq
    rw [Function.update_of_ne hne] at hq
    exact hne (hvalid.2 p q d₁ d₂ x₁ x₂ hp hq
      (hd.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))).symm

lemma isSafeVertex_or_sound_cleanDocs {n : ℕ} {c₀ c₁ : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} (hc₁ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₁)
    (hext : ∀ u a, c₀ u = some a → c₁ u = some a) {v : Fin 4 × Fin n}
    (hv : IsSafeVertex c₀ v ∨ IsSoundVertex docs v) :
    IsSafeVertex c₁ v ∨ IsSoundVertex (cleanDocs c₁ docs) v := by
  rcases hv with hsafe | hsound
  · exact Or.inl (hsafe.mono hc₁ hext)
  · by_cases hs : IsSafeVertex c₁ v
    · exact Or.inl hs
    · obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.isSome_iff_exists.mp hsound
      exact Or.inr (by
        have hcd := (cleanDocs_eq_some_iff c₁ docs v d₁ d₂).mpr ⟨hs, hd⟩
        simp [hcd])

end SafeAndDoctors

/-! ### 3. Border Frame Preservation and Automatic $\Delta$ Dissolution -/

section FrameAndDeltaDissolution

/-- If `c₂` extends `c₀` changing only vertices in columns `jB` and `jA`, then any left border `k`
of `c₂` outside `{jB, jA}` was already a left border of `c₀`. -/
lemma isLeftBorder_of_ext_ne {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {jB jA k : Fin n} (hext : ∀ u a, c₀ u = some a → c₂ u = some a)
    (hagree : ∀ (r : Fin 4) (j : Fin n), j ≠ jB → j ≠ jA → c₂ (r, j) = c₀ (r, j))
    (hkB : k ≠ jB) (hkA : k ≠ jA) (hlb : IsLeftBorder c₂ k) : IsLeftBorder c₀ k := by
  have hk_ne₂ : ¬ ColEmpty c₂ k := hlb.not_colEmpty
  have hk_ne₀ : ¬ ColEmpty c₀ k := fun hemp ↦ hk_ne₂ fun r ↦ by
    rw [colAt_fin, hagree r k hkB hkA, ← colAt_fin c₀ r k]; exact hemp r
  have hprev₀ : ColEmpty c₀ ((k : ℤ) - 1) := fun r ↦ by
    cases h0 : colAt c₀ r ((k : ℤ) - 1) with
    | none => rfl
    | some a =>
      have hb := colAt_eq_some_imp_bounds h0; rw [colAt_of_bounds c₀ r hb.1 hb.2] at h0
      have h2 := hlb.2.2 r; rw [colAt_of_bounds c₂ r hb.1 hb.2, hext _ _ h0] at h2; cases h2
  exact ⟨Or.inl hk_ne₀, hlb.2.1, hprev₀⟩

/-- If `c₂` extends `c₀` changing only vertices in columns `jB` and `jA`, then any right border `k`
of `c₂` outside `{jB, jA}` was either already a right border of `c₀`, or was a single-column block
of `c₀` whose left neighbor `k - 1` got colored. -/
lemma isRightBorder_of_ext_ne {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {jB jA k : Fin n} (hext : ∀ u a, c₀ u = some a → c₂ u = some a)
    (hagree : ∀ (r : Fin 4) (j : Fin n), j ≠ jB → j ≠ jA → c₂ (r, j) = c₀ (r, j))
    (hkB : k ≠ jB) (hkA : k ≠ jA) (hrb : IsRightBorder c₂ k) :
    IsRightBorder c₀ k ∨ IsSingleColBlock c₀ k := by
  have hk_ne₂ : ¬ ColEmpty c₂ k := hrb.not_colEmpty
  have hk_ne₀ : ¬ ColEmpty c₀ k := fun hemp ↦ hk_ne₂ fun r ↦ by
    rw [colAt_fin, hagree r k hkB hkA, ← colAt_fin c₀ r k]; exact hemp r
  have hnext₀ : ColEmpty c₀ ((k : ℤ) + 1) := fun r ↦ by
    cases h0 : colAt c₀ r ((k : ℤ) + 1) with
    | none => rfl
    | some a =>
      have hb := colAt_eq_some_imp_bounds h0; rw [colAt_of_bounds c₀ r hb.1 hb.2] at h0
      have h2 := hrb.2.2.1 r; rw [colAt_of_bounds c₂ r hb.1 hb.2, hext _ _ h0] at h2; cases h2
  by_cases hleft : 0 < k.val ∧ ColEmpty c₀ ((k : ℤ) - 1)
  · refine Or.inr ⟨⟨Or.inl hk_ne₀, hleft.1, hleft.2⟩, fun hlt hnb ↦ ?_⟩
    rcases hnb with hne | ⟨hlast, _, _⟩
    · exact hne (by simpa [Nat.cast_add, Nat.cast_one] using hnext₀)
    · dsimp at hlast; have := hrb.2.1; omega
  · exact Or.inl ⟨Or.inl hk_ne₀, hrb.2.1, hnext₀, hleft⟩

/-- Extending a doctor map monotonically while only creating new doctors in strictly interior
columns (both left and right adjacent columns nonempty) preserves any valid `SpecialConfig`. -/
lemma SpecialConfig.Valid.of_docs_interior {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs₁ docs₂ : DoctorMap n} {sp : SpecialConfig}
    (hmono : ∀ v x, docs₁ v = some x → docs₂ v = some x)
    (hnew : ∀ v : Fin 4 × Fin n, IsDoctor docs₂ v → IsDoctor docs₁ v ∨
      (¬ ColEmpty c ((v.2 : ℤ) - 1) ∧ ¬ ColEmpty c ((v.2 : ℤ) + 1)))
    (h : sp.Valid c docs₁) : sp.Valid c docs₂ := by
  have hnd : ∀ (v : Fin 4 × Fin n),
      (ColEmpty c ((v.2 : ℤ) - 1) ∨ ColEmpty c ((v.2 : ℤ) + 1)) →
      ¬ IsDoctor docs₁ v → ¬ IsDoctor docs₂ v := fun v hemp h1 h2 ↦
    (hnew v h2).elim h1 fun ⟨hl, hr⟩ ↦ hemp.elim hl hr
  cases hk : sp.kind
  · rw [SpecialConfig.valid_D_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3, hd0, hd2⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3,
      hnd _ (Or.inr (by simpa [Nat.cast_add, add_assoc] using he3)) hd0,
      hnd _ (Or.inr (by simpa [Nat.cast_add, add_assoc] using he3)) hd2⟩
  · rw [SpecialConfig.valid_DP_iff hk] at h ⊢
    obtain ⟨hb, a, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, h22, h32, h13, hd0, hd1⟩ := h
    exact ⟨hb, a, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12, h22, h32, h13,
      hd0.imp (hmono _ _) (hmono _ _), hd1.imp (hmono _ _) (hmono _ _)⟩
  · rw [SpecialConfig.valid_DP2_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31,
      h02, h12, hd0⟩ := h
    exact ⟨hb, a, b, hab, hm2, hm1, hsafe, h0, h3, h1, h2, h01, h11, h21, h31, h02, h12,
      hd0.imp (hmono _ _) (hmono _ _)⟩
  · rw [SpecialConfig.valid_L_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, e, heb, hp1⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3,
      hnd _ (Or.inl hemp) hd1,
      hnd _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) - 1
        by dsimp; omega])) hd0,
      hnd _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) - 1
        by dsimp; omega])) hd2, hm0, hm2, e, heb, hp1⟩
  · rw [SpecialConfig.valid_L2_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, e, heb, hp1⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3,
      hnd _ (Or.inl hemp) hd1,
      hnd _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) - 1
        by dsimp; omega])) hd0,
      hnd _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) - 1
        by dsimp; omega])) hd2, hne3, hcol2, e, heb, hp1⟩
  · rw [SpecialConfig.valid_LP_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3,
      hnd _ (Or.inl hemp) hd1,
      hnd _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) - 1
        by dsimp; omega])) hd0,
      hnd _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) - 1
        by dsimp; omega])) hd2, hm0, hm2, hp0, hp1, hp2, hp3, hsafe,
      hdocs1.imp (hmono _ _) (hmono _ _)⟩
  · rw [SpecialConfig.valid_LP2_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3,
      hnd _ (Or.inl hemp) hd1,
      hnd _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) - 1
        by dsimp; omega])) hd0,
      hnd _ (Or.inr (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) - 1
        by dsimp; omega])) hd2, hne3, hcol2, hp0, hp1, hp2, hp3, hsafe,
      hdocs1.imp (hmono _ _) (hmono _ _)⟩

/-- Extending a doctor map monotonically while only creating new doctors in strictly interior
columns preserves `HasValidBorderConfig` on any border column `j`. -/
lemma HasValidBorderConfig.of_docs_interior {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs₁ docs₂ : DoctorMap n}
    {j : Fin n} {isRight : Bool} (hemp : ColEmpty c ((j : ℤ) + stepDir isRight))
    (hmono : ∀ v x, docs₁ v = some x → docs₂ v = some x)
    (hnew : ∀ v : Fin 4 × Fin n, IsDoctor docs₂ v → IsDoctor docs₁ v ∨
      (¬ ColEmpty c ((v.2 : ℤ) - 1) ∧ ¬ ColEmpty c ((v.2 : ℤ) + 1)))
    (h : HasValidBorderConfig c docs₁ j isRight) : HasValidBorderConfig c docs₂ j isRight := by
  have hnd : ∀ r : Fin 4, ¬ IsDoctor docs₁ (r, j) → ¬ IsDoctor docs₂ (r, j) := fun r h1 h2 ↦
    (hnew (r, j) h2).elim h1 fun ⟨hl, hr⟩ ↦ by
      cases isRight
      · simp only [stepDir_false, ← sub_eq_add_neg] at hemp; exact hl hemp
      · simp only [stepDir_true] at hemp; exact hr hemp
  rcases h with ⟨hf, a, h0, h2, hd1, hd3, hne⟩ | hbeta |
    ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe, hdoc⟩ | hdelta | hpi
  · exact Or.inl ⟨hf, a, h0, h2, hnd _ hd1, hnd _ hd3, hne⟩
  · exact Or.inr (Or.inl hbeta)
  · exact Or.inr (Or.inr (Or.inl ⟨hb, hf, a, h0, h3, h1, h2, hm2, hm1, hsafe,
      hdoc.imp (hmono _ _) (hmono _ _)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hdelta)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hpi)))

/-- Witness that a `.D` special configuration `sp` has had its adjacent empty column `sp.col + 3`
occupied under `c₂` while its interior columns `sp.col + 1` and `sp.col + 2` remain intact and
`(r3, sp.col + 1)` and `(r2, sp.col + 2)` are not doctors in `docs`. -/
def DeltaDissolvable {n : ℕ} (c₂ : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (sp : SpecialConfig) : Prop :=
  sp.kind = .D ∧
  ∃ hb : sp.col + 3 < n, ∃ a b : Fin 4,
    let r0 := flipRow sp.hflip 0; let r1 := flipRow sp.hflip 1
    let r2 := flipRow sp.hflip 2; let r3 := flipRow sp.hflip 3
    let j : ℤ := sp.col
    a ≠ b ∧
    colAt c₂ r0 j = some a ∧ colAt c₂ r2 j = some a ∧
    colAt c₂ r0 (j + 1) = none ∧ colAt c₂ r1 (j + 1) = some b ∧
    colAt c₂ r2 (j + 1) = none ∧ colAt c₂ r3 (j + 1) = none ∧
    colAt c₂ r0 (j + 2) = none ∧ colAt c₂ r1 (j + 2) = some a ∧
    colAt c₂ r2 (j + 2) = none ∧ colAt c₂ r3 (j + 2) = some a ∧
    ¬ ColEmpty c₂ (j + 3) ∧
    ¬ IsDoctor docs (r3, ⟨sp.col + 1, by omega⟩) ∧
    ¬ IsDoctor docs (r2, ⟨sp.col + 2, by omega⟩)

private lemma deltaDissolvable_doctors_interior {n : ℕ}
    {c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {sp : SpecialConfig}
    (hdis : DeltaDissolvable c₂ docs sp) {v : Fin 4 × Fin n}
    (hv : ∃ hb : sp.col + 3 < n,
      v = (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩) ∨
      v = (flipRow sp.hflip 2, ⟨sp.col + 2, by omega⟩)) :
    ¬ ColEmpty c₂ ((v.2 : ℤ) - 1) ∧ ¬ ColEmpty c₂ ((v.2 : ℤ) + 1) := by
  obtain ⟨_, _, a, b, _, h0, _, _, h11, _, _, _, h12, _, _, hne3, _, _⟩ := hdis
  obtain ⟨hb, rfl | rfl⟩ := hv
  · exact ⟨not_colEmpty_of_colAt_eq_some (by
        rwa [show ((⟨sp.col + 1, by omega⟩ : Fin n) : ℤ) - 1 = (sp.col : ℤ) by dsimp; omega]),
      not_colEmpty_of_colAt_eq_some (by
        rwa [show ((⟨sp.col + 1, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) + 2 by dsimp; omega])⟩
  · exact ⟨not_colEmpty_of_colAt_eq_some (by
        rwa [show ((⟨sp.col + 2, by omega⟩ : Fin n) : ℤ) - 1 = (sp.col : ℤ) + 1 by dsimp; omega]),
      by rwa [show ((⟨sp.col + 2, by omega⟩ : Fin n) : ℤ) + 1 = (sp.col : ℤ) + 3 by dsimp; omega]⟩

private lemma deltaDissolvable_doctors_disjoint {n : ℕ}
    {c₂ : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {sp sp' : SpecialConfig}
    (h : DeltaDissolvable c₂ docs sp) (h' : DeltaDissolvable c₂ docs sp')
    {hb : sp.col + 3 < n} {hb' : sp'.col + 3 < n}
    (hcol_ne : sp.col ≠ sp'.col ∨ sp.hflip ≠ sp'.hflip) :
    let d1 : Fin 4 × Fin n := (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩)
    let d2 : Fin 4 × Fin n := (flipRow sp.hflip 2, ⟨sp.col + 2, by omega⟩)
    let d1' : Fin 4 × Fin n := (flipRow sp'.hflip 3, ⟨sp'.col + 1, by omega⟩)
    let d2' : Fin 4 × Fin n := (flipRow sp'.hflip 2, ⟨sp'.col + 2, by omega⟩)
    d1 ≠ d1' ∧ d1 ≠ d2' ∧ d2 ≠ d1' ∧ d2 ≠ d2' := by
  obtain ⟨_, _, a, b, _, _, _, h01, h11, h21, h31, h02, h12, h22, h32, _, _, _⟩ := h
  obtain ⟨_, _, a', b', _, _, _, h01', h11', h21', h31', h02', h12', h22', h32', _, _, _⟩ := h'
  have h12_ne : ∀ (hf₁ hf₂ : Bool) {k₁ k₂ : ℤ} {x y : Fin 4},
      colAt c₂ (flipRow hf₁ 0) k₁ = none → colAt c₂ (flipRow hf₁ 1) k₁ = some x →
      colAt c₂ (flipRow hf₁ 2) k₁ = none → colAt c₂ (flipRow hf₁ 3) k₁ = none →
      colAt c₂ (flipRow hf₂ 0) k₂ = none → colAt c₂ (flipRow hf₂ 1) k₂ = some y →
      colAt c₂ (flipRow hf₂ 2) k₂ = none → colAt c₂ (flipRow hf₂ 3) k₂ = some y →
      k₁ ≠ k₂ := fun hf₁ hf₂ k₁ k₂ x y x0 x1 x2 x3 y0 y1 y2 y3 hk ↦ by
    subst hk
    cases hf₁ <;> cases hf₂ <;> simp only [flipRow_false, flipRow_true] at x0 x1 x2 x3 y0 y1 y2 y3
    · rw [x3] at y3; cases y3
    · change colAt c₂ 0 k₁ = some y at y3; rw [x0] at y3; cases y3
    · change colAt c₂ 3 k₁ = none at x0; rw [x0] at y3; cases y3
    · rw [x3] at y3; cases y3
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq
    have hce : sp.col = sp'.col := by
      have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega
    have hfe : sp.hflip = sp'.hflip := by
      have hr := (Prod.mk.inj heq).1
      cases h1 : sp.hflip <;> cases h2 : sp'.hflip <;> simp [h1, h2] at hr ⊢
    exact hcol_ne.elim (· hce) (· hfe)
  · intro heq
    have hce : (sp.col : ℤ) + 1 = (sp'.col : ℤ) + 2 := by
      have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega
    exact h12_ne sp.hflip sp'.hflip h01 h11 h21 h31 h02' h12' h22' h32' hce
  · intro heq
    have hce : (sp'.col : ℤ) + 1 = (sp.col : ℤ) + 2 := by
      have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega
    exact h12_ne sp'.hflip sp.hflip h01' h11' h21' h31' h02 h12 h22 h32 hce
  · intro heq
    have hce : sp.col = sp'.col := by
      have := congrArg Fin.val (Prod.mk.inj heq).2; dsimp at this; omega
    have hfe : sp.hflip = sp'.hflip := by
      have hr := (Prod.mk.inj heq).1
      cases h1 : sp.hflip <;> cases h2 : sp'.hflip <;> simp [h1, h2] at hr ⊢
    exact hcol_ne.elim (· hce) (· hfe)

/-- Automatically dissolves every `DeltaDissolvable` configuration in `S`, preserving all already
valid special configurations in `S` and assigning `(r3, sp.col + 1)` and `(r2, sp.col + 2)` as
doctors to each dissolved sick vertex `(r2, sp.col + 1)`. -/
theorem exists_dissolve_deltas {n : ℕ} {c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} (hdocs : ValidDoctorMap c₂ docs)
    (S : List SpecialConfig)
    (hS : ∀ sp ∈ S, sp.Valid c₂ docs ∨ DeltaDissolvable c₂ docs sp) :
    ∃ (docs' : DoctorMap n) (S' : List SpecialConfig),
      ValidDoctorMap c₂ docs' ∧
      (∀ sp ∈ S', sp.Valid c₂ docs') ∧
      (∀ sp ∈ S', sp ∈ S) ∧
      (∀ v x, docs v = some x → docs' v = some x) ∧
      (∀ v, IsSickVertex S v → IsSafeVertex c₂ v ∨ IsSoundVertex docs' v ∨ IsSickVertex S' v) ∧
      (∀ v, IsSoundVertex docs' v → IsSoundVertex docs v ∨
        ∃ sp ∈ S, DeltaDissolvable c₂ docs sp ∧ sp.sickCoord = (v.1, (v.2 : ℤ))) ∧
      (∀ v, IsDoctor docs' v → IsDoctor docs v ∨
        (¬ ColEmpty c₂ ((v.2 : ℤ) - 1) ∧ ¬ ColEmpty c₂ ((v.2 : ℤ) + 1))) := by
  suffices h : ∃ (docs' : DoctorMap n) (S' : List SpecialConfig),
      ValidDoctorMap c₂ docs' ∧
      (∀ sp ∈ S', sp.Valid c₂ docs') ∧
      (∀ sp ∈ S', sp ∈ S) ∧
      (∀ v x, docs v = some x → docs' v = some x) ∧
      (∀ v, IsSickVertex S v → IsSafeVertex c₂ v ∨ IsSoundVertex docs' v ∨ IsSickVertex S' v) ∧
      (∀ q x₁ x₂, docs' q = some (x₁, x₂) → docs q = some (x₁, x₂) ∨
        ∃ sp ∈ S, ∃ hb : sp.col + 3 < n, DeltaDissolvable c₂ docs sp ∧
          q = (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) ∧
          x₁ = (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩) ∧
          x₂ = (flipRow sp.hflip 2, ⟨sp.col + 2, by omega⟩)) by
    obtain ⟨docs', S', h1, h2, h3, h4, h5, h6⟩ := h
    refine ⟨docs', S', h1, h2, h3, h4, h5, ?_, ?_⟩
    · intro v hv
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
      rcases h6 v x₁ x₂ hx with h0 | ⟨sp, hm, hb, hdis, rfl, _, _⟩
      · exact Or.inl (by simp [h0])
      · exact Or.inr ⟨sp, hm, hdis, by simp [SpecialConfig.sickCoord_of_D hdis.1]⟩
    · rintro v ⟨q, x₁, x₂, hq, hv⟩
      rcases h6 q x₁ x₂ hq with h0 | ⟨sp, _, hb, hdis, _, rfl, rfl⟩
      · exact Or.inl ⟨q, x₁, x₂, h0, hv⟩
      · exact Or.inr (deltaDissolvable_doctors_interior hdis ⟨hb, hv⟩)
  induction S with
  | nil =>
    exact ⟨docs, [], hdocs, by simp, by simp, fun _ _ hx ↦ hx,
      fun _ ⟨_, hm, _⟩ ↦ by simp at hm, fun _ _ _ hq ↦ Or.inl hq⟩
  | cons sp rest ih =>
    obtain ⟨docs₁, S₁, hvd₁, hval₁, hsub₁, hmono₁, hsick₁, hprov₁⟩ :=
      ih fun sp' hm ↦ hS sp' (List.mem_cons_of_mem sp hm)
    have hint₁ : ∀ v, IsDoctor docs₁ v → IsDoctor docs v ∨
        (¬ ColEmpty c₂ ((v.2 : ℤ) - 1) ∧ ¬ ColEmpty c₂ ((v.2 : ℤ) + 1)) := by
      rintro v ⟨q, x₁, x₂, hq, hv⟩
      rcases hprov₁ q x₁ x₂ hq with h0 | ⟨sp', _, hb', hdis', _, rfl, rfl⟩
      · exact Or.inl ⟨q, x₁, x₂, h0, hv⟩
      · exact Or.inr (deltaDissolvable_doctors_interior hdis' ⟨hb', hv⟩)
    rcases hS sp (List.mem_cons_self ..) with hsp_val | hsp_dis
    · refine ⟨docs₁, sp :: S₁, hvd₁, ?_, ?_, hmono₁, ?_, ?_⟩
      · intro sp' hm; rcases List.mem_cons.mp hm with rfl | hm'
        · exact hsp_val.of_docs_interior hmono₁ hint₁
        · exact hval₁ sp' hm'
      · intro sp' hm; rcases List.mem_cons.mp hm with rfl | hm'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem sp (hsub₁ sp' hm')
      · intro v ⟨sp', hm, hsc⟩; rcases List.mem_cons.mp hm with rfl | hm'
        · exact Or.inr (Or.inr ⟨sp', List.mem_cons_self .., hsc⟩)
        · exact (hsick₁ v ⟨sp', hm', hsc⟩).imp id fun h ↦
            h.imp id fun ⟨q, hq, hqs⟩ ↦ ⟨q, List.mem_cons_of_mem sp hq, hqs⟩
      · intro q x₁ x₂ hq
        exact (hprov₁ q x₁ x₂ hq).imp id fun ⟨sp', hm', hb', hd', hq', hx₁, hx₂⟩ ↦
          ⟨sp', List.mem_cons_of_mem sp hm', hb', hd', hq', hx₁, hx₂⟩
    · have ⟨hk, hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32,
        hne3, hnd31, hnd22⟩ := hsp_dis
      let p : Fin 4 × Fin n := (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩)
      let d₁ : Fin 4 × Fin n := (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩)
      let d₂ : Fin 4 × Fin n := (flipRow sp.hflip 2, ⟨sp.col + 2, by omega⟩)
      have hp_sick : sp.sickCoord = (p.1, (p.2 : ℤ)) := by
        simp [SpecialConfig.sickCoord_of_D hk, p]
      by_cases hdone : IsSafeVertex c₂ p ∨ IsSoundVertex docs₁ p
      · refine ⟨docs₁, S₁, hvd₁, hval₁, fun q hq ↦ List.mem_cons_of_mem sp (hsub₁ q hq),
          hmono₁, ?_, ?_⟩
        · intro v ⟨q, hm, hsc⟩; rcases List.mem_cons.mp hm with rfl | hm'
          · have hv_eq : v = p := by
              rw [hp_sick] at hsc; rcases Prod.mk.inj hsc with ⟨h1, h2⟩
              exact Prod.ext h1.symm (Fin.ext (by omega))
            subst hv_eq; exact hdone.imp id Or.inl
          · exact hsick₁ v ⟨q, hm', hsc⟩
        · intro q x₁ x₂ hq
          exact (hprov₁ q x₁ x₂ hq).imp id fun ⟨sp', hm', hb', hd', hq', hx₁, hx₂⟩ ↦
            ⟨sp', List.mem_cons_of_mem sp hm', hb', hd', hq', hx₁, hx₂⟩
      · push Not at hdone; obtain ⟨hp_nsafe, hp_nsound⟩ := hdone
        have hp_none : docs₁ p = none := Option.not_isSome_iff_eq_none.mp hp_nsound
        have hfresh : ∀ (d : Fin 4 × Fin n), (d = d₁ ∨ d = d₂) → ¬ IsDoctor docs d →
            ¬ IsDoctor (Function.update docs₁ p none) d := by
          rintro d hd_eq hnd ⟨q, x₁, x₂, hq, hdx⟩
          have hqp : q ≠ p := fun h ↦ by subst h; simp at hq
          rw [Function.update_of_ne hqp] at hq
          rcases hprov₁ q x₁ x₂ hq with hq₀ | ⟨sp', _, hb', hdis', hq_eq, rfl, rfl⟩
          · exact hnd ⟨q, x₁, x₂, hq₀, hdx⟩
          · have hne' : sp.col ≠ sp'.col ∨ sp.hflip ≠ sp'.hflip := by
              by_contra hnot; push Not at hnot; obtain ⟨hce, hfe⟩ := hnot
              exact hqp (hq_eq.trans (Prod.ext (by dsimp [p]; rw [hfe])
                (Fin.ext (by dsimp [p]; omega))))
            have hdisj := deltaDissolvable_doctors_disjoint hsp_dis hdis' (hb := hb)
              (hb' := hb') hne'
            rcases hd_eq with rfl | rfl <;> rcases hdx with h1 | h2
            · exact hdisj.1 h1
            · exact hdisj.2.1 h2
            · exact hdisj.2.2.1 h1
            · exact hdisj.2.2.2 h2
        let docs₂ : DoctorMap n := Function.update docs₁ p (some (d₁, d₂))
        have hvd₂ : ValidDoctorMap c₂ docs₂ := by
          refine validDoctorMap_update_some hvd₁ hp_nsafe ?_ ?_ ?_ ?_ ?_ ?_ ?_
            (hfresh d₁ (Or.inl rfl) hnd31) (hfresh d₂ (Or.inr rfl) hnd22)
          · intro h; have := congrArg Fin.val (Prod.mk.inj h).2; dsimp [d₁, d₂] at this; omega
          · exact boxProd_adj_left.mpr ((flipRow_adj_iff sp.hflip 2 3).mpr (by
              rw [pathGraph_adj]; decide))
          · exact boxProd_adj_right.mpr (pathGraph_adj.mpr (Or.inl (by dsimp [p, d₂])))
          · rw [← colAt_fin c₂]; simpa [d₁, Nat.cast_add] using h31
          · rw [← colAt_fin c₂]; simpa [d₂, Nat.cast_add] using h22
          · exact isSafeVertex_of_flip_row c₂ sp.hflip _ (Or.inr rfl)
          · exact isSafeVertex_of_flip_vert_two (by simpa [Nat.cast_add] using h12)
              (by simpa [Nat.cast_add] using h32)
        have hmono₂ : ∀ v x, docs₁ v = some x → docs₂ v = some x := fun v x hv ↦ by
          have hne : v ≠ p := fun h ↦ by subst h; rw [hp_none] at hv; cases hv
          simpa [docs₂, Function.update_of_ne hne] using hv
        have hnew₂ : ∀ v, IsDoctor docs₂ v → IsDoctor docs₁ v ∨ (v = d₁ ∨ v = d₂) := by
          rintro v ⟨q, x₁, x₂, hq, hv⟩
          by_cases hqp : q = p
          · subst hqp; simp only [docs₂, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩; exact Or.inr hv
          · dsimp only [docs₂] at hq; rw [Function.update_of_ne hqp] at hq
            exact Or.inl ⟨q, x₁, x₂, hq, hv⟩
        have hint₂ : ∀ v, IsDoctor docs₂ v → IsDoctor docs₁ v ∨
            (¬ ColEmpty c₂ ((v.2 : ℤ) - 1) ∧ ¬ ColEmpty c₂ ((v.2 : ℤ) + 1)) := fun v hv ↦
          (hnew₂ v hv).imp id fun heq ↦ deltaDissolvable_doctors_interior hsp_dis ⟨hb, heq⟩
        refine ⟨docs₂, S₁, hvd₂, fun q hq ↦ (hval₁ q hq).of_docs_interior hmono₂ hint₂,
          fun q hq ↦ List.mem_cons_of_mem sp (hsub₁ q hq),
          fun v x hv ↦ hmono₂ v x (hmono₁ v x hv), ?_, ?_⟩
        · intro v ⟨q, hm, hsc⟩; rcases List.mem_cons.mp hm with rfl | hm'
          · have hv_eq : v = p := by
              rw [hp_sick] at hsc; rcases Prod.mk.inj hsc with ⟨h1, h2⟩
              exact Prod.ext h1.symm (Fin.ext (by omega))
            subst hv_eq; exact Or.inr (Or.inl (by simp [docs₂]))
          · exact (hsick₁ v ⟨q, hm', hsc⟩).imp id fun h ↦
              h.imp (fun hs ↦ by
                obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hs
                simp [hmono₂ v x hx]) id
        · intro q x₁ x₂ hq
          by_cases hqp : q = p
          · subst hqp; simp only [docs₂, Function.update_self, Option.some.injEq,
              Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl⟩
            exact Or.inr ⟨sp, List.mem_cons_self .., hb, hsp_dis, rfl, rfl, rfl⟩
          · dsimp only [docs₂] at hq; rw [Function.update_of_ne hqp] at hq
            exact (hprov₁ q x₁ x₂ hq).imp id fun ⟨sp', hm', hb', hd', hq', hx₁, hx₂⟩ ↦
              ⟨sp', List.mem_cons_of_mem sp hm', hb', hd', hq', hx₁, hx₂⟩

/-- In a `ValidGridState`, for an active `.D` configuration `sp`, if the sick vertex
`(r2, sp.col + 1)` is not already sound in `docs`, then `(r3, sp.col + 1)` is not a doctor. -/
lemma ValidGridState.not_isDoctor_delta_r3 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {sp : SpecialConfig} (hmem : sp ∈ specials) (hk : sp.kind = .D) {hb : sp.col + 3 < n}
    (hnsound : ¬ IsSoundVertex docs (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩)) :
    ¬ IsDoctor docs (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩) := by
  have hv := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hmem)
  obtain ⟨_, a, b, _, _, _, _, _, _, _, _, _, _, h32, _, _, _⟩ := hv
  rintro ⟨p, d₁, d₂, hp, hveq⟩
  obtain ⟨hns, _, hadj₁, hadj₂, _, _, _, _⟩ := h.validDocs.1 p d₁ d₂ hp
  have hadj : (pathGraph 4 □ pathGraph n).Adj (flipRow sp.hflip 3, ⟨sp.col + 1, by omega⟩) p :=
    (hveq.elim (· ▸ hadj₁) (· ▸ hadj₂)).symm
  rcases boxProd_adj.mp hadj with ⟨hr, hcol⟩ | ⟨hj_adj, hrow⟩
  · dsimp only at hr hcol
    have hp1 : p.1 = flipRow sp.hflip 2 := by
      rw [← flipRow_flipRow sp.hflip p.1]
      have := (flipRow_adj_iff sp.hflip 3 (flipRow sp.hflip p.1)).mp (by simpa using hr)
      generalize flipRow sp.hflip p.1 = m at this ⊢; fin_cases m <;> simp [pathGraph_adj] at this ⊢
    have hp_eq : p = (flipRow sp.hflip 2, ⟨sp.col + 1, by omega⟩) := Prod.ext hp1 hcol.symm
    exact hnsound (by rw [← hp_eq]; simp [hp])
  · dsimp only at hj_adj hrow
    rcases p with ⟨rp, jp⟩; dsimp only at hj_adj hrow hns; subst hrow
    rcases pathGraph_adj.mp hj_adj with hlt | hgt
    · have hp_col : (jp : ℤ) = (sp.col : ℤ) + 2 := by dsimp at hlt; omega
      rw [← hp_col, colAt_fin] at h32
      exact hns (isSafeVertex_of_isSome (by simp [h32]))
    · exact hns (isSafeVertex_of_flip_row c sp.hflip jp (Or.inr rfl))

end FrameAndDeltaDissolution

/-! ### 4. Exhaustive Case 1 / Case 2 / Case 3 Partition Predicates -/

section CasePartition

/-- Predicate stating that Bob's move `vB` triggers the Case 1 special-configuration handler for
`sp` (matching Cases $1\Delta$, $1\Delta'$, $1\Lambda$, $1\Lambda'$ of `arXiv:2412.17668v1`, with
1-column blocks at `sp.col - 2` of $\Lambda$/$\Lambda'$ routed to Case $2\alpha F / 2\alpha'$ as
specified in Section 3). -/
def SpecialConfig.HitsCase1 {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (sp : SpecialConfig) (vB : Fin 4 × Fin n) : Prop :=
  let j : ℤ := sp.col; let d := stepDir sp.isRight
  match sp.kind with
  | .D => (vB.2 : ℤ) = j + 1 ∨ (vB.2 : ℤ) = j + 2
  | .DP =>
    (vB.1 = flipRow sp.hflip 1 ∧ (vB.2 : ℤ) = j - d) ∨
      (vB.2 : ℤ) = j ∨ (vB.2 : ℤ) = j + d ∨ (vB.2 : ℤ) = j + 2 * d
  | .DP2 =>
    (vB.1 = flipRow sp.hflip 1 ∧ (vB.2 : ℤ) = j - d) ∨ (vB.2 : ℤ) = j ∨ (vB.2 : ℤ) = j + d
  | .L | .L2 =>
    (vB.2 : ℤ) = j ∨ (vB.2 : ℤ) = j - 1 ∨ ((vB.2 : ℤ) = j - 2 ∧ ¬ IsSingleColBlock c vB.2)
  | .LP | .LP2 =>
    (vB.2 : ℤ) = j + 1 ∨ (vB.2 : ℤ) = j ∨ (vB.2 : ℤ) = j - 1 ∨
      ((vB.2 : ℤ) = j - 2 ∧ ¬ IsSingleColBlock c vB.2)

lemma SpecialConfig.hitsCase1_D_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {sp : SpecialConfig} {vB : Fin 4 × Fin n} (hk : sp.kind = .D) :
    sp.HitsCase1 c vB ↔ (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) + 2 := by
  simp [HitsCase1, hk]

lemma SpecialConfig.hitsCase1_DP_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {sp : SpecialConfig} {vB : Fin 4 × Fin n} (hk : sp.kind = .DP) :
    sp.HitsCase1 c vB ↔
      (vB.1 = flipRow sp.hflip 1 ∧ (vB.2 : ℤ) = (sp.col : ℤ) - stepDir sp.isRight) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) ∨ (vB.2 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight ∨
      (vB.2 : ℤ) = (sp.col : ℤ) + 2 * stepDir sp.isRight := by
  simp [HitsCase1, hk]

lemma SpecialConfig.hitsCase1_DP2_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {sp : SpecialConfig} {vB : Fin 4 × Fin n} (hk : sp.kind = .DP2) :
    sp.HitsCase1 c vB ↔
      (vB.1 = flipRow sp.hflip 1 ∧ (vB.2 : ℤ) = (sp.col : ℤ) - stepDir sp.isRight) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) ∨ (vB.2 : ℤ) = (sp.col : ℤ) + stepDir sp.isRight := by
  simp [HitsCase1, hk]

lemma SpecialConfig.hitsCase1_L_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {sp : SpecialConfig} {vB : Fin 4 × Fin n} (hk : sp.kind = .L) :
    sp.HitsCase1 c vB ↔
      (vB.2 : ℤ) = (sp.col : ℤ) ∨ (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) := by
  simp [HitsCase1, hk]

lemma SpecialConfig.hitsCase1_L2_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {sp : SpecialConfig} {vB : Fin 4 × Fin n} (hk : sp.kind = .L2) :
    sp.HitsCase1 c vB ↔
      (vB.2 : ℤ) = (sp.col : ℤ) ∨ (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) := by
  simp [HitsCase1, hk]

lemma SpecialConfig.hitsCase1_LP_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {sp : SpecialConfig} {vB : Fin 4 × Fin n} (hk : sp.kind = .LP) :
    sp.HitsCase1 c vB ↔
      (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) := by
  simp [HitsCase1, hk]

lemma SpecialConfig.hitsCase1_LP2_iff {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {sp : SpecialConfig} {vB : Fin 4 × Fin n} (hk : sp.kind = .LP2) :
    sp.HitsCase1 c vB ↔
      (vB.2 : ℤ) = (sp.col : ℤ) + 1 ∨ (vB.2 : ℤ) = (sp.col : ℤ) ∨
      (vB.2 : ℤ) = (sp.col : ℤ) - 1 ∨
      ((vB.2 : ℤ) = (sp.col : ℤ) - 2 ∧ ¬ IsSingleColBlock c vB.2) := by
  simp [HitsCase1, hk]

/-- Predicate stating that Bob's move `vB` colors a doctor triggering Case 1-doc or
Case $1\gamma$-doc (i.e., `vB` is a doctor of some patient `p`, and either `p` is not on a border
or `vB` is the interior doctor `vB.2 ≠ p.2`). -/
def IsCase1DoctorTrigger {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (vB : Fin 4 × Fin n) : Prop :=
  ∃ p d₁ d₂, docs p = some (d₁, d₂) ∧ (vB = d₁ ∨ vB = d₂) ∧
    (vB.2 ≠ p.2 ∨ (¬ IsLeftBorder c p.2 ∧ ¬ IsRightBorder c p.2))

lemma isCase1DoctorTrigger_iff {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4)) (docs : DoctorMap n)
    (vB : Fin 4 × Fin n) :
    IsCase1DoctorTrigger c docs vB ↔
      ∃ p d₁ d₂, docs p = some (d₁, d₂) ∧ (vB = d₁ ∨ vB = d₂) ∧
        (vB.2 ≠ p.2 ∨ (¬ IsLeftBorder c p.2 ∧ ¬ IsRightBorder c p.2)) := Iff.rfl

end CasePartition

end Papers.arxiv_2412_17668
