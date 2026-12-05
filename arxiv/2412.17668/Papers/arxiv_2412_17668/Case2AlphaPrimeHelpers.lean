module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case2Alpha

import Mathlib.Tactic.FinCases

/-!
# Helpers for Case $2\alpha'$ (Non-Free Single-Column $\alpha$-Border)

Geometry, border-inspection, doctor-assignment, rightward single-column-block step assembly, and
leftward merge helpers supporting Case $2\alpha'$ of Alice's winning $4$-coloring strategy on
$P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3, Figure `fig:nextMoveAliceX2`). All proofs use
standard Lean axioms.

## Main declarations

- `singleCol_right_dichotomy`, `leftBorder_r1_some_safe_r2`, `leftBorder_r1_r3_some_info`
- `case2_step_single_right_nonborder`: rightward single-column-block master step lemma.
- `new_doc_col_jM1_ok`, `single_left_clean`, `single_left_top_patient`: leftward merge helpers.

## Source correspondence

Corresponds to `arXiv:2412.17668v1`, Section 3, Case $2\alpha'$ (Figure `fig:nextMoveAliceX2`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Private Geometry, Border Inspection, and Doctor Helpers -/

section Helpers

lemma forall_row_flip (hf : Bool) {P : Fin 4 → Prop}
    (h0 : P (flipRow hf 0)) (h1 : P (flipRow hf 1))
    (h2 : P (flipRow hf 2)) (h3 : P (flipRow hf 3)) (r : Fin 4) : P r := by
  rw [← flipRow_flipRow hf r]; generalize flipRow hf r = k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

lemma colAt_update_ne_col {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (v : Fin 4 × Fin n) (val : Option (Fin 4)) (r : Fin 4) {k : ℤ} (hk : k ≠ (v.2 : ℤ)) :
    colAt (Function.update c v val) r k = colAt c r k := by
  rw [colAt_update]; exact ite_eq_right_iff.mpr fun h' ↦ False.elim (hk h'.2)

lemma colAt_update_ne_row {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (v : Fin 4 × Fin n) (val : Option (Fin 4)) {r : Fin 4} (k : ℤ) (hr : r ≠ v.1) :
    colAt (Function.update c v val) r k = colAt c r k := by
  rw [colAt_update]; exact ite_eq_right_iff.mpr fun h' ↦ False.elim (hr h'.1)

lemma flipRow_ne (hf : Bool) {r₁ r₂ : Fin 4} (h : r₁ ≠ r₂) :
    flipRow hf r₁ ≠ flipRow hf r₂ := fun heq ↦ h ((flipRow_inj hf).mp heq)

lemma update2_nextCol_none {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB aA : Fin 4} {hf : Bool} {rA r : Fin 4} {j₁ : Fin n}
    (hemp : ColEmpty c j₁) (hne₁ : j₁ ≠ vB.2) (hr : r ≠ rA) :
    Function.update (Function.update c vB (some aB)) (flipRow hf rA, j₁) (some aA)
      (flipRow hf r, j₁) = none := by
  rw [Function.update_of_ne (fun h' ↦ hr ((flipRow_inj hf).mp (Prod.mk.inj h').1)),
    Function.update_of_ne (fun h' ↦ hne₁ (Prod.mk.inj h').2), ← colAt_fin c]
  exact hemp _

lemma isSafe_update_self {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (v : Fin 4 × Fin n) (a : Fin 4) :
    IsSafeVertex (Function.update c v (some a)) v :=
  isSafeVertex_of_isSome (by simp)

lemma colEmpty_of_ext_imp {n : ℕ} {c₀ c₂ : Fin 4 × Fin n → Option (Fin 4)}
    (hext : ∀ u a, c₀ u = some a → c₂ u = some a) {k : ℤ}
    (h : ColEmpty c₂ k) : ColEmpty c₀ k := by
  by_contra hne
  exact case2_not_colEmpty_of_ext hext hne h

lemma adj_flip_vert {n : ℕ} (hf : Bool) {r₁ r₂ : Fin 4}
    (hr : (pathGraph 4).Adj r₁ r₂) (j : Fin n) :
    (pathGraph 4 □ pathGraph n).Adj (flipRow hf r₁, j) (flipRow hf r₂, j) :=
  boxProd_adj_left.mpr ((flipRow_adj_iff hf r₁ r₂).mpr hr)

lemma adj_horiz_of_diff_one {n : ℕ} {j₁ j₂ : Fin n}
    (hd : (j₂ : ℤ) = (j₁ : ℤ) + 1 ∨ (j₂ : ℤ) = (j₁ : ℤ) - 1) (r : Fin 4) :
    (pathGraph 4 □ pathGraph n).Adj (r, j₁) (r, j₂) :=
  boxProd_adj_right.mpr (pathGraph_adj.mpr (by rcases hd with h | h <;> omega))

lemma safe_col_of_alpha {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {hf : Bool} {j : Fin n} {a : Fin 4}
    (h0 : colAt c (flipRow hf 0) j = some a) (h2 : colAt c (flipRow hf 2) j = some a) (r : Fin 4) :
    IsSafeVertex c (r, j) := by
  refine forall_row_flip hf (P := fun r ↦ IsSafeVertex c (r, j))
    (isSafeVertex_of_flip_row c hf j (Or.inl rfl))
    (isSafeVertex_of_flip_vert h0 h2) ?_ (isSafeVertex_of_flip_row c hf j (Or.inr rfl)) r
  exact isSafeVertex_of_isSome (by rw [colAt_fin] at h2; simp [h2])

lemma isLegal_stepCol {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB aA : Fin 4} {hf isRight : Bool} {rA : Fin 4} {j₁ : Fin n}
    (hemp : ColEmpty c j₁) (hj₁ : (j₁ : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (hprev : colAt (Function.update c vB (some aB)) (flipRow hf rA) vB.2 ≠ some aA)
    (hnext : colAt c (flipRow hf rA) ((vB.2 : ℤ) + 2 * stepDir isRight) ≠ some aA) :
    (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf rA, j₁) aA := by
  have hd := case2_stepDir_eq_one_or_neg_one isRight
  have hne1 : (j₁ : ℤ) ≠ (vB.2 : ℤ) := by rcases hd with h' | h' <;> omega
  have hne2 : (vB.2 : ℤ) + 2 * stepDir isRight ≠ (vB.2 : ℤ) := by
    rcases hd with h' | h' <;> omega
  rw [isLegalColorMove_grid_flip_iff hf isRight]
  refine ⟨?_, fun r' _ ↦ ?_, ?_, ?_⟩
  · rw [colAt_update_ne_col _ _ _ _ hne1]; exact hemp _
  · rw [colAt_update_ne_col _ _ _ _ hne1, hemp _]; simp
  · rwa [show (j₁ : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
  · rw [show (j₁ : ℤ) + stepDir isRight = (vB.2 : ℤ) + 2 * stepDir isRight by omega,
      colAt_update_ne_col _ _ _ _ hne2]
    exact hnext

lemma not_inBlock_docs_empty {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {k : Fin n} (hnb : ¬ InBlock c k) :
    (∀ r : Fin 4, ¬ IsDoctor docs (r, k)) ∧ (∀ r : Fin 4, docs (r, k) = none) :=
  ⟨fun _ ↦ h.not_isDoctor_of_not_inBlock hnb, fun r ↦ by
    by_contra hne
    exact hnb (h.sound_inBlock (Option.isSome_iff_ne_none.mpr hne))⟩

/-- A single-column block `j` is either the rightmost column `n - 1`, or satisfies `j + 2 < n`
with column `j + 1` empty and outside all blocks. -/
lemma singleCol_right_dichotomy {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {j : Fin n}
    (hsc : IsSingleColBlock c j) :
    j.val + 1 = n ∨
    (∃ h2 : j.val + 2 < n, ColEmpty c ((j : ℤ) + 1) ∧ ¬ InBlock c ⟨j.val + 1, by omega⟩) := by
  by_cases hlt : j.val + 1 < n
  · have hnb : ¬ InBlock c ⟨j.val + 1, hlt⟩ := hsc.2 hlt
    have hemp : ColEmpty c ((j : ℤ) + 1) := by
      by_contra hne
      exact hnb (Or.inl (by simpa [Nat.cast_add, Nat.cast_one] using hne))
    have h2 : j.val + 2 < n := by
      by_contra hge
      have hlast : j.val + 1 + 1 = n := by omega
      have hprev : ¬ ColEmpty c (((⟨j.val + 1, hlt⟩ : Fin n) : ℤ) - 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using hsc.1.not_colEmpty
      exact hnb (Or.inr ⟨hlast, Nat.succ_pos j.val, hprev⟩)
    exact Or.inr ⟨h2, hemp, hnb⟩
  · exact Or.inl (by omega)

/-- On any border `k` (left or right), if `(flipRow hf 1, k)` is colored and `(flipRow hf 2, k)`
is uncolored, then `(flipRow hf 2, k)` is not a doctor. -/
lemma not_isDoctor_of_border_r1_some_r2_none {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {specials : List SpecialConfig}
    (h : ValidGridState c docs specials) {k : Fin n} {isRight hf : Bool} {a : Fin 4}
    (hk : IsBorderInDir c k isRight)
    (h1 : colAt c (flipRow hf 1) k = some a) (h2 : colAt c (flipRow hf 2) k = none) :
    ¬ IsDoctor docs (flipRow hf 2, k) := by
  rcases h.border_valid hk with ⟨hf', a', _, h2', hd1', _, _⟩ | hbeta |
    ⟨_, hf', _, _, _, h1', h2', _⟩ | hdelta | hpi
  · cases hf <;> cases hf' <;>
      simp only [flipRow_false, flipRow_true_one, flipRow_true_two] at h2 h2' hd1' ⊢
    · rw [h2] at h2'; cases h2'
    · exact hd1'
    · exact hd1'
    · rw [h2] at h2'; cases h2'
  · exact h.not_isDoctor_of_beta hk hbeta _
  · exfalso
    cases hf <;> cases hf' <;>
      simp only [flipRow_false, flipRow_true_one, flipRow_true_two] at h1 h1' h2'
    · rw [h1] at h1'; cases h1'
    · rw [h1] at h2'; cases h2'
    · rw [h1] at h2'; cases h2'
    · rw [h1] at h1'; cases h1'
  · exact h.not_isDoctor_of_delta hk hdelta _
  · exact h.not_isDoctor_of_pi hpi _

/-- On a left border `k` with `(flipRow hf 1, k) = some a`, vertex `(flipRow hf 2, k)` is safe
(since `k` cannot be in configuration $\gamma$). -/
lemma leftBorder_r1_some_safe_r2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {k : Fin n} {hf : Bool} {a : Fin 4} (hlb : IsLeftBorder c k)
    (h1 : colAt c (flipRow hf 1) k = some a) :
    IsSafeVertex c (flipRow hf 2, k) := by
  rcases h.leftBorder_valid hlb with ⟨hf', a', h0', h2', _, _, hne⟩ | hbeta |
    ⟨_, hf', _, _, _, h1', h2', _⟩ | hdelta | hpi
  · exact (observation_border_safe_or_sound (docs := fun _ ↦ none) (isRight := false)
      (Or.inl ⟨hf', a', h0', h2', (fun ⟨_, _, _, h', _⟩ ↦ by cases h'),
        (fun ⟨_, _, _, h', _⟩ ↦ by cases h'), hne⟩)
      (flipRow hf 2)).resolve_right (by simp)
  · exact (observation_border_safe_or_sound (docs := fun _ ↦ none)
      (Or.inr (Or.inl hbeta)) (flipRow hf 2)).resolve_right (by simp)
  · exfalso
    cases hf <;> cases hf' <;>
      simp only [flipRow_false, flipRow_true_one, flipRow_true_two] at h1 h1' h2'
    · rw [h1] at h1'; cases h1'
    · rw [h1] at h2'; cases h2'
    · rw [h1] at h2'; cases h2'
    · rw [h1] at h1'; cases h1'
  · exact (observation_border_safe_or_sound (docs := fun _ ↦ none)
      (Or.inr (Or.inr (Or.inr (Or.inl hdelta)))) (flipRow hf 2)).resolve_right (by simp)
  · exact (observation_border_safe_or_sound (docs := fun _ ↦ none)
      (Or.inr (Or.inr (Or.inr (Or.inr hpi)))) (flipRow hf 2)).resolve_right (by simp)

/-- On a left border `k` with `(flipRow hf 1, k) = some a` and `(flipRow hf 3, k) = some a`,
vertex `(flipRow hf 2, k)` is uncolored and not a doctor; moreover, if column `k + 1` is empty,
then `(flipRow hf 0, k)` is also uncolored and not a doctor. -/
lemma leftBorder_r1_r3_some_info {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {k : Fin n} {hf : Bool} {a : Fin 4} (hlb : IsLeftBorder c k)
    (h1 : colAt c (flipRow hf 1) k = some a) (h3 : colAt c (flipRow hf 3) k = some a) :
    colAt c (flipRow hf 2) k = none ∧ ¬ IsDoctor docs (flipRow hf 2, k) ∧
    (ColEmpty c ((k : ℤ) + 1) →
      colAt c (flipRow hf 0) k = none ∧ ¬ IsDoctor docs (flipRow hf 0, k)) := by
  have h2_none : colAt c (flipRow hf 2) k = none := by
    rcases h.leftBorder_prop5 hlb with ⟨hf', _, _, h1', _⟩ | ⟨_, hf', _, _, _, h1', h2', _⟩ |
      ⟨hf', a', b', hab, h3', h2', h1', _⟩ | ⟨hf', a', b', e', hab, hae, _, h0', h3', h2', h1', _⟩ |
      ⟨sp, hm, hlam, hcol⟩ | ⟨hf', _, _, _, h1', _, _, _⟩
    · cases hf <;> cases hf' <;>
        simp only [flipRow_false, flipRow_true_one, flipRow_true_two] at h1 h1' ⊢
      · rw [h1] at h1'; cases h1'
      · exact h1'
      · exact h1'
      · rw [h1] at h1'; cases h1'
    · exfalso; cases hf <;> cases hf' <;>
        simp only [flipRow_false, flipRow_true_one, flipRow_true_two] at h1 h1' h2'
      · rw [h1] at h1'; cases h1'
      · rw [h1] at h2'; cases h2'
      · rw [h1] at h2'; cases h2'
      · rw [h1] at h1'; cases h1'
    · exfalso; cases hf <;> cases hf' <;>
        simp only [flipRow_false, flipRow_true_one, flipRow_true_two,
          flipRow_true_three] at h1 h3 h1' h2' h3'
      · exact hab ((Option.some.inj (h3'.symm.trans h3)).trans
          (Option.some.inj (h1.symm.trans h1')))
      · rw [h1] at h2'; cases h2'
      · rw [h1] at h2'; cases h2'
      · exact hab ((Option.some.inj (h3'.symm.trans h3)).trans
          (Option.some.inj (h1.symm.trans h1')))
    · exfalso; cases hf <;> cases hf' <;>
        simp only [flipRow_false, flipRow_true_zero, flipRow_true_one, flipRow_true_two,
          flipRow_true_three] at h1 h3 h0' h1' h2' h3'
      · exact hae ((Option.some.inj (h3'.symm.trans h3)).trans
          (Option.some.inj (h1.symm.trans h1')))
      · exact hab ((Option.some.inj (h0'.symm.trans h3)).trans
          (Option.some.inj (h1.symm.trans h2')))
      · exact hab ((Option.some.inj (h0'.symm.trans h3)).trans
          (Option.some.inj (h1.symm.trans h2')))
      · exact hae ((Option.some.inj (h3'.symm.trans h3)).trans
          (Option.some.inj (h1.symm.trans h1')))
    · have hv := h.validSpecials hm
      have h1sp : colAt c (flipRow sp.hflip 1) k = none := by
        have hcz : (sp.col : ℤ) = (k : ℤ) := by omega
        cases hk : sp.kind <;> rw [hk] at hlam
        · exact False.elim (SpecialKind.isLambda_D hlam)
        · exact False.elim (SpecialKind.isLambda_DP hlam)
        · exact False.elim (SpecialKind.isLambda_DP2 hlam)
        · rw [SpecialConfig.valid_L_iff hk] at hv; obtain ⟨_, _, _, _, _, _, _, h1', _⟩ := hv
          rwa [← hcz]
        · rw [SpecialConfig.valid_L2_iff hk] at hv; obtain ⟨_, _, _, _, _, _, _, h1', _⟩ := hv
          rwa [← hcz]
        · rw [SpecialConfig.valid_LP_iff hk] at hv; obtain ⟨_, _, _, _, _, _, _, h1', _⟩ := hv
          rwa [← hcz]
        · rw [SpecialConfig.valid_LP2_iff hk] at hv; obtain ⟨_, _, _, _, _, _, _, h1', _⟩ := hv
          rwa [← hcz]
      cases hf <;> cases hsf : sp.hflip <;>
        simp only [hsf, flipRow_false, flipRow_true_one, flipRow_true_two] at h1 h1sp ⊢
      · rw [h1] at h1sp; cases h1sp
      · exact h1sp
      · exact h1sp
      · rw [h1] at h1sp; cases h1sp
    · cases hf <;> cases hf' <;>
        simp only [flipRow_false, flipRow_true_one, flipRow_true_two] at h1 h1' ⊢
      · rw [h1] at h1'; cases h1'
      · exact h1'
      · exact h1'
      · rw [h1] at h1'; cases h1'
  refine ⟨h2_none, not_isDoctor_of_border_r1_some_r2_none h ((isBorderInDir_false c k).mpr hlb) h1
    h2_none, fun hemp_p1 ↦ ?_⟩
  have hnext : ∀ r : Fin 4, colAt c r ((k : ℤ) - stepDir false) = none := fun r ↦ by
    simpa [stepDir_false] using hemp_p1 r
  rcases h.leftBorder_prop5 hlb with ⟨_, _, _, _, hprev | ⟨hc, _⟩⟩ |
    ⟨_, _, _, _, _, _, _, hm2, _⟩ | ⟨_, _, _, _, _, _, _, hm2⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hne⟩ |
    ⟨sp, hm, hlam, hcol⟩ | ⟨hf', _, _, _, h1', h3', _, hd3'⟩
  · rw [hnext] at hprev; cases hprev
  · cases hc
  · rw [hnext] at hm2; cases hm2
  · rw [hnext] at hm2; cases hm2
  · exact False.elim (hne fun r ↦ hnext r)
  · exfalso
    have hv := h.validSpecials hm
    have hcz : (sp.col : ℤ) = (k : ℤ) := by omega
    cases hk : sp.kind <;> rw [hk] at hlam
    · exact SpecialKind.isLambda_D hlam
    · exact SpecialKind.isLambda_DP hlam
    · exact SpecialKind.isLambda_DP2 hlam
    · rw [SpecialConfig.valid_L_iff hk] at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1⟩ := hv
      rw [hcz, hemp_p1] at hp1; cases hp1
    · rw [SpecialConfig.valid_L2_iff hk] at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp1⟩ := hv
      rw [hcz, hemp_p1] at hp1; cases hp1
    · rw [SpecialConfig.valid_LP_iff hk] at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp3, _⟩ := hv
      rw [hcz, hemp_p1] at hp3; cases hp3
    · rw [SpecialConfig.valid_LP2_iff hk] at hv
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp3, _⟩ := hv
      rw [hcz, hemp_p1] at hp3; cases hp3
  · cases hf <;> cases hf' <;>
      simp only [flipRow_false, flipRow_true_zero, flipRow_true_one,
        flipRow_true_three] at h1 h1' h3' hd3' ⊢
    · rw [h1] at h1'; cases h1'
    · exact ⟨h3', hd3'⟩
    · exact ⟨h3', hd3'⟩
    · rw [h1] at h1'; cases h1'

/-- Conditionally adds a new patient `p` with doctors `(d₁, d₂)` to `cleanDocs c₂ docs`, exposing
monotonicity and doctor containment directly relative to `cleanDocs c₂ docs`. -/
lemma add_patient_clean {n : ℕ}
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
      (∀ q x, cleanDocs c₂ docs q = some x → docs₁ q = some x) ∧
      (∀ v, IsDoctor docs₁ v → IsDoctor (cleanDocs c₂ docs) v ∨ v = d₁ ∨ v = d₂) ∧
      (IsSafeVertex c₂ p ∨ IsSoundVertex docs₁ p) := by
  by_cases hsp : IsSafeVertex c₂ p
  · exact ⟨cleanDocs c₂ docs, hvd, hsound_in, fun _ _ hq ↦ hq, fun _ hv ↦ Or.inl hv, Or.inl hsp⟩
  · let docs₁ := Function.update (cleanDocs c₂ docs) p (some (d₁, d₂))
    refine ⟨docs₁, ?_, ?_, ?_, ?_, Or.inr (by simp [docs₁])⟩
    · exact validDoctorMap_update_some hvd hsp hne hadj₁ hadj₂ hc₁ hc₂ hs₁ hs₂
        (fun h' ↦ hnd₁ (isDoctor_update_none_imp h'))
        (fun h' ↦ hnd₂ (isDoctor_update_none_imp h'))
    · intro v hv; by_cases hvp : v = p
      · exact hvp ▸ hp_in
      · dsimp only [docs₁] at hv; rw [isSoundVertex_iff, Function.update_of_ne hvp] at hv
        exact hsound_in v hv
    · intro q ⟨x₁, x₂⟩ hq
      have hqp : q ≠ p := fun heq ↦ by
        subst heq; have := ((cleanDocs_eq_some_iff c₂ docs q x₁ x₂).mp hq).2
        rw [hp_none] at this; cases this
      dsimp only [docs₁]; rwa [Function.update_of_ne hqp]
    · rintro v ⟨q, x₁, x₂, hq, hv⟩
      by_cases hqp : q = p
      · subst hqp; simp only [docs₁, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
        rcases hq with ⟨rfl, rfl⟩; exact Or.inr hv
      · dsimp only [docs₁] at hq; rw [Function.update_of_ne hqp] at hq
        exact Or.inl ⟨q, x₁, x₂, hq, hv⟩

/-- Extending a doctor map monotonically while only creating new doctors in columns with a nonempty
left neighbor and either a nonempty right neighbor or index `n - 1` preserves `SpecialConfig.Valid`.
-/
private lemma specialValid_of_docs_nonborder {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs₀ docs₁ : DoctorMap n} {sp : SpecialConfig}
    (hmono : ∀ v x, docs₀ v = some x → docs₁ v = some x)
    (hnew : ∀ v : Fin 4 × Fin n, IsDoctor docs₁ v → IsDoctor docs₀ v ∨
      (¬ ColEmpty c ((v.2 : ℤ) - 1) ∧ (v.2.val + 1 = n ∨ ¬ ColEmpty c ((v.2 : ℤ) + 1))))
    (h : sp.Valid c docs₀) : sp.Valid c docs₁ := by
  have hndL : ∀ (v : Fin 4 × Fin n), ColEmpty c ((v.2 : ℤ) - 1) →
      ¬ IsDoctor docs₀ v → ¬ IsDoctor docs₁ v := fun v hemp h0 h1 ↦
    (hnew v h1).elim h0 fun ⟨hl, _⟩ ↦ hl hemp
  have hndR : ∀ (v : Fin 4 × Fin n), v.2.val + 1 < n → ColEmpty c ((v.2 : ℤ) + 1) →
      ¬ IsDoctor docs₀ v → ¬ IsDoctor docs₁ v := fun v hlt hemp h0 h1 ↦
    (hnew v h1).elim h0 fun ⟨_, hr⟩ ↦ hr.elim (fun hlast ↦ by omega) (fun hne ↦ hne hemp)
  cases hk : sp.kind
  · rw [SpecialConfig.valid_D_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3, hd0, hd2⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h01, h11, h21, h31, h02, h12, h22, h32, he3,
      hndR _ (by dsimp; omega) (by simpa [Nat.cast_add, add_assoc] using he3) hd0,
      hndR _ (by dsimp; omega) (by simpa [Nat.cast_add, add_assoc] using he3) hd2⟩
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
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hndL _ hemp hd1,
      hndR _ (by dsimp; omega) (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega]) hd0,
      hndR _ (by dsimp; omega) (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega]) hd2, hm0, hm2, e, heb, hp1⟩
  · rw [SpecialConfig.valid_L2_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, e, heb, hp1⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hndL _ hemp hd1,
      hndR _ (by dsimp; omega) (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega]) hd0,
      hndR _ (by dsimp; omega) (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega]) hd2, hne3, hcol2, e, heb, hp1⟩
  · rw [SpecialConfig.valid_LP_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hm0, hm2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hndL _ hemp hd1,
      hndR _ (by dsimp; omega) (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega]) hd0,
      hndR _ (by dsimp; omega) (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega]) hd2, hm0, hm2, hp0, hp1, hp2, hp3, hsafe,
      hdocs1.imp (hmono _ _) (hmono _ _)⟩
  · rw [SpecialConfig.valid_LP2_iff hk] at h ⊢
    obtain ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hd1, hd0, hd2,
      hne3, hcol2, hp0, hp1, hp2, hp3, hsafe, hdocs1⟩ := h
    exact ⟨hb, a, b, hab, h0, h2, h3, h1, hemp, hm1, hm3, hndL _ hemp hd1,
      hndR _ (by dsimp; omega) (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega]) hd0,
      hndR _ (by dsimp; omega) (by rwa [show ((⟨sp.col - 2, by omega⟩ : Fin n) : ℤ) + 1 =
        (sp.col : ℤ) - 1 by dsimp; omega]) hd2, hne3, hcol2, hp0, hp1, hp2, hp3, hsafe,
      hdocs1.imp (hmono _ _) (hmono _ _)⟩

/-- Single-column-block rightward master transition (Cases $2\alpha' 3$–$6$) allowing new doctors in
any non-border column (including column `n - 1` or column `j + 2` when an existing `.L/.LP` at
`j + 2` dissolves). -/
lemma case2_step_single_right_nonborder {n : ℕ}
    {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n} {specials : List SpecialConfig}
    (h : ValidGridState c docs specials) {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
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
    (hdocs_mono₀ : ∀ q x,
      cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs q = some x →
      docs₁ q = some x)
    (hnew_int : ∀ v, IsDoctor docs₁ v →
      IsDoctor (cleanDocs (Function.update (Function.update c vB (some aB)) vA (some aA)) docs) v ∨
      (¬ ColEmpty (Function.update (Function.update c vB (some aB)) vA (some aA)) ((v.2 : ℤ) - 1) ∧
        (v.2.val + 1 = n ∨
          ¬ ColEmpty (Function.update (Function.update c vB (some aB)) vA (some aA))
            ((v.2 : ℤ) + 1))))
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
  let docs₀ := cleanDocs c₂ docs
  obtain ⟨hc₂, hext, hagree⟩ := two_step_ext h.proper hB hA
  have hne_AB : vA.2 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hdocs_mono : ∀ q x, docs q = some x → ¬ IsSafeVertex c₂ q → q.2 ≠ vB.2 →
      docs₁ q = some x := fun q ⟨x₁, x₂⟩ hq hns _ ↦
    hdocs_mono₀ q (x₁, x₂) ((cleanDocs_eq_some_iff c₂ docs q x₁ x₂).mpr ⟨hns, hq⟩)
  let S_old : List SpecialConfig :=
    specials.filter fun sp ↦ !decide ((sp.kind = .L ∨ sp.kind = .LP) ∧
      (sp.col : ℤ) - 2 = (vB.2 : ℤ))
  have hno_D_hit : ∀ sp ∈ specials, sp.kind = .D → (sp.col : ℤ) + 3 ≠ (vA.2 : ℤ) := by
    intro sp hm hk h3A
    have hnh := hnoSpec sp hm; rw [SpecialConfig.hitsCase1_D_iff hk] at hnh; push Not at hnh
    exact hnh.2 (by omega)
  have hnd_rb : ∀ {k : Fin n} (r : Fin 4), IsRightBorder c₂ k →
      IsDoctor docs₁ (r, k) → IsDoctor docs (r, k) := fun {k} r hrb hd ↦
    (hnew_int (r, k) hd).elim isDoctor_cleanDocs_imp fun ⟨_, hr⟩ ↦
      False.elim (hr.elim (fun hlast ↦ by dsimp only at hlast; have := hrb.2.1; omega)
        fun hne ↦ hne hrb.2.2.1)
  have hnd_lb : ∀ {k : Fin n} (r : Fin 4), IsLeftBorder c₂ k →
      IsDoctor docs₁ (r, k) → IsDoctor docs (r, k) := fun {k} r hlb hd ↦
    (hnew_int (r, k) hd).elim isDoctor_cleanDocs_imp fun ⟨hl, _⟩ ↦ False.elim (hl hlb.2.2)
  refine ⟨vA, aA, docs₁, newSpecs ++ S_old, hA, hc₂, hvd₁, hsound_in₁, ?_, ?_, ?_, ?_, ?_,
    fun hn ↦ hext _ _ (h.anchor hn)⟩
  · intro sp hm; rcases List.mem_append.mp hm with hmn | hmo
    · exact hnew_specs sp hmn
    · obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hmo
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hkeep
      have hpr := special_preserve_of_case2 h hB hA hsc.1.not_colEmpty hA_nd
        (fun heq ↦ False.elim (hne_AB heq)) (Or.inr ⟨hjA_emp, Or.inl hjA_eq⟩)
        (docs₁ := docs₀)
        (fun q ⟨x₁, x₂⟩ hq hns _ ↦ (cleanDocs_eq_some_iff c₂ docs q x₁ x₂).mpr ⟨hns, hq⟩)
        (fun _ _ _ v hv _ ↦ isDoctor_cleanDocs_imp hv)
        (fun _ _ _ v hv _ ↦ isDoctor_cleanDocs_imp hv) hmem (hnoSpec sp hmem)
      rcases hpr with hv | ⟨hk, h3A, _⟩ | ⟨_, _, hAm, _⟩ | ⟨_, _, hAm, _⟩ | ⟨hk, hm2, _⟩
      · exact specialValid_of_docs_nonborder hdocs_mono₀ hnew_int hv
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
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB) (fun r hr ↦ hnd_rb r hrb hr) hbc₀
  · intro k hlb
    by_cases hkB : k = vB.2
    · exact hkB ▸ (hborder_jL (hkB ▸ hlb)).1
    · by_cases hkA : k = vA.2
      · exact False.elim (hborder_jAL (hkA ▸ hlb))
      · exact hasValidBorderConfig_of_case2_step h.proper hB hA hnoDoc hA_nd hkB hkA
          ((isBorderInDir_false c₂ k).mpr hlb)
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB) (fun r hr ↦ hnd_lb r hlb hr)
          (h.leftBorder_valid (isLeftBorder_of_ext_ne hext hagree hkB hkA hlb))
  · intro k hlb
    by_cases hkB : k = vB.2
    · obtain ⟨sp, hms, hlam, hcol⟩ := (hborder_jL (hkB ▸ hlb)).2
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨sp, List.mem_append_left S_old hms, hlam, hkB ▸ hcol⟩))))
    · by_cases hkA : k = vA.2
      · exact False.elim (hborder_jAL (hkA ▸ hlb))
      · refine leftBorder_prop5_of_case2_step h hB hA hnoDoc hA_nd hkB hkA hlb
          (fun r x hx hns ↦ hdocs_mono (r, k) x hx hns hkB) (fun r hr ↦ hnd_lb r hlb hr) ?_
        intro sp hm hl hcol
        have hkeep : ¬ ((sp.kind = .L ∨ sp.kind = .LP) ∧ (sp.col : ℤ) - 2 = (vB.2 : ℤ)) := by
          rintro ⟨_, hm2⟩
          have hcA : colAt c₂ vA.1 ((k : ℤ) - 1) = some aA := by
            rw [show (k : ℤ) - 1 = (vA.2 : ℤ) by omega, colAt_fin]; dsimp only [c₂]; simp
          have := hlb.2.2 vA.1; rw [hcA] at this; cases this
        exact ⟨sp, List.mem_append_right newSpecs
          (List.mem_filter.mpr ⟨hm, by simp [hkeep]⟩), hl, hcol⟩

end Helpers

/-! ### 2. Part A: Leftward Merge and Boundary Transitions (Cases $2\alpha' 0$–$2\alpha' 2$) -/

section PartA

/-- Doctor-column admissibility check for an empty column `jM1 = vB.2 - 1` when Alice plays in
`jM1` to merge a single-column block `vB.2` leftward. -/
lemma new_doc_col_jM1_ok {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {j jM1 : Fin n}
    (hlb : IsLeftBorder c j) (hnfree : ¬ IsFreeBorder c j false)
    (hext : ∀ u a, c u = some a → c₂ u = some a)
    (hjM1 : (jM1 : ℤ) = (j : ℤ) - 1) :
    (¬ IsLeftBorder c₂ jM1 ∧ ¬ IsRightBorder c₂ jM1) ∧
    (∀ sp ∈ specials, sp.kind = .D →
      (jM1 : ℤ) ≠ (sp.col : ℤ) + 1 ∧ (jM1 : ℤ) ≠ (sp.col : ℤ) + 2) ∧
    (∀ sp ∈ specials, sp.kind.IsLambda →
      (jM1 : ℤ) ≠ (sp.col : ℤ) ∧ (jM1 : ℤ) ≠ (sp.col : ℤ) - 2) := by
  have hemp : ColEmpty c jM1 := by rw [hjM1]; exact hlb.2.2
  have hB_ne : ¬ ColEmpty c₂ j := case2_not_colEmpty_of_ext hext hlb.not_colEmpty
  have h2_ne : ¬ ColEmpty c₂ ((j : ℤ) - 2) :=
    case2_not_colEmpty_of_ext hext (by
      have := (h.border_step_bounds (isRight := false) hlb).2.2.2.1 hnfree
      simpa [stepDir_false, sub_eq_add_neg] using this)
  refine ⟨⟨fun h' ↦ h2_ne (by simpa [show (jM1 : ℤ) - 1 = (j : ℤ) - 2 by omega] using h'.2.2),
      fun h' ↦ hB_ne (by simpa [show (jM1 : ℤ) + 1 = (j : ℤ) by omega] using h'.2.2.1)⟩,
    fun sp hm hk ↦ ?_, fun sp hm hl ↦ ?_⟩
  · have hvsp := (SpecialConfig.valid_D_iff hk).mp (h.validSpecials hm)
    obtain ⟨_, _, _, _, _, _, _, h11, _, _, _, h12, _⟩ := hvsp
    exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h11 (heq ▸ hemp),
      fun heq ↦ not_colEmpty_of_colAt_eq_some h12 (heq ▸ hemp)⟩
  · have hvsp := h.validSpecials hm
    cases hk : sp.kind <;> rw [hk] at hl
    · exact False.elim (SpecialKind.isLambda_D hl)
    · exact False.elim (SpecialKind.isLambda_DP hl)
    · exact False.elim (SpecialKind.isLambda_DP2 hl)
    · rw [SpecialConfig.valid_L_iff hk] at hvsp
      obtain ⟨_, _, _, _, h0, _, _, _, _, hm1, _⟩ := hvsp
      exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h0 (heq ▸ hemp),
        fun heq ↦ not_colEmpty_of_colAt_eq_some hm1 (heq ▸ hemp)⟩
    · rw [SpecialConfig.valid_L2_iff hk] at hvsp
      obtain ⟨_, _, _, _, h0, _, _, _, _, hm1, _⟩ := hvsp
      exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h0 (heq ▸ hemp),
        fun heq ↦ not_colEmpty_of_colAt_eq_some hm1 (heq ▸ hemp)⟩
    · rw [SpecialConfig.valid_LP_iff hk] at hvsp
      obtain ⟨_, _, _, _, h0, _, _, _, _, hm1, _⟩ := hvsp
      exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h0 (heq ▸ hemp),
        fun heq ↦ not_colEmpty_of_colAt_eq_some hm1 (heq ▸ hemp)⟩
    · rw [SpecialConfig.valid_LP2_iff hk] at hvsp
      obtain ⟨_, _, _, _, h0, _, _, _, _, hm1, _⟩ := hvsp
      exact ⟨fun heq ↦ not_colEmpty_of_colAt_eq_some h0 (heq ▸ hemp),
        fun heq ↦ not_colEmpty_of_colAt_eq_some hm1 (heq ▸ hemp)⟩

/-- Leftward merge helper for a single-column block `vB.2` when all vertices of `vA.2 = vB.2 - 1`
are safe under `c₂` and no new doctors are created. -/
lemma single_left_clean {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB vA : Fin 4 × Fin n} {aB aA a : Fin 4} {hf : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hsc : IsSingleColBlock c vB.2) (hnfree : ¬ IsFreeBorder c vB.2 false)
    (hjA : (vA.2 : ℤ) = (vB.2 : ℤ) - 1)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a) (h2 : colAt c (flipRow hf 2) vB.2 = some a)
    (h1 : colAt c (flipRow hf 1) vB.2 = none) (h3 : colAt c (flipRow hf 3) vB.2 = none)
    (hd1 : ¬ IsDoctor docs (flipRow hf 1, vB.2)) (hd3 : ¬ IsDoctor docs (flipRow hf 3, vB.2))
    (hndB : ¬ IsDoctor docs vB)
    (hblock_jA : ∀ r,
      IsSafeVertex (Function.update (Function.update c vB (some aB)) vA (some aA)) (r, vA.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  have hemp : ColEmpty c vA.2 := by rw [hjA]; exact hsc.1.2.2
  have hne : vA.2 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hnbA : ¬ InBlock c vA.2 := by
    rintro (hne' | ⟨hlast, _, _⟩)
    · exact hne' hemp
    · omega
  obtain ⟨hndA, _⟩ := not_inBlock_docs_empty h hnbA
  have hA_ne : ¬ ColEmpty c₂ vA.2 :=
    not_colEmpty_of_colAt_eq_some (r := vA.1) (a := aA) (by rw [colAt_fin]; simp [c₂])
  have hnb_jA := (new_doc_col_jM1_ok h hsc.1 hnfree hext hjA).1
  obtain ⟨hvd₁, hsound₁⟩ := h.cleanDocs_valid_of_case2 hB hA (hndA vA.1)
    (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩))
  have halpha_j : IsAlphaBorder c₂ (cleanDocs c₂ docs) vB.2 := by
    refine ⟨hf, a, colAt_of_ext hext h0, colAt_of_ext hext h2,
      fun hd ↦ hd1 (isDoctor_cleanDocs_imp hd), fun hd ↦ hd3 (isDoctor_cleanDocs_imp hd),
      fun b hb1 hb3 ↦ ?_⟩
    by_cases hv1 : vB.1 = flipRow hf 1
    · rw [colAt_update_ne_col _ _ _ _ (by omega),
        colAt_update_ne_row _ _ _ _ (by rw [hv1]; exact flipRow_ne hf (by decide)), h3] at hb3
      cases hb3
    · rw [colAt_update_ne_col _ _ _ _ (by omega),
        colAt_update_ne_row _ _ _ _ (Ne.symm hv1), h1] at hb1
      cases hb1
  exact case2_step_std (isRight := false) h hB hA hnoSpec hnoDoc (hndA vA.1) hsc.1
    (fun heq ↦ False.elim (hne heq))
    (Or.inr ⟨hemp, by simpa [stepDir_false, sub_eq_add_neg] using hjA⟩)
    (cleanDocs c₂ docs) hvd₁ hsound₁
    (fun q ⟨x₁, x₂⟩ hq hns _ ↦ (cleanDocs_eq_some_iff c₂ docs q x₁ x₂).mpr ⟨hns, hq⟩)
    (fun _ hv ↦ Or.inl (isDoctor_cleanDocs_imp hv))
    (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
    (fun r ↦ Or.inl (hblock_jA r))
    (fun _ ↦ Or.inl halpha_j)
    (fun hlb ↦ False.elim (hA_ne (by rw [hjA]; exact hlb.2.2)))
    (fun hrb ↦ False.elim (hnb_jA.2 hrb)) (fun hlb ↦ False.elim (hnb_jA.1 hlb))

/-- Leftward merge helper when Alice colors `(flipRow hf 3, jM1)` with `aA`, making
`(flipRow hf 2, jM1)` safe and `(flipRow hf 1, jM1)` sound with doctors `(flipRow hf 0, jM1)` and
`(flipRow hf 2, jM1)`. -/
lemma single_left_top_patient {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB aA a : Fin 4} {hf : Bool} {jM1 : Fin n}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf 3, jM1) aA)
    (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hnoDoc : ¬ IsCase1DoctorTrigger c docs vB)
    (hsc : IsSingleColBlock c vB.2) (hnfree : ¬ IsFreeBorder c vB.2 false)
    (hjM1 : (jM1 : ℤ) = (vB.2 : ℤ) - 1)
    (h0 : colAt c (flipRow hf 0) vB.2 = some a) (h2 : colAt c (flipRow hf 2) vB.2 = some a)
    (h1 : colAt c (flipRow hf 1) vB.2 = none) (h3 : colAt c (flipRow hf 3) vB.2 = none)
    (hd1 : ¬ IsDoctor docs (flipRow hf 1, vB.2)) (hd3 : ¬ IsDoctor docs (flipRow hf 3, vB.2))
    (hndB : ¬ IsDoctor docs vB)
    (hs2 : IsSafeVertex
      (Function.update (Function.update c vB (some aB)) (flipRow hf 3, jM1) (some aA))
      (flipRow hf 2, jM1)) :
    AliceRestores (Function.update c vB (some aB)) := by
  let vA : Fin 4 × Fin n := (flipRow hf 3, jM1)
  let c₂ := Function.update (Function.update c vB (some aB)) vA (some aA)
  obtain ⟨_, hext, _⟩ := two_step_ext h.proper hB hA
  have hemp : ColEmpty c jM1 := by rw [hjM1]; exact hsc.1.2.2
  have hne : jM1 ≠ vB.2 := fun heq ↦ by have := congrArg Fin.val heq; omega
  have hnbA : ¬ InBlock c jM1 := by
    rintro (hne' | ⟨hlast, _, _⟩)
    · exact hne' hemp
    · omega
  obtain ⟨hndA, hdocA⟩ := not_inBlock_docs_empty h hnbA
  have hcA : c₂ vA = some aA := by simp [c₂]
  have hA_ne : ¬ ColEmpty c₂ jM1 :=
    not_colEmpty_of_colAt_eq_some (r := flipRow hf 3) (a := aA) (by rw [colAt_fin]; exact hcA)
  have hdoc_ok := new_doc_col_jM1_ok h hsc.1 hnfree hext hjM1
  obtain ⟨hvd₀, hsound₀⟩ := h.cleanDocs_valid_of_case2 hB hA (hndA _)
    (fun p d₁ d₂ hp hv ↦ False.elim (hndB ⟨p, d₁, d₂, hp, hv⟩))
  obtain ⟨docs₁, hvd₁, hsound₁, hmono, hdoc_sub, hp_ok⟩ :=
    case2_add_patient hvd₀ hsound₀ (p := (flipRow hf 1, jM1))
      (d₁ := (flipRow hf 0, jM1)) (d₂ := (flipRow hf 2, jM1))
      (Or.inl hA_ne) (hdocA _)
      (fun heq ↦ flipRow_ne hf (by decide) (Prod.mk.inj heq).1)
      (adj_flip_vert hf (by rw [pathGraph_adj]; decide) jM1)
      (adj_flip_vert hf (by rw [pathGraph_adj]; decide) jM1)
      (update2_nextCol_none hemp hne (by decide))
      (update2_nextCol_none hemp hne (by decide))
      (isSafeVertex_of_flip_row _ hf jM1 (Or.inl rfl)) hs2
      (fun hd ↦ hndA _ (isDoctor_cleanDocs_imp hd))
      (fun hd ↦ hndA _ (isDoctor_cleanDocs_imp hd))
  have hnd_j : ∀ r : Fin 4, IsDoctor docs₁ (r, vB.2) → IsDoctor docs (r, vB.2) := fun r hd ↦
    (hdoc_sub _ hd).elim id fun heq ↦
      False.elim (heq.elim (fun h1' ↦ hne (Prod.mk.inj h1').2.symm)
        (fun h2' ↦ hne (Prod.mk.inj h2').2.symm))
  have halpha_j : IsAlphaBorder c₂ docs₁ vB.2 := by
    refine ⟨hf, a, colAt_of_ext hext h0, colAt_of_ext hext h2,
      fun hd ↦ hd1 (hnd_j _ hd), fun hd ↦ hd3 (hnd_j _ hd), fun b hb1 hb3 ↦ ?_⟩
    by_cases hv1 : vB.1 = flipRow hf 1
    · rw [colAt_update_ne_col _ _ _ _ (by dsimp [vA]; omega),
        colAt_update_ne_row _ _ _ _ (by rw [hv1]; exact flipRow_ne hf (by decide)), h3] at hb3
      cases hb3
    · rw [colAt_update_ne_col _ _ _ _ (by dsimp [vA]; omega),
        colAt_update_ne_row _ _ _ _ (Ne.symm hv1), h1] at hb1
      cases hb1
  refine case2_step_std (isRight := false) h hB hA hnoSpec hnoDoc (hndA _) hsc.1
    (fun heq ↦ False.elim (hne heq))
    (Or.inr ⟨hemp, by simpa [stepDir_false, sub_eq_add_neg] using hjM1⟩)
    docs₁ hvd₁ hsound₁ (fun q x hq hns _ ↦ hmono q x hq hns) (fun v hv ↦ ?_)
    (fun r ↦ Or.inl (safe_col_of_alpha (colAt_of_ext hext h0) (colAt_of_ext hext h2) r))
    (forall_row_flip hf (Or.inl (isSafeVertex_of_flip_row _ hf jM1 (Or.inl rfl)))
      hp_ok (Or.inl hs2) (Or.inl (isSafe_update_self _ _ _)))
    (fun _ ↦ Or.inl halpha_j)
    (fun hlb ↦ False.elim (hA_ne (by rw [hjM1]; exact hlb.2.2)))
    (fun hrb ↦ False.elim (hdoc_ok.1.2 hrb)) (fun hlb ↦ False.elim (hdoc_ok.1.1 hlb))
  rcases hdoc_sub v hv with h0' | rfl | rfl
  · exact Or.inl h0'
  · exact Or.inr hdoc_ok
  · exact Or.inr hdoc_ok

end PartA

end Papers.arxiv_2412_17668
