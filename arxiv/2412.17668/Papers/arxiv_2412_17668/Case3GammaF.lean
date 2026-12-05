module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case3Free

import Mathlib.Tactic.FinCases

/-!
# Case 3 Free-Border Moves: Configuration $\gamma$

Formalization of Case $3\gamma F$ (subcases $3\gamma F 1$ through $3\gamma F 8$, including the
creation of special configuration $\Delta'$) of Alice's winning $4$-coloring strategy on
$P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3).

## Main declarations

- `step_case3_gammaF`: Case $3\gamma F$ (empty column adjacent to a free $\gamma$-border)

## Source correspondence

Corresponds to Case $3\gamma F$ (subcases $3\gamma F 1$–$3\gamma F 8$ and Figure `fig-6gamma`) in
`arXiv:2412.17668v1`, Section 3 (`Graph coloring game in P_4 \times P_n`).

## Formalization Notes

None (in $3\gamma F 4$ the prose writes $v_{3,j}$ whereas Figure `fig-6gamma` places Alice's move at
$v_{3,j+2}$, and in $3\gamma F 5$ the extra condition $c(v_{1,j+3}) \neq c$ is automatic by proper
coloring from $c(v_{3,j+3}) = c$; our formalization follows the figure and graph structure).
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Local Helpers -/

section LocalHelpers

private lemma not_colEmpty_two {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB vA : Fin 4 × Fin n} {aB aA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove (Function.update c vB (some aB)) vA aA)
    {k : ℤ} (hne : ¬ ColEmpty c k) :
    ¬ ColEmpty (Function.update (Function.update c vB (some aB)) vA (some aA)) k := by
  intro hemp; apply hne; intro r; by_contra h
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h
  have hb := colAt_eq_some_imp_bounds ha
  rw [colAt_of_bounds c r hb.1 hb.2] at ha
  have h0 := hemp r; rw [colAt_of_bounds _ r hb.1 hb.2, ext_of_two_moves hB hA ha] at h0
  cases h0

private lemma colAt_two_A {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (vB vA : Fin 4 × Fin n) (aB aA : Fin 4) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.1 vA.2 = some aA := by
  rw [colAt_fin, Function.update_self]

private lemma colAt_two_B {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB vA : Fin 4 × Fin n} (hne : vB ≠ vA) (aB aA : Fin 4) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.1 vB.2 = some aB := by
  rw [colAt_fin, Function.update_of_ne hne, Function.update_self]

private lemma colAt_two_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB vA : Fin 4 × Fin n} {r : Fin 4} {k : ℤ}
    (hB : (r, k) ≠ (vB.1, (vB.2 : ℤ))) (hA : (r, k) ≠ (vA.1, (vA.2 : ℤ))) (aB aA : Fin 4) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) r k = colAt c r k := by
  rw [colAt_update, colAt_update]
  have h1 : ¬ (r = vA.1 ∧ k = (vA.2 : ℤ)) := fun ⟨hr, hk⟩ ↦ hA (Prod.ext hr hk)
  have h2 : ¬ (r = vB.1 ∧ k = (vB.2 : ℤ)) := fun ⟨hr, hk⟩ ↦ hB (Prod.ext hr hk)
  simp [h1, h2]

private lemma colAt_two_col_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB : Fin 4 × Fin n} {rA : Fin 4} {kA : Fin n} {r : Fin 4} {k : ℤ}
    (hB : k ≠ (vB.2 : ℤ)) (hA : k ≠ (kA : ℤ)) (aB aA : Fin 4) :
    colAt (Function.update (Function.update c vB (some aB)) (rA, kA) (some aA)) r k =
      colAt c r k :=
  colAt_two_ne c (fun q ↦ hB (Prod.mk.inj q).2) (fun q ↦ hA (Prod.mk.inj q).2) aB aA

private lemma colAt_upd_col_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB : Fin 4 × Fin n} {r : Fin 4} {k : ℤ} (hB : k ≠ (vB.2 : ℤ)) (aB : Fin 4) :
    colAt (Function.update c vB (some aB)) r k = colAt c r k := by
  rw [colAt_update]; simp [hB]

private lemma colAt_upd_row_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB : Fin 4 × Fin n} {r : Fin 4} {k : ℤ} (hB : r ≠ vB.1) (aB : Fin 4) :
    colAt (Function.update c vB (some aB)) r k = colAt c r k := by
  rw [colAt_update]; simp [hB]

private lemma colAt_ne_some_empty {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {k : ℤ}
    (h : ColEmpty c k) (r a : Fin 4) : colAt c r k ≠ some a := by
  rw [h r]; simp

private lemma isSafe_of_colAt {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {k : Fin n} {a : Fin 4} (h : colAt c r k = some a) :
    IsSafeVertex c (r, k) :=
  isSafeVertex_of_isSome (by rw [← colAt_fin c, h]; rfl)

private lemma flipRow_cases_four (hf : Bool) (r : Fin 4) :
    r = flipRow hf 0 ∨ r = flipRow hf 1 ∨ r = flipRow hf 2 ∨ r = flipRow hf 3 := by
  have h := (flipRow_flipRow hf r).symm
  generalize flipRow hf r = k at h
  fin_cases k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma not_opp_border {n : ℕ} {c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {k : Fin n} {isRight : Bool} (hprev : ¬ ColEmpty c₂ ((k : ℤ) - stepDir isRight)) :
    (isRight = true → ¬ IsLeftBorder c₂ k) ∧ (isRight = false → ¬ IsRightBorder c₂ k) := by
  cases isRight
  · simp only [stepDir_false, sub_neg_eq_add] at hprev
    exact ⟨fun hc ↦ (by cases hc), fun _ hrb ↦ hprev hrb.2.2.1⟩
  · simp only [stepDir_true] at hprev
    exact ⟨fun _ hlb ↦ hprev hlb.2.2, fun hc ↦ (by cases hc)⟩

private lemma isSafe_col_mid {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hf : Bool) (k : Fin n)
    (h1 : IsSafeVertex c (flipRow hf 1, k)) (h2 : IsSafeVertex c (flipRow hf 2, k)) :
    ∀ r : Fin 4, IsSafeVertex c (r, k) := fun r ↦ by
  rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
  · exact isSafeVertex_of_flip_row c hf k (Or.inl rfl)
  · exact h1
  · exact h2
  · exact isSafeVertex_of_flip_row c hf k (Or.inr rfl)

private lemma cleanDocs_eq_none_of_not_inBlock {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    (c₂ : Fin 4 × Fin n → Option (Fin 4)) {v : Fin 4 × Fin n} (hv : ¬ InBlock c v.2) :
    cleanDocs c₂ docs v = none := by
  by_contra hne
  obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.ne_none_iff_exists'.mp hne
  exact hv (h.sound_inBlock (by simp [((cleanDocs_eq_some_iff ..).mp hd).2]))

private lemma not_isDoctor_cleanDocs_of_not_inBlock {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    (c₂ : Fin 4 × Fin n → Option (Fin 4)) {v : Fin 4 × Fin n} (hv : ¬ InBlock c v.2) :
    ¬ IsDoctor (cleanDocs c₂ docs) v := fun hd ↦
  h.not_isDoctor_of_not_inBlock hv (isDoctor_cleanDocs_imp hd)

/-- Same-column $\alpha$-pair restoration for Cases $3\gamma F 1$ and $3\gamma F 2$: Bob and Alice
both color `vB.2` with `aB` at distance `2` (rows `0` and `2` up to `hf'`), leaving `vB.2` safe
and in Configuration $\alpha$ facing `isRight`. -/
private lemma aliceRestores_gammaF_alpha_pair {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4} (hf' : Bool) {rA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (rA, vB.2) aB)
    {isRight : Bool} (hprev : ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight))
    (h0B : vB.1 = flipRow hf' 0) (h2A : rA = flipRow hf' 2) :
    AliceRestores (Function.update c vB (some aB)) := by
  subst h2A
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf' 2, vB.2) (some aB)
  have h0_c₂ : colAt c₂ (flipRow hf' 0) vB.2 = some aB := by
    rw [← h0B]; exact colAt_two_B c
      (fun q ↦ flipRow_ne_of_ne hf' (by decide) (h0B.symm.trans (Prod.mk.inj q).1)) aB aB
  have h2_c₂ : colAt c₂ (flipRow hf' 2) vB.2 = some aB :=
    colAt_two_A c vB (flipRow hf' 2, vB.2) aB aB
  have h1_c₂ : colAt c₂ (flipRow hf' 1) vB.2 = none := by
    rw [colAt_two_ne c
      (fun q ↦ flipRow_ne_of_ne hf' (by decide) ((Prod.mk.inj q).1.trans h0B))
      (fun q ↦ flipRow_ne_of_ne hf' (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
  have h3_c₂ : colAt c₂ (flipRow hf' 3) vB.2 = none := by
    rw [colAt_two_ne c
      (fun q ↦ flipRow_ne_of_ne hf' (by decide) ((Prod.mk.inj q).1.trans h0B))
      (fun q ↦ flipRow_ne_of_ne hf' (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
  have hnd : ∀ r : Fin 4, ¬ IsDoctor (cleanDocs c₂ docs) (r, vB.2) := fun r ↦
    not_isDoctor_cleanDocs_of_not_inBlock h c₂ (v := (r, vB.2)) hnb
  have hopp := not_opp_border (not_colEmpty_two hB hA hprev)
  have hsafe := isSafe_col_mid hf' vB.2
    (isSafeVertex_of_flip_vert h0_c₂ h2_c₂) (isSafe_of_colAt h2_c₂)
  have halpha : IsAlphaBorder c₂ (cleanDocs c₂ docs) vB.2 :=
    ⟨hf', aB, h0_c₂, h2_c₂, hnd _, hnd _, fun _ hb ↦ by rw [h1_c₂] at hb; cases hb⟩
  have hR : IsRightBorder c₂ vB.2 → HasValidBorderConfig c₂ (cleanDocs c₂ docs) vB.2 true :=
    fun hr ↦ by
      cases isRight
      · exact False.elim (hopp.2 rfl hr)
      · exact Or.inl halpha
  have hL : IsLeftBorder c₂ vB.2 →
      HasValidBorderConfig c₂ (cleanDocs c₂ docs) vB.2 false ∧
      LeftBorderProp5 c₂ (cleanDocs c₂ docs) [] vB.2 := fun hl ↦ by
    cases isRight
    · exact ⟨Or.inl halpha,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hf', aB, h0_c₂, h2_c₂, h1_c₂, h3_c₂, hnd _, hnd _⟩))))⟩
    · exact False.elim (hopp.1 rfl hl)
  exact aliceRestores_case3_clean h hB hnb hnoSpec hA (Or.inl ⟨hB_emp, Or.inl rfl⟩)
    (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf' 2, vB.2)) hnb))
    hsafe hsafe hR hL hR hL

/-- Helper for clean $\beta$-border restoration on column `k` facing `isRight` when `k'` is a
non-border column. -/
private lemma beta_border_R_L {n : ℕ} {c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {docs₂ : DoctorMap n} {k : Fin n} {isRight : Bool}
    (hprev : ¬ ColEmpty c₂ ((k : ℤ) - stepDir isRight))
    (hbeta : IsBetaBorder c₂ k isRight) :
    (IsRightBorder c₂ k → HasValidBorderConfig c₂ docs₂ k true) ∧
    (IsLeftBorder c₂ k → HasValidBorderConfig c₂ docs₂ k false ∧
      LeftBorderProp5 c₂ docs₂ [] k) := by
  have hopp := not_opp_border hprev
  refine ⟨fun hr ↦ ?_, fun hl ↦ ?_⟩
  · cases isRight
    · exact False.elim (hopp.2 rfl hr)
    · exact Or.inr (Or.inl hbeta)
  · cases isRight
    · exact ⟨Or.inr (Or.inl hbeta), Or.inl hbeta⟩
    · exact False.elim (hopp.1 rfl hl)

private lemma gammaF_step_facts {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {j : Fin n} {isRight : Bool} {r₁ r₂ col₁ col₂ : Fin 4}
    (hnb : ¬ InBlock c vB.2) (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (h0j : colAt c r₁ j = some col₁)
    (hm2 : colAt c r₂ ((j : ℤ) - stepDir isRight) = some col₂) :
    stepDir isRight ≠ 0 ∧ ColEmpty c vB.2 ∧ (vB.2 : ℤ) - stepDir isRight = (j : ℤ) ∧
      j ≠ vB.2 ∧ ¬ ColEmpty c ((j : ℤ) - stepDir isRight) ∧
      ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight) := by
  have hd_ne : stepDir isRight ≠ 0 := stepDir_ne_zero isRight
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hj_eq : (vB.2 : ℤ) - stepDir isRight = (j : ℤ) := by omega
  have hj_ne_B : j ≠ vB.2 := fun q ↦ by
    have h1 : (j : ℤ) = (vB.2 : ℤ) := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
  exact ⟨hd_ne, hB_emp, hj_eq, hj_ne_B, not_colEmpty_of_colAt_eq_some hm2,
    hj_eq ▸ not_colEmpty_of_colAt_eq_some h0j⟩

end LocalHelpers

/-! ### 2. Subcase Helpers for Case $3\gamma F$ -/

section Subcases

/-- Cases $3\gamma F 3$, $3\gamma F 4$, and $3\gamma F 5$: Bob plays `(flipRow hf 1, j + d)`
adjacent to a free $\gamma$-border at `j`. -/
private lemma step_case3_gammaF_r1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hfree : IsFreeBorder c j isRight) (hgam : IsGammaBorder c docs j isRight)
    (hb : 0 ≤ (j : ℤ) - stepDir isRight ∧ (j : ℤ) - stepDir isRight < n)
    {hf : Bool} {a : Fin 4}
    (h0j : colAt c (flipRow hf 0) j = some a) (h3j : colAt c (flipRow hf 3) j = some a)
    (h1j : colAt c (flipRow hf 1) j = none) (h2j : colAt c (flipRow hf 2) j = none)
    (hm2 : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a)
    (hdoc : docs (flipRow hf 1, j) =
        some ((flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩), (flipRow hf 2, j)) ∨
      docs (flipRow hf 1, j) =
        some ((flipRow hf 2, j), (flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩)))
    (hvB : vB.1 = flipRow hf 1) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hj_ne_B, hprev_j_ne, hprev_B_ne⟩ :=
    gammaF_step_facts hnb hstep h0j hm2
  by_cases ha : aB = a
  · -- Cases 3γF4 and 3γF5: `aB = a`; play in `j2 = j + 2d`
    subst ha
    have hb2 : 0 ≤ (j : ℤ) + 2 * stepDir isRight ∧ (j : ℤ) + 2 * stepDir isRight < n :=
      ⟨hfree.2.2.1, hfree.2.2.2.1⟩
    let j2 : Fin n := ⟨((j : ℤ) + 2 * stepDir isRight).toNat, by omega⟩
    have hj2v : (j2 : ℤ) = (vB.2 : ℤ) + stepDir isRight := by
      have := Int.toNat_of_nonneg hb2.1; dsimp [j2]; omega
    have hj2_emp : ColEmpty c j2 := by
      have := hfree.2.2.2.2.2; rwa [show (j : ℤ) + 2 * stepDir isRight = (j2 : ℤ) by omega] at this
    have hj2_nb : ¬ InBlock c j2 :=
      not_inBlock_of_colEmpty_adj hnb hj2_emp
        (by cases isRight <;> simp only [stepDir_true, stepDir_false] at hj2v <;> omega)
    have hj2_ne_B : j2 ≠ vB.2 := fun q ↦ by
      have h1 : (j2 : ℤ) = (vB.2 : ℤ) := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
    have hj_ne_j2 : j ≠ j2 := fun q ↦ by
      have h1 : (j : ℤ) = (j2 : ℤ) := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
    have htarget : ∀ r : Fin 4, Case3SafeTarget c docs vB (r, j2) := fun _ ↦
      Or.inl ⟨hj2_emp, by
        cases isRight
        · simp only [stepDir_false] at hj2v; exact Or.inr (Or.inr (by dsimp; omega))
        · simp only [stepDir_true] at hj2v; exact Or.inr (Or.inl (by dsimp; omega))⟩
    by_cases h2p3 : colAt c (flipRow hf 2) ((j2 : ℤ) + stepDir isRight) = some aB
    · -- Case 3γF5: Alice colors `(r3, j2)` with `aB`
      have h3p3_ne : colAt c (flipRow hf 3) ((j2 : ℤ) + stepDir isRight) ≠ some aB := fun h' ↦
        colAt_adj_vert_ne h.proper (adj_flipRow_23 hf) h2p3 h'
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 3, j2) aB := by
        refine isLegalColorMove_flip3 hf isRight ?_ ?_ ?_ ?_
        · rw [colAt_upd_col_ne _ (by omega)]; exact hj2_emp _
        · rw [colAt_upd_col_ne _ (by omega)]; exact colAt_ne_some_empty hj2_emp _ _
        · rw [colAt_upd_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)),
            show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
          exact colAt_ne_some_empty hB_emp _ _
        · rw [colAt_upd_col_ne _ (by omega)]; exact h3p3_ne
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 3, j2) (some aB)
      have h1B : colAt c₂ (flipRow hf 1) vB.2 = some aB := by
        rw [← hvB]; exact colAt_two_B c (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm) aB aB
      have h3j2 : colAt c₂ (flipRow hf 3) j2 = some aB :=
        colAt_two_A c vB (flipRow hf 3, j2) aB aB
      have h0j_c₂ : colAt c₂ (flipRow hf 0) j = some aB := by
        rw [colAt_two_col_ne c (by omega) (by omega)]; exact h0j
      have h3j_c₂ : colAt c₂ (flipRow hf 3) j = some aB := by
        rw [colAt_two_col_ne c (by omega) (by omega)]; exact h3j
      have hm2_c₂ : colAt c₂ (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some aB := by
        rw [colAt_two_col_ne c (by omega) (by omega)]; exact hm2
      have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step isRight
        (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h1B)
        (not_colEmpty_two hB hA hprev_j_ne)
      have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
        (by rw [← hj2v]; exact not_colEmpty_of_colAt_eq_some h3j2)
        (not_colEmpty_two hB hA hprev_B_ne)
      have hnb_j2 : IsNonBorderCol c₂ j2 := isNonBorderCol_of_step isRight
        (not_colEmpty_two hB hA (not_colEmpty_of_colAt_eq_some h2p3))
        (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some h1B)
      have hsafe_1j : IsSafeVertex c₂ (flipRow hf 1, j) :=
        isSafeVertex_of_flip_corner_pos (r₁ := 1) (r₂ := 0) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h0j_c₂ (by rw [hstep]; exact h1B)
      have hsafe_2j : IsSafeVertex c₂ (flipRow hf 2, j) :=
        isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 3) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h3j_c₂ hm2_c₂
      have hsafe_2j2 : IsSafeVertex c₂ (flipRow hf 2, j2) :=
        isSafeVertex_of_flip_corner_pos (r₁ := 2) (r₂ := 3) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h3j2
          (by rw [colAt_two_col_ne c (by omega) (by omega)]; exact h2p3)
      have hnd_2j : ¬ IsDoctor (cleanDocs c₂ docs) (flipRow hf 2, j) := by
        rcases hdoc with hd | hd
        · exact (h.validDocs.not_isDoctor_cleanDocs_of_safe_patient hd hsafe_1j).2
        · exact (h.validDocs.not_isDoctor_cleanDocs_of_safe_patient hd hsafe_1j).1
      refine aliceRestores_case3_add2_merge h hB hnb hnoSpec hA (htarget _)
        (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 3, j2)) hj2_nb))
        (cleanDocs_eq_none_of_not_inBlock h c₂ (v := (flipRow hf 2, vB.2)) hnb)
        (cleanDocs_eq_none_of_not_inBlock h c₂ (v := (flipRow hf 1, j2)) hj2_nb)
        (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm)
        (Or.inl (not_colEmpty_of_colAt_eq_some h1B))
        (Or.inl (not_colEmpty_of_colAt_eq_some h3j2))
        (fun q ↦ hj_ne_B (Prod.mk.inj q).2)
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)
        ⟨fun q ↦ hj_ne_j2 (Prod.mk.inj q).2.symm, fun q ↦ hj2_ne_B (Prod.mk.inj q).2,
          fun q ↦ hj_ne_j2 (Prod.mk.inj q).2.symm, fun q ↦ hj2_ne_B (Prod.mk.inj q).2⟩
        (grid_adj_horiz_step (flipRow hf 2) hstep).symm
        (boxProd_adj_left.mpr (adj_flipRow_23 hf))
        (boxProd_adj_left.mpr (adj_flipRow_01 hf).symm)
        (boxProd_adj_left.mpr (adj_flipRow_12 hf))
        ((colAt_fin c₂ _ _).symm.trans
          (by rw [colAt_two_col_ne c (by omega) (by omega)]; exact h2j))
        ((colAt_fin c₂ _ _).symm.trans (by
          rw [colAt_two_ne c
            (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
            (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]
          exact hB_emp _))
        ((colAt_fin c₂ _ _).symm.trans (by
          rw [colAt_two_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
            (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]
          exact hj2_emp _))
        ((colAt_fin c₂ _ _).symm.trans (by
          rw [colAt_two_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
            (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]
          exact hj2_emp _))
        hsafe_2j (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
        (isSafeVertex_of_flip_row c₂ hf j2 (Or.inl rfl)) hsafe_2j2
        hnd_2j
        (not_isDoctor_cleanDocs_of_not_inBlock h c₂ (v := (flipRow hf 3, vB.2)) hnb)
        (not_isDoctor_cleanDocs_of_not_inBlock h c₂ (v := (flipRow hf 0, j2)) hj2_nb)
        (not_isDoctor_cleanDocs_of_not_inBlock h c₂ (v := (flipRow hf 2, j2)) hj2_nb)
        ⟨hnb_j, Or.inr (Or.inl ⟨isRight, hstep, Or.inr (Or.inl hgam)⟩)⟩
        ⟨hnb_B, Or.inl hB_emp⟩ ⟨hnb_j2, Or.inl hj2_emp⟩ ⟨hnb_j2, Or.inl hj2_emp⟩
        hnb_B hnb_j2 ?_ ?_
      · intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
        · exact Or.inl (isSafe_of_colAt h1B)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
      · intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf j2 (Or.inl rfl))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl hsafe_2j2
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf j2 (Or.inr rfl))
    · -- Case 3γF4: Alice colors `(r2, j2)` with `aB`
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 2, j2) aB := by
        refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
        · rw [colAt_upd_col_ne _ (by omega)]; exact hj2_emp _
        · rw [colAt_upd_col_ne _ (by omega)]; exact colAt_ne_some_empty hj2_emp _ _
        · rw [colAt_upd_col_ne _ (by omega)]; exact colAt_ne_some_empty hj2_emp _ _
        · rw [colAt_upd_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)),
            show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
          exact colAt_ne_some_empty hB_emp _ _
        · rw [colAt_upd_col_ne _ (by omega)]; exact h2p3
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, j2) (some aB)
      have h1B : colAt c₂ (flipRow hf 1) vB.2 = some aB := by
        rw [← hvB]; exact colAt_two_B c (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm) aB aB
      have h2j2 : colAt c₂ (flipRow hf 2) j2 = some aB :=
        colAt_two_A c vB (flipRow hf 2, j2) aB aB
      have h1j2 : colAt c₂ (flipRow hf 1) j2 = none := by
        rw [colAt_two_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hj2_emp _
      have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
        (by rw [← hj2v]; exact not_colEmpty_of_colAt_eq_some h2j2)
        (not_colEmpty_two hB hA hprev_B_ne)
      have h1B_prev : colAt c₂ (flipRow hf 1) ((j2 : ℤ) - stepDir isRight) = some aB := by
        rwa [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
      have hRL := beta_border_R_L (docs₂ := cleanDocs c₂ docs)
        (not_colEmpty_of_colAt_eq_some h1B_prev) ⟨hf, aB, h2j2, h1j2, Or.inl h1B_prev⟩
      exact aliceRestores_case3_clean h hB hnb hnoSpec hA (htarget _)
        (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 2, j2)) hj2_nb))
        (isSafe_col_mid hf vB.2 (isSafe_of_colAt h1B)
          (isSafeVertex_of_flip_corner_pos (r₁ := 2) (r₂ := 1) (isRight := isRight)
            (by rw [pathGraph_adj]; decide) h1B (by rw [← hj2v]; exact h2j2)))
        (isSafe_col_mid hf j2
          (isSafeVertex_of_flip_corner_neg (r₁ := 1) (r₂ := 2) (isRight := isRight)
            (by rw [pathGraph_adj]; decide) h2j2 h1B_prev)
          (isSafe_of_colAt h2j2))
        (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
        (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
        hRL.1 hRL.2
  · -- Case 3γF3: `aB ≠ a`; Alice colors `(r2, j)` with `aB`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 2, j) aB := by
      refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_upd_col_ne _ (by omega)]; exact h2j
      · rw [colAt_upd_col_ne _ (by omega), h1j]; simp
      · rw [colAt_upd_col_ne _ (by omega), h3j]; simp [Ne.symm ha]
      · rw [colAt_upd_col_ne _ (by omega), hm2]; simp [Ne.symm ha]
      · rw [colAt_upd_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)), hstep]
        exact colAt_ne_some_empty hB_emp _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, j) (some aB)
    have h1B : colAt c₂ (flipRow hf 1) vB.2 = some aB := by
      rw [← hvB]; exact colAt_two_B c (fun q ↦ hj_ne_B (Prod.mk.inj q).2.symm) aB aB
    have h2j_c₂ : colAt c₂ (flipRow hf 2) j = some aB :=
      colAt_two_A c vB (flipRow hf 2, j) aB aB
    have h2B : colAt c₂ (flipRow hf 2) vB.2 = none := by
      rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]; exact hB_emp _
    have h2j_prev : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some aB := by
      rwa [hj_eq]
    have hsafe_1j : IsSafeVertex c₂ (flipRow hf 1, j) :=
      isSafeVertex_of_flip_corner_pos (r₁ := 1) (r₂ := 2) (isRight := isRight)
        (by rw [pathGraph_adj]; decide) h2j_c₂ (by rw [hstep]; exact h1B)
    have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step isRight
      (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h1B)
      (not_colEmpty_two hB hA hprev_j_ne)
    have hRL := beta_border_R_L (docs₂ := cleanDocs c₂ docs)
      (not_colEmpty_of_colAt_eq_some h2j_prev)
      ⟨!hf, aB, by rwa [flipRow_not_2], by rwa [flipRow_not_1],
        Or.inl (by rwa [flipRow_not_1])⟩
    have hvA_doc : ¬ IsDoctor docs (flipRow hf 2, j) ∨
        ∃ p₀ d₁ d₂, docs p₀ = some (d₁, d₂) ∧
          ((flipRow hf 2, j) = d₁ ∨ (flipRow hf 2, j) = d₂) ∧ IsSafeVertex c₂ p₀ := by
      refine Or.inr ⟨(flipRow hf 1, j), ?_⟩
      rcases hdoc with hd | hd
      · exact ⟨_, _, hd, Or.inr rfl, hsafe_1j⟩
      · exact ⟨_, _, hd, Or.inl rfl, hsafe_1j⟩
    exact aliceRestores_case3_clean h hB hnb hnoSpec hA
      (Or.inr ⟨isRight, hstep, Or.inr (Or.inl hgam)⟩) hvA_doc
      (isSafe_col_mid hf vB.2 (isSafe_of_colAt h1B)
        (isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 1) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h1B h2j_prev))
      (isSafe_col_mid hf j hsafe_1j (isSafe_of_colAt h2j_c₂))
      hRL.1 hRL.2
      (fun hr ↦ False.elim (hnb_j.not_isRightBorder hr))
      (fun hl ↦ False.elim (hnb_j.not_isLeftBorder hl))

/-- Case $3\gamma F 8$: Bob plays `(flipRow hf 2, j + d)` with `a` and
`colAt c (flipRow hf 1) (j + 3d) = some a`. Alice plays `(flipRow hf 0, j + 2d)` with `a`,
assigns doctors `((r0, j + d), (r1, j + 2d))` to `(r1, j + d)`, and creates special
configuration `.DP` anchored at `j` with sick vertex `(r2, j + 2d)`. -/
private lemma step_case3_gammaF_8 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {a : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB a)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hb : 0 ≤ (j : ℤ) - stepDir isRight ∧ (j : ℤ) - stepDir isRight < n)
    {hf : Bool}
    (h0j : colAt c (flipRow hf 0) j = some a) (h3j : colAt c (flipRow hf 3) j = some a)
    (h1j : colAt c (flipRow hf 1) j = none) (h2j : colAt c (flipRow hf 2) j = none)
    (hm2 : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a)
    (hm1 : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) = none)
    (hsafe_prev : IsSafeVertex c (flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩))
    (hdoc : docs (flipRow hf 1, j) =
        some ((flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩), (flipRow hf 2, j)) ∨
      docs (flipRow hf 1, j) =
        some ((flipRow hf 2, j), (flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩)))
    (hvB : vB.1 = flipRow hf 2)
    {j2 : Fin n} (hj2v : (j2 : ℤ) = (vB.2 : ℤ) + stepDir isRight)
    (hj2_emp : ColEmpty c j2) (hj2_nb : ¬ InBlock c j2)
    (h1p3 : colAt c (flipRow hf 1) ((j2 : ℤ) + stepDir isRight) = some a) :
    AliceRestores (Function.update c vB (some a)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hj_ne_B, _, _⟩ := gammaF_step_facts hnb hstep h0j hm2
  have hj2_ne_B : j2 ≠ vB.2 := fun q ↦ by
    have h1 : (j2 : ℤ) = (vB.2 : ℤ) := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
  have h0p3_ne : colAt c (flipRow hf 0) ((j2 : ℤ) + stepDir isRight) ≠ some a := fun h' ↦
    colAt_adj_vert_ne h.proper (adj_flipRow_01 hf) h' h1p3
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some a)) (flipRow hf 0, j2) a := by
    refine isLegalColorMove_flip0 hf isRight ?_ ?_ ?_ ?_
    · rw [colAt_upd_col_ne _ (by omega)]; exact hj2_emp _
    · rw [colAt_upd_col_ne _ (by omega)]; exact colAt_ne_some_empty hj2_emp _ _
    · rw [colAt_upd_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)),
        show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
      exact colAt_ne_some_empty hB_emp _ _
    · rw [colAt_upd_col_ne _ (by omega)]; exact h0p3_ne
  let c₂ := Function.update (Function.update c vB (some a)) (flipRow hf 0, j2) (some a)
  let docs₀ := cleanDocs c₂ docs
  let pB : Fin 4 × Fin n := (flipRow hf 1, vB.2)
  let d₁ : Fin 4 × Fin n := (flipRow hf 0, vB.2)
  let d₂ : Fin 4 × Fin n := (flipRow hf 1, j2)
  let docs₁ := Function.update docs₀ pB (some (d₁, d₂))
  have hc₂ : (pathGraph 4 □ pathGraph n).IsProperPartialColoring c₂ :=
    (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
  have hext : ∀ u x, c u = some x → c₂ u = some x := fun _ _ hu ↦ ext_of_two_moves hB hA hu
  have h2B : colAt c₂ (flipRow hf 2) vB.2 = some a := by
    rw [← hvB]; exact colAt_two_B c (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm) a a
  have h0j2 : colAt c₂ (flipRow hf 0) j2 = some a :=
    colAt_two_A c vB (flipRow hf 0, j2) a a
  have h0B : colAt c₂ (flipRow hf 0) vB.2 = none := by
    rw [colAt_two_ne c
      (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
      (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]; exact hB_emp _
  have h1B : colAt c₂ (flipRow hf 1) vB.2 = none := by
    rw [colAt_two_ne c
      (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
      (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]; exact hB_emp _
  have h3B : colAt c₂ (flipRow hf 3) vB.2 = none := by
    rw [colAt_two_ne c
      (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
      (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]; exact hB_emp _
  have h1j2 : colAt c₂ (flipRow hf 1) j2 = none := by
    rw [colAt_two_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hj2_emp _
  have h2j2 : colAt c₂ (flipRow hf 2) j2 = none := by
    rw [colAt_two_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hj2_emp _
  have h3j2 : colAt c₂ (flipRow hf 3) j2 = none := by
    rw [colAt_two_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hj2_emp _
  have h1j_c₂ : colAt c₂ (flipRow hf 1) j = none := by
    rw [colAt_two_col_ne c (by omega) (by omega)]; exact h1j
  have h2j_c₂ : colAt c₂ (flipRow hf 2) j = none := by
    rw [colAt_two_col_ne c (by omega) (by omega)]; exact h2j
  have hm1_c₂ : colAt c₂ (flipRow hf 1) ((j : ℤ) - stepDir isRight) = none := by
    rw [colAt_two_col_ne c (by omega) (by omega)]; exact hm1
  have h1p3_c₂ : colAt c₂ (flipRow hf 1) ((j2 : ℤ) + stepDir isRight) = some a := by
    rw [colAt_two_col_ne c (by omega) (by omega)]; exact h1p3
  have hsafe_d₂ : IsSafeVertex c₂ d₂ :=
    isSafeVertex_of_flip_corner_pos (r₁ := 1) (r₂ := 0) (isRight := isRight)
      (by rw [pathGraph_adj]; decide) h0j2 h1p3_c₂
  have hns_pB : ¬ IsSafeVertex c₂ pB := by
    have h0B_lt : 0 < vB.2.val := by
      cases isRight <;> simp only [stepDir_true, stepDir_false] at hstep hj2v <;> omega
    have hBn_lt : vB.2.val + 1 < n := by
      cases isRight <;> simp only [stepDir_true, stepDir_false] at hstep hj2v <;> omega
    have hlr : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - 1) = none ∧
        colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) + 1) = none := by
      cases isRight
      · simp only [stepDir_false] at hstep hj2v
        exact ⟨by rwa [show (vB.2 : ℤ) - 1 = (j2 : ℤ) by omega],
          by rwa [show (vB.2 : ℤ) + 1 = (j : ℤ) by omega]⟩
      · simp only [stepDir_true] at hstep hj2v
        exact ⟨by rwa [show (vB.2 : ℤ) - 1 = (j : ℤ) by omega],
          by rwa [show (vB.2 : ℤ) + 1 = (j2 : ℤ) by omega]⟩
    exact not_isSafeVertex_flip1_of_three_none h0B_lt hBn_lt h1B
      (Or.inr (Or.inl ⟨h0B, hlr.1, hlr.2⟩))
  have hns_1j : ¬ IsSafeVertex c₂ (flipRow hf 1, j) := by
    have hj0 : 0 < j.val := by
      cases isRight <;> simp only [stepDir_true, stepDir_false] at hstep hb <;> omega
    have hjn : j.val + 1 < n := by
      cases isRight <;> simp only [stepDir_true, stepDir_false] at hstep hb <;> omega
    have hlr : colAt c₂ (flipRow hf 1) ((j : ℤ) - 1) = none ∧
        colAt c₂ (flipRow hf 1) ((j : ℤ) + 1) = none := by
      cases isRight
      · simp only [stepDir_false, sub_neg_eq_add] at hstep hm1_c₂
        exact ⟨by rwa [show (j : ℤ) - 1 = (vB.2 : ℤ) by omega], hm1_c₂⟩
      · simp only [stepDir_true] at hstep hm1_c₂
        exact ⟨hm1_c₂, by rwa [show (j : ℤ) + 1 = (vB.2 : ℤ) by omega]⟩
    exact not_isSafeVertex_flip1_of_three_none hj0 hjn h1j_c₂ (Or.inl ⟨h2j_c₂, hlr.1, hlr.2⟩)
  have hvd₀ := validDoctorMap_cleanDocs_case3 h hB hnb hA
    (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 0, j2)) hj2_nb))
  have hvd₁ : ValidDoctorMap c₂ docs₁ :=
    validDoctorMap_update_some hvd₀ hns_pB
      (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm)
      (boxProd_adj_left.mpr (adj_flipRow_01 hf).symm)
      (grid_adj_horiz_step (flipRow hf 1) hj2v.symm)
      ((colAt_fin c₂ _ _).symm.trans h0B) ((colAt_fin c₂ _ _).symm.trans h1j2)
      (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl)) hsafe_d₂
      (fun hd ↦ not_isDoctor_cleanDocs_of_not_inBlock h c₂ (v := d₁) hnb
        (isDoctor_update_none_imp hd))
      (fun hd ↦ not_isDoctor_cleanDocs_of_not_inBlock h c₂ (v := d₂) hj2_nb
        (isDoctor_update_none_imp hd))
  have hpB_none : docs₀ pB = none := cleanDocs_eq_none_of_not_inBlock h c₂ (v := pB) hnb
  have hclean : ∀ v x, docs₀ v = some x → docs₁ v = some x := fun v x hx ↦ by
    have hne : v ≠ pB := fun e ↦ by subst e; rw [hpB_none] at hx; cases hx
    dsimp only [docs₁]; rwa [Function.update_of_ne hne]
  have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
    (by rw [← hj2v]; exact not_colEmpty_of_colAt_eq_some h0j2)
    (not_colEmpty_two hB hA (hj_eq ▸ not_colEmpty_of_colAt_eq_some h0j))
  have hnb_j2 : IsNonBorderCol c₂ j2 := isNonBorderCol_of_step isRight
    (not_colEmpty_two hB hA (not_colEmpty_of_colAt_eq_some h1p3))
    (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
        exact not_colEmpty_of_colAt_eq_some h2B)
  have hnew_doc : ∀ v, IsDoctor docs₁ v →
      IsDoctor docs v ∨ ((IsNonBorderCol c₂ v.2 ∨ v.2 = vB.2) ∧ NoNewDeltaDoc c docs vB v) := by
    rintro v ⟨q, x₁, x₂, hq, hvx⟩
    by_cases hqp : q = pB
    · subst hqp
      simp only [docs₁, Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
      rcases hq with ⟨rfl, rfl⟩
      rcases hvx with rfl | rfl
      · exact Or.inr ⟨Or.inl hnb_B, Or.inl hB_emp⟩
      · exact Or.inr ⟨Or.inl hnb_j2, Or.inl hj2_emp⟩
    · dsimp only [docs₁] at hq; rw [Function.update_of_ne hqp] at hq
      exact Or.inl (isDoctor_cleanDocs_imp ⟨q, x₁, x₂, hq, hvx⟩)
  have htarget : Case3SafeTarget c docs vB (flipRow hf 0, j2) :=
    Or.inl ⟨hj2_emp, by
      cases isRight
      · simp only [stepDir_false] at hj2v; exact Or.inr (Or.inr (by dsimp; omega))
      · simp only [stepDir_true] at hj2v; exact Or.inr (Or.inl (by dsimp; omega))⟩
  obtain ⟨specials₁, hspecs₁, hsick_cov, hlam_cov⟩ :=
    exists_filtered_specials_of_case3 h hB hnb hnoSpec hA htarget hclean hnew_doc
  let spNew : SpecialConfig := { kind := .DP, col := j.val, hflip := hf, isRight := isRight }
  have hspNew_val : spNew.Valid c₂ docs₁ := by
    rw [SpecialConfig.valid_DP_iff rfl]
    have hb3 := colAt_eq_some_imp_bounds h1p3
    have hb_dp : 0 ≤ (j : ℤ) - stepDir isRight ∧ (j : ℤ) - stepDir isRight < n ∧
        0 ≤ (j : ℤ) + 3 * stepDir isRight ∧ (j : ℤ) + 3 * stepDir isRight < n :=
      ⟨hb.1, hb.2, by omega, by omega⟩
    have hj0_eq : (⟨j.val, by cases isRight <;> simp only [stepDir_true, stepDir_false] at hb_dp ⊢
        <;> omega⟩ : Fin n) = j := Fin.ext rfl
    have hj1_eq : (⟨((j : ℤ) + stepDir isRight).toNat, by
        cases isRight <;> simp only [stepDir_true, stepDir_false] at hb_dp ⊢ <;> omega⟩ : Fin n) =
        vB.2 := Fin.ext (by dsimp; omega)
    have hj2_eq : (⟨((j : ℤ) + 2 * stepDir isRight).toNat, by
        cases isRight <;> simp only [stepDir_true, stepDir_false] at hb_dp ⊢ <;> omega⟩ : Fin n) =
        j2 := Fin.ext (by dsimp; omega)
    have hdoc_j : docs₁ (flipRow hf 1, j) =
        some ((flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩), (flipRow hf 2, j)) ∨
      docs₁ (flipRow hf 1, j) =
        some ((flipRow hf 2, j), (flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩)) :=
      hdoc.imp (fun hd ↦ hclean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns_1j, hd⟩))
        (fun hd ↦ hclean _ _ ((cleanDocs_eq_some_iff ..).mpr ⟨hns_1j, hd⟩))
    have hm2_c₂ : colAt c₂ (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a := by
      rw [colAt_two_col_ne c (by omega) (by omega)]; exact hm2
    have h0j_c₂ : colAt c₂ (flipRow hf 0) j = some a := by
      rw [colAt_two_col_ne c (by omega) (by omega)]; exact h0j
    have h3j_c₂ : colAt c₂ (flipRow hf 3) j = some a := by
      rw [colAt_two_col_ne c (by omega) (by omega)]; exact h3j
    refine ⟨hb_dp, a, hm2_c₂, hm1_c₂, hsafe_prev.mono hc₂ hext, h0j_c₂, h3j_c₂, h1j_c₂, h2j_c₂,
      by rwa [hstep], by rwa [hstep], by rwa [hstep], by rwa [hstep],
      by rwa [show (j : ℤ) + 2 * stepDir isRight = (j2 : ℤ) by omega],
      by rwa [show (j : ℤ) + 2 * stepDir isRight = (j2 : ℤ) by omega],
      by rwa [show (j : ℤ) + 2 * stepDir isRight = (j2 : ℤ) by omega],
      by rwa [show (j : ℤ) + 2 * stepDir isRight = (j2 : ℤ) by omega],
      by rwa [show (j : ℤ) + 3 * stepDir isRight = (j2 : ℤ) + stepDir isRight by omega],
      ?_, ?_⟩
    · rw [hj0_eq]; exact hdoc_j
    · rw [hj1_eq, hj2_eq]; exact Or.inl (Function.update_self pB (some (d₁, d₂)) docs₀)
  refine aliceRestores_case3_raw h hB hnb hA hvd₁ ?_ hclean
    (fun v hv ↦ (hnew_doc v hv).imp id fun h' ↦ h'.1)
    (fun sp hsp ↦ (List.mem_cons.mp hsp).elim (fun e ↦ Or.inl (e ▸ hspNew_val)) (hspecs₁ sp))
    (fun v hv ↦ (hsick_cov v hv).imp id fun h' ↦
      h'.imp id fun ⟨sp, hsp, hsc⟩ ↦ ⟨sp, List.mem_cons_of_mem spNew hsp, hsc⟩)
    (fun sp hsp hlam hemp ↦
      let ⟨sp', hsp', h1, h2⟩ := hlam_cov sp hsp hlam hemp
      ⟨sp', List.mem_cons_of_mem spNew hsp', h1, h2⟩)
    (fun k isR _ hkA hg ↦ case3SafeTarget_ne_gamma_prev h hnb htarget hkA hg)
    ?_ ?_
    (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
    (fun hr ↦ False.elim (hnb_j2.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnb_j2.not_isLeftBorder hl))
  · intro v hv
    by_cases hvp : v = pB
    · rw [hvp]; exact Or.inl (not_colEmpty_of_colAt_eq_some h2B)
    · dsimp only [docs₁] at hv
      rw [isSoundVertex_iff, Function.update_of_ne hvp] at hv
      obtain ⟨⟨x₁, x₂⟩, hx⟩ := Option.isSome_iff_exists.mp hv
      exact (h.sound_inBlock (by simp [((cleanDocs_eq_some_iff ..).mp hx).2])).mono hext
  · intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
    · exact Or.inr (Or.inl (by simp [docs₁, pB]))
    · exact Or.inl (isSafe_of_colAt h2B)
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
  · intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf j2 (Or.inl rfl))
    · exact Or.inl hsafe_d₂
    · refine Or.inr (Or.inr ⟨spNew, List.mem_cons_self, ?_⟩)
      rw [SpecialConfig.sickCoord_of_DP rfl]
      exact Prod.ext rfl (by dsimp [spNew]; omega)
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf j2 (Or.inr rfl))

/-- Cases $3\gamma F 6$, $3\gamma F 7$, and $3\gamma F 8$: Bob plays `(flipRow hf 2, j + d)`
adjacent to a free $\gamma$-border at `j`. -/
private lemma step_case3_gammaF_r2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hfree : IsFreeBorder c j isRight) (hgam : IsGammaBorder c docs j isRight)
    (hb : 0 ≤ (j : ℤ) - stepDir isRight ∧ (j : ℤ) - stepDir isRight < n)
    {hf : Bool} {a : Fin 4}
    (h0j : colAt c (flipRow hf 0) j = some a) (h3j : colAt c (flipRow hf 3) j = some a)
    (h1j : colAt c (flipRow hf 1) j = none) (h2j : colAt c (flipRow hf 2) j = none)
    (hm2 : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a)
    (hm1 : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) = none)
    (hsafe_prev : IsSafeVertex c (flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩))
    (hdoc : docs (flipRow hf 1, j) =
        some ((flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩), (flipRow hf 2, j)) ∨
      docs (flipRow hf 1, j) =
        some ((flipRow hf 2, j), (flipRow hf 1, ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩)))
    (hvB : vB.1 = flipRow hf 2) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hj_ne_B, hprev_j_ne, hprev_B_ne⟩ :=
    gammaF_step_facts hnb hstep h0j hm2
  by_cases ha : aB = a
  · -- Cases 3γF7 and 3γF8: `aB = a`; play in `j2 = j + 2d`
    subst ha
    have hb2 : 0 ≤ (j : ℤ) + 2 * stepDir isRight ∧ (j : ℤ) + 2 * stepDir isRight < n :=
      ⟨hfree.2.2.1, hfree.2.2.2.1⟩
    let j2 : Fin n := ⟨((j : ℤ) + 2 * stepDir isRight).toNat, by omega⟩
    have hj2v : (j2 : ℤ) = (vB.2 : ℤ) + stepDir isRight := by
      have := Int.toNat_of_nonneg hb2.1; dsimp [j2]; omega
    have hj2_emp : ColEmpty c j2 := by
      have := hfree.2.2.2.2.2; rwa [show (j : ℤ) + 2 * stepDir isRight = (j2 : ℤ) by omega] at this
    have hj2_nb : ¬ InBlock c j2 :=
      not_inBlock_of_colEmpty_adj hnb hj2_emp
        (by cases isRight <;> simp only [stepDir_true, stepDir_false] at hj2v <;> omega)
    have hj2_ne_B : j2 ≠ vB.2 := fun q ↦ by
      have h1 : (j2 : ℤ) = (vB.2 : ℤ) := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
    by_cases h1p3 : colAt c (flipRow hf 1) ((j2 : ℤ) + stepDir isRight) = some aB
    · exact step_case3_gammaF_8 h hB hnb hnoSpec hstep hb h0j h3j h1j h2j hm2 hm1 hsafe_prev
        hdoc hvB hj2v hj2_emp hj2_nb h1p3
    · -- Case 3γF7: Alice colors `(r1, j2)` with `aB`
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 1, j2) aB := by
        refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
        · rw [colAt_upd_col_ne _ (by omega)]; exact hj2_emp _
        · rw [colAt_upd_col_ne _ (by omega)]; exact colAt_ne_some_empty hj2_emp _ _
        · rw [colAt_upd_col_ne _ (by omega)]; exact colAt_ne_some_empty hj2_emp _ _
        · rw [colAt_upd_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)),
            show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
          exact colAt_ne_some_empty hB_emp _ _
        · rw [colAt_upd_col_ne _ (by omega)]; exact h1p3
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, j2) (some aB)
      have h2B : colAt c₂ (flipRow hf 2) vB.2 = some aB := by
        rw [← hvB]; exact colAt_two_B c (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm) aB aB
      have h1j2 : colAt c₂ (flipRow hf 1) j2 = some aB :=
        colAt_two_A c vB (flipRow hf 1, j2) aB aB
      have h2j2 : colAt c₂ (flipRow hf 2) j2 = none := by
        rw [colAt_two_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hj2_emp _
      have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
        (by rw [← hj2v]; exact not_colEmpty_of_colAt_eq_some h1j2)
        (not_colEmpty_two hB hA hprev_B_ne)
      have h2B_prev : colAt c₂ (flipRow hf 2) ((j2 : ℤ) - stepDir isRight) = some aB := by
        rwa [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
      have hRL := beta_border_R_L (docs₂ := cleanDocs c₂ docs)
        (not_colEmpty_of_colAt_eq_some h2B_prev)
        ⟨!hf, aB, by rwa [flipRow_not_2], by rwa [flipRow_not_1],
          Or.inl (by rwa [flipRow_not_1])⟩
      have htarget : Case3SafeTarget c docs vB (flipRow hf 1, j2) :=
        Or.inl ⟨hj2_emp, by
          cases isRight
          · simp only [stepDir_false] at hj2v; exact Or.inr (Or.inr (by dsimp; omega))
          · simp only [stepDir_true] at hj2v; exact Or.inr (Or.inl (by dsimp; omega))⟩
      exact aliceRestores_case3_clean h hB hnb hnoSpec hA htarget
        (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 1, j2)) hj2_nb))
        (isSafe_col_mid hf vB.2
          (isSafeVertex_of_flip_corner_pos (r₁ := 1) (r₂ := 2) (isRight := isRight)
            (by rw [pathGraph_adj]; decide) h2B (by rw [← hj2v]; exact h1j2))
          (isSafe_of_colAt h2B))
        (isSafe_col_mid hf j2 (isSafe_of_colAt h1j2)
          (isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 1) (isRight := isRight)
            (by rw [pathGraph_adj]; decide) h1j2 h2B_prev))
        (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
        (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
        hRL.1 hRL.2
  · -- Case 3γF6: `aB ≠ a`; Alice colors `(r1, j)` with `aB`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, j) aB := by
      refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_upd_col_ne _ (by omega)]; exact h1j
      · rw [colAt_upd_col_ne _ (by omega), h0j]; simp [Ne.symm ha]
      · rw [colAt_upd_col_ne _ (by omega), h2j]; simp
      · rw [colAt_upd_col_ne _ (by omega), hm1]; simp
      · rw [colAt_upd_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)), hstep]
        exact colAt_ne_some_empty hB_emp _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, j) (some aB)
    have h2B : colAt c₂ (flipRow hf 2) vB.2 = some aB := by
      rw [← hvB]; exact colAt_two_B c (fun q ↦ hj_ne_B (Prod.mk.inj q).2.symm) aB aB
    have h1j_c₂ : colAt c₂ (flipRow hf 1) j = some aB :=
      colAt_two_A c vB (flipRow hf 1, j) aB aB
    have h1B : colAt c₂ (flipRow hf 1) vB.2 = none := by
      rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]; exact hB_emp _
    have h1j_prev : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir isRight) = some aB := by
      rwa [hj_eq]
    have hsafe_2j : IsSafeVertex c₂ (flipRow hf 2, j) :=
      isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 3) (isRight := isRight)
        (by rw [pathGraph_adj]; decide)
        (by rw [colAt_two_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
              (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h3j)
        (by rw [colAt_two_col_ne c (by omega) (by omega)]; exact hm2)
    have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step isRight
      (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h2B)
      (not_colEmpty_two hB hA hprev_j_ne)
    have hnd_1j : ¬ IsDoctor docs (flipRow hf 1, j) := by
      have hns : ¬ IsSafeVertex c (flipRow hf 1, j) := by
        rcases hdoc with hd | hd <;> exact (h.validDocs.1 _ _ _ hd).1
      rintro ⟨p, d₁, d₂, hp, h1 | h2⟩
      · exact hns (h1 ▸ (h.validDocs.1 p d₁ d₂ hp).2.2.2.2.2.2.1)
      · exact hns (h2 ▸ (h.validDocs.1 p d₁ d₂ hp).2.2.2.2.2.2.2)
    have hRL := beta_border_R_L (docs₂ := cleanDocs c₂ docs)
      (not_colEmpty_of_colAt_eq_some h1j_prev) ⟨hf, aB, h2B, h1B, Or.inl h1j_prev⟩
    exact aliceRestores_case3_clean h hB hnb hnoSpec hA
      (Or.inr ⟨isRight, hstep, Or.inr (Or.inl hgam)⟩) (Or.inl hnd_1j)
      (isSafe_col_mid hf vB.2
        (isSafeVertex_of_flip_corner_neg (r₁ := 1) (r₂ := 2) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h2B h1j_prev)
        (isSafe_of_colAt h2B))
      (isSafe_col_mid hf j (isSafe_of_colAt h1j_c₂) hsafe_2j)
      hRL.1 hRL.2
      (fun hr ↦ False.elim (hnb_j.not_isRightBorder hr))
      (fun hl ↦ False.elim (hnb_j.not_isLeftBorder hl))

end Subcases

/-! ### 3. Main Theorem: Case $3\gamma F$ -/

section MainTheorem

/-- **Case $3\gamma F$** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in an empty
column adjacent to a free border `j` in Configuration $\gamma$ (covers $3\gamma F 1$–$3\gamma F 8$,
including creation of special configuration $\Delta'$ in $3\gamma F 8$). -/
theorem step_case3_gammaF {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hfree : IsFreeBorder c j isRight) (hgam : IsGammaBorder c docs j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  have ⟨hb, hf, a, h0j, h3j, h1j, h2j, hm2, hm1, hsafe_prev, hdoc⟩ := hgam
  have hd_ne : stepDir isRight ≠ 0 := stepDir_ne_zero isRight
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hj_eq : (vB.2 : ℤ) - stepDir isRight = (j : ℤ) := by omega
  have hem_next : ColEmpty c ((vB.2 : ℤ) + stepDir isRight) := by
    have := hfree.2.2.2.2.2; rwa [show (j : ℤ) + 2 * stepDir isRight = (vB.2 : ℤ) + stepDir isRight
      by omega] at this
  have hprev_ne : ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight) :=
    hj_eq ▸ not_colEmpty_of_colAt_eq_some h0j
  rcases flipRow_cases_four hf vB.1 with hrow_eq | hrow_eq | hrow_eq | hrow_eq
  · -- Case 3γF2: Bob plays `(r0, vB.2)` with `aB`, Alice colors `(r2, vB.2)` with `aB`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 2, vB.2) aB := by
      refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_upd_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_upd_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_empty hB_emp _ _
      · rw [colAt_upd_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_empty hB_emp _ _
      · rw [colAt_upd_col_ne _ (by omega), hj_eq, h2j]; simp
      · rw [colAt_upd_col_ne _ (by omega)]; exact colAt_ne_some_empty hem_next _ _
    exact aliceRestores_gammaF_alpha_pair h hf hB hnb hnoSpec hA hprev_ne hrow_eq rfl
  · exact step_case3_gammaF_r1 h hB hnb hnoSpec hstep hfree hgam hb h0j h3j h1j h2j hm2 hdoc
      hrow_eq
  · exact step_case3_gammaF_r2 h hB hnb hnoSpec hstep hfree hgam hb h0j h3j h1j h2j hm2 hm1
      hsafe_prev hdoc hrow_eq
  · -- Case 3γF1: Bob plays `(r3, vB.2)` with `aB`, Alice colors `(r1, vB.2)` with `aB`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, vB.2) aB := by
      refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_upd_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_upd_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_empty hB_emp _ _
      · rw [colAt_upd_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_empty hB_emp _ _
      · rw [colAt_upd_col_ne _ (by omega), hj_eq, h1j]; simp
      · rw [colAt_upd_col_ne _ (by omega)]; exact colAt_ne_some_empty hem_next _ _
    exact aliceRestores_gammaF_alpha_pair h (!hf) hB hnb hnoSpec hA hprev_ne
      (by rw [flipRow_not_0]; exact hrow_eq) (flipRow_not_2 hf).symm

end MainTheorem

end Papers.arxiv_2412_17668
