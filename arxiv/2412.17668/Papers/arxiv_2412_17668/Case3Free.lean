module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case3Engine
import Mathlib.Tactic.FinCases

/-!
# Case 3 Free-Border Moves: Configurations $\alpha$ and $\beta$

Formalization of Cases $3\alpha F$ ($3\alpha F 1$–$3\alpha F 3$) and $3\beta F$
($3\beta F 1$–$3\beta F 7$) of Alice's winning $4$-coloring strategy on $P_4 \square P_n$
(`arXiv:2412.17668v1`, Section 3).

## Main declarations

- `step_case3_alphaF`: Case $3\alpha F$ (empty column adjacent to a free $\alpha$-border)
- `step_case3_betaF`: Case $3\beta F$ (empty column adjacent to a free $\beta$-border)
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Local Helpers -/

section LocalHelpers

private lemma not_colEmpty_of_two_moves' {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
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

private lemma colAt_update_col_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB : Fin 4 × Fin n} {r : Fin 4} {k : ℤ} (hB : k ≠ (vB.2 : ℤ)) (aB : Fin 4) :
    colAt (Function.update c vB (some aB)) r k = colAt c r k := by
  rw [colAt_update]; simp [hB]

private lemma colAt_update_row_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB : Fin 4 × Fin n} {r : Fin 4} {k : ℤ} (hB : r ≠ vB.1) (aB : Fin 4) :
    colAt (Function.update c vB (some aB)) r k = colAt c r k := by
  rw [colAt_update]; simp [hB]

private lemma colAt_ne_some_of_colEmpty {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {k : ℤ}
    (h : ColEmpty c k) (r a : Fin 4) : colAt c r k ≠ some a := by
  rw [h r]; simp

private lemma isSafeVertex_of_colAt_eq_some {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {k : Fin n} {a : Fin 4} (h : colAt c r k = some a) :
    IsSafeVertex c (r, k) :=
  isSafeVertex_of_isSome (by rw [← colAt_fin c, h]; rfl)

private lemma ne_of_legal_horiz_step' {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB col : Fin 4} {r : Fin 4} {k : Fin n} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hrow : vB.1 = r) (hstep : (k : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hk : colAt c r k = some col) : aB ≠ col := fun h' ↦ by
  have hvB : vB = (r, vB.2) := Prod.ext hrow rfl
  have hadj : (pathGraph 4 □ pathGraph n).Adj vB (r, k) := by
    rw [hvB]; exact (grid_adj_horiz_step r hstep).symm
  have hne := hB.adj_ne hadj
  rw [colAt_fin] at hk; exact hne (by rw [hk, h'])

private lemma flipRow_cases (hf : Bool) (r : Fin 4) :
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

private lemma aliceRestores_sameCol_dir {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB aA : Fin 4} {hf : Bool} {rA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (rA, vB.2) aA)
    {isRight : Bool}
    (hprev : ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight))
    (h1 : IsSafeVertex (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
      (flipRow hf 1, vB.2))
    (h2 : IsSafeVertex (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
      (flipRow hf 2, vB.2))
    (hbc : HasValidBorderConfig
      (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
      (cleanDocs (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA)) docs)
      vB.2 isRight)
    (hprop5 : isRight = false → LeftBorderProp5
      (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
      (cleanDocs (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA)) docs)
      [] vB.2) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hopp := not_opp_border (not_colEmpty_of_two_moves' hB hA hprev)
  have hsafe := isSafe_col_mid hf vB.2 h1 h2
  have hR : IsRightBorder
      (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA)) vB.2 →
      HasValidBorderConfig
        (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA)) docs)
        vB.2 true := fun hr ↦ by
    cases isRight
    · exact False.elim (hopp.2 rfl hr)
    · exact hbc
  have hL : IsLeftBorder
      (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA)) vB.2 →
      HasValidBorderConfig
        (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA)) docs)
        vB.2 false ∧
      LeftBorderProp5
        (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
        (cleanDocs (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA)) docs)
        [] vB.2 := fun hl ↦ by
    cases isRight
    · exact ⟨hbc, hprop5 rfl⟩
    · exact False.elim (hopp.1 rfl hl)
  exact aliceRestores_case3_clean h hB hnb hnoSpec hA (Or.inl ⟨hB_emp, Or.inl rfl⟩)
    (Or.inl (h.not_isDoctor_of_not_inBlock (v := (rA, vB.2)) hnb)) hsafe hsafe hR hL hR hL

private lemma aliceRestores_sameCol_alpha_pair {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4} (hf : Bool) {rA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (rA, vB.2) aB)
    {isRight : Bool} (hprev : ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight))
    (hpair : (vB.1 = flipRow hf 0 ∧ rA = flipRow hf 2) ∨
      (vB.1 = flipRow hf 2 ∧ rA = flipRow hf 0)) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  let c₂ := Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aB)
  have h0_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some aB := by
    rcases hpair with ⟨h0, rfl⟩ | ⟨_, rfl⟩
    · rw [← h0]; exact colAt_two_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (h0.symm.trans (Prod.mk.inj q).1)) aB aB
    · exact colAt_two_A c vB (flipRow hf 0, vB.2) aB aB
  have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = some aB := by
    rcases hpair with ⟨_, rfl⟩ | ⟨h2, rfl⟩
    · exact colAt_two_A c vB (flipRow hf 2, vB.2) aB aB
    · rw [← h2]; exact colAt_two_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (h2.symm.trans (Prod.mk.inj q).1)) aB aB
  have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
    rcases hpair with ⟨h0, rfl⟩ | ⟨h2, rfl⟩
    · rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans h0))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    · rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans h2))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
  have h3_c₂ : colAt c₂ (flipRow hf 3) vB.2 = none := by
    rcases hpair with ⟨h0, rfl⟩ | ⟨h2, rfl⟩
    · rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans h0))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    · rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans h2))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
  have hnd : ∀ r : Fin 4, ¬ IsDoctor (cleanDocs c₂ docs) (r, vB.2) := fun r hd ↦
    h.not_isDoctor_of_not_inBlock (v := (r, vB.2)) hnb (isDoctor_cleanDocs_imp hd)
  exact aliceRestores_sameCol_dir h hB hnb hnoSpec hA hprev
    (isSafeVertex_of_flip_vert h0_c₂ h2_c₂) (isSafeVertex_of_colAt_eq_some h2_c₂)
    (Or.inl ⟨hf, aB, h0_c₂, h2_c₂, hnd _, hnd _, fun b hb ↦ by rw [h1_c₂] at hb; cases hb⟩)
    (fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨hf, aB, h0_c₂, h2_c₂, h1_c₂, h3_c₂, hnd _, hnd _⟩)))))

end LocalHelpers

/-! ### 2. Case $3\alpha F$ (Free $\alpha$-Border) -/

section Case3AlphaF

/-- **Case $3\alpha F$** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in an empty
column adjacent to a free border `j` in Configuration $\alpha$ (covers $3\alpha F 1$–$3\alpha F 3$).
-/
theorem step_case3_alphaF {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hem_next : ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (halpha : IsAlphaBorder c docs j) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hf, a, h0j, h2j, _, _, _⟩ := halpha
  have hd_ne : stepDir isRight ≠ 0 := stepDir_ne_zero isRight
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hj_eq : (vB.2 : ℤ) - stepDir isRight = (j : ℤ) := by omega
  have hprev_ne : ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight) :=
    hj_eq ▸ not_colEmpty_of_colAt_eq_some h0j
  have h1j_ne : colAt c (flipRow hf 1) j ≠ some a := fun h' ↦
    colAt_adj_vert_ne h.proper (adj_flipRow_01 hf) h0j h'
  have h3j_ne : colAt c (flipRow hf 3) j ≠ some a := fun h' ↦
    colAt_adj_vert_ne h.proper (adj_flipRow_23 hf) h2j h'
  have hcase_F1 : (vB.1 = flipRow hf 0 ∨ vB.1 = flipRow hf 3) →
      AliceRestores (Function.update c vB (some aB)) := fun hrow ↦ by
    have haB_ne_0 : vB.1 = flipRow hf 0 → aB ≠ a := fun h0 ↦
      ne_of_legal_horiz_step' hB h0 hstep h0j
    have h1_ne : flipRow hf 1 ≠ vB.1 := by
      rcases hrow with h0 | h0 <;> rw [h0] <;> exact flipRow_ne_of_ne hf (by decide)
    have h2_ne : flipRow hf 2 ≠ vB.1 := by
      rcases hrow with h0 | h0 <;> rw [h0] <;> exact flipRow_ne_of_ne hf (by decide)
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, vB.2) a := by
      refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_update_row_ne _ h1_ne]; exact hB_emp _
      · rcases hrow with h0 | h3
        · rw [colAt_update]; simp [h0, haB_ne_0 h0]
        · rw [colAt_update_row_ne _ (by rw [h3]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_row_ne _ h2_ne]; exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_col_ne _ (by omega), hj_eq]; exact h1j_ne
      · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hem_next _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, vB.2) (some a)
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = some a :=
      colAt_two_A c vB (flipRow hf 1, vB.2) aB a
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = none := by
      rw [colAt_two_ne c (fun q ↦ h2_ne (Prod.mk.inj q).1)
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h2j_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some a := by
      rw [colAt_two_col_ne c (by omega) (by omega), hj_eq]; exact h2j
    have hbeta : IsBetaBorder c₂ vB.2 isRight :=
      ⟨!hf, a, by rwa [flipRow_not_2], by rwa [flipRow_not_1], Or.inl (by rwa [flipRow_not_1])⟩
    exact aliceRestores_sameCol_dir h hB hnb hnoSpec hA hprev_ne
      (isSafeVertex_of_colAt_eq_some h1_c₂)
      (isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 1) (isRight := isRight)
        (by rw [pathGraph_adj]; decide) h1_c₂ h2j_c₂)
      (Or.inr (Or.inl hbeta)) (fun hr ↦ by subst hr; exact Or.inl hbeta)
  rcases flipRow_cases hf vB.1 with hrow_eq | hrow_eq | hrow_eq | hrow_eq
  · exact hcase_F1 (Or.inl hrow_eq)
  · -- Case 3αF3: Bob plays `(r1, vB.2)` with `aB`, Alice colors `(r3, vB.2)` with `a`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 3, vB.2) a := by
      refine isLegalColorMove_flip3 hf isRight ?_ ?_ ?_ ?_
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_col_ne _ (by omega), hj_eq]; exact h3j_ne
      · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hem_next _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 3, vB.2) (some a)
    have h3_c₂ : colAt c₂ (flipRow hf 3) vB.2 = some a :=
      colAt_two_A c vB (flipRow hf 3, vB.2) aB a
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = some aB := by
      rw [← hrow_eq]; exact colAt_two_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1)) aB a
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = none := by
      rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow_eq))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h2j_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some a := by
      rw [colAt_two_col_ne c (by omega) (by omega), hj_eq]; exact h2j
    by_cases ha : aB = a
    · subst ha
      exact aliceRestores_sameCol_alpha_pair h (!hf) hB hnb hnoSpec hA hprev_ne
        (Or.inr ⟨by rw [flipRow_not_2]; exact hrow_eq, (flipRow_not_0 hf).symm⟩)
    · have hdel : IsDeltaBorder c₂ vB.2 isRight :=
        ⟨hf, a, aB, Ne.symm ha, h3_c₂, h2_c₂, h1_c₂, h2j_c₂⟩
      exact aliceRestores_sameCol_dir h hB hnb hnoSpec hA hprev_ne
        (isSafeVertex_of_colAt_eq_some h1_c₂)
        (isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 3) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h3_c₂ h2j_c₂)
        (Or.inr (Or.inr (Or.inr (Or.inl hdel))))
        (fun hr ↦ by subst hr; exact Or.inr (Or.inr (Or.inl hdel)))
  · -- Case 3αF2: Bob plays `(r2, vB.2)` with `aB ≠ a`, Alice colors `(r0, vB.2)` with `aB`
    have haB_ne : aB ≠ a := ne_of_legal_horiz_step' hB hrow_eq hstep h2j
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 0, vB.2) aB := by
      refine isLegalColorMove_flip0 hf isRight ?_ ?_ ?_ ?_
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_col_ne _ (by omega), hj_eq, h0j]; simp [haB_ne.symm]
      · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hem_next _ _
    exact aliceRestores_sameCol_alpha_pair h hf hB hnb hnoSpec hA hprev_ne
      (Or.inr ⟨hrow_eq, rfl⟩)
  · exact hcase_F1 (Or.inr hrow_eq)

end Case3AlphaF

/-! ### 3. Case $3\beta F$ (Free $\beta$-Border) -/

section Case3BetaF

private lemma adj_step_facts {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {j : Fin n} {isRight : Bool} {r col : Fin 4}
    (hnb : ¬ InBlock c vB.2) (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hrj : colAt c r j = some col) :
    stepDir isRight ≠ 0 ∧ ColEmpty c vB.2 ∧ (vB.2 : ℤ) - stepDir isRight = (j : ℤ) ∧
      ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight) := by
  have hd_ne : stepDir isRight ≠ 0 := stepDir_ne_zero isRight
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hj_eq : (vB.2 : ℤ) - stepDir isRight = (j : ℤ) := by omega
  exact ⟨hd_ne, hB_emp, hj_eq, hj_eq ▸ not_colEmpty_of_colAt_eq_some hrj⟩

private lemma step_case3_betaF_r0 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hem_next : ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (hbeta : IsBetaBorder c j isRight) {hf : Bool} {a : Fin 4}
    (h2j : colAt c (flipRow hf 2) j = some a) (h1j : colAt c (flipRow hf 1) j = none)
    (hprev_b : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) = some a ∨
      (isRight = true ∧ j.val = 0))
    (hvB : vB.1 = flipRow hf 0) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := adj_step_facts hnb hstep h2j
  by_cases ha : aB = a
  · -- Case 3βF2: Alice colors `(r3, vB.2)` with `a`, forming a `γ`-border with `p = (r1, vB.2)`
    subst ha
    have h3j_ne : colAt c (flipRow hf 3) j ≠ some aB := fun h' ↦
      colAt_adj_vert_ne h.proper (adj_flipRow_23 hf) h2j h'
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 3, vB.2) aB := by
      refine isLegalColorMove_flip3 hf isRight ?_ ?_ ?_ ?_
      · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_col_ne _ (by omega), hj_eq]; exact h3j_ne
      · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hem_next _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 3, vB.2) (some aB)
    let docs₀ := cleanDocs c₂ docs
    let docs₁ := assignDoctorIfUnsafe c₂ docs₀ (flipRow hf 1, vB.2)
      (flipRow hf 1, j) (flipRow hf 2, vB.2)
    have h0_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some aB := by
      rw [← hvB]; exact colAt_two_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hvB.symm.trans (Prod.mk.inj q).1)) aB aB
    have h3_c₂ : colAt c₂ (flipRow hf 3) vB.2 = some aB :=
      colAt_two_A c vB (flipRow hf 3, vB.2) aB aB
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
      rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = none := by
      rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h2j_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some aB := by
      rw [colAt_two_col_ne c (by omega) (by omega), hj_eq]; exact h2j
    have h1j_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir isRight) = none := by
      rw [colAt_two_col_ne c (by omega) (by omega), hj_eq]; exact h1j
    have hs2 : IsSafeVertex c₂ (flipRow hf 2, vB.2) :=
      isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 3) (isRight := isRight)
        (by rw [pathGraph_adj]; decide) h3_c₂ h2j_c₂
    have hsafe_1j : IsSafeVertex c₂ (flipRow hf 1, j) :=
      (isSafeVertex_of_beta_r1 h2j hprev_b).mono
        ((h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA)
        (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
    have hj_bd := isBorderInDir_of_beta hB_emp hnb hstep hbeta
    have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step_or_zero isRight
      (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h3_c₂)
      (hprev_b.imp (fun hp ↦ not_colEmpty_of_two_moves' hB hA (not_colEmpty_of_colAt_eq_some hp))
        id)
    have hopp := not_opp_border (not_colEmpty_of_two_moves' hB hA hprev_ne)
    have hgam_of_emp : 0 < vB.2.val → vB.2.val + 1 < n →
        ColEmpty c₂ ((vB.2 : ℤ) + stepDir isRight) →
        IsGammaBorder c₂ docs₁ vB.2 isRight := fun hv0 hvn hemp ↦ by
      have hlr : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - 1) = none ∧
          colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) + 1) = none := by
        cases isRight
        · simp only [stepDir_false, ← sub_eq_add_neg, sub_neg_eq_add] at h1j_c₂ hemp
          exact ⟨hemp _, h1j_c₂⟩
        · simp only [stepDir_true] at h1j_c₂ hemp
          exact ⟨h1j_c₂, hemp _⟩
      have hns : ¬ IsSafeVertex c₂ (flipRow hf 1, vB.2) :=
        not_isSafeVertex_flip1_of_three_none hv0 hvn h1_c₂ (Or.inl ⟨h2_c₂, hlr.1, hlr.2⟩)
      have hdoc := assignDoctorIfUnsafe_eq_some_of_not_safe (docs := docs₀)
        (d₁ := (flipRow hf 1, j)) (d₂ := (flipRow hf 2, vB.2)) hns
      have hb_prev : 0 ≤ (vB.2 : ℤ) - stepDir isRight ∧ (vB.2 : ℤ) - stepDir isRight < n :=
        ⟨by omega, by omega⟩
      have hj_fin : (⟨((vB.2 : ℤ) - stepDir isRight).toNat, by omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      refine ⟨hb_prev, hf, aB, h0_c₂, h3_c₂, h1_c₂, h2_c₂, h2j_c₂, h1j_c₂, ?_, ?_⟩
      · rw [hj_fin]; exact hsafe_1j
      · rw [hj_fin]; exact Or.inl hdoc
    have hp_none : docs₀ (flipRow hf 1, vB.2) = none := by
      by_contra hne
      obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.ne_none_iff_exists'.mp hne
      exact hnb (h.sound_inBlock (v := (flipRow hf 1, vB.2))
        (Option.isSome_iff_exists.mpr ⟨(d₁, d₂), ((cleanDocs_eq_some_iff ..).mp hd).2⟩))
    have hnew : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) ∨ (r, vB.2) = (flipRow hf 1, vB.2) := by
      intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
      · exact Or.inr rfl
      · exact Or.inl hs2
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
    have hR : IsRightBorder c₂ vB.2 → HasValidBorderConfig c₂ docs₁ vB.2 true := fun hr ↦ by
      cases isRight
      · exact False.elim (hopp.2 rfl hr)
      · exact Or.inr (Or.inr (Or.inl (hgam_of_emp (by simp only [stepDir_true] at hj_eq; omega)
          (by have := hr.2.1; omega) (by rw [stepDir_true]; exact hr.2.2.1))))
    have hL : IsLeftBorder c₂ vB.2 →
        HasValidBorderConfig c₂ docs₁ vB.2 false ∧ LeftBorderProp5 c₂ docs₁ [] vB.2 := fun hl ↦ by
      cases isRight
      · have hg := hgam_of_emp hl.2.1 (by simp only [stepDir_false] at hj_eq; omega)
          (by rw [stepDir_false, ← sub_eq_add_neg]; exact hl.2.2)
        exact ⟨Or.inr (Or.inr (Or.inl hg)), Or.inr (Or.inl hg)⟩
      · exact False.elim (hopp.1 rfl hl)
    exact aliceRestores_case3_add1 h hB hnb hnoSpec hA (Or.inl ⟨hB_emp, Or.inl rfl⟩)
      (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 3, vB.2)) hnb)) hp_none
      (Or.inl (not_colEmpty_of_colAt_eq_some h3_c₂))
      (fun q ↦ by have := congrArg (fun k : Fin n ↦ (k : ℤ)) (Prod.mk.inj q).2; omega)
      (grid_adj_horiz_step (flipRow hf 1) hstep).symm
      (boxProd_adj_left.mpr (adj_flipRow_12 hf))
      ((colAt_fin c₂ _ _).symm.trans (by rw [← hj_eq]; exact h1j_c₂))
      ((colAt_fin c₂ _ _).symm.trans h2_c₂)
      hsafe_1j hs2
      (fun hd ↦ h.not_isDoctor_of_beta hj_bd hbeta _ (isDoctor_cleanDocs_imp hd))
      (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 2, vB.2)) hnb
        (isDoctor_cleanDocs_imp hd))
      ⟨Or.inl hnb_j, Or.inr (Or.inl ⟨isRight, hstep, Or.inl hbeta⟩)⟩
      ⟨Or.inr rfl, Or.inl hB_emp⟩ hnew hnew hR hL hR hL
  · -- Case 3βF1: `aB ≠ a`, Alice colors `(r2, vB.2)` with `aB`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 2, vB.2) aB := by
      refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_col_ne _ (by omega), hj_eq, h2j]; simp [Ne.symm ha]
      · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hem_next _ _
    exact aliceRestores_sameCol_alpha_pair h hf hB hnb hnoSpec hA hprev_ne
      (Or.inl ⟨hvB, rfl⟩)

private lemma step_case3_betaF_r2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hem_next : ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (hbeta : IsBetaBorder c j isRight) {hf : Bool} {a : Fin 4}
    (h2j : colAt c (flipRow hf 2) j = some a) (h1j : colAt c (flipRow hf 1) j = none)
    (hprev_b : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) = some a ∨
      (isRight = true ∧ j.val = 0))
    (hvB : vB.1 = flipRow hf 2) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := adj_step_facts hnb hstep h2j
  by_cases h0j : colAt c (flipRow hf 0) j = some aB
  · -- Cases 3βF6 and 3βF7: play in `j2 = vB.2 + stepDir isRight`
    have hj_bd := isBorderInDir_of_beta hB_emp hnb hstep hbeta
    obtain ⟨_, hb2, _, _, _⟩ := h.border_step_bounds hj_bd
    let j2 : Fin n := ⟨((j : ℤ) + 2 * stepDir isRight).toNat, by omega⟩
    have hj2v : (j2 : ℤ) = (vB.2 : ℤ) + stepDir isRight := by
      have := Int.toNat_of_nonneg hb2.1; dsimp [j2]; omega
    have hj2_emp : ColEmpty c j2 := by rwa [hj2v]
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
    by_cases h1p3 : colAt c (flipRow hf 1) ((j2 : ℤ) + stepDir isRight) = some aB
    · -- Case 3βF7: Alice colors `(r0, j2)` with `aB`, merging with 2 patient-doctor pairs
      have h0p3_ne : colAt c (flipRow hf 0) ((j2 : ℤ) + stepDir isRight) ≠ some aB := fun h' ↦
        colAt_adj_vert_ne h.proper (adj_flipRow_01 hf) h' h1p3
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 0, j2) aB := by
        refine isLegalColorMove_flip0 hf isRight ?_ ?_ ?_ ?_
        · rw [colAt_update_col_ne _ (by omega)]; exact hj2_emp _
        · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hj2_emp _ _
        · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)),
            show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [colAt_update_col_ne _ (by omega)]; exact h0p3_ne
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 0, j2) (some aB)
      have h2B : colAt c₂ (flipRow hf 2) vB.2 = some aB := by
        rw [← hvB]; exact colAt_two_B c (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm) aB aB
      have h0j2 : colAt c₂ (flipRow hf 0) j2 = some aB :=
        colAt_two_A c vB (flipRow hf 0, j2) aB aB
      have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step_or_zero isRight
        (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h2B)
        (hprev_b.imp (fun hp ↦ not_colEmpty_of_two_moves' hB hA (not_colEmpty_of_colAt_eq_some hp))
          id)
      have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
        (by rw [← hj2v]; exact not_colEmpty_of_colAt_eq_some h0j2)
        (not_colEmpty_of_two_moves' hB hA hprev_ne)
      have hnb_j2 : IsNonBorderCol c₂ j2 := isNonBorderCol_of_step isRight
        (not_colEmpty_of_two_moves' hB hA (not_colEmpty_of_colAt_eq_some h1p3))
        (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some h2B)
      have hsafe_1j : IsSafeVertex c₂ (flipRow hf 1, j) :=
        (isSafeVertex_of_beta_r1 h2j hprev_b).mono
          ((h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA)
          (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
      have hsafe_1j2 : IsSafeVertex c₂ (flipRow hf 1, j2) :=
        isSafeVertex_of_flip_corner_pos (r₁ := 1) (r₂ := 0) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h0j2
          (by rw [colAt_two_col_ne c (by omega) (by omega)]; exact h1p3)
      have hnone_clean : ∀ v : Fin 4 × Fin n, ¬ InBlock c v.2 → cleanDocs c₂ docs v = none :=
        fun v hv ↦ by
          by_contra hne
          obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.ne_none_iff_exists'.mp hne
          exact hv (h.sound_inBlock (by simp [((cleanDocs_eq_some_iff ..).mp hd).2]))
      have hj2_nd : ∀ r : Fin 4, ¬ IsDoctor (cleanDocs c₂ docs) (r, j2) := fun r hd ↦
        h.not_isDoctor_of_not_inBlock (v := (r, j2)) hj2_nb (isDoctor_cleanDocs_imp hd)
      refine aliceRestores_case3_add2_merge h hB hnb hnoSpec hA (htarget _)
        (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 0, j2)) hj2_nb))
        (hnone_clean (flipRow hf 1, vB.2) hnb) (hnone_clean (flipRow hf 2, j2) hj2_nb)
        (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm)
        (Or.inl (not_colEmpty_of_colAt_eq_some h2B))
        (Or.inl (not_colEmpty_of_colAt_eq_some h0j2))
        (fun q ↦ by have := congrArg (fun k : Fin n ↦ (k : ℤ)) (Prod.mk.inj q).2; omega)
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)
        ⟨fun q ↦ hj_ne_j2 (Prod.mk.inj q).2.symm, fun q ↦ hj2_ne_B (Prod.mk.inj q).2,
          fun q ↦ hj_ne_j2 (Prod.mk.inj q).2.symm, fun q ↦ hj2_ne_B (Prod.mk.inj q).2⟩
        (grid_adj_horiz_step (flipRow hf 1) hstep).symm
        (boxProd_adj_left.mpr (adj_flipRow_01 hf).symm)
        (boxProd_adj_left.mpr (adj_flipRow_12 hf).symm)
        (boxProd_adj_left.mpr (adj_flipRow_23 hf))
        ((colAt_fin c₂ _ _).symm.trans
          (by rw [colAt_two_col_ne c (by omega) (by omega)]; exact h1j))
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
        hsafe_1j (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
        hsafe_1j2 (isSafeVertex_of_flip_row c₂ hf j2 (Or.inr rfl))
        (fun hd ↦ h.not_isDoctor_of_beta hj_bd hbeta _ (isDoctor_cleanDocs_imp hd))
        (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 0, vB.2)) hnb
          (isDoctor_cleanDocs_imp hd))
        (hj2_nd _) (hj2_nd _)
        ⟨hnb_j, Or.inr (Or.inl ⟨isRight, hstep, Or.inl hbeta⟩)⟩
        ⟨hnb_B, Or.inl hB_emp⟩ ⟨hnb_j2, Or.inl hj2_emp⟩ ⟨hnb_j2, Or.inl hj2_emp⟩
        hnb_B hnb_j2 ?_ ?_
      · intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (isSafeVertex_of_colAt_eq_some h2B)
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
      · intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf j2 (Or.inl rfl))
        · exact Or.inl hsafe_1j2
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf j2 (Or.inr rfl))
    · -- Case 3βF6: Alice colors `(r1, j2)` with `aB`
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 1, j2) aB := by
        refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
        · rw [colAt_update_col_ne _ (by omega)]; exact hj2_emp _
        · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hj2_emp _ _
        · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hj2_emp _ _
        · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)),
            show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [colAt_update_col_ne _ (by omega)]; exact h1p3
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
        (not_colEmpty_of_two_moves' hB hA hprev_ne)
      have hopp := not_opp_border (k := j2) (isRight := isRight)
        (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some h2B)
      have hbeta2 : IsBetaBorder c₂ j2 isRight :=
        ⟨!hf, aB, by rwa [flipRow_not_2], by rwa [flipRow_not_1],
          Or.inl (by rw [flipRow_not_1, show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
                     exact h2B)⟩
      refine aliceRestores_case3_clean h hB hnb hnoSpec hA (htarget _)
        (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 1, j2)) hj2_nb))
        (isSafe_col_mid hf vB.2
          (isSafeVertex_of_flip_corner_pos (r₁ := 1) (r₂ := 2) (isRight := isRight)
            (by rw [pathGraph_adj]; decide) h2B (by rw [← hj2v]; exact h1j2))
          (isSafeVertex_of_colAt_eq_some h2B))
        (isSafe_col_mid hf j2 (isSafeVertex_of_colAt_eq_some h1j2)
          (isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 1) (isRight := isRight)
            (by rw [pathGraph_adj]; decide) h1j2
            (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]; exact h2B)))
        (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
        (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
        (fun hr ↦ by
          cases isRight
          · exact False.elim (hopp.2 rfl hr)
          · exact Or.inr (Or.inl hbeta2))
        (fun hl ↦ by
          cases isRight
          · exact ⟨Or.inr (Or.inl hbeta2), Or.inl hbeta2⟩
          · exact False.elim (hopp.1 rfl hl))
  · -- Case 3βF5: `(r0, j) ≠ some aB`, Alice colors `(r0, vB.2)` with `aB`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 0, vB.2) aB := by
      refine isLegalColorMove_flip0 hf isRight ?_ ?_ ?_ ?_
      · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_col_ne _ (by omega), hj_eq]; exact h0j
      · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hem_next _ _
    exact aliceRestores_sameCol_alpha_pair h hf hB hnb hnoSpec hA hprev_ne
      (Or.inr ⟨hvB, rfl⟩)

/-- **Case $3\beta F$** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in an empty
column adjacent to a free border `j` in Configuration $\beta$ (covers $3\beta F 1$–$3\beta F 7$). -/
theorem step_case3_betaF {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hem_next : ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (hbeta : IsBetaBorder c j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  have ⟨hf, a, h2j, h1j, hprev_b⟩ := hbeta
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := adj_step_facts hnb hstep h2j
  rcases flipRow_cases hf vB.1 with hrow_eq | hrow_eq | hrow_eq | hrow_eq
  · exact step_case3_betaF_r0 h hB hnb hnoSpec hstep hem_next hbeta h2j h1j hprev_b hrow_eq
  · -- Case 3βF3: Bob plays `(r1, vB.2)` with `aB`, Alice colors `(r3, vB.2)` with `a`
    have h3j_ne : colAt c (flipRow hf 3) j ≠ some a := fun h' ↦
      colAt_adj_vert_ne h.proper (adj_flipRow_23 hf) h2j h'
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 3, vB.2) a := by
      refine isLegalColorMove_flip3 hf isRight ?_ ?_ ?_ ?_
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_col_ne _ (by omega), hj_eq]; exact h3j_ne
      · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hem_next _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 3, vB.2) (some a)
    have h3_c₂ : colAt c₂ (flipRow hf 3) vB.2 = some a :=
      colAt_two_A c vB (flipRow hf 3, vB.2) aB a
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = some aB := by
      rw [← hrow_eq]; exact colAt_two_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1)) aB a
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = none := by
      rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow_eq))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h2j_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some a := by
      rw [colAt_two_col_ne c (by omega) (by omega), hj_eq]; exact h2j
    by_cases ha : aB = a
    · subst ha
      exact aliceRestores_sameCol_alpha_pair h (!hf) hB hnb hnoSpec hA hprev_ne
        (Or.inr ⟨by rw [flipRow_not_2]; exact hrow_eq, (flipRow_not_0 hf).symm⟩)
    · have hdel : IsDeltaBorder c₂ vB.2 isRight :=
        ⟨hf, a, aB, Ne.symm ha, h3_c₂, h2_c₂, h1_c₂, h2j_c₂⟩
      exact aliceRestores_sameCol_dir h hB hnb hnoSpec hA hprev_ne
        (isSafeVertex_of_colAt_eq_some h1_c₂)
        (isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 3) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h3_c₂ h2j_c₂)
        (Or.inr (Or.inr (Or.inr (Or.inl hdel))))
        (fun hr ↦ by subst hr; exact Or.inr (Or.inr (Or.inl hdel)))
  · exact step_case3_betaF_r2 h hB hnb hnoSpec hstep hem_next hbeta h2j h1j hprev_b hrow_eq
  · -- Case 3βF4: Bob plays `(r3, vB.2)` with `aB`, Alice colors `(r1, vB.2)` with `a`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, vB.2) a := by
      refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_row_ne _ (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_col_ne _ (by omega), hj_eq, h1j]; simp
      · rw [colAt_update_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hem_next _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, vB.2) (some a)
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = some a :=
      colAt_two_A c vB (flipRow hf 1, vB.2) aB a
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = none := by
      rw [colAt_two_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow_eq))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h2j_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some a := by
      rw [colAt_two_col_ne c (by omega) (by omega), hj_eq]; exact h2j
    have hbeta' : IsBetaBorder c₂ vB.2 isRight :=
      ⟨!hf, a, by rwa [flipRow_not_2], by rwa [flipRow_not_1], Or.inl (by rwa [flipRow_not_1])⟩
    exact aliceRestores_sameCol_dir h hB hnb hnoSpec hA hprev_ne
      (isSafeVertex_of_colAt_eq_some h1_c₂)
      (isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 1) (isRight := isRight)
        (by rw [pathGraph_adj]; decide) h1_c₂ h2j_c₂)
      (Or.inr (Or.inl hbeta')) (fun hr ↦ by subst hr; exact Or.inl hbeta')

end Case3BetaF

end Papers.arxiv_2412_17668
