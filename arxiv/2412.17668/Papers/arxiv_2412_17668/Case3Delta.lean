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
# Case 3 Empty-Column Moves: New Blocks, $\pi$-Borders, and $\delta$-Borders

Formalization of Cases $3$-new, $3\pi$, and $3\delta$ ($3\delta 1a, 3\delta 1b, 3\delta 2,
3\delta 3a, 3\delta 3b, 3\delta 4, 3\delta 5a$–$3\delta 5d$) of Alice's winning $4$-coloring
strategy on $P_4 \square P_n$ (`arXiv:2412.17668v1`, Section 3), together with reusable
two-move `colAt` and same-column transition helpers for downstream Case 3 modules.

## Main declarations

- `aliceRestores_sameCol_merge_clean`, `aliceRestores_sameCol_dir_clean`: reusable Case 3 helpers
- `step_case3_new`: Case $3$-new (isolated empty column creating a new single-column $\alpha$-block)
- `step_case3_pi`: Case $3\pi$ (empty column adjacent to a $\pi$-border)
- `step_case3_delta`: Case $3\delta$ (empty column adjacent to a $\delta$-border, all subcases)
-/

@[expose] public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Reusable Two-Move and Same-Column Case 3 Helpers -/

section SharedHelpers

lemma not_colEmpty_of_two_moves {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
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

lemma colAt_two_self_A {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    (vB vA : Fin 4 × Fin n) (aB aA : Fin 4) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) vA.1 vA.2 = some aA := by
  rw [colAt_fin, Function.update_self]

lemma colAt_two_self_B {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB vA : Fin 4 × Fin n} (hne : vB ≠ vA) (aB aA : Fin 4) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) vB.1 vB.2 = some aB := by
  rw [colAt_fin, Function.update_of_ne hne, Function.update_self]

lemma colAt_two_of_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB vA : Fin 4 × Fin n} {r : Fin 4} {k : ℤ}
    (hB : (r, k) ≠ (vB.1, (vB.2 : ℤ))) (hA : (r, k) ≠ (vA.1, (vA.2 : ℤ))) (aB aA : Fin 4) :
    colAt (Function.update (Function.update c vB (some aB)) vA (some aA)) r k = colAt c r k := by
  rw [colAt_update, colAt_update]
  have h1 : ¬ (r = vA.1 ∧ k = (vA.2 : ℤ)) := fun ⟨hr, hk⟩ ↦ hA (Prod.ext hr hk)
  have h2 : ¬ (r = vB.1 ∧ k = (vB.2 : ℤ)) := fun ⟨hr, hk⟩ ↦ hB (Prod.ext hr hk)
  simp [h1, h2]

lemma colAt_two_of_col_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB : Fin 4 × Fin n} {rA : Fin 4} {kA : Fin n} {r : Fin 4} {k : ℤ}
    (hB : k ≠ (vB.2 : ℤ)) (hA : k ≠ (kA : ℤ)) (aB aA : Fin 4) :
    colAt (Function.update (Function.update c vB (some aB)) (rA, kA) (some aA)) r k =
      colAt c r k :=
  colAt_two_of_ne c (fun q ↦ hB (Prod.mk.inj q).2) (fun q ↦ hA (Prod.mk.inj q).2) aB aA

lemma colAt_update_of_col_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
    {vB : Fin 4 × Fin n} {r : Fin 4} {k : ℤ} (hB : k ≠ (vB.2 : ℤ)) (aB : Fin 4) :
    colAt (Function.update c vB (some aB)) r k = colAt c r k := by
  rw [colAt_update]; simp [hB]

lemma colAt_update_of_row_ne {n : ℕ} (c : Fin 4 × Fin n → Option (Fin 4))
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

private lemma flipRow_cases (hf : Bool) (r : Fin 4) :
    r = flipRow hf 0 ∨ r = flipRow hf 1 ∨ r = flipRow hf 2 ∨ r = flipRow hf 3 := by
  have h := (flipRow_flipRow hf r).symm
  generalize flipRow hf r = k at h
  fin_cases k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma delta_adj_facts {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {j : Fin n} {isRight : Bool} {r col : Fin 4}
    (hnb : ¬ InBlock c vB.2) (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hrj : colAt c r j = some col) :
    stepDir isRight ≠ 0 ∧ ColEmpty c vB.2 ∧ (vB.2 : ℤ) - stepDir isRight = (j : ℤ) ∧
      ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight) := by
  have hd_ne : stepDir isRight ≠ 0 := stepDir_ne_zero isRight
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hj_eq : (vB.2 : ℤ) - stepDir isRight = (j : ℤ) := by omega
  exact ⟨hd_ne, hB_emp, hj_eq, hj_eq ▸ not_colEmpty_of_colAt_eq_some hrj⟩

private lemma update_eq_none_of_row_ne_empty {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB r : Fin 4}
    (hB_emp : ColEmpty c vB.2) (hr : r ≠ vB.1) :
    Function.update c vB (some aB) (r, vB.2) = none := by
  rw [Function.update_of_ne (fun q ↦ hr (Prod.mk.inj q).1), ← colAt_fin c, hB_emp]

lemma ne_of_legal_horiz_step {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB col : Fin 4} {r : Fin 4} {k : Fin n} {isRight : Bool}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hrow : vB.1 = r) (hstep : (k : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hk : colAt c r k = some col) : aB ≠ col := fun h' ↦ by
  have hvB : vB = (r, vB.2) := Prod.ext hrow rfl
  have hadj : (pathGraph 4 □ pathGraph n).Adj vB (r, k) := by
    rw [hvB]; exact (grid_adj_horiz_step r hstep).symm
  have hne := hB.adj_ne hadj
  rw [colAt_fin] at hk; exact hne (by rw [hk, h'])

lemma cleanDocs_eq_none_of_not_inBlock {n : ℕ} {c c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {v : Fin 4 × Fin n} (hnb : ¬ InBlock c v.2) : cleanDocs c₂ docs v = none := by
  by_contra hne
  obtain ⟨⟨d₁, d₂⟩, hd⟩ := Option.ne_none_iff_exists'.mp hne
  exact hnb (h.sound_inBlock (v := v)
    (Option.isSome_iff_exists.mpr ⟨(d₁, d₂), ((cleanDocs_eq_some_iff ..).mp hd).2⟩))

lemma not_opp_border_of_prev_ne {n : ℕ} {c₂ : Fin 4 × Fin n → Option (Fin 4)}
    {k : Fin n} {isRight : Bool} (hprev : ¬ ColEmpty c₂ ((k : ℤ) - stepDir isRight)) :
    (isRight = true → ¬ IsLeftBorder c₂ k) ∧ (isRight = false → ¬ IsRightBorder c₂ k) := by
  cases isRight
  · simp only [stepDir_false, sub_neg_eq_add] at hprev
    exact ⟨fun hc ↦ (by cases hc), fun _ hrb ↦ hprev hrb.2.2.1⟩
  · simp only [stepDir_true] at hprev
    exact ⟨fun _ hlb ↦ hprev hlb.2.2, fun hc ↦ (by cases hc)⟩

lemma isSafe_col_of_flip_mid {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    (hf : Bool) (k : Fin n)
    (h1 : IsSafeVertex c (flipRow hf 1, k)) (h2 : IsSafeVertex c (flipRow hf 2, k)) :
    ∀ r : Fin 4, IsSafeVertex c (r, k) := fun r ↦ by
  rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
  · exact isSafeVertex_of_flip_row c hf k (Or.inl rfl)
  · exact h1
  · exact h2
  · exact isSafeVertex_of_flip_row c hf k (Or.inr rfl)

lemma aliceRestores_sameCol_merge_clean {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB aA : Fin 4} {hf : Bool} {rA : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (rA, vB.2) aA)
    {isRight : Bool}
    (hprev : ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight))
    (hnext : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (h1 : IsSafeVertex (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
      (flipRow hf 1, vB.2))
    (h2 : IsSafeVertex (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA))
      (flipRow hf 2, vB.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hnb2 : IsNonBorderCol
      (Function.update (Function.update c vB (some aB)) (rA, vB.2) (some aA)) vB.2 :=
    isNonBorderCol_of_step isRight (not_colEmpty_of_two_moves hB hA hnext)
      (not_colEmpty_of_two_moves hB hA hprev)
  have hsafe := isSafe_col_of_flip_mid hf vB.2 h1 h2
  exact aliceRestores_case3_clean h hB hnb hnoSpec hA (Or.inl ⟨hB_emp, Or.inl rfl⟩)
    (Or.inl (h.not_isDoctor_of_not_inBlock (v := (rA, vB.2)) hnb)) hsafe hsafe
    (fun hr ↦ False.elim (hnb2.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnb2.not_isLeftBorder hl))
    (fun hr ↦ False.elim (hnb2.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnb2.not_isLeftBorder hl))

lemma aliceRestores_sameCol_dir_clean {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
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
  have hopp := not_opp_border_of_prev_ne (not_colEmpty_of_two_moves hB hA hprev)
  have hsafe := isSafe_col_of_flip_mid hf vB.2 h1 h2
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

end SharedHelpers

/-! ### 2. Case $3$-new (New Single-Column Block) -/

section Case3New

/-- **Case $3$-new** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in an empty
column whose adjacent columns `vB.2 - 1` and `vB.2 + 1` are also empty; Alice colors the vertex
at vertical distance `2` in column `vB.2` with `aB`, creating a new single-column $\alpha$-block. -/
theorem step_case3_new {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hem_prev : ColEmpty c ((vB.2 : ℤ) - 1)) (hem_next : ColEmpty c ((vB.2 : ℤ) + 1)) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hpos : 0 < vB.2.val := by
    by_contra h0
    have hz : vB.2 = ⟨0, Nat.zero_lt_of_lt vB.2.isLt⟩ := Fin.ext (by dsimp; omega)
    exact h.not_colEmpty_zero (Nat.zero_lt_of_lt vB.2.isLt) (by simpa [hz] using hB_emp)
  have hsub : ∀ (hf isTop : Bool), vB.1 = flipRow hf (if isTop then 2 else 0) →
      AliceRestores (Function.update c vB (some aB)) := fun hf isTop hrow ↦ by
    let rA : Fin 4 := flipRow hf (if isTop then 0 else 2)
    let c₁ := Function.update c vB (some aB)
    let c₂ := Function.update c₁ (rA, vB.2) (some aB)
    have hrne : rA ≠ vB.1 := by
      rw [hrow]; cases isTop <;> simp [rA]
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove c₁ (rA, vB.2) aB := by
      cases isTop
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrow rA
        refine isLegalColorMove_flip2 hf true ?_ ?_ ?_ ?_ ?_
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact hB_emp _
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [stepDir_true, colAt_update_of_col_ne _ (by omega)]
          exact colAt_ne_some_of_colEmpty hem_prev _ _
        · rw [stepDir_true, colAt_update_of_col_ne _ (by omega)]
          exact colAt_ne_some_of_colEmpty hem_next _ _
      · simp only [↓reduceIte] at hrow rA
        refine isLegalColorMove_flip0 hf true ?_ ?_ ?_ ?_
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact hB_emp _
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [stepDir_true, colAt_update_of_col_ne _ (by omega)]
          exact colAt_ne_some_of_colEmpty hem_prev _ _
        · rw [stepDir_true, colAt_update_of_col_ne _ (by omega)]
          exact colAt_ne_some_of_colEmpty hem_next _ _
    have h0_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some aB := by
      cases isTop
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrow rA
        rw [← hrow]; exact colAt_two_self_B c (fun e ↦ hrne (Prod.mk.inj e).1.symm) aB aB
      · simp only [↓reduceIte] at hrow rA; exact colAt_two_self_A c vB (rA, vB.2) aB aB
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = some aB := by
      cases isTop
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrow rA
        exact colAt_two_self_A c vB (rA, vB.2) aB aB
      · simp only [↓reduceIte] at hrow rA
        rw [← hrow]; exact colAt_two_self_B c (fun e ↦ hrne (Prod.mk.inj e).1.symm) aB aB
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
      have hneB : flipRow hf 1 ≠ vB.1 := by rw [hrow]; cases isTop <;> simp
      have hneA : flipRow hf 1 ≠ rA := by cases isTop <;> simp [rA]
      rw [colAt_two_of_ne c (fun e ↦ hneB (Prod.mk.inj e).1) (fun e ↦ hneA (Prod.mk.inj e).1)]
      exact hB_emp _
    have h3_c₂ : colAt c₂ (flipRow hf 3) vB.2 = none := by
      have hneB : flipRow hf 3 ≠ vB.1 := by rw [hrow]; cases isTop <;> simp
      have hneA : flipRow hf 3 ≠ rA := by cases isTop <;> simp [rA]
      rw [colAt_two_of_ne c (fun e ↦ hneB (Prod.mk.inj e).1) (fun e ↦ hneA (Prod.mk.inj e).1)]
      exact hB_emp _
    have hsafe : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) :=
      isSafe_col_of_flip_mid hf vB.2 (isSafeVertex_of_flip_vert h0_c₂ h2_c₂)
        (isSafeVertex_of_colAt_eq_some h2_c₂)
    have hnoR : ¬ IsRightBorder c₂ vB.2 := fun hr ↦
      hr.2.2.2 ⟨hpos, fun r ↦ by
        rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact hem_prev r⟩
    have hnd : ∀ r : Fin 4, ¬ IsDoctor (cleanDocs c₂ docs) (r, vB.2) := fun r hd ↦
      h.not_isDoctor_of_not_inBlock (v := (r, vB.2)) hnb (isDoctor_cleanDocs_imp hd)
    have hL : HasValidBorderConfig c₂ (cleanDocs c₂ docs) vB.2 false ∧
        LeftBorderProp5 c₂ (cleanDocs c₂ docs) [] vB.2 :=
      ⟨Or.inl ⟨hf, aB, h0_c₂, h2_c₂, hnd _, hnd _, fun b hb ↦ by rw [h1_c₂] at hb; cases hb⟩,
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hf, aB, h0_c₂, h2_c₂, h1_c₂, h3_c₂, hnd _, hnd _⟩))))⟩
    exact aliceRestores_case3_clean h hB hnb hnoSpec hA (Or.inl ⟨hB_emp, Or.inl rfl⟩)
      (Or.inl (h.not_isDoctor_of_not_inBlock (v := (rA, vB.2)) hnb)) hsafe hsafe
      (fun hr ↦ False.elim (hnoR hr)) (fun _ ↦ hL)
      (fun hr ↦ False.elim (hnoR hr)) (fun _ ↦ hL)
  rcases vB with ⟨rB, jB⟩; fin_cases rB
  · exact hsub false false rfl
  · exact hsub true true rfl
  · exact hsub false true rfl
  · exact hsub true false rfl

end Case3New

/-! ### 3. Case $3\pi$ (Empty Column Adjacent to a $\pi$-Border) -/

section Case3Pi

/-- **Case $3\pi$** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in the empty
column adjacent to a border `j` in Configuration $\pi$; Alice always responds inside column `vB.2`,
merging the two blocks with all vertices safe. -/
theorem step_case3_pi {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hpi : IsPiBorder c j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hf, a, b, e, hab, hae, hbe, h0j, h3j, h2j, h1j, h1p2, _⟩ := hpi
  obtain ⟨w, hwa, hwb, hwe, huniq⟩ := exists_fourth_color hab hae hbe
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := delta_adj_facts hnb hstep h0j
  have hp_eq : (vB.2 : ℤ) + stepDir isRight = (j : ℤ) + 2 * stepDir isRight := by omega
  have hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight) :=
    hp_eq ▸ not_colEmpty_of_colAt_eq_some h1p2
  have h1m : colAt c (flipRow hf 1) ((vB.2 : ℤ) - stepDir isRight) = some e := by rwa [hj_eq]
  have h2m : colAt c (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some b := by rwa [hj_eq]
  have h1p : colAt c (flipRow hf 1) ((vB.2 : ℤ) + stepDir isRight) = some b := by rwa [hp_eq]
  have hleg_r1 : ∀ col : Fin 4, col ≠ e → col ≠ b →
      vB.1 ≠ flipRow hf 1 → (vB.1 = flipRow hf 0 → aB ≠ col) →
      (vB.1 = flipRow hf 2 → aB ≠ col) →
      (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, vB.2) col :=
    fun col hce hcb hn1 h0c h2c ↦ by
    refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
    · rw [colAt_update_of_row_ne _ hn1.symm]; exact hB_emp _
    · rw [colAt_update]; split_ifs with hq
      · simp [h0c hq.1.symm]
      · exact colAt_ne_some_of_colEmpty hB_emp _ _
    · rw [colAt_update]; split_ifs with hq
      · simp [h2c hq.1.symm]
      · exact colAt_ne_some_of_colEmpty hB_emp _ _
    · rw [colAt_update_of_col_ne _ (by omega), h1m]; simp [hce.symm]
    · rw [colAt_update_of_col_ne _ (by omega), h1p]; simp [hcb.symm]
  have hleg_r2 : ∀ col : Fin 4, col ≠ b →
      colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) ≠ some col →
      vB.1 ≠ flipRow hf 2 → (vB.1 = flipRow hf 1 → aB ≠ col) →
      (vB.1 = flipRow hf 3 → aB ≠ col) →
      (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 2, vB.2) col :=
    fun col hcb h2p hn2 h1c h3c ↦ by
    refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
    · rw [colAt_update_of_row_ne _ hn2.symm]; exact hB_emp _
    · rw [colAt_update]; split_ifs with hq
      · simp [h1c hq.1.symm]
      · exact colAt_ne_some_of_colEmpty hB_emp _ _
    · rw [colAt_update]; split_ifs with hq
      · simp [h3c hq.1.symm]
      · exact colAt_ne_some_of_colEmpty hB_emp _ _
    · rw [colAt_update_of_col_ne _ (by omega), h2m]; simp [hcb.symm]
    · rw [colAt_update_of_col_ne _ (by omega)]; exact h2p
  rcases flipRow_cases hf vB.1 with hrow_eq | hrow_eq | hrow_eq | hrow_eq
  · -- Bob plays `(r0, vB.2)` with `aB ≠ a`
    have haB_ne_a : aB ≠ a := ne_of_legal_horiz_step hB hrow_eq hstep h0j
    by_cases hbe_case : aB = b ∨ aB = e
    · have h2_none : Function.update c vB (some aB) (flipRow hf 2, vB.2) = none :=
        update_eq_none_of_row_ne_empty hB_emp
          (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
      have h3_none : Function.update c vB (some aB) (flipRow hf 3, vB.2) = none :=
        update_eq_none_of_row_ne_empty hB_emp
          (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
      obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h2_none
        ⟨(flipRow hf 3, vB.2), boxProd_adj_left.mpr (adj_flipRow_23 hf), h3_none⟩
      refine aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne ?_
        (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
      have h0_c₂ : colAt (Function.update (Function.update c vB (some aB))
          (flipRow hf 2, vB.2) (some aA)) (flipRow hf 0) vB.2 = some aB := by
        rw [← hrow_eq]; exact colAt_two_self_B c
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1)) aB aA
      rcases hbe_case with rfl | rfl
      · exact isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 1) (r₂ := 0)
          (by rw [pathGraph_adj]; decide) h0_c₂
          (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1p)
      · exact isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 1) (r₂ := 0)
          (by rw [pathGraph_adj]; decide) h0_c₂
          (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1m)
    · push Not at hbe_case
      have haB_w : aB = w := huniq aB haB_ne_a hbe_case.1 hbe_case.2
      subst aB
      by_cases h2p : colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) = some w
      · have hA := hleg_r2 e hbe.symm (by rw [h2p]; simp [hwe])
          (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
          (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
          (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
        refine aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne ?_
          (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
        exact isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 1) (r₂ := 2)
          (by rw [pathGraph_adj]; decide) (colAt_two_self_A c vB (flipRow hf 2, vB.2) w e)
          (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1m)
      · have hA := hleg_r2 w hwb h2p
          (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
          (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
          (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
        refine aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne ?_
          (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
        have h0_c₂ : colAt (Function.update (Function.update c vB (some w))
            (flipRow hf 2, vB.2) (some w)) (flipRow hf 0) vB.2 = some w := by
          rw [← hrow_eq]; exact colAt_two_self_B c
            (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1)) w w
        exact isSafeVertex_of_flip_vert h0_c₂ (colAt_two_self_A c vB (flipRow hf 2, vB.2) w w)
  · -- Bob plays `(r1, vB.2)`: Alice plays `(r2, vB.2)`
    have h2_none : Function.update c vB (some aB) (flipRow hf 2, vB.2) = none :=
      update_eq_none_of_row_ne_empty hB_emp (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
    have h3_none : Function.update c vB (some aB) (flipRow hf 3, vB.2) = none :=
      update_eq_none_of_row_ne_empty hB_emp (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h2_none
      ⟨(flipRow hf 3, vB.2), boxProd_adj_left.mpr (adj_flipRow_23 hf), h3_none⟩
    have h1_c₂ : colAt (Function.update (Function.update c vB (some aB))
        (flipRow hf 2, vB.2) (some aA)) (flipRow hf 1) vB.2 = some aB := by
      rw [← hrow_eq]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1)) aB aA
    exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
      (isSafeVertex_of_colAt_eq_some h1_c₂)
      (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
  · -- Bob plays `(r2, vB.2)`: Alice plays `(r1, vB.2)`
    have h1_none : Function.update c vB (some aB) (flipRow hf 1, vB.2) = none :=
      update_eq_none_of_row_ne_empty hB_emp (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
    have h0_none : Function.update c vB (some aB) (flipRow hf 0, vB.2) = none :=
      update_eq_none_of_row_ne_empty hB_emp (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h1_none
      ⟨(flipRow hf 0, vB.2), boxProd_adj_left.mpr (adj_flipRow_01 hf).symm, h0_none⟩
    have h2_c₂ : colAt (Function.update (Function.update c vB (some aB))
        (flipRow hf 1, vB.2) (some aA)) (flipRow hf 2) vB.2 = some aB := by
      rw [← hrow_eq]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1)) aB aA
    exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
      (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
      (isSafeVertex_of_colAt_eq_some h2_c₂)
  · -- Bob plays `(r3, vB.2)` with `aB ≠ a`
    have haB_ne_a : aB ≠ a := ne_of_legal_horiz_step hB hrow_eq hstep h3j
    by_cases hbw : aB = b
    · subst aB
      have h1_none : Function.update c vB (some b) (flipRow hf 1, vB.2) = none :=
        update_eq_none_of_row_ne_empty hB_emp
          (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
      have h0_none : Function.update c vB (some b) (flipRow hf 0, vB.2) = none :=
        update_eq_none_of_row_ne_empty hB_emp
          (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
      obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h1_none
        ⟨(flipRow hf 0, vB.2), boxProd_adj_left.mpr (adj_flipRow_01 hf).symm, h0_none⟩
      refine aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
        (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl)) ?_
      have h3_c₂ : colAt (Function.update (Function.update c vB (some b))
          (flipRow hf 1, vB.2) (some aA)) (flipRow hf 3) vB.2 = some b := by
        rw [← hrow_eq]; exact colAt_two_self_B c
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1)) b aA
      exact isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 2) (r₂ := 3)
        (by rw [pathGraph_adj]; decide) h3_c₂
        (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2m)
    · by_cases hew : aB = e
      · subst aB
        cases h2p : colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) with
        | none =>
          have hA := hleg_r2 w hwb (by simp [h2p])
            (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
            (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
            (fun _ ↦ hwe.symm)
          refine aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne ?_
            (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
          have hbp := colAt_eq_some_imp_bounds h1p
          let j2 : Fin n := ⟨((vB.2 : ℤ) + stepDir isRight).toNat, by omega⟩
          have hj2v : (j2 : ℤ) = (vB.2 : ℤ) + stepDir isRight := Int.toNat_of_nonneg hbp.1
          let c₂ := Function.update (Function.update c vB (some e)) (flipRow hf 2, vB.2) (some w)
          refine isSafeVertex_of_cond_d (c := c₂) hbe.symm hwe.symm hwb.symm
            hae hab hwa.symm
            (grid_adj_horiz_step (flipRow hf 1) hstep).symm
            (grid_adj_horiz_step (flipRow hf 1) hj2v.symm)
            (boxProd_adj_left.mpr (adj_flipRow_12 hf))
            (boxProd_adj_left.mpr (adj_flipRow_01 hf).symm)
            (grid_adj_horiz_step (flipRow hf 0) hstep).symm ?_ ?_ ?_ ?_ ?_
          · exact (colAt_fin c₂ _ _).symm.trans
              (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1j)
          · exact (colAt_fin c₂ _ _).symm.trans
              (by rw [colAt_two_of_col_ne c (by omega) (by omega), hj2v]; exact h1p)
          · exact Function.update_self ..
          · exact (colAt_fin c₂ _ _).symm.trans (by
              rw [colAt_two_of_ne c
                (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow_eq))
                (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]
              exact hB_emp _)
          · exact (colAt_fin c₂ _ _).symm.trans
              (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h0j)
        | some col2 =>
          have hcol2_ne_b : col2 ≠ b := fun h' ↦
            colAt_adj_vert_ne h.proper (adj_flipRow_12 hf) h1p (h' ▸ h2p)
          by_cases hce : col2 = e
          · subst col2
            have h1_none : Function.update c vB (some e) (flipRow hf 1, vB.2) = none :=
              update_eq_none_of_row_ne_empty hB_emp
                (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
            have h0_none : Function.update c vB (some e) (flipRow hf 0, vB.2) = none :=
              update_eq_none_of_row_ne_empty hB_emp
                (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
            obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h1_none
              ⟨(flipRow hf 0, vB.2), boxProd_adj_left.mpr (adj_flipRow_01 hf).symm, h0_none⟩
            refine aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
              (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl)) ?_
            have h3_c₂ : colAt (Function.update (Function.update c vB (some e))
                (flipRow hf 1, vB.2) (some aA)) (flipRow hf 3) vB.2 = some e := by
              rw [← hrow_eq]; exact colAt_two_self_B c
                (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1))
                e aA
            exact isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 2) (r₂ := 3)
              (by rw [pathGraph_adj]; decide) h3_c₂
              (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2p)
          · have hA := hleg_r1 col2 hce hcol2_ne_b
              (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
              (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
              (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
            refine aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
              (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl)) ?_
            exact isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 2) (r₂ := 1)
              (by rw [pathGraph_adj]; decide) (colAt_two_self_A c vB (flipRow hf 1, vB.2) e col2)
              (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2p)
      · have haB_w : aB = w := huniq aB haB_ne_a hbw hew
        subst aB
        have hA := hleg_r1 w hwe hwb
          (by rw [hrow_eq]; exact flipRow_ne_of_ne hf (by decide))
          (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
          (fun q ↦ False.elim (flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans q)))
        refine aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
          (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl)) ?_
        have h3_c₂ : colAt (Function.update (Function.update c vB (some w))
            (flipRow hf 1, vB.2) (some w)) (flipRow hf 3) vB.2 = some w := by
          rw [← hrow_eq]; exact colAt_two_self_B c
            (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow_eq.symm.trans (Prod.mk.inj q).1)) w w
        exact isSafeVertex_of_flip_vert_two (colAt_two_self_A c vB (flipRow hf 1, vB.2) w w) h3_c₂

end Case3Pi

/-! ### 4. Case $3\delta$ (Empty Column Adjacent to a $\delta$-Border) -/

section Case3Delta

private lemma step_case3_delta_r0 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    {hf : Bool} {x y : Fin 4} (hxy : x ≠ y)
    (h3j : colAt c (flipRow hf 3) j = some x) (h2j : colAt c (flipRow hf 2) j = none)
    (h1j : colAt c (flipRow hf 1) j = some y) (hvB : vB.1 = flipRow hf 0) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := delta_adj_facts hnb hstep h1j
  have hleg_r2 : ∀ col : Fin 4,
      colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) ≠ some col →
      (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 2, vB.2) col := fun col h2p ↦ by
    refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
    · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
      exact hB_emp _
    · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
      exact colAt_ne_some_of_colEmpty hB_emp _ _
    · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
      exact colAt_ne_some_of_colEmpty hB_emp _ _
    · rw [colAt_update_of_col_ne _ (by omega), hj_eq]; simp [h2j]
    · rw [colAt_update_of_col_ne _ (by omega)]; exact h2p
  by_cases h2p : colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) = some aB
  · have hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight) :=
      not_colEmpty_of_colAt_eq_some h2p
    by_cases hay : aB = y
    · -- Case 3δ1b: Alice colors `(r3, vB.2)` with `y`
      subst hay
      have h3p_ne : colAt c (flipRow hf 3) ((vB.2 : ℤ) + stepDir isRight) ≠ some aB := fun h' ↦
        colAt_adj_vert_ne h.proper (adj_flipRow_23 hf) h2p h'
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 3, vB.2) aB := by
        refine isLegalColorMove_flip3 hf isRight ?_ ?_ ?_ ?_
        · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
          exact hB_emp _
        · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [colAt_update_of_col_ne _ (by omega), hj_eq, h3j]; simp [hxy]
        · rw [colAt_update_of_col_ne _ (by omega)]; exact h3p_ne
      have h0_c₂ : colAt (Function.update (Function.update c vB (some aB))
          (flipRow hf 3, vB.2) (some aB)) (flipRow hf 0) vB.2 = some aB := by
        rw [← hvB]; exact colAt_two_self_B c
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (hvB.symm.trans (Prod.mk.inj q).1)) aB aB
      exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
        (isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 1) (r₂ := 0)
          (by rw [pathGraph_adj]; decide) h0_c₂
          (by rw [colAt_two_of_col_ne c (by omega) (by omega), hj_eq]; exact h1j))
        (isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 2) (r₂ := 3)
          (by rw [pathGraph_adj]; decide) (colAt_two_self_A c vB (flipRow hf 3, vB.2) aB aB)
          (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2p))
    · -- Case 3δ2 (merge branch): `(r2, vB.2 + d) = aB ≠ y`, Alice colors `(r2, vB.2)` with `y`
      have hA := hleg_r2 y (by rw [h2p]; simp [hay])
      exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
        (isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 1) (r₂ := 2)
          (by rw [pathGraph_adj]; decide) (colAt_two_self_A c vB (flipRow hf 2, vB.2) aB y)
          (by rw [colAt_two_of_col_ne c (by omega) (by omega), hj_eq]; exact h1j))
        (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
  · -- Cases 3δ1a and 3δ2 (α-border branch): Alice colors `(r2, vB.2)` with `aB`
    have hA := hleg_r2 aB h2p
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, vB.2) (some aB)
    have h0_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some aB := by
      rw [← hvB]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hvB.symm.trans (Prod.mk.inj q).1)) aB aB
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = some aB :=
      colAt_two_self_A c vB (flipRow hf 2, vB.2) aB aB
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h3_c₂ : colAt c₂ (flipRow hf 3) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have hnd : ∀ r : Fin 4, ¬ IsDoctor (cleanDocs c₂ docs) (r, vB.2) := fun r hd ↦
      h.not_isDoctor_of_not_inBlock (v := (r, vB.2)) hnb (isDoctor_cleanDocs_imp hd)
    exact aliceRestores_sameCol_dir_clean h hB hnb hnoSpec hA hprev_ne
      (isSafeVertex_of_flip_vert h0_c₂ h2_c₂)
      (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
      (Or.inl ⟨hf, aB, h0_c₂, h2_c₂, hnd _, hnd _, fun b hb ↦ by rw [h1_c₂] at hb; cases hb⟩)
      (fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hf, aB, h0_c₂, h2_c₂, h1_c₂, h3_c₂, hnd _, hnd _⟩)))))

private lemma step_case3_delta_r1 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hdel : IsDeltaBorder c j isRight)
    {hf : Bool} {x y : Fin 4}
    (h3j : colAt c (flipRow hf 3) j = some x) (h2j : colAt c (flipRow hf 2) j = none)
    (h1j : colAt c (flipRow hf 1) j = some y)
    (h2prev : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some x)
    (hvB : vB.1 = flipRow hf 1) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := delta_adj_facts hnb hstep h1j
  by_cases hnext_emp : ColEmpty c ((vB.2 : ℤ) + stepDir isRight)
  · have hj_bd := isBorderInDir_of_delta hB_emp hnb hstep hdel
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
    by_cases h2p3 : colAt c (flipRow hf 2) ((j2 : ℤ) + stepDir isRight) = some aB
    · -- Case 3δ3b: Alice colors `(r3, j2)` with `aB`
      have h3p3_ne : colAt c (flipRow hf 3) ((j2 : ℤ) + stepDir isRight) ≠ some aB := fun h' ↦
        colAt_adj_vert_ne h.proper (adj_flipRow_23 hf) h2p3 h'
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 3, j2) aB := by
        refine isLegalColorMove_flip3 hf isRight ?_ ?_ ?_ ?_
        · rw [colAt_update_of_col_ne _ (by omega)]; exact hj2_emp _
        · rw [colAt_update_of_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hj2_emp _ _
        · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)),
            show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [colAt_update_of_col_ne _ (by omega)]; exact h3p3_ne
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 3, j2) (some aB)
      have h1B : colAt c₂ (flipRow hf 1) vB.2 = some aB := by
        rw [← hvB]; exact colAt_two_self_B c (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm) aB aB
      have h3j2 : colAt c₂ (flipRow hf 3) j2 = some aB :=
        colAt_two_self_A c vB (flipRow hf 3, j2) aB aB
      have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step isRight
        (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h1B)
        (not_colEmpty_of_two_moves hB hA (not_colEmpty_of_colAt_eq_some h2prev))
      have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
        (by rw [← hj2v]; exact not_colEmpty_of_colAt_eq_some h3j2)
        (not_colEmpty_of_two_moves hB hA hprev_ne)
      have hnb_j2 : IsNonBorderCol c₂ j2 := isNonBorderCol_of_step isRight
        (not_colEmpty_of_two_moves hB hA (not_colEmpty_of_colAt_eq_some h2p3))
        (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some h1B)
      have hsafe_2j : IsSafeVertex c₂ (flipRow hf 2, j) :=
        (isSafeVertex_of_delta_r2 h3j h2prev).mono
          ((h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA)
          (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
      have hsafe_2j2 : IsSafeVertex c₂ (flipRow hf 2, j2) :=
        isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 2) (r₂ := 3)
          (by rw [pathGraph_adj]; decide) h3j2
          (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2p3)
      have hj2_nd : ∀ r : Fin 4, ¬ IsDoctor (cleanDocs c₂ docs) (r, j2) := fun r hd ↦
        h.not_isDoctor_of_not_inBlock (v := (r, j2)) hj2_nb (isDoctor_cleanDocs_imp hd)
      refine aliceRestores_case3_add2_merge h hB hnb hnoSpec hA (htarget _)
        (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 3, j2)) hj2_nb))
        (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 2, vB.2)) hnb)
        (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 1, j2)) hj2_nb)
        (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm)
        (Or.inl (not_colEmpty_of_colAt_eq_some h1B))
        (Or.inl (not_colEmpty_of_colAt_eq_some h3j2))
        (fun q ↦ by have := congrArg (fun k : Fin n ↦ (k : ℤ)) (Prod.mk.inj q).2; omega)
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)
        ⟨fun q ↦ hj_ne_j2 (Prod.mk.inj q).2.symm, fun q ↦ hj2_ne_B (Prod.mk.inj q).2,
          fun q ↦ hj_ne_j2 (Prod.mk.inj q).2.symm, fun q ↦ hj2_ne_B (Prod.mk.inj q).2⟩
        (grid_adj_horiz_step (flipRow hf 2) hstep).symm
        (boxProd_adj_left.mpr (adj_flipRow_23 hf))
        (boxProd_adj_left.mpr (adj_flipRow_12 hf))
        (boxProd_adj_left.mpr (adj_flipRow_01 hf).symm)
        ((colAt_fin c₂ _ _).symm.trans
          (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2j))
        ((colAt_fin c₂ _ _).symm.trans (by
          rw [colAt_two_of_ne c
            (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
            (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]
          exact hB_emp _))
        ((colAt_fin c₂ _ _).symm.trans (by
          rw [colAt_two_of_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
            (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]
          exact hj2_emp _))
        ((colAt_fin c₂ _ _).symm.trans (by
          rw [colAt_two_of_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
            (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]
          exact hj2_emp _))
        hsafe_2j (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
        hsafe_2j2 (isSafeVertex_of_flip_row c₂ hf j2 (Or.inl rfl))
        (fun hd ↦ h.not_isDoctor_of_delta hj_bd hdel _ (isDoctor_cleanDocs_imp hd))
        (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 3, vB.2)) hnb
          (isDoctor_cleanDocs_imp hd))
        (hj2_nd _) (hj2_nd _)
        ⟨hnb_j, Or.inr (Or.inl ⟨isRight, hstep, Or.inr (Or.inr hdel)⟩)⟩
        ⟨hnb_B, Or.inl hB_emp⟩ ⟨hnb_j2, Or.inl hj2_emp⟩ ⟨hnb_j2, Or.inl hj2_emp⟩
        hnb_B hnb_j2 ?_ ?_
      · intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
        · exact Or.inl (isSafeVertex_of_colAt_eq_some h1B)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
      · intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf j2 (Or.inl rfl))
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl hsafe_2j2
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf j2 (Or.inr rfl))
    · -- Case 3δ3a: Alice colors `(r2, j2)` with `aB`
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 2, j2) aB := by
        refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
        · rw [colAt_update_of_col_ne _ (by omega)]; exact hj2_emp _
        · rw [colAt_update_of_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hj2_emp _ _
        · rw [colAt_update_of_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hj2_emp _ _
        · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)),
            show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [colAt_update_of_col_ne _ (by omega)]; exact h2p3
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, j2) (some aB)
      have h1B : colAt c₂ (flipRow hf 1) vB.2 = some aB := by
        rw [← hvB]; exact colAt_two_self_B c (fun q ↦ hj2_ne_B (Prod.mk.inj q).2.symm) aB aB
      have h2j2 : colAt c₂ (flipRow hf 2) j2 = some aB :=
        colAt_two_self_A c vB (flipRow hf 2, j2) aB aB
      have h1j2 : colAt c₂ (flipRow hf 1) j2 = none := by
        rw [colAt_two_of_ne c (fun q ↦ by have := (Prod.mk.inj q).2; omega)
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hj2_emp _
      have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
        (by rw [← hj2v]; exact not_colEmpty_of_colAt_eq_some h2j2)
        (not_colEmpty_of_two_moves hB hA hprev_ne)
      have hopp := not_opp_border_of_prev_ne (k := j2) (isRight := isRight)
        (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]
            exact not_colEmpty_of_colAt_eq_some h1B)
      have hbeta : IsBetaBorder c₂ j2 isRight :=
        ⟨hf, aB, h2j2, h1j2,
          Or.inl (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]; exact h1B)⟩
      refine aliceRestores_case3_clean h hB hnb hnoSpec hA (htarget _)
        (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 2, j2)) hj2_nb))
        (isSafe_col_of_flip_mid hf vB.2
          (isSafeVertex_of_colAt_eq_some h1B)
          (isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 2) (r₂ := 1)
            (by rw [pathGraph_adj]; decide) h1B (by rw [← hj2v]; exact h2j2)))
        (isSafe_col_of_flip_mid hf j2
          (isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 1) (r₂ := 2)
            (by rw [pathGraph_adj]; decide) h2j2
            (by rw [show (j2 : ℤ) - stepDir isRight = (vB.2 : ℤ) by omega]; exact h1B))
          (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl)))
        (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
        (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
        (fun hr ↦ by
          cases isRight
          · exact False.elim (hopp.2 rfl hr)
          · exact Or.inr (Or.inl hbeta))
        (fun hl ↦ by
          cases isRight
          · exact ⟨Or.inr (Or.inl hbeta), Or.inl hbeta⟩
          · exact False.elim (hopp.1 rfl hl))
  · -- Non-empty `vB.2 + d`: merge by coloring `(r2, vB.2)`
    have h2_none : Function.update c vB (some aB) (flipRow hf 2, vB.2) = none :=
      update_eq_none_of_row_ne_empty hB_emp (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))
    have h3_none : Function.update c vB (some aB) (flipRow hf 3, vB.2) = none :=
      update_eq_none_of_row_ne_empty hB_emp (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h2_none
      ⟨(flipRow hf 3, vB.2), boxProd_adj_left.mpr (adj_flipRow_23 hf), h3_none⟩
    have h1_c₂ : colAt (Function.update (Function.update c vB (some aB))
        (flipRow hf 2, vB.2) (some aA)) (flipRow hf 1) vB.2 = some aB := by
      rw [← hvB]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hvB.symm.trans (Prod.mk.inj q).1)) aB aA
    exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_emp
      (isSafeVertex_of_colAt_eq_some h1_c₂)
      (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))

private lemma step_case3_delta_r2 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    {hf : Bool} {y : Fin 4}
    (h1j : colAt c (flipRow hf 1) j = some y) (hvB : vB.1 = flipRow hf 2) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := delta_adj_facts hnb hstep h1j
  by_cases hnext_emp : ColEmpty c ((vB.2 : ℤ) + stepDir isRight)
  · -- Case 3δ4 (free): Alice colors `(r0, vB.2)` with `y`
    have h0j_ne : colAt c (flipRow hf 0) j ≠ some y := fun h' ↦
      colAt_adj_vert_ne h.proper (adj_flipRow_01 hf) h' h1j
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 0, vB.2) y := by
      refine isLegalColorMove_flip0 hf isRight ?_ ?_ ?_ ?_
      · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_of_col_ne _ (by omega), hj_eq]; exact h0j_ne
      · rw [colAt_update_of_col_ne _ (by omega)]; exact colAt_ne_some_of_colEmpty hnext_emp _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 0, vB.2) (some y)
    have h0_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some y :=
      colAt_two_self_A c vB (flipRow hf 0, vB.2) aB y
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = some aB := by
      rw [← hvB]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hvB.symm.trans (Prod.mk.inj q).1)) aB y
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h3_c₂ : colAt c₂ (flipRow hf 3) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h1j_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir isRight) = some y := by
      rw [colAt_two_of_col_ne c (by omega) (by omega), hj_eq]; exact h1j
    have hs1 : IsSafeVertex c₂ (flipRow hf 1, vB.2) :=
      isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 1) (r₂ := 0)
        (by rw [pathGraph_adj]; decide) h0_c₂ h1j_c₂
    have hs2 : IsSafeVertex c₂ (flipRow hf 2, vB.2) := isSafeVertex_of_colAt_eq_some h2_c₂
    by_cases hay : aB = y
    · subst hay
      have hnd : ∀ r : Fin 4, ¬ IsDoctor (cleanDocs c₂ docs) (r, vB.2) := fun r hd ↦
        h.not_isDoctor_of_not_inBlock (v := (r, vB.2)) hnb (isDoctor_cleanDocs_imp hd)
      exact aliceRestores_sameCol_dir_clean h hB hnb hnoSpec hA hprev_ne hs1 hs2
        (Or.inl ⟨hf, aB, h0_c₂, h2_c₂, hnd _, hnd _, fun b hb ↦ by rw [h1_c₂] at hb; cases hb⟩)
        (fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hf, aB, h0_c₂, h2_c₂, h1_c₂, h3_c₂, hnd _, hnd _⟩)))))
    · have hdel' : IsDeltaBorder c₂ vB.2 isRight :=
        ⟨!hf, y, aB, Ne.symm hay, by rwa [flipRow_not_3], by rwa [flipRow_not_2],
          by rwa [flipRow_not_1], by rwa [flipRow_not_2]⟩
      exact aliceRestores_sameCol_dir_clean h hB hnb hnoSpec hA hprev_ne hs1 hs2
        (Or.inr (Or.inr (Or.inr (Or.inl hdel'))))
        (fun hr ↦ by subst hr; exact Or.inr (Or.inr (Or.inl hdel')))
  · -- Non-empty `vB.2 + d`: merge by coloring `(r1, vB.2)`
    have h1_none : Function.update c vB (some aB) (flipRow hf 1, vB.2) = none :=
      update_eq_none_of_row_ne_empty hB_emp (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))
    have h0_none : Function.update c vB (some aB) (flipRow hf 0, vB.2) = none :=
      update_eq_none_of_row_ne_empty hB_emp (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h1_none
      ⟨(flipRow hf 0, vB.2), boxProd_adj_left.mpr (adj_flipRow_01 hf).symm, h0_none⟩
    have h2_c₂ : colAt (Function.update (Function.update c vB (some aB))
        (flipRow hf 1, vB.2) (some aA)) (flipRow hf 2) vB.2 = some aB := by
      rw [← hvB]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hvB.symm.trans (Prod.mk.inj q).1)) aB aA
    exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_emp
      (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
      (isSafeVertex_of_colAt_eq_some h2_c₂)

private lemma step_case3_delta_r3_ne {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hdel : IsDeltaBorder c j isRight)
    {hf : Bool} {x y : Fin 4}
    (h3j : colAt c (flipRow hf 3) j = some x) (h2j : colAt c (flipRow hf 2) j = none)
    (h1j : colAt c (flipRow hf 1) j = some y)
    (h2prev : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some x)
    (hvB : vB.1 = flipRow hf 3) (hay : aB ≠ y) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := delta_adj_facts hnb hstep h1j
  have haB_ne_x : aB ≠ x := ne_of_legal_horiz_step hB hvB hstep h3j
  by_cases h2p : colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) = some y
  · -- Case 3δ5b: Alice colors `(r2, j)` with `aB`
    have hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight) :=
      not_colEmpty_of_colAt_eq_some h2p
    have hj_ne_B : j ≠ vB.2 := fun q ↦ by
      have h1 : (j : ℤ) = (vB.2 : ℤ) := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 2, j) aB := by
      refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_update_of_col_ne _ (by omega)]; exact h2j
      · rw [colAt_update_of_col_ne _ (by omega), h1j]; simp [hay.symm]
      · rw [colAt_update_of_col_ne _ (by omega), h3j]; simp [haB_ne_x.symm]
      · rw [colAt_update_of_col_ne _ (by omega), h2prev]; simp [haB_ne_x.symm]
      · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide)), hstep]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, j) (some aB)
    have h3B : colAt c₂ (flipRow hf 3) vB.2 = some aB := by
      rw [← hvB]; exact colAt_two_self_B c (fun q ↦ hj_ne_B (Prod.mk.inj q).2.symm) aB aB
    have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
      (not_colEmpty_of_two_moves hB hA hnext_ne) (not_colEmpty_of_two_moves hB hA hprev_ne)
    have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step isRight
      (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h3B)
      (not_colEmpty_of_two_moves hB hA (not_colEmpty_of_colAt_eq_some h2prev))
    have hsafe_2B : IsSafeVertex c₂ (flipRow hf 2, vB.2) :=
      isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 2) (r₂ := 3)
        (by rw [pathGraph_adj]; decide) h3B
        (by rw [hj_eq]; exact colAt_two_self_A c vB (flipRow hf 2, j) aB aB)
    have hj_bd := isBorderInDir_of_delta hB_emp hnb hstep hdel
    have hsafe_j : ∀ r : Fin 4, IsSafeVertex c₂ (r, j) := fun r ↦
      ((observation_border_safe_or_sound (docs := fun _ ↦ none)
        (Or.inr (Or.inr (Or.inr (Or.inl hdel)))) r).resolve_right (by simp)).mono
        ((h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA)
        (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
    have hB_nd : ∀ r : Fin 4, ¬ IsDoctor (cleanDocs c₂ docs) (r, vB.2) := fun r hd ↦
      h.not_isDoctor_of_not_inBlock (v := (r, vB.2)) hnb (isDoctor_cleanDocs_imp hd)
    refine aliceRestores_case3_add1 h hB hnb hnoSpec hA
      (Or.inr ⟨isRight, hstep, Or.inr (Or.inr hdel)⟩)
      (Or.inl (h.not_isDoctor_of_delta hj_bd hdel _))
      (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 1, vB.2)) hnb)
      (Or.inl (not_colEmpty_of_colAt_eq_some h3B))
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)
      (boxProd_adj_left.mpr (adj_flipRow_12 hf))
      (boxProd_adj_left.mpr (adj_flipRow_01 hf).symm)
      ((colAt_fin c₂ _ _).symm.trans (by
        rw [colAt_two_of_ne c
          (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
          (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]
        exact hB_emp _))
      ((colAt_fin c₂ _ _).symm.trans (by
        rw [colAt_two_of_ne c
          (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
          (fun q ↦ by have := (Prod.mk.inj q).2; dsimp at this; omega)]
        exact hB_emp _))
      hsafe_2B (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
      (hB_nd _) (hB_nd _)
      ⟨Or.inr rfl, Or.inl hB_emp⟩ ⟨Or.inr rfl, Or.inl hB_emp⟩
      ?_ (fun r ↦ Or.inl (hsafe_j r))
      (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
      (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
      (fun hr ↦ False.elim (hnb_j.not_isRightBorder hr))
      (fun hl ↦ False.elim (hnb_j.not_isLeftBorder hl))
    intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
    · exact Or.inr rfl
    · exact Or.inl hsafe_2B
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
  · -- Case 3δ5a: Alice colors `(r2, vB.2)` with `y`
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 2, vB.2) y := by
      refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update]; simp [hvB, hay]
      · rw [colAt_update_of_col_ne _ (by omega), hj_eq]; simp [h2j]
      · rw [colAt_update_of_col_ne _ (by omega)]; exact h2p
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, vB.2) (some y)
    have h1j_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir isRight) = some y := by
      rw [colAt_two_of_col_ne c (by omega) (by omega), hj_eq]; exact h1j
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have hbeta : IsBetaBorder c₂ vB.2 isRight :=
      ⟨hf, y, colAt_two_self_A c vB (flipRow hf 2, vB.2) aB y, h1_c₂, Or.inl h1j_c₂⟩
    exact aliceRestores_sameCol_dir_clean h hB hnb hnoSpec hA hprev_ne
      (isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 1) (r₂ := 2)
        (by rw [pathGraph_adj]; decide) (colAt_two_self_A c vB (flipRow hf 2, vB.2) aB y) h1j_c₂)
      (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
      (Or.inr (Or.inl hbeta)) (fun hr ↦ by subst hr; exact Or.inl hbeta)

private lemma step_case3_delta_r3_eq {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {y : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB y)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hdel : IsDeltaBorder c j isRight)
    {hf : Bool} {x : Fin 4}
    (h3j : colAt c (flipRow hf 3) j = some x) (h2j : colAt c (flipRow hf 2) j = none)
    (h1j : colAt c (flipRow hf 1) j = some y)
    (h2prev : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some x)
    (hvB : vB.1 = flipRow hf 3) :
    AliceRestores (Function.update c vB (some y)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hprev_ne⟩ := delta_adj_facts hnb hstep h1j
  by_cases h0p : colAt c (flipRow hf 0) ((vB.2 : ℤ) + stepDir isRight) = some y
  · -- Merge branches (and 3δ5d contradiction)
    have hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight) :=
      not_colEmpty_of_colAt_eq_some h0p
    cases h1p : colAt c (flipRow hf 1) ((vB.2 : ℤ) + stepDir isRight) with
    | some col1 =>
      have hcol1_ne_y : col1 ≠ y := fun h' ↦
        colAt_adj_vert_ne h.proper (adj_flipRow_01 hf) h0p (h' ▸ h1p)
      have h2p_ne : colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) ≠ some col1 := fun h' ↦
        colAt_adj_vert_ne h.proper (adj_flipRow_12 hf) h1p h'
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some y)) (flipRow hf 2, vB.2) col1 := by
        refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
        · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
          exact hB_emp _
        · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_of_colEmpty hB_emp _ _
        · rw [colAt_update]; simp [hvB, hcol1_ne_y.symm]
        · rw [colAt_update_of_col_ne _ (by omega), hj_eq]; simp [h2j]
        · rw [colAt_update_of_col_ne _ (by omega)]; exact h2p_ne
      exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
        (isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 1) (r₂ := 2)
          (by rw [pathGraph_adj]; decide) (colAt_two_self_A c vB (flipRow hf 2, vB.2) y col1)
          (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1p))
        (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
    | none =>
      cases h2p : colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) with
      | some col2 =>
        by_cases hc2y : col2 = y
        · subst hc2y
          have h1_none : Function.update c vB (some col2) (flipRow hf 1, vB.2) = none :=
            update_eq_none_of_row_ne_empty hB_emp
              (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))
          have h0_none : Function.update c vB (some col2) (flipRow hf 0, vB.2) = none :=
            update_eq_none_of_row_ne_empty hB_emp
              (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))
          obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h1_none
            ⟨(flipRow hf 0, vB.2), boxProd_adj_left.mpr (adj_flipRow_01 hf).symm, h0_none⟩
          have h3_c₂ : colAt (Function.update (Function.update c vB (some col2))
              (flipRow hf 1, vB.2) (some aA)) (flipRow hf 3) vB.2 = some col2 := by
            rw [← hvB]; exact colAt_two_self_B c
              (fun q ↦ flipRow_ne_of_ne hf (by decide) (hvB.symm.trans (Prod.mk.inj q).1)) col2 aA
          exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
            (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
            (isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 2) (r₂ := 3)
              (by rw [pathGraph_adj]; decide) h3_c₂
              (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2p))
        · have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some y)) (flipRow hf 1, vB.2) col2 := by
            refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
            · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
              exact hB_emp _
            · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
              exact colAt_ne_some_of_colEmpty hB_emp _ _
            · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
              exact colAt_ne_some_of_colEmpty hB_emp _ _
            · rw [colAt_update_of_col_ne _ (by omega), hj_eq, h1j]; simp [Ne.symm hc2y]
            · rw [colAt_update_of_col_ne _ (by omega)]; simp [h1p]
          exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
            (isSafeVertex_of_isSome (by rw [Function.update_self]; rfl))
            (isSafeVertex_of_flip_corner_pos (isRight := isRight) (r₁ := 2) (r₂ := 1)
              (by rw [pathGraph_adj]; decide) (colAt_two_self_A c vB (flipRow hf 1, vB.2) y col2)
              (by rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2p))
      | none =>
        -- Case 3δ5d: impossible since `j2 = vB.2 + d` must be a `γ`-border with `(r3, j2) = y`
        exfalso
        have hbp := colAt_eq_some_imp_bounds h0p
        let j2 : Fin n := ⟨((vB.2 : ℤ) + stepDir isRight).toNat, by omega⟩
        have hj2v : (j2 : ℤ) = (vB.2 : ℤ) + stepDir isRight := Int.toNat_of_nonneg hbp.1
        rw [← hj2v] at h0p h1p h2p
        have hstep2 : (j2 : ℤ) + stepDir (!isRight) = (vB.2 : ℤ) := by
          cases isRight <;>
            simp only [Bool.not_false, Bool.not_true, stepDir_true, stepDir_false] at hj2v ⊢ <;>
            omega
        have hbc := h.hasValidBorderConfig_of_adj_empty
          (not_colEmpty_of_colAt_eq_some h0p) hB_emp hnb hstep2
        have h3_j2 : colAt c (flipRow hf 3) j2 = some y := by
          rcases hbc with ⟨hf', a', ha0, ha2, _, _, _⟩ | ⟨hf', a', ha2, _, _⟩ |
            ⟨_, hf', a', ha0, ha3, _, _, _, _, _, _⟩ | ⟨hf', a', b', _, _, _, ha1, _⟩ |
            ⟨hf', a', b', e', _, _, _, _, _, _, ha1, _, _⟩
          · cases h1 : hf' <;> cases h2 : hf <;>
              simp only [h1, h2, flipRow_false, flipRow_true_0, flipRow_true_1,
                flipRow_true_2] at ha0 ha2 h1p h2p
            · rw [h2p] at ha2; cases ha2
            · rw [h1p] at ha2; cases ha2
            · rw [h1p] at ha2; cases ha2
            · rw [h2p] at ha2; cases ha2
          · cases h1 : hf' <;> cases h2 : hf <;>
              simp only [h1, h2, flipRow_false, flipRow_true_1, flipRow_true_2] at ha2 h1p h2p
            · rw [h2p] at ha2; cases ha2
            · rw [h1p] at ha2; cases ha2
            · rw [h1p] at ha2; cases ha2
            · rw [h2p] at ha2; cases ha2
          · cases h1 : hf' <;> cases h2 : hf <;>
              simp only [h1, h2, flipRow_false, flipRow_true_0, flipRow_true_3] at ha0 ha3 h0p ⊢
            · rw [h0p] at ha0; cases ha0; exact ha3
            · rw [h0p] at ha3; cases ha3; exact ha0
            · rw [h0p] at ha3; cases ha3; exact ha0
            · rw [h0p] at ha0; cases ha0; exact ha3
          · cases h1 : hf' <;> cases h2 : hf <;>
              simp only [h1, h2, flipRow_false, flipRow_true_1, flipRow_true_2] at ha1 h1p h2p
            · rw [h1p] at ha1; cases ha1
            · rw [h2p] at ha1; cases ha1
            · rw [h2p] at ha1; cases ha1
            · rw [h1p] at ha1; cases ha1
          · cases h1 : hf' <;> cases h2 : hf <;>
              simp only [h1, h2, flipRow_false, flipRow_true_1, flipRow_true_2] at ha1 h1p h2p
            · rw [h1p] at ha1; cases ha1
            · rw [h2p] at ha1; cases ha1
            · rw [h2p] at ha1; cases ha1
            · rw [h1p] at ha1; cases ha1
        exact ne_of_legal_horiz_step hB hvB hstep2 h3_j2 rfl
  · -- Case 3δ5c: Alice colors `(r0, vB.2)` with `y`, assigning doctors `(r2, j)` and `(r1, vB.2)`
    have h0j_ne : colAt c (flipRow hf 0) j ≠ some y := fun h' ↦
      colAt_adj_vert_ne h.proper (adj_flipRow_01 hf) h' h1j
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some y)) (flipRow hf 0, vB.2) y := by
      refine isLegalColorMove_flip0 hf isRight ?_ ?_ ?_ ?_
      · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact hB_emp _
      · rw [colAt_update_of_row_ne _ (by rw [hvB]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_of_colEmpty hB_emp _ _
      · rw [colAt_update_of_col_ne _ (by omega), hj_eq]; exact h0j_ne
      · rw [colAt_update_of_col_ne _ (by omega)]; exact h0p
    let c₂ := Function.update (Function.update c vB (some y)) (flipRow hf 0, vB.2) (some y)
    let docs₀ := cleanDocs c₂ docs
    let docs₁ := assignDoctorIfUnsafe c₂ docs₀ (flipRow hf 2, vB.2)
      (flipRow hf 2, j) (flipRow hf 1, vB.2)
    have h0_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some y :=
      colAt_two_self_A c vB (flipRow hf 0, vB.2) y y
    have h3_c₂ : colAt c₂ (flipRow hf 3) vB.2 = some y := by
      rw [← hvB]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (hvB.symm.trans (Prod.mk.inj q).1)) y y
    have h1_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h2_c₂ : colAt c₂ (flipRow hf 2) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hvB))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h1j_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir isRight) = some y := by
      rw [colAt_two_of_col_ne c (by omega) (by omega), hj_eq]; exact h1j
    have h2j_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = none := by
      rw [colAt_two_of_col_ne c (by omega) (by omega), hj_eq]; exact h2j
    have hs1 : IsSafeVertex c₂ (flipRow hf 1, vB.2) :=
      isSafeVertex_of_flip_corner_neg (isRight := isRight) (r₁ := 1) (r₂ := 0)
        (by rw [pathGraph_adj]; decide) h0_c₂ h1j_c₂
    have hsafe_2j : IsSafeVertex c₂ (flipRow hf 2, j) :=
      (isSafeVertex_of_delta_r2 h3j h2prev).mono
        ((h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA)
        (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
    have hj_bd := isBorderInDir_of_delta hB_emp hnb hstep hdel
    have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step isRight
      (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h0_c₂)
      (not_colEmpty_of_two_moves hB hA (not_colEmpty_of_colAt_eq_some h2prev))
    have hopp := not_opp_border_of_prev_ne (not_colEmpty_of_two_moves hB hA hprev_ne)
    have hgam_of_emp : 0 < vB.2.val → vB.2.val + 1 < n →
        ColEmpty c₂ ((vB.2 : ℤ) + stepDir isRight) →
        IsGammaBorder c₂ docs₁ vB.2 isRight := fun hv0 hvn hemp ↦ by
      have hlr : colAt c₂ (flipRow (!hf) 1) ((vB.2 : ℤ) - 1) = none ∧
          colAt c₂ (flipRow (!hf) 1) ((vB.2 : ℤ) + 1) = none := by
        rw [flipRow_not_1]
        cases isRight
        · simp only [stepDir_false, ← sub_eq_add_neg, sub_neg_eq_add] at h2j_c₂ hemp
          exact ⟨hemp _, h2j_c₂⟩
        · simp only [stepDir_true] at h2j_c₂ hemp
          exact ⟨h2j_c₂, hemp _⟩
      have hns : ¬ IsSafeVertex c₂ (flipRow (!hf) 1, vB.2) :=
        not_isSafeVertex_flip1_of_three_none hv0 hvn (by rwa [flipRow_not_1])
          (Or.inl ⟨by rw [flipRow_not_2]; exact h1_c₂, hlr.1, hlr.2⟩)
      have hdoc := assignDoctorIfUnsafe_eq_some_of_not_safe (docs := docs₀)
        (d₁ := (flipRow hf 2, j)) (d₂ := (flipRow hf 1, vB.2)) (by rwa [flipRow_not_1] at hns)
      have hb_prev : 0 ≤ (vB.2 : ℤ) - stepDir isRight ∧ (vB.2 : ℤ) - stepDir isRight < n :=
        ⟨by omega, by omega⟩
      have hj_fin : (⟨((vB.2 : ℤ) - stepDir isRight).toNat, by omega⟩ : Fin n) = j :=
        Fin.ext (by dsimp; omega)
      refine ⟨hb_prev, !hf, y, by rwa [flipRow_not_0], by rwa [flipRow_not_3],
        by rwa [flipRow_not_1], by rwa [flipRow_not_2], by rwa [flipRow_not_2],
        by rwa [flipRow_not_1], ?_, ?_⟩
      · rw [flipRow_not_1, hj_fin]; exact hsafe_2j
      · rw [flipRow_not_1, flipRow_not_2, hj_fin]; exact Or.inl hdoc
    have hnew : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) ∨ (r, vB.2) = (flipRow hf 2, vB.2) := by
      intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
      · exact Or.inl hs1
      · exact Or.inr rfl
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
      (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 0, vB.2)) hnb))
      (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 2, vB.2)) hnb)
      (Or.inl (not_colEmpty_of_colAt_eq_some h0_c₂))
      (fun q ↦ by have := congrArg (fun k : Fin n ↦ (k : ℤ)) (Prod.mk.inj q).2; omega)
      (grid_adj_horiz_step (flipRow hf 2) hstep).symm
      (boxProd_adj_left.mpr (adj_flipRow_12 hf).symm)
      ((colAt_fin c₂ _ _).symm.trans (by rw [← hj_eq]; exact h2j_c₂))
      ((colAt_fin c₂ _ _).symm.trans h1_c₂)
      hsafe_2j hs1
      (fun hd ↦ h.not_isDoctor_of_delta hj_bd hdel _ (isDoctor_cleanDocs_imp hd))
      (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 1, vB.2)) hnb
        (isDoctor_cleanDocs_imp hd))
      ⟨Or.inl hnb_j, Or.inr (Or.inl ⟨isRight, hstep, Or.inr (Or.inr hdel)⟩)⟩
      ⟨Or.inr rfl, Or.inl hB_emp⟩ hnew hnew hR hL hR hL

/-- **Case $3\delta$** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in the empty
column adjacent to a border `j` in Configuration $\delta$; covers all subcases
$3\delta 1a$–$3\delta 5d$. -/
theorem step_case3_delta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hdel : IsDeltaBorder c j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  have ⟨hf, x, y, hxy, h3j, h2j, h1j, h2prev⟩ := hdel
  rcases flipRow_cases hf vB.1 with hrow_eq | hrow_eq | hrow_eq | hrow_eq
  · exact step_case3_delta_r0 h hB hnb hnoSpec hstep hxy h3j h2j h1j hrow_eq
  · exact step_case3_delta_r1 h hB hnb hnoSpec hstep hdel h3j h2j h1j h2prev hrow_eq
  · exact step_case3_delta_r2 h hB hnb hnoSpec hstep h1j hrow_eq
  · by_cases hay : aB = y
    · subst hay; exact step_case3_delta_r3_eq h hB hnb hnoSpec hstep hdel h3j h2j h1j h2prev hrow_eq
    · exact step_case3_delta_r3_ne h hB hnb hnoSpec hstep hdel h3j h2j h1j h2prev hrow_eq hay

end Case3Delta

end Papers.arxiv_2412_17668
