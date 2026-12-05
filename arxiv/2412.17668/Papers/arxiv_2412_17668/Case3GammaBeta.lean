module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Caroline Brosse, Nicolas Martins, Nicolas Nisse, Rudini Sampaio,
"The Graph Coloring Game on $4\times n$-Grids", arXiv:2412.17668 (v1),
https://arxiv.org/abs/2412.17668v1. Original paper copyright (c) 2024 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2412_17668.Case3Delta
import Mathlib.Tactic.FinCases

/-!
# Case 3 Merging Moves: Configurations $\gamma$ and $\beta$

Formalization of Case $3\gamma$ (subcases $3\gamma 1$–$3\gamma 3$) and Case $3\beta$ (subcases
$3\beta 1$–$3\beta 6$) of Alice's winning $4$-coloring strategy on $P_4 \square P_n$
(`arXiv:2412.17668v1`, Section 3), together with the shared middle-row merging helper
`aliceRestores_merge_mid_row`.

## Main declarations

- `aliceRestores_merge_mid_row`: handles Bob playing a middle vertex (`r1` or `r2`) in an empty
  column separating two nonempty columns
- `step_case3_gamma`: Case $3\gamma$ (empty column separating a $\gamma$-border and another block)
- `step_case3_beta`: Case $3\beta$ (empty column separating a $\beta$-border and an $\alpha$- or
  $\beta$-border)

## Source correspondence

Corresponds to Cases $3\gamma$ (Figure `fig-case7c`, subcases $3\gamma 1$–$3\gamma 3$) and
$3\beta$ (Figure `fig-case7b`, subcases $3\beta 1$–$3\beta 6$) in `arXiv:2412.17668v1`,
Section 3 (`Graph coloring game in P_4 \times P_n`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_17668

open SimpleGraph

/-! ### 1. Local and Shared Merging Helpers -/

section Helpers

private lemma flipRow_cases_gb (hf : Bool) (r : Fin 4) :
    r = flipRow hf 0 ∨ r = flipRow hf 1 ∨ r = flipRow hf 2 ∨ r = flipRow hf 3 := by
  have h := (flipRow_flipRow hf r).symm
  generalize flipRow hf r = k at h
  fin_cases k
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

private lemma colAt_ne_some_empty_gb {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {k : ℤ}
    (h : ColEmpty c k) (r a : Fin 4) : colAt c r k ≠ some a := by
  rw [h r]; simp

private lemma isSafe_of_colAt_gb {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {r : Fin 4} {k : Fin n} {a : Fin 4} (h : colAt c r k = some a) :
    IsSafeVertex c (r, k) :=
  isSafeVertex_of_isSome (by rw [← colAt_fin c, h]; rfl)

private lemma update_eq_none_of_row_ne_gb {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {aB r : Fin 4}
    (hB_emp : ColEmpty c vB.2) (hr : r ≠ vB.1) :
    Function.update c vB (some aB) (r, vB.2) = none := by
  rw [Function.update_of_ne (fun q ↦ hr (Prod.mk.inj q).1), ← colAt_fin c, hB_emp]

private lemma adj_facts_gb {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {vB : Fin 4 × Fin n} {j : Fin n} {isRight : Bool} {r col : Fin 4}
    (hnb : ¬ InBlock c vB.2) (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hrj : colAt c r j = some col) :
    stepDir isRight ≠ 0 ∧ ColEmpty c vB.2 ∧ (vB.2 : ℤ) - stepDir isRight = (j : ℤ) ∧
      j ≠ vB.2 ∧ ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight) := by
  have hd_ne : stepDir isRight ≠ 0 := stepDir_ne_zero isRight
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hj_eq : (vB.2 : ℤ) - stepDir isRight = (j : ℤ) := by omega
  have hj_ne_B : j ≠ vB.2 := fun q ↦ by
    have := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
  exact ⟨hd_ne, hB_emp, hj_eq, hj_ne_B, hj_eq ▸ not_colEmpty_of_colAt_eq_some hrj⟩

/-- When Bob colors either middle vertex (`flipRow hf 1` or `flipRow hf 2`) in an empty column
`vB.2` separating two nonempty columns, Alice colors the other middle vertex with any available
color, merging the two blocks with all vertices in `vB.2` safe. -/
lemma aliceRestores_merge_mid_row {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4} (hf isRight : Bool)
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    (hprev : ¬ ColEmpty c ((vB.2 : ℤ) - stepDir isRight))
    (hnext : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (hmid : vB.1 = flipRow hf 1 ∨ vB.1 = flipRow hf 2) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  rcases hmid with h1 | h2
  · have h2_none : Function.update c vB (some aB) (flipRow hf 2, vB.2) = none :=
      update_eq_none_of_row_ne_gb hB_emp (by rw [h1]; exact flipRow_ne_of_ne hf (by decide))
    have h3_none : Function.update c vB (some aB) (flipRow hf 3, vB.2) = none :=
      update_eq_none_of_row_ne_gb hB_emp (by rw [h1]; exact flipRow_ne_of_ne hf (by decide))
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h2_none
      ⟨(flipRow hf 3, vB.2), boxProd_adj_left.mpr (adj_flipRow_23 hf), h3_none⟩
    have h1_c₂ : colAt (Function.update (Function.update c vB (some aB))
        (flipRow hf 2, vB.2) (some aA)) (flipRow hf 1) vB.2 = some aB := by
      rw [← h1]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (h1.symm.trans (Prod.mk.inj q).1)) aB aA
    exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev hnext
      (isSafe_of_colAt_gb h1_c₂)
      (isSafe_of_colAt_gb (colAt_two_self_A c vB (flipRow hf 2, vB.2) aB aA))
  · have h1_none : Function.update c vB (some aB) (flipRow hf 1, vB.2) = none :=
      update_eq_none_of_row_ne_gb hB_emp (by rw [h2]; exact flipRow_ne_of_ne hf (by decide))
    have h0_none : Function.update c vB (some aB) (flipRow hf 0, vB.2) = none :=
      update_eq_none_of_row_ne_gb hB_emp (by rw [h2]; exact flipRow_ne_of_ne hf (by decide))
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h1_none
      ⟨(flipRow hf 0, vB.2), boxProd_adj_left.mpr (adj_flipRow_01 hf).symm, h0_none⟩
    have h2_c₂ : colAt (Function.update (Function.update c vB (some aB))
        (flipRow hf 1, vB.2) (some aA)) (flipRow hf 2) vB.2 = some aB := by
      rw [← h2]; exact colAt_two_self_B c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (h2.symm.trans (Prod.mk.inj q).1)) aB aA
    exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev hnext
      (isSafe_of_colAt_gb (colAt_two_self_A c vB (flipRow hf 1, vB.2) aB aA))
      (isSafe_of_colAt_gb h2_c₂)

end Helpers

/-! ### 2. Case $3\gamma$ (Separating a $\gamma$-Border from Another Block) -/

section Case3Gamma

/-- Shared restoration for Cases $3\gamma 1$ and $3\gamma 3$: Bob plays an outer row (`r0` or
`r3`) with `aB ≠ a`, Alice colors `(r1, j)` with `aB` (freeing doctor `(r2, j)` of `(r1, j)`),
making `(r1, vB.2)` safe and `(r2, vB.2)` sound with doctors `(r2, j)` and `(rD, vB.2)`. -/
private lemma aliceRestores_gamma_r1j {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)}
    {docs : DoctorMap n} {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (hgam : IsGammaBorder c docs j isRight)
    (hb : 0 ≤ (j : ℤ) - stepDir isRight ∧ (j : ℤ) - stepDir isRight < n)
    {hf : Bool} {a : Fin 4}
    (h0j : colAt c (flipRow hf 0) j = some a) (h3j : colAt c (flipRow hf 3) j = some a)
    (h1j : colAt c (flipRow hf 1) j = none) (h2j : colAt c (flipRow hf 2) j = none)
    (hm2 : colAt c (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a)
    (hm1 : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) = none)
    (hdoc :
      let jPrev : Fin n := ⟨((j : ℤ) - stepDir isRight).toNat, by omega⟩
      docs (flipRow hf 1, j) = some ((flipRow hf 1, jPrev), (flipRow hf 2, j)) ∨
        docs (flipRow hf 1, j) = some ((flipRow hf 2, j), (flipRow hf 1, jPrev)))
    (haB_ne : aB ≠ a) (hvB_ne1 : vB.1 ≠ flipRow hf 1)
    {rD : Fin 4} (hrD_adj : (pathGraph 4).Adj (flipRow hf 2) rD) (hrD_ne_vB : rD ≠ vB.1)
    (hsafe_1B : IsSafeVertex
      (Function.update (Function.update c vB (some aB)) (flipRow hf 1, j) (some aB))
      (flipRow hf 1, vB.2))
    (hsafe_rD : IsSafeVertex
      (Function.update (Function.update c vB (some aB)) (flipRow hf 1, j) (some aB))
      (rD, vB.2)) :
    AliceRestores (Function.update c vB (some aB)) := by
  have hd_ne : stepDir isRight ≠ 0 := stepDir_ne_zero isRight
  have hB_emp : ColEmpty c vB.2 := by by_contra hne; exact hnb (Or.inl hne)
  have hj_ne_B : j ≠ vB.2 := fun q ↦ by
    have := congrArg (fun k : Fin n ↦ (k : ℤ)) q; omega
  have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
      (Function.update c vB (some aB)) (flipRow hf 1, j) aB := by
    refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
    · rw [colAt_update_of_col_ne _ (by omega)]; exact h1j
    · rw [colAt_update_of_col_ne _ (by omega), h0j]; simp [haB_ne.symm]
    · rw [colAt_update_of_col_ne _ (by omega), h2j]; simp
    · rw [colAt_update_of_col_ne _ (by omega), hm1]; simp
    · rw [hstep, colAt_update_of_row_ne _ hvB_ne1.symm]; exact colAt_ne_some_empty_gb hB_emp _ _
  let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, j) (some aB)
  have h1j_c₂ : colAt c₂ (flipRow hf 1) j = some aB :=
    colAt_two_self_A c vB (flipRow hf 1, j) aB aB
  have h2j_c₂ : colAt c₂ (flipRow hf 2) j = none := by
    rw [colAt_two_of_ne c
      (fun q ↦ hj_ne_B (Fin.ext (by have := (Prod.mk.inj q).2; omega)))
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h2j
  have h3j_c₂ : colAt c₂ (flipRow hf 3) j = some a := by
    rw [colAt_two_of_ne c
      (fun q ↦ hj_ne_B (Fin.ext (by have := (Prod.mk.inj q).2; omega)))
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h3j
  have hm2_c₂ : colAt c₂ (flipRow hf 2) ((j : ℤ) - stepDir isRight) = some a := by
    rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact hm2
  have hrD_c₂ : colAt c₂ rD vB.2 = none := by
    rw [colAt_two_of_ne c (fun q ↦ hrD_ne_vB (Prod.mk.inj q).1)
      (fun q ↦ hj_ne_B.symm (Fin.ext (by have := (Prod.mk.inj q).2; dsimp at this; omega)))]
    exact hB_emp _
  have hsafe_2j : IsSafeVertex c₂ (flipRow hf 2, j) :=
    isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 3) (isRight := isRight)
      (by rw [pathGraph_adj]; decide) h3j_c₂ hm2_c₂
  have hnd_1j_old : ¬ IsDoctor docs (flipRow hf 1, j) := by
    rintro ⟨p, x₁, x₂, hp, hx⟩
    have hsafe : IsSafeVertex c (flipRow hf 1, j) :=
      hx.elim (· ▸ (h.validDocs.1 p x₁ x₂ hp).2.2.2.2.2.2.1)
        (· ▸ (h.validDocs.1 p x₁ x₂ hp).2.2.2.2.2.2.2)
    rcases hdoc with hd | hd <;> exact (h.validDocs.1 _ _ _ hd).1 hsafe
  have hnd_2j_clean : ¬ IsDoctor (cleanDocs c₂ docs) (flipRow hf 2, j) := by
    rcases hdoc with hd | hd
    · exact (h.validDocs.not_isDoctor_cleanDocs_of_safe_patient hd
        (isSafe_of_colAt_gb h1j_c₂)).2
    · exact (h.validDocs.not_isDoctor_cleanDocs_of_safe_patient hd
        (isSafe_of_colAt_gb h1j_c₂)).1
  have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
    (not_colEmpty_of_two_moves hB hA hnext_ne)
    (not_colEmpty_of_two_moves hB hA
      (by rw [show (vB.2 : ℤ) - stepDir isRight = (j : ℤ) by omega]
          exact not_colEmpty_of_colAt_eq_some h0j))
  have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step isRight
    (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some (colAt_two_self_B c
      (fun q ↦ hj_ne_B.symm (Prod.mk.inj q).2) aB aB))
    (not_colEmpty_of_two_moves hB hA (not_colEmpty_of_colAt_eq_some hm2))
  have hnew_B : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) ∨ (r, vB.2) = (flipRow hf 2, vB.2) := by
    intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
    · exact Or.inl hsafe_1B
    · exact Or.inr rfl
    · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
  have hnew_j : ∀ r : Fin 4, IsSafeVertex c₂ (r, j) ∨ (r, j) = (flipRow hf 2, vB.2) := fun r ↦
    Or.inl (isSafe_col_of_flip_mid hf j (isSafe_of_colAt_gb h1j_c₂) hsafe_2j r)
  exact aliceRestores_case3_add1 h hB hnb hnoSpec hA
    (Or.inr ⟨isRight, hstep, Or.inr (Or.inl hgam)⟩) (Or.inl hnd_1j_old)
    (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 2, vB.2)) hnb)
    (Or.inl (not_colEmpty_of_colAt_eq_some (colAt_two_self_B c
      (fun q ↦ hj_ne_B.symm (Prod.mk.inj q).2) aB aB)))
    (fun q ↦ hj_ne_B (Prod.mk.inj q).2)
    (grid_adj_horiz_step (flipRow hf 2) hstep).symm
    (boxProd_adj_left.mpr hrD_adj)
    ((colAt_fin c₂ _ _).symm.trans h2j_c₂)
    ((colAt_fin c₂ _ _).symm.trans hrD_c₂)
    hsafe_2j hsafe_rD hnd_2j_clean
    (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (rD, vB.2)) hnb (isDoctor_cleanDocs_imp hd))
    ⟨Or.inl hnb_j, Or.inr (Or.inl ⟨isRight, hstep, Or.inr (Or.inl hgam)⟩)⟩
    ⟨Or.inr rfl, Or.inl hB_emp⟩
    hnew_B hnew_j
    (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
    (fun hr ↦ False.elim (hnb_j.not_isRightBorder hr))
    (fun hl ↦ False.elim (hnb_j.not_isLeftBorder hl))

/-- **Case $3\gamma$** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in an empty
column separating a $\gamma$-border `j` and another nonempty column (covers middle-row responses
and subcases $3\gamma 1$–$3\gamma 3$). -/
theorem step_case3_gamma {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (hgam : IsGammaBorder c docs j isRight) :
    AliceRestores (Function.update c vB (some aB)) := by
  have ⟨hb, hf, a, h0j, h3j, h1j, h2j, hm2, hm1, _, hdoc⟩ := hgam
  obtain ⟨hd_ne, hB_emp, hj_eq, hj_ne_B, hprev_ne⟩ := adj_facts_gb hnb hstep h0j
  rcases flipRow_cases_gb hf vB.1 with hrow | hrow | hrow | hrow
  · -- Case 3γ1: Bob colors `(r0, vB.2)` with `aB ≠ a`; Alice colors `(r1, j)` with `aB`
    have haB_ne : aB ≠ a := ne_of_legal_horiz_step hB hrow hstep h0j
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, j) (some aB)
    have h0B_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some aB := by
      rw [← hrow]; exact colAt_two_self_B c (fun q ↦ hj_ne_B.symm (Prod.mk.inj q).2) aB aB
    have h1j_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir isRight) = some aB := by
      rw [hj_eq]; exact colAt_two_self_A c vB (flipRow hf 1, j) aB aB
    exact aliceRestores_gamma_r1j h hB hnb hnoSpec hstep hnext_ne hgam hb h0j h3j h1j h2j hm2 hm1
      hdoc haB_ne (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide)) (adj_flipRow_23 hf)
      (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))
      (isSafeVertex_of_flip_corner_neg (r₁ := 1) (r₂ := 0) (isRight := isRight)
        (by rw [pathGraph_adj]; decide) h0B_c₂ h1j_c₂)
      (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
  · exact aliceRestores_merge_mid_row h hf isRight hB hnb hnoSpec hprev_ne hnext_ne (Or.inl hrow)
  · exact aliceRestores_merge_mid_row h hf isRight hB hnb hnoSpec hprev_ne hnext_ne (Or.inr hrow)
  · -- Bob colors `(r3, vB.2)` with `aB ≠ a`
    have haB_ne : aB ≠ a := ne_of_legal_horiz_step hB hrow hstep h3j
    by_cases h1p : colAt c (flipRow hf 1) ((vB.2 : ℤ) + stepDir isRight) = some aB
    · -- Case 3γ3: `(r1, j + 2d) = some aB`; Alice colors `(r1, j)` with `aB`
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, j) (some aB)
      have h1j_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) - stepDir isRight) = some aB := by
        rw [hj_eq]; exact colAt_two_self_A c vB (flipRow hf 1, j) aB aB
      have h1p_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) + stepDir isRight) = some aB := by
        rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1p
      have hsafe_1B : IsSafeVertex c₂ (flipRow hf 1, vB.2) :=
        isSafeVertex_of_flip_horiz (isRight := isRight) h1j_c₂ h1p_c₂
      exact aliceRestores_gamma_r1j h hB hnb hnoSpec hstep hnext_ne hgam hb h0j h3j h1j h2j hm2 hm1
        hdoc haB_ne (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide)) (adj_flipRow_12 hf).symm
        (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide)) hsafe_1B hsafe_1B
    · -- Case 3γ2: `(r1, j + 2d) ≠ some aB`; Alice colors `(r1, vB.2)` with `aB`
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 1, vB.2) aB := by
        refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact hB_emp _
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_empty_gb hB_emp _ _
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_empty_gb hB_emp _ _
        · rw [colAt_update_of_col_ne _ (by omega), hj_eq, h1j]; simp
        · rw [colAt_update_of_col_ne _ (by omega)]; exact h1p
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, vB.2) (some aB)
      have h1B_c₂ : colAt c₂ (flipRow hf 1) vB.2 = some aB :=
        colAt_two_self_A c vB (flipRow hf 1, vB.2) aB aB
      have h3B_c₂ : colAt c₂ (flipRow hf 3) vB.2 = some aB := by
        rw [← hrow]; exact colAt_two_self_B c
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow.symm.trans (Prod.mk.inj q).1)) aB aB
      exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
        (isSafe_of_colAt_gb h1B_c₂) (isSafeVertex_of_flip_vert_two h1B_c₂ h3B_c₂)

end Case3Gamma

/-! ### 3. Case $3\beta$ (Separating a $\beta$-Border from an $\alpha$- or $\beta$-Border) -/

section Case3Beta

/-- Subcases $3\beta 2$–$3\beta 6$: Bob colors `(r0, vB.2)` separating a $\beta$-border `j` and an
$\alpha$- or $\beta$-border `j2`. -/
private lemma step_case3_beta_r0 {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j j2 : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hstep2 : (vB.2 : ℤ) + stepDir isRight = (j2 : ℤ))
    (hbeta : IsBetaBorder c j isRight) {hf : Bool} {a : Fin 4}
    (h2j : colAt c (flipRow hf 2) j = some a) (h1j : colAt c (flipRow hf 1) j = none)
    (hprev_b : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) = some a ∨
      (isRight = true ∧ j.val = 0))
    (hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight))
    (hother : IsAlphaBorder c docs j2 ∨ IsBetaBorder c j2 (!isRight))
    (hrow : vB.1 = flipRow hf 0) :
    AliceRestores (Function.update c vB (some aB)) := by
  obtain ⟨hd_ne, hB_emp, hj_eq, hj_ne_B, hprev_ne⟩ := adj_facts_gb hnb hstep h2j
  have hj_bd := isBorderInDir_of_beta hB_emp hnb hstep hbeta
  by_cases ha : aB = a
  · subst ha
    by_cases h3p : colAt c (flipRow hf 3) ((vB.2 : ℤ) + stepDir isRight) = some aB
    · cases h1p : colAt c (flipRow hf 1) ((vB.2 : ℤ) + stepDir isRight) with
      | some x =>
        by_cases hxa : x = aB
        · -- Case 3β4: `(r1, j2) = some c`; Alice colors `(r2, vB.2)` with any available color
          subst hxa
          have h2_none : Function.update c vB (some x) (flipRow hf 2, vB.2) = none :=
            update_eq_none_of_row_ne_gb hB_emp (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))
          have h1_none : Function.update c vB (some x) (flipRow hf 1, vB.2) = none :=
            update_eq_none_of_row_ne_gb hB_emp (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))
          obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h2_none
            ⟨(flipRow hf 1, vB.2), boxProd_adj_left.mpr (adj_flipRow_12 hf).symm, h1_none⟩
          let c₂ := Function.update (Function.update c vB (some x)) (flipRow hf 2, vB.2) (some aA)
          have h0B_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some x := by
            rw [← hrow]; exact colAt_two_self_B c
              (fun q ↦ flipRow_ne_of_ne hf (by decide) (hrow.symm.trans (Prod.mk.inj q).1)) x aA
          have h1p_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) + stepDir isRight) = some x := by
            rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1p
          exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
            (isSafeVertex_of_flip_corner_pos (r₁ := 1) (r₂ := 0) (isRight := isRight)
              (by rw [pathGraph_adj]; decide) h0B_c₂ h1p_c₂)
            (isSafe_of_colAt_gb (colAt_two_self_A c vB (flipRow hf 2, vB.2) x aA))
        · -- Case 3β5: `(r1, j2) = some x` with `x ≠ c`; Alice colors `(r2, vB.2)` with `x`
          have h2p_ne : colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) ≠ some x :=
            colAt_adj_vert_ne h.proper (adj_flipRow_12 hf) h1p
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some aB)) (flipRow hf 2, vB.2) x := by
            refine isLegalColorMove_flip2 hf isRight ?_ ?_ ?_ ?_ ?_
            · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
              exact hB_emp _
            · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
              exact colAt_ne_some_empty_gb hB_emp _ _
            · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
              exact colAt_ne_some_empty_gb hB_emp _ _
            · rw [colAt_update_of_col_ne _ (by omega), hj_eq, h2j]; simp [Ne.symm hxa]
            · rw [colAt_update_of_col_ne _ (by omega)]; exact h2p_ne
          let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, vB.2) (some x)
          have h2B_c₂ : colAt c₂ (flipRow hf 2) vB.2 = some x :=
            colAt_two_self_A c vB (flipRow hf 2, vB.2) aB x
          have h1p_c₂ : colAt c₂ (flipRow hf 1) ((vB.2 : ℤ) + stepDir isRight) = some x := by
            rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1p
          exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
            (isSafeVertex_of_flip_corner_pos (r₁ := 1) (r₂ := 2) (isRight := isRight)
              (by rw [pathGraph_adj]; decide) h2B_c₂ h1p_c₂)
            (isSafe_of_colAt_gb h2B_c₂)
      | none =>
        cases h2p : colAt c (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) with
        | some x =>
          -- Case 3β6: `(r1, j2) = none` and `(r2, j2) = some x`; Alice colors `(r1, vB.2)` with `x`
          have hxa : x ≠ aB := fun h' ↦
            colAt_adj_vert_ne h.proper (adj_flipRow_23 hf) (h' ▸ h2p) h3p
          have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
              (Function.update c vB (some aB)) (flipRow hf 1, vB.2) x := by
            refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
            · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
              exact hB_emp _
            · rw [colAt_update]; simp [hrow, hxa.symm]
            · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
              exact colAt_ne_some_empty_gb hB_emp _ _
            · rw [colAt_update_of_col_ne _ (by omega), hj_eq, h1j]; simp
            · rw [colAt_update_of_col_ne _ (by omega), h1p]; simp
          let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, vB.2) (some x)
          have h1B_c₂ : colAt c₂ (flipRow hf 1) vB.2 = some x :=
            colAt_two_self_A c vB (flipRow hf 1, vB.2) aB x
          have h2p_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) + stepDir isRight) = some x := by
            rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h2p
          exact aliceRestores_sameCol_merge_clean h hB hnb hnoSpec hA hprev_ne hnext_ne
            (isSafe_of_colAt_gb h1B_c₂)
            (isSafeVertex_of_flip_corner_pos (r₁ := 2) (r₂ := 1) (isRight := isRight)
              (by rw [pathGraph_adj]; decide) h1B_c₂ h2p_c₂)
        | none =>
          -- Impossible: `j2` is in `α` or `β`, so at least one middle vertex of `j2` is colored
          exfalso
          rw [hstep2] at h1p h2p
          rcases hother with ⟨hf', a', _, ha2, _, _, _⟩ | ⟨hf', a', ha2, _, _⟩ <;>
            (cases h1 : hf' <;> cases h2 : hf <;>
              simp only [h1, h2, flipRow_false, flipRow_true_1, flipRow_true_2] at ha2 h1p h2p)
          · rw [h2p] at ha2; cases ha2
          · rw [h1p] at ha2; cases ha2
          · rw [h1p] at ha2; cases ha2
          · rw [h2p] at ha2; cases ha2
          · rw [h2p] at ha2; cases ha2
          · rw [h1p] at ha2; cases ha2
          · rw [h1p] at ha2; cases ha2
          · rw [h2p] at ha2; cases ha2
    · -- Case 3β3: `(r3, j2) ≠ some c`; Alice colors `(r3, vB.2)` with `c`
      have h3j_ne : colAt c (flipRow hf 3) j ≠ some aB :=
        colAt_adj_vert_ne h.proper (adj_flipRow_23 hf) h2j
      have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
          (Function.update c vB (some aB)) (flipRow hf 3, vB.2) aB := by
        refine isLegalColorMove_flip3 hf isRight ?_ ?_ ?_ ?_
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact hB_emp _
        · rw [colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
          exact colAt_ne_some_empty_gb hB_emp _ _
        · rw [colAt_update_of_col_ne _ (by omega), hj_eq]; exact h3j_ne
        · rw [colAt_update_of_col_ne _ (by omega)]; exact h3p
      let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 3, vB.2) (some aB)
      have hc₂ := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
      have h3B_c₂ : colAt c₂ (flipRow hf 3) vB.2 = some aB :=
        colAt_two_self_A c vB (flipRow hf 3, vB.2) aB aB
      have h2B_c₂ : colAt c₂ (flipRow hf 2) vB.2 = none := by
        rw [colAt_two_of_ne c
          (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow))
          (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
      have h1j_c₂ : colAt c₂ (flipRow hf 1) j = none := by
        rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1j
      have h2j_c₂ : colAt c₂ (flipRow hf 2) ((vB.2 : ℤ) - stepDir isRight) = some aB := by
        rw [colAt_two_of_col_ne c (by omega) (by omega), hj_eq]; exact h2j
      have hsafe_2B : IsSafeVertex c₂ (flipRow hf 2, vB.2) :=
        isSafeVertex_of_flip_corner_neg (r₁ := 2) (r₂ := 3) (isRight := isRight)
          (by rw [pathGraph_adj]; decide) h3B_c₂ h2j_c₂
      have hsafe_1j : IsSafeVertex c₂ (flipRow hf 1, j) :=
        (isSafeVertex_of_beta_r1 h2j hprev_b).mono hc₂ (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
      have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
        (not_colEmpty_of_two_moves hB hA hnext_ne) (not_colEmpty_of_two_moves hB hA hprev_ne)
      have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step_or_zero isRight
        (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h3B_c₂)
        (hprev_b.imp (fun hp ↦ not_colEmpty_of_two_moves hB hA (not_colEmpty_of_colAt_eq_some hp))
          id)
      have hnew_B : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) ∨ (r, vB.2) = (flipRow hf 1, vB.2) := by
        intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
        · exact Or.inr rfl
        · exact Or.inl hsafe_2B
        · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
      exact aliceRestores_case3_add1 h hB hnb hnoSpec hA (Or.inl ⟨hB_emp, Or.inl rfl⟩)
        (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 3, vB.2)) hnb))
        (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 1, vB.2)) hnb)
        (Or.inl (not_colEmpty_of_colAt_eq_some h3B_c₂))
        (fun q ↦ hj_ne_B (Prod.mk.inj q).2)
        (grid_adj_horiz_step (flipRow hf 1) hstep).symm
        (boxProd_adj_left.mpr (adj_flipRow_12 hf))
        ((colAt_fin c₂ _ _).symm.trans h1j_c₂)
        ((colAt_fin c₂ _ _).symm.trans h2B_c₂)
        hsafe_1j hsafe_2B
        (fun hd ↦ h.not_isDoctor_of_beta hj_bd hbeta _ (isDoctor_cleanDocs_imp hd))
        (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 2, vB.2)) hnb
          (isDoctor_cleanDocs_imp hd))
        ⟨Or.inl hnb_j, Or.inr (Or.inl ⟨isRight, hstep, Or.inl hbeta⟩)⟩
        ⟨Or.inr rfl, Or.inl hB_emp⟩
        hnew_B hnew_B
        (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
        (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
        (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
        (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
  · -- Case 3β2: `aB ≠ a`; Alice colors `(r1, j)` with `aB`, doctors `(r1, vB.2)`, `(r3, vB.2)`
    have h0j_ne : colAt c (flipRow hf 0) j ≠ some aB := fun h0 ↦
      ne_of_legal_horiz_step hB hrow hstep h0 rfl
    have hprev1_ne : colAt c (flipRow hf 1) ((j : ℤ) - stepDir isRight) ≠ some aB := by
      rcases hprev_b with hp | ⟨rfl, hj0⟩
      · rw [hp]; simp [Ne.symm ha]
      · rw [colAt_of_lt_zero c _ (by simp [stepDir_true]; omega)]; simp
    have hA : (pathGraph 4 □ pathGraph n).IsLegalColorMove
        (Function.update c vB (some aB)) (flipRow hf 1, j) aB := by
      refine isLegalColorMove_flip1 hf isRight ?_ ?_ ?_ ?_ ?_
      · rw [colAt_update_of_col_ne _ (by omega)]; exact h1j
      · rw [colAt_update_of_col_ne _ (by omega)]; exact h0j_ne
      · rw [colAt_update_of_col_ne _ (by omega), h2j]; simp [Ne.symm ha]
      · rw [colAt_update_of_col_ne _ (by omega)]; exact hprev1_ne
      · rw [hstep, colAt_update_of_row_ne _ (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))]
        exact colAt_ne_some_empty_gb hB_emp _ _
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 1, j) (some aB)
    have h0B_c₂ : colAt c₂ (flipRow hf 0) vB.2 = some aB := by
      rw [← hrow]; exact colAt_two_self_B c (fun q ↦ hj_ne_B.symm (Prod.mk.inj q).2) aB aB
    have h1j_c₂ : colAt c₂ (flipRow hf 1) j = some aB :=
      colAt_two_self_A c vB (flipRow hf 1, j) aB aB
    have h2j_c₂ : colAt c₂ (flipRow hf 2) j = some a := by
      rw [colAt_two_of_ne c
        (fun q ↦ hj_ne_B (Fin.ext (by have := (Prod.mk.inj q).2; omega)))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact h2j
    have h1B_c₂ : colAt c₂ (flipRow hf 1) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow))
        (fun q ↦ hj_ne_B.symm (Fin.ext (by have := (Prod.mk.inj q).2; dsimp at this; omega)))]
      exact hB_emp _
    have h3B_c₂ : colAt c₂ (flipRow hf 3) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow))
        (fun q ↦ hj_ne_B.symm (Fin.ext (by have := (Prod.mk.inj q).2; dsimp at this; omega)))]
      exact hB_emp _
    have hsafe_1B : IsSafeVertex c₂ (flipRow hf 1, vB.2) :=
      isSafeVertex_of_flip_corner_neg (r₁ := 1) (r₂ := 0) (isRight := isRight)
        (by rw [pathGraph_adj]; decide) h0B_c₂ (by rw [hj_eq]; exact h1j_c₂)
    have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
      (not_colEmpty_of_two_moves hB hA hnext_ne) (not_colEmpty_of_two_moves hB hA hprev_ne)
    have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step_or_zero isRight
      (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h0B_c₂)
      (hprev_b.imp (fun hp ↦ not_colEmpty_of_two_moves hB hA (not_colEmpty_of_colAt_eq_some hp)) id)
    have hnew_B : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) ∨ (r, vB.2) = (flipRow hf 2, vB.2) := by
      intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
      · exact Or.inl hsafe_1B
      · exact Or.inr rfl
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
    have hnew_j : ∀ r : Fin 4, IsSafeVertex c₂ (r, j) ∨ (r, j) = (flipRow hf 2, vB.2) := fun r ↦
      Or.inl (isSafe_col_of_flip_mid hf j (isSafe_of_colAt_gb h1j_c₂) (isSafe_of_colAt_gb h2j_c₂) r)
    exact aliceRestores_case3_add1 h hB hnb hnoSpec hA (Or.inr ⟨isRight, hstep, Or.inl hbeta⟩)
      (Or.inl (h.not_isDoctor_of_beta hj_bd hbeta _))
      (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 2, vB.2)) hnb)
      (Or.inl (not_colEmpty_of_colAt_eq_some h0B_c₂))
      (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)
      (boxProd_adj_left.mpr (adj_flipRow_12 hf).symm)
      (boxProd_adj_left.mpr (adj_flipRow_23 hf))
      ((colAt_fin c₂ _ _).symm.trans h1B_c₂)
      ((colAt_fin c₂ _ _).symm.trans h3B_c₂)
      hsafe_1B (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
      (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 1, vB.2)) hnb
        (isDoctor_cleanDocs_imp hd))
      (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 3, vB.2)) hnb
        (isDoctor_cleanDocs_imp hd))
      ⟨Or.inr rfl, Or.inl hB_emp⟩ ⟨Or.inr rfl, Or.inl hB_emp⟩
      hnew_B hnew_j
      (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
      (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
      (fun hr ↦ False.elim (hnb_j.not_isRightBorder hr))
      (fun hl ↦ False.elim (hnb_j.not_isLeftBorder hl))

/-- **Case $3\beta$** (`arXiv:2412.17668v1`, Section 3): Bob colors a vertex `vB` in an empty
column separating a $\beta$-border `j` and an $\alpha$- or $\beta$-border `j2` (covers middle-row
responses and subcases $3\beta 1$–$3\beta 6$). -/
theorem step_case3_beta {n : ℕ} {c : Fin 4 × Fin n → Option (Fin 4)} {docs : DoctorMap n}
    {specials : List SpecialConfig} (h : ValidGridState c docs specials)
    {vB : Fin 4 × Fin n} {aB : Fin 4}
    (hB : (pathGraph 4 □ pathGraph n).IsLegalColorMove c vB aB)
    (hnb : ¬ InBlock c vB.2) (hnoSpec : ∀ sp ∈ specials, ¬ sp.HitsCase1 c vB)
    {j j2 : Fin n} {isRight : Bool} (hstep : (j : ℤ) + stepDir isRight = (vB.2 : ℤ))
    (hstep2 : (vB.2 : ℤ) + stepDir isRight = (j2 : ℤ))
    (hbeta : IsBetaBorder c j isRight)
    (hother : IsAlphaBorder c docs j2 ∨ IsBetaBorder c j2 (!isRight)) :
    AliceRestores (Function.update c vB (some aB)) := by
  have ⟨hf, a, h2j, h1j, hprev_b⟩ := hbeta
  obtain ⟨hd_ne, hB_emp, hj_eq, hj_ne_B, hprev_ne⟩ := adj_facts_gb hnb hstep h2j
  have hnext_ne : ¬ ColEmpty c ((vB.2 : ℤ) + stepDir isRight) := by
    rw [hstep2]
    rcases hother with ⟨hf', a', h0', _⟩ | ⟨hf', a', h2', _⟩
    · exact not_colEmpty_of_colAt_eq_some h0'
    · exact not_colEmpty_of_colAt_eq_some h2'
  rcases flipRow_cases_gb hf vB.1 with hrow | hrow | hrow | hrow
  · exact step_case3_beta_r0 h hB hnb hnoSpec hstep hstep2 hbeta h2j h1j hprev_b hnext_ne hother
      hrow
  · exact aliceRestores_merge_mid_row h hf isRight hB hnb hnoSpec hprev_ne hnext_ne (Or.inl hrow)
  · exact aliceRestores_merge_mid_row h hf isRight hB hnb hnoSpec hprev_ne hnext_ne (Or.inr hrow)
  · -- Case 3β1: Bob colors `(r3, vB.2)`; Alice colors `(r2, vB.2)`, doctors `(r0, vB.2)`, `(r1, j)`
    have h2_none : Function.update c vB (some aB) (flipRow hf 2, vB.2) = none :=
      update_eq_none_of_row_ne_gb hB_emp (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))
    have h1_none : Function.update c vB (some aB) (flipRow hf 1, vB.2) = none :=
      update_eq_none_of_row_ne_gb hB_emp (by rw [hrow]; exact flipRow_ne_of_ne hf (by decide))
    obtain ⟨aA, hA⟩ := exists_isLegalColorMove_of_exists_adj_none h2_none
      ⟨(flipRow hf 1, vB.2), boxProd_adj_left.mpr (adj_flipRow_12 hf).symm, h1_none⟩
    let c₂ := Function.update (Function.update c vB (some aB)) (flipRow hf 2, vB.2) (some aA)
    have hc₂ := (h.proper.update_of_isLegalColorMove hB).update_of_isLegalColorMove hA
    have h2B_c₂ : colAt c₂ (flipRow hf 2) vB.2 = some aA :=
      colAt_two_self_A c vB (flipRow hf 2, vB.2) aB aA
    have h0B_c₂ : colAt c₂ (flipRow hf 0) vB.2 = none := by
      rw [colAt_two_of_ne c
        (fun q ↦ flipRow_ne_of_ne hf (by decide) ((Prod.mk.inj q).1.trans hrow))
        (fun q ↦ flipRow_ne_of_ne hf (by decide) (Prod.mk.inj q).1)]; exact hB_emp _
    have h1j_c₂ : colAt c₂ (flipRow hf 1) j = none := by
      rw [colAt_two_of_col_ne c (by omega) (by omega)]; exact h1j
    have hj_bd := isBorderInDir_of_beta hB_emp hnb hstep hbeta
    have hsafe_1j : IsSafeVertex c₂ (flipRow hf 1, j) :=
      (isSafeVertex_of_beta_r1 h2j hprev_b).mono hc₂ (fun _ _ hu ↦ ext_of_two_moves hB hA hu)
    have hnb_B : IsNonBorderCol c₂ vB.2 := isNonBorderCol_of_step isRight
      (not_colEmpty_of_two_moves hB hA hnext_ne) (not_colEmpty_of_two_moves hB hA hprev_ne)
    have hnb_j : IsNonBorderCol c₂ j := isNonBorderCol_of_step_or_zero isRight
      (by rw [hstep]; exact not_colEmpty_of_colAt_eq_some h2B_c₂)
      (hprev_b.imp (fun hp ↦ not_colEmpty_of_two_moves hB hA (not_colEmpty_of_colAt_eq_some hp)) id)
    have hnew_B : ∀ r : Fin 4, IsSafeVertex c₂ (r, vB.2) ∨ (r, vB.2) = (flipRow hf 1, vB.2) := by
      intro r; rw [← flipRow_flipRow hf r]; generalize flipRow hf r = q; fin_cases q
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl))
      · exact Or.inr rfl
      · exact Or.inl (isSafe_of_colAt_gb h2B_c₂)
      · exact Or.inl (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inr rfl))
    exact aliceRestores_case3_add1 h hB hnb hnoSpec hA (Or.inl ⟨hB_emp, Or.inl rfl⟩)
      (Or.inl (h.not_isDoctor_of_not_inBlock (v := (flipRow hf 2, vB.2)) hnb))
      (cleanDocs_eq_none_of_not_inBlock h (v := (flipRow hf 1, vB.2)) hnb)
      (Or.inl (not_colEmpty_of_colAt_eq_some h2B_c₂))
      (fun q ↦ hj_ne_B.symm (Prod.mk.inj q).2)
      (boxProd_adj_left.mpr (adj_flipRow_01 hf).symm)
      (grid_adj_horiz_step (flipRow hf 1) hstep).symm
      ((colAt_fin c₂ _ _).symm.trans h0B_c₂)
      ((colAt_fin c₂ _ _).symm.trans h1j_c₂)
      (isSafeVertex_of_flip_row c₂ hf vB.2 (Or.inl rfl)) hsafe_1j
      (fun hd ↦ h.not_isDoctor_of_not_inBlock (v := (flipRow hf 0, vB.2)) hnb
        (isDoctor_cleanDocs_imp hd))
      (fun hd ↦ h.not_isDoctor_of_beta hj_bd hbeta _ (isDoctor_cleanDocs_imp hd))
      ⟨Or.inr rfl, Or.inl hB_emp⟩
      ⟨Or.inl hnb_j, Or.inr (Or.inl ⟨isRight, hstep, Or.inl hbeta⟩)⟩
      hnew_B hnew_B
      (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
      (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))
      (fun hr ↦ False.elim (hnb_B.not_isRightBorder hr))
      (fun hl ↦ False.elim (hnb_B.not_isLeftBorder hl))

end Case3Beta

end Papers.arxiv_2412_17668
