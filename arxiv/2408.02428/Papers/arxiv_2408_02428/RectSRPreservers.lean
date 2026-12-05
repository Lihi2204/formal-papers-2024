module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02428.RectSRCorner

/-!
# Classification of Linear Preservers of Rectangular Sign-Regular Matrices

Row/column preservation and full classification of linear preservers of `m × n` sign-regular
matrices of order `r ≥ 2` (and all-order sign-regular matrices) in the rectangular regime
`2 ≤ m`, `2 ≤ n`, `m ≠ n`, proved under standard Lean axioms:

* `rect_srPreserver_rows_cols`: for `2 ≤ n < m` and `2 ≤ r`, a positive-monomial `SR_r`-preserver
  fixing all four corners maps the first and last rows and columns onto themselves, and maps every
  row (resp. column) into some row (resp. column).
* `rect_srPreserver_prod_perm`: the induced entry permutation of such a corner-fixing preserver
  factors as a product `(i, j) ↦ (π₁ i, π₂ j)` of row and column permutations fixing endpoints.
* `preserves_isSignRegularOfOrder_rect_of_gt`: double induction on `m ≥ 3` (for `n = 2`) and on
  `2 ≤ n < m` (for fixed `m`) classifying rectangular `SR_r`-preservers when `n < m`.
* `preserves_isSignRegularOfOrder_rect_of_ne`, `preserves_isSignRegularOfOrder_rect_iff`, and
  `preserves_isSignRegular_rect_iff`: complete classification for all rectangular sizes
  `2 ≤ m`, `2 ≤ n`, `m ≠ n`, reducing `m < n` to `n < m` by transposition conjugation.

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - Proposition `\label{SR_rectangle_FirstLast_rowTorow_colTOcol}` ->
    `rect_srPreserver_rows_cols`, `rect_srPreserver_prod_perm`
  - Rectangular induction (`m × 2` base `3 × 2` and step `m - 1 → m`, then `m × (n - 1) → m × n`,
    lines 650–721) -> `preserves_isSignRegularOfOrder_rect_of_gt`
  - Theorem `\label{D}` rectangular case (`m ≠ n`) ->
    `preserves_isSignRegularOfOrder_rect_of_ne`, `preserves_isSignRegularOfOrder_rect_iff`,
    `preserves_isSignRegular_rect_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Local minor, permutation, and generator-action helpers -/

section Helpers

private lemma pairMinor_sign_of_isSignRegularOfOrder {m n r : ℕ} (hr : 2 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularOfOrder r) :
    ∃ ε₂ : ℤˣ, ∀ {i₁ i₂ : Fin m} {j₁ j₂ : Fin n}, i₁ < i₂ → j₁ < j₂ →
      0 ≤ (ε₂ : ℝ) * (A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁) := by
  obtain ⟨ε, hε⟩ := (Matrix.isSignRegularOfOrder_def r A).mp hA
  refine ⟨ε 2, fun {i₁ i₂ j₁ j₂} hi hj ↦ ?_⟩
  let rows : Fin 2 → Fin m := ![i₁, i₂]
  let cols : Fin 2 → Fin n := ![j₁, j₂]
  have hrows : StrictMono rows := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [rows]
  have hcols : StrictMono cols := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [cols]
  have hdet : (A.submatrix rows cols).det = A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁ := by
    rw [Matrix.det_fin_two]; simp [rows, cols]
  have h := (Matrix.isSignRegularOfOrderWith_def r ε A).mp hε (by omega : 1 ≤ 2) hr hrows hcols
  rwa [hdet] at h

private lemma not_isSignRegularOfOrder_of_opposite_pairMinors {m n r : ℕ} (hr : 2 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularOfOrder r)
    {i₁ i₂ i₃ i₄ : Fin m} {j₁ j₂ j₃ j₄ : Fin n}
    (hi₁ : i₁ < i₂) (hj₁ : j₁ < j₂) (hi₂ : i₃ < i₄) (hj₂ : j₃ < j₄)
    (hpos : 0 < A i₁ j₁ * A i₂ j₂ - A i₁ j₂ * A i₂ j₁)
    (hneg : A i₃ j₃ * A i₄ j₄ - A i₃ j₄ * A i₄ j₃ < 0) : False := by
  obtain ⟨ε₂, hε₂⟩ := pairMinor_sign_of_isSignRegularOfOrder hr hA
  exact not_exists_unit_sign_of_mul_neg (mul_neg_of_pos_of_neg hpos hneg)
    ⟨ε₂, hε₂ hi₁ hj₁, hε₂ hi₂ hj₂⟩

private lemma apply_isSignRegularOfOrder_of_isSignRegular {m n r : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegular) :
    (L A).IsSignRegularOfOrder r := by
  have hmem : L A ∈ L '' {B | B.IsSignRegularOfOrder r} := ⟨A, hA.ofOrder r, rfl⟩
  rwa [hL] at hmem

private lemma apply_scaleRow_onesMatrix {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₀ : Fin m) (c : ℝ) (p : Fin m) (q : Fin n) :
    L (scaleRow i₀ c (onesMatrix m n)) p q =
      if (σ.symm (p, q)).1 = i₀ then c * w (σ.symm (p, q)) else w (σ.symm (p, q)) := by
  rw [monomial_apply_of_single_eq hact, scaleRow_apply, onesMatrix_apply, mul_one]
  split_ifs <;> ring

private lemma apply_scaleCol_onesMatrix {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (j₀ : Fin n) (c : ℝ) (p : Fin m) (q : Fin n) :
    L (scaleCol j₀ c (onesMatrix m n)) p q =
      if (σ.symm (p, q)).2 = j₀ then c * w (σ.symm (p, q)) else w (σ.symm (p, q)) := by
  rw [monomial_apply_of_single_eq hact, scaleCol_apply, onesMatrix_apply, mul_one]
  split_ifs <;> ring

private lemma symm_fst_eq_of_perm_fst_eq {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (a b : Fin m) (h : ∀ j : Fin n, (σ (a, j)).1 = b) :
    ∀ j : Fin n, (σ.symm (b, j)).1 = a := by
  let f : Fin n → Fin n := fun j ↦ (σ (a, j)).2
  have hf : Function.Injective f := fun j₁ j₂ h12 ↦
    congrArg Prod.snd (σ.injective (Prod.ext ((h j₁).trans (h j₂).symm) h12))
  intro j
  obtain ⟨j', hj'⟩ := Finite.surjective_of_injective hf j
  have heq : σ (a, j') = (b, j) := Prod.ext (h j') hj'
  rw [← heq, σ.symm_apply_apply]

private lemma perm_fst_eq_of_symm_fst_eq {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (a b : Fin m) (h : ∀ j : Fin n, (σ.symm (b, j)).1 = a) :
    ∀ j : Fin n, (σ (a, j)).1 = b :=
  symm_fst_eq_of_perm_fst_eq σ.symm b a h

private lemma symm_snd_eq_of_perm_snd_eq {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (a b : Fin n) (h : ∀ i : Fin m, (σ (i, a)).2 = b) :
    ∀ i : Fin m, (σ.symm (i, b)).2 = a := by
  let f : Fin m → Fin m := fun i ↦ (σ (i, a)).1
  have hf : Function.Injective f := fun i₁ i₂ h12 ↦
    congrArg Prod.fst (σ.injective (Prod.ext h12 ((h i₁).trans (h i₂).symm)))
  intro i
  obtain ⟨i', hi'⟩ := Finite.surjective_of_injective hf i
  have heq : σ (i', a) = (i, b) := Prod.ext hi' (h i')
  rw [← heq, σ.symm_apply_apply]

private lemma perm_snd_eq_of_symm_snd_eq {m n : ℕ} (σ : Equiv.Perm (Fin m × Fin n))
    (a b : Fin n) (h : ∀ i : Fin m, (σ.symm (i, b)).2 = a) :
    ∀ i : Fin m, (σ (i, a)).2 = b :=
  symm_snd_eq_of_perm_snd_eq σ.symm b a h

private lemma isCompOf_of_left_comp_involution {V : Type*} [AddCommGroup V] [Module ℝ V]
    {S : Set (V →ₗ[ℝ] V)} {g L : V →ₗ[ℝ] V}
    (hg : IsCompOf S g) (hinv : g.comp g = LinearMap.id) (hcomp : IsCompOf S (g.comp L)) :
    IsCompOf S L := by
  have heq : g.comp (g.comp L) = L := by
    rw [← LinearMap.comp_assoc, hinv, LinearMap.id_comp]
  rw [← heq]
  exact hg.comp hcomp

private lemma revRow_conj_action_rect {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) :
    ∀ i j, ((leftExchangeLin m n).comp (L.comp (leftExchangeLin m n))) (Matrix.single i j 1) =
      w ((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))) (i, j)) •
        Matrix.single
          (((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))).trans
            (σ.trans (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))))) (i, j)).1
          (((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))).trans
            (σ.trans (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))))) (i, j)).2 1 := by
  intro i j
  have hL1 : leftExchangeLin m n (Matrix.single i j (1 : ℝ)) = Matrix.single (Fin.rev i) j 1 := by
    ext a b; simp [Matrix.single_apply, Fin.rev_eq_iff]
  have hL2 : ∀ r s (c : ℝ), leftExchangeLin m n (c • Matrix.single r s (1 : ℝ)) =
      c • Matrix.single (Fin.rev r) s 1 := fun r s c ↦ by
    ext a b; simp [Matrix.single_apply, Fin.rev_eq_iff]
  simp only [LinearMap.comp_apply, hL1, hact, hL2]
  rfl

private lemma revCol_conj_action_rect {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) :
    ∀ i j, ((rightExchangeLin m n).comp (L.comp (rightExchangeLin m n))) (Matrix.single i j 1) =
      w ((Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm) (i, j)) •
        Matrix.single
          (((Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm).trans
            (σ.trans (Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm))) (i, j)).1
          (((Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm).trans
            (σ.trans (Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm))) (i, j)).2 1 := by
  intro i j
  have hR1 : rightExchangeLin m n (Matrix.single i j (1 : ℝ)) = Matrix.single i (Fin.rev j) 1 := by
    ext a b; simp [Matrix.single_apply, Fin.rev_eq_iff]
  have hR2 : ∀ r s (c : ℝ), rightExchangeLin m n (c • Matrix.single r s (1 : ℝ)) =
      c • Matrix.single r (Fin.rev s) 1 := fun r s c ↦ by
    ext a b; simp [Matrix.single_apply, Fin.rev_eq_iff]
  simp only [LinearMap.comp_apply, hR1, hact, hR2]
  rfl

end Helpers

/-! ### 2. Row and column preservation under corner fixation -/

section RowColPreservation

private lemma firstRow_fixed_of_corners_fixed_rect {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0n : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) :
    ∀ j, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩ := by
  let f0 : Fin m := ⟨0, by omega⟩
  let fm : Fin m := ⟨m - 1, by omega⟩
  let g0 : Fin n := ⟨0, by omega⟩
  let gn : Fin n := ⟨n - 1, by omega⟩
  have h0m : f0 < fm := Fin.lt_def.mpr (by dsimp only [f0, fm]; omega)
  have hsymm00 : σ.symm (f0, g0) = (f0, g0) := σ.symm_apply_eq.mpr h00.symm
  have hsymmmn : σ.symm (fm, gn) = (fm, gn) := σ.symm_apply_eq.mpr hmn.symm
  have hsymm0n : σ.symm (f0, gn) = (f0, gn) := σ.symm_apply_eq.mpr h0n.symm
  have hsymmm0 : σ.symm (fm, g0) = (fm, g0) := σ.symm_apply_eq.mpr hm0.symm
  refine perm_fst_eq_of_symm_fst_eq σ f0 f0 fun k ↦ ?_
  by_cases hk0 : k = g0
  · subst hk0; rw [hsymm00]
  by_cases hkn : k = gn
  · subst hkn; rw [hsymm0n]
  have hk0_lt : g0 < k := Fin.lt_def.mpr
    (by dsimp only [g0]; have : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h); omega)
  have hkn_lt : k < gn := Fin.lt_def.mpr
    (by dsimp only [gn]; have : k.1 ≠ n - 1 := fun h ↦ hkn (Fin.ext h); have := k.2; omega)
  by_contra hne
  let y : Fin m → Fin n → ℝ := fun a b ↦ w (σ.symm (a, b))
  have hy : ∀ a b, 0 < y a b := fun a b ↦ hw _
  have hY : ∀ {c : ℝ}, 0 < c → (L (scaleRow f0 c (onesMatrix m n))).IsSignRegularOfOrder r :=
    fun {c} hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
      (isSignRegular_scaleRow_onesMatrix f0 hc)
  have hEval := apply_scaleRow_onesMatrix hact f0
  by_cases hfmk : (σ.symm (fm, k)).1 = f0
  · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_sq_mul_sub_opposite_signs
      (mul_pos (hy f0 g0) (hy fm k)) (mul_pos (hy f0 k) (hy fm g0))
      (mul_pos (hy f0 gn) (hy fm k)) (mul_pos (hy f0 k) (hy fm gn))
    refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hY hc)
      h0m hk0_lt h0m hkn_lt ?_ ?_
    · simp only [hEval, hsymm00, hsymmm0, hfmk, hne, h0m.ne', ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymm00, hsymmm0] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymm0n, hsymmmn, hfmk, hne, h0m.ne', ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymm0n, hsymmmn] at hneg; convert hneg using 1; ring
  · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
      (mul_pos (hy f0 g0) (hy fm k)) (mul_pos (hy f0 k) (hy fm g0))
      (mul_pos (hy f0 gn) (hy fm k)) (mul_pos (hy f0 k) (hy fm gn))
    refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hY hc)
      h0m hk0_lt h0m hkn_lt ?_ ?_
    · simp only [hEval, hsymm00, hsymmm0, hfmk, hne, h0m.ne', ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymm00, hsymmm0] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymm0n, hsymmmn, hfmk, hne, h0m.ne', ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymm0n, hsymmmn] at hneg; convert hneg using 1; ring

private lemma firstCol_fixed_of_corners_fixed_rect {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0n : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) :
    ∀ i, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩ := by
  let f0 : Fin m := ⟨0, by omega⟩
  let fm : Fin m := ⟨m - 1, by omega⟩
  let g0 : Fin n := ⟨0, by omega⟩
  let gn : Fin n := ⟨n - 1, by omega⟩
  have h0n_lt : g0 < gn := Fin.lt_def.mpr (by dsimp only [g0, gn]; omega)
  have hsymm00 : σ.symm (f0, g0) = (f0, g0) := σ.symm_apply_eq.mpr h00.symm
  have hsymmmn : σ.symm (fm, gn) = (fm, gn) := σ.symm_apply_eq.mpr hmn.symm
  have hsymm0n : σ.symm (f0, gn) = (f0, gn) := σ.symm_apply_eq.mpr h0n.symm
  have hsymmm0 : σ.symm (fm, g0) = (fm, g0) := σ.symm_apply_eq.mpr hm0.symm
  refine perm_snd_eq_of_symm_snd_eq σ g0 g0 fun k ↦ ?_
  by_cases hk0 : k = f0
  · subst hk0; rw [hsymm00]
  by_cases hkm : k = fm
  · subst hkm; rw [hsymmm0]
  have hk0_lt : f0 < k := Fin.lt_def.mpr
    (by dsimp only [f0]; have : k.1 ≠ 0 := fun h ↦ hk0 (Fin.ext h); omega)
  have hkm_lt : k < fm := Fin.lt_def.mpr
    (by dsimp only [fm]; have : k.1 ≠ m - 1 := fun h ↦ hkm (Fin.ext h); have := k.2; omega)
  by_contra hne
  let y : Fin m → Fin n → ℝ := fun a b ↦ w (σ.symm (a, b))
  have hy : ∀ a b, 0 < y a b := fun a b ↦ hw _
  have hY : ∀ {c : ℝ}, 0 < c → (L (scaleCol g0 c (onesMatrix m n))).IsSignRegularOfOrder r :=
    fun {c} hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
      (isSignRegular_scaleCol_onesMatrix g0 hc)
  have hEval := apply_scaleCol_onesMatrix hact g0
  by_cases hkgn : (σ.symm (k, gn)).2 = g0
  · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_sq_mul_sub_opposite_signs
      (mul_pos (hy f0 g0) (hy k gn)) (mul_pos (hy f0 gn) (hy k g0))
      (mul_pos (hy k gn) (hy fm g0)) (mul_pos (hy k g0) (hy fm gn))
    refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hY hc)
      hk0_lt h0n_lt hkm_lt h0n_lt ?_ ?_
    · simp only [hEval, hsymm00, hsymm0n, hkgn, hne, h0n_lt.ne', ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymm00, hsymm0n] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymmm0, hsymmmn, hkgn, hne, h0n_lt.ne', ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymmm0, hsymmmn] at hneg; convert hneg using 1; ring
  · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
      (mul_pos (hy f0 g0) (hy k gn)) (mul_pos (hy f0 gn) (hy k g0))
      (mul_pos (hy k gn) (hy fm g0)) (mul_pos (hy k g0) (hy fm gn))
    refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hY hc)
      hk0_lt h0n_lt hkm_lt h0n_lt ?_ ?_
    · simp only [hEval, hsymm00, hsymm0n, hkgn, hne, h0n_lt.ne', ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymm00, hsymm0n] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymmm0, hsymmmn, hkgn, hne, h0n_lt.ne', ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymmm0, hsymmmn] at hneg; convert hneg using 1; ring

private lemma row_to_row_of_firstLast_fixed_rect {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩))
    (hrow0 : ∀ j, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩)
    (hrowm : ∀ j, (σ (⟨m - 1, by omega⟩, j)).1 = ⟨m - 1, by omega⟩)
    (hcol0 : ∀ i, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩) :
    ∀ i j₁ j₂, (σ (i, j₁)).1 = (σ (i, j₂)).1 := by
  let f0 : Fin m := ⟨0, by omega⟩
  let fm : Fin m := ⟨m - 1, by omega⟩
  let g0 : Fin n := ⟨0, by omega⟩
  have hsymm_r0 : ∀ j, (σ.symm (f0, j)).1 = f0 := symm_fst_eq_of_perm_fst_eq σ f0 f0 hrow0
  have hsymm_rm : ∀ j, (σ.symm (fm, j)).1 = fm := symm_fst_eq_of_perm_fst_eq σ fm fm hrowm
  intro k
  by_cases hk0 : k = f0
  · subst hk0; intro j₁ j₂; rw [hrow0 j₁, hrow0 j₂]
  by_cases hkm : k = fm
  · subst hkm; intro j₁ j₂; rw [hrowm j₁, hrowm j₂]
  let s : Fin m := (σ (k, g0)).1
  have hσk0 : σ (k, g0) = (s, g0) := Prod.ext rfl (hcol0 k)
  have hsymms0 : σ.symm (s, g0) = (k, g0) := σ.symm_apply_eq.mpr hσk0.symm
  have hs0 : f0 < s := Fin.lt_def.mpr (by
    dsimp only [f0]
    have hs_ne : s.1 ≠ 0 := fun h ↦ hk0 (congrArg Prod.fst (σ.injective
      (show σ (k, g0) = σ (f0, g0) from
        hσk0.trans (by rw [show s = f0 from Fin.ext h]; exact h00.symm))))
    omega)
  have hsm : s < fm := Fin.lt_def.mpr (by
    dsimp only [fm]
    have hs_ne : s.1 ≠ m - 1 := fun h ↦ hkm (congrArg Prod.fst (σ.injective
      (show σ (k, g0) = σ (fm, g0) from
        hσk0.trans (by rw [show s = fm from Fin.ext h]; exact hm0.symm))))
    have := s.2; omega)
  have hrowk : ∀ j, (σ (k, j)).1 = s := by
    refine perm_fst_eq_of_symm_fst_eq σ k s fun j ↦ ?_
    by_cases hj0 : j = g0
    · subst hj0; rw [hsymms0]
    have hj0_lt : g0 < j := Fin.lt_def.mpr
      (by dsimp only [g0]; have : j.1 ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega)
    by_contra hne
    let y : Fin m → Fin n → ℝ := fun a b ↦ w (σ.symm (a, b))
    have hy : ∀ a b, 0 < y a b := fun a b ↦ hw _
    have hY : ∀ {c : ℝ}, 0 < c → (L (scaleRow k c (onesMatrix m n))).IsSignRegularOfOrder r :=
      fun {c} hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
        (isSignRegular_scaleRow_onesMatrix k hc)
    have hEval := apply_scaleRow_onesMatrix hact k
    have hf0_ne : f0 ≠ k := Ne.symm hk0
    have hfm_ne : fm ≠ k := Ne.symm hkm
    obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
      (mul_pos (hy s g0) (hy fm j)) (mul_pos (hy s j) (hy fm g0))
      (mul_pos (hy f0 j) (hy s g0)) (mul_pos (hy f0 g0) (hy s j))
    refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hY hc)
      hsm hj0_lt hs0 hj0_lt ?_ ?_
    · simp only [hEval, hsymms0, hsymm_rm, hne, hfm_ne, ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymms0] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymms0, hsymm_r0, hne, hf0_ne, ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymms0] at hneg; convert hneg using 1; ring
  intro j₁ j₂; rw [hrowk j₁, hrowk j₂]

private lemma col_to_col_of_firstLast_fixed_rect {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (h0n : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hrow0 : ∀ j, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩)
    (hcol0 : ∀ i, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩)
    (hcoln : ∀ i, (σ (i, ⟨n - 1, by omega⟩)).2 = ⟨n - 1, by omega⟩) :
    ∀ j i₁ i₂, (σ (i₁, j)).2 = (σ (i₂, j)).2 := by
  let f0 : Fin m := ⟨0, by omega⟩
  let g0 : Fin n := ⟨0, by omega⟩
  let gn : Fin n := ⟨n - 1, by omega⟩
  have hsymm_c0 : ∀ i, (σ.symm (i, g0)).2 = g0 := symm_snd_eq_of_perm_snd_eq σ g0 g0 hcol0
  have hsymm_cn : ∀ i, (σ.symm (i, gn)).2 = gn := symm_snd_eq_of_perm_snd_eq σ gn gn hcoln
  intro l
  by_cases hl0 : l = g0
  · subst hl0; intro i₁ i₂; rw [hcol0 i₁, hcol0 i₂]
  by_cases hln : l = gn
  · subst hln; intro i₁ i₂; rw [hcoln i₁, hcoln i₂]
  let t : Fin n := (σ (f0, l)).2
  have hσ0l : σ (f0, l) = (f0, t) := Prod.ext (hrow0 l) rfl
  have hsymm0t : σ.symm (f0, t) = (f0, l) := σ.symm_apply_eq.mpr hσ0l.symm
  have ht0 : g0 < t := Fin.lt_def.mpr (by
    dsimp only [g0]
    have ht_ne : t.1 ≠ 0 := fun h ↦ hl0 (congrArg Prod.snd (σ.injective
      (show σ (f0, l) = σ (f0, g0) from
        hσ0l.trans (by rw [show t = g0 from Fin.ext h]; exact h00.symm))))
    omega)
  have htn : t < gn := Fin.lt_def.mpr (by
    dsimp only [gn]
    have ht_ne : t.1 ≠ n - 1 := fun h ↦ hln (congrArg Prod.snd (σ.injective
      (show σ (f0, l) = σ (f0, gn) from
        hσ0l.trans (by rw [show t = gn from Fin.ext h]; exact h0n.symm))))
    have := t.2; omega)
  have hcoll : ∀ i, (σ (i, l)).2 = t := by
    refine perm_snd_eq_of_symm_snd_eq σ l t fun i ↦ ?_
    by_cases hi0 : i = f0
    · subst hi0; rw [hsymm0t]
    have hi0_lt : f0 < i := Fin.lt_def.mpr
      (by dsimp only [f0]; have : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h); omega)
    by_contra hne
    let y : Fin m → Fin n → ℝ := fun a b ↦ w (σ.symm (a, b))
    have hy : ∀ a b, 0 < y a b := fun a b ↦ hw _
    have hY : ∀ {c : ℝ}, 0 < c → (L (scaleCol l c (onesMatrix m n))).IsSignRegularOfOrder r :=
      fun {c} hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
        (isSignRegular_scaleCol_onesMatrix l hc)
    have hEval := apply_scaleCol_onesMatrix hact l
    have hg0_ne : g0 ≠ l := Ne.symm hl0
    have hgn_ne : gn ≠ l := Ne.symm hln
    obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
      (mul_pos (hy f0 t) (hy i gn)) (mul_pos (hy f0 gn) (hy i t))
      (mul_pos (hy f0 t) (hy i g0)) (mul_pos (hy f0 g0) (hy i t))
    refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hY hc)
      hi0_lt htn hi0_lt ht0 ?_ ?_
    · simp only [hEval, hsymm0t, hsymm_cn, hne, hgn_ne, ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymm0t] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymm0t, hsymm_c0, hne, hg0_ne, ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymm0t] at hneg; convert hneg using 1; ring
  intro i₁ i₂; rw [hcoll i₁, hcoll i₂]

/-- Under corner fixation (`2 ≤ n < m`, `2 ≤ r`), a rectangular positive-monomial `SR_r`-preserver
maps the first and last rows and columns onto themselves, and maps every row (resp. column) into
some row (resp. column). -/
theorem rect_srPreserver_rows_cols {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0n : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) :
    (∀ j, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩) ∧
      (∀ j, (σ (⟨m - 1, by omega⟩, j)).1 = ⟨m - 1, by omega⟩) ∧
      (∀ i, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩) ∧
      (∀ i, (σ (i, ⟨n - 1, by omega⟩)).2 = ⟨n - 1, by omega⟩) ∧
      (∀ i j₁ j₂, (σ (i, j₁)).1 = (σ (i, j₂)).1) ∧
      (∀ j i₁ i₂, (σ (i₁, j)).2 = (σ (i₂, j)).2) := by
  have hrevm0 : Fin.rev (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp)
  have hrevmm : Fin.rev (⟨m - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hrevn0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
  have hrevnn : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hrow0 := firstRow_fixed_of_corners_fixed_rect hn hnm hr hw hact hL h00 hmn h0n hm0
  have hrowm : ∀ j, (σ (⟨m - 1, by omega⟩, j)).1 = ⟨m - 1, by omega⟩ := by
    have hL' : ((leftExchangeLin m n).comp (L.comp (leftExchangeLin m n))) ''
        {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
      simp only [LinearMap.coe_comp, Set.image_comp,
        image_leftExchangeLin_isSignRegularOfOrder m n r, hL]
    have hc := firstRow_fixed_of_corners_fixed_rect hn hnm hr (fun _ ↦ hw _)
      (revRow_conj_action_rect hact) hL'
      (by simp [hrevm0, hrevmm, hm0]) (by simp [hrevm0, hrevmm, h0n])
      (by simp [hrevm0, hrevmm, hmn]) (by simp [hrevm0, hrevmm, h00])
    intro j
    have hj := hc j
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Fin.revPerm_apply, Equiv.refl_apply,
      Prod.map_apply, hrevm0] at hj
    simpa [hrevm0] using congrArg Fin.rev hj
  have hcol0 := firstCol_fixed_of_corners_fixed_rect hn hnm hr hw hact hL h00 hmn h0n hm0
  have hcoln : ∀ i, (σ (i, ⟨n - 1, by omega⟩)).2 = ⟨n - 1, by omega⟩ := by
    have hL' : ((rightExchangeLin m n).comp (L.comp (rightExchangeLin m n))) ''
        {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
      simp only [LinearMap.coe_comp, Set.image_comp,
        image_rightExchangeLin_isSignRegularOfOrder m n r, hL]
    have hc := firstCol_fixed_of_corners_fixed_rect hn hnm hr (fun _ ↦ hw _)
      (revCol_conj_action_rect hact) hL'
      (by simp [hrevn0, hrevnn, h0n]) (by simp [hrevn0, hrevnn, hm0])
      (by simp [hrevn0, hrevnn, h00]) (by simp [hrevn0, hrevnn, hmn])
    intro i
    have hi := hc i
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Fin.revPerm_apply, Equiv.refl_apply,
      Prod.map_apply, hrevn0] at hi
    simpa [hrevn0] using congrArg Fin.rev hi
  have hrows := row_to_row_of_firstLast_fixed_rect hn hnm hr hw hact hL h00 hm0 hrow0 hrowm hcol0
  have hcols := col_to_col_of_firstLast_fixed_rect hn hnm hr hw hact hL h00 h0n hrow0 hcol0 hcoln
  exact ⟨hrow0, hrowm, hcol0, hcoln, hrows, hcols⟩

/-- Under corner fixation (`2 ≤ n < m`, `2 ≤ r`), the entry permutation of a rectangular
positive-monomial `SR_r`-preserver factors as `(i, j) ↦ (π₁ i, π₂ j)` with `π₁`, `π₂` fixing the
first and last indices. -/
theorem rect_srPreserver_prod_perm {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0n : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hm0 : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩)) :
    ∃ (π₁ : Equiv.Perm (Fin m)) (π₂ : Equiv.Perm (Fin n)),
      π₁ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
        π₁ ⟨m - 1, by omega⟩ = ⟨m - 1, by omega⟩ ∧
        π₂ ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧
        π₂ ⟨n - 1, by omega⟩ = ⟨n - 1, by omega⟩ ∧
        ∀ i j, σ (i, j) = (π₁ i, π₂ j) := by
  obtain ⟨hrow0, hrowm, hcol0, hcoln, hrows, hcols⟩ :=
    rect_srPreserver_rows_cols hn hnm hr hw hact hL h00 hmn h0n hm0
  let f₁ : Fin m → Fin m := fun i ↦ (σ (i, ⟨0, by omega⟩)).1
  have hf₁ : Function.Injective f₁ := fun i₁ i₂ h ↦
    congrArg Prod.fst (σ.injective (Prod.ext h ((hcol0 i₁).trans (hcol0 i₂).symm)))
  let f₂ : Fin n → Fin n := fun j ↦ (σ (⟨0, by omega⟩, j)).2
  have hf₂ : Function.Injective f₂ := fun j₁ j₂ h ↦
    congrArg Prod.snd (σ.injective (Prod.ext ((hrow0 j₁).trans (hrow0 j₂).symm) h))
  refine ⟨Equiv.ofBijective f₁ (Finite.injective_iff_bijective.mp hf₁),
    Equiv.ofBijective f₂ (Finite.injective_iff_bijective.mp hf₂),
    hrow0 ⟨0, by omega⟩, hrowm ⟨0, by omega⟩, hcol0 ⟨0, by omega⟩, hcoln ⟨0, by omega⟩,
    fun i j ↦ Prod.ext (hrows i j ⟨0, by omega⟩) (hcols j i ⟨0, by omega⟩)⟩

end RowColPreservation

/-! ### 3. Rectangular exchange action of generator compositions (`m ≠ n`) -/

section RectExchangeAction

private def rectExchangeAct {m n : ℕ} (revR revC : Bool) (p : Fin m × Fin n) : Fin m × Fin n :=
  (if revR then Fin.rev p.1 else p.1, if revC then Fin.rev p.2 else p.2)

private lemma rectExchangeAct_comp {m n : ℕ} (r₁ c₁ r₂ c₂ : Bool) (p : Fin m × Fin n) :
    rectExchangeAct r₁ c₁ (rectExchangeAct r₂ c₂ p) =
      rectExchangeAct (xor r₁ r₂) (xor c₁ c₂) p := by
  cases r₁ <;> cases c₁ <;> cases r₂ <;> cases c₂ <;> simp [rectExchangeAct]

private def HasRectExchangeAction (m n : ℕ)
    (T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (s : ℤˣ) (revR revC : Bool) (c : Fin m × Fin n → ℝ),
    (∀ p, 0 < c p) ∧
    ∀ i j, T (Matrix.single i j 1) =
      ((s : ℝ) * c (i, j)) •
        Matrix.single (rectExchangeAct revR revC (i, j)).1
          (rectExchangeAct revR revC (i, j)).2 1

private lemma hasRectExchangeAction_of_mem_gen {m n : ℕ} (hmn : m ≠ n)
    {g : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hg : g ∈ srPreserverGen m n) : HasRectExchangeAction m n g := by
  rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl | ⟨h, _⟩
  · refine ⟨1, false, false, fun p ↦ d₁ p.1 * d₂ p.2,
      fun p ↦ mul_pos (hd₁ p.1) (hd₂ p.2), fun i j ↦ ?_⟩
    ext a b
    simp only [diagEquivLin_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
      rectExchangeAct, Bool.false_eq_true, ↓reduceIte, Units.val_one, Int.cast_one, one_mul]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; ring
    · ring
  · refine ⟨-1, false, false, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
    ext a b; simp [rectExchangeAct, Matrix.single_apply]; split_ifs <;> ring
  · refine ⟨1, true, false, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
    ext a b; simp [rectExchangeAct, Matrix.single_apply, Fin.rev_eq_iff]
  · refine ⟨1, false, true, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
    ext a b; simp [rectExchangeAct, Matrix.single_apply, Fin.rev_eq_iff]
  · exact absurd h hmn

private lemma hasRectExchangeAction_comp {m n : ℕ}
    {T₁ T₂ : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (h1 : HasRectExchangeAction m n T₁) (h2 : HasRectExchangeAction m n T₂) :
    HasRectExchangeAction m n (T₁.comp T₂) := by
  obtain ⟨s₁, r₁, c₁, w₁, hw₁, hact₁⟩ := h1
  obtain ⟨s₂, r₂, c₂, w₂, hw₂, hact₂⟩ := h2
  refine ⟨s₁ * s₂, xor r₁ r₂, xor c₁ c₂,
    fun p ↦ w₁ (rectExchangeAct r₂ c₂ p) * w₂ p,
    fun p ↦ mul_pos (hw₁ _) (hw₂ p), fun i j ↦ ?_⟩
  rw [LinearMap.comp_apply, hact₂, map_smul, hact₁, smul_smul, rectExchangeAct_comp]
  congr 1; push_cast; ring

private lemma hasRectExchangeAction_of_isCompOf {m n : ℕ} (hmn : m ≠ n)
    {T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hT : IsCompOf (srPreserverGen m n) T) : HasRectExchangeAction m n T := by
  obtain ⟨l, hl_ne, hl_mem, rfl⟩ := hT
  induction l with
  | nil => exact absurd rfl hl_ne
  | cons g tl ih =>
    have hg := hasRectExchangeAction_of_mem_gen hmn (hl_mem g List.mem_cons_self)
    cases tl with
    | nil => simpa using hg
    | cons g₂ tl₂ =>
      have htl := ih (List.cons_ne_nil g₂ tl₂) (fun x hx ↦ hl_mem x (List.mem_cons_of_mem g hx))
      simpa [List.foldr_cons] using hasRectExchangeAction_comp hg htl

private lemma rectExchangeAct_eq_id_of_fixes_origin {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {T : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hT : HasRectExchangeAction m n T)
    (h00 : T (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0) :
    ∃ c : Fin m × Fin n → ℝ, (∀ p, c p ≠ 0) ∧
      ∀ i j, T (Matrix.single i j 1) = c (i, j) • Matrix.single i j 1 := by
  obtain ⟨s, revR, revC, w, hw, hact⟩ := hT
  let f0 : Fin m := ⟨0, by omega⟩
  let g0 : Fin n := ⟨0, by omega⟩
  have hrevf0 : Fin.rev f0 ≠ f0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [f0] at hv; omega
  have hrevg0 : Fin.rev g0 ≠ g0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [g0] at hv; omega
  have h00_pos : rectExchangeAct revR revC (f0, g0) = (f0, g0) := by
    rw [hact] at h00
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
      ne_eq, ite_eq_right_iff, Classical.not_imp] at h00
    exact Prod.ext h00.1.1 h00.1.2
  have hrevR : revR = false := by
    cases revR
    · rfl
    · have h1 := congrArg Prod.fst h00_pos
      simp only [rectExchangeAct, ↓reduceIte] at h1
      exact absurd h1 hrevf0
  have hrevC : revC = false := by
    cases revC
    · rfl
    · have h2 := congrArg Prod.snd h00_pos
      simp only [rectExchangeAct, ↓reduceIte] at h2
      exact absurd h2 hrevg0
  refine ⟨fun p ↦ (s : ℝ) * w p, fun p ↦ ?_, fun i j ↦ ?_⟩
  · have hs : (s : ℝ) ≠ 0 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    exact mul_ne_zero hs (hw p).ne'
  · rw [hact, hrevR, hrevC]; rfl

end RectExchangeAction

/-! ### 4. Diagonal factorization and corner-fixation reduction -/

section CornerReduction

private lemma isCompOf_of_fixing_perm_rect {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (hσ_id : ∀ i j, σ (i, j) = (i, j)) :
    IsCompOf (srPreserverGen m n) L := by
  have hact_id : ∀ i j, L (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1 := fun i j ↦ by
    rw [hact i j, hσ_id i j]
  have hJ_val : ∀ p q, L (onesMatrix m n) p q = w (p, q) := fun p q ↦ by
    rw [monomial_apply_of_single_eq hact, onesMatrix_apply, mul_one]
    have hsymm : σ.symm (p, q) = (p, q) := σ.symm_apply_eq.mpr (hσ_id p q).symm
    rw [hsymm]
  have hmul : ∀ i₁ i₂ j₁ j₂, w (i₁, j₁) * w (i₂, j₂) = w (i₁, j₂) * w (i₂, j₁) := by
    intro i₁ i₂ j₁ j₂
    simpa only [hJ_val] using
      pairMinor_apply_onesMatrix_eq_zero_rect hn hnm hr hw hact hL i₁ i₂ j₁ j₂
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ :=
    eq_diagEquivLin_of_fixing_perm_of_pairMinor_zero (by omega) (by omega) hw hact_id hmul
  exact IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)

private lemma rect_isCompOf_of_corners_fixed_imp {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r)
    (hfix : ∀ {L' : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
      {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ},
      (∀ u, 0 < w u) →
      (∀ i j, L' (Matrix.single i j 1) = w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) →
      L' '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} →
      σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) →
      σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) →
      σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) →
      σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) →
      IsCompOf (srPreserverGen m n) L')
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    IsCompOf (srPreserverGen m n) L := by
  have hrevm0 : Fin.rev (⟨0, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp)
  have hrevmm : Fin.rev (⟨m - 1, by omega⟩ : Fin m) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hrevn0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
  have hrevnn : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hpos_imp : ∀ {M : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
      {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ},
      (∀ u, 0 < w u) →
      (∀ i j, M (Matrix.single i j 1) = w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) →
      M '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} →
      IsCompOf (srPreserverGen m n) M := by
    intro M σ w hw hact hM
    have hstep_diag : ∀ {M' : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
        {σ' : Equiv.Perm (Fin m × Fin n)},
        (∀ i j, M' (Matrix.single i j 1) =
          w (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 1) →
        M' '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} →
        σ' (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) →
        σ' (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) →
        IsCompOf (srPreserverGen m n) M' := by
      intro M' σ' hact' hM' h00' hmn'
      obtain ⟨h0n', hm0'⟩ :=
        rect_srPreserver_not_transposed_corners hn hnm hr hw hact' hM' h00' hmn'
      exact hfix hw hact' hM' h00' hmn' h0n' hm0'
    have hc00 := rect_srPreserver_corners hn hnm hr hw hact hM
      (i₀ := ⟨0, by omega⟩) (j₀ := ⟨0, by omega⟩) (Or.inl rfl) (Or.inl rfl)
    have hcombo := (rect_srPreserver_corner_combos hn hnm hr hw hact hM).1
    rcases hc00.1 with h1 | h1 <;> rcases hc00.2 with h2 | h2
    · have h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
        Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) =
          (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
        rw [hcombo, h00, hrevm0, hrevn0]
      exact hstep_diag hact hM h00 hmn
    · have h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) :=
        Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) =
          (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := by
        rw [hcombo, h00, hrevm0, hrevnn]
      refine isCompOf_of_left_comp_involution (g := rightExchangeLin m n)
        (IsCompOf.single (by simp)) (rightExchangeLin_comp_self m n) ?_
      let eR : Equiv.Perm (Fin m × Fin n) := Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm
      have hactR : ∀ i j, ((rightExchangeLin m n).comp M) (Matrix.single i j 1) =
          w (i, j) • Matrix.single ((σ.trans eR) (i, j)).1 ((σ.trans eR) (i, j)).2 1 := by
        intro i j; rw [LinearMap.comp_apply, hact i j]
        ext a b; simp [eR, Matrix.single_apply, Fin.rev_eq_iff]
      have hMR : ((rightExchangeLin m n).comp M) '' {A | A.IsSignRegularOfOrder r} =
          {A | A.IsSignRegularOfOrder r} := by
        rw [LinearMap.coe_comp, Set.image_comp, hM, image_rightExchangeLin_isSignRegularOfOrder]
      exact hstep_diag hactR hMR (by simp [eR, h00, hrevnn]) (by simp [eR, hmn, hrevn0])
    · have h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) :=
        Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) =
          (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
        rw [hcombo, h00, hrevmm, hrevn0]
      refine isCompOf_of_left_comp_involution (g := leftExchangeLin m n)
        (IsCompOf.single (by simp)) (leftExchangeLin_comp_self m n) ?_
      let eL : Equiv.Perm (Fin m × Fin n) := Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))
      have hactL : ∀ i j, ((leftExchangeLin m n).comp M) (Matrix.single i j 1) =
          w (i, j) • Matrix.single ((σ.trans eL) (i, j)).1 ((σ.trans eL) (i, j)).2 1 := by
        intro i j; rw [LinearMap.comp_apply, hact i j]
        ext a b; simp [eL, Matrix.single_apply, Fin.rev_eq_iff]
      have hML : ((leftExchangeLin m n).comp M) '' {A | A.IsSignRegularOfOrder r} =
          {A | A.IsSignRegularOfOrder r} := by
        rw [LinearMap.coe_comp, Set.image_comp, hM, image_leftExchangeLin_isSignRegularOfOrder]
      exact hstep_diag hactL hML (by simp [eL, h00, hrevmm]) (by simp [eL, hmn, hrevm0])
    · have h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) :=
        Prod.ext (Fin.ext h1) (Fin.ext h2)
      have hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) =
          (⟨0, by omega⟩, ⟨0, by omega⟩) := by
        rw [hcombo, h00, hrevmm, hrevnn]
      have hboth_mem : IsCompOf (srPreserverGen m n) (bothExchangeLin m n) := by
        rw [bothExchangeLin_eq_comp]
        exact (IsCompOf.single (by simp)).comp (IsCompOf.single (by simp))
      refine isCompOf_of_left_comp_involution hboth_mem (bothExchangeLin_comp_self m n) ?_
      let eB : Equiv.Perm (Fin m × Fin n) := Equiv.prodCongr Fin.revPerm Fin.revPerm
      have hactB : ∀ i j, ((bothExchangeLin m n).comp M) (Matrix.single i j 1) =
          w (i, j) • Matrix.single ((σ.trans eB) (i, j)).1 ((σ.trans eB) (i, j)).2 1 := by
        intro i j; rw [LinearMap.comp_apply, hact i j]
        ext a b; simp [eB, Matrix.single_apply, Fin.rev_eq_iff]
      have hMB : ((bothExchangeLin m n).comp M) '' {A | A.IsSignRegularOfOrder r} =
          {A | A.IsSignRegularOfOrder r} := by
        rw [LinearMap.coe_comp, Set.image_comp, hM, image_bothExchangeLin_isSignRegularOfOrder]
      exact hstep_diag hactB hMB
        (by simp [eB, h00, hrevmm, hrevnn]) (by simp [eB, hmn, hrevm0, hrevn0])
  rcases single_image_same_sign_of_preserves_isSignRegularOfOrder (by omega) hL with
    hnonneg | hnonpos
  · obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
      isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder
        (by omega) (by omega) (by omega) hL hnonneg
    exact hpos_imp hw hact hL
  · refine isCompOf_of_left_comp_involution (g := -LinearMap.id)
      (IsCompOf.single (by simp)) (by ext A; simp) ?_
    have hL' := (image_isSignRegularOfOrder_neg_comp_iff L).mpr hL
    have hnonneg : ∀ i j p q, 0 ≤ ((-LinearMap.id).comp L) (Matrix.single i j 1) p q :=
      fun i j p q ↦ by simp [hnonpos i j p q]
    obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
      isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder
        (by omega) (by omega) (by omega) hL' hnonneg
    exact hpos_imp hw hact hL'

end CornerReduction

/-! ### 5. Double induction for `2 ≤ n < m` -/

section MainRectInduction

private lemma preserves_isSignRegularOfOrder_rect_finTwo {m r : ℕ} (hm : 3 ≤ m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin 2) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    IsCompOf (srPreserverGen m 2) L := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine rect_isCompOf_of_corners_fixed_imp (by omega) (by omega) hr
      (fun {L' σ w} hw hact hL' h00 hmn h0n hm0 ↦ ?_) hL
    obtain ⟨hrow0, hrow2, hcol0, hcol1, _, _⟩ :=
      rect_srPreserver_rows_cols (by omega) (by omega) hr hw hact hL' h00 hmn h0n hm0
    have hsymm0 := symm_fst_eq_of_perm_fst_eq σ (0 : Fin 3) 0 hrow0
    have hsymm2 := symm_fst_eq_of_perm_fst_eq σ (2 : Fin 3) 2 hrow2
    refine isCompOf_of_fixing_perm_rect (by omega) (by omega) hr hw hact hL' fun i j ↦ ?_
    refine Prod.ext ?_ ?_
    · fin_cases i
      · exact hrow0 j
      · by_contra hne
        have hne_val : (σ (1, j)).1.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
        have hlt := (σ (1, j)).1.2
        have h02 : (σ (1, j)).1 = 0 ∨ (σ (1, j)).1 = 2 := by
          rcases (show (σ (1, j)).1.1 = 0 ∨ (σ (1, j)).1.1 = 2 by omega) with h | h
          · exact Or.inl (Fin.ext h)
          · exact Or.inr (Fin.ext h)
        rcases h02 with h0 | h2
        · have h1 := hsymm0 (σ (1, j)).2
          rw [show ((0 : Fin 3), (σ (1, j)).2) = σ (1, j) from Prod.ext h0.symm rfl,
            σ.symm_apply_apply] at h1
          simp at h1
        · have h1 := hsymm2 (σ (1, j)).2
          rw [show ((2 : Fin 3), (σ (1, j)).2) = σ (1, j) from Prod.ext h2.symm rfl,
            σ.symm_apply_apply] at h1
          simp at h1
      · exact hrow2 j
    · fin_cases j
      · exact hcol0 i
      · exact hcol1 i
  | succ m hm ih =>
    refine rect_isCompOf_of_corners_fixed_imp (by omega) (by omega) hr
      (fun {L' σ w} hw hact hL' h00 hmn h0n hm0 ↦ ?_) hL
    obtain ⟨hrow0, hrowm, hcol0, hcol1, _, _⟩ :=
      rect_srPreserver_rows_cols (by omega) (by omega) hr hw hact hL' h00 hmn h0n hm0
    have hsymm_rm := symm_fst_eq_of_perm_fst_eq σ ⟨m, by omega⟩ ⟨m, by omega⟩ hrowm
    have hlead : ∀ (i : Fin m) (j : Fin 2),
        (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).1.1 < m ∧
          (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).2.1 < 2 := fun i j ↦ by
      refine ⟨?_, (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).2.2⟩
      by_contra hge
      have hlt := (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).1.2
      have heqm : (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).1 = ⟨m, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h1 := hsymm_rm (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).2
      rw [show ((⟨m, by omega⟩ : Fin (m + 1)), (σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).2) =
        σ (Fin.castAdd 1 i, Fin.castAdd 0 j) from Prod.ext heqm.symm rfl,
        σ.symm_apply_apply] at h1
      have hv := congrArg Fin.val h1; simp at hv; omega
    have hsub_sr := image_restrictLeading_isSignRegularOfOrder 1 0 r hw hact hlead hL'
    have hsub_act_ex := hasRectExchangeAction_of_isCompOf (by omega : m ≠ 2) (ih hsub_sr)
    have hsub00 : restrictLeading 1 0 L' (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1)
        ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
      rw [restrictLeading_single 1 0 hact hlead]
      have hpos1 : (⟨(σ (Fin.castAdd 1 ⟨0, by omega⟩, Fin.castAdd 0 ⟨0, by omega⟩)).1.1,
          (hlead ⟨0, by omega⟩ ⟨0, by omega⟩).1⟩ : Fin m) = ⟨0, by omega⟩ :=
        Fin.ext (congrArg (fun p ↦ p.1.1) h00)
      have hpos2 : (⟨(σ (Fin.castAdd 1 ⟨0, by omega⟩, Fin.castAdd 0 ⟨0, by omega⟩)).2.1,
          (hlead ⟨0, by omega⟩ ⟨0, by omega⟩).2⟩ : Fin 2) = ⟨0, by omega⟩ :=
        Fin.ext (congrArg (fun p ↦ p.2.1) h00)
      rw [hpos1, hpos2]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
        mul_one]
      exact (hw _).ne'
    obtain ⟨c, hc_ne, hsub_act⟩ :=
      rectExchangeAct_eq_id_of_fixes_origin (by omega) (by omega) hsub_act_ex hsub00
    have hfix_lead : ∀ (i : Fin m) (j : Fin 2),
        σ (Fin.castAdd 1 i, Fin.castAdd 0 j) = (Fin.castAdd 1 i, Fin.castAdd 0 j) := by
      intro i j
      have hval := congrFun (congrFun
        ((restrictLeading_single 1 0 hact hlead i j).symm.trans (hsub_act i j)) i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
        mul_one] at hval
      by_contra hne
      have hnot : ¬((⟨(σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).1.1, (hlead i j).1⟩ : Fin m) = i ∧
          (⟨(σ (Fin.castAdd 1 i, Fin.castAdd 0 j)).2.1, (hlead i j).2⟩ : Fin 2) = j) := by
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1))
          (Fin.ext (by simpa using congrArg Fin.val h2)))
      simp only [hnot, ↓reduceIte, mul_zero] at hval
      exact hc_ne (i, j) hval.symm
    refine isCompOf_of_fixing_perm_rect (by omega) (by omega) hr hw hact hL' fun i j ↦ ?_
    refine Prod.ext ?_ ?_
    · by_cases hi : i.1 < m
      · have hfix := congrArg Prod.fst (hfix_lead ⟨i.1, hi⟩ j)
        have hcast1 : Fin.castAdd 1 ⟨i.1, hi⟩ = i := Fin.ext rfl
        have hcast0 : Fin.castAdd 0 j = j := Fin.ext rfl
        rwa [hcast1, hcast0] at hfix
      · have hi2 := i.2
        rw [show i = ⟨m, by omega⟩ from Fin.ext (by dsimp only; omega)]
        exact hrowm j
    · fin_cases j
      · exact hcol0 i
      · exact hcol1 i

/-- Every linear preserver of `m × n` sign-regular matrices of order `r` (`2 ≤ n < m`, `2 ≤ r`)
is a composition of elementary generators in `srPreserverGen m n`. -/
theorem preserves_isSignRegularOfOrder_rect_of_gt {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    IsCompOf (srPreserverGen m n) L := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact preserves_isSignRegularOfOrder_rect_finTwo (by omega) hr hL
  | succ n hn ih =>
    refine rect_isCompOf_of_corners_fixed_imp (by omega) hnm hr
      (fun {L' σ w} hw hact hL' h00 hmn h0n hm0 ↦ ?_) hL
    obtain ⟨hrow0, hrowm, hcol0, hcoln, hrows, _⟩ :=
      rect_srPreserver_rows_cols (by omega) hnm hr hw hact hL' h00 hmn h0n hm0
    have hsymm_cn := symm_snd_eq_of_perm_snd_eq σ ⟨n, by omega⟩ ⟨n, by omega⟩ hcoln
    have hlead : ∀ (i : Fin m) (j : Fin n),
        (σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).1.1 < m ∧
          (σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).2.1 < n := fun i j ↦ by
      refine ⟨(σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).1.2, ?_⟩
      by_contra hge
      have hlt := (σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).2.2
      have heqn : (σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).2 = ⟨n, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have h1 := hsymm_cn (σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).1
      rw [show ((σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).1, (⟨n, by omega⟩ : Fin (n + 1))) =
        σ (Fin.castAdd 0 i, Fin.castAdd 1 j) from Prod.ext rfl heqn.symm,
        σ.symm_apply_apply] at h1
      have hv := congrArg Fin.val h1; simp at hv; omega
    have hsub_sr := image_restrictLeading_isSignRegularOfOrder 0 1 r hw hact hlead hL'
    have hsub_act_ex :=
      hasRectExchangeAction_of_isCompOf (by omega : m ≠ n) (ih (by omega) hsub_sr)
    have hsub00 : restrictLeading 0 1 L' (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1)
        ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
      rw [restrictLeading_single 0 1 hact hlead]
      have hpos1 : (⟨(σ (Fin.castAdd 0 ⟨0, by omega⟩, Fin.castAdd 1 ⟨0, by omega⟩)).1.1,
          (hlead ⟨0, by omega⟩ ⟨0, by omega⟩).1⟩ : Fin m) = ⟨0, by omega⟩ :=
        Fin.ext (congrArg (fun p ↦ p.1.1) h00)
      have hpos2 : (⟨(σ (Fin.castAdd 0 ⟨0, by omega⟩, Fin.castAdd 1 ⟨0, by omega⟩)).2.1,
          (hlead ⟨0, by omega⟩ ⟨0, by omega⟩).2⟩ : Fin n) = ⟨0, by omega⟩ :=
        Fin.ext (congrArg (fun p ↦ p.2.1) h00)
      rw [hpos1, hpos2]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
        mul_one]
      exact (hw _).ne'
    obtain ⟨c, hc_ne, hsub_act⟩ :=
      rectExchangeAct_eq_id_of_fixes_origin (by omega) (by omega) hsub_act_ex hsub00
    have hfix_lead : ∀ (i : Fin m) (j : Fin n),
        σ (Fin.castAdd 0 i, Fin.castAdd 1 j) = (Fin.castAdd 0 i, Fin.castAdd 1 j) := by
      intro i j
      have hval := congrFun (congrFun
        ((restrictLeading_single 0 1 hact hlead i j).symm.trans (hsub_act i j)) i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
        mul_one] at hval
      by_contra hne
      have hnot : ¬((⟨(σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).1.1, (hlead i j).1⟩ : Fin m) = i ∧
          (⟨(σ (Fin.castAdd 0 i, Fin.castAdd 1 j)).2.1, (hlead i j).2⟩ : Fin n) = j) := by
        rintro ⟨h1, h2⟩
        exact hne (Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1))
          (Fin.ext (by simpa using congrArg Fin.val h2)))
      simp only [hnot, ↓reduceIte, mul_zero] at hval
      exact hc_ne (i, j) hval.symm
    refine isCompOf_of_fixing_perm_rect (by omega) hnm hr hw hact hL' fun i j ↦ ?_
    refine Prod.ext ?_ ?_
    · rw [hrows i j ⟨0, by omega⟩]
      have hfix := congrArg Prod.fst (hfix_lead i ⟨0, by omega⟩)
      have hcast0 : Fin.castAdd 0 i = i := Fin.ext rfl
      have hcast1 : Fin.castAdd 1 (⟨0, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext rfl
      rwa [hcast0, hcast1] at hfix
    · by_cases hj : j.1 < n
      · have hfix := congrArg Prod.snd (hfix_lead i ⟨j.1, hj⟩)
        have hcast0 : Fin.castAdd 0 i = i := Fin.ext rfl
        have hcast1 : Fin.castAdd 1 ⟨j.1, hj⟩ = j := Fin.ext rfl
        rwa [hcast0, hcast1] at hfix
      · have hj2 := j.2
        rw [show j = ⟨n, by omega⟩ from Fin.ext (by dsimp only; omega)]
        exact hcoln i

end MainRectInduction

/-! ### 6. Full rectangular classification (`m ≠ n`) via transposition conjugation -/

section MainRectTheorem

private lemma isSignRegularOfOrder_transpose_iff_rect {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    Aᵀ.IsSignRegularOfOrder r ↔ A.IsSignRegularOfOrder r := by
  have hwith : ∀ (ε : ℕ → ℤˣ) (B : Matrix (Fin m) (Fin n) ℝ),
      B.IsSignRegularOfOrderWith r ε → Bᵀ.IsSignRegularOfOrderWith r ε := by
    intro ε B hB
    rw [Matrix.isSignRegularOfOrderWith_def] at hB ⊢
    intro k hk1 hkr rows cols hrows hcols
    have hsub : Bᵀ.submatrix rows cols = (B.submatrix cols rows)ᵀ := rfl
    rw [hsub, Matrix.det_transpose]
    exact hB hk1 hkr hcols hrows
  constructor
  · intro h
    obtain ⟨ε, hε⟩ := (Matrix.isSignRegularOfOrder_def r Aᵀ).mp h
    refine (Matrix.isSignRegularOfOrder_def r A).mpr ⟨ε, ?_⟩
    have hB : Aᵀᵀ = A := Matrix.transpose_transpose A
    rw [← hB]
    rw [Matrix.isSignRegularOfOrderWith_def] at hε ⊢
    intro k hk1 hkr rows cols hrows hcols
    have hsub : Aᵀᵀ.submatrix rows cols = (Aᵀ.submatrix cols rows)ᵀ := rfl
    rw [hsub, Matrix.det_transpose]
    exact hε hk1 hkr hcols hrows
  · intro h
    obtain ⟨ε, hε⟩ := (Matrix.isSignRegularOfOrder_def r A).mp h
    exact (Matrix.isSignRegularOfOrder_def r Aᵀ).mpr ⟨ε, hwith ε A hε⟩

/-- Every linear preserver of `m × n` sign-regular matrices of order `r` (`2 ≤ m`, `2 ≤ n`,
`m ≠ n`, `2 ≤ r`) is a composition of elementary generators in `srPreserverGen m n`. -/
theorem preserves_isSignRegularOfOrder_rect_of_ne {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hne : m ≠ n) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    IsCompOf (srPreserverGen m n) L := by
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · let e := Matrix.transposeLinearEquiv (Fin m) (Fin n) ℝ ℝ
    let L' : Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin m) ℝ :=
      e.toLinearMap.comp (L.comp e.symm.toLinearMap)
    have hL' : L' '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
      ext B
      constructor
      · rintro ⟨A, hA, rfl⟩
        have hAt : Aᵀ.IsSignRegularOfOrder r :=
          (isSignRegularOfOrder_transpose_iff_rect A).mpr hA
        have hLAt : (L Aᵀ).IsSignRegularOfOrder r := by
          have : L Aᵀ ∈ L '' {X | X.IsSignRegularOfOrder r} := ⟨Aᵀ, hAt, rfl⟩
          rwa [hL] at this
        exact (isSignRegularOfOrder_transpose_iff_rect (L Aᵀ)).mpr hLAt
      · intro hB
        have hBt : Bᵀ ∈ {X : Matrix (Fin m) (Fin n) ℝ | X.IsSignRegularOfOrder r} :=
          (isSignRegularOfOrder_transpose_iff_rect B).mpr hB
        rw [← hL] at hBt
        obtain ⟨A, hA, hLA⟩ := hBt
        refine ⟨Aᵀ, (isSignRegularOfOrder_transpose_iff_rect A).mpr hA, ?_⟩
        change (L Aᵀᵀ)ᵀ = B
        rw [Matrix.transpose_transpose, hLA, Matrix.transpose_transpose]
    have hcomp' : IsCompOf (srPreserverGen n m) L' :=
      preserves_isSignRegularOfOrder_rect_of_gt hm hmn hr hL'
    have hcomp := isCompOf_srPreserverGen_conj_transpose hcomp'
    have hL_eq : ((Matrix.transposeLinearEquiv (Fin n) (Fin m) ℝ ℝ).toLinearMap.comp
        (L'.comp (Matrix.transposeLinearEquiv (Fin n) (Fin m) ℝ ℝ).symm.toLinearMap)) = L := by
      ext A i j
      change ((L Aᵀᵀ)ᵀ)ᵀ i j = L A i j
      rw [Matrix.transpose_transpose, Matrix.transpose_transpose]
    rwa [hL_eq] at hcomp
  · exact preserves_isSignRegularOfOrder_rect_of_gt hn hnm hr hL

/-- Characterization of linear preservers of `m × n` sign-regular matrices of order `r`
(`2 ≤ m`, `2 ≤ n`, `m ≠ n`, `2 ≤ r`). -/
theorem preserves_isSignRegularOfOrder_rect_iff {m n r : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hne : m ≠ n) (hr : 2 ≤ r)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} ↔
      IsCompOf (srPreserverGen m n) L :=
  ⟨preserves_isSignRegularOfOrder_rect_of_ne hm hn hne hr,
   isCompOf_srPreserverGen_image_isSignRegularOfOrder⟩

/-- Characterization of linear preservers of `m × n` sign-regular matrices
(`2 ≤ m`, `2 ≤ n`, `m ≠ n`). -/
theorem preserves_isSignRegular_rect_iff {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hne : m ≠ n)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} ↔
      IsCompOf (srPreserverGen m n) L := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder (min m n)} := by ext A; simp
  rw [heq]
  exact preserves_isSignRegularOfOrder_rect_iff hm hn hne (le_min hm hn) L

end MainRectTheorem

end Papers.arxiv_2408_02428
