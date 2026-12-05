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

public import Papers.arxiv_2408_02428.PreserverGenerators

/-!
# Corner Structure and Rank-One All-Ones Image for Rectangular Sign-Regularity Preservers

Corner-preserving and rank-one structural lemmas for linear preservers of `m × n` sign-regular
matrices of order `r ≥ 2` in the rectangular regime `2 ≤ n < m`:

* `rect_srPreserver_corners`: any positive-monomial preserver maps the four corner positions
  `{(0, 0), (m - 1, n - 1), (0, n - 1), (m - 1, 0)}` into themselves.
* `pairMinor_apply_onesMatrix_eq_zero_rect` and `rank_apply_onesMatrix_eq_one_rect`: any linear
  preserver sends the all-ones matrix `onesMatrix m n` to a rank-one matrix.
* `rect_srPreserver_corner_combos`: opposite corners are mapped to opposite corners.
* `rect_srPreserver_not_transposed_corners`: once `(0, 0)` and `(m - 1, n - 1)` are fixed, the
  remaining two corners `(0, n - 1)` and `(m - 1, 0)` must also be fixed (transposition of the
  anti-diagonal corners is impossible when `n < m`).

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - Proposition `\label{SR_rectangle_S11SmnS1nSm1_elements}` -> `rect_srPreserver_corners`
  - Proposition `\label{Proposition_L(J)_rank_1}` -> `rank_apply_onesMatrix_eq_one_rect`
  - Proposition `\label{SR_rectangle_S11Smn_S1nSm1_combo}` -> `rect_srPreserver_corner_combos`
  - Exclusion of transposed corners (lines 603–617) -> `rect_srPreserver_not_transposed_corners`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Local `2 × 2` minor and monomial-action helpers -/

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

private lemma apply_onesMatrix_eq_weight {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (p : Fin m) (q : Fin n) :
    L (onesMatrix m n) p q = w (σ.symm (p, q)) := by
  rw [monomial_apply_of_single_eq hact, onesMatrix_apply, mul_one]

private lemma apply_onesMatrix_pos {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (p : Fin m) (q : Fin n) :
    0 < L (onesMatrix m n) p q := by
  rw [apply_onesMatrix_eq_weight hact]; exact hw _

private lemma apply_scaleEntry_onesMatrix {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₀ : Fin m) (j₀ : Fin n) (c : ℝ) (p : Fin m) (q : Fin n) :
    L (scaleEntry i₀ j₀ c (onesMatrix m n)) p q =
      if (p, q) = σ (i₀, j₀) then c * L (onesMatrix m n) p q else L (onesMatrix m n) p q := by
  rw [monomial_apply_of_single_eq hact, scaleEntry_apply, onesMatrix_apply,
    apply_onesMatrix_eq_weight hact]
  have hiff : ((σ.symm (p, q)).1 = i₀ ∧ (σ.symm (p, q)).2 = j₀) ↔ (p, q) = σ (i₀, j₀) := by
    rw [← σ.symm_apply_eq, Prod.ext_iff]
  simp only [hiff, mul_one]
  split_ifs <;> ring

private lemma apply_scaleTwoEntries_onesMatrix {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₁ : Fin m) (j₁ : Fin n) (i₂ : Fin m) (j₂ : Fin n) (c : ℝ) (p : Fin m) (q : Fin n) :
    L (scaleTwoEntries i₁ j₁ i₂ j₂ c (onesMatrix m n)) p q =
      if (p, q) = σ (i₁, j₁) ∨ (p, q) = σ (i₂, j₂) then
        c * L (onesMatrix m n) p q
      else L (onesMatrix m n) p q := by
  rw [monomial_apply_of_single_eq hact, scaleTwoEntries_apply, onesMatrix_apply,
    apply_onesMatrix_eq_weight hact]
  have h1 : ((σ.symm (p, q)).1 = i₁ ∧ (σ.symm (p, q)).2 = j₁) ↔ (p, q) = σ (i₁, j₁) := by
    rw [← σ.symm_apply_eq, Prod.ext_iff]
  have h2 : ((σ.symm (p, q)).1 = i₂ ∧ (σ.symm (p, q)).2 = j₂) ↔ (p, q) = σ (i₂, j₂) := by
    rw [← σ.symm_apply_eq, Prod.ext_iff]
  simp only [h1, h2, mul_one]
  split_ifs <;> ring

private lemma apply_scaleRow_onesMatrix {m n : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₀ : Fin m) (c : ℝ) (p : Fin m) (q : Fin n) :
    L (scaleRow i₀ c (onesMatrix m n)) p q =
      if (σ.symm (p, q)).1 = i₀ then c * L (onesMatrix m n) p q else L (onesMatrix m n) p q := by
  rw [monomial_apply_of_single_eq hact, scaleRow_apply, onesMatrix_apply,
    apply_onesMatrix_eq_weight hact]
  simp only [mul_one]
  split_ifs <;> ring

private lemma leftExchangeLin_single {m n : ℕ} (i : Fin m) (j : Fin n) :
    leftExchangeLin m n (Matrix.single i j (1 : ℝ)) = Matrix.single (Fin.rev i) j 1 := by
  ext a b; simp [Matrix.single_apply, Fin.rev_eq_iff]

private lemma rightExchangeLin_single {m n : ℕ} (i : Fin m) (j : Fin n) :
    rightExchangeLin m n (Matrix.single i j (1 : ℝ)) = Matrix.single i (Fin.rev j) 1 := by
  ext a b; simp [Matrix.single_apply, Fin.rev_eq_iff]

private lemma fin_rev_eq_of_corner_ne {k : ℕ} {a b : Fin k}
    (ha : a.1 = 0 ∨ a.1 = k - 1) (hb : b.1 = 0 ∨ b.1 = k - 1) (hne : a ≠ b) :
    b = Fin.rev a := by
  ext
  simp only [Fin.val_rev]
  have hne' : a.1 ≠ b.1 := fun h ↦ hne (Fin.ext h)
  omega

end Helpers

/-! ### 2. Corners map to corners -/

section Corners

/-- A positive-monomial linear preserver of `m × n` sign-regular matrices of order `r ≥ 2`
(`2 ≤ n < m`) maps each of the four corner positions to a corner position. -/
theorem rect_srPreserver_corners {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    {i₀ : Fin m} {j₀ : Fin n}
    (hi₀ : i₀.1 = 0 ∨ i₀.1 = m - 1) (hj₀ : j₀.1 = 0 ∨ j₀.1 = n - 1) :
    ((σ (i₀, j₀)).1.1 = 0 ∨ (σ (i₀, j₀)).1.1 = m - 1) ∧
      ((σ (i₀, j₀)).2.1 = 0 ∨ (σ (i₀, j₀)).2.1 = n - 1) := by
  set p := (σ (i₀, j₀)).1
  set q := (σ (i₀, j₀)).2
  have hσ_eq : σ (i₀, j₀) = (p, q) := rfl
  set Y := L (onesMatrix m n)
  have hY : ∀ a b, 0 < Y a b := apply_onesMatrix_pos hw hact
  have hAc : ∀ c : ℝ, 0 < c → (L (scaleEntry i₀ j₀ c (onesMatrix m n))).IsSignRegularOfOrder r :=
    fun c hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
      (isSignRegular_scaleEntry_corner_onesMatrix (by omega) hn hi₀ hj₀ hc)
  constructor
  · by_contra hrow
    have hp0 : (⟨0, by omega⟩ : Fin m) < p := by
      change 0 < p.1; omega
    have hpm : p < ⟨m - 1, by omega⟩ := by
      change p.1 < m - 1; omega
    let q' : Fin n := if q.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hqq' : q ≠ q' := by
      intro heq; dsimp [q'] at heq; split_ifs at heq with hq0
      · have := congrArg Fin.val heq; simp at this; omega
      · exact hq0 (congrArg Fin.val heq)
    rcases lt_or_gt_of_ne hqq' with hlt | hgt
    · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hY p q) (hY ⟨m - 1, by omega⟩ q'))
        (mul_pos (hY p q') (hY ⟨m - 1, by omega⟩ q))
        (mul_pos (hY ⟨0, by omega⟩ q') (hY p q))
        (mul_pos (hY ⟨0, by omega⟩ q) (hY p q'))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
        hpm hlt hp0 hlt ?_ ?_
      · simp only [apply_scaleEntry_onesMatrix hact, hσ_eq, Prod.mk.injEq, and_true,
          hpm.ne', hlt.ne', and_false, ↓reduceIte]
        linarith
      · simp only [apply_scaleEntry_onesMatrix hact, hσ_eq, Prod.mk.injEq, and_true,
          hp0.ne, hlt.ne', and_false, ↓reduceIte]
        linarith
    · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hY ⟨0, by omega⟩ q') (hY p q))
        (mul_pos (hY ⟨0, by omega⟩ q) (hY p q'))
        (mul_pos (hY p q) (hY ⟨m - 1, by omega⟩ q'))
        (mul_pos (hY p q') (hY ⟨m - 1, by omega⟩ q))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
        hp0 hgt hpm hgt ?_ ?_
      · simp only [apply_scaleEntry_onesMatrix hact, hσ_eq, Prod.mk.injEq, and_true,
          hp0.ne, hgt.ne, and_false, ↓reduceIte]
        linarith
      · simp only [apply_scaleEntry_onesMatrix hact, hσ_eq, Prod.mk.injEq, and_true,
          hpm.ne', hgt.ne, and_false, ↓reduceIte]
        linarith
  · by_contra hcol
    have hq0 : (⟨0, by omega⟩ : Fin n) < q := by
      change 0 < q.1; omega
    have hqn : q < ⟨n - 1, by omega⟩ := by
      change q.1 < n - 1; omega
    let p' : Fin m := if p.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hpp' : p ≠ p' := by
      intro heq; dsimp [p'] at heq; split_ifs at heq with hp0
      · have := congrArg Fin.val heq; simp at this; omega
      · exact hp0 (congrArg Fin.val heq)
    rcases lt_or_gt_of_ne hpp' with hlt | hgt
    · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hY p q) (hY p' ⟨n - 1, by omega⟩))
        (mul_pos (hY p ⟨n - 1, by omega⟩) (hY p' q))
        (mul_pos (hY p q) (hY p' ⟨0, by omega⟩))
        (mul_pos (hY p ⟨0, by omega⟩) (hY p' q))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
        hlt hqn hlt hq0 ?_ ?_
      · simp only [apply_scaleEntry_onesMatrix hact, hσ_eq, Prod.mk.injEq,
          hlt.ne', hqn.ne', false_and, and_false, ↓reduceIte]
        linarith
      · simp only [apply_scaleEntry_onesMatrix hact, hσ_eq, Prod.mk.injEq,
          hlt.ne', hq0.ne, false_and, and_false, ↓reduceIte]
        linarith
    · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hY p' ⟨0, by omega⟩) (hY p q))
        (mul_pos (hY p' q) (hY p ⟨0, by omega⟩))
        (mul_pos (hY p' ⟨n - 1, by omega⟩) (hY p q))
        (mul_pos (hY p' q) (hY p ⟨n - 1, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
        hgt hq0 hgt hqn ?_ ?_
      · simp only [apply_scaleEntry_onesMatrix hact, hσ_eq, Prod.mk.injEq,
          hgt.ne, hq0.ne, false_and, and_false, ↓reduceIte]
        linarith
      · simp only [apply_scaleEntry_onesMatrix hact, hσ_eq, Prod.mk.injEq,
          hgt.ne, hqn.ne', false_and, and_false, ↓reduceIte]
        linarith

private lemma rect_srPreserver_symm_corners {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    {p : Fin m} {q : Fin n}
    (hp : p.1 = 0 ∨ p.1 = m - 1) (hq : q.1 = 0 ∨ q.1 = n - 1) :
    ((σ.symm (p, q)).1.1 = 0 ∨ (σ.symm (p, q)).1.1 = m - 1) ∧
      ((σ.symm (p, q)).2.1 = 0 ∨ (σ.symm (p, q)).2.1 = n - 1) := by
  let C : Finset (Fin m × Fin n) :=
    Finset.univ.filter fun u ↦ (u.1.1 = 0 ∨ u.1.1 = m - 1) ∧ (u.2.1 = 0 ∨ u.2.1 = n - 1)
  have hsub : C.image σ ⊆ C := by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hu1, hu2⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      rect_srPreserver_corners hn hnm hr hw hact hL hu1 hu2⟩
  have heq : C.image σ = C :=
    Finset.eq_of_subset_of_card_le hsub (Finset.card_image_of_injective C σ.injective).ge
  have hmem : (p, q) ∈ C.image σ := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, hq⟩
  obtain ⟨u, hu, hσu⟩ := Finset.mem_image.mp hmem
  have hus : σ.symm (p, q) = u := σ.symm_apply_eq.mpr hσu.symm
  rw [hus]
  exact (Finset.mem_filter.mp hu).2

end Corners

/-! ### 3. Rank one of `L (onesMatrix m n)` -/

section RankOne

/-- Every `2 × 2` minor of `L (onesMatrix m n)` vanishes when `L` is a positive-monomial linear
preserver of `m × n` sign-regular matrices of order `r ≥ 2` (`2 ≤ n < m`). -/
theorem pairMinor_apply_onesMatrix_eq_zero_rect {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    ∀ i₁ i₂ j₁ j₂,
      L (onesMatrix m n) i₁ j₁ * L (onesMatrix m n) i₂ j₂ =
        L (onesMatrix m n) i₁ j₂ * L (onesMatrix m n) i₂ j₁ := by
  set Y := L (onesMatrix m n)
  have hY : ∀ a b, 0 < Y a b := apply_onesMatrix_pos hw hact
  -- Step 1: all 2×2 minors in rows `1..m-1` vanish by scaling the preimage of `(0, 0)`.
  have htail : ∀ {i₁ i₂ : Fin m} {j₁ j₂ : Fin n},
      0 < i₁.1 → i₁ < i₂ → j₁ < j₂ → Y i₁ j₁ * Y i₂ j₂ = Y i₁ j₂ * Y i₂ j₁ := by
    intro i₁ i₂ j₁ j₂ hi₁_pos hi hj
    set u₀ := σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hu₀ := rect_srPreserver_symm_corners hn hnm hr hw hact hL
      (p := ⟨0, by omega⟩) (q := ⟨0, by omega⟩) (Or.inl rfl) (Or.inl rfl)
    have hσu₀ : σ (u₀.1, u₀.2) = (⟨0, by omega⟩, ⟨0, by omega⟩) := by
      simp [u₀]
    have hAc : ∀ c : ℝ, 0 < c →
        (L (scaleEntry u₀.1 u₀.2 c (onesMatrix m n))).IsSignRegularOfOrder r :=
      fun c hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
        (isSignRegular_scaleEntry_corner_onesMatrix (by omega) hn hu₀.1 hu₀.2 hc)
    have hi₁_ne : i₁ ≠ ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; simp at this; omega
    have hi₂_ne : i₂ ≠ ⟨0, by omega⟩ := fun h ↦ by
      have h1 : i₁.1 < i₂.1 := hi; have := congrArg Fin.val h; simp at this; omega
    have h01m : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := by change 0 < 1; omega
    have h01n : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by change 0 < 1; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let c := (Y ⟨0, by omega⟩ ⟨1, by omega⟩ * Y ⟨1, by omega⟩ ⟨0, by omega⟩ + 1) /
        (Y ⟨0, by omega⟩ ⟨0, by omega⟩ * Y ⟨1, by omega⟩ ⟨1, by omega⟩)
      have hc : 0 < c := div_pos
        (by nlinarith [hY ⟨0, by omega⟩ ⟨1, by omega⟩, hY ⟨1, by omega⟩ ⟨0, by omega⟩])
        (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY ⟨1, by omega⟩ ⟨1, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc) h01m h01n hi hj ?_ ?_
      · simp only [apply_scaleEntry_onesMatrix hact, hσu₀, Prod.mk.injEq, and_true,
          h01m.ne', h01n.ne', and_false, ↓reduceIte]
        have hden : Y ⟨0, by omega⟩ ⟨0, by omega⟩ * Y ⟨1, by omega⟩ ⟨1, by omega⟩ ≠ 0 :=
          (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY ⟨1, by omega⟩ ⟨1, by omega⟩)).ne'
        have hmul : c * Y ⟨0, by omega⟩ ⟨0, by omega⟩ * Y ⟨1, by omega⟩ ⟨1, by omega⟩ =
            Y ⟨0, by omega⟩ ⟨1, by omega⟩ * Y ⟨1, by omega⟩ ⟨0, by omega⟩ + 1 := by
          dsimp [c]; rw [mul_assoc, div_mul_cancel₀ _ hden]
        linarith
      · simp only [apply_scaleEntry_onesMatrix hact, hσu₀, Prod.mk.injEq, hi₁_ne, hi₂_ne,
          false_and, ↓reduceIte]
        linarith
    · obtain ⟨c, hc, hneg⟩ := exists_pos_mul_sub_neg
        (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY ⟨1, by omega⟩ ⟨1, by omega⟩))
        (mul_pos (hY ⟨0, by omega⟩ ⟨1, by omega⟩) (hY ⟨1, by omega⟩ ⟨0, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc) hi hj h01m h01n ?_ ?_
      · simp only [apply_scaleEntry_onesMatrix hact, hσu₀, Prod.mk.injEq, hi₁_ne, hi₂_ne,
          false_and, ↓reduceIte]
        linarith
      · simp only [apply_scaleEntry_onesMatrix hact, hσu₀, Prod.mk.injEq, and_true,
          h01m.ne', h01n.ne', and_false, ↓reduceIte]
        linarith
  -- Step 2: all 2×2 minors in rows `0..m-2` vanish by scaling the preimage of `(m - 1, n - 1)`.
  have hinit : ∀ {i₁ i₂ : Fin m} {j₁ j₂ : Fin n},
      i₂.1 < m - 1 → i₁ < i₂ → j₁ < j₂ → Y i₁ j₁ * Y i₂ j₂ = Y i₁ j₂ * Y i₂ j₁ := by
    intro i₁ i₂ j₁ j₂ hi₂_lt hi hj
    set u₁ := σ.symm (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)
    have hu₁ := rect_srPreserver_symm_corners hn hnm hr hw hact hL
      (p := ⟨m - 1, by omega⟩) (q := ⟨n - 1, by omega⟩) (Or.inr rfl) (Or.inr rfl)
    have hσu₁ : σ (u₁.1, u₁.2) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := by
      simp [u₁]
    have hAc : ∀ c : ℝ, 0 < c →
        (L (scaleEntry u₁.1 u₁.2 c (onesMatrix m n))).IsSignRegularOfOrder r :=
      fun c hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
        (isSignRegular_scaleEntry_corner_onesMatrix (by omega) hn hu₁.1 hu₁.2 hc)
    have hi₁_ne : i₁ ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
      have h1 : i₁.1 < i₂.1 := hi; have := congrArg Fin.val h; simp at this; omega
    have hi₂_ne : i₂ ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; simp at this; omega
    have hmlt : (⟨m - 2, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ := by
      change m - 2 < m - 1; omega
    have hnlt : (⟨n - 2, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by
      change n - 2 < n - 1; omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · let c := (Y ⟨m - 2, by omega⟩ ⟨n - 1, by omega⟩ * Y ⟨m - 1, by omega⟩ ⟨n - 2, by omega⟩ + 1) /
        (Y ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩ * Y ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩)
      have hc : 0 < c := div_pos
        (by nlinarith [hY ⟨m - 2, by omega⟩ ⟨n - 1, by omega⟩,
            hY ⟨m - 1, by omega⟩ ⟨n - 2, by omega⟩])
        (mul_pos (hY ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩)
          (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc) hmlt hnlt hi hj ?_ ?_
      · simp only [apply_scaleEntry_onesMatrix hact, hσu₁, Prod.mk.injEq, and_true,
          hmlt.ne, hnlt.ne, and_false, ↓reduceIte]
        have hden : Y ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩ *
            Y ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0 :=
          (mul_pos (hY ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩)
            (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩)).ne'
        have hmul : Y ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩ *
              (c * Y ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩) =
            Y ⟨m - 2, by omega⟩ ⟨n - 1, by omega⟩ * Y ⟨m - 1, by omega⟩ ⟨n - 2, by omega⟩ + 1 := by
          have hrew : Y ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩ *
              (c * Y ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩) =
              c * (Y ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩ *
                Y ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩) := by ring
          rw [hrew]; dsimp [c]; exact div_mul_cancel₀ _ hden
        linarith
      · simp only [apply_scaleEntry_onesMatrix hact, hσu₁, Prod.mk.injEq, hi₁_ne, hi₂_ne,
          false_and, ↓reduceIte]
        linarith
    · obtain ⟨c, hc, hneg⟩ := exists_pos_mul_sub_neg
        (mul_pos (hY ⟨m - 2, by omega⟩ ⟨n - 2, by omega⟩)
          (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩))
        (mul_pos (hY ⟨m - 2, by omega⟩ ⟨n - 1, by omega⟩)
          (hY ⟨m - 1, by omega⟩ ⟨n - 2, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc) hi hj hmlt hnlt ?_ ?_
      · simp only [apply_scaleEntry_onesMatrix hact, hσu₁, Prod.mk.injEq, hi₁_ne, hi₂_ne,
          false_and, ↓reduceIte]
        linarith
      · simp only [apply_scaleEntry_onesMatrix hact, hσu₁, Prod.mk.injEq, and_true,
          hmlt.ne, hnlt.ne, and_false, ↓reduceIte]
        linarith
  -- Step 3: bridge every row to middle row `1` (`0 < 1 < m - 1`).
  let mid : Fin m := ⟨1, by omega⟩
  have hmid : ∀ (i : Fin m) (j₁ j₂ : Fin n), Y i j₁ * Y mid j₂ = Y i j₂ * Y mid j₁ := by
    intro i j₁ j₂
    rcases lt_trichotomy j₁ j₂ with hj | rfl | hj
    · rcases lt_trichotomy i mid with hi | rfl | hi
      · exact hinit (by change 1 < m - 1; omega) hi hj
      · ring
      · have := htail (by change 0 < 1; omega) hi hj; linarith
    · ring
    · rcases lt_trichotomy i mid with hi | rfl | hi
      · have := hinit (by change 1 < m - 1; omega) hi hj; linarith
      · ring
      · have := htail (by change 0 < 1; omega) hi hj; linarith
  intro i₁ i₂ j₁ j₂
  have hden : Y mid j₁ * Y mid j₂ ≠ 0 := (mul_pos (hY mid j₁) (hY mid j₂)).ne'
  apply mul_right_cancel₀ hden
  calc (Y i₁ j₁ * Y i₂ j₂) * (Y mid j₁ * Y mid j₂)
      = (Y i₁ j₁ * Y mid j₂) * (Y i₂ j₂ * Y mid j₁) := by ring
    _ = (Y i₁ j₂ * Y mid j₁) * (Y i₂ j₁ * Y mid j₂) := by
          rw [hmid i₁ j₁ j₂, hmid i₂ j₂ j₁]
    _ = (Y i₁ j₂ * Y i₂ j₁) * (Y mid j₁ * Y mid j₂) := by ring

/-- Any linear preserver `L` of `m × n` sign-regular matrices of order `r ≥ 2` (`2 ≤ n < m`) maps
the all-ones matrix `onesMatrix m n` to a rank-one matrix. -/
theorem rank_apply_onesMatrix_eq_one_rect {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    (L (onesMatrix m n)).rank = 1 := by
  rcases single_image_same_sign_of_preserves_isSignRegularOfOrder (by omega) hL with hnn | hnp
  · obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
      isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder (by omega) (by omega)
        (by omega) hL hnn
    refine (rank_eq_one_iff_mul_eq
      ⟨⟨0, by omega⟩, ⟨0, by omega⟩, (apply_onesMatrix_pos hw hact _ _).ne'⟩).mpr ?_
    exact pairMinor_apply_onesMatrix_eq_zero_rect hn hnm hr hw hact hL
  · let L' := (-LinearMap.id).comp L
    have hL' : L' '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} :=
      (image_isSignRegularOfOrder_neg_comp_iff L).mpr hL
    have hnn' : ∀ i j p q, 0 ≤ L' (Matrix.single i j 1) p q := fun i j p q ↦ by
      change 0 ≤ -(L (Matrix.single i j 1) p q); linarith [hnp i j p q]
    obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
      isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder (by omega) (by omega)
        (by omega) hL' hnn'
    have hmul' := pairMinor_apply_onesMatrix_eq_zero_rect hn hnm hr hw hact hL'
    have hpos' := apply_onesMatrix_pos hw hact (⟨0, by omega⟩ : Fin m) (⟨0, by omega⟩ : Fin n)
    have hnz : L (onesMatrix m n) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
      intro h0
      have : L' (onesMatrix m n) ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by
        change -(L (onesMatrix m n) ⟨0, by omega⟩ ⟨0, by omega⟩) = 0; rw [h0, neg_zero]
      linarith
    refine (rank_eq_one_iff_mul_eq ⟨⟨0, by omega⟩, ⟨0, by omega⟩, hnz⟩).mpr fun i₁ i₂ j₁ j₂ ↦ ?_
    have h := hmul' i₁ i₂ j₁ j₂
    change (-(L (onesMatrix m n) i₁ j₁)) * (-(L (onesMatrix m n) i₂ j₂)) =
      (-(L (onesMatrix m n) i₁ j₂)) * (-(L (onesMatrix m n) i₂ j₁)) at h
    linarith

end RankOne

/-! ### 4. Opposite corners map to opposite corners -/

section CornerCombos

private lemma rect_srPreserver_finTwo_not_botRow_diag {m r : ℕ} (hm : 3 ≤ m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin 2) ℝ}
    {σ : Equiv.Perm (Fin m × Fin 2)} {w : Fin m × Fin 2 → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, 0) = (⟨m - 1, by omega⟩, 0))
    (hm1 : σ (⟨m - 1, by omega⟩, 1) = (⟨m - 1, by omega⟩, 1)) : False := by
  set Y := L (onesMatrix m 2)
  have hY : ∀ a b, 0 < Y a b := apply_onesMatrix_pos hw hact
  have hmul := pairMinor_apply_onesMatrix_eq_zero_rect (by omega : 2 ≤ 2) (by omega : 2 < m)
    hr hw hact hL
  have hc01 := rect_srPreserver_corners (by omega : 2 ≤ 2) (by omega : 2 < m) hr hw hact hL
    (i₀ := ⟨0, by omega⟩) (j₀ := 1) (Or.inl rfl) (Or.inr rfl)
  have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  have h01_row : (σ (⟨0, by omega⟩, 1)).1 = ⟨0, by omega⟩ := by
    ext
    rcases hc01.1 with h0 | hm'
    · exact h0
    · have hfin : (σ (⟨0, by omega⟩, 1)).1 = ⟨m - 1, by omega⟩ := Fin.ext hm'
      rcases hfin2 (σ (⟨0, by omega⟩, 1)).2 with h2 | h2
      · have heq : σ (⟨0, by omega⟩, 1) = σ (⟨0, by omega⟩, 0) := by
          rw [h00]; exact Prod.ext hfin h2
        have := congrArg Prod.snd (σ.injective heq); simp at this
      · have heq : σ (⟨0, by omega⟩, 1) = σ (⟨m - 1, by omega⟩, 1) := by
          rw [hm1]; exact Prod.ext hfin h2
        have := congrArg (fun x ↦ x.1.1) (σ.injective heq); simp at this; omega
  have htop_apply : ∀ (c : ℝ) (p : Fin m) (q : Fin 2),
      L (topRowAsymOnes m c) p q =
        if (p, q) = (⟨m - 1, by omega⟩, 0) then (1 + c) * Y p q
        else if (p, q) = σ (⟨0, by omega⟩, 1) then c * Y p q
        else Y p q := by
    intro c p q
    rw [monomial_apply_of_single_eq hact, topRowAsymOnes_apply]
    have hYpq : w (σ.symm (p, q)) = Y p q := (apply_onesMatrix_eq_weight hact p q).symm
    rw [hYpq]
    have hiff0 : ((σ.symm (p, q)).1.1 = 0 ∧ (σ.symm (p, q)).2 = 0) ↔
        (p, q) = (⟨m - 1, by omega⟩, 0) := by
      rw [← h00, ← Equiv.symm_apply_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) h2
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
    have hiff1 : ((σ.symm (p, q)).1.1 = 0 ∧ (σ.symm (p, q)).2 = 1) ↔
        (p, q) = σ (⟨0, by omega⟩, 1) := by
      rw [← Equiv.symm_apply_eq]
      constructor
      · rintro ⟨h1, h2⟩; exact Prod.ext (Fin.ext h1) h2
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
    by_cases h1 : (σ.symm (p, q)).1.1 = 0
    · rcases hfin2 (σ.symm (p, q)).2 with h2 | h2
      · have hpq : (p, q) = (⟨m - 1, by omega⟩, 0) := hiff0.mp ⟨h1, h2⟩
        simp only [h1, h2, ↓reduceIte]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hpq h]; ring
      · have hpq : (p, q) = σ (⟨0, by omega⟩, 1) := hiff1.mp ⟨h1, h2⟩
        have hne : (p, q) ≠ (⟨m - 1, by omega⟩, 0) := fun h ↦ by
          have := (hiff0.mpr h).2; simp [h2] at this
        have h2ne : (σ.symm (p, q)).2 ≠ 0 := by rw [h2]; decide
        simp only [h1, h2ne, ↓reduceIte]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne,
          ite_eq_left_iff.mpr fun h ↦ absurd hpq h]; ring
    · have hne0 : (p, q) ≠ (⟨m - 1, by omega⟩, 0) := fun h ↦ h1 (hiff0.mpr h).1
      have hne1 : (p, q) ≠ σ (⟨0, by omega⟩, 1) := fun h ↦ h1 (hiff1.mpr h).1
      simp only [h1, ↓reduceIte, mul_one]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne0,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
  have h01m : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := by change 0 < 1; omega
  have h1mm : (⟨1, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ := by change 1 < m - 1; omega
  have h012 : (0 : Fin 2) < 1 := by decide
  have hmul_01 : Y ⟨0, by omega⟩ 0 * Y ⟨1, by omega⟩ 1 =
      Y ⟨0, by omega⟩ 1 * Y ⟨1, by omega⟩ 0 := hmul _ _ 0 1
  have hmul_1m : Y ⟨1, by omega⟩ 0 * Y ⟨m - 1, by omega⟩ 1 =
      Y ⟨1, by omega⟩ 1 * Y ⟨m - 1, by omega⟩ 0 := hmul _ _ 0 1
  rcases hfin2 (σ (⟨0, by omega⟩, 1)).2 with hcol | hcol
  · have hσ01 : σ (⟨0, by omega⟩, 1) = (⟨0, by omega⟩, 0) := Prod.ext h01_row hcol
    have hAc := apply_isSignRegularOfOrder_of_isSignRegular hL
      (isSignRegular_topRowAsymOnes (m := m) (c := 2) (by norm_num))
    refine not_isSignRegularOfOrder_of_opposite_pairMinors hr hAc h01m h012 h1mm h012 ?_ ?_
    · simp only [htop_apply, hσ01, Prod.mk.injEq, h01m.ne', h1mm.ne, h012.ne',
        (lt_trans h01m h1mm).ne, false_and, and_false, ↓reduceIte]
      have hpos := mul_pos (hY ⟨0, by omega⟩ 0) (hY ⟨1, by omega⟩ 1)
      linarith
    · simp only [htop_apply, hσ01, Prod.mk.injEq, h01m.ne', h1mm.ne, h012.ne',
        (lt_trans h01m h1mm).ne', false_and, and_false, ↓reduceIte]
      have hpos := mul_pos (hY ⟨1, by omega⟩ 1) (hY ⟨m - 1, by omega⟩ 0)
      linarith
  · have hσ01 : σ (⟨0, by omega⟩, 1) = (⟨0, by omega⟩, 1) := Prod.ext h01_row hcol
    have hAc := apply_isSignRegularOfOrder_of_isSignRegular hL
      (isSignRegular_topRowAsymOnes (m := m) (c := (1 : ℝ) / 2) (by norm_num))
    refine not_isSignRegularOfOrder_of_opposite_pairMinors hr hAc h01m h012 h1mm h012 ?_ ?_
    · simp only [htop_apply, hσ01, Prod.mk.injEq, h01m.ne', h1mm.ne, h012.ne, h012.ne',
        (lt_trans h01m h1mm).ne, false_and, and_false, ↓reduceIte]
      have hpos := mul_pos (hY ⟨0, by omega⟩ 0) (hY ⟨1, by omega⟩ 1)
      linarith
    · simp only [htop_apply, hσ01, Prod.mk.injEq, h01m.ne', h1mm.ne, h012.ne',
        (lt_trans h01m h1mm).ne', false_and, and_false, ↓reduceIte]
      have hpos := mul_pos (hY ⟨1, by omega⟩ 1) (hY ⟨m - 1, by omega⟩ 0)
      linarith

private lemma rect_srPreserver_diagCorners_opposite {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) =
      (Fin.rev (σ (⟨0, by omega⟩, ⟨0, by omega⟩)).1,
        Fin.rev (σ (⟨0, by omega⟩, ⟨0, by omega⟩)).2) := by
  set p₁ := (σ (⟨0, by omega⟩, ⟨0, by omega⟩)).1
  set q₁ := (σ (⟨0, by omega⟩, ⟨0, by omega⟩)).2
  set p₂ := (σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)).1
  set q₂ := (σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)).2
  have hc₁ := rect_srPreserver_corners hn hnm hr hw hact hL
    (i₀ := ⟨0, by omega⟩) (j₀ := ⟨0, by omega⟩) (Or.inl rfl) (Or.inl rfl)
  have hc₂ := rect_srPreserver_corners hn hnm hr hw hact hL
    (i₀ := ⟨m - 1, by omega⟩) (j₀ := ⟨n - 1, by omega⟩) (Or.inr rfl) (Or.inr rfl)
  have hne : (p₁, q₁) ≠ (p₂, q₂) := fun h ↦ by
    have hinj := σ.injective h
    have := congrArg (fun x ↦ x.1.1) hinj
    simp at this
    omega
  set Y := L (onesMatrix m n)
  have hY : ∀ a b, 0 < Y a b := apply_onesMatrix_pos hw hact
  have hAc : ∀ c : ℝ, 0 < c →
      (L (scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩
        ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ c (onesMatrix m n))).IsSignRegularOfOrder r :=
    fun c hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
      (isSignRegular_scaleTwoEntries_diagCorners_onesMatrix (by omega) hn hc)
  have hqne : q₁ ≠ q₂ := by
    intro hqeq
    have hpne : p₁ ≠ p₂ := fun hpeq ↦ hne (Prod.ext hpeq hqeq)
    have h01m : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := by change 0 < 1; omega
    have h1mm : (⟨1, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ := by change 1 < m - 1; omega
    have h1m_not : ¬((⟨1, by omega⟩ : Fin m).1 = 0 ∨ (⟨1, by omega⟩ : Fin m).1 = m - 1) := by
      simp; omega
    have hpair : ∀ (a : Fin m) (b : Fin n),
        ((a, b) = (p₁, q₁) ∨ (a, b) = (p₂, q₂)) ↔ (a.1 = 0 ∨ a.1 = m - 1) ∧ b = q₁ := by
      intro a b
      rw [← hqeq]
      constructor
      · rintro (h | h)
        · rw [Prod.mk.injEq] at h; exact ⟨by rw [h.1]; exact hc₁.1, h.2⟩
        · rw [Prod.mk.injEq] at h; exact ⟨by rw [h.1]; exact hc₂.1, h.2⟩
      · rintro ⟨ha, rfl⟩
        rcases hc₁.1 with h1 | h1 <;> rcases hc₂.1 with h2 | h2
        · exact absurd (Fin.ext (h1.trans h2.symm)) hpne
        · rcases ha with ha | ha
          · exact Or.inl (Prod.ext (Fin.ext (ha.trans h1.symm)) rfl)
          · exact Or.inr (Prod.ext (Fin.ext (ha.trans h2.symm)) rfl)
        · rcases ha with ha | ha
          · exact Or.inr (Prod.ext (Fin.ext (ha.trans h2.symm)) rfl)
          · exact Or.inl (Prod.ext (Fin.ext (ha.trans h1.symm)) rfl)
        · exact absurd (Fin.ext (h1.trans h2.symm)) hpne
    have hY_apply : ∀ (c : ℝ) (a : Fin m) (b : Fin n),
        L (scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩
          ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ c (onesMatrix m n)) a b =
          if (a.1 = 0 ∨ a.1 = m - 1) ∧ b = q₁ then c * Y a b else Y a b := fun c a b ↦ by
      rw [apply_scaleTwoEntries_onesMatrix hact]
      simp only [show σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (p₁, q₁) from rfl,
        show σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (p₂, q₂) from rfl, hpair]
      rfl
    rcases hc₁.2 with hq0 | hqn
    · have hq0_eq : q₁ = ⟨0, by omega⟩ := Fin.ext hq0
      have h0n : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by change 0 < n - 1; omega
      obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY ⟨1, by omega⟩ ⟨n - 1, by omega⟩))
        (mul_pos (hY ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (hY ⟨1, by omega⟩ ⟨0, by omega⟩))
        (mul_pos (hY ⟨1, by omega⟩ ⟨n - 1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨0, by omega⟩))
        (mul_pos (hY ⟨1, by omega⟩ ⟨0, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
        h01m h0n h1mm h0n ?_ ?_
      · simp only [hY_apply, hq0_eq, h0n.ne', h1m_not, true_or, and_true, and_false, ↓reduceIte]
        linarith
      · simp only [hY_apply, hq0_eq, h0n.ne', h1m_not, or_true, and_true, and_false, ↓reduceIte]
        linarith
    · have hqn_eq : q₁ = ⟨n - 1, by omega⟩ := Fin.ext hqn
      have h0n : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by change 0 < n - 1; omega
      obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hY ⟨1, by omega⟩ ⟨0, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩))
        (mul_pos (hY ⟨1, by omega⟩ ⟨n - 1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨0, by omega⟩))
        (mul_pos (hY ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (hY ⟨1, by omega⟩ ⟨0, by omega⟩))
        (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY ⟨1, by omega⟩ ⟨n - 1, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
        h1mm h0n h01m h0n ?_ ?_
      · simp only [hY_apply, hqn_eq, h0n.ne, h1m_not, or_true, and_true, and_false, ↓reduceIte]
        linarith
      · simp only [hY_apply, hqn_eq, h0n.ne, h1m_not, true_or, and_true, and_false, ↓reduceIte]
        linarith
  have hpne : p₁ ≠ p₂ := by
    intro hpeq
    by_cases hn2 : n = 2
    · subst hn2
      -- Reduce all 4 same-row subcases to `σ (0, 0) = (m - 1, 0), σ (m - 1, 1) = (m - 1, 1)`
      -- via left/right exchange composition on the left.
      let gL : Matrix (Fin m) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin 2) ℝ :=
        if p₁.1 = 0 then leftExchangeLin m 2 else LinearMap.id
      let gR : Matrix (Fin m) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin 2) ℝ :=
        if q₁ = 1 then rightExchangeLin m 2 else LinearMap.id
      let L' := gR.comp (gL.comp L)
      have hL' : L' '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
        have hgL : gL '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
          dsimp [gL]; split_ifs
          · exact image_leftExchangeLin_isSignRegularOfOrder m 2 r
          · simp
        have hgR : gR '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
          dsimp [gR]; split_ifs
          · exact image_rightExchangeLin_isSignRegularOfOrder m 2 r
          · simp
        simp only [L', LinearMap.coe_comp, Set.image_comp, hL, hgL, hgR]
      let eR : Equiv.Perm (Fin m) := if p₁.1 = 0 then Fin.revPerm else 1
      let eC : Equiv.Perm (Fin 2) := if q₁ = 1 then Fin.revPerm else 1
      let σ' : Equiv.Perm (Fin m × Fin 2) := σ.trans (Equiv.prodCongr eR eC)
      have hact' : ∀ i j, L' (Matrix.single i j 1) =
          w (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 1 := fun i j ↦ by
        simp only [L', LinearMap.comp_apply, hact, map_smul]
        congr 1
        dsimp [gL, gR, σ', eR, eC]
        split_ifs <;> simp [leftExchangeLin_single, rightExchangeLin_single]
      have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
      have h00' : σ' (⟨0, by omega⟩, 0) = (⟨m - 1, by omega⟩, 0) := by
        have h1 : eR p₁ = ⟨m - 1, by omega⟩ := by
          dsimp [eR]; split_ifs with h
          · ext; simp [Fin.val_rev, h]
          · ext; simp only [Equiv.Perm.one_apply]; rcases hc₁.1 with h0 | hm' <;> omega
        have h2 : eC q₁ = 0 := by
          dsimp [eC]; split_ifs with h
          · rw [h]; decide
          · rcases hfin2 q₁ with hq | hq
            · simp [hq]
            · exact absurd hq h
        exact Prod.ext h1 h2
      have hm1' : σ' (⟨m - 1, by omega⟩, 1) = (⟨m - 1, by omega⟩, 1) := by
        have h1 : eR p₂ = ⟨m - 1, by omega⟩ := by
          rw [← hpeq]; dsimp [eR]; split_ifs with h
          · ext; simp [Fin.val_rev, h]
          · ext; simp only [Equiv.Perm.one_apply]; rcases hc₁.1 with h0 | hm' <;> omega
        have h2 : eC q₂ = 1 := by
          dsimp [eC]; split_ifs with h
          · rcases hfin2 q₂ with hq | hq
            · rw [hq]; decide
            · exact absurd (h.trans hq.symm) hqne
          · rcases hfin2 q₁ with hq1 | hq1 <;> rcases hfin2 q₂ with hq2 | hq2
            · exact absurd (hq1.trans hq2.symm) hqne
            · simp [hq2]
            · exact absurd hq1 h
            · exact absurd hq1 h
        exact Prod.ext h1 h2
      exact rect_srPreserver_finTwo_not_botRow_diag (by omega) hr hw hact' hL' h00' hm1'
    · -- `3 ≤ n`: use `scaleTwoEntries` on columns `0, 1, n - 1`
      have h01n : (⟨0, by omega⟩ : Fin n) < ⟨1, by omega⟩ := by change 0 < 1; omega
      have h1nn : (⟨1, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by change 1 < n - 1; omega
      have h1n_not : ¬((⟨1, by omega⟩ : Fin n).1 = 0 ∨ (⟨1, by omega⟩ : Fin n).1 = n - 1) := by
        simp; omega
      have hpair : ∀ (a : Fin m) (b : Fin n),
          ((a, b) = (p₁, q₁) ∨ (a, b) = (p₂, q₂)) ↔ a = p₁ ∧ (b.1 = 0 ∨ b.1 = n - 1) := by
        intro a b
        rw [← hpeq]
        constructor
        · rintro (h | h)
          · rw [Prod.mk.injEq] at h; exact ⟨h.1, by rw [h.2]; exact hc₁.2⟩
          · rw [Prod.mk.injEq] at h; exact ⟨h.1, by rw [h.2]; exact hc₂.2⟩
        · rintro ⟨rfl, hb⟩
          rcases hc₁.2 with h1 | h1 <;> rcases hc₂.2 with h2 | h2
          · exact absurd (Fin.ext (h1.trans h2.symm)) hqne
          · rcases hb with hb | hb
            · exact Or.inl (Prod.ext rfl (Fin.ext (hb.trans h1.symm)))
            · exact Or.inr (Prod.ext rfl (Fin.ext (hb.trans h2.symm)))
          · rcases hb with hb | hb
            · exact Or.inr (Prod.ext rfl (Fin.ext (hb.trans h2.symm)))
            · exact Or.inl (Prod.ext rfl (Fin.ext (hb.trans h1.symm)))
          · exact absurd (Fin.ext (h1.trans h2.symm)) hqne
      have hY_apply : ∀ (c : ℝ) (a : Fin m) (b : Fin n),
          L (scaleTwoEntries ⟨0, by omega⟩ ⟨0, by omega⟩
            ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩ c (onesMatrix m n)) a b =
            if a = p₁ ∧ (b.1 = 0 ∨ b.1 = n - 1) then c * Y a b else Y a b := fun c a b ↦ by
        rw [apply_scaleTwoEntries_onesMatrix hact]
        simp only [show σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (p₁, q₁) from rfl,
          show σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (p₂, q₂) from rfl, hpair]
        rfl
      rcases hc₁.1 with hp0 | hpm
      · have hp0_eq : p₁ = ⟨0, by omega⟩ := Fin.ext hp0
        have h0m : (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ := by change 0 < m - 1; omega
        obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
          (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨1, by omega⟩))
          (mul_pos (hY ⟨0, by omega⟩ ⟨1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨0, by omega⟩))
          (mul_pos (hY ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨1, by omega⟩))
          (mul_pos (hY ⟨0, by omega⟩ ⟨1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩))
        refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
          h0m h01n h0m h1nn ?_ ?_
        · simp only [hY_apply, hp0_eq, h0m.ne', h1n_not, true_or, true_and, and_false, false_and,
            ↓reduceIte]
          linarith
        · simp only [hY_apply, hp0_eq, h0m.ne', h1n_not, or_true, true_and, and_false, false_and,
            ↓reduceIte]
          linarith
      · have hpm_eq : p₁ = ⟨m - 1, by omega⟩ := Fin.ext hpm
        have h0m : (⟨0, by omega⟩ : Fin m) < ⟨m - 1, by omega⟩ := by change 0 < m - 1; omega
        obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
          (mul_pos (hY ⟨0, by omega⟩ ⟨1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩))
          (mul_pos (hY ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨1, by omega⟩))
          (mul_pos (hY ⟨0, by omega⟩ ⟨1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨0, by omega⟩))
          (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨1, by omega⟩))
        refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
          h0m h1nn h0m h01n ?_ ?_
        · simp only [hY_apply, hpm_eq, h0m.ne, h1n_not, or_true, true_and, and_false, false_and,
            ↓reduceIte]
          linarith
        · simp only [hY_apply, hpm_eq, h0m.ne, h1n_not, true_or, true_and, and_false, false_and,
            ↓reduceIte]
          linarith
  exact Prod.ext (fin_rev_eq_of_corner_ne hc₁.1 hc₂.1 hpne)
    (fin_rev_eq_of_corner_ne hc₁.2 hc₂.2 hqne)

/-- A positive-monomial linear preserver of `m × n` sign-regular matrices of order `r ≥ 2`
(`2 ≤ n < m`) maps opposite corner pairs to opposite corner pairs. -/
theorem rect_srPreserver_corner_combos {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) =
        (Fin.rev (σ (⟨0, by omega⟩, ⟨0, by omega⟩)).1,
          Fin.rev (σ (⟨0, by omega⟩, ⟨0, by omega⟩)).2) ∧
      σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) =
        (Fin.rev (σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩)).1,
          Fin.rev (σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩)).2) := by
  refine ⟨rect_srPreserver_diagCorners_opposite hn hnm hr hw hact hL, ?_⟩
  let L' := L.comp (rightExchangeLin m n)
  let σ' : Equiv.Perm (Fin m × Fin n) := (Equiv.prodCongr (Equiv.refl (Fin m)) Fin.revPerm).trans σ
  let w' : Fin m × Fin n → ℝ := fun u ↦ w (u.1, Fin.rev u.2)
  have hact' : ∀ i j, L' (Matrix.single i j 1) =
      w' (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 1 := fun i j ↦ by
    simp only [L', LinearMap.comp_apply, rightExchangeLin_single, hact]
    rfl
  have hL' : L' '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
    simp only [L', LinearMap.coe_comp, Set.image_comp,
      image_rightExchangeLin_isSignRegularOfOrder m n r, hL]
  have h := rect_srPreserver_diagCorners_opposite hn hnm hr (w := w') (fun u ↦ hw _) hact' hL'
  have h0_rev : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
    ext; simp [Fin.val_rev]
  have hn_rev : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  simpa [σ', h0_rev, hn_rev] using h

end CornerCombos

/-! ### 5. Exclusion of transposed anti-diagonal corners (`n < m`) -/

section TransposedCorners

/-- When `2 ≤ n < m` and a positive-monomial linear preserver of `IsSignRegularOfOrder r` (`r ≥ 2`)
fixes the two main-diagonal corners `(0, 0)` and `(m - 1, n - 1)`, it must also fix the two
anti-diagonal corners `(0, n - 1)` and `(m - 1, 0)`. -/
theorem rect_srPreserver_not_transposed_corners {m n r : ℕ} (hn : 2 ≤ n) (hnm : n < m)
    (hr : 2 ≤ r) {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin m × Fin n)} {w : Fin m × Fin n → ℝ}
    (hw : ∀ u, 0 < w u)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hmn : σ (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩)) :
    σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧
      σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := by
  have hc0n := rect_srPreserver_corners hn hnm hr hw hact hL
    (i₀ := ⟨0, by omega⟩) (j₀ := ⟨n - 1, by omega⟩) (Or.inl rfl) (Or.inr rfl)
  have hcombo := (rect_srPreserver_corner_combos hn hnm hr hw hact hL).2
  have hne00 : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ≠ (⟨0, by omega⟩, ⟨0, by omega⟩) := fun h ↦ by
    have := congrArg (fun x ↦ x.2.1) (σ.injective (h.trans h00.symm)); simp at this; omega
  have hnemn : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ≠
      (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := fun h ↦ by
    have := congrArg (fun x ↦ x.1.1) (σ.injective (h.trans hmn.symm)); simp at this; omega
  have hcases : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∨
      σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := by
    rcases hc0n.1 with h1 | h1 <;> rcases hc0n.2 with h2 | h2
    · exact absurd (Prod.ext (Fin.ext h1) (Fin.ext h2)) hne00
    · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · exact Or.inr (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · exact absurd (Prod.ext (Fin.ext h1) (Fin.ext h2)) hnemn
  rcases hcases with h0n | h0n_bad
  · refine ⟨h0n, ?_⟩
    rw [hcombo, h0n]
    exact Prod.ext (by ext; simp [Fin.val_rev]) (by ext; simp [Fin.val_rev]; omega)
  · exfalso
    have hm0_bad : σ (⟨m - 1, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by
      rw [hcombo, h0n_bad]
      exact Prod.ext (by ext; simp [Fin.val_rev]; omega) (by ext; simp [Fin.val_rev])
    -- By pigeonhole (`n < m`), some `(j, 0)` is NOT the image of an entry from row `0`.
    have hex : ∃ j : Fin m, (σ.symm (j, ⟨0, by omega⟩)).1 ≠ ⟨0, by omega⟩ := by
      by_contra hall
      push Not at hall
      let f : Fin m → Fin n := fun j ↦ (σ.symm (j, ⟨0, by omega⟩)).2
      have hf : Function.Injective f := fun j₁ j₂ h ↦ by
        have hprod : σ.symm (j₁, ⟨0, by omega⟩) = σ.symm (j₂, ⟨0, by omega⟩) :=
          Prod.ext ((hall j₁).trans (hall j₂).symm) h
        exact congrArg Prod.fst (σ.symm.injective hprod)
      have hcard := Fintype.card_le_of_injective f hf
      simp only [Fintype.card_fin] at hcard
      omega
    obtain ⟨j, hj_ne⟩ := hex
    have hs00 : σ.symm (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) :=
      σ.symm_apply_eq.mpr h00.symm
    have hsm0 : σ.symm (⟨m - 1, by omega⟩, ⟨0, by omega⟩) =
        (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := σ.symm_apply_eq.mpr h0n_bad.symm
    have hs0n : σ.symm (⟨0, by omega⟩, ⟨n - 1, by omega⟩) =
        (⟨m - 1, by omega⟩, ⟨0, by omega⟩) := σ.symm_apply_eq.mpr hm0_bad.symm
    have hsmn : σ.symm (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) =
        (⟨m - 1, by omega⟩, ⟨n - 1, by omega⟩) := σ.symm_apply_eq.mpr hmn.symm
    have hj0 : (⟨0, by omega⟩ : Fin m) < j := by
      have hne0 : j ≠ ⟨0, by omega⟩ := fun h ↦ by
        rw [h] at hj_ne; exact hj_ne (by rw [hs00])
      change 0 < j.1
      have : j.1 ≠ 0 := fun h ↦ hne0 (Fin.ext h)
      omega
    have hjm : j < ⟨m - 1, by omega⟩ := by
      have hnem : j ≠ ⟨m - 1, by omega⟩ := fun h ↦ by
        rw [h] at hj_ne; exact hj_ne (by rw [hsm0])
      change j.1 < m - 1
      have : j.1 ≠ m - 1 := fun h ↦ hnem (Fin.ext h)
      omega
    have h0n_lt : (⟨0, by omega⟩ : Fin n) < ⟨n - 1, by omega⟩ := by change 0 < n - 1; omega
    set Y := L (onesMatrix m n)
    have hY : ∀ a b, 0 < Y a b := apply_onesMatrix_pos hw hact
    have hAc : ∀ c : ℝ, 0 < c →
        (L (scaleRow ⟨0, by omega⟩ c (onesMatrix m n))).IsSignRegularOfOrder r :=
      fun c hc ↦ apply_isSignRegularOfOrder_of_isSignRegular hL
        (isSignRegular_scaleRow_onesMatrix ⟨0, by omega⟩ hc)
    have hne_m0 : (⟨m - 1, by omega⟩ : Fin m) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; omega
    by_cases hα : (σ.symm (j, ⟨n - 1, by omega⟩)).1 = ⟨0, by omega⟩
    · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_sq_mul_sub_opposite_signs
        (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY j ⟨n - 1, by omega⟩))
        (mul_pos (hY ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (hY j ⟨0, by omega⟩))
        (mul_pos (hY j ⟨n - 1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨0, by omega⟩))
        (mul_pos (hY j ⟨0, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
        hj0 h0n_lt hjm h0n_lt ?_ ?_
      · simp only [apply_scaleRow_onesMatrix hact, hs00, hs0n, hj_ne, hα, hne_m0, ↓reduceIte]
        linarith
      · simp only [apply_scaleRow_onesMatrix hact, hsm0, hsmn, hj_ne, hα, hne_m0, ↓reduceIte]
        linarith
    · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hY ⟨0, by omega⟩ ⟨0, by omega⟩) (hY j ⟨n - 1, by omega⟩))
        (mul_pos (hY ⟨0, by omega⟩ ⟨n - 1, by omega⟩) (hY j ⟨0, by omega⟩))
        (mul_pos (hY j ⟨n - 1, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨0, by omega⟩))
        (mul_pos (hY j ⟨0, by omega⟩) (hY ⟨m - 1, by omega⟩ ⟨n - 1, by omega⟩))
      refine not_isSignRegularOfOrder_of_opposite_pairMinors hr (hAc c hc)
        hj0 h0n_lt hjm h0n_lt ?_ ?_
      · simp only [apply_scaleRow_onesMatrix hact, hs00, hs0n, hj_ne, hα, hne_m0, ↓reduceIte]
        linarith
      · simp only [apply_scaleRow_onesMatrix hact, hsm0, hsmn, hj_ne, hα, hne_m0, ↓reduceIte]
        linarith

end TransposedCorners

end Papers.arxiv_2408_02428
