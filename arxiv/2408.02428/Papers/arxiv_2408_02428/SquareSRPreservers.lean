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
# Linear Preservers of Square Sign-Regular Matrices (`n ≥ 3`)

Classification of linear preservers of square `n × n` sign-regular matrices of order `r`
(`3 ≤ n`, `2 ≤ r`), simultaneously covering `SR_2` (`r = 2`), `SR` (`r = n`), and all intermediate
orders `SR_k` (`2 ≤ k ≤ n`):

* Corner invariance (`square_srPreserver_corners`): the four corner matrix units map among
  themselves.
* Opposite-corner pairing (`square_srPreserver_corner_combos`): main-diagonal corners map to
  opposite corners, and anti-diagonal corners map to opposite corners.
* Row and column preservation (`square_srPreserver_rows_cols`): after normalizing the four corners
  via exchange matrices and transposition, the first and last rows/columns are fixed setwise and
  every row (resp. column) maps into some row (resp. column).
* Base case `n = 3`, rank-`1` factorization of `L(J)`, and induction `n → n + 1` via
  `restrictLeading 1 1` and dihedral action normal form, yielding
  `preserves_isSignRegularOfOrder_square_of_three_le`,
  `preserves_isSignRegularOfOrder_square_iff`, and `preserves_isSignRegular_square_iff`.

## Main declarations

* `square_srPreserver_corners`
* `square_srPreserver_corner_combos`
* `square_srPreserver_rows_cols`
* `preserves_isSignRegularOfOrder_square_of_three_le`
* `preserves_isSignRegularOfOrder_square_iff`
* `preserves_isSignRegular_square_iff`

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - Proposition `\label{SR_square_S11SnnS1nSn1_elements}` -> `square_srPreserver_corners`
  - Proposition `\label{SR_square_S11Snn_S1nSn1_combo}` -> `square_srPreserver_corner_combos`
  - Remark `\label{SR_square_S11Snn_wlog}`, `\label{SR_square_S11SnnS1nSn1_wlog}` -> corner
    normalization via `leftExchangeLin`, `rightExchangeLin`, and `castTransposeLin`
  - Proposition `\label{SR_square_firstLast_rowTOrow_colTOcol}` -> `square_srPreserver_rows_cols`
  - Proof of Theorem `\label{D}` `(2) => (3)` for `m = n ≥ 3` and Remark 1.3 ->
    `preserves_isSignRegularOfOrder_square_of_three_le`,
    `preserves_isSignRegularOfOrder_square_iff`, `preserves_isSignRegular_square_iff`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. `2 × 2` minor extraction and monomial entry evaluation helpers -/

section MinorHelpers

private lemma exists_sign_pairMinors_of_isSignRegularOfOrder {m n r : ℕ} (hr : 2 ≤ r)
    {Y : Matrix (Fin m) (Fin n) ℝ} (hY : Y.IsSignRegularOfOrder r) :
    ∃ ε₂ : ℤˣ, ∀ {r₁ r₂ : Fin m} {c₁ c₂ : Fin n}, r₁ < r₂ → c₁ < c₂ →
      0 ≤ (ε₂ : ℝ) * (Y r₁ c₁ * Y r₂ c₂ - Y r₁ c₂ * Y r₂ c₁) := by
  obtain ⟨ε, hε⟩ := hY
  refine ⟨ε 2, fun {r₁ r₂ c₁ c₂} hrlt hclt ↦ ?_⟩
  let rows : Fin 2 → Fin m := fun u ↦ if u = 0 then r₁ else r₂
  let cols : Fin 2 → Fin n := fun v ↦ if v = 0 then c₁ else c₂
  have hrows : StrictMono rows := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [rows]
  have hcols : StrictMono cols := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp_all [cols]
  simpa [det_fin_two, rows, cols] using hε (by omega) hr hrows hcols

private lemma not_opposite_pairMinors_of_isSignRegularOfOrder {m n r : ℕ} (hr : 2 ≤ r)
    {Y : Matrix (Fin m) (Fin n) ℝ} (hY : Y.IsSignRegularOfOrder r)
    {r₁ r₂ : Fin m} {c₁ c₂ : Fin n} (hrlt : r₁ < r₂) (hclt : c₁ < c₂)
    {r₁' r₂' : Fin m} {c₁' c₂' : Fin n} (hrlt' : r₁' < r₂') (hclt' : c₁' < c₂')
    (h1 : 0 < Y r₁ c₁ * Y r₂ c₂ - Y r₁ c₂ * Y r₂ c₁)
    (h2 : Y r₁' c₁' * Y r₂' c₂' - Y r₁' c₂' * Y r₂' c₁' < 0) : False := by
  obtain ⟨ε₂, hε₂⟩ := exists_sign_pairMinors_of_isSignRegularOfOrder hr hY
  exact not_exists_unit_sign_of_mul_neg (mul_neg_of_pos_of_neg h1 h2)
    ⟨ε₂, hε₂ hrlt hclt, hε₂ hrlt' hclt'⟩

private lemma apply_scaleEntry_onesMatrix {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₀ j₀ : Fin n) (c : ℝ) (p q : Fin n) :
    L (scaleEntry i₀ j₀ c (onesMatrix n n)) p q =
      if (p, q) = σ (i₀, j₀) then c * w (σ.symm (p, q)) else w (σ.symm (p, q)) := by
  rw [monomial_apply_of_single_eq hact]
  simp only [scaleEntry_apply, onesMatrix_apply, mul_one]
  have hiff : ((σ.symm (p, q)).1 = i₀ ∧ (σ.symm (p, q)).2 = j₀) ↔ (p, q) = σ (i₀, j₀) := by
    rw [← σ.symm_apply_eq, Prod.ext_iff]
  simp only [hiff]
  split_ifs <;> ring

private lemma apply_scaleTwoEntries_onesMatrix {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₁ j₁ i₂ j₂ : Fin n) (c : ℝ) (p q : Fin n) :
    L (scaleTwoEntries i₁ j₁ i₂ j₂ c (onesMatrix n n)) p q =
      if (p, q) = σ (i₁, j₁) ∨ (p, q) = σ (i₂, j₂) then
        c * w (σ.symm (p, q))
      else w (σ.symm (p, q)) := by
  rw [monomial_apply_of_single_eq hact]
  simp only [scaleTwoEntries_apply, onesMatrix_apply, mul_one]
  have hiff : (((σ.symm (p, q)).1 = i₁ ∧ (σ.symm (p, q)).2 = j₁) ∨
      ((σ.symm (p, q)).1 = i₂ ∧ (σ.symm (p, q)).2 = j₂)) ↔
      ((p, q) = σ (i₁, j₁) ∨ (p, q) = σ (i₂, j₂)) := by
    simp only [← σ.symm_apply_eq, Prod.ext_iff]
  simp only [hiff]
  split_ifs <;> ring

private lemma apply_scaleRow_onesMatrix {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (i₀ : Fin n) (c : ℝ) (p q : Fin n) :
    L (scaleRow i₀ c (onesMatrix n n)) p q =
      if (σ.symm (p, q)).1 = i₀ then c * w (σ.symm (p, q)) else w (σ.symm (p, q)) := by
  rw [monomial_apply_of_single_eq hact]
  simp only [scaleRow_apply, onesMatrix_apply, mul_one]
  split_ifs <;> ring

private lemma perm_fst_eq_of_symm_fst_eq {n : ℕ} (σ : Equiv.Perm (Fin n × Fin n))
    (r₁ r₂ : Fin n) (h : ∀ j, (σ.symm (r₂, j)).1 = r₁) : ∀ j, (σ (r₁, j)).1 = r₂ := by
  let f : Fin n → Fin n := fun j ↦ (σ.symm (r₂, j)).2
  have hf_inj : Function.Injective f := fun j₁ j₂ heq ↦
    congrArg Prod.snd (σ.symm.injective (Prod.ext ((h j₁).trans (h j₂).symm) heq))
  intro j
  obtain ⟨k, hk⟩ := (Finite.injective_iff_surjective.mp hf_inj) j
  have hsymm : σ.symm (r₂, k) = (r₁, j) := Prod.ext (h k) hk
  have hσ : σ (r₁, j) = (r₂, k) := by rw [← hsymm, σ.apply_symm_apply]
  exact congrArg Prod.fst hσ

private lemma symm_fst_eq_of_perm_fst_eq {n : ℕ} (σ : Equiv.Perm (Fin n × Fin n))
    (r₁ r₂ : Fin n) (h : ∀ j, (σ (r₁, j)).1 = r₂) : ∀ j, (σ.symm (r₂, j)).1 = r₁ := by
  simpa using perm_fst_eq_of_symm_fst_eq σ.symm r₂ r₁ h

private lemma isCompOf_of_left_comp_involution {n : ℕ}
    {g L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hg : IsCompOf (srPreserverGen n n) g) (hinv : g.comp g = LinearMap.id)
    (hcomp : IsCompOf (srPreserverGen n n) (g.comp L)) :
    IsCompOf (srPreserverGen n n) L := by
  have heq : L = g.comp (g.comp L) := by rw [← LinearMap.comp_assoc, hinv, LinearMap.id_comp]
  rw [heq]; exact hg.comp hcomp

private lemma image_comp_eq_of_mem_gen {n r : ℕ}
    {g L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hg : g ∈ srPreserverGen n n)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    (g.comp L) '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
  rw [LinearMap.coe_comp, Set.image_comp, hL]
  exact isCompOf_srPreserverGen_image_isSignRegularOfOrder (IsCompOf.single hg)

private lemma image_conj_eq_of_mem_gen {n r : ℕ}
    {g L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hg : g ∈ srPreserverGen n n)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    (g.comp (L.comp g)) '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} := by
  have hg_img := isCompOf_srPreserverGen_image_isSignRegularOfOrder (r := r) (IsCompOf.single hg)
  rw [LinearMap.coe_comp, Set.image_comp, LinearMap.coe_comp, Set.image_comp, hg_img, hL, hg_img]

private lemma isSignRegularOfOrder_apply_of_image_eq {m n r : ℕ}
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : A.IsSignRegularOfOrder r) :
    (L A).IsSignRegularOfOrder r := by
  have hmem : L A ∈ L '' {A | A.IsSignRegularOfOrder r} := Set.mem_image_of_mem L hA
  rwa [hL] at hmem

private lemma fin_zero_lt_of_ne {n : ℕ} (hn : 1 ≤ n) {k : Fin n} (hk : k ≠ ⟨0, by omega⟩) :
    (⟨0, by omega⟩ : Fin n) < k :=
  Fin.lt_def.mpr (by dsimp only; have : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h); omega)

end MinorHelpers

/-! ### 2. Corner invariance and opposite-corner pairing -/

section CornerPropositions

/-- For a square positive-monomial `SR_r`-preserver (`3 ≤ n`, `2 ≤ r`), each of the four corner
matrix units maps to one of the four corner matrix units. -/
theorem square_srPreserver_corners {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    {i₀ j₀ : Fin n} (hi₀ : i₀.1 = 0 ∨ i₀.1 = n - 1) (hj₀ : j₀.1 = 0 ∨ j₀.1 = n - 1) :
    ((σ (i₀, j₀)).1.1 = 0 ∨ (σ (i₀, j₀)).1.1 = n - 1) ∧
      ((σ (i₀, j₀)).2.1 = 0 ∨ (σ (i₀, j₀)).2.1 = n - 1) := by
  let f0 : Fin n := ⟨0, by omega⟩
  let fl : Fin n := ⟨n - 1, by omega⟩
  set p := (σ (i₀, j₀)).1 with hp_def
  set q := (σ (i₀, j₀)).2 with hq_def
  have hσ_eq : σ (i₀, j₀) = (p, q) := Prod.ext hp_def.symm hq_def.symm
  let y : Fin n → Fin n → ℝ := fun a b ↦ w (σ.symm (a, b))
  have hy : ∀ a b, 0 < y a b := fun a b ↦ hw _
  have hY : ∀ {c : ℝ}, 0 < c → (L (scaleEntry i₀ j₀ c (onesMatrix n n))).IsSignRegularOfOrder r :=
    fun {c} hc ↦ isSignRegularOfOrder_apply_of_image_eq hL
      ((isSignRegular_scaleEntry_corner_onesMatrix (by omega) (by omega) hi₀ hj₀ hc).ofOrder r)
  have hEval : ∀ c a b, L (scaleEntry i₀ j₀ c (onesMatrix n n)) a b =
      if (a, b) = (p, q) then c * y a b else y a b := fun c a b ↦ by
    rw [apply_scaleEntry_onesMatrix hact, hσ_eq]
  constructor
  · by_contra hnot
    have hp0 : f0 < p := Fin.lt_def.mpr (by dsimp only [f0]; omega)
    have hpl : p < fl := Fin.lt_def.mpr (by dsimp only [fl]; have := p.2; omega)
    by_cases hql : q < fl
    · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hy p q) (hy fl fl)) (mul_pos (hy p fl) (hy fl q))
        (mul_pos (hy f0 fl) (hy p q)) (mul_pos (hy f0 q) (hy p fl))
      refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) hpl hql hp0 hql ?_ ?_
      · simp only [hEval, Prod.mk.injEq, hpl.ne', hql.ne', and_self, and_false, false_and,
          ↓reduceIte]; linarith
      · simp only [hEval, Prod.mk.injEq, hp0.ne, hql.ne', and_self, and_false, false_and,
          ↓reduceIte]; linarith
    · have hq0 : f0 < q :=
        Fin.lt_def.mpr (by dsimp only [f0]; have : n - 1 ≤ q.1 := Nat.not_lt.mp hql; omega)
      obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hy f0 f0) (hy p q)) (mul_pos (hy f0 q) (hy p f0))
        (mul_pos (hy p q) (hy fl f0)) (mul_pos (hy p f0) (hy fl q))
      refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) hp0 hq0 hpl hq0 ?_ ?_
      · simp only [hEval, Prod.mk.injEq, hp0.ne, hq0.ne, and_self, and_false, false_and,
          ↓reduceIte]; linarith
      · simp only [hEval, Prod.mk.injEq, hpl.ne', hq0.ne, and_self, and_false, false_and,
          ↓reduceIte]; linarith
  · by_contra hnot
    have hq0 : f0 < q := Fin.lt_def.mpr (by dsimp only [f0]; omega)
    have hql : q < fl := Fin.lt_def.mpr (by dsimp only [fl]; have := q.2; omega)
    by_cases hpl : p < fl
    · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hy p q) (hy fl fl)) (mul_pos (hy p fl) (hy fl q))
        (mul_pos (hy p q) (hy fl f0)) (mul_pos (hy p f0) (hy fl q))
      refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) hpl hql hpl hq0 ?_ ?_
      · simp only [hEval, Prod.mk.injEq, hpl.ne', hql.ne', and_self, and_false, false_and,
          ↓reduceIte]; linarith
      · simp only [hEval, Prod.mk.injEq, hpl.ne', hq0.ne, and_self, and_false, false_and,
          ↓reduceIte]; linarith
    · have hp0 : f0 < p :=
        Fin.lt_def.mpr (by dsimp only [f0]; have : n - 1 ≤ p.1 := Nat.not_lt.mp hpl; omega)
      obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hy f0 f0) (hy p q)) (mul_pos (hy f0 q) (hy p f0))
        (mul_pos (hy f0 fl) (hy p q)) (mul_pos (hy f0 q) (hy p fl))
      refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) hp0 hq0 hp0 hql ?_ ?_
      · simp only [hEval, Prod.mk.injEq, hp0.ne, hq0.ne, and_self, and_false, false_and,
          ↓reduceIte]; linarith
      · simp only [hEval, Prod.mk.injEq, hp0.ne, hql.ne', and_self, and_false, false_and,
          ↓reduceIte]; linarith

private lemma opposite_corners_of_scaleTwoEntries {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    {i₁ j₁ i₂ j₂ : Fin n} (hne : (i₁, j₁) ≠ (i₂, j₂))
    (hc1 : ((σ (i₁, j₁)).1.1 = 0 ∨ (σ (i₁, j₁)).1.1 = n - 1) ∧
      ((σ (i₁, j₁)).2.1 = 0 ∨ (σ (i₁, j₁)).2.1 = n - 1))
    (hc2 : ((σ (i₂, j₂)).1.1 = 0 ∨ (σ (i₂, j₂)).1.1 = n - 1) ∧
      ((σ (i₂, j₂)).2.1 = 0 ∨ (σ (i₂, j₂)).2.1 = n - 1))
    (hY : ∀ {c : ℝ}, 0 < c →
      (L (scaleTwoEntries i₁ j₁ i₂ j₂ c (onesMatrix n n))).IsSignRegularOfOrder r) :
    (σ (i₁, j₁)).1 ≠ (σ (i₂, j₂)).1 ∧ (σ (i₁, j₁)).2 ≠ (σ (i₂, j₂)).2 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let fl : Fin n := ⟨n - 1, by omega⟩
  have h01 : f0 < f1 := Fin.lt_def.mpr (by dsimp only [f0, f1]; omega)
  have h1l : f1 < fl := Fin.lt_def.mpr (by dsimp only [f1, fl]; omega)
  let y : Fin n → Fin n → ℝ := fun a b ↦ w (σ.symm (a, b))
  have hy : ∀ a b, 0 < y a b := fun a b ↦ hw _
  set u := σ (i₁, j₁) with hu_def
  set v := σ (i₂, j₂) with hv_def
  have huv_ne : u ≠ v := fun h ↦ hne (σ.injective h)
  have hEval : ∀ c a b, L (scaleTwoEntries i₁ j₁ i₂ j₂ c (onesMatrix n n)) a b =
      if (a, b) = u ∨ (a, b) = v then c * y a b else y a b := fun c a b ↦ by
    rw [apply_scaleTwoEntries_onesMatrix hact, ← hu_def, ← hv_def]
  have hu1 : u.1 = f0 ∨ u.1 = fl := hc1.1.imp Fin.ext Fin.ext
  have hu2 : u.2 = f0 ∨ u.2 = fl := hc1.2.imp Fin.ext Fin.ext
  have hv1 : v.1 = f0 ∨ v.1 = fl := hc2.1.imp Fin.ext Fin.ext
  have hv2 : v.2 = f0 ∨ v.2 = fl := hc2.2.imp Fin.ext Fin.ext
  constructor
  · intro heq1
    have hneq2 : u.2 ≠ v.2 := fun h2 ↦ huv_ne (Prod.ext heq1 h2)
    have hcols : (u.2 = f0 ∧ v.2 = fl) ∨ (u.2 = fl ∧ v.2 = f0) := by
      rcases hu2 with h1 | h1 <;> rcases hv2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hneq2
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hneq2
    rcases hu1 with hr0 | hrl
    · have hset : ∀ a b, ((a, b) = u ∨ (a, b) = v) ↔ a = f0 ∧ (b = f0 ∨ b = fl) := fun a b ↦ by
        rcases hcols with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq : u = (f0, f0) := Prod.ext hr0 h1
          have hv_eq : v = (f0, fl) := Prod.ext (heq1.symm.trans hr0) h2
          rw [hu_eq, hv_eq]; simp [and_or_left]
        · have hu_eq : u = (f0, fl) := Prod.ext hr0 h1
          have hv_eq : v = (f0, f0) := Prod.ext (heq1.symm.trans hr0) h2
          rw [hu_eq, hv_eq]; simp [and_or_left, or_comm]
      obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hy f0 f0) (hy f1 f1)) (mul_pos (hy f0 f1) (hy f1 f0))
        (mul_pos (hy f0 fl) (hy f1 f1)) (mul_pos (hy f0 f1) (hy f1 fl))
      refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) h01 h01 h01 h1l ?_ ?_
      · simp only [hEval, hset, h01.ne', h1l.ne, true_and, false_and, true_or, or_self,
          ↓reduceIte]; linarith
      · simp only [hEval, hset, h01.ne', h1l.ne, true_and, false_and, or_true, or_self,
          ↓reduceIte]; linarith
    · have hset : ∀ a b, ((a, b) = u ∨ (a, b) = v) ↔ a = fl ∧ (b = f0 ∨ b = fl) := fun a b ↦ by
        rcases hcols with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq : u = (fl, f0) := Prod.ext hrl h1
          have hv_eq : v = (fl, fl) := Prod.ext (heq1.symm.trans hrl) h2
          rw [hu_eq, hv_eq]; simp [and_or_left]
        · have hu_eq : u = (fl, fl) := Prod.ext hrl h1
          have hv_eq : v = (fl, f0) := Prod.ext (heq1.symm.trans hrl) h2
          rw [hu_eq, hv_eq]; simp [and_or_left, or_comm]
      obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hy f1 f1) (hy fl fl)) (mul_pos (hy f1 fl) (hy fl f1))
        (mul_pos (hy f1 f1) (hy fl f0)) (mul_pos (hy f1 f0) (hy fl f1))
      refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) h1l h1l h1l h01 ?_ ?_
      · simp only [hEval, hset, h01.ne', h1l.ne, true_and, false_and, or_true, or_self,
          ↓reduceIte]; linarith
      · simp only [hEval, hset, h01.ne', h1l.ne, true_and, false_and, true_or, or_self,
          ↓reduceIte]; linarith
  · intro heq2
    have hneq1 : u.1 ≠ v.1 := fun h1 ↦ huv_ne (Prod.ext h1 heq2)
    have hrows : (u.1 = f0 ∧ v.1 = fl) ∨ (u.1 = fl ∧ v.1 = f0) := by
      rcases hu1 with h1 | h1 <;> rcases hv1 with h2 | h2
      · exact absurd (h1.trans h2.symm) hneq1
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hneq1
    rcases hu2 with hc0 | hcl
    · have hset : ∀ a b, ((a, b) = u ∨ (a, b) = v) ↔ (a = f0 ∨ a = fl) ∧ b = f0 := fun a b ↦ by
        rcases hrows with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq : u = (f0, f0) := Prod.ext h1 hc0
          have hv_eq : v = (fl, f0) := Prod.ext h2 (heq2.symm.trans hc0)
          rw [hu_eq, hv_eq]; simp [or_and_right]
        · have hu_eq : u = (fl, f0) := Prod.ext h1 hc0
          have hv_eq : v = (f0, f0) := Prod.ext h2 (heq2.symm.trans hc0)
          rw [hu_eq, hv_eq]; simp [or_and_right, or_comm]
      obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hy f0 f0) (hy f1 f1)) (mul_pos (hy f0 f1) (hy f1 f0))
        (mul_pos (hy f1 f1) (hy fl f0)) (mul_pos (hy f1 f0) (hy fl f1))
      refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) h01 h01 h1l h01 ?_ ?_
      · simp only [hEval, hset, h01.ne', h1l.ne, and_true, and_false, true_or, or_self,
          ↓reduceIte]; linarith
      · simp only [hEval, hset, h01.ne', h1l.ne, and_true, and_false, or_true, or_self,
          ↓reduceIte]; linarith
    · have hset : ∀ a b, ((a, b) = u ∨ (a, b) = v) ↔ (a = f0 ∨ a = fl) ∧ b = fl := fun a b ↦ by
        rcases hrows with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hu_eq : u = (f0, fl) := Prod.ext h1 hcl
          have hv_eq : v = (fl, fl) := Prod.ext h2 (heq2.symm.trans hcl)
          rw [hu_eq, hv_eq]; simp [or_and_right]
        · have hu_eq : u = (fl, fl) := Prod.ext h1 hcl
          have hv_eq : v = (f0, fl) := Prod.ext h2 (heq2.symm.trans hcl)
          rw [hu_eq, hv_eq]; simp [or_and_right, or_comm]
      obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
        (mul_pos (hy f1 f1) (hy fl fl)) (mul_pos (hy f1 fl) (hy fl f1))
        (mul_pos (hy f0 fl) (hy f1 f1)) (mul_pos (hy f0 f1) (hy f1 fl))
      refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) h1l h1l h01 h1l ?_ ?_
      · simp only [hEval, hset, h01.ne', h1l.ne, and_true, and_false, or_true, or_self,
          ↓reduceIte]; linarith
      · simp only [hEval, hset, h01.ne', h1l.ne, and_true, and_false, true_or, or_self,
          ↓reduceIte]; linarith

private lemma opposite_corners_cases {n : ℕ} (hn : 3 ≤ n) {u v : Fin n × Fin n}
    (hu : (u.1.1 = 0 ∨ u.1.1 = n - 1) ∧ (u.2.1 = 0 ∨ u.2.1 = n - 1))
    (hv : (v.1.1 = 0 ∨ v.1.1 = n - 1) ∧ (v.2.1 = 0 ∨ v.2.1 = n - 1))
    (h1 : u.1 ≠ v.1) (h2 : u.2 ≠ v.2) :
    (u = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧ v = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) ∨
      (u = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) ∧ v = (⟨0, by omega⟩, ⟨0, by omega⟩)) ∨
      (u = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧ v = (⟨n - 1, by omega⟩, ⟨0, by omega⟩)) ∨
      (u = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) ∧ v = (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) := by
  rcases hu.1 with hu1 | hu1 <;> rcases hu.2 with hu2 | hu2 <;>
    rcases hv.1 with hv1 | hv1 <;> rcases hv.2 with hv2 | hv2
  all_goals
    first
    | exact absurd (Fin.ext (hu1.trans hv1.symm)) h1
    | exact absurd (Fin.ext (hu2.trans hv2.symm)) h2
    | exact Or.inl ⟨Prod.ext (Fin.ext hu1) (Fin.ext hu2), Prod.ext (Fin.ext hv1) (Fin.ext hv2)⟩
    | exact Or.inr (Or.inl
        ⟨Prod.ext (Fin.ext hu1) (Fin.ext hu2), Prod.ext (Fin.ext hv1) (Fin.ext hv2)⟩)
    | exact Or.inr (Or.inr (Or.inl
        ⟨Prod.ext (Fin.ext hu1) (Fin.ext hu2), Prod.ext (Fin.ext hv1) (Fin.ext hv2)⟩))
    | exact Or.inr (Or.inr (Or.inr
        ⟨Prod.ext (Fin.ext hu1) (Fin.ext hu2), Prod.ext (Fin.ext hv1) (Fin.ext hv2)⟩))

/-- For a square positive-monomial `SR_r`-preserver (`3 ≤ n`, `2 ≤ r`), the main-diagonal corners
`((0, 0), (n - 1, n - 1))` map to opposite corners, and the anti-diagonal corners
`((0, n - 1), (n - 1, 0))` map to opposite corners. -/
theorem square_srPreserver_corner_combos {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    ((σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
        σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) ∨
      (σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) ∧
        σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩)) ∨
      (σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧
        σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩)) ∨
      (σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) ∧
        σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))) ∧
    ((σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩) ∧
        σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩)) ∨
      (σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩) ∧
        σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩)) ∨
      (σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) ∧
        σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩)) ∨
      (σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) ∧
        σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))) := by
  let f0 : Fin n := ⟨0, by omega⟩
  let fl : Fin n := ⟨n - 1, by omega⟩
  have hc00 := square_srPreserver_corners hn hr hw hact hL (i₀ := f0) (j₀ := f0)
    (Or.inl rfl) (Or.inl rfl)
  have hcll := square_srPreserver_corners hn hr hw hact hL (i₀ := fl) (j₀ := fl)
    (Or.inr rfl) (Or.inr rfl)
  have hc0l := square_srPreserver_corners hn hr hw hact hL (i₀ := f0) (j₀ := fl)
    (Or.inl rfl) (Or.inr rfl)
  have hcl0 := square_srPreserver_corners hn hr hw hact hL (i₀ := fl) (j₀ := f0)
    (Or.inr rfl) (Or.inl rfl)
  have hne_diag : (f0, f0) ≠ (fl, fl) := fun h ↦ by
    have h1 := congrArg (fun p ↦ p.1.1) h; simp [f0, fl] at h1; omega
  have hne_anti : (f0, fl) ≠ (fl, f0) := fun h ↦ by
    have h1 := congrArg (fun p ↦ p.1.1) h; simp [f0, fl] at h1; omega
  have hdiag := opposite_corners_of_scaleTwoEntries hn hr hw hact hne_diag hc00 hcll
    (fun {c} hc ↦ isSignRegularOfOrder_apply_of_image_eq hL
      ((isSignRegular_scaleTwoEntries_diagCorners_onesMatrix (by omega) (by omega) hc).ofOrder r))
  have hanti := opposite_corners_of_scaleTwoEntries hn hr hw hact hne_anti hc0l hcl0
    (fun {c} hc ↦ isSignRegularOfOrder_apply_of_image_eq hL
      ((isSignRegular_scaleTwoEntries_antiDiagCorners_onesMatrix
        (by omega) (by omega) hc).ofOrder r))
  refine ⟨opposite_corners_cases hn hc00 hcll hdiag.1 hdiag.2, ?_⟩
  rcases opposite_corners_cases hn hc0l hcl0 hanti.1 hanti.2 with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

end CornerPropositions

/-! ### 3. Row and column preservation under corner fixation -/

section RowColPreservation

private lemma firstRow_fixed_of_corners_fixed {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hll : σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0l : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hl0 : σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩)) :
    ∀ j, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩ := by
  let f0 : Fin n := ⟨0, by omega⟩
  let fl : Fin n := ⟨n - 1, by omega⟩
  have h0l_lt : f0 < fl := Fin.lt_def.mpr (by dsimp only [f0, fl]; omega)
  have hsymm00 : σ.symm (f0, f0) = (f0, f0) := σ.symm_apply_eq.mpr h00.symm
  have hsymmll : σ.symm (fl, fl) = (fl, fl) := σ.symm_apply_eq.mpr hll.symm
  have hsymm0l : σ.symm (f0, fl) = (f0, fl) := σ.symm_apply_eq.mpr h0l.symm
  have hsymml0 : σ.symm (fl, f0) = (fl, f0) := σ.symm_apply_eq.mpr hl0.symm
  refine perm_fst_eq_of_symm_fst_eq σ f0 f0 fun k ↦ ?_
  by_cases hk0 : k = f0
  · subst hk0; rw [hsymm00]
  by_cases hkl : k = fl
  · subst hkl; rw [hsymm0l]
  have hk0_lt : f0 < k := fin_zero_lt_of_ne (by omega) hk0
  have hkl_lt : k < fl := Fin.lt_def.mpr
    (by dsimp only [fl]; have : k.1 ≠ n - 1 := fun h ↦ hkl (Fin.ext h); have := k.2; omega)
  by_contra hne
  let y : Fin n → Fin n → ℝ := fun a b ↦ w (σ.symm (a, b))
  have hy : ∀ a b, 0 < y a b := fun a b ↦ hw _
  have hY : ∀ {c : ℝ}, 0 < c → (L (scaleRow f0 c (onesMatrix n n))).IsSignRegularOfOrder r :=
    fun {c} hc ↦ isSignRegularOfOrder_apply_of_image_eq hL
      ((isSignRegular_scaleRow_onesMatrix f0 hc).ofOrder r)
  have hEval := apply_scaleRow_onesMatrix hact f0
  by_cases hflk : (σ.symm (fl, k)).1 = f0
  · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_sq_mul_sub_opposite_signs
      (mul_pos (hy f0 f0) (hy fl k)) (mul_pos (hy f0 k) (hy fl f0))
      (mul_pos (hy f0 fl) (hy fl k)) (mul_pos (hy f0 k) (hy fl fl))
    refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc)
      h0l_lt hk0_lt h0l_lt hkl_lt ?_ ?_
    · simp only [hEval, hsymm00, hsymml0, hflk, hne, h0l_lt.ne', ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymm00, hsymml0] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymm0l, hsymmll, hflk, hne, h0l_lt.ne', ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymm0l, hsymmll] at hneg; convert hneg using 1; ring
  · obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
      (mul_pos (hy f0 f0) (hy fl k)) (mul_pos (hy f0 k) (hy fl f0))
      (mul_pos (hy f0 fl) (hy fl k)) (mul_pos (hy f0 k) (hy fl fl))
    refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc)
      h0l_lt hk0_lt h0l_lt hkl_lt ?_ ?_
    · simp only [hEval, hsymm00, hsymml0, hflk, hne, h0l_lt.ne', ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymm00, hsymml0] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymm0l, hsymmll, hflk, hne, h0l_lt.ne', ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymm0l, hsymmll] at hneg; convert hneg using 1; ring

private lemma revRow_conj_action {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) :
    ∀ i j, ((leftExchangeLin n n).comp (L.comp (leftExchangeLin n n))) (Matrix.single i j 1) =
      w ((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))) (i, j)) •
        Matrix.single
          (((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))).trans
            (σ.trans (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))))) (i, j)).1
          (((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))).trans
            (σ.trans (Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))))) (i, j)).2 1 := by
  intro i j
  have hL1 : leftExchangeLin n n (Matrix.single i j (1 : ℝ)) = Matrix.single (Fin.rev i) j 1 := by
    ext a b; simp [Matrix.single_apply, Fin.rev_eq_iff]
  have hL2 : ∀ r s (c : ℝ), leftExchangeLin n n (c • Matrix.single r s (1 : ℝ)) =
      c • Matrix.single (Fin.rev r) s 1 := fun r s c ↦ by
    ext a b; simp [Matrix.single_apply, Fin.rev_eq_iff]
  simp only [LinearMap.comp_apply, hL1, hact, hL2]
  rfl

private lemma transpose_conj_action {n : ℕ}
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1) :
    ∀ i j, ((castTransposeLin rfl).comp (L.comp (castTransposeLin rfl))) (Matrix.single i j 1) =
      w ((Equiv.prodComm (Fin n) (Fin n)) (i, j)) •
        Matrix.single
          (((Equiv.prodComm (Fin n) (Fin n)).trans
            (σ.trans (Equiv.prodComm (Fin n) (Fin n)))) (i, j)).1
          (((Equiv.prodComm (Fin n) (Fin n)).trans
            (σ.trans (Equiv.prodComm (Fin n) (Fin n)))) (i, j)).2 1 := by
  intro i j
  have hT1 : castTransposeLin (rfl : n = n) (Matrix.single i j (1 : ℝ)) =
      Matrix.single j i 1 := by
    ext a b; simp [Matrix.single_apply, and_comm]
  have hT2 : ∀ r s (c : ℝ), castTransposeLin (rfl : n = n) (c • Matrix.single r s (1 : ℝ)) =
      c • Matrix.single s r 1 := fun r s c ↦ by
    ext a b; simp [Matrix.single_apply, and_comm]
  simp only [LinearMap.comp_apply, hT1, hact, hT2]
  rfl

private lemma row_to_row_of_firstLast_fixed {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hl0 : σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩))
    (hrow0 : ∀ j, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩)
    (hrowl : ∀ j, (σ (⟨n - 1, by omega⟩, j)).1 = ⟨n - 1, by omega⟩)
    (hcol0 : ∀ i, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩) :
    ∀ i j₁ j₂, (σ (i, j₁)).1 = (σ (i, j₂)).1 := by
  let f0 : Fin n := ⟨0, by omega⟩
  let fl : Fin n := ⟨n - 1, by omega⟩
  have hsymm_r0 : ∀ j, (σ.symm (f0, j)).1 = f0 := symm_fst_eq_of_perm_fst_eq σ f0 f0 hrow0
  have hsymm_rl : ∀ j, (σ.symm (fl, j)).1 = fl := symm_fst_eq_of_perm_fst_eq σ fl fl hrowl
  intro k
  by_cases hk0 : k = f0
  · subst hk0; intro j₁ j₂; rw [hrow0 j₁, hrow0 j₂]
  by_cases hkl : k = fl
  · subst hkl; intro j₁ j₂; rw [hrowl j₁, hrowl j₂]
  let s : Fin n := (σ (k, f0)).1
  have hσk0 : σ (k, f0) = (s, f0) := Prod.ext rfl (hcol0 k)
  have hsymms0 : σ.symm (s, f0) = (k, f0) := σ.symm_apply_eq.mpr hσk0.symm
  have hs0 : f0 < s := fin_zero_lt_of_ne (by omega) fun h ↦
    hk0 (congrArg Prod.fst (σ.injective
      (show σ (k, f0) = σ (f0, f0) from hσk0.trans (by rw [h]; exact h00.symm))))
  have hsl : s < fl := Fin.lt_def.mpr (by
    dsimp only [fl]
    have hs_ne : s.1 ≠ n - 1 := fun h ↦ by
      have hsfl : s = fl := Fin.ext h
      exact hkl (congrArg Prod.fst (σ.injective
        (show σ (k, f0) = σ (fl, f0) from hσk0.trans (by rw [hsfl]; exact hl0.symm))))
    have := s.2; omega)
  have hrowk : ∀ j, (σ (k, j)).1 = s := by
    refine perm_fst_eq_of_symm_fst_eq σ k s fun j ↦ ?_
    by_cases hj0 : j = f0
    · subst hj0; rw [hsymms0]
    have hj0_lt : f0 < j := fin_zero_lt_of_ne (by omega) hj0
    by_contra hne
    let y : Fin n → Fin n → ℝ := fun a b ↦ w (σ.symm (a, b))
    have hy : ∀ a b, 0 < y a b := fun a b ↦ hw _
    have hY : ∀ {c : ℝ}, 0 < c → (L (scaleRow k c (onesMatrix n n))).IsSignRegularOfOrder r :=
      fun {c} hc ↦ isSignRegularOfOrder_apply_of_image_eq hL
        ((isSignRegular_scaleRow_onesMatrix k hc).ofOrder r)
    have hEval := apply_scaleRow_onesMatrix hact k
    have hf0_ne : f0 ≠ k := Ne.symm hk0
    have hfl_ne : fl ≠ k := Ne.symm hkl
    obtain ⟨c, hc, hpos, hneg⟩ := exists_pos_mul_sub_opposite_signs
      (mul_pos (hy s f0) (hy fl j)) (mul_pos (hy s j) (hy fl f0))
      (mul_pos (hy f0 j) (hy s f0)) (mul_pos (hy f0 f0) (hy s j))
    refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc)
      hsl hj0_lt hs0 hj0_lt ?_ ?_
    · simp only [hEval, hsymms0, hsymm_rl, hne, hfl_ne, ↓reduceIte]
      dsimp only [y] at hpos; rw [hsymms0] at hpos; convert hpos using 1; ring
    · simp only [hEval, hsymms0, hsymm_r0, hne, hf0_ne, ↓reduceIte]
      dsimp only [y] at hneg; rw [hsymms0] at hneg; convert hneg using 1; ring
  intro j₁ j₂; rw [hrowk j₁, hrowk j₂]

/-- Under corner fixation (`3 ≤ n`, `2 ≤ r`), a square positive-monomial `SR_r`-preserver maps the
first and last rows/columns onto themselves and maps every row (resp. column) into some row
(resp. column). -/
theorem square_srPreserver_rows_cols {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hll : σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0l : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hl0 : σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩)) :
    (∀ j, (σ (⟨0, by omega⟩, j)).1 = ⟨0, by omega⟩) ∧
      (∀ j, (σ (⟨n - 1, by omega⟩, j)).1 = ⟨n - 1, by omega⟩) ∧
      (∀ i, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩) ∧
      (∀ i, (σ (i, ⟨n - 1, by omega⟩)).2 = ⟨n - 1, by omega⟩) ∧
      (∀ i j₁ j₂, (σ (i, j₁)).1 = (σ (i, j₂)).1) ∧
      (∀ j i₁ i₂, (σ (i₁, j)).2 = (σ (i₂, j)).2) := by
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
  have hrevl : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hrow0 := firstRow_fixed_of_corners_fixed hn hr hw hact hL h00 hll h0l hl0
  have hrowl : ∀ j, (σ (⟨n - 1, by omega⟩, j)).1 = ⟨n - 1, by omega⟩ := by
    have hL' := image_conj_eq_of_mem_gen (g := leftExchangeLin n n) (by simp) hL
    have hc := firstRow_fixed_of_corners_fixed hn hr (fun _ ↦ hw _) (revRow_conj_action hact) hL'
      (by simp [hrev0, hrevl, hl0]) (by simp [hrev0, hrevl, h0l])
      (by simp [hrev0, hrevl, hll]) (by simp [hrev0, hrevl, h00])
    intro j
    have hj := hc j
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Fin.revPerm_apply, Equiv.refl_apply,
      Prod.map_apply, hrev0] at hj
    simpa [hrev0] using congrArg Fin.rev hj
  have hLT := image_conj_eq_of_mem_gen (g := castTransposeLin rfl) (by simp) hL
  have hactT := transpose_conj_action hact
  have hT00 : ((Equiv.prodComm (Fin n) (Fin n)).trans
      (σ.trans (Equiv.prodComm (Fin n) (Fin n)))) (⟨0, by omega⟩, ⟨0, by omega⟩) =
      (⟨0, by omega⟩, ⟨0, by omega⟩) := by simp [h00]
  have hTll : ((Equiv.prodComm (Fin n) (Fin n)).trans
      (σ.trans (Equiv.prodComm (Fin n) (Fin n)))) (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) =
      (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) := by simp [hll]
  have hT0l : ((Equiv.prodComm (Fin n) (Fin n)).trans
      (σ.trans (Equiv.prodComm (Fin n) (Fin n)))) (⟨0, by omega⟩, ⟨n - 1, by omega⟩) =
      (⟨0, by omega⟩, ⟨n - 1, by omega⟩) := by simp [hl0]
  have hTl0 : ((Equiv.prodComm (Fin n) (Fin n)).trans
      (σ.trans (Equiv.prodComm (Fin n) (Fin n)))) (⟨n - 1, by omega⟩, ⟨0, by omega⟩) =
      (⟨n - 1, by omega⟩, ⟨0, by omega⟩) := by simp [h0l]
  have hcol0 : ∀ i, (σ (i, ⟨0, by omega⟩)).2 = ⟨0, by omega⟩ := by
    have hT := firstRow_fixed_of_corners_fixed hn hr (fun _ ↦ hw _) hactT hLT hT00 hTll hT0l hTl0
    intro i; simpa using hT i
  have hcoll : ∀ i, (σ (i, ⟨n - 1, by omega⟩)).2 = ⟨n - 1, by omega⟩ := by
    have hLT' := image_conj_eq_of_mem_gen (g := leftExchangeLin n n) (by simp) hLT
    have hc := firstRow_fixed_of_corners_fixed hn hr
      (w := fun p ↦ w ((Equiv.prodComm (Fin n) (Fin n))
        ((Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))) p)))
      (fun _ ↦ hw _)
      (revRow_conj_action (w := fun p ↦ w (Equiv.prodComm (Fin n) (Fin n) p)) hactT) hLT'
      (by simp [hrev0, hrevl, hTl0]) (by simp [hrev0, hrevl, hT0l])
      (by simp [hrev0, hrevl, hTll]) (by simp [hrev0, hrevl, hT00])
    intro i
    have hi := hc i
    simp only [Equiv.trans_apply, Equiv.prodCongr_apply, Fin.revPerm_apply, Equiv.refl_apply,
      Prod.map_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, hrev0] at hi
    simpa [hrev0] using congrArg Fin.rev hi
  have hrows := row_to_row_of_firstLast_fixed hn hr hw hact hL h00 hl0 hrow0 hrowl hcol0
  have hcols : ∀ j i₁ i₂, (σ (i₁, j)).2 = (σ (i₂, j)).2 := by
    have hT := row_to_row_of_firstLast_fixed hn hr (fun _ ↦ hw _) hactT hLT hT00 hTl0
      (fun j ↦ by simpa using hcol0 j) (fun j ↦ by simpa using hcoll j)
      (fun i ↦ by simpa using hrow0 i)
    intro j i₁ i₂; simpa using hT j i₁ i₂
  exact ⟨hrow0, hrowl, hcol0, hcoll, hrows, hcols⟩

end RowColPreservation

/-! ### 4. Rank-`1` `L(J)` lemma and dihedral action of generator compositions -/

section RankOneAndDihedral

private lemma pairMinor_zero_of_avoiding_antiCorner {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n × Fin n → ℝ} (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    {r₀ c₀ r₁ r₂ c₁ c₂ i₁ i₂ j₁ j₂ : Fin n}
    (hr₀ : r₀.1 = 0 ∨ r₀.1 = n - 1) (hc₀ : c₀.1 = 0 ∨ c₀.1 = n - 1)
    (hr12 : r₁ < r₂) (hc12 : c₁ < c₂) (hi : i₁ < i₂) (hj : j₁ < j₂)
    (htr : (r₁ = r₀ ∧ c₂ = c₀) ∨ (r₂ = r₀ ∧ c₁ = c₀))
    (havoid : j₁ ≠ c₀ ∧ j₂ ≠ c₀) :
    w (i₁, j₁) * w (i₂, j₂) = w (i₁, j₂) * w (i₂, j₁) := by
  have hact1 : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single ((1 : Equiv.Perm (Fin n × Fin n)) (i, j)).1
        ((1 : Equiv.Perm (Fin n × Fin n)) (i, j)).2 1 := hact
  have hY : ∀ {c : ℝ}, 0 < c →
      (L (scaleEntry r₀ c₀ c (onesMatrix n n))).IsSignRegularOfOrder r := fun {c} hc ↦
    isSignRegularOfOrder_apply_of_image_eq hL
      ((isSignRegular_scaleEntry_corner_onesMatrix (by omega) (by omega) hr₀ hc₀ hc).ofOrder r)
  have hEval : ∀ c a b, L (scaleEntry r₀ c₀ c (onesMatrix n n)) a b =
      if (a, b) = (r₀, c₀) then c * w (a, b) else w (a, b) := fun c a b ↦ by
    rw [apply_scaleEntry_onesMatrix hact1]; rfl
  have hM : ∀ c, L (scaleEntry r₀ c₀ c (onesMatrix n n)) r₁ c₁ *
      L (scaleEntry r₀ c₀ c (onesMatrix n n)) r₂ c₂ -
      L (scaleEntry r₀ c₀ c (onesMatrix n n)) r₁ c₂ *
      L (scaleEntry r₀ c₀ c (onesMatrix n n)) r₂ c₁ =
      w (r₁, c₁) * w (r₂, c₂) - c * (w (r₁, c₂) * w (r₂, c₁)) := fun c ↦ by
    rcases htr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [hEval, Prod.mk.injEq, hr12.ne', hc12.ne, and_self, and_false, false_and,
        ↓reduceIte]; ring
    · simp only [hEval, Prod.mk.injEq, hr12.ne, hc12.ne', and_self, and_false, false_and,
        ↓reduceIte]; ring
  have hA : 0 < w (r₁, c₁) * w (r₂, c₂) := mul_pos (hw _) (hw _)
  have hB : 0 < w (r₁, c₂) * w (r₂, c₁) := mul_pos (hw _) (hw _)
  have hD_le : w (i₁, j₁) * w (i₂, j₂) - w (i₁, j₂) * w (i₂, j₁) ≤ 0 := by
    by_contra hgt; push Not at hgt
    let c := w (r₁, c₁) * w (r₂, c₂) / (w (r₁, c₂) * w (r₂, c₁)) + 1
    have hc : 0 < c := by positivity
    have hcmul : c * (w (r₁, c₂) * w (r₂, c₁)) =
        w (r₁, c₁) * w (r₂, c₂) + w (r₁, c₂) * w (r₂, c₁) := by
      dsimp only [c]; rw [add_mul, div_mul_cancel₀ _ hB.ne', one_mul]
    refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) hi hj hr12 hc12 ?_ ?_
    · simp only [hEval, Prod.mk.injEq, havoid.1, havoid.2, and_false, ↓reduceIte]; exact hgt
    · rw [hM]; linarith
  have hD_ge : 0 ≤ w (i₁, j₁) * w (i₂, j₂) - w (i₁, j₂) * w (i₂, j₁) := by
    by_contra hlt; push Not at hlt
    let c := w (r₁, c₁) * w (r₂, c₂) / (2 * (w (r₁, c₂) * w (r₂, c₁)))
    have hc : 0 < c := by positivity
    have hcmul : c * (w (r₁, c₂) * w (r₂, c₁)) = w (r₁, c₁) * w (r₂, c₂) / 2 := by
      dsimp only [c]; rw [← div_div, div_mul_cancel₀ _ hB.ne']
    refine not_opposite_pairMinors_of_isSignRegularOfOrder hr (hY hc) hr12 hc12 hi hj ?_ ?_
    · rw [hM]; linarith
    · simp only [hEval, Prod.mk.injEq, havoid.1, havoid.2, and_false, ↓reduceIte]; exact hlt
  linarith

private lemma diagEquiv_of_fixing_perm {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {w : Fin n × Fin n → ℝ} (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    ∃ (d₁ d₂ : Fin n → ℝ), (∀ i, 0 < d₁ i) ∧ (∀ j, 0 < d₂ j) ∧ L = diagEquivLin d₁ d₂ := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let fl : Fin n := ⟨n - 1, by omega⟩
  have h01 : f0 < f1 := Fin.lt_def.mpr (by dsimp only [f0, f1]; omega)
  have h1l : f1 < fl := Fin.lt_def.mpr (by dsimp only [f1, fl]; omega)
  have hleft : ∀ {i₁ i₂ j₁ j₂ : Fin n}, i₁ < i₂ → j₁ < j₂ → j₂ < fl →
      w (i₁, j₁) * w (i₂, j₂) = w (i₁, j₂) * w (i₂, j₁) := fun hi hj hj2l ↦
    pairMinor_zero_of_avoiding_antiCorner hn hr hw hact hL (r₀ := f0) (c₀ := fl)
      (Or.inl rfl) (Or.inr rfl) h01 h1l hi hj (Or.inl ⟨rfl, rfl⟩)
      ⟨(hj.trans hj2l).ne, hj2l.ne⟩
  have hright : ∀ {i₁ i₂ j₁ j₂ : Fin n}, i₁ < i₂ → f0 < j₁ → j₁ < j₂ →
      w (i₁, j₁) * w (i₂, j₂) = w (i₁, j₂) * w (i₂, j₁) := fun hi hj10 hj ↦
    pairMinor_zero_of_avoiding_antiCorner hn hr hw hact hL (r₀ := fl) (c₀ := f0)
      (Or.inr rfl) (Or.inl rfl) h1l h01 hi hj (Or.inr ⟨rfl, rfl⟩)
      ⟨hj10.ne', (hj10.trans hj).ne'⟩
  have hcol1 : ∀ i₁ i₂ j, w (i₁, j) * w (i₂, f1) = w (i₁, f1) * w (i₂, j) := fun i₁ i₂ j ↦ by
    rcases lt_trichotomy i₁ i₂ with hi | rfl | hi
    · rcases lt_trichotomy j f1 with hj | rfl | hj
      · exact hleft hi hj h1l
      · ring
      · exact (hright hi h01 hj).symm
    · ring
    · rcases lt_trichotomy j f1 with hj | rfl | hj
      · have := hleft hi hj h1l; linarith
      · ring
      · have := hright hi h01 hj; linarith
  refine eq_diagEquivLin_of_fixing_perm_of_pairMinor_zero (by omega) (by omega) hw hact ?_
  intro i₁ i₂ j₁ j₂
  refine mul_right_cancel₀ (mul_pos (hw (i₁, f1)) (hw (i₂, f1))).ne' ?_
  calc (w (i₁, j₁) * w (i₂, j₂)) * (w (i₁, f1) * w (i₂, f1))
      = (w (i₁, j₁) * w (i₂, f1)) * (w (i₁, f1) * w (i₂, j₂)) := by ring
    _ = (w (i₁, f1) * w (i₂, j₁)) * (w (i₁, j₂) * w (i₂, f1)) := by
        rw [hcol1 i₁ i₂ j₁, ← hcol1 i₁ i₂ j₂]
    _ = (w (i₁, j₂) * w (i₂, j₁)) * (w (i₁, f1) * w (i₂, f1)) := by ring

private def dihedralAct (n : ℕ) (revR revC tr : Bool) (p : Fin n × Fin n) : Fin n × Fin n :=
  let q := if tr then (p.2, p.1) else p
  (if revR then Fin.rev q.1 else q.1, if revC then Fin.rev q.2 else q.2)

private lemma dihedralAct_comp (n : ℕ) (revR₁ revC₁ tr₁ revR₂ revC₂ tr₂ : Bool)
    (p : Fin n × Fin n) :
    dihedralAct n revR₁ revC₁ tr₁ (dihedralAct n revR₂ revC₂ tr₂ p) =
      if tr₁ then
        dihedralAct n (xor revR₁ revC₂) (xor revC₁ revR₂) (!tr₂) p
      else
        dihedralAct n (xor revR₁ revR₂) (xor revC₁ revC₂) tr₂ p := by
  cases revR₁ <;> cases revC₁ <;> cases tr₁ <;>
    cases revR₂ <;> cases revC₂ <;> cases tr₂ <;> simp [dihedralAct]

private def HasDihedralUnitAction (n : ℕ)
    (T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (s : ℤˣ) (revR revC tr : Bool) (c : Fin n × Fin n → ℝ),
    (∀ p, 0 < c p) ∧
    ∀ i j, T (Matrix.single i j 1) =
      ((s : ℝ) * c (i, j)) •
        Matrix.single (dihedralAct n revR revC tr (i, j)).1
          (dihedralAct n revR revC tr (i, j)).2 1

private lemma hasDihedralUnitAction_of_mem_gen {n : ℕ}
    {g : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hg : g ∈ srPreserverGen n n) : HasDihedralUnitAction n g := by
  rcases hg with ⟨d₁, d₂, hd₁, hd₂, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩
  · refine ⟨1, false, false, false, fun p ↦ d₁ p.1 * d₂ p.2,
      fun p ↦ mul_pos (hd₁ p.1) (hd₂ p.2), fun i j ↦ ?_⟩
    ext a b
    simp only [diagEquivLin_apply, Matrix.single_apply, Matrix.smul_apply, smul_eq_mul,
      dihedralAct, Bool.false_eq_true, ↓reduceIte, Units.val_one, Int.cast_one, one_mul]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩; ring
    · ring
  · refine ⟨-1, false, false, false, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
    ext a b; simp [dihedralAct, Matrix.single_apply]; split_ifs <;> ring
  · refine ⟨1, true, false, false, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
    ext a b; simp [dihedralAct, Matrix.single_apply, Fin.rev_eq_iff]
  · refine ⟨1, false, true, false, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
    ext a b; simp [dihedralAct, Matrix.single_apply, Fin.rev_eq_iff]
  · refine ⟨1, false, false, true, fun _ ↦ 1, fun _ ↦ zero_lt_one, fun i j ↦ ?_⟩
    ext a b; simp [dihedralAct, Matrix.single_apply, and_comm]

private lemma hasDihedralUnitAction_comp {n : ℕ}
    {T₁ T₂ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (h1 : HasDihedralUnitAction n T₁) (h2 : HasDihedralUnitAction n T₂) :
    HasDihedralUnitAction n (T₁.comp T₂) := by
  obtain ⟨s₁, r₁, c₁, t₁, w₁, hw₁, hact₁⟩ := h1
  obtain ⟨s₂, r₂, c₂, t₂, w₂, hw₂, hact₂⟩ := h2
  refine ⟨s₁ * s₂,
    if t₁ then xor r₁ c₂ else xor r₁ r₂,
    if t₁ then xor c₁ r₂ else xor c₁ c₂,
    if t₁ then !t₂ else t₂,
    fun p ↦ w₁ (dihedralAct n r₂ c₂ t₂ p) * w₂ p,
    fun p ↦ mul_pos (hw₁ _) (hw₂ p), fun i j ↦ ?_⟩
  rw [LinearMap.comp_apply, hact₂, map_smul, hact₁, smul_smul]
  have hpair : dihedralAct n r₁ c₁ t₁ (dihedralAct n r₂ c₂ t₂ (i, j)) =
      dihedralAct n (if t₁ then xor r₁ c₂ else xor r₁ r₂)
        (if t₁ then xor c₁ r₂ else xor c₁ c₂) (if t₁ then !t₂ else t₂) (i, j) := by
    rw [dihedralAct_comp]; cases t₁ <;> rfl
  rw [hpair]; congr 1; push_cast; ring

private lemma hasDihedralUnitAction_of_isCompOf {n : ℕ}
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : IsCompOf (srPreserverGen n n) T) : HasDihedralUnitAction n T := by
  obtain ⟨l, hl_ne, hl_mem, rfl⟩ := hT
  induction l with
  | nil => exact absurd rfl hl_ne
  | cons g tl ih =>
    have hg := hasDihedralUnitAction_of_mem_gen (hl_mem g List.mem_cons_self)
    cases tl with
    | nil => simpa using hg
    | cons g₂ tl₂ =>
      have htl := ih (List.cons_ne_nil g₂ tl₂) (fun x hx ↦ hl_mem x (List.mem_cons_of_mem g hx))
      simpa [List.foldr_cons] using hasDihedralUnitAction_comp hg htl

private lemma dihedralAct_eq_id_of_fixes_origin_and_row0 {n : ℕ} (hn : 3 ≤ n)
    {T : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hT : HasDihedralUnitAction n T)
    (h00 : T (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0)
    (h01 : ∃ j : Fin n,
      T (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1) ⟨0, by omega⟩ j ≠ 0) :
    ∃ c : Fin n × Fin n → ℝ, (∀ p, c p ≠ 0) ∧
      ∀ i j, T (Matrix.single i j 1) = c (i, j) • Matrix.single i j 1 := by
  obtain ⟨s, revR, revC, tr, w, hw, hact⟩ := hT
  let f0 : Fin n := ⟨0, by omega⟩
  have hrev0_ne : Fin.rev f0 ≠ f0 := fun h ↦ by
    have hv := congrArg Fin.val h; simp [f0] at hv; omega
  have h00_pos : dihedralAct n revR revC tr (f0, f0) = (f0, f0) := by
    rw [hact] at h00
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, mul_ite, mul_one, mul_zero,
      ne_eq, ite_eq_right_iff, Classical.not_imp] at h00
    exact Prod.ext h00.1.1 h00.1.2
  have hrevR : revR = false := by
    cases revR
    · rfl
    · have h1 := congrArg Prod.fst h00_pos
      cases tr <;>
        simp only [dihedralAct, Bool.false_eq_true, ↓reduceIte] at h1 <;>
        exact absurd h1 hrev0_ne
  have hrevC : revC = false := by
    cases revC
    · rfl
    · have h2 := congrArg Prod.snd h00_pos
      cases tr <;>
        simp only [dihedralAct, Bool.false_eq_true, ↓reduceIte] at h2 <;>
        exact absurd h2 hrev0_ne
  obtain ⟨j, hj⟩ := h01
  have htr : tr = false := by
    cases tr
    · rfl
    · rw [hact, hrevR, hrevC] at hj
      simp [dihedralAct] at hj
  refine ⟨fun p ↦ (s : ℝ) * w p, fun p ↦ ?_, fun i j ↦ ?_⟩
  · have hs : (s : ℝ) ≠ 0 := by rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    exact mul_ne_zero hs (hw p).ne'
  · rw [hact, hrevR, hrevC, htr]; rfl

end RankOneAndDihedral

/-! ### 5. Main square preserver classification (`n ≥ 3`, `r ≥ 2`) -/

section MainSquareTheorem

private lemma isCompOf_of_corners_fixed {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    (ih : ∀ (m : ℕ), 3 ≤ m → m < n →
      ∀ (M : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ),
        M '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} →
        IsCompOf (srPreserverGen m m) M)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r})
    (h00 : σ (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩))
    (hll : σ (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩))
    (h0l : σ (⟨0, by omega⟩, ⟨n - 1, by omega⟩) = (⟨0, by omega⟩, ⟨n - 1, by omega⟩))
    (hl0 : σ (⟨n - 1, by omega⟩, ⟨0, by omega⟩) = (⟨n - 1, by omega⟩, ⟨0, by omega⟩)) :
    IsCompOf (srPreserverGen n n) L := by
  obtain ⟨hrow0, hrowl, hcol0, hcoll, hrows, hcols⟩ :=
    square_srPreserver_rows_cols hn hr hw hact hL h00 hll h0l hl0
  have hσ_id : ∀ i j, σ (i, j) = (i, j) := by
    by_cases hn3 : n = 3
    · subst hn3
      have hmid : ∀ (τ : Equiv.Perm (Fin 3 × Fin 3)),
          (∀ j, (τ (0, j)).1 = 0) → (∀ j, (τ (2, j)).1 = 2) → ∀ i j, (τ (i, j)).1 = i := by
        intro τ hτ0 hτ2 i j
        have hs0 := symm_fst_eq_of_perm_fst_eq τ 0 0 hτ0
        have hs2 := symm_fst_eq_of_perm_fst_eq τ 2 2 hτ2
        fin_cases i
        · exact hτ0 j
        · by_contra hne
          have hne_val : (τ (1, j)).1.1 ≠ 1 := fun h ↦ hne (Fin.ext h)
          have hlt := (τ (1, j)).1.2
          have h02 : (τ (1, j)).1 = 0 ∨ (τ (1, j)).1 = 2 := by
            rcases (show (τ (1, j)).1.1 = 0 ∨ (τ (1, j)).1.1 = 2 by omega) with h | h
            · exact Or.inl (Fin.ext h)
            · exact Or.inr (Fin.ext h)
          rcases h02 with h0 | h2
          · have h1 := hs0 (τ (1, j)).2
            rw [show ((0 : Fin 3), (τ (1, j)).2) = τ (1, j) from Prod.ext h0.symm rfl,
              τ.symm_apply_apply] at h1
            simp at h1
          · have h1 := hs2 (τ (1, j)).2
            rw [show ((2 : Fin 3), (τ (1, j)).2) = τ (1, j) from Prod.ext h2.symm rfl,
              τ.symm_apply_apply] at h1
            simp at h1
        · exact hτ2 j
      let eT := Equiv.prodComm (Fin 3) (Fin 3)
      have hfst := hmid σ hrow0 hrowl
      have hsnd := hmid (eT.trans (σ.trans eT)) (fun i ↦ by simpa [eT] using hcol0 i)
        (fun i ↦ by simpa [eT] using hcoll i)
      intro i j; exact Prod.ext (hfst i j) (by simpa [eT] using hsnd j i)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hm : 3 ≤ m := by omega
      have hsymm_rl := symm_fst_eq_of_perm_fst_eq σ ⟨m, by omega⟩ ⟨m, by omega⟩ hrowl
      let eT := Equiv.prodComm (Fin (m + 1)) (Fin (m + 1))
      have hsymm_cl : ∀ i, (σ.symm (i, ⟨m, by omega⟩)).2 = ⟨m, by omega⟩ := by
        have hτ := symm_fst_eq_of_perm_fst_eq (eT.trans (σ.trans eT))
          ⟨m, by omega⟩ ⟨m, by omega⟩ (fun i ↦ by simpa [eT] using hcoll i)
        intro i; simpa [eT] using hτ i
      have hlead : ∀ (i j : Fin m),
          (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).1.1 < m ∧
            (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).2.1 < m := fun i j ↦ by
        constructor
        · by_contra hge
          have hlt := (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).1.2
          have heqm : (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).1 = ⟨m, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have h1 := hsymm_rl (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).2
          rw [show ((⟨m, by omega⟩ : Fin (m + 1)), (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).2) =
            σ (Fin.castAdd 1 i, Fin.castAdd 1 j) from Prod.ext heqm.symm rfl,
            σ.symm_apply_apply] at h1
          have hv := congrArg Fin.val h1; simp at hv; omega
        · by_contra hge
          have hlt := (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).2.2
          have heqm : (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).2 = ⟨m, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          have h1 := hsymm_cl (σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).1
          rw [show ((σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).1, (⟨m, by omega⟩ : Fin (m + 1))) =
            σ (Fin.castAdd 1 i, Fin.castAdd 1 j) from Prod.ext rfl heqm.symm,
            σ.symm_apply_apply] at h1
          have hv := congrArg Fin.val h1; simp at hv; omega
      have hsub_sr := image_restrictLeading_isSignRegularOfOrder 1 1 r hw hact hlead hL
      have hsub_dih := hasDihedralUnitAction_of_isCompOf
        (ih m hm (by omega) (restrictLeading 1 1 L) hsub_sr)
      have hsub00 : restrictLeading 1 1 L
          (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1) ⟨0, by omega⟩ ⟨0, by omega⟩ ≠ 0 := by
        rw [restrictLeading_single 1 1 hact hlead]
        have hpos1 : (⟨(σ (Fin.castAdd 1 ⟨0, by omega⟩, Fin.castAdd 1 ⟨0, by omega⟩)).1.1,
            (hlead ⟨0, by omega⟩ ⟨0, by omega⟩).1⟩ : Fin m) = ⟨0, by omega⟩ :=
          Fin.ext (congrArg (fun p ↦ p.1.1) h00)
        have hpos2 : (⟨(σ (Fin.castAdd 1 ⟨0, by omega⟩, Fin.castAdd 1 ⟨0, by omega⟩)).2.1,
            (hlead ⟨0, by omega⟩ ⟨0, by omega⟩).2⟩ : Fin m) = ⟨0, by omega⟩ :=
          Fin.ext (congrArg (fun p ↦ p.2.1) h00)
        rw [hpos1, hpos2]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
          mul_one]
        exact (hw _).ne'
      have hsub01 : ∃ j : Fin m, restrictLeading 1 1 L
          (Matrix.single ⟨0, by omega⟩ ⟨1, by omega⟩ 1) ⟨0, by omega⟩ j ≠ 0 := by
        refine ⟨⟨(σ (Fin.castAdd 1 ⟨0, by omega⟩, Fin.castAdd 1 ⟨1, by omega⟩)).2.1,
          (hlead ⟨0, by omega⟩ ⟨1, by omega⟩).2⟩, ?_⟩
        rw [restrictLeading_single 1 1 hact hlead]
        have hpos1 : (⟨(σ (Fin.castAdd 1 ⟨0, by omega⟩, Fin.castAdd 1 ⟨1, by omega⟩)).1.1,
            (hlead ⟨0, by omega⟩ ⟨1, by omega⟩).1⟩ : Fin m) = ⟨0, by omega⟩ :=
          Fin.ext (by
            have h := congrArg Fin.val (hrow0 (Fin.castAdd 1 ⟨1, by omega⟩))
            simpa using h)
        rw [hpos1]
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
          mul_one]
        exact (hw _).ne'
      obtain ⟨c, hc_ne, hsub_act⟩ :=
        dihedralAct_eq_id_of_fixes_origin_and_row0 hm hsub_dih hsub00 hsub01
      have hfix_lead : ∀ (i j : Fin m),
          σ (Fin.castAdd 1 i, Fin.castAdd 1 j) = (Fin.castAdd 1 i, Fin.castAdd 1 j) := by
        intro i j
        have hval := congrFun (congrFun
          ((restrictLeading_single 1 1 hact hlead i j).symm.trans (hsub_act i j)) i) j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.single_apply, and_self, ↓reduceIte,
          mul_one] at hval
        by_contra hne
        have hnot : ¬((⟨(σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).1.1, (hlead i j).1⟩ : Fin m) = i ∧
            (⟨(σ (Fin.castAdd 1 i, Fin.castAdd 1 j)).2.1, (hlead i j).2⟩ : Fin m) = j) := by
          rintro ⟨h1, h2⟩
          exact hne (Prod.ext (Fin.ext (by simpa using congrArg Fin.val h1))
            (Fin.ext (by simpa using congrArg Fin.val h2)))
        simp only [hnot, ↓reduceIte, mul_zero] at hval
        exact hc_ne (i, j) hval.symm
      intro i j
      refine Prod.ext ?_ ?_
      · by_cases hi : i.1 < m
        · rw [hrows i j ⟨0, by omega⟩]
          have hfix := congrArg Prod.fst (hfix_lead ⟨i.1, hi⟩ ⟨0, by omega⟩)
          rwa [show Fin.castAdd 1 ⟨i.1, hi⟩ = i from Fin.ext rfl] at hfix
        · have hi2 := i.2
          rw [show i = ⟨m, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hrowl j
      · by_cases hj : j.1 < m
        · rw [hcols j i ⟨0, by omega⟩]
          have hfix := congrArg Prod.snd (hfix_lead ⟨0, by omega⟩ ⟨j.1, hj⟩)
          rwa [show Fin.castAdd 1 ⟨j.1, hj⟩ = j from Fin.ext rfl] at hfix
        · have hj2 := j.2
          rw [show j = ⟨m, by omega⟩ from Fin.ext (by dsimp only; omega)]; exact hcoll i
  have hact_id : ∀ i j, L (Matrix.single i j 1) = w (i, j) • Matrix.single i j 1 := fun i j ↦ by
    rw [hact i j, hσ_id i j]
  obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := diagEquiv_of_fixing_perm hn hr hw hact_id hL
  exact IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)

private lemma isCompOf_of_posMonomial_square {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    (ih : ∀ (m : ℕ), 3 ≤ m → m < n →
      ∀ (M : Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ),
        M '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} →
        IsCompOf (srPreserverGen m m) M)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    {σ : Equiv.Perm (Fin n × Fin n)} {w : Fin n × Fin n → ℝ}
    (hw : ∀ p, 0 < w p)
    (hact : ∀ i j, L (Matrix.single i j 1) =
      w (i, j) • Matrix.single (σ (i, j)).1 (σ (i, j)).2 1)
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    IsCompOf (srPreserverGen n n) L := by
  have hrev0 : Fin.rev (⟨0, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp)
  have hrevl : Fin.rev (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
  have hstep_transp : ∀ {L' : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
      {σ' : Equiv.Perm (Fin n × Fin n)},
      (∀ i j, L' (Matrix.single i j 1) =
        w (i, j) • Matrix.single (σ' (i, j)).1 (σ' (i, j)).2 1) →
      L' '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} →
      σ' (⟨0, by omega⟩, ⟨0, by omega⟩) = (⟨0, by omega⟩, ⟨0, by omega⟩) →
      σ' (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) = (⟨n - 1, by omega⟩, ⟨n - 1, by omega⟩) →
      IsCompOf (srPreserverGen n n) L' := by
    intro L' σ' hact' hL' h00' hll'
    rcases (square_srPreserver_corner_combos hn hr hw hact' hL').2 with
      ⟨h0l', hl0'⟩ | ⟨h0l', hl0'⟩ | ⟨h0l', _⟩ | ⟨h0l', _⟩
    · exact isCompOf_of_corners_fixed hn hr ih hw hact' hL' h00' hll' h0l' hl0'
    · refine isCompOf_of_left_comp_involution (g := castTransposeLin rfl)
        (IsCompOf.single (by simp)) (castTransposeLin_comp_self rfl) ?_
      let eT := Equiv.prodComm (Fin n) (Fin n)
      have hactT : ∀ i j, ((castTransposeLin rfl).comp L') (Matrix.single i j 1) =
          w (i, j) • Matrix.single ((σ'.trans eT) (i, j)).1 ((σ'.trans eT) (i, j)).2 1 := by
        intro i j; rw [LinearMap.comp_apply, hact' i j]
        ext a b; simp [eT, Matrix.single_apply, and_comm]
      exact isCompOf_of_corners_fixed hn hr ih hw hactT
        (image_comp_eq_of_mem_gen (by simp) hL')
        (by simp [eT, h00']) (by simp [eT, hll']) (by simp [eT, h0l']) (by simp [eT, hl0'])
    · have heq := σ'.injective (h0l'.trans h00'.symm)
      have hv := congrArg (fun p ↦ p.2.1) heq; simp at hv; omega
    · have heq := σ'.injective (h0l'.trans hll'.symm)
      have hv := congrArg (fun p ↦ p.1.1) heq; simp at hv; omega
  rcases (square_srPreserver_corner_combos hn hr hw hact hL).1 with
    ⟨h00, hll⟩ | ⟨h00, hll⟩ | ⟨h00, hll⟩ | ⟨h00, hll⟩
  · exact hstep_transp hact hL h00 hll
  · have hboth_mem : IsCompOf (srPreserverGen n n) (bothExchangeLin n n) := by
      rw [bothExchangeLin_eq_comp]
      exact (IsCompOf.single (by simp)).comp (IsCompOf.single (by simp))
    refine isCompOf_of_left_comp_involution hboth_mem (bothExchangeLin_comp_self n n) ?_
    let eB : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr Fin.revPerm Fin.revPerm
    have hactB : ∀ i j, ((bothExchangeLin n n).comp L) (Matrix.single i j 1) =
        w (i, j) • Matrix.single ((σ.trans eB) (i, j)).1 ((σ.trans eB) (i, j)).2 1 := by
      intro i j; rw [LinearMap.comp_apply, hact i j]
      ext a b; simp [eB, Matrix.single_apply, Fin.rev_eq_iff]
    have hLB : ((bothExchangeLin n n).comp L) '' {A | A.IsSignRegularOfOrder r} =
        {A | A.IsSignRegularOfOrder r} := by
      rw [LinearMap.coe_comp, Set.image_comp, hL, image_bothExchangeLin_isSignRegularOfOrder]
    exact hstep_transp hactB hLB (by simp [eB, h00, hrevl]) (by simp [eB, hll, hrev0])
  · refine isCompOf_of_left_comp_involution (g := rightExchangeLin n n)
      (IsCompOf.single (by simp)) (rightExchangeLin_comp_self n n) ?_
    let eR : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr (Equiv.refl (Fin n)) Fin.revPerm
    have hactR : ∀ i j, ((rightExchangeLin n n).comp L) (Matrix.single i j 1) =
        w (i, j) • Matrix.single ((σ.trans eR) (i, j)).1 ((σ.trans eR) (i, j)).2 1 := by
      intro i j; rw [LinearMap.comp_apply, hact i j]
      ext a b; simp [eR, Matrix.single_apply, Fin.rev_eq_iff]
    exact hstep_transp hactR (image_comp_eq_of_mem_gen (by simp) hL)
      (by simp [eR, h00, hrevl]) (by simp [eR, hll, hrev0])
  · refine isCompOf_of_left_comp_involution (g := leftExchangeLin n n)
      (IsCompOf.single (by simp)) (leftExchangeLin_comp_self n n) ?_
    let eL : Equiv.Perm (Fin n × Fin n) := Equiv.prodCongr Fin.revPerm (Equiv.refl (Fin n))
    have hactL : ∀ i j, ((leftExchangeLin n n).comp L) (Matrix.single i j 1) =
        w (i, j) • Matrix.single ((σ.trans eL) (i, j)).1 ((σ.trans eL) (i, j)).2 1 := by
      intro i j; rw [LinearMap.comp_apply, hact i j]
      ext a b; simp [eL, Matrix.single_apply, Fin.rev_eq_iff]
    exact hstep_transp hactL (image_comp_eq_of_mem_gen (by simp) hL)
      (by simp [eL, h00, hrevl]) (by simp [eL, hll, hrev0])

/-- Every linear preserver of `n × n` sign-regular matrices of order `r` (`3 ≤ n`, `2 ≤ r`) is a
composition of elementary generators in `srPreserverGen n n`. -/
theorem preserves_isSignRegularOfOrder_square_of_three_le {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    {L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    IsCompOf (srPreserverGen n n) L := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases single_image_same_sign_of_preserves_isSignRegularOfOrder (by omega) hL with
      hnonneg | hnonpos
    · obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
        isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder
          (by omega) (by omega) (by omega) hL hnonneg
      exact isCompOf_of_posMonomial_square hn hr
        (fun m hm hmn M hM ↦ ih m hmn hm hM) hw hact hL
    · refine isCompOf_of_left_comp_involution (g := -LinearMap.id)
        (IsCompOf.single (by simp)) (by ext A; simp) ?_
      have hL' := (image_isSignRegularOfOrder_neg_comp_iff L).mpr hL
      have hnonneg : ∀ i j p q, 0 ≤ ((-LinearMap.id).comp L) (Matrix.single i j 1) p q :=
        fun i j p q ↦ by simp [hnonpos i j p q]
      obtain ⟨_, _, σ, w, _, _, hw, hact, _, _⟩ :=
        isPosMonomial_and_exists_perm_of_preserves_isSignRegularOfOrder
          (by omega) (by omega) (by omega) hL' hnonneg
      exact isCompOf_of_posMonomial_square hn hr
        (fun m hm hmn M hM ↦ ih m hmn hm hM) hw hact hL'

/-- Characterization of linear preservers of `n × n` sign-regular matrices of order `r`
(`3 ≤ n`, `2 ≤ r`). -/
theorem preserves_isSignRegularOfOrder_square_iff {n r : ℕ} (hn : 3 ≤ n) (hr : 2 ≤ r)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} ↔
      IsCompOf (srPreserverGen n n) L :=
  ⟨preserves_isSignRegularOfOrder_square_of_three_le hn hr,
   isCompOf_srPreserverGen_image_isSignRegularOfOrder⟩

/-- Characterization of linear preservers of `n × n` sign-regular matrices (`3 ≤ n`). -/
theorem preserves_isSignRegular_square_iff {n : ℕ} (hn : 3 ≤ n)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} ↔
      IsCompOf (srPreserverGen n n) L := by
  have heq : {A : Matrix (Fin n) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder n} := by
    ext A
    simpa [min_self] using (Matrix.isSignRegularOfOrder_min_iff (A := A)).symm
  rw [heq]
  exact preserves_isSignRegularOfOrder_square_iff hn (by omega) L

end MainSquareTheorem

end Papers.arxiv_2408_02428
