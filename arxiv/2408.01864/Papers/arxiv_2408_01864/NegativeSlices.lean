module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2408_01864.Defs
public import Papers.arxiv_2408_01864.BallsAndSymmetry
public import Papers.arxiv_2408_01864.BoundarySlices
public import Papers.arxiv_2408_01864.SignedCounter

/-!
# Negative Frontier Slices and Full Characterization of Central Spheres

This module formalizes Section 5 and completes the proof of Theorem 1 of Cristian Cobeli, Aaditya
Raghavan, and Alexandru Zaharescu, *On the central ball in a translation invariant involutive
field* (`arXiv:2408.01864`):
- Exact evaluation of the strictly negative extreme diagonal slices $\mathcal{S}_-(r, \pm r)$
  (`frontierProjNeg_diag`, `frontierProjNeg_antiDiag`).
- Closed-form translated interval formulas for $\mathcal{S}_-(r, c)$ derived from the signed-counter
  recursion (`frontierProjNeg_of_recursion`).
- Unconditional proof by strong induction of the signed-counter recursion for negative frontier
  slices (`frontierProjNeg_recursion`, `frontierProjNeg_recursion_of_not_top`).
- Closed-form interval characterizations for $\mathcal{S}_-(r, c)$ when $-r + 2 \le c \le 0$
  (`frontierProjNeg_of_nonpos`, Part II(b)) and when $0 < c \le r - 2$ (`frontierProjNeg_of_pos`,
  Part II(c)), together with the complete characterization of all frontier slices
  $\mathcal{S}(r, c)$ and $\mathcal{S}_-(r, c)$ (`frontierProj_characterization`).

All results are formalized under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».frontierProjNeg_diag`,
  `Papers.«arxiv-2408.01864».frontierProjNeg_antiDiag`: strictly negative extreme diagonal slice
  projections $\mathcal{S}_-(r, r) = [-r, -1] \cap \mathbb{Z}$ and $\mathcal{S}_-(r, -r) =
  \emptyset$.
- `Papers.«arxiv-2408.01864».frontierProjNeg_of_recursion`: closed-form translated intervals for
  $\mathcal{S}_-(r, c)$ under the signed-counter recursion up to radius $R$.
- `Papers.«arxiv-2408.01864».frontierProjNeg_recursion`,
  `Papers.«arxiv-2408.01864».frontierProjNeg_recursion_of_not_top`: unconditional signed-counter
  recursion for negative frontier slices.
- `Papers.«arxiv-2408.01864».frontierProjNeg_of_nonpos`,
  `Papers.«arxiv-2408.01864».frontierProjNeg_of_pos`,
  `Papers.«arxiv-2408.01864».frontierProj_eq_of_abs_lt`,
  `Papers.«arxiv-2408.01864».frontierProj_characterization`: Parts II(b), II(c), interior slice
  decomposition, and the complete characterization of $\mathcal{S}(r, c)$ and $\mathcal{S}_-(r, c)$.

## Source correspondence
- `arXiv:2408.01864`, Section 5.2 (`\label{lemma7}`), Section 5.3 (`\label{characterization}`),
  and Theorem 1 (`\label{Theorem0}`, Parts `\ref{Theorem0:I}` and
  `\ref{Theorem0:II}`(`\ref{Theorem0:IIa}`–`\ref{Theorem0:IId}`),
  `\eqref{eqChar0}`–`\eqref{eqChar3}`).
-/

@[expose] public section

namespace Papers.arxiv_2408_01864

section ExtremeNegativeSlices

/-- Strictly negative projection along the main diagonal:
$\mathcal{S}_-(r, r) = [-r, -1] \cap \mathbb{Z}$ for every $r \ge 0$. -/
theorem frontierProjNeg_diag {r : ℤ} (hr : 0 ≤ r) :
    frontierProjNeg r r = Set.Icc (-r) (-1) := by
  ext x
  simp only [mem_frontierProjNeg_iff, frontierProj_diag hr, Set.mem_Icc]
  have hch : 0 ≤ Ring.choose r 2 := choose_two_nonneg hr
  omega

/-- Strictly negative projection along the anti-diagonal:
$\mathcal{S}_-(r, -r) = \emptyset$ for every $r \ge 0$. -/
theorem frontierProjNeg_antiDiag {r : ℤ} (hr : 0 ≤ r) :
    frontierProjNeg r (-r) = ∅ := by
  ext x
  simp only [mem_frontierProjNeg_iff, frontierProj_antiDiag hr, Set.mem_Icc,
    Set.mem_empty_iff_false, iff_false]
  omega

end ExtremeNegativeSlices

section RecursionUnfolding

/-- The recursion relation for negative frontier projections at a pair `(r, c)`. -/
def SatisfiesNegSliceRecursion (r c : ℤ) : Prop :=
  frontierProjNeg r c =
    if c ≤ 0 then frontierProjNonQI (r - 1) (signedCounter c)
    else (· + (signedCounter c - c)) '' frontierProjNonQI (r - 1) (signedCounter c)

/-- Definitional unfolding of `SatisfiesNegSliceRecursion`. -/
lemma satisfiesNegSliceRecursion_def (r c : ℤ) :
    SatisfiesNegSliceRecursion r c ↔
      frontierProjNeg r c =
        if c ≤ 0 then frontierProjNonQI (r - 1) (signedCounter c)
        else (· + (signedCounter c - c)) '' frontierProjNonQI (r - 1) (signedCounter c) :=
  Iff.rfl

private lemma modEq_two_of_sub_eq {a b q : ℤ} (h : b - a = 2 * q) : a ≡ b [ZMOD 2] :=
  Int.modEq_iff_dvd.mpr ⟨q, h⟩

private lemma iterate_signedCounter_modEq (m : ℕ) (c : ℤ) :
    signedCounter^[m] c ≡ c + (m : ℤ) [ZMOD 2] := by
  induction m with
  | zero => simp [Int.ModEq.refl]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    refine (signedCounter_modEq _).trans ((ih.add_right 1).trans (modEq_two_of_sub_eq (q := 0) ?_))
    push_cast
    ring

private lemma iterate_signedCounter_modEq_sub {r c : ℤ} (hpar : c ≡ r [ZMOD 2]) (m : ℕ) :
    signedCounter^[m] c ≡ r - (m : ℤ) [ZMOD 2] := by
  refine (iterate_signedCounter_modEq m c).trans ?_
  rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
  exact modEq_two_of_sub_eq (q := q - (m : ℤ)) (by linarith)

private lemma nonpos_shift_odd {c : ℤ} (hc : c ≤ 0) {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Icc 1 (m - 1), (-1 : ℤ) ^ j * signedCounter^[j] c =
      c * ((m : ℤ) - 1) - Ring.choose (m : ℤ) 2 := by
  rw [sum_Icc_neg_one_pow_iterate_of_nonpos hc (m - 1)]
  have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
  rw [hcast, show (m : ℤ) - 1 + 1 = (m : ℤ) by ring]

private lemma pos_shift_even {c : ℤ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j ∈ Finset.Icc 1 (m - 1), (-1 : ℤ) ^ (j + 1) * signedCounter^[j] c) - c =
      -c * (m : ℤ) - Ring.choose (m : ℤ) 2 := by
  rw [sum_Icc_neg_one_pow_add_one_iterate_of_pos hc (m - 1)]
  have hcast : ((m - 1 : ℕ) : ℤ) + 1 = (m : ℤ) := by omega
  rw [hcast]

private lemma image_add_image_add (t₁ t₂ : ℤ) (s : Set ℤ) :
    (· + t₁) '' ((· + t₂) '' s) = (· + (t₁ + t₂)) '' s := by
  ext x
  simp only [Set.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z, hz, by ring⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z + t₂, ⟨z, hz, rfl⟩, by ring⟩

private lemma unfold_nonpos_iterates {R r c : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hc0 : c ≤ 0) (hpar : c ≡ r [ZMOD 2]) {k : ℤ} (hk1 : 1 ≤ k)
    (hck : -c = r - 2 * k) :
    frontierProjNeg r c =
      (· + (if k % 2 = 1 then
        ∑ j ∈ Finset.Icc 1 (k.toNat - 1), (-1 : ℤ) ^ j * signedCounter^[j] c
      else
        ∑ j ∈ Finset.Icc 1 k.toNat, (-1 : ℤ) ^ j * signedCounter^[j] c)) ''
        frontierProjNonQI (r - k) (signedCounter^[k.toNat] c) := by
  set K : ℕ := k.toNat
  have hK : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hK1 : 1 ≤ K := by omega
  have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ K →
      frontierProjNeg r c =
        (· + (if (m : ℤ) % 2 = 1 then
          ∑ j ∈ Finset.Icc 1 (m - 1), (-1 : ℤ) ^ j * signedCounter^[j] c
        else
          ∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ j * signedCounter^[j] c)) ''
          frontierProjNonQI (r - (m : ℤ)) (signedCounter^[m] c) := by
    intro m hm1 hmK
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp only [Nat.zero_add, Nat.cast_one, Int.one_emod_two, ↓reduceIte, Nat.sub_self,
          Finset.Icc_eq_empty_of_lt Nat.zero_lt_one, Finset.sum_empty, add_zero, Set.image_id',
          Function.iterate_one]
        have h0 := hrec r c hr hrR (by rw [abs_of_nonpos hc0]; omega) hpar
        rw [satisfiesNegSliceRecursion_def, ite_eq_left hc0] at h0
        exact h0
      · have hm1' : 1 ≤ m + 1 := by omega
        have hih := ih hm1' (by omega)
        set zm := signedCounter^[m + 1] c
        have habs_zm : |zm| = r - 2 * k + ((m + 1 : ℕ) : ℤ) := by
          rw [abs_iterate_signedCounter, abs_of_nonpos hc0, hck]
        have hrec_m := hrec (r - ((m + 1 : ℕ) : ℤ)) zm (by omega) (by omega)
          (by rw [habs_zm]; omega) (iterate_signedCounter_modEq_sub hpar (m + 1))
        rw [satisfiesNegSliceRecursion_def] at hrec_m
        have hzm_eval : zm = (-1 : ℤ) ^ ((m + 1) - 1) * (-c + ((m + 1 : ℕ) : ℤ)) :=
          iterate_signedCounter_of_nonpos_of_pos hm1' hc0
        have hpos_factor : 0 < -c + ((m + 1 : ℕ) : ℤ) := by omega
        rcases Nat.even_or_odd' (m + 1) with ⟨q, hq | hq⟩
        · rw [hq] at hih habs_zm hzm_eval hpos_factor hrec_m ⊢
          have hm_even : ((2 * q : ℕ) : ℤ) % 2 = 0 := by omega
          have hm1_odd : ((2 * q + 1 : ℕ) : ℤ) % 2 = 1 := by omega
          have hp_odd : (-1 : ℤ) ^ (2 * q - 1) = -1 :=
            (show Odd (2 * q - 1) from ⟨q - 1, by omega⟩).neg_one_pow
          have hzm_le : zm ≤ 0 := by rw [hzm_eval, hp_odd]; linarith
          rw [ite_eq_left hzm_le] at hrec_m
          rw [hih, ← frontierProjNeg_eq_frontierProjNonQI_of_abs_lt (by rw [habs_zm]; omega),
            hrec_m]
          simp only [hm_even, zero_ne_one, ↓reduceIte, hm1_odd, Nat.add_sub_cancel]
          have hsub : r - ((2 * q : ℕ) : ℤ) - 1 = r - ((2 * q + 1 : ℕ) : ℤ) := by push_cast; ring
          have hiter : signedCounter zm = signedCounter^[2 * q + 1] c := by
            dsimp only [zm]; rw [hq, ← Function.iterate_succ_apply' signedCounter (2 * q) c]
          rw [hsub, hiter]
        · rw [hq] at hih habs_zm hzm_eval hpos_factor hrec_m ⊢
          have hm_odd : ((2 * q + 1 : ℕ) : ℤ) % 2 = 1 := by omega
          have hm1_even : ((2 * q + 1 + 1 : ℕ) : ℤ) % 2 = 0 := by omega
          have hp_even : (-1 : ℤ) ^ (2 * q + 1 - 1) = 1 :=
            (show Even (2 * q + 1 - 1) from ⟨q, by omega⟩).neg_one_pow
          have hzm_pos : 0 < zm := by rw [hzm_eval, hp_even, one_mul]; exact hpos_factor
          rw [ite_eq_right (not_le.mpr hzm_pos)] at hrec_m
          rw [hih, ← frontierProjNeg_eq_frontierProjNonQI_of_abs_lt (by rw [habs_zm]; omega),
            hrec_m, image_add_image_add]
          simp only [hm_odd, ↓reduceIte, hm1_even, zero_ne_one, Nat.add_sub_cancel]
          have hsub : r - ((2 * q + 1 : ℕ) : ℤ) - 1 = r - ((2 * q + 1 + 1 : ℕ) : ℤ) := by
            push_cast; ring
          have hzm_eq : zm = signedCounter^[2 * q + 1] c := by dsimp only [zm]; rw [hq]
          have hiter : signedCounter zm = signedCounter^[2 * q + 1 + 1] c := by
            rw [hzm_eq, ← Function.iterate_succ_apply' signedCounter (2 * q + 1) c]
          rw [hsub, hiter, hzm_eq]
          have hinsert2 : Finset.Icc 1 (2 * q + 1 + 1) =
              insert (2 * q + 1 + 1) (insert (2 * q + 1) (Finset.Icc 1 (2 * q))) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hinsert2, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            (show Even (2 * q + 1 + 1) from ⟨q + 1, by ring⟩).neg_one_pow,
            (show Odd (2 * q + 1) from ⟨q, by ring⟩).neg_one_pow]
          congr 2
          ext a
          simp only [one_mul, neg_one_mul]
          abel
  simpa [hK] using hstep K hK1 le_rfl

private lemma unfold_pos_iterates {R r c : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hc0 : 0 < c) (hpar : c ≡ r [ZMOD 2]) {k : ℤ} (hk1 : 1 ≤ k)
    (hck : c = r - 2 * k) :
    frontierProjNeg r c =
      (· + (if k % 2 = 1 then
        (∑ j ∈ Finset.Icc 1 k.toNat, (-1 : ℤ) ^ (j + 1) * signedCounter^[j] c) - c
      else
        (∑ j ∈ Finset.Icc 1 (k.toNat - 1), (-1 : ℤ) ^ (j + 1) * signedCounter^[j] c) - c)) ''
        frontierProjNonQI (r - k) (signedCounter^[k.toNat] c) := by
  set K : ℕ := k.toNat
  have hK : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hK1 : 1 ≤ K := by omega
  have hstep : ∀ m : ℕ, 1 ≤ m → m ≤ K →
      frontierProjNeg r c =
        (· + (if (m : ℤ) % 2 = 1 then
          (∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ (j + 1) * signedCounter^[j] c) - c
        else
          (∑ j ∈ Finset.Icc 1 (m - 1), (-1 : ℤ) ^ (j + 1) * signedCounter^[j] c) - c)) ''
          frontierProjNonQI (r - (m : ℤ)) (signedCounter^[m] c) := by
    intro m hm1 hmK
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · simp only [Nat.zero_add, Nat.cast_one, Int.one_emod_two, ↓reduceIte, Finset.Icc_self,
          Finset.sum_singleton, Nat.reduceAdd, Even.neg_one_pow ⟨1, rfl⟩, one_mul,
          Function.iterate_one]
        have h0 := hrec r c hr hrR (by rw [abs_of_pos hc0]; omega) hpar
        rw [satisfiesNegSliceRecursion_def, ite_eq_right (not_le.mpr hc0)] at h0
        exact h0
      · have hm1' : 1 ≤ m + 1 := by omega
        have hih := ih hm1' (by omega)
        set zm := signedCounter^[m + 1] c
        have habs_zm : |zm| = r - 2 * k + ((m + 1 : ℕ) : ℤ) := by
          rw [abs_iterate_signedCounter, abs_of_pos hc0, hck]
        have hrec_m := hrec (r - ((m + 1 : ℕ) : ℤ)) zm (by omega) (by omega)
          (by rw [habs_zm]; omega) (iterate_signedCounter_modEq_sub hpar (m + 1))
        rw [satisfiesNegSliceRecursion_def] at hrec_m
        have hzm_eval : zm = (-1 : ℤ) ^ (m + 1) * (c + ((m + 1 : ℕ) : ℤ)) :=
          iterate_signedCounter_of_pos (m + 1) hc0
        have hpos_factor : 0 < c + ((m + 1 : ℕ) : ℤ) := by omega
        rcases Nat.even_or_odd' (m + 1) with ⟨q, hq | hq⟩
        · rw [hq] at hih habs_zm hzm_eval hpos_factor hrec_m ⊢
          have hm_even : ((2 * q : ℕ) : ℤ) % 2 = 0 := by omega
          have hm1_odd : ((2 * q + 1 : ℕ) : ℤ) % 2 = 1 := by omega
          have hp_even : (-1 : ℤ) ^ (2 * q) = 1 :=
            (show Even (2 * q) from ⟨q, by ring⟩).neg_one_pow
          have hzm_pos : 0 < zm := by rw [hzm_eval, hp_even, one_mul]; exact hpos_factor
          rw [ite_eq_right (not_le.mpr hzm_pos)] at hrec_m
          rw [hih, ← frontierProjNeg_eq_frontierProjNonQI_of_abs_lt (by rw [habs_zm]; omega),
            hrec_m, image_add_image_add]
          simp only [hm_even, zero_ne_one, ↓reduceIte, hm1_odd]
          have hsub : r - ((2 * q : ℕ) : ℤ) - 1 = r - ((2 * q + 1 : ℕ) : ℤ) := by push_cast; ring
          have hzm_eq : zm = signedCounter^[2 * q] c := by dsimp only [zm]; rw [hq]
          have hiter : signedCounter zm = signedCounter^[2 * q + 1] c := by
            rw [hzm_eq, ← Function.iterate_succ_apply' signedCounter (2 * q) c]
          rw [hsub, hiter, hzm_eq]
          have hinsert2 : Finset.Icc 1 (2 * q + 1) =
              insert (2 * q + 1) (insert (2 * q) (Finset.Icc 1 (2 * q - 1))) := by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hinsert2, Finset.sum_insert (by simp), Finset.sum_insert (by simp; omega),
            (show Even (2 * q + 1 + 1) from ⟨q + 1, by ring⟩).neg_one_pow,
            (show Odd (2 * q + 1) from ⟨q, by ring⟩).neg_one_pow]
          congr 2
          ext a
          simp only [one_mul, neg_one_mul]
          abel
        · rw [hq] at hih habs_zm hzm_eval hpos_factor hrec_m ⊢
          have hm_odd : ((2 * q + 1 : ℕ) : ℤ) % 2 = 1 := by omega
          have hm1_even : ((2 * q + 1 + 1 : ℕ) : ℤ) % 2 = 0 := by omega
          have hp_odd : (-1 : ℤ) ^ (2 * q + 1) = -1 :=
            (show Odd (2 * q + 1) from ⟨q, by ring⟩).neg_one_pow
          have hzm_le : zm ≤ 0 := by rw [hzm_eval, hp_odd]; linarith
          rw [ite_eq_left hzm_le] at hrec_m
          rw [hih, ← frontierProjNeg_eq_frontierProjNonQI_of_abs_lt (by rw [habs_zm]; omega),
            hrec_m]
          simp only [hm_odd, ↓reduceIte, hm1_even, zero_ne_one, Nat.add_sub_cancel]
          have hsub : r - ((2 * q + 1 : ℕ) : ℤ) - 1 = r - ((2 * q + 1 + 1 : ℕ) : ℤ) := by
            push_cast; ring
          have hiter : signedCounter zm = signedCounter^[2 * q + 1 + 1] c := by
            dsimp only [zm]; rw [hq, ← Function.iterate_succ_apply' signedCounter (2 * q + 1) c]
          rw [hsub, hiter]
  simpa [hK] using hstep K hK1 le_rfl

/-- Closed-form interval characterization of $\mathcal{S}_-(r, c)$ for $c \le 0$ assuming the
signed-counter recursion up to radius $R$. -/
theorem frontierProjNeg_of_recursion_nonpos {R r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2])
    (hck : |c| = r - 2 * k) (hc0 : c ≤ 0) :
    frontierProjNeg r c =
      if k % 2 = 1 then
        (· + (c * (k - 1) - Ring.choose k 2)) '' Set.Icc (k - r) (-1)
      else
        (· + (c * k - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1) := by
  have hck' : -c = r - 2 * k := (abs_of_nonpos hc0) ▸ hck
  have hk1 : 1 ≤ k := by omega
  set K : ℕ := k.toNat
  have hK : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hK1 : 1 ≤ K := by omega
  rw [unfold_nonpos_iterates hrec hr hrR hc0 hpar hk1 hck']
  have hzk : signedCounter^[K] c = (-1 : ℤ) ^ (K - 1) * (-c + k) := by
    simpa [hK] using iterate_signedCounter_of_nonpos_of_pos hK1 hc0
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hp : (-1 : ℤ) ^ (K - 1) = 1 :=
      (show Even (K - 1) from ⟨((k - 1) / 2).toNat, by omega⟩).neg_one_pow
    rw [show signedCounter^[K] c = r - k by rw [hzk, hp]; omega,
      frontierProjNonQI_diag (by omega), nonpos_shift_odd hc0 hK1, hK]
    congr 2; ring
  · simp only [hodd, ↓reduceIte]
    have hp : (-1 : ℤ) ^ (K - 1) = -1 :=
      (show Odd (K - 1) from ⟨(k / 2 - 1).toNat, by omega⟩).neg_one_pow
    rw [show signedCounter^[K] c = -(r - k) by rw [hzk, hp]; omega,
      frontierProjNonQI_antiDiag (by omega), sum_Icc_neg_one_pow_iterate_of_nonpos hc0 K, hK]

/-- Closed-form interval characterization of $\mathcal{S}_-(r, c)$ for $c > 0$ assuming the
signed-counter recursion up to radius $R$. -/
theorem frontierProjNeg_of_recursion_pos {R r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2])
    (hck : |c| = r - 2 * k) (hc0 : 0 < c) :
    frontierProjNeg r c =
      if k % 2 = 1 then
        (· + (-c * (k + 1) - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1)
      else
        (· + (-c * k - Ring.choose k 2)) '' Set.Icc (k - r) (-1) := by
  have hck' : c = r - 2 * k := (abs_of_pos hc0) ▸ hck
  have hk1 : 1 ≤ k := by omega
  set K : ℕ := k.toNat
  have hK : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hK1 : 1 ≤ K := by omega
  rw [unfold_pos_iterates hrec hr hrR hc0 hpar hk1 hck']
  have hzk : signedCounter^[K] c = (-1 : ℤ) ^ K * (c + k) := by
    simpa [hK] using iterate_signedCounter_of_pos K hc0
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceIte]
    have hp : (-1 : ℤ) ^ K = -1 := (show Odd K from ⟨(k / 2).toNat, by omega⟩).neg_one_pow
    rw [show signedCounter^[K] c = -(r - k) by rw [hzk, hp]; omega,
      frontierProjNonQI_antiDiag (by omega), sum_Icc_neg_one_pow_add_one_iterate_of_pos hc0 K, hK]
  · simp only [hodd, ↓reduceIte]
    have hp : (-1 : ℤ) ^ K = 1 := (show Even K from ⟨(k / 2).toNat, by omega⟩).neg_one_pow
    rw [show signedCounter^[K] c = r - k by rw [hzk, hp]; omega,
      frontierProjNonQI_diag (by omega), pos_shift_even hc0 hK1, hK]
    congr 2; ring

/-- Combined Lemma 5.2 (`\label{characterization}`): assuming the signed-counter recursion for all
$0 \le r' \le R$ with $|c'| \le r' - 2$ and $c' \equiv r' \pmod{2}$, every such pair $(r, c)$ with
$|c| = r - 2k$ satisfies the explicit translated-interval characterization for $\mathcal{S}_-(r, c)$
in both cases $c \le 0$ and $c > 0$. -/
theorem frontierProjNeg_of_recursion {R r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2])
    (hck : |c| = r - 2 * k) :
    frontierProjNeg r c =
      if c ≤ 0 then
        if k % 2 = 1 then
          (· + (c * (k - 1) - Ring.choose k 2)) '' Set.Icc (k - r) (-1)
        else
          (· + (c * k - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1)
      else
        if k % 2 = 1 then
          (· + (-c * (k + 1) - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1)
        else
          (· + (-c * k - Ring.choose k 2)) '' Set.Icc (k - r) (-1) := by
  by_cases hc0 : c ≤ 0
  · rw [ite_eq_left hc0]
    exact frontierProjNeg_of_recursion_nonpos hrec hr hrR hcr hpar hck hc0
  · rw [ite_eq_right hc0]
    exact frontierProjNeg_of_recursion_pos hrec hr hrR hcr hpar hck (not_le.mp hc0)

end RecursionUnfolding

section UnconditionalRecursion

private lemma nonpos_eval_odd {R r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2])
    (hck : -c = r - 2 * k) (hc0 : c ≤ 0) :
    frontierProjNeg r c = Set.Icc (k - r + c * (k - 1) - Ring.choose k 2)
      (-1 + c * (k - 1) - Ring.choose k 2) := by
  have h := frontierProjNeg_of_recursion_nonpos hrec hr hrR hcr hpar
    ((abs_of_nonpos hc0).symm ▸ hck) hc0
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceIte, image_add_right_Icc] at h
    rw [← add_sub_assoc, ← add_sub_assoc] at h; exact h
  · simp only [hodd, ↓reduceIte, ← neg_slice_interval_nonpos_eq hck, image_add_right_Icc] at h
    rw [← add_sub_assoc, ← add_sub_assoc] at h; exact h

private lemma nonpos_eval_even {R r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2])
    (hck : -c = r - 2 * k) (hc0 : c ≤ 0) :
    frontierProjNeg r c = Set.Icc (c * k - Ring.choose (k + 1) 2)
      (r - k - 1 + c * k - Ring.choose (k + 1) 2) := by
  have h := frontierProjNeg_of_recursion_nonpos hrec hr hrR hcr hpar
    ((abs_of_nonpos hc0).symm ▸ hck) hc0
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceIte, neg_slice_interval_nonpos_eq hck, image_add_right_Icc,
      zero_add] at h
    rw [← add_sub_assoc] at h; exact h
  · simp only [hodd, ↓reduceIte, image_add_right_Icc, zero_add] at h
    rw [← add_sub_assoc] at h; exact h

private lemma pos_eval_odd {R r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2])
    (hck : c = r - 2 * k) (hc0 : 0 < c) :
    frontierProjNeg r c = Set.Icc (-c * (k + 1) - Ring.choose (k + 1) 2)
      (r - k - 1 - c * (k + 1) - Ring.choose (k + 1) 2) := by
  have h := frontierProjNeg_of_recursion_pos hrec hr hrR hcr hpar
    ((abs_of_pos hc0).symm ▸ hck) hc0
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceIte, image_add_right_Icc, zero_add] at h
    rw [← add_sub_assoc] at h
    rw [h]; congr 1; ring
  · simp only [hodd, ↓reduceIte, neg_slice_interval_pos_eq hck, image_add_right_Icc,
      zero_add] at h
    rw [← add_sub_assoc] at h
    rw [h]; congr 1; ring

private lemma pos_eval_even {R r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ R → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hrR : r ≤ R) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2])
    (hck : c = r - 2 * k) (hc0 : 0 < c) :
    frontierProjNeg r c = Set.Icc (k - r - c * k - Ring.choose k 2)
      (-1 - c * k - Ring.choose k 2) := by
  have h := frontierProjNeg_of_recursion_pos hrec hr hrR hcr hpar
    ((abs_of_pos hc0).symm ▸ hck) hc0
  by_cases hodd : k % 2 = 1
  · simp only [hodd, ↓reduceIte, ← neg_slice_interval_pos_eq hck, image_add_right_Icc] at h
    rw [← add_sub_assoc, ← add_sub_assoc] at h
    rw [h]; congr 1 <;> ring
  · simp only [hodd, ↓reduceIte, image_add_right_Icc] at h
    rw [← add_sub_assoc, ← add_sub_assoc] at h
    rw [h]; congr 1 <;> ring

private def nonposStepLower (r c k : ℤ) : ℤ :=
  if k % 2 = 1 then k - r + (c - 1) * (k - 1) - Ring.choose (k - 1) 2
  else (c - 1) * k - Ring.choose k 2

private lemma nonposStep_interval {r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hck : -c = r - 2 * k) (hc0 : c ≤ 0) :
    frontierProjNonQI (r - 1) (1 - c) =
      Set.Icc (nonposStepLower r c k)
        (if k % 2 = 1 then c * (k - 1) - Ring.choose k 2 - 1
         else r - k - 1 + (c - 1) * k - Ring.choose k 2) := by
  rw [abs_of_nonpos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have h1c : 1 - c = r - 1 := by omega
    rw [h1c, frontierProjNonQI_diag (by omega)]
    have hc0_ch : Ring.choose (0 : ℤ) 2 = 0 := by have h := two_mul_choose_two 0; omega
    have hc1_ch : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
    simp only [nonposStepLower, Int.one_emod_two, ↓reduceIte, sub_self, hc0_ch, hc1_ch]
    congr 1 <;> omega
  · have h1c_pos : 0 < 1 - c := by omega
    have h1c_le : |1 - c| ≤ (r - 1) - 2 := by rw [abs_of_pos h1c_pos]; omega
    rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
    have h1c_par : 1 - c ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q + c - 1) (by linarith)
    rw [← frontierProjNeg_eq_frontierProjNonQI_of_abs_lt (by omega)]
    by_cases hodd : k % 2 = 1
    · have h := pos_eval_even (k := k - 1) hrec (by omega) le_rfl h1c_le h1c_par (by omega) h1c_pos
      have hrec_ch := choose_two_add_self (k - 1)
      have hs1 : k - 1 + 1 = k := by ring
      rw [hs1] at hrec_ch
      simp only [nonposStepLower, hodd, ↓reduceIte]
      rw [h]; congr 1 <;> linarith
    · have h := pos_eval_odd (k := k - 1) hrec (by omega) le_rfl h1c_le h1c_par (by omega) h1c_pos
      have hs1 : k - 1 + 1 = k := by ring
      have hs2 : r - 1 - (k - 1) - 1 = r - k - 1 := by ring
      rw [hs1, hs2] at h
      simp only [nonposStepLower, hodd, ↓reduceIte]
      rw [h]; congr 1 <;> linarith

private lemma nonposStepLower_le_neg_one {r c k : ℤ} (hcr : |c| ≤ r - 2)
    (hck : -c = r - 2 * k) (hc0 : c ≤ 0) :
    nonposStepLower r c k ≤ -1 := by
  rw [abs_of_nonpos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  by_cases hodd : k % 2 = 1
  · simp only [nonposStepLower, hodd, ↓reduceIte]
    have hch : 0 ≤ Ring.choose (k - 1) 2 := choose_two_nonneg (by omega)
    have hmul : (c - 1) * (k - 1) ≤ 0 := by nlinarith
    linarith
  · simp only [nonposStepLower, hodd, ↓reduceIte]
    have hk2 : 2 ≤ k := by omega
    have hch : 0 ≤ Ring.choose k 2 := choose_two_nonneg (by omega)
    have hmul : (c - 1) * k ≤ -2 := by nlinarith
    linarith

private lemma nonpos_superset_step {r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hck : -c = r - 2 * k) (hc0 : c ≤ 0) :
    frontierProjNonQI (r - 1) (1 - c) ⊆ frontierProjNeg r c := by
  intro x hx
  have hcr_abs := hcr
  rw [abs_of_nonpos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  have hx_nonQI := mem_frontierProjNonQI_iff.mp hx
  have hx_lt : x < 0 := by omega
  refine mem_frontierProjNeg_iff.mpr ⟨mem_frontierProj_iff.mpr ?_, hx_lt⟩
  have hprev : (x, x + (1 - c)) ∈ parabolicSphere (0, 0) (r - 1) :=
    mem_frontierProj_iff.mp hx_nonQI.1
  have hadj : parabolicTaxicabGraph.Adj (x, x + (1 - c)) (x, x + c) := by
    rw [parabolicTaxicabGraph_adj]; right; left
    simp only [parabolicRight_apply, Prod.mk.injEq, true_and]; omega
  have hnot : (x, x + c) ∉ parabolicSphere (0, 0) ((r - 1) - 1) := by
    intro hmem
    have hsub : (r - 1) - 1 = r - 2 := by ring
    rw [hsub] at hmem
    have hx_r2 : x ∈ frontierProjNeg (r - 2) c := ⟨mem_frontierProj_iff.mpr hmem, hx_lt⟩
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [show c = -(r - 2) by omega, frontierProjNeg_antiDiag (by omega)] at hx_r2
      exact hx_r2
    · rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
      have hc_par2 : c ≡ r - 2 [ZMOD 2] := modEq_two_of_sub_eq (q := q - 1) (by linarith)
      rw [nonposStep_interval hrec hcr_abs hpar hck hc0, Set.mem_Icc] at hx
      by_cases hodd : k % 2 = 1
      · simp only [hodd, ↓reduceIte] at hx
        rw [nonpos_eval_even (k := k - 1) hrec (by omega) (by omega)
          (by rw [abs_of_nonpos hc0]; omega) hc_par2 (by omega) hc0, Set.mem_Icc] at hx_r2
        have hs1 : k - 1 + 1 = k := by ring
        rw [hs1] at hx_r2; linarith
      · simp only [hodd, ↓reduceIte] at hx
        rw [nonpos_eval_odd (k := k - 1) hrec (by omega) (by omega)
          (by rw [abs_of_nonpos hc0]; omega) hc_par2 (by omega) hc0, Set.mem_Icc] at hx_r2
        have hrec_ch := choose_two_add_self (k - 1)
        have hs1 : k - 1 + 1 = k := by ring
        rw [hs1] at hrec_ch; linarith
  have hplus : (r - 1) + 1 = r := by ring
  rw [← hplus]
  exact mem_parabolicSphere_add_one_of_adj (by omega) hprev hadj hnot

private def chainLower (r c k : ℤ) (j : ℕ) : ℤ :=
  if j = 0 then nonposStepLower r c k
  else if (k - (j : ℤ)) % 2 = 1 then
    (k - (j : ℤ)) - (r - 2 * (j : ℤ)) + c * (k - (j : ℤ) - 1) - Ring.choose (k - (j : ℤ)) 2
  else
    c * (k - (j : ℤ)) - Ring.choose (k - (j : ℤ) + 1) 2

private lemma chain_step_interval {r c k : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hck : -c = r - 2 * k) (hc0 : c ≤ 0)
    {j : ℕ} (hj : j < k.toNat) :
    (if j = 0 then frontierProjNonQI (r - 1) (1 - c)
     else frontierProjNonQI (r - 2 * (j : ℤ)) c) =
      Set.Icc (chainLower r c k j) (chainLower r c k (j + 1) - 1) := by
  have hcr_abs := hcr
  rw [abs_of_nonpos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  have hK : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  rcases eq_or_ne j 0 with rfl | hj0
  · have h1_ne : (1 : ℕ) ≠ 0 := by omega
    simp only [↓reduceIte, chainLower, h1_ne, Nat.cast_one, zero_add]
    rw [nonposStep_interval hrec hcr_abs hpar hck hc0]
    by_cases hodd : k % 2 = 1
    · have hk1_even : ¬ ((k - 1) % 2 = 1) := by omega
      rw [ite_eq_left hodd, ite_eq_right hk1_even]
      have hs1 : k - 1 + 1 = k := by ring
      rw [hs1]
    · have hk1_odd : (k - 1) % 2 = 1 := by omega
      rw [ite_eq_right hodd, ite_eq_left hk1_odd]
      have hrec_ch := choose_two_add_self (k - 1)
      have hs1 : k - 1 + 1 = k := by ring
      rw [hs1] at hrec_ch
      congr 1; linarith
  · simp only [hj0, ↓reduceIte, chainLower, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      Nat.cast_add, Nat.cast_one]
    rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
    have hc_par : c ≡ r - 2 * (j : ℤ) [ZMOD 2] :=
      modEq_two_of_sub_eq (q := q - (j : ℤ)) (by linarith)
    rw [← frontierProjNeg_eq_frontierProjNonQI_of_abs_lt (by rw [abs_of_nonpos hc0]; omega)]
    by_cases hodd : (k - (j : ℤ)) % 2 = 1
    · have hodd_next : ¬ ((k - ((j : ℤ) + 1)) % 2 = 1) := by omega
      rw [ite_eq_left hodd, ite_eq_right hodd_next]
      rw [nonpos_eval_odd (k := k - (j : ℤ)) hrec (by omega) (by omega)
        (by rw [abs_of_nonpos hc0]; omega) hc_par (by omega) hc0]
      have hs1 : k - ((j : ℤ) + 1) + 1 = k - (j : ℤ) := by ring
      rw [hs1]; congr 1; ring
    · have hodd_next : (k - ((j : ℤ) + 1)) % 2 = 1 := by omega
      rw [ite_eq_right hodd, ite_eq_left hodd_next]
      rw [nonpos_eval_even (k := k - (j : ℤ)) hrec (by omega) (by omega)
        (by rw [abs_of_nonpos hc0]; omega) hc_par (by omega) hc0]
      have hrec_ch1 := choose_two_add_self (k - (j : ℤ))
      have hrec_ch2 := choose_two_add_self (k - (j : ℤ) - 1)
      have hs1 : k - ((j : ℤ) + 1) = k - (j : ℤ) - 1 := by ring
      have hs2 : k - (j : ℤ) - 1 + 1 = k - (j : ℤ) := by ring
      rw [hs2] at hrec_ch2
      rw [hs1]; congr 1; linarith

private lemma mem_nonpos_target_of_ge_lower {r c k x : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hck : -c = r - 2 * k) (hc0 : c ≤ 0)
    (hx : x ∈ frontierProjNeg r c) (hlo : nonposStepLower r c k ≤ x) :
    x ∈ frontierProjNonQI (r - 1) (1 - c) := by
  by_contra hnot
  have hcr_abs := hcr
  rw [abs_of_nonpos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  set K : ℕ := k.toNat
  have hK : (K : ℤ) = k := Int.toNat_of_nonneg (by omega)
  have hK1 : 1 ≤ K := by omega
  have hx_lt : x < 0 := (mem_frontierProjNeg_iff.mp hx).2
  have hcover : ∀ m : ℕ, 1 ≤ m → m ≤ K → x ≤ chainLower r c k m - 1 →
      ∃ j : ℕ, 1 ≤ j ∧ j < m ∧ x ∈ frontierProjNonQI (r - 2 * (j : ℤ)) c := by
    intro m hm1 hmK hxm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases m with _ | m
      · exfalso
        have h0 := chain_step_interval hrec hcr_abs hpar hck hc0 (j := 0) (by omega)
        simp only [↓reduceIte, chainLower] at h0
        apply hnot; rw [h0, Set.mem_Icc]; exact ⟨hlo, hxm⟩
      · by_cases hle_prev : x ≤ chainLower r c k (m + 1) - 1
        · obtain ⟨j, hj1, hjm, hjx⟩ := ih (by omega) (by omega) hle_prev
          exact ⟨j, hj1, Nat.lt_succ_of_lt hjm, hjx⟩
        · refine ⟨m + 1, by omega, Nat.lt_succ_self (m + 1), ?_⟩
          have hm_step := chain_step_interval hrec hcr_abs hpar hck hc0 (j := m + 1) (by omega)
          have hm_ne : m + 1 ≠ 0 := by omega
          simp only [hm_ne, ↓reduceIte] at hm_step
          rw [hm_step, Set.mem_Icc]; exact ⟨by omega, hxm⟩
  have hLK : chainLower r c k K = 0 := by
    have hK_ne : K ≠ 0 := by omega
    have hc1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
    simp only [chainLower, hK_ne, ↓reduceIte, hK, sub_self, mul_zero, zero_add, hc1]
    omega
  have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧ x ∈ frontierProjNonQI (r - 2 * (j : ℤ)) c := by
    by_cases hlt0 : x ≤ -1
    · obtain ⟨j, hj1, hjK, hjx⟩ := hcover K hK1 le_rfl (by omega)
      exact ⟨j, hj1, le_of_lt hjK, hjx⟩
    · refine ⟨K, hK1, le_rfl, ?_⟩
      have hK_eq : r - 2 * (K : ℤ) = -c := by omega
      have h_anti := frontierProjNonQI_antiDiag (r := -c) (by omega)
      rw [neg_neg] at h_anti
      rw [hK_eq, h_anti, Set.mem_Icc]
      omega
  rcases hex with ⟨j, hj1, hjK, hjx⟩
  have hdist_j := mem_frontierProj_iff.mp (mem_frontierProjNonQI_iff.mp hjx).1
  have hdist_r := mem_frontierProj_iff.mp (mem_frontierProjNeg_iff.mp hx).1
  omega

private lemma nonpos_step_sub_one_bound {r c k y : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hck : -c = r - 2 * k) (hc0 : c ≤ 0)
    (hy : y ∈ frontierProjNeg (r - 1) (c - 1)) :
    nonposStepLower r c k + 1 ≤ y := by
  rw [abs_of_nonpos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [show c - 1 = -(r - 1) by omega, frontierProjNeg_antiDiag (by omega)] at hy
    exact False.elim hy
  · have hle_c1 : c - 1 ≤ 0 := by omega
    have hle2 : |c - 1| ≤ (r - 1) - 2 := by rw [abs_of_nonpos hle_c1]; omega
    rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
    have hpar2 : c - 1 ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q) (by linarith)
    by_cases hodd : k % 2 = 1
    · rw [nonpos_eval_even (k := k - 1) hrec (by omega) le_rfl hle2 hpar2 (by omega) hle_c1,
        Set.mem_Icc] at hy
      simp only [nonposStepLower, hodd, ↓reduceIte]
      have hrec_ch := choose_two_add_self (k - 1)
      have hs1 : k - 1 + 1 = k := by ring
      rw [hs1] at hy hrec_ch; linarith
    · rw [nonpos_eval_odd (k := k - 1) hrec (by omega) le_rfl hle2 hpar2 (by omega) hle_c1,
        Set.mem_Icc] at hy
      simp only [nonposStepLower, hodd, ↓reduceIte]
      have hrec_ch := choose_two_add_self (k - 1)
      have hs1 : k - 1 + 1 = k := by ring
      rw [hs1] at hrec_ch; linarith

private lemma nonpos_step_add_one_bound {r c k y : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hck : -c = r - 2 * k) (hc0 : c ≤ 0)
    (hy : y ∈ frontierProjNeg (r - 1) (c + 1)) :
    nonposStepLower r c k ≤ y := by
  rw [abs_of_nonpos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
  by_cases hc_zero : c = 0
  · subst hc_zero
    simp only [zero_add] at hy
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · have hr2 : r - 1 = 1 := by omega
      rw [hr2, frontierProjNeg_diag zero_le_one, Set.mem_Icc] at hy
      have hc0_ch : Ring.choose (1 - 1 : ℤ) 2 = 0 := by
        have h := two_mul_choose_two (1 - 1); omega
      simp only [nonposStepLower, Int.one_emod_two, ↓reduceIte, hc0_ch]
      omega
    · have hle2 : |(1 : ℤ)| ≤ (r - 1) - 2 := by rw [abs_of_pos zero_lt_one]; omega
      have hpar2 : (1 : ℤ) ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q - 1) (by linarith)
      by_cases hodd : k % 2 = 1
      · rw [pos_eval_even (k := k - 1) hrec (by omega) le_rfl hle2 hpar2 (by omega) zero_lt_one,
          Set.mem_Icc] at hy
        simp only [nonposStepLower, hodd, ↓reduceIte]; linarith
      · rw [pos_eval_odd (k := k - 1) hrec (by omega) le_rfl hle2 hpar2 (by omega) zero_lt_one,
          Set.mem_Icc] at hy
        simp only [nonposStepLower, hodd, ↓reduceIte]
        have hs1 : k - 1 + 1 = k := by ring
        rw [hs1] at hy; linarith
  · have hle_c1 : c + 1 ≤ 0 := by omega
    have hpar2 : c + 1 ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q - 1) (by linarith)
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp only [nonposStepLower, Int.one_emod_two, ↓reduceIte]
      have hc0_ch : Ring.choose (1 - 1 : ℤ) 2 = 0 := by
        have h := two_mul_choose_two (1 - 1); omega
      have hc1_ch : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
      by_cases hr3 : r = 3
      · subst hr3
        rw [show c + 1 = 0 by omega] at hy
        rw [nonpos_eval_odd (k := 1) hrec (by omega) le_rfl (by simp) (by decide)
          (by norm_num : -(0 : ℤ) = (3 - 1) - 2 * 1) le_rfl, Set.mem_Icc] at hy
        linarith
      · have hle2 : |c + 1| ≤ (r - 1) - 2 := by rw [abs_of_nonpos hle_c1]; omega
        rw [nonpos_eval_odd (k := 1) hrec (by omega) le_rfl hle2 hpar2 (by omega) hle_c1,
          Set.mem_Icc] at hy
        linarith
    · have hle2 : |c + 1| ≤ (r - 1) - 2 := by rw [abs_of_nonpos hle_c1]; omega
      by_cases hodd : k % 2 = 1
      · rw [nonpos_eval_odd (k := k) hrec (by omega) le_rfl hle2 hpar2 (by omega) hle_c1,
          Set.mem_Icc] at hy
        simp only [nonposStepLower, hodd, ↓reduceIte]
        have hrec_ch := choose_two_add_self (k - 1)
        have hs1 : k - 1 + 1 = k := by ring
        rw [hs1] at hrec_ch; linarith
      · rw [nonpos_eval_even (k := k) hrec (by omega) le_rfl hle2 hpar2 (by omega) hle_c1,
          Set.mem_Icc] at hy
        simp only [nonposStepLower, hodd, ↓reduceIte]
        have hrec_ch := choose_two_add_self k
        linarith

private lemma not_mem_frontierProjNeg_of_lt_lower {r c k x : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hck : -c = r - 2 * k) (hc0 : c ≤ 0)
    (hx : x ∈ frontierProjNeg r c) (hlt : x < nonposStepLower r c k) : False := by
  have hcr_abs := hcr
  rw [abs_of_nonpos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  have hL_le : nonposStepLower r c k ≤ -1 := nonposStepLower_le_neg_one hcr_abs hck hc0
  have hx_lt : x < 0 := (mem_frontierProjNeg_iff.mp hx).2
  have hx_le_neg2 : x ≤ -2 := by linarith
  have hx_r : x ∈ frontierProj ((r - 1) + 1) c := by
    have hplus : (r - 1) + 1 = r := by ring
    rw [hplus]; exact (mem_frontierProjNeg_iff.mp hx).1
  rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
  rcases mem_frontierProj_add_one_cases (by linarith) hx_r with h | h | h | h | h | h
  · by_cases hc_zero : c = 0
    · subst hc_zero
      simp only [mul_zero, add_zero] at h
      have hnonQI : x + 1 ∈ frontierProjNonQI (r - 1) (-1) :=
        mem_frontierProjNonQI_iff.mpr ⟨h, Or.inr (by omega)⟩
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · rw [show r - 1 = 1 by omega, frontierProjNonQI_antiDiag zero_le_one, Set.mem_Icc] at hnonQI
        omega
      · have habs_lt : |(-1 : ℤ)| < r - 1 := by rw [abs_of_neg (by omega)]; omega
        have hmem' : x + 1 ∈ frontierProjNeg (r - 1) (-1) := by
          rw [frontierProjNeg_eq_frontierProjNonQI_of_abs_lt habs_lt]; exact hnonQI
        have hle2 : |(-1 : ℤ)| ≤ (r - 1) - 2 := by rw [abs_of_neg (by omega)]; omega
        have hpar2 : (-1 : ℤ) ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q) (by linarith)
        by_cases hodd : k % 2 = 1
        · rw [nonpos_eval_even (k := k - 1) hrec (by omega) le_rfl hle2 hpar2 (by omega) (by omega),
            Set.mem_Icc] at hmem'
          simp only [nonposStepLower, hodd, ↓reduceIte] at hlt
          have hrec_ch := choose_two_add_self (k - 1)
          have hs1 : k - 1 + 1 = k := by ring
          rw [hs1] at hmem' hrec_ch; linarith
        · rw [nonpos_eval_odd (k := k - 1) hrec (by omega) le_rfl hle2 hpar2 (by omega) (by omega),
            Set.mem_Icc] at hmem'
          simp only [nonposStepLower, hodd, ↓reduceIte] at hlt
          have hrec_ch := choose_two_add_self (k - 1)
          have hs1 : k - 1 + 1 = k := by ring
          rw [hs1] at hrec_ch; linarith
    · have hc_neg : c ≤ -1 := by omega
      have hmem : x + 2 * c + 1 ∈ frontierProjNeg (r - 1) (-c - 1) := by
        rw [show -(c + 1) = -c - 1 by ring] at h
        exact mem_frontierProjNeg_iff.mpr ⟨h, by omega⟩
      by_cases hc_neg1 : c = -1
      · subst hc_neg1
        have hmem' : x - 1 ∈ frontierProjNeg (r - 1) 0 := by
          convert hmem using 2 <;> ring
        have hpar2 : (0 : ℤ) ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q - 1) (by linarith)
        have hle2 : |(0 : ℤ)| ≤ (r - 1) - 2 := by simp; omega
        by_cases hodd : k % 2 = 1
        · rw [nonpos_eval_odd (k := k) hrec (by omega) le_rfl hle2 hpar2 (by omega) le_rfl,
            Set.mem_Icc] at hmem'
          simp only [nonposStepLower, hodd, ↓reduceIte] at hlt
          have hrec_ch := choose_two_add_self (k - 1)
          have hs1 : k - 1 + 1 = k := by ring
          rw [hs1] at hrec_ch; linarith
        · rw [nonpos_eval_even (k := k) hrec (by omega) le_rfl hle2 hpar2 (by omega) le_rfl,
            Set.mem_Icc] at hmem'
          simp only [nonposStepLower, hodd, ↓reduceIte] at hlt
          have hrec_ch := choose_two_add_self k
          linarith
      · have hpos1 : 0 < -c - 1 := by omega
        have hle2 : |-c - 1| ≤ (r - 1) - 2 := by rw [abs_of_pos hpos1]; omega
        have hpar2 : -c - 1 ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q + c) (by linarith)
        by_cases hodd : k % 2 = 1
        · rw [pos_eval_odd (k := k) hrec (by omega) le_rfl hle2 hpar2 (by omega) hpos1,
            Set.mem_Icc] at hmem
          simp only [nonposStepLower, hodd, ↓reduceIte] at hlt
          have hrec_ch := choose_two_add_self k
          have hrec_ch2 := choose_two_add_self (k - 1)
          have hs1 : k - 1 + 1 = k := by ring
          rw [hs1] at hrec_ch2; linarith
        · rw [pos_eval_even (k := k) hrec (by omega) le_rfl hle2 hpar2 (by omega) hpos1,
            Set.mem_Icc] at hmem
          simp only [nonposStepLower, hodd, ↓reduceIte] at hlt
          linarith
  · rw [show -(c - 1) = 1 - c by ring] at h
    have hnonQI : x ∈ frontierProjNonQI (r - 1) (1 - c) :=
      mem_frontierProjNonQI_iff.mpr ⟨h, Or.inl hx_lt⟩
    rw [nonposStep_interval hrec hcr_abs hpar hck hc0, Set.mem_Icc] at hnonQI
    rcases hnonQI with ⟨hlo_x, _⟩
    linarith
  · have hb := nonpos_step_add_one_bound hrec hcr_abs hpar hck hc0
      (mem_frontierProjNeg_iff.mpr ⟨h, by omega⟩); linarith
  · have hb := nonpos_step_sub_one_bound hrec hcr_abs hpar hck hc0
      (mem_frontierProjNeg_iff.mpr ⟨h, by omega⟩); linarith
  · have hb := nonpos_step_sub_one_bound hrec hcr_abs hpar hck hc0
      (mem_frontierProjNeg_iff.mpr ⟨h, hx_lt⟩); linarith
  · have hb := nonpos_step_add_one_bound hrec hcr_abs hpar hck hc0
      (mem_frontierProjNeg_iff.mpr ⟨h, hx_lt⟩); linarith

private lemma frontierProjNeg_recursion_nonpos_at {r c : ℤ}
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hc0 : c ≤ 0) :
    SatisfiesNegSliceRecursion r c := by
  have hcr_abs := hcr
  rw [abs_of_nonpos hc0] at hcr
  rw [satisfiesNegSliceRecursion_def, ite_eq_left hc0, signedCounter_of_nonpos hc0]
  rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
  have hk_dvd : (2 : ℤ) ∣ r - (-c) := ⟨q + c, by linarith⟩
  rcases hk_dvd with ⟨k, hk⟩
  have hck : -c = r - 2 * k := by linarith
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hlo : nonposStepLower r c k ≤ x
    · exact mem_nonpos_target_of_ge_lower hrec hcr_abs hpar hck hc0 hx hlo
    · exact False.elim
        (not_mem_frontierProjNeg_of_lt_lower hrec hcr_abs hpar hck hc0 hx (not_le.mp hlo))
  · exact nonpos_superset_step hrec hcr_abs hpar hck hc0

private lemma frontierProjNeg_closed_pos_of_nonpos_at {r c k : ℤ}
    (hrec_r : ∀ c' : ℤ, |c'| ≤ r - 2 → c' ≡ r [ZMOD 2] → c' ≤ 0 →
      SatisfiesNegSliceRecursion r c')
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hck : c = r - 2 * k)
    (hc0 : 0 < c) :
    frontierProjNeg r c = (· + (-c * k - Ring.choose k 2)) '' Set.Icc (k - r) (-1) := by
  rw [abs_of_pos hc0] at hcr
  have hk1 : 1 ≤ k := by omega
  rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
  have hneg_le : |-c| ≤ r - 2 := by rw [abs_neg, abs_of_pos hc0]; exact hcr
  have hneg_par : -c ≡ r [ZMOD 2] := modEq_two_of_sub_eq (q := q + c) (by linarith)
  have hneg_step := hrec_r (-c) hneg_le hneg_par (by omega)
  rw [satisfiesNegSliceRecursion_def, ite_eq_left (by omega),
    signedCounter_of_nonpos (by omega)] at hneg_step
  rw [show 1 - -c = 1 + c by ring] at hneg_step
  have hneg_closed : frontierProjNeg r (-c) =
      Set.Icc (k - r - c * (k - 1) - Ring.choose k 2) (-1 - c * (k - 1) - Ring.choose k 2) := by
    rw [hneg_step]
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · rw [show 1 + c = r - 1 by omega, frontierProjNonQI_diag (by omega)]
      have hc1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
      rw [hc1]; congr 1 <;> omega
    · have h1c_pos : 0 < 1 + c := by omega
      have h1c_le : |1 + c| ≤ (r - 1) - 2 := by rw [abs_of_pos h1c_pos]; omega
      have h1c_par : 1 + c ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q - 1) (by linarith)
      rw [← frontierProjNeg_eq_frontierProjNonQI_of_abs_lt (by omega),
        pos_eval_even (k := k - 1) hrec (by omega) le_rfl h1c_le h1c_par (by omega) h1c_pos]
      have hrec_ch := choose_two_add_self (k - 1)
      have hs1 : k - 1 + 1 = k := by ring
      rw [hs1] at hrec_ch; congr 1 <;> linarith
  rw [image_add_right_Icc]
  ext x
  simp only [mem_frontierProjNeg_iff, Set.mem_Icc]
  have hrefl : x ∈ frontierProj r c ↔ x + c ∈ frontierProj r (-c) := by
    have h := mem_frontierProj_neg_iff (x := x + c) (r := r) (c := c)
    simpa [add_sub_cancel_right] using h.symm
  constructor
  · rintro ⟨hx, hx_lt⟩
    by_cases hxc : x + c < 0
    · have hmem : x + c ∈ frontierProjNeg r (-c) := ⟨hrefl.mp hx, hxc⟩
      rw [hneg_closed, Set.mem_Icc] at hmem
      constructor <;> linarith
    · exfalso
      have hnonneg : x + c ∈ frontierProj r (-c) ∩ {y : ℤ | 0 ≤ y} :=
        ⟨hrefl.mp hx, not_lt.mp hxc⟩
      have hneg_lt : -c < 0 := by omega
      have hneg_lo : -(r - 2) ≤ -c := by linarith
      have hneg_k : -(-c) = r - 2 * k := by rw [neg_neg]; exact hck
      rw [frontierProj_inter_nonneg_of_neg hr hneg_lo hneg_lt hneg_k, Set.mem_Icc] at hnonneg
      have hch_rk : 0 ≤ Ring.choose (r - k) 2 := choose_two_nonneg (by omega)
      have h2_le : 2 ≤ r - k := by omega
      have hprod : 2 * c ≤ (r - k) * (r - k - 1) := by nlinarith
      have htwo := two_mul_choose_two (r - k)
      linarith
  · rintro ⟨hlo, hhi⟩
    have hch_k : 0 ≤ Ring.choose k 2 := choose_two_nonneg (by omega)
    have hmul : 1 ≤ c * k := by nlinarith
    have hmem : x + c ∈ frontierProjNeg r (-c) := by
      rw [hneg_closed, Set.mem_Icc]
      constructor <;> linarith
    exact ⟨hrefl.mpr hmem.1, by linarith⟩

private lemma frontierProjNeg_recursion_pos_at {r c : ℤ}
    (hrec_r : ∀ c' : ℤ, |c'| ≤ r - 2 → c' ≡ r [ZMOD 2] → c' ≤ 0 →
      SatisfiesNegSliceRecursion r c')
    (hrec : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ r - 1 → |c'| ≤ r' - 2 → c' ≡ r' [ZMOD 2] →
      SatisfiesNegSliceRecursion r' c')
    (hr : 0 ≤ r) (hcr : |c| ≤ r - 2) (hpar : c ≡ r [ZMOD 2]) (hc0 : 0 < c) :
    SatisfiesNegSliceRecursion r c := by
  have hcr_abs := hcr
  rw [abs_of_pos hc0] at hcr
  rw [satisfiesNegSliceRecursion_def, ite_eq_right (not_le.mpr hc0), signedCounter_of_pos hc0]
  rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
  rcases (⟨q, hq⟩ : (2 : ℤ) ∣ r - c) with ⟨k, hk⟩
  have hck : c = r - 2 * k := by linarith
  have hk1 : 1 ≤ k := by omega
  rw [frontierProjNeg_closed_pos_of_nonpos_at hrec_r hrec hr hcr_abs hpar hck hc0,
    image_add_right_Icc]
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [show -(c + 1) = -(r - 1) by omega, frontierProjNonQI_antiDiag (by omega),
      image_add_right_Icc]
    have hc1 : Ring.choose (1 : ℤ) 2 = 0 := by have h := two_mul_choose_two 1; omega
    rw [hc1]; congr 1 <;> omega
  · have hzc_le : -(c + 1) ≤ 0 := by omega
    have hzc_abs : |-(c + 1)| ≤ (r - 1) - 2 := by rw [abs_of_nonpos hzc_le]; omega
    have hzc_par : -(c + 1) ≡ r - 1 [ZMOD 2] := modEq_two_of_sub_eq (q := q + c) (by linarith)
    rw [← frontierProjNeg_eq_frontierProjNonQI_of_abs_lt (by omega),
      nonpos_eval_odd (k := k - 1) hrec (by omega) le_rfl hzc_abs hzc_par (by omega) hzc_le,
      image_add_right_Icc]
    have hrec_ch := choose_two_add_self (k - 1)
    have hs1 : k - 1 + 1 = k := by ring
    rw [hs1] at hrec_ch; congr 1 <;> linarith

/-- Lemma 5.1 (`\label{lemma7}`): unconditional signed-counter recursion for negative frontier
projections: for every $r \ge 0$ and $c \in \mathbb{Z}$ with $|c| \le r - 2$ and
$c \equiv r \pmod{2}$,
$\mathcal{S}_-(r, c) = \mathcal{S}_{\notin \mathcal{Q}_{\mathrm{I}}}(r - 1, z(c))$ if $c \le 0$, and
$\mathcal{S}_-(r, c) = \mathcal{S}_{\notin \mathcal{Q}_{\mathrm{I}}}(r - 1, z(c)) + z(c) - c$ if
$c > 0$. -/
theorem frontierProjNeg_recursion {r c : ℤ} (hr : 0 ≤ r) (hcr : |c| ≤ r - 2)
    (hpar : c ≡ r [ZMOD 2]) :
    frontierProjNeg r c =
      if c ≤ 0 then frontierProjNonQI (r - 1) (signedCounter c)
      else (· + (signedCounter c - c)) '' frontierProjNonQI (r - 1) (signedCounter c) := by
  change SatisfiesNegSliceRecursion r c
  lift r to ℕ using hr
  induction r using Nat.strong_induction_on generalizing c with
  | _ N ih =>
    have hrec_prev : ∀ r' c' : ℤ, 0 ≤ r' → r' ≤ (N : ℤ) - 1 → |c'| ≤ r' - 2 →
        c' ≡ r' [ZMOD 2] → SatisfiesNegSliceRecursion r' c' := by
      intro r' c' hr' hr'N hcr' hpar'
      lift r' to ℕ using hr'
      exact ih r' (by omega) hcr' hpar'
    have hrec_nonpos : ∀ c' : ℤ, |c'| ≤ (N : ℤ) - 2 → c' ≡ (N : ℤ) [ZMOD 2] → c' ≤ 0 →
        SatisfiesNegSliceRecursion (N : ℤ) c' :=
      fun c' hcr' hpar' hc'0 ↦ frontierProjNeg_recursion_nonpos_at hrec_prev hcr' hpar' hc'0
    by_cases hc0 : c ≤ 0
    · exact hrec_nonpos c hcr hpar hc0
    · exact frontierProjNeg_recursion_pos_at hrec_nonpos hrec_prev (Int.natCast_nonneg N) hcr hpar
        (not_le.mp hc0)

/-- Strict $\mathcal{S}_-$ form of Lemma 5.1 away from the upper extreme $c = r - 2 > 0$:
whenever $c \le 0$ or $c < r - 2$, both sides of the recursion are expressed directly in terms
of `frontierProjNeg`. -/
theorem frontierProjNeg_recursion_of_not_top {r c : ℤ} (hr : 0 ≤ r) (hcr : |c| ≤ r - 2)
    (hpar : c ≡ r [ZMOD 2]) (htop : c ≤ 0 ∨ c < r - 2) :
    frontierProjNeg r c =
      if c ≤ 0 then frontierProjNeg (r - 1) (signedCounter c)
      else (· + (signedCounter c - c)) '' frontierProjNeg (r - 1) (signedCounter c) := by
  rw [frontierProjNeg_recursion hr hcr hpar]
  by_cases hc0 : c ≤ 0
  · rw [abs_of_nonpos hc0] at hcr
    rw [ite_eq_left hc0, ite_eq_left hc0]
    by_cases hbot : c = -(r - 2)
    · have hzc : signedCounter c = r - 1 := by rw [signedCounter_of_nonpos hc0]; omega
      rw [hzc, frontierProjNonQI_diag (by omega), frontierProjNeg_diag (by omega)]
    · have habs_lt : |signedCounter c| < r - 1 := by
        rw [abs_signedCounter, abs_of_nonpos hc0]; omega
      exact (frontierProjNeg_eq_frontierProjNonQI_of_abs_lt habs_lt).symm
  · have hc_pos : 0 < c := not_le.mp hc0
    rw [abs_of_pos hc_pos] at hcr
    rw [ite_eq_right hc0, ite_eq_right hc0]
    have habs_lt : |signedCounter c| < r - 1 := by
      rw [abs_signedCounter, abs_of_pos hc_pos]; omega
    rw [frontierProjNeg_eq_frontierProjNonQI_of_abs_lt habs_lt]

end UnconditionalRecursion

section TheoremOneCharacterization

/-- Theorem 1 Part II(b) (`\eqref{eqChar1}`): for $r \ge 0$, $-r + 2 \le c \le 0$, and
$c \equiv r \pmod{2}$ with $|c| = r - 2k$, explicit translated-interval characterization of
$\mathcal{S}_-(r, c)$. -/
theorem frontierProjNeg_of_nonpos {r c k : ℤ} (hr : 0 ≤ r) (hcr : -r + 2 ≤ c) (hc0 : c ≤ 0)
    (hpar : c ≡ r [ZMOD 2]) (hck : |c| = r - 2 * k) :
    frontierProjNeg r c =
      if k % 2 = 1 then
        (· + (c * (k - 1) - Ring.choose k 2)) '' Set.Icc (k - r) (-1)
      else
        (· + (c * k - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1) :=
  frontierProjNeg_of_recursion_nonpos
    (fun _ _ hr' _ hcr' hpar' ↦ frontierProjNeg_recursion hr' hcr' hpar')
    hr le_rfl (by rw [abs_of_nonpos hc0]; omega) hpar hck hc0

/-- Theorem 1 Part II(c) (`\eqref{eqChar2}`): for $r \ge 0$, $0 < c \le r - 2$, and
$c \equiv r \pmod{2}$ with $|c| = r - 2k$, explicit translated-interval characterization of
$\mathcal{S}_-(r, c)$. -/
theorem frontierProjNeg_of_pos {r c k : ℤ} (hr : 0 ≤ r) (hc0 : 0 < c) (hcr : c ≤ r - 2)
    (hpar : c ≡ r [ZMOD 2]) (hck : |c| = r - 2 * k) :
    frontierProjNeg r c =
      if k % 2 = 1 then
        (· + (-c * (k + 1) - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1)
      else
        (· + (-c * k - Ring.choose k 2)) '' Set.Icc (k - r) (-1) :=
  frontierProjNeg_of_recursion_pos
    (fun _ _ hr' _ hcr' hpar' ↦ frontierProjNeg_recursion hr' hcr' hpar')
    hr le_rfl (by rw [abs_of_pos hc0]; omega) hpar hck hc0

/-- Decomposition of $\mathcal{S}(r, c)$ into its negative part $\mathcal{S}_-(r, c)$ and its
nonnegative part $\mathcal{S}(r, c) \cap \mathbb{Z}_{\ge 0}$, expressed directly as a union of two
explicit closed integer intervals whenever $|c| < r$ and $c \equiv r \pmod{2}$ with
$|c| = r - 2k$. -/
theorem frontierProj_eq_of_abs_lt {r c k : ℤ} (hr : 0 ≤ r) (habs : |c| < r)
    (hpar : c ≡ r [ZMOD 2]) (hck : |c| = r - 2 * k) :
    frontierProj r c =
      (if c ≤ 0 then
        if k % 2 = 1 then
          (· + (c * (k - 1) - Ring.choose k 2)) '' Set.Icc (k - r) (-1)
        else
          (· + (c * k - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1)
      else
        if k % 2 = 1 then
          (· + (-c * (k + 1) - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1)
        else
          (· + (-c * k - Ring.choose k 2)) '' Set.Icc (k - r) (-1)) ∪
      (if 0 ≤ c then
        Set.Icc (Ring.choose (r - 1 - k) 2 + k) (Ring.choose (r - k) 2 + k)
      else
        Set.Icc (Ring.choose (r - k) 2 + 1) (Ring.choose (r - k + 1) 2)) := by
  have hsub2 : |c| ≤ r - 2 := by
    rcases Int.modEq_iff_dvd.mp hpar with ⟨m, hm⟩
    rcases abs_cases c with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩ <;> omega
  have hsplit : frontierProj r c = frontierProjNeg r c ∪ (frontierProj r c ∩ {x : ℤ | 0 ≤ x}) := by
    ext x
    simp only [Set.mem_union, mem_frontierProjNeg_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases hx0 : x < 0
    · simp [hx0]
    · have hge : 0 ≤ x := not_lt.mp hx0
      simp [hx0, hge]
  rw [hsplit, frontierProj_inter_nonneg hr habs hpar hck]
  congr 1
  by_cases hc0 : c ≤ 0
  · rw [abs_of_nonpos hc0] at hsub2
    rw [ite_eq_left hc0]
    exact frontierProjNeg_of_nonpos hr (by linarith) hc0 hpar hck
  · have hpos : 0 < c := not_le.mp hc0
    rw [abs_of_pos hpos] at hsub2
    rw [ite_eq_right hc0]
    exact frontierProjNeg_of_pos hr hpos (by linarith) hpar hck

/-- Full Theorem 1 (`\label{Theorem0}`): complete characterization of all frontier projections
$\mathcal{S}(r, c)$ and $\mathcal{S}_-(r, c)$ for every integer radius $r \ge 0$ and every
$c \in \mathbb{Z}$, combining Parts I, II(a), II(b), II(c), and II(d). -/
theorem frontierProj_characterization {r c : ℤ} (hr : 0 ≤ r) :
    ((¬ (c ≡ r [ZMOD 2]) ∨ r < |c|) → frontierProj r c = ∅) ∧
    (|c| < r → c ≡ r [ZMOD 2] → ∀ k : ℤ, |c| = r - 2 * k →
      frontierProj r c ∩ {x : ℤ | 0 ≤ x} =
        if 0 ≤ c then
          Set.Icc (Ring.choose (r - 1 - k) 2 + k) (Ring.choose (r - k) 2 + k)
        else
          Set.Icc (Ring.choose (r - k) 2 + 1) (Ring.choose (r - k + 1) 2)) ∧
    (-r + 2 ≤ c → c ≤ 0 → c ≡ r [ZMOD 2] → ∀ k : ℤ, |c| = r - 2 * k →
      frontierProjNeg r c =
        if k % 2 = 1 then
          (· + (c * (k - 1) - Ring.choose k 2)) '' Set.Icc (k - r) (-1)
        else
          (· + (c * k - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1)) ∧
    (0 < c → c ≤ r - 2 → c ≡ r [ZMOD 2] → ∀ k : ℤ, |c| = r - 2 * k →
      frontierProjNeg r c =
        if k % 2 = 1 then
          (· + (-c * (k + 1) - Ring.choose (k + 1) 2)) '' Set.Icc 0 (r - k - 1)
        else
          (· + (-c * k - Ring.choose k 2)) '' Set.Icc (k - r) (-1)) ∧
    (frontierProj r r = Set.Icc (-r) (Ring.choose r 2) ∧
      frontierProj r (-r) = Set.Icc 0 (Ring.choose (r + 1) 2)) :=
  ⟨fun h ↦ frontierProj_eq_empty_of_not_modEq_or_abs_gt hr h,
   fun habs hpar _ hck ↦ frontierProj_inter_nonneg hr habs hpar hck,
   fun hcr hc0 hpar _ hck ↦ frontierProjNeg_of_nonpos hr hcr hc0 hpar hck,
   fun hc0 hcr hpar _ hck ↦ frontierProjNeg_of_pos hr hc0 hcr hpar hck,
   ⟨frontierProj_diag hr, frontierProj_antiDiag hr⟩⟩

end TheoremOneCharacterization

end Papers.arxiv_2408_01864
