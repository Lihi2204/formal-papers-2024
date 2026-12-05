module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Espuny Díaz, Emma Hogan, Freddie
   Illingworth, Lukas Michel, Julien Portier, Jun Yan, "Exponential odd-distance sets under the
   Manhattan metric", arXiv:2410.18281 (v1), https://arxiv.org/abs/2410.18281. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_18281.Defs

/-!
# Optimality of Half-Integer Manhattan Odd-Distance Sets

Integer-lattice parity obstructions and the tight $2^n$ upper bound on Manhattan odd-distance sets
with half-integer coordinates for Alberto Espuny Díaz, Emma Hogan, Freddie Illingworth,
Lukas Michel, Julien Portier, and Jun Yan, *Exponential Odd-Distance Sets under the Manhattan
Metric* (`main.tex`).

## Main declarations

* **Integer-difference parity congruence and $\mathbb{Z}^n$ obstruction (`PiLp`)**:
  - `PiLp.exists_dist_intCast_and_add_modEq_two_of_sub_mem_intGrid`: for any three points
    `a, b, c` in Manhattan space `ℝⁿ` with `a - b ∈ ℤⁿ` and `b - c ∈ ℤⁿ`, the pairwise
    $\ell_1$-distances cast from integers `d₁, d₂, d₃` satisfying `d₁ + d₂ ≡ d₃ [ZMOD 2]`.
  - `PiLp.ncard_le_two_of_subset_intGrid_of_isOddDistanceSet`: every Manhattan odd-distance subset
    `P ⊆ ℤⁿ` satisfies `P.ncard ≤ 2`.
  - `PiLp.not_exists_subset_intGrid_isOddDistanceSet_three_le_ncard`: there is no Manhattan
    odd-distance subset `P ⊆ ℤⁿ` with `3 ≤ P.ncard`.
  - `PiLp.not_exists_subset_intGrid_isOddDistanceSet_ncard_eq_two_pow`: for `2 ≤ n`, there is no
    Manhattan odd-distance subset `P ⊆ ℤⁿ` of size `2 ^ n`.
* **Half-integer optimality bound (`PiLp`)**:
  - `PiLp.ncard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet`: every Manhattan odd-distance
    subset `P ⊆ (1/2 · ℤ)ⁿ` satisfies `P.ncard ≤ 2 ^ n`.
  - `PiLp.encard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet`: extended-cardinality form
    `P.encard ≤ 2 ^ n` for every Manhattan odd-distance subset `P ⊆ (1/2 · ℤ)ⁿ`.
* **Planar integer-lattice benchmark witness (`PiLp`)**:
  - `PiLp.planarIntTriple`, `PiLp.planarIntTriple_def`, `PiLp.mem_planarIntTriple`,
    `PiLp.planarIntTriple_spec`: the explicit three-point subset `{(0, 0), (1, 0), (0, 1)} ⊆ ℤ²`
    of cardinality `3` witnessing failure of the odd-distance property on `ℤ²`.

## Source correspondence

* `main.tex`:
  - Section 1 (`sec:intro`, lines 416–417) and Section 2 (lines 511–522):
    `PiLp.exists_dist_intCast_and_add_modEq_two_of_sub_mem_intGrid`,
    `PiLp.ncard_le_two_of_subset_intGrid_of_isOddDistanceSet`,
    `PiLp.not_exists_subset_intGrid_isOddDistanceSet_three_le_ncard`,
    `PiLp.not_exists_subset_intGrid_isOddDistanceSet_ncard_eq_two_pow`,
    `PiLp.planarIntTriple`, `PiLp.planarIntTriple_spec`.
  - Proposition 2 (`prop:best`, lines 421–424, 503–524):
    `PiLp.ncard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet`,
    `PiLp.encard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet`.
-/

public section

namespace Papers.arxiv_2410_18281

private lemma int_abs_modEq_two (z : ℤ) : |z| ≡ z [ZMOD 2] := by
  rcases abs_choice z with h | h
  · rw [h]
  · rw [h]
    change -z % 2 = z % 2
    omega

private lemma finset_sum_abs_modEq_two {ι : Type*} (s : Finset ι) (z : ι → ℤ) :
    (∑ i ∈ s, |z i|) ≡ (∑ i ∈ s, z i) [ZMOD 2] := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (int_abs_modEq_two (z a)).add ih

private def boolWeight {n : ℕ} (v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ v i = true).card

private lemma boolWeight_eq_sum {n : ℕ} (v : Fin n → Bool) :
    boolWeight v = ∑ i : Fin n, if v i = true then 1 else 0 := by
  rw [boolWeight, Finset.card_filter]

private lemma bool_indicator_add_eq (a b : Bool) :
    (if a = true then 1 else 0) + (if b = true then 1 else 0) =
      (if a ≠ b then 1 else 0) + 2 * (if a = true ∧ b = true then 1 else 0) := by
  cases a <;> cases b <;> decide

private lemma boolWeight_mod_two_eq_of_even_hammingDist {n : ℕ} {u v : Fin n → Bool}
    (h : (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i).card % 2 = 0) :
    boolWeight u % 2 = boolWeight v % 2 := by
  have hsum :
      boolWeight u + boolWeight v =
        (Finset.univ.filter fun i : Fin n ↦ u i ≠ v i).card +
          2 * (Finset.univ.filter fun i : Fin n ↦ u i = true ∧ v i = true).card := by
    rw [boolWeight_eq_sum, boolWeight_eq_sum, Finset.card_filter, Finset.card_filter,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simpa only [mul_ite, mul_one, mul_zero] using bool_indicator_add_eq (u i) (v i)
  omega

private def flipCoordZero {n : ℕ} (hn : 0 < n) (v : Fin n → Bool) : Fin n → Bool :=
  Function.update v ⟨0, hn⟩ (!v ⟨0, hn⟩)

private lemma flipCoordZero_involutive {n : ℕ} (hn : 0 < n) :
    Function.Involutive (flipCoordZero hn) := fun v ↦ by
  ext i
  by_cases hi : i = ⟨0, hn⟩
  · subst hi
    simp [flipCoordZero]
  · simp [flipCoordZero, hi]

private lemma boolWeight_flipCoordZero_mod_two_ne {n : ℕ} (hn : 0 < n) (v : Fin n → Bool) :
    boolWeight (flipCoordZero hn v) % 2 ≠ boolWeight v % 2 := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsplit_v :
      boolWeight v =
        (if v i₀ = true then 1 else 0) +
          ∑ i ∈ Finset.univ.erase i₀, if v i = true then 1 else 0 := by
    rw [boolWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  have hsplit_flip :
      boolWeight (flipCoordZero hn v) =
        (if (!v i₀) = true then 1 else 0) +
          ∑ i ∈ Finset.univ.erase i₀, if v i = true then 1 else 0 := by
    rw [boolWeight_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    refine congrArg₂ (· + ·) (by simp [flipCoordZero, i₀]) (Finset.sum_congr rfl fun i hi ↦ ?_)
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
    simp [flipCoordZero, i₀, hne]
  rw [hsplit_v, hsplit_flip]
  cases hv : v i₀ <;> simp <;> omega

private lemma two_mul_card_filter_boolWeight_mod_two {n : ℕ} (hn : 0 < n) {r : ℕ} (hr : r < 2) :
    2 * (Finset.univ.filter fun v : Fin n → Bool ↦ boolWeight v % 2 = r).card = 2 ^ n := by
  let E : Finset (Fin n → Bool) := Finset.univ.filter fun v ↦ boolWeight v % 2 = r
  let O : Finset (Fin n → Bool) := Finset.univ.filter fun v ↦ boolWeight v % 2 ≠ r
  have hdisj : Disjoint E O :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
  have hunion : E ∪ O = Finset.univ := by
    ext v
    by_cases h : boolWeight v % 2 = r <;> simp [E, O, h]
  have hsum : E.card + O.card = 2 ^ n := by
    have hcard := (Finset.card_union_of_disjoint hdisj).symm
    rw [hunion] at hcard
    simpa using hcard
  have heq : E.card = O.card := by
    refine Finset.card_bij (fun v _ ↦ flipCoordZero hn v) ?_ ?_ ?_
    · intro v hv
      have hvr : boolWeight v % 2 = r := (Finset.mem_filter.mp hv).2
      have hne := boolWeight_flipCoordZero_mod_two_ne hn v
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    · intro v₁ _ v₂ _ h
      exact (flipCoordZero_involutive hn).injective h
    · intro w hw
      have hwr : boolWeight w % 2 ≠ r := (Finset.mem_filter.mp hw).2
      have hne := boolWeight_flipCoordZero_mod_two_ne hn w
      refine ⟨flipCoordZero hn w, ?_, flipCoordZero_involutive hn w⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  change 2 * E.card = 2 ^ n
  omega

private noncomputable def isStrictHalfInt (x : ℝ) : Bool :=
  @decide (¬ ∃ k : ℤ, x = (k : ℝ)) (Classical.propDecidable _)

private lemma isStrictHalfInt_eq_false_iff {x : ℝ} :
    isStrictHalfInt x = false ↔ ∃ k : ℤ, x = (k : ℝ) := by
  simp [isStrictHalfInt]

private lemma isStrictHalfInt_eq_true_iff_of_mem_halfIntSet {x : ℝ} (hx : x ∈ Real.halfIntSet) :
    isStrictHalfInt x = true ↔ ∃ k : ℤ, x = (k : ℝ) + 1 / 2 := by
  constructor
  · intro h
    have hnot : ¬ ∃ k : ℤ, x = (k : ℝ) := by simpa [isStrictHalfInt] using h
    exact (Real.mem_halfIntSet_iff_exists_int_or_add_half.mp hx).resolve_left hnot
  · intro hhalf
    have hnot : ¬ ∃ k : ℤ, x = (k : ℝ) :=
      fun hint ↦ Real.not_exists_int_and_add_half x ⟨hint, hhalf⟩
    simpa [isStrictHalfInt] using hnot

private lemma exists_int_sub_of_isStrictHalfInt_eq {x y : ℝ}
    (hx : x ∈ Real.halfIntSet) (hy : y ∈ Real.halfIntSet)
    (heq : isStrictHalfInt x = isStrictHalfInt y) :
    ∃ m : ℤ, x - y = (m : ℝ) := by
  cases hbx : isStrictHalfInt x
  · have hby : isStrictHalfInt y = false := heq.symm.trans hbx
    obtain ⟨k₁, rfl⟩ := isStrictHalfInt_eq_false_iff.mp hbx
    obtain ⟨k₂, rfl⟩ := isStrictHalfInt_eq_false_iff.mp hby
    exact ⟨k₁ - k₂, by push_cast; ring⟩
  · have hby : isStrictHalfInt y = true := heq.symm.trans hbx
    obtain ⟨k₁, rfl⟩ := (isStrictHalfInt_eq_true_iff_of_mem_halfIntSet hx).mp hbx
    obtain ⟨k₂, rfl⟩ := (isStrictHalfInt_eq_true_iff_of_mem_halfIntSet hy).mp hby
    exact ⟨k₁ - k₂, by push_cast; ring⟩

private lemma exists_int_abs_sub_eq_add_ite {x y : ℝ}
    (hx : x ∈ Real.halfIntSet) (hy : y ∈ Real.halfIntSet) :
    ∃ m : ℤ,
      |x - y| = (m : ℝ) + if isStrictHalfInt x ≠ isStrictHalfInt y then (1 / 2 : ℝ) else 0 := by
  by_cases heq : isStrictHalfInt x = isStrictHalfInt y
  · obtain ⟨m, hm⟩ := exists_int_sub_of_isStrictHalfInt_eq hx hy heq
    refine ⟨|m|, ?_⟩
    simp [heq, hm, ← Int.cast_abs]
  · have hdiff : ∃ d : ℤ, x - y = (d : ℝ) + 1 / 2 := by
      cases hbx : isStrictHalfInt x
      · have hby : isStrictHalfInt y = true := by
          cases h : isStrictHalfInt y
          · exact (heq (hbx.trans h.symm)).elim
          · rfl
        obtain ⟨k₁, rfl⟩ := isStrictHalfInt_eq_false_iff.mp hbx
        obtain ⟨k₂, rfl⟩ := (isStrictHalfInt_eq_true_iff_of_mem_halfIntSet hy).mp hby
        exact ⟨k₁ - k₂ - 1, by push_cast; ring⟩
      · have hby : isStrictHalfInt y = false := by
          cases h : isStrictHalfInt y
          · rfl
          · exact (heq (hbx.trans h.symm)).elim
        obtain ⟨k₁, rfl⟩ := (isStrictHalfInt_eq_true_iff_of_mem_halfIntSet hx).mp hbx
        obtain ⟨k₂, rfl⟩ := isStrictHalfInt_eq_false_iff.mp hby
        exact ⟨k₁ - k₂, by push_cast; ring⟩
    obtain ⟨d, hd⟩ := hdiff
    rcases abs_choice (x - y) with habs | habs
    · refine ⟨d, ?_⟩
      rw [habs, hd]
      simp [heq]
    · refine ⟨-d - 1, ?_⟩
      rw [habs, hd]
      simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_neg,
        Int.cast_one]
      ring

namespace PiLp

/-! ### Section 1: Integer-Difference Parity Congruence and $\mathbb{Z}^n$ Obstruction -/

/-- If `a - b` and `b - c` lie in the integer lattice `PiLp.intGrid n`, then the Manhattan
distances `dist a b`, `dist b c`, and `dist a c` are integers `d₁`, `d₂`, `d₃` satisfying
`d₁ + d₂ ≡ d₃ [ZMOD 2]`. -/
theorem exists_dist_intCast_and_add_modEq_two_of_sub_mem_intGrid {n : ℕ}
    {a b c : PiLp 1 fun _ : Fin n ↦ ℝ} (hab : a - b ∈ intGrid n) (hbc : b - c ∈ intGrid n) :
    ∃ d₁ d₂ d₃ : ℤ,
      dist a b = (d₁ : ℝ) ∧ dist b c = (d₂ : ℝ) ∧ dist a c = (d₃ : ℝ) ∧ d₁ + d₂ ≡ d₃ [ZMOD 2] := by
  choose u hu using mem_intGrid.mp hab
  choose v hv using mem_intGrid.mp hbc
  refine ⟨∑ i : Fin n, |u i|, ∑ i : Fin n, |v i|, ∑ i : Fin n, |u i + v i|, ?_, ?_, ?_, ?_⟩
  · rw [manhattan_dist_eq_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : a i - b i = (u i : ℝ) := by simpa using hu i
    rw [hi, ← Int.cast_abs]
  · rw [manhattan_dist_eq_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : b i - c i = (v i : ℝ) := by simpa using hv i
    rw [hi, ← Int.cast_abs]
  · rw [manhattan_dist_eq_sum, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hab_i : a i - b i = (u i : ℝ) := by simpa using hu i
    have hbc_i : b i - c i = (v i : ℝ) := by simpa using hv i
    have hac_i : a i - c i = ((u i + v i : ℤ) : ℝ) := by
      push_cast
      linarith
    rw [hac_i, ← Int.cast_abs]
  · have h₁ : (∑ i : Fin n, |u i|) ≡ (∑ i : Fin n, u i) [ZMOD 2] :=
      finset_sum_abs_modEq_two Finset.univ u
    have h₂ : (∑ i : Fin n, |v i|) ≡ (∑ i : Fin n, v i) [ZMOD 2] :=
      finset_sum_abs_modEq_two Finset.univ v
    have h₃ : (∑ i : Fin n, |u i + v i|) ≡ (∑ i : Fin n, (u i + v i)) [ZMOD 2] :=
      finset_sum_abs_modEq_two Finset.univ (fun i ↦ u i + v i)
    have hadd : (∑ i : Fin n, |u i|) + (∑ i : Fin n, |v i|) ≡
        (∑ i : Fin n, (u i + v i)) [ZMOD 2] := by
      rw [Finset.sum_add_distrib]
      exact h₁.add h₂
    exact hadd.trans h₃.symm

private lemma ncard_le_two_of_forall_sub_mem_intGrid_of_isOddDistanceSet {n : ℕ}
    {F : Set (PiLp 1 fun _ : Fin n ↦ ℝ)}
    (hF_diff : ∀ ⦃a : PiLp 1 fun _ : Fin n ↦ ℝ⦄, a ∈ F →
      ∀ ⦃b : PiLp 1 fun _ : Fin n ↦ ℝ⦄, b ∈ F → a - b ∈ intGrid n)
    (hF_odd : Set.IsOddDistanceSet F) : F.ncard ≤ 2 := by
  classical
  have hfin : F.Finite := hF_odd.finite
  by_contra! hgt
  have hcard : 3 ≤ hfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card F hfin]
    omega
  let e : Fin hfin.toFinset.card ≃ hfin.toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe hfin.toFinset)).symm
  let a : PiLp 1 fun _ : Fin n ↦ ℝ := (e ⟨0, by omega⟩).val
  let b : PiLp 1 fun _ : Fin n ↦ ℝ := (e ⟨1, by omega⟩).val
  let c : PiLp 1 fun _ : Fin n ↦ ℝ := (e ⟨2, by omega⟩).val
  have ha : a ∈ F := hfin.mem_toFinset.mp (e ⟨0, by omega⟩).property
  have hb : b ∈ F := hfin.mem_toFinset.mp (e ⟨1, by omega⟩).property
  have hc : c ∈ F := hfin.mem_toFinset.mp (e ⟨2, by omega⟩).property
  have hab_ne : a ≠ b := fun h ↦ by
    have heq := e.injective (Subtype.ext h)
    simp at heq
  have hbc_ne : b ≠ c := fun h ↦ by
    have heq := e.injective (Subtype.ext h)
    simp at heq
  have hac_ne : a ≠ c := fun h ↦ by
    have heq := e.injective (Subtype.ext h)
    simp at heq
  obtain ⟨d₁, d₂, d₃, hd₁, hd₂, hd₃, hmod⟩ :=
    exists_dist_intCast_and_add_modEq_two_of_sub_mem_intGrid (hF_diff ha hb) (hF_diff hb hc)
  obtain ⟨k₁, ⟨m₁, rfl⟩, hk₁⟩ := Set.isOddDistanceSet_def.mp hF_odd ha hb hab_ne
  obtain ⟨k₂, ⟨m₂, rfl⟩, hk₂⟩ := Set.isOddDistanceSet_def.mp hF_odd hb hc hbc_ne
  obtain ⟨k₃, ⟨m₃, rfl⟩, hk₃⟩ := Set.isOddDistanceSet_def.mp hF_odd ha hc hac_ne
  have heq₁ : d₁ = 2 * m₁ + 1 := Int.cast_injective (hd₁.symm.trans hk₁)
  have heq₂ : d₂ = 2 * m₂ + 1 := Int.cast_injective (hd₂.symm.trans hk₂)
  have heq₃ : d₃ = 2 * m₃ + 1 := Int.cast_injective (hd₃.symm.trans hk₃)
  have hrem : (d₁ + d₂) % 2 = d₃ % 2 := hmod
  omega

/-- Every Manhattan odd-distance subset `P` of the integer lattice `PiLp.intGrid n` has cardinality
at most `2`. -/
theorem ncard_le_two_of_subset_intGrid_of_isOddDistanceSet {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP_grid : P ⊆ intGrid n)
    (hP_odd : Set.IsOddDistanceSet P) : P.ncard ≤ 2 := by
  refine ncard_le_two_of_forall_sub_mem_intGrid_of_isOddDistanceSet ?_ hP_odd
  intro a ha b hb
  rw [mem_intGrid]
  intro i
  obtain ⟨z₁, hz₁⟩ := mem_intGrid.mp (hP_grid ha) i
  obtain ⟨z₂, hz₂⟩ := mem_intGrid.mp (hP_grid hb) i
  refine ⟨z₁ - z₂, ?_⟩
  simp [hz₁, hz₂]

/-- No Manhattan odd-distance subset of `PiLp.intGrid n` has cardinality at least `3`. -/
theorem not_exists_subset_intGrid_isOddDistanceSet_three_le_ncard (n : ℕ) :
    ¬ ∃ P : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      P ⊆ intGrid n ∧ Set.IsOddDistanceSet P ∧ 3 ≤ P.ncard := by
  rintro ⟨P, hP_grid, hP_odd, h3⟩
  have hle := ncard_le_two_of_subset_intGrid_of_isOddDistanceSet hP_grid hP_odd
  omega

/-- For `2 ≤ n`, the integer lattice `PiLp.intGrid n` contains no Manhattan odd-distance subset of
cardinality `2 ^ n`. -/
theorem not_exists_subset_intGrid_isOddDistanceSet_ncard_eq_two_pow {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ P : Set (PiLp 1 fun _ : Fin n ↦ ℝ),
      P ⊆ intGrid n ∧ Set.IsOddDistanceSet P ∧ P.ncard = 2 ^ n := by
  rintro ⟨P, hP_grid, hP_odd, hcard⟩
  have hpow : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  exact not_exists_subset_intGrid_isOddDistanceSet_three_le_ncard n
    ⟨P, hP_grid, hP_odd, by omega⟩

/-! ### Section 2: Optimality of Half-Integer Odd-Distance Sets -/

private noncomputable def halfIntSignature {n : ℕ}
    (p : PiLp 1 fun _ : Fin n ↦ ℝ) : Fin n → Bool :=
  fun i ↦ isStrictHalfInt (p i)

private lemma even_hammingDist_halfIntSignature_of_dist_eq_intCast {n : ℕ}
    {p q : PiLp 1 fun _ : Fin n ↦ ℝ} (hp : p ∈ halfIntGrid n) (hq : q ∈ halfIntGrid n) {k : ℤ}
    (hdist : dist p q = (k : ℝ)) :
    (Finset.univ.filter fun i : Fin n ↦
      halfIntSignature p i ≠ halfIntSignature q i).card % 2 = 0 := by
  choose m hm using fun i : Fin n ↦
    exists_int_abs_sub_eq_add_ite (mem_halfIntGrid.mp hp i) (mem_halfIntGrid.mp hq i)
  let c : ℕ :=
    (Finset.univ.filter fun i : Fin n ↦ halfIntSignature p i ≠ halfIntSignature q i).card
  let M : ℤ := ∑ i : Fin n, m i
  have hsum_ite :
      (∑ i : Fin n,
        if isStrictHalfInt (p i) ≠ isStrictHalfInt (q i) then (1 / 2 : ℝ) else 0) =
      (c : ℝ) * (1 / 2 : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  have hdist_eq : (k : ℝ) = (M : ℝ) + (c : ℝ) * (1 / 2 : ℝ) := by
    rw [← hdist, manhattan_dist_eq_sum]
    simp_rw [hm]
    rw [Finset.sum_add_distrib, hsum_ite]
    simp [M]
  have hcast : ((2 * k : ℤ) : ℝ) = ((2 * M + (c : ℤ) : ℤ) : ℝ) := by
    push_cast
    linarith
  have hint : 2 * k = 2 * M + (c : ℤ) := Int.cast_injective hcast
  change c % 2 = 0
  omega

private lemma sub_mem_intGrid_of_halfIntSignature_eq {n : ℕ}
    {a b : PiLp 1 fun _ : Fin n ↦ ℝ} (ha : a ∈ halfIntGrid n) (hb : b ∈ halfIntGrid n)
    (heq : halfIntSignature a = halfIntSignature b) : a - b ∈ intGrid n := by
  rw [mem_intGrid]
  intro i
  have hi : isStrictHalfInt (a i) = isStrictHalfInt (b i) := congr_fun heq i
  obtain ⟨m, hm⟩ := exists_int_sub_of_isStrictHalfInt_eq
    (mem_halfIntGrid.mp ha i) (mem_halfIntGrid.mp hb i) hi
  exact ⟨m, by simpa using hm⟩

/-- Every Manhattan odd-distance subset `P` of the half-integer grid `PiLp.halfIntGrid n` has
cardinality at most `2 ^ n`. -/
theorem ncard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP_grid : P ⊆ halfIntGrid n)
    (hP_odd : Set.IsOddDistanceSet P) : P.ncard ≤ 2 ^ n := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using Set.ncard_le_one_of_subsingleton P
  · rcases P.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
    · simp
    · have hfin : P.Finite := hP_odd.finite
      let s : Finset (PiLp 1 fun _ : Fin n ↦ ℝ) := hfin.toFinset
      let r : ℕ := boolWeight (halfIntSignature p₀) % 2
      let E : Finset (Fin n → Bool) := Finset.univ.filter fun v ↦ boolWeight v % 2 = r
      have hmem_E : ∀ p ∈ P, halfIntSignature p ∈ E := by
        intro p hp
        have hdist_int : ∃ k : ℤ, dist p p₀ = (k : ℝ) := by
          by_cases hne : p = p₀
          · exact ⟨0, by simp [hne]⟩
          · obtain ⟨k, _, hk⟩ := Set.isOddDistanceSet_def.mp hP_odd hp hp₀ hne
            exact ⟨k, hk⟩
        obtain ⟨k, hk⟩ := hdist_int
        have heven := even_hammingDist_halfIntSignature_of_dist_eq_intCast
          (hP_grid hp) (hP_grid hp₀) hk
        have hmod := boolWeight_mod_two_eq_of_even_hammingDist heven
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod⟩
      have hs_eq : s = E.biUnion fun v ↦ s.filter fun p ↦ halfIntSignature p = v := by
        ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun hp ↦ ⟨halfIntSignature p, hmem_E p (hfin.mem_toFinset.mp hp), hp, rfl⟩, ?_⟩
        rintro ⟨_, _, hp, _⟩
        exact hp
      have hfiber_le : ∀ v ∈ E, (s.filter fun p ↦ halfIntSignature p = v).card ≤ 2 := by
        intro v _
        let Fv : Set (PiLp 1 fun _ : Fin n ↦ ℝ) :=
          ↑(s.filter fun p ↦ halfIntSignature p = v)
        have hFv_sub : Fv ⊆ P := by
          intro p hp
          exact hfin.mem_toFinset.mp (Finset.mem_filter.mp hp).1
        rw [← Set.ncard_coe_finset]
        refine ncard_le_two_of_forall_sub_mem_intGrid_of_isOddDistanceSet ?_
          (hP_odd.mono hFv_sub)
        intro a ha b hb
        have ha_eq : halfIntSignature a = v := (Finset.mem_filter.mp ha).2
        have hb_eq : halfIntSignature b = v := (Finset.mem_filter.mp hb).2
        exact sub_mem_intGrid_of_halfIntSignature_eq
          (hP_grid (hFv_sub ha)) (hP_grid (hFv_sub hb)) (ha_eq.trans hb_eq.symm)
      have hcard_le : s.card ≤ 2 * E.card := by
        calc
          s.card = (E.biUnion fun v ↦ s.filter fun p ↦ halfIntSignature p = v).card := by
            rw [← hs_eq]
          _ ≤ ∑ v ∈ E, (s.filter fun p ↦ halfIntSignature p = v).card :=
            Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ E, 2 := Finset.sum_le_sum hfiber_le
          _ = 2 * E.card := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have htwo_E : 2 * E.card = 2 ^ n :=
        two_mul_card_filter_boolWeight_mod_two hn (Nat.mod_lt _ (by omega))
      rw [Set.ncard_eq_toFinset_card P hfin]
      exact hcard_le.trans_eq htwo_E

/-- Extended-cardinality form of the half-integer optimality bound: every Manhattan odd-distance
subset `P` of `PiLp.halfIntGrid n` satisfies `P.encard ≤ 2 ^ n`. -/
theorem encard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet {n : ℕ}
    {P : Set (PiLp 1 fun _ : Fin n ↦ ℝ)} (hP_grid : P ⊆ halfIntGrid n)
    (hP_odd : Set.IsOddDistanceSet P) : P.encard ≤ (2 : ℕ∞) ^ n := by
  rw [← hP_odd.finite.cast_ncard_eq]
  have hle : (P.ncard : ℕ∞) ≤ ((2 ^ n : ℕ) : ℕ∞) :=
    Nat.cast_le.mpr (ncard_le_two_pow_of_subset_halfIntGrid_of_isOddDistanceSet hP_grid hP_odd)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at hle

/-! ### Section 3: Planar Integer-Lattice Benchmark Witness -/

/-- The three-point subset `{(0, 0), (1, 0), (0, 1)}` of the planar integer lattice
`PiLp.intGrid 2`. -/
def planarIntTriple : Set (PiLp 1 fun _ : Fin 2 ↦ ℝ) :=
  {0, PiLp.single 1 0 1, PiLp.single 1 1 1}

/-- Definitional equality for `PiLp.planarIntTriple`. -/
theorem planarIntTriple_def :
    planarIntTriple = {0, PiLp.single 1 0 1, PiLp.single 1 1 1} := by
  rw [planarIntTriple]

/-- Membership characterization for `PiLp.planarIntTriple`. -/
@[simp, grind =]
theorem mem_planarIntTriple {x : PiLp 1 fun _ : Fin 2 ↦ ℝ} :
    x ∈ planarIntTriple ↔ x = 0 ∨ x = PiLp.single 1 0 1 ∨ x = PiLp.single 1 1 1 := by
  rw [planarIntTriple_def]
  simp

/-- `PiLp.planarIntTriple` lies in `PiLp.intGrid 2` and has cardinality `3`, hence cannot be a
Manhattan odd-distance set. -/
theorem planarIntTriple_spec :
    planarIntTriple ⊆ intGrid 2 ∧
      planarIntTriple.ncard = 3 ∧
      ¬ Set.IsOddDistanceSet planarIntTriple := by
  let e₀ : PiLp 1 fun _ : Fin 2 ↦ ℝ := PiLp.single 1 0 1
  let e₁ : PiLp 1 fun _ : Fin 2 ↦ ℝ := PiLp.single 1 1 1
  have hsub : planarIntTriple ⊆ intGrid 2 := by
    intro x hx
    rcases mem_planarIntTriple.mp hx with rfl | rfl | rfl
    · exact zero_mem_intGrid 2
    · rw [mem_intGrid]
      intro i
      fin_cases i
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    · rw [mem_intGrid]
      intro i
      fin_cases i
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
  have h0_e0 : (0 : PiLp 1 fun _ : Fin 2 ↦ ℝ) ≠ e₀ := by
    intro h
    have h0 : (0 : PiLp 1 fun _ : Fin 2 ↦ ℝ) 0 = e₀ 0 := by rw [h]
    simp [e₀] at h0
  have h0_e1 : (0 : PiLp 1 fun _ : Fin 2 ↦ ℝ) ≠ e₁ := by
    intro h
    have h1 : (0 : PiLp 1 fun _ : Fin 2 ↦ ℝ) 1 = e₁ 1 := by rw [h]
    simp [e₁] at h1
  have he0_e1 : e₀ ≠ e₁ := by
    intro h
    have h0 : e₀ 0 = e₁ 0 := by rw [h]
    simp [e₀, e₁] at h0
  have hcard : planarIntTriple.ncard = 3 := by
    rw [planarIntTriple_def]
    change ({0, e₀, e₁} : Set (PiLp 1 fun _ : Fin 2 ↦ ℝ)).ncard = 3
    have hnot0 : (0 : PiLp 1 fun _ : Fin 2 ↦ ℝ) ∉ ({e₀, e₁} : Set _) := by
      simp [h0_e0, h0_e1]
    have hnote0 : e₀ ∉ ({e₁} : Set _) := by
      simp [he0_e1]
    rw [Set.ncard_insert_of_notMem hnot0, Set.ncard_insert_of_notMem hnote0, Set.ncard_singleton]
  refine ⟨hsub, hcard, fun hodd ↦ ?_⟩
  exact not_exists_subset_intGrid_isOddDistanceSet_three_le_ncard 2
    ⟨planarIntTriple, hsub, hodd, by omega⟩

end PiLp

end Papers.arxiv_2410_18281

end
