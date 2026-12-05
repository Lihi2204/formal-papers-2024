module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Miska, Bartosz Sobolewski, Maciej
   Ulas, "Binary sequences meet the Fibonacci sequence", arXiv:2412.11319v2,
   https://arxiv.org/abs/2412.11319v2, DOI: https://doi.org/10.1016/j.aam.2025.102914. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_11319.Defs

/-!
# Higher-Order Meta-Fibonacci Sequences: Ratio Sets, Counterexamples, and Bounds

This module formalizes the algebraic core of Theorem 7.5 from Section 7
of Miska, Sobolewski, and Ulas (`arXiv:2412.11319v2`): the order-`r` meta-Fibonacci recurrence
`higherOrderMetaFib`, its universal polynomial/rational-function realization in `ℚ(a_1, …, a_r)`,
the reset and barrier reset sets, sharpness counterexamples (`shiftedModSeq`,
`postResetJumpSeq`), and the sharp ratio-set upper bound `1 + (r ^ (c + 1 - r) - 1) / (r - 1)`.

## Main declarations

* `higherOrderMetaFib`, `higherOrderMetaFib_two_eq_metaFib`, `one_le_higherOrderMetaFib_ones`:
  order-`r` meta-Fibonacci sequence over commutative rings and `r = 2` specialization.
* `HigherOrderPolyRing`, `HigherOrderRatField`, `higherOrderParam`, `higherOrderMetaFibPoly`,
  `higherOrderMetaFibRat`, `higherOrderMetaFibRat_ne_zero`, `higherOrderRatRatio`,
  `higherOrderRatFuncRatioSet`, `ncard_seqRatioSet_higherOrderMetaFib_le`: universal rational
  realization in `ℚ(a_1, …, a_r)` and integer specialization bound.
* `higherOrderResetSet`, `higherOrderBarrierResetSet`, `clampWordSeq`: reset sets and clamped
  window extension.
* `shiftedModSeq`, `counterexample_higherOrder_c_eq_r`, `postResetJumpSeq`,
  `counterexample_higherOrder_postReset_jump`: sharpness counterexamples for overlap at
  `{1, …, r - 1}` and post-reset jumps.
* `finite_and_ncard_higherOrderRatFuncRatioSet_le`,
  `finite_and_ncard_higherOrderRatFuncRatioSet_le_of_ramp`,
  `finite_and_ncard_seqRatioSet_higherOrderMetaFib_le`,
  `finite_and_ncard_seqRatioSet_higherOrderMetaFib_le_of_ramp`: sharp order-`r` ratio-set
  finiteness and cardinality bounds.

## Source correspondence

* `Binary_meet_Fibonacci.tex` (`arXiv:2412.11319v2`), Section 7
  `\label{sec:comments}`, Theorem 7.5 (`\label{higher_order}`, lines 659–674).

## Formalization notes

* Section 7 (`arXiv:2412.11319v2`, Theorem 7.5 `\label{higher_order}`, lines 659–674):
  1. Line 663 writes $f^{(r)}(r) = \sum_{j=0}^r a_j$ where $a_1, \ldots, a_r$ are given on line
     660, an index typo for $\sum_{j=1}^r a_j$; `higherOrderMetaFib` sums over `Fin r`.
  2. In the upper bound $1 + (r^{c - r + 1} - 1) / (r - 1)$ (lines 666–671), both non-overlap on
     $\{1, \ldots, r - 1\}$ (`counterexample_higherOrder_c_eq_r`) and the post-reset ramp bound
     $u^{(r)}_{m + r + t} \le t$ for $1 \le t \le r - 2$
     (`counterexample_higherOrder_postReset_jump`) are required; see
     `Papers/arxiv_2412_11319/README.md`, `## Formalization Notes`.
-/

public section

namespace Papers.arxiv_2412_11319

private lemma ncard_biUnion_finset_le {α β : Type*} (s : Finset α) (t : α → Set β) :
    (⋃ x ∈ s, t x).ncard ≤ ∑ x ∈ s, (t x).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma ncard_range_le_natCard {α β : Type*} [Finite α] (f : α → β) :
    (Set.range f).ncard ≤ Nat.card α := by
  rw [← Set.image_univ]; exact (Set.ncard_image_le Set.finite_univ).trans_eq (Set.ncard_univ α)

/-- Any natural number lies in `[Nat.nth (· ∈ S) k, Nat.nth (· ∈ S) (k + 1))` when `S` is
infinite and `0 ∈ S`. -/
theorem exists_nth_interval {S : Set ℕ} (hinf : S.Infinite) (h0 : 0 ∈ S) (n : ℕ) :
    ∃ k : ℕ, Nat.nth (· ∈ S) k ≤ n ∧ n < Nat.nth (· ∈ S) (k + 1) := by
  classical
  have hex : ∃ m : ℕ, n < Nat.nth (· ∈ S) m :=
    ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_nth fun hf ↦ absurd hf hinf)⟩
  have hm_spec : n < Nat.nth (· ∈ S) (Nat.find hex) := Nat.find_spec hex
  have hm_ne : Nat.find hex ≠ 0 := fun hzero ↦ by
    rw [hzero, nth_zero_of_zero_mem h0] at hm_spec; omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne
  have hk_lt : k < Nat.find hex := by omega
  rw [hk] at hm_spec
  exact ⟨k, le_of_not_gt (Nat.find_min hex hk_lt), hm_spec⟩


/-! ### 2. Order-`r` meta-Fibonacci sequences and sharp ratio-set bounds -/

section HigherOrderCommRing

variable {R : Type*} [CommRing R]

/-- The order-`r` meta-Fibonacci sequence `f^{(r)}(n)` over `R` with parameters `a : Fin r → R` and
shifts `u : ℕ → Fin r`: `1` for `n < r`, `∑ j, a j` at `n = r`, and
`∑ j, a j * f^{(r)}(n - (j + 1) - u_n)` for `n ≥ r + 1`. -/
def higherOrderMetaFib (r : ℕ) (a : Fin r → R) (u : ℕ → Fin r) (n : ℕ) : R :=
  if n < r then 1
  else if n = r then ∑ j : Fin r, a j
  else ∑ j : Fin r, a j * higherOrderMetaFib r a u (n - (j.1 + 1) - (u n).1)
termination_by n
decreasing_by omega

/-- Unfolding equation for `higherOrderMetaFib`. -/
theorem higherOrderMetaFib_def (r : ℕ) (a : Fin r → R) (u : ℕ → Fin r) (n : ℕ) :
    higherOrderMetaFib r a u n =
      if n < r then 1
      else if n = r then ∑ j : Fin r, a j
      else ∑ j : Fin r, a j * higherOrderMetaFib r a u (n - (j.1 + 1) - (u n).1) := by
  rw [higherOrderMetaFib]

/-- For `n < r`, `higherOrderMetaFib r a u n = 1`. -/
theorem higherOrderMetaFib_of_lt {r : ℕ} (a : Fin r → R) (u : ℕ → Fin r) {n : ℕ} (hn : n < r) :
    higherOrderMetaFib r a u n = 1 := by rw [higherOrderMetaFib_def, ite_eq_left hn]

@[simp, grind =]
theorem higherOrderMetaFib_self (r : ℕ) (a : Fin r → R) (u : ℕ → Fin r) :
    higherOrderMetaFib r a u r = ∑ j : Fin r, a j := by rw [higherOrderMetaFib_def]; simp

/-- Recurrence equation for `higherOrderMetaFib` at indices `n > r`. -/
theorem higherOrderMetaFib_of_gt {r : ℕ} (a : Fin r → R) (u : ℕ → Fin r) {n : ℕ} (hn : r < n) :
    higherOrderMetaFib r a u n =
      ∑ j : Fin r, a j * higherOrderMetaFib r a u (n - (j.1 + 1) - (u n).1) := by
  rw [higherOrderMetaFib_def]; simp [show ¬ n < r by omega, show n ≠ r by omega]

/-- Ring homomorphisms commute with `higherOrderMetaFib`. -/
theorem map_higherOrderMetaFib {S : Type*} [CommRing S] (φ : R →+* S) (r : ℕ) (a : Fin r → R)
    (u : ℕ → Fin r) (n : ℕ) :
    φ (higherOrderMetaFib r a u n) = higherOrderMetaFib r (φ ∘ a) u n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases lt_trichotomy m r with hlt | rfl | hgt
    · rw [higherOrderMetaFib_of_lt a u hlt, higherOrderMetaFib_of_lt (φ ∘ a) u hlt, map_one]
    · simp [Function.comp_def]
    · rw [higherOrderMetaFib_of_gt a u hgt, higherOrderMetaFib_of_gt (φ ∘ a) u hgt, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_mul, Function.comp_apply, ih _ (by omega)]

/-- Pointwise specialization of `higherOrderMetaFib` at order `r = 2` to `metaFib`. -/
theorem higherOrderMetaFib_two_eq_metaFib_apply (a b : R) (u : ℕ → Fin 2) (n : ℕ) :
    higherOrderMetaFib 2 ![a, b] u n = metaFib a b u n := by
  induction n using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => rw [higherOrderMetaFib_of_lt _ _ (by omega), metaFib_zero]
    | 1 => rw [higherOrderMetaFib_of_lt _ _ (by omega), metaFib_one]
    | 2 => rw [higherOrderMetaFib_self, Fin.sum_univ_two, metaFib_two]; rfl
    | k + 3 =>
      rw [higherOrderMetaFib_of_gt _ _ (by omega), Fin.sum_univ_two,
        metaFib_of_ge_three a b u (by omega)]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one]
      rw [Nat.sub_right_comm (k + 3) 1 (u (k + 3) : ℕ),
        Nat.sub_right_comm (k + 3) 2 (u (k + 3) : ℕ), ih _ (by omega), ih _ (by omega)]

/-- Function-level specialization of `higherOrderMetaFib` at order `r = 2` to `metaFib`. -/
@[simp, grind =]
theorem higherOrderMetaFib_two_eq_metaFib (a b : R) (u : ℕ → Fin 2) :
    higherOrderMetaFib 2 ![a, b] u = metaFib a b u :=
  funext (higherOrderMetaFib_two_eq_metaFib_apply a b u)

end HigherOrderCommRing

/-- For `2 ≤ r` and all-ones parameters, every term of `higherOrderMetaFib r (fun _ ↦ 1) u` over
`ℤ` is at least `1`. -/
theorem one_le_higherOrderMetaFib_ones {r : ℕ} (hr : 2 ≤ r) (u : ℕ → Fin r) (n : ℕ) :
    (1 : ℤ) ≤ higherOrderMetaFib r (fun _ ↦ 1) u n := by
  have hsum_ones : (∑ _ : Fin r, (1 : ℤ)) = (r : ℤ) := by simp
  induction n using Nat.strongRecOn with
  | ind m ih =>
    rcases lt_trichotomy m r with hlt | rfl | hgt
    · rw [higherOrderMetaFib_of_lt _ _ hlt]
    · rw [higherOrderMetaFib_self]; simp; omega
    · rw [higherOrderMetaFib_of_gt _ _ hgt]
      exact (by omega : (1 : ℤ) ≤ (r : ℤ)).trans <| hsum_ones.symm.le.trans <|
        Finset.sum_le_sum fun j _ ↦ by simpa using ih _ (by omega)

/-- The polynomial ring `ℚ[a_1, …, a_r]` in `r` indeterminates. -/
abbrev HigherOrderPolyRing (r : ℕ) : Type := MvPolynomial (Fin r) ℚ

/-- The rational function field `ℚ(a_1, …, a_r)` as the fraction ring of `HigherOrderPolyRing r`. -/
abbrev HigherOrderRatField (r : ℕ) : Type := FractionRing (HigherOrderPolyRing r)

/-- The `j`-th recurrence indeterminate inside `HigherOrderRatField r`. -/
noncomputable def higherOrderParam (r : ℕ) (j : Fin r) : HigherOrderRatField r :=
  algebraMap (HigherOrderPolyRing r) (HigherOrderRatField r) (MvPolynomial.X j)

/-- Definitional unfolding of `higherOrderParam`. -/
theorem higherOrderParam_def (r : ℕ) (j : Fin r) : higherOrderParam r j =
    algebraMap (HigherOrderPolyRing r) (HigherOrderRatField r) (MvPolynomial.X j) := by
  unfold higherOrderParam; rfl

/-- Universal polynomial order-`r` meta-Fibonacci sequence in `ℚ[a_1, …, a_r]`. -/
noncomputable def higherOrderMetaFibPoly (r : ℕ) (u : ℕ → Fin r) : ℕ → HigherOrderPolyRing r :=
  higherOrderMetaFib r MvPolynomial.X u

/-- Universal rational-function order-`r` meta-Fibonacci sequence in `ℚ(a_1, …, a_r)`. -/
noncomputable def higherOrderMetaFibRat (r : ℕ) (u : ℕ → Fin r) : ℕ → HigherOrderRatField r :=
  higherOrderMetaFib r (higherOrderParam r) u

/-- Definitional unfolding of `higherOrderMetaFibPoly`. -/
theorem higherOrderMetaFibPoly_def (r : ℕ) (u : ℕ → Fin r) : higherOrderMetaFibPoly r u =
    higherOrderMetaFib r MvPolynomial.X u := by unfold higherOrderMetaFibPoly; rfl

/-- Definitional unfolding of `higherOrderMetaFibRat`. -/
theorem higherOrderMetaFibRat_def (r : ℕ) (u : ℕ → Fin r) : higherOrderMetaFibRat r u =
    higherOrderMetaFib r (higherOrderParam r) u := by unfold higherOrderMetaFibRat; rfl

@[simp, grind =] theorem eval_higherOrderMetaFibPoly (r : ℕ) (a : Fin r → ℚ) (u : ℕ → Fin r)
    (n : ℕ) : MvPolynomial.eval a (higherOrderMetaFibPoly r u n) = higherOrderMetaFib r a u n := by
  simpa [higherOrderMetaFibPoly_def, Function.comp_def] using
    map_higherOrderMetaFib (MvPolynomial.eval a) r MvPolynomial.X u n

@[grind =] theorem aeval_higherOrderMetaFibPoly (r : ℕ) (a : Fin r → ℚ) (u : ℕ → Fin r) (n : ℕ) :
    MvPolynomial.aeval a (higherOrderMetaFibPoly r u n) = higherOrderMetaFib r a u n := by simp

@[simp, grind =] theorem algebraMap_higherOrderMetaFibPoly (r : ℕ) (u : ℕ → Fin r) (n : ℕ) :
    algebraMap (HigherOrderPolyRing r) (HigherOrderRatField r) (higherOrderMetaFibPoly r u n) =
      higherOrderMetaFibRat r u n := by
  rw [higherOrderMetaFibPoly_def, higherOrderMetaFibRat_def, map_higherOrderMetaFib]; rfl

/-- For `2 ≤ r`, every polynomial term `higherOrderMetaFibPoly r u n` is nonzero. -/
theorem higherOrderMetaFibPoly_ne_zero {r : ℕ} (hr : 2 ≤ r) (u : ℕ → Fin r) (n : ℕ) :
    higherOrderMetaFibPoly r u n ≠ 0 := by
  intro hzero
  have heval := congr_arg (MvPolynomial.aeval (fun _ : Fin r ↦ (1 : ℚ))) hzero
  simp only [map_zero, aeval_higherOrderMetaFibPoly] at heval
  have hcast : ((higherOrderMetaFib r (fun _ ↦ (1 : ℤ)) u n : ℤ) : ℚ) =
      higherOrderMetaFib r (fun _ ↦ (1 : ℚ)) u n := by
    simpa [Function.comp_def] using
      map_higherOrderMetaFib (Int.castRingHom ℚ) r (fun _ ↦ (1 : ℤ)) u n
  have := one_le_higherOrderMetaFib_ones hr u n
  have := Int.cast_eq_zero.mp (hcast.trans heval)
  omega

/-- For `2 ≤ r`, every rational-function term `higherOrderMetaFibRat r u n` is nonzero. -/
theorem higherOrderMetaFibRat_ne_zero {r : ℕ} (hr : 2 ≤ r) (u : ℕ → Fin r) (n : ℕ) :
    higherOrderMetaFibRat r u n ≠ 0 := by
  rw [← algebraMap_higherOrderMetaFibPoly]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
    (higherOrderMetaFibPoly_ne_zero hr u n)

/-- Consecutive ratio sequence `h^{(r)}(n) = f^{(r)}(n + 1) / f^{(r)}(n)` in `ℚ(a_1, …, a_r)`. -/
noncomputable def higherOrderRatRatio (r : ℕ) (u : ℕ → Fin r) (n : ℕ) : HigherOrderRatField r :=
  higherOrderMetaFibRat r u (n + 1) / higherOrderMetaFibRat r u n

/-- Universal consecutive ratio set `𝒱(f^{(r)}) ⊆ ℚ(a_1, …, a_r)` of order `r`. -/
noncomputable def higherOrderRatFuncRatioSet (r : ℕ) (u : ℕ → Fin r) :
    Set (HigherOrderRatField r) := Set.range (higherOrderRatRatio r u)

/-- Definitional unfolding of `higherOrderRatRatio`. -/
theorem higherOrderRatRatio_def (r : ℕ) (u : ℕ → Fin r) (n : ℕ) : higherOrderRatRatio r u n =
    higherOrderMetaFibRat r u (n + 1) / higherOrderMetaFibRat r u n := by
  unfold higherOrderRatRatio; rfl

/-- Definitional unfolding of `higherOrderRatFuncRatioSet`. -/
theorem higherOrderRatFuncRatioSet_def (r : ℕ) (u : ℕ → Fin r) : higherOrderRatFuncRatioSet r u =
    Set.range (higherOrderRatRatio r u) := by unfold higherOrderRatFuncRatioSet; rfl

/-- Equality of order-`r` universal rational-function ratios implies equality of specialized
rational ratios at any `a : Fin r → ℤ` where both denominators are nonzero. -/
theorem eq_div_of_higherOrderRatRatio_eq {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℤ) (u : ℕ → Fin r)
    {m n : ℕ} (hrat : higherOrderRatRatio r u m = higherOrderRatRatio r u n)
    (hm : higherOrderMetaFib r a u m ≠ 0) (hn : higherOrderMetaFib r a u n ≠ 0) :
    ((higherOrderMetaFib r a u (m + 1) : ℤ) : ℚ) / ((higherOrderMetaFib r a u m : ℤ) : ℚ) =
      ((higherOrderMetaFib r a u (n + 1) : ℤ) : ℚ) / ((higherOrderMetaFib r a u n : ℤ) : ℚ) := by
  rw [higherOrderRatRatio_def, higherOrderRatRatio_def,
    div_eq_div_iff (higherOrderMetaFibRat_ne_zero hr u m)
      (higherOrderMetaFibRat_ne_zero hr u n)] at hrat
  simp only [← algebraMap_higherOrderMetaFibPoly, ← map_mul] at hrat
  have hpoly := (IsFractionRing.injective (HigherOrderPolyRing r) (HigherOrderRatField r)) hrat
  have haeval := congr_arg (MvPolynomial.aeval (fun j ↦ (a j : ℚ))) hpoly
  simp only [map_mul, aeval_higherOrderMetaFibPoly] at haeval
  have cast_eq (k : ℕ) :
      higherOrderMetaFib r (fun j ↦ (a j : ℚ)) u k = ((higherOrderMetaFib r a u k : ℤ) : ℚ) := by
    simpa [Function.comp_def] using (map_higherOrderMetaFib (Int.castRingHom ℚ) r a u k).symm
  rw [cast_eq, cast_eq, cast_eq, cast_eq] at haeval
  exact (div_eq_div_iff (Int.cast_ne_zero.mpr hm) (Int.cast_ne_zero.mpr hn)).mpr haeval

/-- Specialization bound for order `r ≥ 2`: finiteness of `higherOrderRatFuncRatioSet r u` implies
finiteness and a cardinality bound for `seqRatioSet (higherOrderMetaFib r a u)`. -/
theorem ncard_seqRatioSet_higherOrderMetaFib_le {r : ℕ} (hr : 2 ≤ r) (a : Fin r → ℤ)
    (u : ℕ → Fin r) (hfin : (higherOrderRatFuncRatioSet r u).Finite) :
    (seqRatioSet (higherOrderMetaFib r a u)).Finite ∧
      (seqRatioSet (higherOrderMetaFib r a u)).ncard ≤
        (higherOrderRatFuncRatioSet r u).ncard := by
  classical
  let S := seqRatioSet (higherOrderMetaFib r a u)
  let g : ℚ → HigherOrderRatField r := fun q ↦
    if h : q ∈ S then higherOrderRatRatio r u h.choose else 0
  have hmaps : Set.MapsTo g S (higherOrderRatFuncRatioSet r u) := fun q hq ↦ by
    simp only [g, dite_eq_left hq, higherOrderRatFuncRatioSet_def]; exact ⟨hq.choose, rfl⟩
  have hinj : Set.InjOn g S := fun q₁ hq₁ q₂ hq₂ hgeq ↦ by
    simp only [g, dite_eq_left hq₁, dite_eq_left hq₂] at hgeq
    obtain ⟨hm, hq₁_eq⟩ := hq₁.choose_spec; obtain ⟨hn, hq₂_eq⟩ := hq₂.choose_spec
    rw [hq₁_eq, hq₂_eq]; exact eq_div_of_higherOrderRatRatio_eq hr a u hgeq hm hn
  exact ⟨hfin.of_injOn hmaps hinj, Set.ncard_le_ncard_of_injOn g hmaps hinj hfin⟩

/-! ### Order-`r` reset sets and reset ratio identities -/

/-- The order-`r` reset set `{n ∈ ℕ : (u_n, …, u_{n+r}) = (0, 1, …, r - 1, 0)} ∪ {0}`. -/
def higherOrderResetSet (r : ℕ) (u : ℕ → Fin r) : Set ℕ :=
  {n : ℕ | (∀ i : Fin r, u (n + i.1) = i) ∧ (∃ h0 : 0 < r, u (n + r) = ⟨0, h0⟩)} ∪ {0}

/-- The order-`r` barrier reset set consisting of `0` and indices `n` where
`(u_n, …, u_{n+r}) = (0, 1, …, r - 1, 0)` and `u_{n+r+t} ≤ t` for `1 ≤ t ≤ r - 2`. -/
def higherOrderBarrierResetSet (r : ℕ) (u : ℕ → Fin r) : Set ℕ :=
  {n : ℕ | (∀ i : Fin r, u (n + i.1) = i) ∧ (∃ h0 : 0 < r, u (n + r) = ⟨0, h0⟩) ∧
    ∀ t ∈ Set.Icc 1 (r - 2), (u (n + r + t) : ℕ) ≤ t} ∪ {0}

/-- Definitional unfolding of `higherOrderResetSet`. -/
theorem higherOrderResetSet_def (r : ℕ) (u : ℕ → Fin r) : higherOrderResetSet r u =
    {n : ℕ | (∀ i : Fin r, u (n + i.1) = i) ∧ (∃ h0 : 0 < r, u (n + r) = ⟨0, h0⟩)} ∪ {0} := by
  unfold higherOrderResetSet; rfl

/-- Definitional unfolding of `higherOrderBarrierResetSet`. -/
theorem higherOrderBarrierResetSet_def (r : ℕ) (u : ℕ → Fin r) : higherOrderBarrierResetSet r u =
    {n : ℕ | (∀ i : Fin r, u (n + i.1) = i) ∧ (∃ h0 : 0 < r, u (n + r) = ⟨0, h0⟩) ∧
      ∀ t ∈ Set.Icc 1 (r - 2), (u (n + r + t) : ℕ) ≤ t} ∪ {0} := by
  unfold higherOrderBarrierResetSet; rfl

@[simp, grind =] theorem mem_higherOrderResetSet_iff (r : ℕ) (u : ℕ → Fin r) (n : ℕ) :
    n ∈ higherOrderResetSet r u ↔ ((∀ i : Fin r, u (n + i.1) = i) ∧
      ∃ h0 : 0 < r, u (n + r) = ⟨0, h0⟩) ∨ n = 0 := by rw [higherOrderResetSet_def]; rfl

@[simp, grind =] theorem mem_higherOrderBarrierResetSet_iff (r : ℕ) (u : ℕ → Fin r) (n : ℕ) :
    n ∈ higherOrderBarrierResetSet r u ↔ ((∀ i : Fin r, u (n + i.1) = i) ∧
      (∃ h0 : 0 < r, u (n + r) = ⟨0, h0⟩) ∧ ∀ t ∈ Set.Icc 1 (r - 2), (u (n + r + t) : ℕ) ≤ t)
      ∨ n = 0 := by rw [higherOrderBarrierResetSet_def]; rfl

/-- Zero always belongs to `higherOrderResetSet r u`. -/
theorem zero_mem_higherOrderResetSet (r : ℕ) (u : ℕ → Fin r) : 0 ∈ higherOrderResetSet r u := by
  rw [mem_higherOrderResetSet_iff]; exact Or.inr rfl

/-- Zero always belongs to `higherOrderBarrierResetSet r u`. -/
theorem zero_mem_higherOrderBarrierResetSet (r : ℕ) (u : ℕ → Fin r) :
    0 ∈ higherOrderBarrierResetSet r u := by rw [mem_higherOrderBarrierResetSet_iff]; right; rfl

/-- Every barrier reset index belongs to `higherOrderResetSet r u`. -/
theorem higherOrderBarrierResetSet_subset (r : ℕ) (u : ℕ → Fin r) :
    higherOrderBarrierResetSet r u ⊆ higherOrderResetSet r u := by
  intro _ hx; rw [mem_higherOrderBarrierResetSet_iff] at hx; rw [mem_higherOrderResetSet_iff]
  exact hx.imp (fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩) id

@[simp, grind =] theorem higherOrderResetSet_two (u : ℕ → Fin 2) :
    higherOrderResetSet 2 u = resetSet u := by
  ext n
  simp only [mem_higherOrderResetSet_iff, Fin.forall_fin_two, Fin.val_zero, add_zero, Fin.val_one,
    mem_resetSet_iff]
  exact ⟨fun | Or.inl ⟨⟨h0, h1⟩, _, h2⟩ => Or.inl ⟨h0, h1, h2⟩ | Or.inr h => Or.inr h,
    fun | Or.inl ⟨h0, h1, h2⟩ => Or.inl ⟨⟨h0, h1⟩, Nat.zero_lt_two, h2⟩ | Or.inr h => Or.inr h⟩

@[simp, grind =] theorem higherOrderBarrierResetSet_two (u : ℕ → Fin 2) :
    higherOrderBarrierResetSet 2 u = resetSet u := by
  ext n; have hvac : ∀ t : ℕ, ¬ (1 ≤ t ∧ t ≤ 2 - 2) := by omega
  simp only [mem_higherOrderBarrierResetSet_iff, Set.mem_Icc, hvac, false_implies, implies_true,
    and_true, ← mem_higherOrderResetSet_iff, higherOrderResetSet_two]

/-- When all elements of `higherOrderResetSet r u` satisfy the post-reset ramp bound,
`higherOrderBarrierResetSet r u` coincides with `higherOrderResetSet r u`. -/
theorem higherOrderBarrierResetSet_eq_of_ramp (r : ℕ) (u : ℕ → Fin r)
    (hramp : ∀ m ∈ higherOrderResetSet r u, ∀ t ∈ Set.Icc 1 (r - 2), (u (m + r + t) : ℕ) ≤ t) :
    higherOrderBarrierResetSet r u = higherOrderResetSet r u := by
  ext m; simp only [mem_higherOrderBarrierResetSet_iff, mem_higherOrderResetSet_iff]
  exact ⟨fun | Or.inl ⟨h1, h2, _⟩ => Or.inl ⟨h1, h2⟩ | Or.inr h => Or.inr h,
    fun | Or.inl ⟨h1, h2⟩ => Or.inl ⟨h1, h2, hramp m (Or.inl ⟨h1, h2⟩)⟩ | Or.inr h => Or.inr h⟩

/-- Constant plateau and linear-combination recurrence for `higherOrderMetaFib` across a
reset block `(0, 1, …, r - 1)` starting at `m ≥ r`. -/
theorem higherOrderMetaFib_reset_eq {R : Type*} [CommRing R] {r : ℕ} (a : Fin r → R)
    (u : ℕ → Fin r) {m : ℕ} (hm : r ≤ m) (hu : ∀ i : Fin r, u (m + i.1) = i) :
    (higherOrderMetaFib r a u m =
        ∑ j : Fin r, a j * higherOrderMetaFib r a u (m - (j.1 + 1))) ∧
      ∀ i : Fin r, higherOrderMetaFib r a u (m + i.1) = higherOrderMetaFib r a u m := by
  have hm_eq : higherOrderMetaFib r a u m =
      ∑ j : Fin r, a j * higherOrderMetaFib r a u (m - (j.1 + 1)) := by
    rcases eq_or_lt_of_le hm with rfl | hgt
    · rw [higherOrderMetaFib_self]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [higherOrderMetaFib_of_lt a u (by omega), mul_one]
    · rcases Nat.eq_zero_or_pos r with rfl | hr0
      · rw [higherOrderMetaFib_of_gt a u hgt]; simp
      · have hu0 : (u m).1 = 0 := by simpa using congr_arg Fin.val (hu ⟨0, hr0⟩)
        rw [higherOrderMetaFib_of_gt a u hgt]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hu0, Nat.sub_zero]
  refine ⟨hm_eq, fun i ↦ ?_⟩
  rcases eq_or_ne i.1 0 with hi0 | hine
  · rw [hi0, add_zero]
  · rw [higherOrderMetaFib_of_gt a u (by omega), hm_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [congr_arg Fin.val (hu i), show m + i.1 - (j.1 + 1) - i.1 = m - (j.1 + 1) by omega]

/-- Recurrence jump formula `f^{(r)}(m + r) = (∑ j, a j) * f^{(r)}(m)` at a reset index
`m ≥ r`. -/
theorem higherOrderMetaFib_reset_add_r {R : Type*} [CommRing R] {r : ℕ} (hr : 0 < r)
    (a : Fin r → R) (u : ℕ → Fin r) {m : ℕ} (hm : r ≤ m)
    (hu : ∀ i : Fin r, u (m + i.1) = i) (hur : u (m + r) = ⟨0, hr⟩) :
    higherOrderMetaFib r a u (m + r) = (∑ j : Fin r, a j) * higherOrderMetaFib r a u m := by
  obtain ⟨_, hconst⟩ := higherOrderMetaFib_reset_eq a u hm hu
  rw [higherOrderMetaFib_of_gt a u (by omega), hur, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [Fin.val_mk, show m + r - (j.1 + 1) - 0 = m + (r - 1 - j.1) by omega,
      hconst ⟨r - 1 - j.1, by have := j.2; omega⟩]

/-! ### Sharpness counterexamples for order-`r` ratio bounds -/

/-- Sufficient condition for `HasBoundedGaps S c`: every `x` meets `S` in `(x, x + c]`. -/
theorem hasBoundedGaps_of_forall_exists {S : Set ℕ} {c : ℕ}
    (H : ∀ x : ℕ, ∃ m ∈ S, x < m ∧ m ≤ x + c) : HasBoundedGaps S c := by
  have hinf : S.Infinite :=
    Set.infinite_of_forall_exists_gt fun x ↦ let ⟨m, hm, hlt, _⟩ := H x; ⟨m, hm, hlt⟩
  rw [hasBoundedGaps_iff]
  refine ⟨hinf, fun k ↦ ?_⟩
  obtain ⟨m, hm, hlt, hle⟩ := H (Nat.nth (· ∈ S) k)
  refine le_trans ((Nat.isLeast_nth_of_infinite hinf (k + 1)).2 ?_) hle
  exact ⟨hm, fun j hj ↦ lt_of_le_of_lt ((Nat.nth_le_nth hinf).mpr (Nat.lt_succ_iff.mp hj)) hlt⟩

/-- Shifted periodic sequence `n ↦ (n + r - 1) mod r` in `Fin r`, witnessing sharpness of
excluding reset indices in `{1, …, r - 1}` at `c = r`. -/
def shiftedModSeq (r : ℕ) [NeZero r] (n : ℕ) : Fin r :=
  ⟨(n + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩

/-- Definitional unfolding of `shiftedModSeq`. -/
theorem shiftedModSeq_def (r : ℕ) [NeZero r] (n : ℕ) : shiftedModSeq r n =
    ⟨(n + r - 1) % r, Nat.mod_lt _ (NeZero.pos r)⟩ := by unfold shiftedModSeq; rfl

private lemma shiftedModSeq_mul_add_one {r : ℕ} [NeZero r] (q : ℕ) {i : ℕ} (hi : i < r) :
    shiftedModSeq r (q * r + 1 + i) = ⟨i, hi⟩ := by
  have hr : 1 ≤ r := NeZero.pos r
  ext; simp only [shiftedModSeq_def]
  have heq : q * r + 1 + i + r - 1 = i + (q + 1) * r := by
    have : (q + 1) * r = q * r + r := Nat.succ_mul q r; omega
  rw [heq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]

/-- Boundary sharpness counterexample at `c = r` for all `r ≥ 2`: for `u = shiftedModSeq r` and
`a = 1`, all recurrence indices for `n ≥ r + 1` are nonnegative, `higherOrderResetSet r u` has
gaps `≤ r`, and the post-reset ramp condition holds everywhere, yet
`(seqRatioSet (higherOrderMetaFib r (fun _ ↦ 1) u)).ncard = 3 > 2`. -/
theorem counterexample_higherOrder_c_eq_r {r : ℕ} [NeZero r] (hr : 2 ≤ r) :
    (∀ n ≥ r + 1, ∀ j : Fin r, j.1 + 1 + (shiftedModSeq r n).1 ≤ n) ∧
      HasBoundedGaps (higherOrderResetSet r (shiftedModSeq r)) r ∧
      (∀ m ∈ higherOrderResetSet r (shiftedModSeq r),
        ∀ t ∈ Set.Icc 1 (r - 2), (shiftedModSeq r (m + r + t) : ℕ) ≤ t) ∧
      (seqRatioSet (higherOrderMetaFib r (fun _ ↦ (1 : ℤ)) (shiftedModSeq r))).ncard = 3 := by
  have hu_decomp : ∀ n ≥ 1,
      n = ((n - 1) / r) * r + 1 + (n - 1) % r ∧ (shiftedModSeq r n).1 = (n - 1) % r := fun n hn ↦ by
    have hdiv : ((n - 1) / r) * r + (n - 1) % r = n - 1 := by
      rw [mul_comm]; exact Nat.div_add_mod (n - 1) r
    have hlt : (n - 1) % r < r := Nat.mod_lt _ (by omega)
    have heq : n = ((n - 1) / r) * r + 1 + (n - 1) % r := by omega
    exact ⟨heq, by conv_lhs => rw [heq]; rw [shiftedModSeq_mul_add_one ((n - 1) / r) hlt]⟩
  have hreset_mul : ∀ q : ℕ, (∀ i : Fin r, shiftedModSeq r ((q * r + 1) + i.1) = i) ∧
      shiftedModSeq r ((q * r + 1) + r) = ⟨0, by omega⟩ := fun q ↦
    ⟨fun i ↦ shiftedModSeq_mul_add_one q i.2, by
      rw [show q * r + 1 + r = (q + 1) * r + 1 + 0 by ring]
      exact shiftedModSeq_mul_add_one (q + 1) (by omega)⟩
  refine ⟨fun n hn j ↦ ?_, hasBoundedGaps_of_forall_exists fun x ↦ ?_, fun m hm t ht ↦ ?_, ?_⟩
  · obtain ⟨hneq, hval⟩ := hu_decomp n (by omega)
    have hq : 1 ≤ (n - 1) / r := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have := j.2; have := Nat.le_mul_of_pos_left r hq; omega
  · rcases eq_or_ne x 0 with rfl | hx0
    · obtain ⟨h1, h2⟩ := hreset_mul 0
      exact ⟨1, Or.inl ⟨by simpa using h1, ⟨by omega, by simpa using h2⟩⟩, by omega, by omega⟩
    · obtain ⟨h1, h2⟩ := hreset_mul ((x - 1) / r + 1)
      have hdiv : ((x - 1) / r) * r + (x - 1) % r = x - 1 := by
        rw [mul_comm]; exact Nat.div_add_mod (x - 1) r
      have := Nat.mod_lt (x - 1) (by omega : 0 < r)
      have : ((x - 1) / r + 1) * r = ((x - 1) / r) * r + r := by ring
      exact ⟨((x - 1) / r + 1) * r + 1, Or.inl ⟨h1, ⟨by omega, h2⟩⟩, by omega, by omega⟩
  · obtain ⟨ht1, htr⟩ := Set.mem_Icc.mp ht
    rcases hm with ⟨hu_i, _⟩ | rfl
    · have hm1 : 1 ≤ m := by
        rcases eq_or_ne m 0 with rfl | hm0
        · have h0 := congr_arg Fin.val (hu_i ⟨0, by omega⟩)
          simp only [add_zero, shiftedModSeq_def, zero_add] at h0
          rw [Nat.mod_eq_of_lt (by omega)] at h0; omega
        · omega
      obtain ⟨hdecomp, hval0⟩ := hu_decomp m hm1
      have h0 : (shiftedModSeq r m).1 = 0 := by simpa using congr_arg Fin.val (hu_i ⟨0, by omega⟩)
      have hmod0 : (m - 1) % r = 0 := hval0.symm.trans h0
      have : ((m - 1) / r + 1) * r = ((m - 1) / r) * r + r := Nat.succ_mul _ _
      rw [show m + r + t = ((m - 1) / r + 1) * r + 1 + t by omega,
        shiftedModSeq_mul_add_one ((m - 1) / r + 1) (by omega)]
    · rw [show 0 + r + t = 1 * r + 1 + (t - 1) by omega, shiftedModSeq_mul_add_one 1 (by omega)]
      dsimp; omega
  · let f := higherOrderMetaFib r (fun _ ↦ (1 : ℤ)) (shiftedModSeq r)
    have hf_ne : ∀ n, f n ≠ 0 := fun n ↦ by
      have := one_le_higherOrderMetaFib_ones hr (shiftedModSeq r) n; dsimp [f]; omega
    have hf_lt : ∀ n < r, f n = 1 := fun n hn ↦ higherOrderMetaFib_of_lt _ _ hn
    have hf_r : f r = (r : ℤ) := by dsimp [f]; rw [higherOrderMetaFib_self]; simp
    have hf_r1 : f (r + 1) = 2 * (r : ℤ) - 1 := by
      dsimp [f]
      have hu_r1 : shiftedModSeq r (r + 1) = ⟨0, by omega⟩ := by
        rw [show r + 1 = 1 * r + 1 + 0 by omega]; exact shiftedModSeq_mul_add_one 1 (by omega)
      rw [higherOrderMetaFib_of_gt _ _ (by omega), hu_r1]
      simp only [one_mul, Nat.sub_zero]
      let j0 : Fin r := ⟨0, by omega⟩
      have hterm : ∀ j : Fin r,
          higherOrderMetaFib r (fun _ ↦ (1 : ℤ)) (shiftedModSeq r) (r + 1 - (j.1 + 1)) =
            1 + if j = j0 then (r : ℤ) - 1 else 0 := fun j ↦ by
        rw [show r + 1 - (j.1 + 1) = r - j.1 by omega]
        by_cases hj : j = j0
        · subst hj; simp [j0]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, add_zero]
          exact higherOrderMetaFib_of_lt _ _ (by have : j.1 ≠ 0 := fun h0 ↦ hj (Fin.ext h0); omega)
      simp_rw [hterm]; rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]; linarith
    have hf_ge : ∀ n ≥ r + 1, f (n + 1) = f n ∨ f (n + 1) = (r : ℤ) * f n := fun n hn ↦ by
      obtain ⟨hdecomp, _⟩ := hu_decomp n (by omega)
      let q := (n - 1) / r; let i := (n - 1) % r; have hni : n = q * r + 1 + i := hdecomp
      have hq : 1 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hi : i < r := Nat.mod_lt _ (by omega)
      have hmq : r ≤ q * r + 1 := by have := Nat.le_mul_of_pos_left r hq; omega
      obtain ⟨hu_q, hur_q⟩ := hreset_mul q
      obtain ⟨_, hconst⟩ :=
        higherOrderMetaFib_reset_eq (fun _ ↦ (1 : ℤ)) (shiftedModSeq r) hmq hu_q
      have hfn_eq : f n = f (q * r + 1) := by rw [hni]; exact hconst ⟨i, hi⟩
      by_cases hi1 : i + 1 < r
      · left; rw [show n + 1 = q * r + 1 + (i + 1) by omega, hfn_eq]; exact hconst ⟨i + 1, hi1⟩
      · right
        have hadd_r := higherOrderMetaFib_reset_add_r (by omega) (fun _ ↦ (1 : ℤ))
          (shiftedModSeq r) hmq hu_q hur_q
        rw [show n + 1 = (q * r + 1) + r by omega, hfn_eq]; dsimp [f]; rw [hadd_r]; simp
    have hset : seqRatioSet f = {1, (2 * (r : ℚ) - 1) / (r : ℚ), (r : ℚ)} := by
      ext y; simp only [mem_seqRatioSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨n, hfn, hy⟩ ↦ ?_, ?_⟩
      · subst hy
        rcases lt_trichotomy n (r - 1) with hlt | rfl | hgt
        · left; rw [hf_lt n (by omega), hf_lt (n + 1) (by omega)]; simp
        · right; right; rw [show r - 1 + 1 = r by omega, hf_r, hf_lt (r - 1) (by omega)]; simp
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hgt) with heq | hgt2
          · rw [show n = r by omega, hf_r1, hf_r]; right; left; push_cast; rfl
          · rcases hf_ge n (by omega) with heq | heq
            · left; rw [heq, div_self (Int.cast_ne_zero.mpr hfn)]
            · right; right; rw [heq]; push_cast
              exact mul_div_cancel_right₀ (r : ℚ) (Int.cast_ne_zero.mpr hfn)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, hf_ne 0, by rw [hf_lt 0 (by omega), hf_lt 1 (by omega)]; simp⟩
        · exact ⟨r, hf_ne r, by rw [hf_r1, hf_r]; push_cast; rfl⟩
        · exact ⟨r - 1, hf_ne (r - 1),
            by rw [show r - 1 + 1 = r by omega, hf_r, hf_lt (r - 1) (by omega)]; simp⟩
    rw [hset, Set.ncard_eq_three]
    have hrq : (2 : ℚ) ≤ (r : ℚ) := (by exact_mod_cast hr); have hr_ne : (r : ℚ) ≠ 0 := by linarith
    refine ⟨1, (2 * (r : ℚ) - 1) / (r : ℚ), (r : ℚ), ?_, by linarith, ?_, rfl⟩
    · intro h; have := (eq_div_iff hr_ne).mp h; linarith
    · intro h; have := (div_eq_iff hr_ne).mp h; nlinarith

/-- Sequence `(0, 0, 0, 0, 0) ++ (0, 1, 2, 0, 2)^ω` in `Fin 3`, witnessing that at `r = 3` a
post-reset shift `u_{m + 4} = 2` reaches strictly below `m` and yields infinitely many ratios. -/
def postResetJumpSeq (n : ℕ) : Fin 3 :=
  if n < 5 then 0
  else if n % 5 = 0 then 0 else if n % 5 = 1 then 1
  else if n % 5 = 2 then 2 else if n % 5 = 3 then 0 else 2

/-- Definitional unfolding of `postResetJumpSeq`. -/
theorem postResetJumpSeq_def (n : ℕ) : postResetJumpSeq n =
    if n < 5 then 0 else if n % 5 = 0 then 0 else if n % 5 = 1 then 1
    else if n % 5 = 2 then 2 else if n % 5 = 3 then 0 else 2 := by unfold postResetJumpSeq; rfl

private lemma postResetJumpSeq_five_mul_add {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    postResetJumpSeq (5 * k + i) =
      if i % 5 = 0 then 0 else if i % 5 = 1 then 1
      else if i % 5 = 2 then 2 else if i % 5 = 3 then 0 else 2 := by
  rw [postResetJumpSeq_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    Nat.mul_add_mod_self_left 5 k i]

private lemma postResetJumpSeq_reset_mul {k : ℕ} (hk : 1 ≤ k) :
    (∀ i : Fin 3, postResetJumpSeq (5 * k + i.1) = i) ∧
      postResetJumpSeq (5 * k + 3) = ⟨0, by omega⟩ :=
  ⟨fun | ⟨0, _⟩ => by simpa using postResetJumpSeq_five_mul_add hk 0
       | ⟨1, _⟩ => by simpa using postResetJumpSeq_five_mul_add hk 1
       | ⟨2, _⟩ => by simpa using postResetJumpSeq_five_mul_add hk 2,
   by simpa using postResetJumpSeq_five_mul_add hk 3⟩

private lemma postResetJumpSeq_step {k : ℕ} (hk : 1 ≤ k) :
    higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq (5 * k + 3) =
      3 * higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq (5 * k) ∧
    higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq (5 * k + 4) =
      higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq (5 * k - 1) +
        2 * higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq (5 * k) ∧
    higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq (5 * k + 5) =
      higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq (5 * k - 1) +
        6 * higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq (5 * k) := by
  let f := higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq
  obtain ⟨hu_i, hur⟩ := postResetJumpSeq_reset_mul hk
  obtain ⟨_, hconst⟩ :=
    higherOrderMetaFib_reset_eq (fun _ ↦ (1 : ℤ)) postResetJumpSeq (m := 5 * k) (by omega) hu_i
  have hf3 : f (5 * k + 3) = 3 * f (5 * k) := by
    simpa [f] using higherOrderMetaFib_reset_add_r (by omega) (fun _ ↦ (1 : ℤ))
      postResetJumpSeq (m := 5 * k) (by omega) hu_i hur
  have hu4 : postResetJumpSeq (5 * k + 4) = 2 := by simpa using postResetJumpSeq_five_mul_add hk 4
  have hu5 : postResetJumpSeq (5 * k + 5) = 0 := by simpa using postResetJumpSeq_five_mul_add hk 5
  have hf4 : f (5 * k + 4) = f (5 * k - 1) + 2 * f (5 * k) := by
    change higherOrderMetaFib 3 _ _ _ = _
    rw [higherOrderMetaFib_of_gt _ _ (by omega), Fin.sum_univ_three, hu4]
    simp only [one_mul, Fin.val_zero, Fin.val_one, Fin.val_two]
    rw [show 5 * k + 4 - 1 - 2 = 5 * k + 1 by omega, show 5 * k + 4 - 2 - 2 = 5 * k by omega,
      show 5 * k + 4 - 3 - 2 = 5 * k - 1 by omega, hconst ⟨1, by omega⟩]; ring
  have hf5 : f (5 * k + 5) = f (5 * k - 1) + 6 * f (5 * k) := by
    change higherOrderMetaFib 3 _ _ _ = _; dsimp [f] at hf3 hf4
    rw [higherOrderMetaFib_of_gt _ _ (by omega), Fin.sum_univ_three, hu5]
    simp only [one_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero]
    rw [show 5 * k + 5 - 1 = 5 * k + 4 by omega, show 5 * k + 5 - 2 = 5 * k + 3 by omega,
      show 5 * k + 5 - 3 = 5 * k + 2 by omega, hf4, hf3, hconst ⟨2, by omega⟩]; ring
  exact ⟨hf3, hf4, hf5⟩

/-- Post-reset jump counterexample at order `r = 3`: for `u = postResetJumpSeq`, all recurrence
indices `n - (j + 1) - u_n` (`n ≥ 4`) are nonnegative, `higherOrderResetSet 3 u` has gaps `≤ 5`,
and no reset index lies in `{1, 2}`, yet `seqRatioSet (higherOrderMetaFib 3 (fun _ ↦ 1) u)` is
infinite. -/
theorem counterexample_higherOrder_postReset_jump :
    (∀ n ≥ 4, ∀ j : Fin 3, j.1 + 1 + (postResetJumpSeq n).1 ≤ n) ∧
      HasBoundedGaps (higherOrderResetSet 3 postResetJumpSeq) 5 ∧
      (∀ m ∈ Set.Icc 1 2, m ∉ higherOrderResetSet 3 postResetJumpSeq) ∧
      (seqRatioSet (higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq)).Infinite := by
  refine ⟨fun n hn j ↦ ?_, hasBoundedGaps_of_forall_exists fun x ↦ ?_, fun m hm hreset ↦ ?_, ?_⟩
  · have := j.2; rcases eq_or_lt_of_le hn with rfl | hn5
    · rw [postResetJumpSeq_def, ite_eq_left (by omega : 4 < 5)]; simp only [Fin.val_zero]; omega
    · have := (postResetJumpSeq n).2; omega
  · obtain ⟨h1, h2⟩ := postResetJumpSeq_reset_mul (k := x / 5 + 1) (by omega)
    exact ⟨5 * (x / 5 + 1), Or.inl ⟨h1, ⟨by omega, h2⟩⟩, by omega, by omega⟩
  · obtain ⟨hm1, hm2⟩ := Set.mem_Icc.mp hm
    rcases hreset with ⟨hu_i, _⟩ | rfl
    · have h1 : (postResetJumpSeq (m + 1)).1 = 1 := congr_arg Fin.val (hu_i ⟨1, by omega⟩)
      rw [postResetJumpSeq_def, ite_eq_left (by omega : m + 1 < 5), Fin.val_zero] at h1; omega
    · omega
  · let f := higherOrderMetaFib 3 (fun _ ↦ (1 : ℤ)) postResetJumpSeq
    have hf1 : f 1 = 1 := higherOrderMetaFib_of_lt _ _ (by omega)
    have hf2 : f 2 = 1 := higherOrderMetaFib_of_lt _ _ (by omega)
    have hf3 : f 3 = 3 := by dsimp [f]; rw [higherOrderMetaFib_self]; simp
    have hf4 : f 4 = 5 := by
      dsimp [f]; rw [higherOrderMetaFib_of_gt _ _ (by omega), Fin.sum_univ_three,
        postResetJumpSeq_def, ite_eq_left (by omega : 4 < 5)]
      simp only [one_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero]
      change f 3 + f 2 + f 1 = 5; omega
    have hf5 : f 5 = 9 := by
      dsimp [f]
      rw [higherOrderMetaFib_of_gt _ _ (by omega), Fin.sum_univ_three,
        show postResetJumpSeq 5 = 0 by simpa using postResetJumpSeq_five_mul_add le_rfl 0]
      simp only [one_mul, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.sub_zero]
      change f 4 + f 3 + f 2 = 9; omega
    let x : ℕ → ℤ := fun k ↦ f (5 * (k + 1) - 1)
    let y : ℕ → ℤ := fun k ↦ f (5 * (k + 1))
    have hxy_step : ∀ k : ℕ, x (k + 1) = x k + 2 * y k ∧ y (k + 1) = x k + 6 * y k := fun k ↦ by
      obtain ⟨_, h4, h5⟩ := postResetJumpSeq_step (k := k + 1) (by omega)
      exact ⟨by simpa [x, y, f, show 5 * (k + 2) - 1 = 5 * (k + 1) + 4 by omega] using h4,
        by simpa [x, y, f, show 5 * (k + 2) = 5 * (k + 1) + 5 by omega] using h5⟩
    have hdet_neg : ∀ k : ℕ, x (k + 1) * y k - x k * y (k + 1) < 0 := fun k ↦ by
      induction k with
      | zero => obtain ⟨hx1, hy1⟩ := hxy_step 0; rw [hx1, hy1, show x 0 = 5 from hf4,
          show y 0 = 9 from hf5]; omega
      | succ k ih =>
        obtain ⟨hx1, hy1⟩ := hxy_step k; obtain ⟨hx2, hy2⟩ := hxy_step (k + 1)
        have : x (k + 2) * y (k + 1) - x (k + 1) * y (k + 2) =
            4 * (x (k + 1) * y k - x k * y (k + 1)) := by rw [hx2, hy2, hx1, hy1]; ring
        linarith
    have hy_pos : ∀ k : ℕ, 0 < (y k : ℚ) := fun k ↦ by
      have h1 := one_le_higherOrderMetaFib_ones (r := 3) (by omega) postResetJumpSeq (5 * (k + 1))
      exact_mod_cast lt_of_lt_of_le Int.zero_lt_one h1
    let q : ℕ → ℚ := fun k ↦ (f (5 * (k + 1) + 4) : ℚ) / (f (5 * (k + 1) + 3) : ℚ)
    have hq_mem : ∀ k : ℕ, q k ∈ seqRatioSet f := fun k ↦ by
      have := one_le_higherOrderMetaFib_ones (r := 3) (by omega) postResetJumpSeq (5 * (k + 1) + 3)
      exact ⟨5 * (k + 1) + 3, by dsimp [f]; omega, rfl⟩
    have hq_eq : ∀ k : ℕ, q k = ((x k : ℚ) / (y k : ℚ) + 2) / 3 := fun k ↦ by
      obtain ⟨h3, h4, _⟩ := postResetJumpSeq_step (k := k + 1) (by omega)
      have hy_ne : (y k : ℚ) ≠ 0 := ne_of_gt (hy_pos k)
      dsimp [q]; rw [show f (5 * (k + 1) + 4) = x k + 2 * y k from h4,
        show f (5 * (k + 1) + 3) = 3 * y k from h3]; push_cast; field_simp
    have hanti : StrictAnti q := strictAnti_nat_of_succ_lt fun k ↦ by
      rw [hq_eq (k + 1), hq_eq k]
      have hlt_xy : (x (k + 1) : ℚ) / (y (k + 1) : ℚ) < (x k : ℚ) / (y k : ℚ) := by
        rw [div_lt_div_iff₀ (hy_pos (k + 1)) (hy_pos k)]
        have : (x (k + 1) * y k - x k * y (k + 1) : ℚ) < 0 := by exact_mod_cast hdet_neg k
        linarith
      linarith
    exact Set.infinite_of_injective_forall_mem hanti.injective hq_mem

/-! ### Sharp order-`r` ratio-set finiteness and cardinality bounds -/

/-- Initial `r` universal ratios `higherOrderRatRatio r u (m + i)` after a reset index `m`
are `1, …, 1, ∑ j, X_j`. -/
theorem higherOrderRatRatio_reset_window {r : ℕ} (hr : 2 ≤ r) (u : ℕ → Fin r) {m : ℕ}
    (hm : m = 0 ∨ (r ≤ m ∧ m ∈ higherOrderResetSet r u)) :
    (∀ i < r - 1, higherOrderRatRatio r u (m + i) = 1) ∧
      higherOrderRatRatio r u (m + (r - 1)) = ∑ j : Fin r, higherOrderParam r j := by
  rcases hm with rfl | ⟨hmr, hreset⟩
  · refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [zero_add, higherOrderRatRatio_def, higherOrderMetaFibRat_def,
        higherOrderMetaFib_of_lt _ _ (by omega), higherOrderMetaFib_of_lt _ _ (by omega), div_one]
    · rw [zero_add, higherOrderRatRatio_def, show r - 1 + 1 = r by omega, higherOrderMetaFibRat_def,
        higherOrderMetaFib_self, higherOrderMetaFib_of_lt _ _ (by omega), div_one]
  · rcases hreset with ⟨hu_i, h0, hur⟩ | rfl
    · obtain ⟨_, hconst⟩ := higherOrderMetaFib_reset_eq (higherOrderParam r) u hmr hu_i
      have hadd_r := higherOrderMetaFib_reset_add_r h0 (higherOrderParam r) u hmr hu_i hur
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [higherOrderRatRatio_def, higherOrderMetaFibRat_def, add_assoc, hconst ⟨i + 1, by omega⟩,
          hconst ⟨i, by omega⟩, ← higherOrderMetaFibRat_def,
          div_self (higherOrderMetaFibRat_ne_zero hr u m)]
      · rw [higherOrderRatRatio_def, show m + (r - 1) + 1 =
        m + r by omega, higherOrderMetaFibRat_def,
          hadd_r, hconst ⟨r - 1, by omega⟩, ← higherOrderMetaFibRat_def,
          mul_div_cancel_right₀ _ (higherOrderMetaFibRat_ne_zero hr u m)]
    · omega

private lemma div_add_eq_inv_prod_higherOrderRatRatio {r : ℕ} (hr : 2 ≤ r) (u : ℕ → Fin r)
    (m : ℕ) {d s : ℕ} (hds : d ≤ s) :
    higherOrderMetaFibRat r u (m + d) / higherOrderMetaFibRat r u (m + s) =
      (∏ q ∈ Finset.Ico d s, higherOrderRatRatio r u (m + q))⁻¹ := by
  induction s, hds using Nat.le_induction with
  | base => simp [div_self (higherOrderMetaFibRat_ne_zero hr u (m + d))]
  | succ s hds ih =>
    rw [Finset.prod_Ico_succ_top hds, mul_inv, ← ih, higherOrderRatRatio_def, inv_div, ← add_assoc,
      div_mul_div_cancel₀ (higherOrderMetaFibRat_ne_zero hr u (m + s))]

private lemma higherOrderRatRatio_expand {r : ℕ} (hr : 2 ≤ r) (u : ℕ → Fin r) (m : ℕ) {s : ℕ}
    (hsr : r ≤ s) (hε : (u (m + r + (s + 1 - r))).1 ≤ s + 1 - r) :
    higherOrderRatRatio r u (m + s) =
      ∑ j : Fin r, higherOrderParam r j *
        (∏ q ∈ Finset.Ico (r + (s + 1 - r) - (j.1 + 1) - (u (m + r + (s + 1 - r))).1) s,
          higherOrderRatRatio r u (m + q))⁻¹ := by
  rw [higherOrderRatRatio_def, show m + s + 1 = m + r + (s + 1 - r) by omega,
    higherOrderMetaFibRat_def, higherOrderMetaFib_of_gt _ _ (by omega), div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := j.2
  have hidx : m + r + (s + 1 - r) - (j.1 + 1) - (u (m + r + (s + 1 - r))).1 =
      m + (r + (s + 1 - r) - (j.1 + 1) - (u (m + r + (s + 1 - r))).1) := by omega
  change higherOrderParam r j *
      higherOrderMetaFibRat r u (m + r + (s + 1 - r) - (j.1 + 1) - (u (m + r + (s + 1 - r))).1) *
      (higherOrderMetaFibRat r u (m + s))⁻¹ = _
  rw [hidx, mul_assoc, ← div_eq_mul_inv,
    div_add_eq_inv_prod_higherOrderRatRatio hr u m (by omega)]

/-- Window invariance of `higherOrderRatRatio r u` over `r + K` steps matching an initial
`r`-ratio segment and post-reset shifts under the ramp bound. -/
theorem higherOrderRatRatio_add_eq_of_eq_on {r : ℕ} (hr : 2 ≤ r) {u₁ u₂ : ℕ → Fin r}
    {m₁ m₂ K : ℕ}
    (hinit : ∀ i < r, higherOrderRatRatio r u₁ (m₁ + i) = higherOrderRatRatio r u₂ (m₂ + i))
    (hramp₁ : ∀ t : ℕ, 1 ≤ t → t ≤ r - 2 → t ≤ K → (u₁ (m₁ + r + t) : ℕ) ≤ t)
    (hshift : ∀ t : ℕ, 1 ≤ t → t ≤ K → u₁ (m₁ + r + t) = u₂ (m₂ + r + t)) :
    ∀ s < r + K, higherOrderRatRatio r u₁ (m₁ + s) = higherOrderRatRatio r u₂ (m₂ + s) := by
  intro s hs
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases hsr : s < r
    · exact hinit s hsr
    · have hsr' : r ≤ s := le_of_not_gt hsr
      have heq_u : u₁ (m₁ + r + (s + 1 - r)) = u₂ (m₂ + r + (s + 1 - r)) :=
        hshift (s + 1 - r) (by omega) (by omega)
      have hε₁ : (u₁ (m₁ + r + (s + 1 - r))).1 ≤ s + 1 - r := by
        by_cases htr : s + 1 - r ≤ r - 2
        · exact hramp₁ _ (by omega) htr (by omega)
        · have := (u₁ (m₁ + r + (s + 1 - r))).2; omega
      have hε₂ : (u₂ (m₂ + r + (s + 1 - r))).1 ≤ s + 1 - r := heq_u ▸ hε₁
      rw [higherOrderRatRatio_expand hr u₁ m₁ hsr' hε₁,
        higherOrderRatRatio_expand hr u₂ m₂ hsr' hε₂, ← heq_u]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      exact Finset.prod_congr rfl fun q hq ↦
        ih q (Finset.mem_Ico.mp hq).2 (lt_trans (Finset.mem_Ico.mp hq).2 hs)

/-- Clamped finite-window shift sequence matching `w` wherever `w` obeys the post-reset
ramp bound and returning `0` elsewhere. -/
def clampWordSeq (r : ℕ) (hr : 0 < r) (d : ℕ) (w : Fin d → Fin r) (n : ℕ) : Fin r :=
  if h : r + 1 ≤ n ∧ n - (r + 1) < d then
    if (w ⟨n - (r + 1), h.2⟩).1 ≤ n - r then w ⟨n - (r + 1), h.2⟩ else ⟨0, hr⟩
  else ⟨0, hr⟩

/-- Definitional unfolding of `clampWordSeq`. -/
theorem clampWordSeq_def (r : ℕ) (hr : 0 < r) (d : ℕ) (w : Fin d → Fin r) (n : ℕ) :
    clampWordSeq r hr d w n =
      if h : r + 1 ≤ n ∧ n - (r + 1) < d then
        if (w ⟨n - (r + 1), h.2⟩).1 ≤ n - r then w ⟨n - (r + 1), h.2⟩ else ⟨0, hr⟩
      else ⟨0, hr⟩ := by
  unfold clampWordSeq; rfl

private lemma sum_range_pow_eq_div {r : ℕ} (hr : 2 ≤ r) (m : ℕ) :
    (∑ k ∈ Finset.range m, r ^ k) = (r ^ m - 1) / (r - 1) := by
  have hmul : (r - 1) * (∑ k ∈ Finset.range m, r ^ k) = r ^ m - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih, Nat.sub_mul, one_mul, ← pow_succ']
      have h1 : 1 ≤ r ^ m := Nat.one_le_pow m r (by omega)
      have h2 : r ^ m ≤ r ^ (m + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ m)
      omega
  rw [← hmul, Nat.mul_div_right _ (by omega)]

/-- Sharp order-`r` universal ratio-set bound: for `2 ≤ r`, if `higherOrderBarrierResetSet r u` has
bounded gaps `≤ c` (which forces `r ≤ c`), contains no index in `{1, …, r - 1}`, and `u` satisfies
the initial ramp `u_{r + t} ≤ t` for `1 ≤ t ≤ r - 2`, then `higherOrderRatFuncRatioSet r u` is
finite of cardinality at most `1 + (r ^ (c + 1 - r) - 1) / (r - 1)`. -/
theorem finite_and_ncard_higherOrderRatFuncRatioSet_le {r c : ℕ} (hr : 2 ≤ r)
    {u : ℕ → Fin r} (hgaps : HasBoundedGaps (higherOrderBarrierResetSet r u) c)
    (hno_init : ∀ m ∈ Set.Icc 1 (r - 1), m ∉ higherOrderBarrierResetSet r u)
    (hramp0 : ∀ t ∈ Set.Icc 1 (r - 2), (u (r + t) : ℕ) ≤ t) :
    (higherOrderRatFuncRatioSet r u).Finite ∧
      (higherOrderRatFuncRatioSet r u).ncard ≤ 1 + (r ^ (c + 1 - r) - 1) / (r - 1) := by
  have hr0 : 0 < r := by omega
  obtain ⟨hinf, hbound⟩ := hasBoundedGaps_iff _ _ |>.mp hgaps
  have hrc : r ≤ c := by
    let n1 := Nat.nth (· ∈ higherOrderBarrierResetSet r u) 1
    have hn0 : Nat.nth (· ∈ higherOrderBarrierResetSet r u) 0 = 0 :=
      nth_zero_of_zero_mem (zero_mem_higherOrderBarrierResetSet r u)
    have hn1_pos : 0 < n1 := hn0 ▸ (Nat.nth_lt_nth hinf).mpr Nat.zero_lt_one
    have hn1_ge : r ≤ n1 := by
      by_contra hlt; exact hno_init n1 ⟨by omega, by omega⟩ (Nat.nth_mem_of_infinite hinf 1)
    have hn1_le : n1 ≤ c := by simpa [n1, hn0] using hbound 0
    omega
  let evalWord : (d : ℕ) → (Fin d → Fin r) → HigherOrderRatField r := fun d w ↦
    higherOrderRatRatio r (clampWordSeq r hr0 d w) (r - 1 + d)
  let cover : Set (HigherOrderRatField r) :=
    ({1} : Set (HigherOrderRatField r)) ∪
      ⋃ d ∈ Finset.range (c + 1 - r), Set.range (evalWord d)
  have hcover_fin : cover.Finite := (Set.finite_singleton 1).union <|
    (Finset.range (c + 1 - r)).finite_toSet.biUnion fun d _ ↦ Set.finite_range _
  have hsub : higherOrderRatFuncRatioSet r u ⊆ cover := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, hle, hlt⟩ := exists_nth_interval hinf (zero_mem_higherOrderBarrierResetSet r u) n
    set m := Nat.nth (· ∈ higherOrderBarrierResetSet r u) k
    have hm_mem : m ∈ higherOrderBarrierResetSet r u := Nat.nth_mem_of_infinite hinf k
    have hm_bound := hbound k
    let j := n - m; have hnj : n = m + j := (Nat.add_sub_of_le hle).symm
    have hj_lt : j < c := by omega
    have hm_cases : m = 0 ∨ (r ≤ m ∧ m ∈ higherOrderResetSet r u) := by
      rcases eq_or_ne m 0 with hm0 | hm0
      · exact Or.inl hm0
      · exact Or.inr ⟨by by_contra hlt_r; exact hno_init m ⟨by omega, by omega⟩ hm_mem,
          higherOrderBarrierResetSet_subset r u hm_mem⟩
    obtain ⟨hwin_one, hwin_sum⟩ := higherOrderRatRatio_reset_window hr u hm_cases
    have hm_ramp : ∀ t ∈ Set.Icc 1 (r - 2), (u (m + r + t) : ℕ) ≤ t := by
      rcases (mem_higherOrderBarrierResetSet_iff r u m).mp hm_mem with ⟨_, _, hramp_m⟩ | hm0
      · exact hramp_m
      · rw [hm0]; simpa using hramp0
    by_cases hjr : j < r - 1
    · left; rw [Set.mem_singleton_iff, hnj]; exact hwin_one j hjr
    · right; let d := j - (r - 1); rw [Set.mem_iUnion₂]
      refine ⟨d, Finset.mem_range.mpr (by omega), fun i ↦ u (m + r + 1 + i.1), ?_⟩
      let w : Fin d → Fin r := fun i ↦ u (m + r + 1 + i.1); dsimp [evalWord]
      have hzero_win := higherOrderRatRatio_reset_window hr (clampWordSeq r hr0 d w) (Or.inl rfl)
      have heq := higherOrderRatRatio_add_eq_of_eq_on hr
        (u₁ := u) (u₂ := clampWordSeq r hr0 d w) (m₁ := m) (m₂ := 0) (K := d)
        (fun i hi ↦ by
          rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hi) with hi' | rfl
          · rw [hwin_one i hi', hzero_win.1 i hi']
          · rw [hwin_sum, hzero_win.2])
        (fun t ht1 htr _ ↦ hm_ramp t ⟨ht1, htr⟩)
        (fun t ht1 htd ↦ by
          have hcond : r + 1 ≤ 0 + r + t ∧ 0 + r + t - (r + 1) < d := by omega
          have hval_le : (u (m + r + t)).1 ≤ t := by
            by_cases htr : t ≤ r - 2
            · exact hm_ramp t ⟨ht1, htr⟩
            · have := (u (m + r + t)).2; omega
          simp only [clampWordSeq, dite_eq_left hcond]
          have hw_eq : w ⟨0 + r + t - (r + 1), hcond.2⟩ = u (m + r + t) := by
            dsimp [w]; congr 1; omega
          rw [hw_eq, show 0 + r + t - r = t by omega, ite_eq_left hval_le])
        (r - 1 + d) (by omega)
      rw [zero_add] at heq; rw [hnj, show j = r - 1 + d by omega, heq]
  refine ⟨hcover_fin.subset hsub, (Set.ncard_le_ncard hsub hcover_fin).trans ?_⟩
  have hsum : ∑ d ∈ Finset.range (c + 1 - r), (Set.range (evalWord d)).ncard ≤
      ∑ d ∈ Finset.range (c + 1 - r), r ^ d :=
    Finset.sum_le_sum fun d _ ↦ (ncard_range_le_natCard _).trans_eq (by simp)
  refine (Set.ncard_union_le _ _).trans ?_
  rw [Set.ncard_singleton, ← sum_range_pow_eq_div hr]
  exact Nat.add_le_add_left ((ncard_biUnion_finset_le _ _).trans hsum) 1

/-- Universal order-`r` ratio-set bound phrased directly on `higherOrderResetSet r u` when all
resets satisfy the post-reset ramp condition `u_{m + r + t} ≤ t` (`1 ≤ t ≤ r - 2`). -/
theorem finite_and_ncard_higherOrderRatFuncRatioSet_le_of_ramp {r c : ℕ} (hr : 2 ≤ r)
    {u : ℕ → Fin r} (hgaps : HasBoundedGaps (higherOrderResetSet r u) c)
    (hno_init : ∀ m ∈ Set.Icc 1 (r - 1), m ∉ higherOrderResetSet r u)
    (hramp : ∀ m ∈ higherOrderResetSet r u, ∀ t ∈ Set.Icc 1 (r - 2), (u (m + r + t) : ℕ) ≤ t) :
    (higherOrderRatFuncRatioSet r u).Finite ∧
      (higherOrderRatFuncRatioSet r u).ncard ≤ 1 + (r ^ (c + 1 - r) - 1) / (r - 1) := by
  have heq := higherOrderBarrierResetSet_eq_of_ramp r u hramp
  refine finite_and_ncard_higherOrderRatFuncRatioSet_le hr (heq.symm ▸ hgaps)
    (fun m hm ↦ heq.symm ▸ hno_init m hm) fun t ht ↦ ?_
  simpa using hramp 0 (zero_mem_higherOrderResetSet r u) t ht

/-- Integer specialization of the sharp order-`r` ratio-set bound on
`higherOrderBarrierResetSet`. -/
theorem finite_and_ncard_seqRatioSet_higherOrderMetaFib_le {r c : ℕ} (hr : 2 ≤ r)
    (a : Fin r → ℤ) {u : ℕ → Fin r}
    (hgaps : HasBoundedGaps (higherOrderBarrierResetSet r u) c)
    (hno_init : ∀ m ∈ Set.Icc 1 (r - 1), m ∉ higherOrderBarrierResetSet r u)
    (hramp0 : ∀ t ∈ Set.Icc 1 (r - 2), (u (r + t) : ℕ) ≤ t) :
    (seqRatioSet (higherOrderMetaFib r a u)).Finite ∧
      (seqRatioSet (higherOrderMetaFib r a u)).ncard ≤ 1 + (r ^ (c + 1 - r) - 1) / (r - 1) :=
  let ⟨hfin, hle⟩ := finite_and_ncard_higherOrderRatFuncRatioSet_le hr hgaps hno_init hramp0
  let ⟨hsfin, hsle⟩ := ncard_seqRatioSet_higherOrderMetaFib_le hr a u hfin; ⟨hsfin, hsle.trans hle⟩

/-- Integer specialization of the order-`r` ratio-set bound on `higherOrderResetSet r u` under the
post-reset ramp condition. -/
theorem finite_and_ncard_seqRatioSet_higherOrderMetaFib_le_of_ramp {r c : ℕ} (hr : 2 ≤ r)
    (a : Fin r → ℤ) {u : ℕ → Fin r}
    (hgaps : HasBoundedGaps (higherOrderResetSet r u) c)
    (hno_init : ∀ m ∈ Set.Icc 1 (r - 1), m ∉ higherOrderResetSet r u)
    (hramp : ∀ m ∈ higherOrderResetSet r u, ∀ t ∈ Set.Icc 1 (r - 2), (u (m + r + t) : ℕ) ≤ t) :
    (seqRatioSet (higherOrderMetaFib r a u)).Finite ∧
      (seqRatioSet (higherOrderMetaFib r a u)).ncard ≤ 1 + (r ^ (c + 1 - r) - 1) / (r - 1) :=
  let ⟨hfin, hle⟩ := finite_and_ncard_higherOrderRatFuncRatioSet_le_of_ramp hr hgaps hno_init hramp
  let ⟨hsfin, hsle⟩ := ncard_seqRatioSet_higherOrderMetaFib_le hr a u hfin; ⟨hsfin, hsle.trans hle⟩

end Papers.arxiv_2412_11319
