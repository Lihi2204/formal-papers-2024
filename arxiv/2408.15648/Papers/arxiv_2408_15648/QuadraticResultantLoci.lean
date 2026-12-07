module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15648.HomogeneousModSqCounts
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Degree-`2` Resultant Loci and Tail Upper Bounds

Formalizes the explicit degree-`2` resultant `quadResultant` in `ℤ[a, b, c, d, e, f]`, its exact
identity with `genericResultant 2`, the complement relations among `|Ā_p|`, `|B̄_p|`, `|Ā_p'|`, and
`|B̄_p'|`, the upper bound `|Ā_p'| ≤ 2 p^5 - p^3` for all primes `p`, and the singular-locus
structure (`C̄_p`, `D̄_p`) and upper bound `|B̄_p'| < p^4 + 3 p^3` for `p > 3` under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2408_15648.quadResultant`,
  `Papers.arxiv_2408_15648.genericResultant_two_eq_quadResultant`,
  `Papers.arxiv_2408_15648.quad_weighted_count_eq_compl`: degree-`2` resultant and complement
  identities.
* `Papers.arxiv_2408_15648.card_quadBarApCompl_le`: upper bound `|Ā_p'| ≤ 2 p^5 - p^3` for every
  prime `p`.
* `Papers.arxiv_2408_15648.quadBarCp`, `Papers.arxiv_2408_15648.quadBarDp`,
  `Papers.arxiv_2408_15648.quadBarBpCompl_eq_quadBarCp`,
  `Papers.arxiv_2408_15648.natCard_quadBarSpProj_mul_eq`,
  `Papers.arxiv_2408_15648.prod_coords_ne_zero_of_mem_quadBarDp_sdiff_quadBarCp`,
  `Papers.arxiv_2408_15648.card_quadBarBpCompl_lt`: singular resultant locus, unconditional
  projective mod-`p^2` count for `quadResultant`, nonvanishing of coordinates on `D̄_p \ C̄_p`, and
  `|B̄_p'| < p^4 + 3 p^3` for `p > 3`.

## Source correspondence

* `arXiv:2408.15648v3`, Section 5 (`v5_Submitted.tex:1064-1096`): degree-`2` resultant `R` and
  Equations (5.2)–(5.4).
* `arXiv:2408.15648v3`, Section 5 (`v5_Submitted.tex:1126-1186`): upper bounds on `|Ā_p'|` and
  `|B̄_p'|`.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open scoped Polynomial

private lemma fin6_forall {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (i : Fin 6) : P i := by
  fin_cases i <;> assumption

private lemma fin6_ext {α : Type*} {x y : Fin 6 → α} (h0 : x 0 = y 0) (h1 : x 1 = y 1)
    (h2 : x 2 = y 2) (h3 : x 3 = y 3) (h4 : x 4 = y 4) (h5 : x 5 = y 5) : x = y := by
  ext i
  exact fin6_forall (P := fun i ↦ x i = y i) h0 h1 h2 h3 h4 h5 i

/-! ### 1. Degree-`2` resultant `quadResultant` and Equations (5.2)–(5.4) -/

/-- Explicit degree-`2` resultant `R = a²f² - abef - 2acdf + ace² + b²df - bcde + c²d²` in
`ℤ[a, b, c, d, e, f]` (`v5_Submitted.tex:1067`). -/
noncomputable def quadResultant : MvPolynomial (Fin 6) ℤ :=
  MvPolynomial.X 0 ^ 2 * MvPolynomial.X 5 ^ 2 -
    MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5 -
    2 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 5 +
    MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 ^ 2 +
    MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 5 -
    MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
    MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2

theorem quadResultant_def :
    quadResultant =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 5 ^ 2 -
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5 -
        2 * MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 5 +
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 ^ 2 +
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 5 -
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
        MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 :=
  rfl

@[simp]
theorem aeval_quadResultant {A : Type*} [CommRing A] (v : Fin 6 → A) :
    MvPolynomial.aeval v quadResultant =
      v 0 ^ 2 * v 5 ^ 2 - v 0 * v 1 * v 4 * v 5 - 2 * v 0 * v 2 * v 3 * v 5 +
        v 0 * v 2 * v 4 ^ 2 + v 1 ^ 2 * v 3 * v 5 - v 1 * v 2 * v 3 * v 4 +
        v 2 ^ 2 * v 3 ^ 2 := by
  simp [quadResultant]

/-- Exact equality `genericResultant 2 = quadResultant` in `MvPolynomial (Fin 6) ℤ`. -/
theorem genericResultant_two_eq_quadResultant :
    genericResultant 2 = quadResultant := by
  have hval := aeval_genericResultant 2 (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ)
  have hid : MvPolynomial.aeval (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ)
      (genericResultant 2) = genericResultant 2 := by simp
  calc genericResultant 2
      = MvPolynomial.aeval (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ)
          (genericResultant 2) := hid.symm
    _ = Polynomial.resultant
          (coeffPolyA 2 (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ))
          (coeffPolyB 2 (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ)) 2 2 := hval
    _ = quadResultant := by
        have hsyl : ∀ i j : Fin (2 + 2),
            Polynomial.sylvester
              (coeffPolyA 2 (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ))
              (coeffPolyB 2 (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ)) 2 2 i j =
            if j.1 < 2 then
              if h : j.1 ≤ i.1 ∧ i.1 ≤ j.1 + 2 then
                MvPolynomial.X ⟨3 + (i.1 - j.1), by omega⟩
              else 0
            else
              if h : j.1 ≤ i.1 + 2 ∧ i.1 ≤ j.1 then
                MvPolynomial.X ⟨i.1 + 2 - j.1, by omega⟩
              else 0 := by
          intro i j
          by_cases hj : j.1 < 2
          · rw [Polynomial.sylvester_apply_of_lt _ _ i j hj]
            simp only [hj, ↓reduceIte]
            split_ifs with hcond
            · rw [coeff_coeffPolyB]
              have hk : i.1 - j.1 ≤ 2 := by omega
              simp [hk]
            · rfl
          · rw [Polynomial.sylvester_apply_of_le _ _ i j (not_lt.mp hj)]
            simp only [hj, ↓reduceIte]
            split_ifs with hcond
            · rw [coeff_coeffPolyA]
              have hk : i.1 + 2 - j.1 ≤ 2 := by omega
              simp [hk]
            · rfl
        rw [Polynomial.resultant]
        change (Polynomial.sylvester
          (coeffPolyA 2 (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ))
          (coeffPolyB 2 (MvPolynomial.X : Fin 6 → MvPolynomial (Fin 6) ℤ)) 2 2).det = quadResultant
        rw [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four]
        simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hsyl]
        simp [Fin.succAbove, Fin.lt_def, quadResultant]
        ring

/-- `quadResultant` is homogeneous of degree `4`. -/
theorem isHomogeneous_quadResultant : quadResultant.IsHomogeneous 4 := by
  rw [← genericResultant_two_eq_quadResultant]
  exact isHomogeneous_genericResultant 2

/-- For quadratic polynomials `a X² + b X + c` and `d X² + e X + f` over a commutative ring `A`,
their degree-`(2, 2)` resultant equals `aeval ![a, b, c, d, e, f] quadResultant`
(`v5_Submitted.tex:1065-1067`). -/
theorem resultant_quadForms_eq_aeval_quadResultant {A : Type*} [CommRing A]
    (a b c d e f : A) :
    Polynomial.resultant
        (Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2)
        (Polynomial.C f + Polynomial.C e * Polynomial.X + Polynomial.C d * Polynomial.X ^ 2) 2 2 =
      MvPolynomial.aeval (![a, b, c, d, e, f] : Fin 6 → A) quadResultant := by
  let w : Fin 6 → A := ![c, b, a, f, e, d]
  have hA : coeffPolyA 2 w =
      Polynomial.C c + Polynomial.C b * Polynomial.X + Polynomial.C a * Polynomial.X ^ 2 := by
    rw [coeffPolyA_def, Fin.sum_univ_three]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two]
    rfl
  have hB : coeffPolyB 2 w =
      Polynomial.C f + Polynomial.C e * Polynomial.X + Polynomial.C d * Polynomial.X ^ 2 := by
    rw [coeffPolyB_def, Fin.sum_univ_three]
    simp only [Fin.val_zero, add_zero, pow_zero, mul_one, Fin.val_one, pow_one, Fin.val_two]
    rfl
  rw [← hA, ← hB, ← aeval_genericResultant 2 w, genericResultant_two_eq_quadResultant,
    aeval_quadResultant, aeval_quadResultant]
  change (c ^ 2 * d ^ 2 - c * b * e * d - 2 * c * a * f * d + c * a * e ^ 2 +
      b ^ 2 * f * d - b * a * f * e + a ^ 2 * f ^ 2) =
    (a ^ 2 * f ^ 2 - a * b * e * f - 2 * a * c * d * f + a * c * e ^ 2 +
      b ^ 2 * d * f - b * c * d * e + c ^ 2 * d ^ 2)
  ring

/-- Degree-`2` mod-`p` nonvanishing locus `Ā_p` (`v5_Submitted.tex:1068`). -/
noncomputable abbrev quadBarAp (p : ℕ) [NeZero p] : Finset (Fin 6 → ZMod p) :=
  barAp quadResultant p

/-- Degree-`2` mod-`p` smooth zero locus `B̄_p` (`v5_Submitted.tex:1068`). -/
noncomputable abbrev quadBarBp (p : ℕ) [NeZero p] : Finset (Fin 6 → ZMod p) :=
  barBp quadResultant p

/-- Degree-`2` mod-`p^2` projective nonvanishing locus `S̄_p` (`v5_Submitted.tex:1068`). -/
noncomputable abbrev quadBarSpProj (p : ℕ) : Set (RingProj (ZMod (p ^ 2)) 5) :=
  barSpProj quadResultant p

/-- Degree-`2` mod-`p` resultant zero locus `Ā_p' = {P ∈ (ℤ/pℤ)^6 : R(P) = 0}`
(`v5_Submitted.tex:1086`). -/
noncomputable def quadBarApCompl (p : ℕ) [NeZero p] : Finset (Fin 6 → ZMod p) :=
  Finset.univ.filter fun P ↦ MvPolynomial.aeval P quadResultant = 0

theorem quadBarApCompl_def (p : ℕ) [NeZero p] :
    quadBarApCompl p = Finset.univ.filter fun P ↦ MvPolynomial.aeval P quadResultant = 0 :=
  rfl

@[simp, grind =]
theorem mem_quadBarApCompl_iff {p : ℕ} [NeZero p] {P : Fin 6 → ZMod p} :
    P ∈ quadBarApCompl p ↔ MvPolynomial.aeval P quadResultant = 0 := by
  simp [quadBarApCompl]

/-- Degree-`2` mod-`p` singular resultant locus
`B̄_p' = {P ∈ (ℤ/pℤ)^6 : R(P) = 0 ∧ ∀ i, ∂R/∂X_i(P) = 0}` (`v5_Submitted.tex:1087`). -/
noncomputable def quadBarBpCompl (p : ℕ) [NeZero p] : Finset (Fin 6 → ZMod p) :=
  Finset.univ.filter fun P ↦
    MvPolynomial.aeval P quadResultant = 0 ∧
      ∀ i : Fin 6, MvPolynomial.aeval P (MvPolynomial.pderiv i quadResultant) = 0

theorem quadBarBpCompl_def (p : ℕ) [NeZero p] :
    quadBarBpCompl p = Finset.univ.filter fun P ↦
      MvPolynomial.aeval P quadResultant = 0 ∧
        ∀ i : Fin 6, MvPolynomial.aeval P (MvPolynomial.pderiv i quadResultant) = 0 :=
  rfl

@[simp, grind =]
theorem mem_quadBarBpCompl_iff {p : ℕ} [NeZero p] {P : Fin 6 → ZMod p} :
    P ∈ quadBarBpCompl p ↔
      MvPolynomial.aeval P quadResultant = 0 ∧
        ∀ i : Fin 6, MvPolynomial.aeval P (MvPolynomial.pderiv i quadResultant) = 0 := by
  simp [quadBarBpCompl]

/-- Complement relation `|Ā_p| = p^6 - |Ā_p'|` (`v5_Submitted.tex:1091`). -/
theorem card_quadBarAp_eq_sub (p : ℕ) [NeZero p] :
    (quadBarAp p).card = p ^ 6 - (quadBarApCompl p).card := by
  have hadd := Finset.card_filter_add_card_filter_not
    (fun P : Fin 6 → ZMod p ↦ MvPolynomial.aeval P quadResultant = 0) (s := Finset.univ)
  have heq : (Finset.univ.filter fun P : Fin 6 → ZMod p ↦
      ¬ MvPolynomial.aeval P quadResultant = 0) = quadBarAp p := by ext P; simp
  rw [heq, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hadd
  change (quadBarApCompl p).card + (quadBarAp p).card = p ^ 6 at hadd
  omega

/-- Complement relation `|B̄_p| = |Ā_p'| - |B̄_p'|` (`v5_Submitted.tex:1091`). -/
theorem card_quadBarBp_eq_sub (p : ℕ) [NeZero p] :
    (quadBarBp p).card = (quadBarApCompl p).card - (quadBarBpCompl p).card := by
  have hdisj : Disjoint (quadBarBp p) (quadBarBpCompl p) := by
    refine Finset.disjoint_left.mpr fun P h1 h2 ↦ ?_
    rcases (mem_barBp_iff.mp h1).2 with ⟨i, hi⟩
    exact hi ((mem_quadBarBpCompl_iff.mp h2).2 i)
  have hunion : quadBarBp p ∪ quadBarBpCompl p = quadBarApCompl p := by
    ext P
    simp only [Finset.mem_union, mem_barBp_iff, mem_quadBarBpCompl_iff, mem_quadBarApCompl_iff]
    constructor
    · rintro (⟨h0, _⟩ | ⟨h0, _⟩) <;> exact h0
    · intro h0
      by_cases hex : ∃ i : Fin 6, MvPolynomial.aeval P (MvPolynomial.pderiv i quadResultant) ≠ 0
      · exact Or.inl ⟨h0, hex⟩
      · push Not at hex
        exact Or.inr ⟨h0, hex⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion] at hcard
  omega

/-- Weighted numerator identity
`p^6 |Ā_p| + (p^6 - p^5) |B̄_p| = p^{12} - p^5 |Ā_p'| - (p^6 - p^5) |B̄_p'|` over `ℤ`
(`v5_Submitted.tex:1095`). -/
theorem quad_weighted_count_eq_compl (p : ℕ) [NeZero p] :
    ((p : ℤ) ^ 6 * (quadBarAp p).card + ((p : ℤ) ^ 6 - (p : ℤ) ^ 5) * (quadBarBp p).card) =
      (p : ℤ) ^ 12 - (p : ℤ) ^ 5 * (quadBarApCompl p).card -
        ((p : ℤ) ^ 6 - (p : ℤ) ^ 5) * (quadBarBpCompl p).card := by
  have hleA : (quadBarApCompl p).card ≤ p ^ 6 := by
    calc (quadBarApCompl p).card ≤ (Finset.univ : Finset (Fin 6 → ZMod p)).card :=
        Finset.card_le_univ _
      _ = p ^ 6 := by rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hleB : (quadBarBpCompl p).card ≤ (quadBarApCompl p).card :=
    Finset.card_le_card fun P hP ↦ mem_quadBarApCompl_iff.mpr (mem_quadBarBpCompl_iff.mp hP).1
  rw [card_quadBarAp_eq_sub, card_quadBarBp_eq_sub, Nat.cast_sub hleA, Nat.cast_sub hleB,
    Nat.cast_pow]
  ring

/-! ### 2. Upper bound `|Ā_p'| ≤ 2 p^5 - p^3` (`v5_Submitted.tex:1126-1149`) -/

/-- For every prime `p`, the mod-`p` resultant zero locus satisfies `|Ā_p'| ≤ 2 p^5 - p^3`
(`v5_Submitted.tex:1126-1149`). -/
theorem card_quadBarApCompl_le {p : ℕ} [NeZero p] (hp : p.Prime) :
    (quadBarApCompl p).card ≤ 2 * p ^ 5 - p ^ 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let C1 := (quadBarApCompl p).filter fun P ↦ P 5 ≠ 0
  let C2 := (quadBarApCompl p).filter fun P ↦ P 5 = 0 ∧ P 2 * P 4 ≠ 0
  let C3a := (quadBarApCompl p).filter fun P ↦ P 5 = 0 ∧ P 2 = 0
  let C3b := (quadBarApCompl p).filter fun P ↦ P 5 = 0 ∧ P 2 ≠ 0 ∧ P 4 = 0
  have hcover : quadBarApCompl p ⊆ C1 ∪ (C2 ∪ (C3a ∪ C3b)) := by
    intro P hP
    simp only [C1, C2, C3a, C3b, Finset.mem_union, Finset.mem_filter]
    by_cases hf : P 5 = 0
    · by_cases hc : P 2 = 0
      · exact Or.inr (Or.inr (Or.inl ⟨hP, hf, hc⟩))
      · by_cases he : P 4 = 0
        · exact Or.inr (Or.inr (Or.inr ⟨hP, hf, hc, he⟩))
        · exact Or.inr (Or.inl ⟨hP, hf, mul_ne_zero hc he⟩)
    · exact Or.inl ⟨hP, hf⟩
  have hnz_card : ((Finset.univ : Finset (ZMod p)).erase 0).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hC1 : C1.card ≤ 2 * (p ^ 4 * (p - 1)) := by
    let T1 : Finset (Fin 5 → ZMod p) := Finset.univ.filter fun u ↦ u 4 ≠ 0
    have hT1 : T1.card = p ^ 4 * (p - 1) := by
      let T10 : Finset (Fin 5 → ZMod p) := Finset.univ.filter fun u ↦ u 4 = 0
      have hsum : T10.card + T1.card = p ^ 5 := by
        have h := Finset.card_filter_add_card_filter_not
          (fun u : Fin 5 → ZMod p ↦ u 4 = 0) (s := Finset.univ)
        rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
        exact h
      have hT10 : T10.card = p ^ 4 := by
        have hp4 : (Finset.univ : Finset (Fin 4 → ZMod p)).card = p ^ 4 := by
          rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        rw [← hp4]
        refine Finset.card_bij (fun u _ (i : Fin 4) ↦ u i.castSucc) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro u₁ hu₁ u₂ hu₂ heq
          ext i
          by_cases hi : i.1 = 4
          · have hi4 : i = 4 := Fin.ext hi
            subst hi4
            rw [(Finset.mem_filter.mp hu₁).2, (Finset.mem_filter.mp hu₂).2]
          · let j : Fin 4 := ⟨i.1, by omega⟩
            have hij : j.castSucc = i := Fin.ext rfl
            rw [← hij]
            exact congr_fun heq j
        · intro v _
          refine ⟨Fin.snoc v 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.snoc_last _ _⟩, ?_⟩
          ext j
          exact Fin.snoc_castSucc _ _ _
      have hp5 : p ^ 5 = p ^ 4 * p := pow_succ p 4
      rw [Nat.mul_sub_left_distrib, mul_one, ← hp5]
      omega
    rw [← hT1, mul_comm]
    calc C1.card
        = ∑ u ∈ T1, (C1.filter fun P ↦ Fin.tail P = u).card := by
          refine Finset.card_eq_sum_card_fiberwise fun P hP ↦ ?_
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hP).2⟩
      _ ≤ ∑ _u ∈ T1, 2 := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have huf : u 4 ≠ 0 := (Finset.mem_filter.mp hu).2
          let q : (ZMod p)[X] :=
            Polynomial.C (u 0 ^ 2 * u 2 * u 4 - u 0 * u 1 * u 2 * u 3 + u 1 ^ 2 * u 2 ^ 2) +
              Polynomial.C (u 1 * u 3 ^ 2 - u 0 * u 3 * u 4 - 2 * u 1 * u 2 * u 4) * Polynomial.X +
              Polynomial.C (u 4 ^ 2) * Polynomial.X ^ 2
          have hq_deg : q.natDegree ≤ 2 := by
            dsimp only [q]
            compute_degree
          have hq_ne : q ≠ 0 := by
            intro h0
            have hc2 := congr_arg (fun r : (ZMod p)[X] ↦ r.coeff 2) h0
            simp only [q, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
              Polynomial.coeff_X, Polynomial.coeff_C, Polynomial.coeff_zero] at hc2
            norm_num at hc2
            exact huf hc2
          calc (C1.filter fun P ↦ Fin.tail P = u).card
              ≤ q.roots.toFinset.card := by
                refine Finset.card_le_card_of_injOn (fun P ↦ P 0) (fun P hP ↦ ?_) ?_
                · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP) with ⟨hC1, htail⟩
                  have hR0 := mem_quadBarApCompl_iff.mp (Finset.mem_filter.mp hC1).1
                  have h1 : P 1 = u 0 := congr_fun htail 0
                  have h2 : P 2 = u 1 := congr_fun htail 1
                  have h3 : P 3 = u 2 := congr_fun htail 2
                  have h4 : P 4 = u 3 := congr_fun htail 3
                  have h5 : P 5 = u 4 := congr_fun htail 4
                  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne,
                    Polynomial.IsRoot.def]
                  simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
                    Polynomial.eval_X, Polynomial.eval_C]
                  rw [aeval_quadResultant, h1, h2, h3, h4, h5] at hR0
                  linear_combination hR0
                · intro P₁ hP₁ P₂ hP₂ ha
                  change P₁ 0 = P₂ 0 at ha
                  have ht1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hP₁)).2
                  have ht2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hP₂)).2
                  rw [← Fin.cons_self_tail P₁, ← Fin.cons_self_tail P₂, ha, ht1, ht2]
            _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
            _ ≤ q.natDegree := Polynomial.card_roots' q
            _ ≤ 2 := hq_deg
      _ = T1.card * 2 := by simp
  have hC2 : C2.card ≤ p ^ 2 * (p - 1) ^ 2 := by
    let S2 := ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))) ×ˢ
      (((Finset.univ : Finset (ZMod p)).erase 0) ×ˢ ((Finset.univ : Finset (ZMod p)).erase 0))
    have hS2 : S2.card = p ^ 2 * (p - 1) ^ 2 := by
      simp only [S2, Finset.card_product, Finset.card_univ, ZMod.card, hnz_card]
      ring
    rw [← hS2]
    refine Finset.card_le_card_of_injOn (fun P ↦ ((P 1, P 3), (P 2, P 4))) (fun P hP ↦ ?_) ?_
    · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP) with ⟨_, _, hce⟩
      have hc : P 2 ≠ 0 := left_ne_zero_of_mul hce
      have he : P 4 ≠ 0 := right_ne_zero_of_mul hce
      simp [S2, hc, he]
    · intro P₁ hP₁ P₂ hP₂ heq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP₁) with ⟨hR1, hf1, hce1⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP₂) with ⟨hR2, hf2, _⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
      rw [mem_quadBarApCompl_iff, aeval_quadResultant, hf1] at hR1
      rw [mem_quadBarApCompl_iff, aeval_quadResultant, hf2, ← h1, ← h2, ← h3, ← h4] at hR2
      have hsub : (P₁ 0 - P₂ 0) * (P₁ 2 * P₁ 4 ^ 2) = 0 := by linear_combination hR1 - hR2
      have hce_sq : P₁ 2 * P₁ 4 ^ 2 ≠ 0 :=
        mul_ne_zero (left_ne_zero_of_mul hce1) (pow_ne_zero 2 (right_ne_zero_of_mul hce1))
      have h0 : P₁ 0 = P₂ 0 := sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hce_sq)
      exact fin6_ext h0 h1 h2 h3 h4 (hf1.trans hf2.symm)
  have hC3a : C3a.card ≤ p ^ 4 := by
    let S3a : Finset (ZMod p × ZMod p × ZMod p × ZMod p) := Finset.univ
    have hS3a : S3a.card = p ^ 4 := by
      simp only [S3a, Finset.card_univ, Fintype.card_prod, ZMod.card]
      ring
    rw [← hS3a]
    refine Finset.card_le_card_of_injOn (fun P ↦ (P 0, P 1, P 3, P 4))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro P₁ hP₁ P₂ hP₂ heq
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP₁) with ⟨_, hf1, hc1⟩
    rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP₂) with ⟨_, hf2, hc2⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨h0, h1, h3, h4⟩
    exact fin6_ext h0 h1 (hc1.trans hc2.symm) h3 h4 (hf1.trans hf2.symm)
  have hC3b : C3b.card ≤ p ^ 2 * (p - 1) := by
    let S3b := ((Finset.univ : Finset (ZMod p)) ×ˢ (Finset.univ : Finset (ZMod p))) ×ˢ
      ((Finset.univ : Finset (ZMod p)).erase 0)
    have hS3b : S3b.card = p ^ 2 * (p - 1) := by
      simp only [S3b, Finset.card_product, Finset.card_univ, ZMod.card, hnz_card]
      ring
    rw [← hS3b]
    refine Finset.card_le_card_of_injOn (fun P ↦ ((P 0, P 1), P 2)) (fun P hP ↦ ?_) ?_
    · rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP) with ⟨_, _, hc, _⟩
      simp [S3b, hc]
    · intro P₁ hP₁ P₂ hP₂ heq
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP₁) with ⟨hR1, hf1, hc1, he1⟩
      rcases Finset.mem_filter.mp (Finset.mem_coe.mp hP₂) with ⟨hR2, hf2, hc2, he2⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨h0, h1⟩, h2⟩
      have hd1 : P₁ 3 = 0 := by
        rw [mem_quadBarApCompl_iff, aeval_quadResultant, hf1, he1] at hR1
        have hsq : P₁ 2 ^ 2 * P₁ 3 ^ 2 = 0 := by linear_combination hR1
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hc1))
      have hd2 : P₂ 3 = 0 := by
        rw [mem_quadBarApCompl_iff, aeval_quadResultant, hf2, he2] at hR2
        have hsq : P₂ 2 ^ 2 * P₂ 3 ^ 2 = 0 := by linear_combination hR2
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (pow_ne_zero 2 hc2))
      exact fin6_ext h0 h1 h2 (hd1.trans hd2.symm) (he1.trans he2.symm) (hf1.trans hf2.symm)
  have hunion : (quadBarApCompl p).card ≤ C1.card + C2.card + C3a.card + C3b.card := by
    calc (quadBarApCompl p).card
        ≤ (C1 ∪ (C2 ∪ (C3a ∪ C3b))).card := Finset.card_le_card hcover
      _ ≤ C1.card + (C2 ∪ (C3a ∪ C3b)).card := Finset.card_union_le _ _
      _ ≤ C1.card + (C2.card + (C3a ∪ C3b).card) := by gcongr; exact Finset.card_union_le _ _
      _ ≤ C1.card + (C2.card + (C3a.card + C3b.card)) := by gcongr; exact Finset.card_union_le _ _
      _ = C1.card + C2.card + C3a.card + C3b.card := by omega
  have hsum_eq : 2 * (p ^ 4 * (p - 1)) + p ^ 2 * (p - 1) ^ 2 + p ^ 4 + p ^ 2 * (p - 1) =
      2 * p ^ 5 - p ^ 3 := by
    have hp1 : 1 ≤ p := hp.one_le
    have hp35 : p ^ 3 ≤ 2 * p ^ 5 := by
      calc p ^ 3 = p ^ 3 * 1 := (mul_one _).symm
        _ ≤ p ^ 3 * (2 * p ^ 2) := Nat.mul_le_mul_left _ (by nlinarith)
        _ = 2 * p ^ 5 := by ring
    zify [hp1, hp35]
    ring
  omega

/-! ### 3. Singular resultant locus `C̄_p`, `D̄_p`, and `|B̄_p'| < p^4 + 3 p^3` -/

/-- Determinantal minor locus
`C̄_p = {(a,b,c,d,e,f) ∈ (ℤ/pℤ)^6 : ce - bf = cd - af = bd - ae = 0}`
(`v5_Submitted.tex:1161`). -/
noncomputable def quadBarCp (p : ℕ) [NeZero p] : Finset (Fin 6 → ZMod p) :=
  Finset.univ.filter fun P ↦
    P 2 * P 4 - P 1 * P 5 = 0 ∧ P 2 * P 3 - P 0 * P 5 = 0 ∧ P 1 * P 3 - P 0 * P 4 = 0

theorem quadBarCp_def (p : ℕ) [NeZero p] :
    quadBarCp p = Finset.univ.filter fun P ↦
      P 2 * P 4 - P 1 * P 5 = 0 ∧ P 2 * P 3 - P 0 * P 5 = 0 ∧ P 1 * P 3 - P 0 * P 4 = 0 :=
  rfl

@[simp, grind =]
theorem mem_quadBarCp_iff {p : ℕ} [NeZero p] {P : Fin 6 → ZMod p} :
    P ∈ quadBarCp p ↔
      P 2 * P 4 - P 1 * P 5 = 0 ∧ P 2 * P 3 - P 0 * P 5 = 0 ∧ P 1 * P 3 - P 0 * P 4 = 0 := by
  simp [quadBarCp]

/-- Double-discriminant locus
`D̄_p = {(a,b,c,d,e,f) ∈ (ℤ/pℤ)^6 : e² - 4df = 2dc - be + 2af = b² - 4ac = 0}`
(`v5_Submitted.tex:1162`). -/
noncomputable def quadBarDp (p : ℕ) [NeZero p] : Finset (Fin 6 → ZMod p) :=
  Finset.univ.filter fun P ↦
    P 4 ^ 2 - 4 * P 3 * P 5 = 0 ∧
      2 * P 3 * P 2 - P 1 * P 4 + 2 * P 0 * P 5 = 0 ∧
      P 1 ^ 2 - 4 * P 0 * P 2 = 0

theorem quadBarDp_def (p : ℕ) [NeZero p] :
    quadBarDp p = Finset.univ.filter fun P ↦
      P 4 ^ 2 - 4 * P 3 * P 5 = 0 ∧
        2 * P 3 * P 2 - P 1 * P 4 + 2 * P 0 * P 5 = 0 ∧
        P 1 ^ 2 - 4 * P 0 * P 2 = 0 :=
  rfl

@[simp, grind =]
theorem mem_quadBarDp_iff {p : ℕ} [NeZero p] {P : Fin 6 → ZMod p} :
    P ∈ quadBarDp p ↔
      P 4 ^ 2 - 4 * P 3 * P 5 = 0 ∧
        2 * P 3 * P 2 - P 1 * P 4 + 2 * P 0 * P 5 = 0 ∧
        P 1 ^ 2 - 4 * P 0 * P 2 = 0 := by
  simp [quadBarDp]

/-- Polynomial identity `R = (cd - af)² - (ce - bf)(bd - ae)` in `ℤ[a, b, c, d, e, f]`. -/
theorem quadResultant_eq_minors :
    quadResultant =
      (MvPolynomial.X 2 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 5) ^ 2 -
        (MvPolynomial.X 2 * MvPolynomial.X 4 - MvPolynomial.X 1 * MvPolynomial.X 5) *
          (MvPolynomial.X 1 * MvPolynomial.X 3 - MvPolynomial.X 0 * MvPolynomial.X 4) := by
  rw [quadResultant_def]
  ring

/-- Polynomial identity `4 R = (2dc - be + 2af)² - (e² - 4df)(b² - 4ac)` in
`ℤ[a, b, c, d, e, f]`. -/
theorem four_mul_quadResultant_eq_disc :
    4 * quadResultant =
      (2 * MvPolynomial.X 3 * MvPolynomial.X 2 - MvPolynomial.X 1 * MvPolynomial.X 4 +
          2 * MvPolynomial.X 0 * MvPolynomial.X 5) ^ 2 -
        (MvPolynomial.X 4 ^ 2 - 4 * MvPolynomial.X 3 * MvPolynomial.X 5) *
          (MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 0 * MvPolynomial.X 2) := by
  rw [quadResultant_def]
  ring

private lemma aeval_pderiv_quadResultant {A : Type*} [CommRing A] (v : Fin 6 → A) :
    MvPolynomial.aeval v (MvPolynomial.pderiv 0 quadResultant) =
        2 * v 0 * v 5 ^ 2 - v 1 * v 4 * v 5 - 2 * v 2 * v 3 * v 5 + v 2 * v 4 ^ 2 ∧
      MvPolynomial.aeval v (MvPolynomial.pderiv 1 quadResultant) =
        -(v 0 * v 4 * v 5) + 2 * v 1 * v 3 * v 5 - v 2 * v 3 * v 4 ∧
      MvPolynomial.aeval v (MvPolynomial.pderiv 2 quadResultant) =
        -(2 * v 0 * v 3 * v 5) + v 0 * v 4 ^ 2 - v 1 * v 3 * v 4 + 2 * v 2 * v 3 ^ 2 ∧
      MvPolynomial.aeval v (MvPolynomial.pderiv 3 quadResultant) =
        -(2 * v 0 * v 2 * v 5) + v 1 ^ 2 * v 5 - v 1 * v 2 * v 4 + 2 * v 2 ^ 2 * v 3 ∧
      MvPolynomial.aeval v (MvPolynomial.pderiv 4 quadResultant) =
        -(v 0 * v 1 * v 5) + 2 * v 0 * v 2 * v 4 - v 1 * v 2 * v 3 ∧
      MvPolynomial.aeval v (MvPolynomial.pderiv 5 quadResultant) =
        2 * v 0 ^ 2 * v 5 - v 0 * v 1 * v 4 - 2 * v 0 * v 2 * v 3 + v 1 ^ 2 * v 3 := by
  have hq : quadResultant =
      MvPolynomial.X 0 ^ 2 * MvPolynomial.X 5 ^ 2 -
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 4 * MvPolynomial.X 5 -
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 5 -
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 5 +
        MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 4 ^ 2 +
        MvPolynomial.X 1 ^ 2 * MvPolynomial.X 3 * MvPolynomial.X 5 -
        MvPolynomial.X 1 * MvPolynomial.X 2 * MvPolynomial.X 3 * MvPolynomial.X 4 +
        MvPolynomial.X 2 ^ 2 * MvPolynomial.X 3 ^ 2 := by
    rw [quadResultant_def]
    ring
  rw [hq]
  simp only [map_add, map_sub, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
    MvPolynomial.pderiv_X, Pi.single_apply]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, map_add, map_mul, map_pow, map_ofNat,
    map_one, map_zero, MvPolynomial.aeval_X, Nat.cast_ofNat]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- Exact equality `B̄_p' = C̄_p` of the singular resultant locus for every prime `p`. -/
theorem quadBarBpCompl_eq_quadBarCp {p : ℕ} [NeZero p] (hp : p.Prime) :
    quadBarBpCompl p = quadBarCp p := by
  let _ : Fact p.Prime := ⟨hp⟩
  ext P
  rw [mem_quadBarBpCompl_iff, mem_quadBarCp_iff]
  obtain ⟨hd0, hd1, hd2, hd3, hd4, hd5⟩ := aeval_pderiv_quadResultant P
  constructor
  · rintro ⟨hR, hgrad⟩
    have h0 := hgrad 0; rw [hd0] at h0
    have h2 := hgrad 2; rw [hd2] at h2
    have h3 := hgrad 3; rw [hd3] at h3
    have h5 := hgrad 5; rw [hd5] at h5
    rw [aeval_quadResultant] at hR
    have hg1 : (P 2 * P 4 - P 1 * P 5) ^ 2 = 0 := by linear_combination P 2 * h0 + P 5 * h3
    have hg2 : (P 2 * P 3 - P 0 * P 5) ^ 2 = 0 := by
      linear_combination -hR + P 0 * h0 + P 3 * h3
    have hg3 : (P 1 * P 3 - P 0 * P 4) ^ 2 = 0 := by linear_combination P 0 * h2 + P 3 * h5
    exact ⟨sq_eq_zero_iff.mp hg1, sq_eq_zero_iff.mp hg2, sq_eq_zero_iff.mp hg3⟩
  · rintro ⟨hg1, hg2, hg3⟩
    refine ⟨?_, fin6_forall ?_ ?_ ?_ ?_ ?_ ?_⟩
    · rw [quadResultant_eq_minors]
      simp only [map_sub, map_pow, map_mul, MvPolynomial.aeval_X, hg1, hg2, hg3]
      ring
    · rw [hd0]; linear_combination -2 * P 5 * hg2 + P 4 * hg1
    · rw [hd1]; linear_combination P 5 * hg3 - P 3 * hg1
    · rw [hd2]; linear_combination 2 * P 3 * hg2 - P 4 * hg3
    · rw [hd3]; linear_combination 2 * P 2 * hg2 - P 1 * hg1
    · rw [hd4]; linear_combination P 0 * hg1 - P 2 * hg3
    · rw [hd5]; linear_combination -2 * P 0 * hg2 + P 1 * hg3

/-- Unconditional projective mod-`p^2` counting equality for `quadResultant` at every prime `p`
(`v5_Submitted.tex:1052, 1080`). -/
theorem natCard_quadBarSpProj_mul_eq {p : ℕ} [NeZero p] (hp : p.Prime) :
    Nat.card (quadBarSpProj p) * (p * (p - 1)) =
      p ^ 6 * (quadBarAp p).card + (p ^ 6 - p ^ 5) * (quadBarBp p).card := by
  refine natCard_barSpProj_mul_eq hp (by decide : 2 ≤ 4) isHomogeneous_quadResultant ?_
  intro P hR0 hgrad
  have hPC : P ∈ quadBarCp p := by
    rw [← quadBarBpCompl_eq_quadBarCp hp, mem_quadBarBpCompl_iff]
    exact ⟨hR0, hgrad⟩
  rcases mem_quadBarCp_iff.mp hPC with ⟨hg1, hg2, hg3⟩
  let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let Q : Fin 6 → ZMod (p ^ 2) := fun j ↦ ((P j).val : ZMod (p ^ 2))
  let π := ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
  have hπQ : ∀ j, π (Q j) = P j := fun j ↦ by
    dsimp only [π, Q]
    rw [map_natCast, ZMod.natCast_zmod_val]
  have hdvd_p : ∀ u : ZMod (p ^ 2), π u = 0 → ∃ k : ZMod (p ^ 2), u = (p : ZMod (p ^ 2)) * k := by
    intro u hu
    have hmod : (u.val : ZMod p) = 0 := by
      conv_lhs at hu => rw [← ZMod.natCast_zmod_val u]
      simpa [π] using hu
    rcases (ZMod.natCast_eq_zero_iff u.val p).mp hmod with ⟨k, hk⟩
    refine ⟨(k : ZMod (p ^ 2)), ?_⟩
    conv_lhs => rw [← ZMod.natCast_zmod_val u, hk, Nat.cast_mul]
  obtain ⟨k1, hk1⟩ := hdvd_p (Q 2 * Q 4 - Q 1 * Q 5) (by simp [map_sub, map_mul, hπQ, hg1])
  obtain ⟨k2, hk2⟩ := hdvd_p (Q 2 * Q 3 - Q 0 * Q 5) (by simp [map_sub, map_mul, hπQ, hg2])
  obtain ⟨k3, hk3⟩ := hdvd_p (Q 1 * Q 3 - Q 0 * Q 4) (by simp [map_sub, map_mul, hπQ, hg3])
  change MvPolynomial.aeval Q quadResultant = 0
  rw [quadResultant_eq_minors]
  simp only [map_sub, map_pow, map_mul, MvPolynomial.aeval_X, hk1, hk2, hk3]
  have hp2 : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
  calc ((p : ZMod (p ^ 2)) * k2) ^ 2 - ((p : ZMod (p ^ 2)) * k1) * ((p : ZMod (p ^ 2)) * k3)
      = ((p ^ 2 : ℕ) : ZMod (p ^ 2)) * (k2 ^ 2 - k1 * k3) := by push_cast; ring
    _ = 0 := by rw [hp2, zero_mul]

/-- Exact division form of `natCard_quadBarSpProj_mul_eq` (`v5_Submitted.tex:1052, 1080`). -/
theorem natCard_quadBarSpProj_eq_div {p : ℕ} [NeZero p] (hp : p.Prime) :
    Nat.card (quadBarSpProj p) =
      (p ^ 6 * (quadBarAp p).card + (p ^ 6 - p ^ 5) * (quadBarBp p).card) / (p * (p - 1)) := by
  have hpos : 0 < p * (p - 1) := Nat.mul_pos hp.pos (Nat.sub_pos_of_lt hp.one_lt)
  rw [← natCard_quadBarSpProj_mul_eq hp, Nat.mul_div_cancel _ hpos]

/-- For every odd prime `p > 2`, `D̄_p ⊆ C̄_p`, so `B̄_p' = C̄_p ∪ D̄_p`
(`v5_Submitted.tex:1160`). -/
theorem quadBarDp_subset_quadBarCp {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p) :
    quadBarDp p ⊆ quadBarCp p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hdvd
    omega
  intro P hP
  rcases mem_quadBarDp_iff.mp hP with ⟨hd1, hd2, hd3⟩
  rw [mem_quadBarCp_iff]
  have hg1_sq : (P 2 * P 4 - P 1 * P 5) ^ 2 = 0 := by
    linear_combination P 2 ^ 2 * hd1 + 2 * P 2 * P 5 * hd2 + P 5 ^ 2 * hd3
  have hg3_sq : (P 1 * P 3 - P 0 * P 4) ^ 2 = 0 := by
    linear_combination P 0 ^ 2 * hd1 + 2 * P 0 * P 3 * hd2 + P 3 ^ 2 * hd3
  have h4g2_sq : (2 : ZMod p) ^ 2 * (P 2 * P 3 - P 0 * P 5) ^ 2 = 0 := by
    linear_combination P 1 ^ 2 * hd1 + (2 * P 3 * P 2 + P 1 * P 4 + 2 * P 0 * P 5) * hd2 +
      4 * P 3 * P 5 * hd3
  have hg2_sq : (P 2 * P 3 - P 0 * P 5) ^ 2 = 0 :=
    (mul_eq_zero.mp h4g2_sq).resolve_left (pow_ne_zero 2 h2ne)
  exact ⟨sq_eq_zero_iff.mp hg1_sq, sq_eq_zero_iff.mp hg2_sq, sq_eq_zero_iff.mp hg3_sq⟩

/-- Union identity `B̄_p' = C̄_p ∪ D̄_p` for odd primes `p > 2` (`v5_Submitted.tex:1160`). -/
theorem quadBarBpCompl_eq_union {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : 2 < p) :
    quadBarBpCompl p = quadBarCp p ∪ quadBarDp p := by
  rw [quadBarBpCompl_eq_quadBarCp hp, Finset.union_eq_left.mpr (quadBarDp_subset_quadBarCp hp hp2)]

/-- Exact cardinality `|C̄_p| = p^3 + p (p^3 - 1)` for every prime `p` (`v5_Submitted.tex:1166`). -/
theorem card_quadBarCp {p : ℕ} [NeZero p] (hp : p.Prime) :
    (quadBarCp p).card = p ^ 3 + p * (p ^ 3 - 1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let C0 := (quadBarCp p).filter fun P ↦ P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0
  let Cnz := (quadBarCp p).filter fun P ↦ ¬ (P 0 = 0 ∧ P 1 = 0 ∧ P 2 = 0)
  have hsplit : (quadBarCp p).card = C0.card + Cnz.card :=
    (Finset.card_filter_add_card_filter_not _).symm
  have hC0 : C0.card = p ^ 3 := by
    have hp3 : Fintype.card (ZMod p × ZMod p × ZMod p) = p ^ 3 := by
      simp only [Fintype.card_prod, ZMod.card]; ring
    rw [← hp3, ← Finset.card_univ]
    refine Finset.card_bij (fun P _ ↦ (P 3, P 4, P 5)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro P₁ hP₁ P₂ hP₂ heq
      rcases (Finset.mem_filter.mp hP₁).2 with ⟨ha1, hb1, hc1⟩
      rcases (Finset.mem_filter.mp hP₂).2 with ⟨ha2, hb2, hc2⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨hd, he, hf⟩
      exact fin6_ext (ha1.trans ha2.symm) (hb1.trans hb2.symm) (hc1.trans hc2.symm) hd he hf
    · rintro ⟨d, e, f⟩ _
      refine ⟨![0, 0, 0, d, e, f], ?_, by simp⟩
      simp [C0, mem_quadBarCp_iff]
  let Vnz : Finset (ZMod p × ZMod p × ZMod p) := Finset.univ.erase (0, 0, 0)
  have hVnz : Vnz.card = p ^ 3 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, ZMod.card]
    congr 1
    ring
  have hCnz : Cnz.card = p * (p ^ 3 - 1) := by
    have hprod_card : (Vnz ×ˢ (Finset.univ : Finset (ZMod p))).card = p * (p ^ 3 - 1) := by
      rw [Finset.card_product, hVnz, Finset.card_univ, ZMod.card, mul_comm]
    rw [← hprod_card]
    refine (Finset.card_bij
      (fun u _ ↦ ![u.1.1, u.1.2.1, u.1.2.2, u.2 * u.1.1, u.2 * u.1.2.1, u.2 * u.1.2.2])
      ?_ ?_ ?_).symm
    · rintro ⟨⟨a, b, c⟩, t⟩ hu
      have hne : (a, b, c) ≠ (0, 0, 0) := (Finset.mem_erase.mp (Finset.mem_product.mp hu).1).1
      refine Finset.mem_filter.mpr ⟨mem_quadBarCp_iff.mpr ?_, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨by ring, by ring, by ring⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rintro ⟨rfl, rfl, rfl⟩
        exact hne rfl
    · rintro ⟨⟨a₁, b₁, c₁⟩, t₁⟩ hu₁ ⟨⟨a₂, b₂, c₂⟩, t₂⟩ _ heq
      have hne : (a₁, b₁, c₁) ≠ (0, 0, 0) :=
        (Finset.mem_erase.mp (Finset.mem_product.mp hu₁).1).1
      have ha : a₁ = a₂ := congr_fun heq 0
      have hb : b₁ = b₂ := congr_fun heq 1
      have hc : c₁ = c₂ := congr_fun heq 2
      have hd : t₁ * a₁ = t₂ * a₂ := congr_fun heq 3
      have he : t₁ * b₁ = t₂ * b₂ := congr_fun heq 4
      have hf : t₁ * c₁ = t₂ * c₂ := congr_fun heq 5
      subst ha hb hc
      have ht : t₁ = t₂ := by
        by_cases ha0 : a₁ ≠ 0
        · exact mul_right_cancel₀ ha0 hd
        · by_cases hb0 : b₁ ≠ 0
          · exact mul_right_cancel₀ hb0 he
          · have hc0 : c₁ ≠ 0 := fun hc0 ↦ hne (by simp [not_not.mp ha0, not_not.mp hb0, hc0])
            exact mul_right_cancel₀ hc0 hf
      subst ht
      rfl
    · intro P hP
      rcases Finset.mem_filter.mp hP with ⟨hCp, hnz⟩
      rcases mem_quadBarCp_iff.mp hCp with ⟨hg1, hg2, hg3⟩
      have hv_mem : (P 0, P 1, P 2) ∈ Vnz := by
        refine Finset.mem_erase.mpr ⟨fun h0 ↦ hnz ?_, Finset.mem_univ _⟩
        simp only [Prod.mk.injEq] at h0
        exact h0
      by_cases ha0 : P 0 ≠ 0
      · refine ⟨((P 0, P 1, P 2), P 3 / P 0), Finset.mem_product.mpr ⟨hv_mem, Finset.mem_univ _⟩,
          ?_⟩
        have hd : P 3 / P 0 * P 0 = P 3 := div_mul_cancel₀ _ ha0
        have he : P 3 / P 0 * P 1 = P 4 := by
          rw [div_mul_eq_mul_div, div_eq_iff ha0]
          linear_combination hg3
        have hf : P 3 / P 0 * P 2 = P 5 := by
          rw [div_mul_eq_mul_div, div_eq_iff ha0]
          linear_combination hg2
        exact fin6_ext rfl rfl rfl hd he hf
      · rw [not_not] at ha0
        by_cases hb0 : P 1 ≠ 0
        · refine ⟨((P 0, P 1, P 2), P 4 / P 1),
            Finset.mem_product.mpr ⟨hv_mem, Finset.mem_univ _⟩, ?_⟩
          have hd : P 4 / P 1 * P 0 = P 3 := by
            rw [ha0, mul_zero, eq_comm]
            rw [ha0, zero_mul, sub_zero] at hg3
            exact (mul_eq_zero.mp hg3).resolve_left hb0
          have he : P 4 / P 1 * P 1 = P 4 := div_mul_cancel₀ _ hb0
          have hf : P 4 / P 1 * P 2 = P 5 := by
            rw [div_mul_eq_mul_div, div_eq_iff hb0]
            linear_combination hg1
          exact fin6_ext rfl rfl rfl hd he hf
        · rw [not_not] at hb0
          have hc0 : P 2 ≠ 0 := fun hc0 ↦ hnz ⟨ha0, hb0, hc0⟩
          refine ⟨((P 0, P 1, P 2), P 5 / P 2),
            Finset.mem_product.mpr ⟨hv_mem, Finset.mem_univ _⟩, ?_⟩
          have hd : P 5 / P 2 * P 0 = P 3 := by
            rw [ha0, mul_zero, eq_comm]
            rw [ha0, zero_mul, sub_zero] at hg2
            exact (mul_eq_zero.mp hg2).resolve_left hc0
          have he : P 5 / P 2 * P 1 = P 4 := by
            rw [hb0, mul_zero, eq_comm]
            rw [hb0, zero_mul, sub_zero] at hg1
            exact (mul_eq_zero.mp hg1).resolve_left hc0
          have hf : P 5 / P 2 * P 2 = P 5 := div_mul_cancel₀ _ hc0
          exact fin6_ext rfl rfl rfl hd he hf
  rw [hsplit, hC0, hCnz]

/-- For `p > 3` and `(a, b, c, d, e, f) ∈ D̄_p \ C̄_p`, the product `abcdef` is nonzero
(`v5_Submitted.tex:1170-1174`). -/
theorem prod_coords_ne_zero_of_mem_quadBarDp_sdiff_quadBarCp {p : ℕ} [NeZero p] (hp : p.Prime)
    (hp3 : 3 < p) {P : Fin 6 → ZMod p} (hP : P ∈ quadBarDp p \ quadBarCp p) :
    P 0 * P 1 * P 2 * P 3 * P 4 * P 5 ≠ 0 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    omega
  have h4ne : (4 : ZMod p) ≠ 0 := by
    rw [show (4 : ZMod p) = 2 * 2 by ring]
    exact mul_ne_zero h2ne h2ne
  rcases Finset.mem_sdiff.mp hP with ⟨hDp, hnCp⟩
  rcases mem_quadBarDp_iff.mp hDp with ⟨hd1, hd2, hd3⟩
  have ha : P 0 ≠ 0 := by
    intro ha0
    have hb0 : P 1 = 0 := sq_eq_zero_iff.mp (by linear_combination hd3 + 4 * P 2 * ha0)
    have hc_ne : P 2 ≠ 0 := fun hc0 ↦ hnCp (mem_quadBarCp_iff.mpr (by simp [ha0, hb0, hc0]))
    have hdc0 : (2 : ZMod p) * (P 3 * P 2) = 0 := by
      linear_combination hd2 + P 4 * hb0 - 2 * P 5 * ha0
    have hd0 : P 3 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hdc0).resolve_left h2ne)).resolve_right hc_ne
    have he0 : P 4 = 0 := sq_eq_zero_iff.mp (by linear_combination hd1 + 4 * P 5 * hd0)
    exact hnCp (mem_quadBarCp_iff.mpr (by simp [ha0, hb0, hd0, he0]))
  have hc : P 2 ≠ 0 := by
    intro hc0
    have hb0 : P 1 = 0 := sq_eq_zero_iff.mp (by linear_combination hd3 + 4 * P 0 * hc0)
    have hf0 : P 5 = 0 := by
      have h2af : (2 : ZMod p) * (P 0 * P 5) = 0 := by
        linear_combination hd2 - 2 * P 3 * hc0 + P 4 * hb0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2af).resolve_left h2ne)).resolve_left ha
    have he0 : P 4 = 0 := sq_eq_zero_iff.mp (by linear_combination hd1 + 4 * P 3 * hf0)
    exact hnCp (mem_quadBarCp_iff.mpr (by simp [hc0, hb0, hf0, he0]))
  have hd : P 3 ≠ 0 := by
    intro hd0
    have he0 : P 4 = 0 := sq_eq_zero_iff.mp (by linear_combination hd1 + 4 * P 5 * hd0)
    have hf_ne : P 5 ≠ 0 := fun hf0 ↦ hnCp (mem_quadBarCp_iff.mpr (by simp [hd0, he0, hf0]))
    have ha0 : P 0 = 0 := by
      have h2af : (2 : ZMod p) * (P 0 * P 5) = 0 := by
        linear_combination hd2 - 2 * P 2 * hd0 + P 1 * he0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2af).resolve_left h2ne)).resolve_right hf_ne
    exact ha ha0
  have hf : P 5 ≠ 0 := by
    intro hf0
    have he0 : P 4 = 0 := sq_eq_zero_iff.mp (by linear_combination hd1 + 4 * P 3 * hf0)
    have hc0 : P 2 = 0 := by
      have h2dc : (2 : ZMod p) * (P 3 * P 2) = 0 := by
        linear_combination hd2 + P 1 * he0 - 2 * P 0 * hf0
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h2dc).resolve_left h2ne)).resolve_left hd
    exact hc hc0
  have hb : P 1 ≠ 0 := by
    intro hb0
    have h4ac : (4 : ZMod p) * (P 0 * P 2) = 0 := by linear_combination -hd3 + P 1 * hb0
    exact mul_ne_zero h4ne (mul_ne_zero ha hc) h4ac
  have he : P 4 ≠ 0 := by
    intro he0
    have h4df : (4 : ZMod p) * (P 3 * P 5) = 0 := by linear_combination -hd1 + P 4 * he0
    exact mul_ne_zero h4ne (mul_ne_zero hd hf) h4df
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hc) hd) he) hf

/-- Upper bound `|D̄_p \ C̄_p| ≤ 2 (p - 1)^3` for `p > 3` (`v5_Submitted.tex:1181`). -/
theorem card_quadBarDp_sdiff_quadBarCp_le {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p) :
    (quadBarDp p \ quadBarCp p).card ≤ 2 * (p - 1) ^ 3 := by
  have hempty : quadBarDp p \ quadBarCp p = ∅ :=
    Finset.sdiff_eq_empty_iff_subset.mpr (quadBarDp_subset_quadBarCp hp (by omega))
  simp [hempty]

/-- For `p > 3`, the singular resultant locus satisfies `|B̄_p'| < p^4 + 3 p^3`
(`v5_Submitted.tex:1151-1186`). -/
theorem card_quadBarBpCompl_lt {p : ℕ} [NeZero p] (hp : p.Prime) (hp3 : 3 < p) :
    (quadBarBpCompl p).card < p ^ 4 + 3 * p ^ 3 := by
  rw [quadBarBpCompl_eq_union hp (by omega), ← Finset.union_sdiff_self_eq_union]
  have hle : (quadBarCp p ∪ (quadBarDp p \ quadBarCp p)).card ≤
      (quadBarCp p).card + (quadBarDp p \ quadBarCp p).card := Finset.card_union_le _ _
  have hCp := card_quadBarCp hp
  have hDp := card_quadBarDp_sdiff_quadBarCp_le hp hp3
  have hp1_le : (p - 1) ^ 3 ≤ p ^ 3 - 1 := by
    have hlt : (p - 1) ^ 3 < p ^ 3 := Nat.pow_lt_pow_left (by omega) (by decide)
    omega
  have hp3_pos : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p hp.pos
  have hmul : p * (p ^ 3 - 1) = p ^ 4 - p := by
    rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ']
  omega

end Papers.arxiv_2408_15648
