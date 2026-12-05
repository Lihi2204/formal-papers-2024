module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04023.Defs
public import Papers.arxiv_2406_04023.HarmonicCriteria
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Hyperoctahedral Orbit Sums

Formalizes the exact orbit sums over generalized regular hyperoctahedra $\mathcal{I}_k^n$ and
scaled unions $\mathcal{X}(J)$ in Section 3 of Béla Bajnok, *Orbits of the hyperoctahedral group
as Euclidean designs* (`arXiv:2406.04023v1`, lines 644–772):

1. **Auxiliary rational functions and orbit-weight coefficients**:
   `polyP`, `polyQ`, and `orbitCoeffU`.
2. **Exact orbit sums over generalized regular hyperoctahedra $\mathcal{I}_k^n$**:
   `sum_genHyperoctahedron_polyF42`, `sum_genHyperoctahedron_polyF42_choose`,
   `sum_genHyperoctahedron_polyF63`, `sum_genHyperoctahedron_polyF63_choose`,
   `sum_genHyperoctahedron_polyF82`, `sum_genHyperoctahedron_polyF82_pos`, and
   `sum_genHyperoctahedron_polyF82_tex_counterexample`.
3. **Weighted sums over $\mathcal{X}(J)$**:
   `sum_hyperoctUnion_orbitWeight_hom`, `sum_hyperoctUnion_polyF42`,
   `sum_hyperoctUnion_polyF63`, `sum_hyperoctUnion_polyF82`, and
   `isEuclideanDesign_iff_harmonic_moment` (wired to `prop_FH`).

## Main declarations

* `Papers.«arxiv-2406.04023».polyP`, `Papers.«arxiv-2406.04023».polyQ`,
  `Papers.«arxiv-2406.04023».orbitCoeffU`
* `Papers.«arxiv-2406.04023».sum_genHyperoctahedron_polyF42`,
  `Papers.«arxiv-2406.04023».sum_genHyperoctahedron_polyF63`,
  `Papers.«arxiv-2406.04023».sum_genHyperoctahedron_polyF82`,
  `Papers.«arxiv-2406.04023».sum_genHyperoctahedron_polyF82_pos`,
  `Papers.«arxiv-2406.04023».sum_genHyperoctahedron_polyF82_tex_counterexample`
* `Papers.«arxiv-2406.04023».sum_hyperoctUnion_polyF42`,
  `Papers.«arxiv-2406.04023».sum_hyperoctUnion_polyF63`,
  `Papers.«arxiv-2406.04023».sum_hyperoctUnion_polyF82`

## Source correspondence

* `main.tex`:
  * Section 3 (lines 644–647, proof of Proposition `\ref{BBBB}` (2)):
    `sum_genHyperoctahedron_polyF82`, `sum_genHyperoctahedron_polyF82_pos`,
    `sum_genHyperoctahedron_polyF82_tex_counterexample`, `sum_hyperoctUnion_polyF82`.
  * Section 3 (lines 667, 748–772, Lemma `\ref{LEM}` & Proposition `\ref{HHA}`):
    `polyP`, `polyQ`, `orbitCoeffU`, `sum_genHyperoctahedron_polyF42`,
    `sum_genHyperoctahedron_polyF63`, `sum_hyperoctUnion_polyF42`, `sum_hyperoctUnion_polyF63`.

## Formalization notes

* In `main.tex` (Section 3, line 646, proof of Proposition
  `\ref{BBBB}`), the displayed binomial expansion of $\sum_{x \in \mathcal{I}_k^n} f_{8,2}(x)$
  writes $2^k [2 \binom{n-1}{k-1} - 28 \cdot 2 \binom{n-2}{k-2} + 70 \cdot 2 \binom{n-2}{k-2}]$;
  counting all four sign pairs $(x_{i_1}, x_{i_2}) \in \{\pm 1\}^2$ gives
  $2^k (2 \binom{n-1}{k-1} + 14 \binom{n-2}{k-2})$ for $2 \le k \le n$ (and
  $2^k \cdot 2 \binom{n-1}{k-1}$ for $k = 1$; see `sum_genHyperoctahedron_polyF82` and
  `sum_genHyperoctahedron_polyF82_tex_counterexample`). Both expressions are strictly positive for
  all $1 \le k \le n$, leaving Proposition `\ref{BBBB}` unaffected.
-/

@[expose] public section

open Finset MvPolynomial TauCeti
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2406_04023

/-! ### 1. Exact Orbit Sums over Generalized Regular Hyperoctahedra -/

/-- The auxiliary rational function $p_k(n) = k \left(1 - 3 \frac{k - 1}{n - 1}\right)$ governing
degree-$4$ harmonic orbit sums. -/
noncomputable def polyP (n k : ℕ) : ℝ :=
  (k : ℝ) * (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1))

/-- Definitional unfolding of `polyP`. -/
theorem polyP_def (n k : ℕ) :
    polyP n k = (k : ℝ) * (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1)) := rfl

/-- The auxiliary rational function
$q_k(n) = 3 \left(1 - 15 \frac{k - 1}{n - 1} + 30 \frac{(k - 1)(k - 2)}{(n - 1)(n - 2)}\right)$
governing degree-$6$ harmonic orbit sums. -/
noncomputable def polyQ (n k : ℕ) : ℝ :=
  3 * (1 - 15 * ((k : ℝ) - 1) / ((n : ℝ) - 1) +
    30 * (((k : ℝ) - 1) * ((k : ℝ) - 2)) / (((n : ℝ) - 1) * ((n : ℝ) - 2)))

/-- Definitional unfolding of `polyQ`. -/
theorem polyQ_def (n k : ℕ) :
    polyQ n k =
      3 * (1 - 15 * ((k : ℝ) - 1) / ((n : ℝ) - 1) +
        30 * (((k : ℝ) - 1) * ((k : ℝ) - 2)) / (((n : ℝ) - 1) * ((n : ℝ) - 2))) := rfl

private lemma genHyperoctahedron_eq (n k : ℕ) :
    genHyperoctahedron n k =
      ((Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)).filter fun v ↦
        (Finset.univ.filter fun i ↦ v i ≠ 0).card = k).image
        (fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (v i : ℝ))) := rfl

private lemma polyF42_eq :
    polyF42 = X 0 ^ 4 - 6 * X 0 ^ 2 * X 1 ^ 2 + X 1 ^ 4 := rfl

private lemma polyF63_eq :
    polyF63 =
      2 * (X 0 ^ 6 + X 1 ^ 6 + X 2 ^ 6) -
        15 * (X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 + X 0 ^ 4 * X 2 ^ 2 +
              X 0 ^ 2 * X 2 ^ 4 + X 1 ^ 4 * X 2 ^ 2 + X 1 ^ 2 * X 2 ^ 4) +
        180 * X 0 ^ 2 * X 1 ^ 2 * X 2 ^ 2 := rfl

private lemma polyF82_eq :
    polyF82 =
      X 0 ^ 8 - 28 * X 0 ^ 6 * X 1 ^ 2 + 70 * X 0 ^ 4 * X 1 ^ 4 -
        28 * X 0 ^ 2 * X 1 ^ 6 + X 1 ^ 8 := rfl

private lemma embedMonotone_eq {n j : ℕ} (f : MvPolynomial (Fin j) ℝ) (g : StrictMonoEmb n j) :
    embedMonotone f g = MvPolynomial.rename g.1 f := rfl

private lemma hyperoctUnion_eq (n : ℕ) (J : Finset ℕ) (r : ℕ → ℝ) :
    hyperoctUnion n J r =
      J.biUnion fun k ↦ (genHyperoctahedron n k).image (fun x ↦ (r k / Real.sqrt k) • x) := rfl

private lemma card_filter_genHyperoctahedron {n k : ℕ} (S₀ : Finset (Fin n)) (v₀ : Fin n → ℝ)
    (hv₀ : ∀ i ∈ S₀, v₀ i = -1 ∨ v₀ i = 0 ∨ v₀ i = 1)
    (hr : (S₀.filter fun i ↦ v₀ i ≠ 0).card ≤ k) :
    ((genHyperoctahedron n k).filter fun x ↦ ∀ i ∈ S₀, x i = v₀ i).card =
      2 ^ (k - (S₀.filter fun i ↦ v₀ i ≠ 0).card) *
        Nat.choose (n - S₀.card) (k - (S₀.filter fun i ↦ v₀ i ≠ 0).card) := by
  classical
  let inj : (Fin n → ℤ) → EuclideanSpace ℝ (Fin n) :=
    fun v ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ (v i : ℝ))
  have hinj : Function.Injective inj := by
    intro v₁ v₂ h
    ext i
    simpa [inj] using congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) h
  let w₀ : Fin n → ℤ := fun i ↦ if v₀ i = 1 then 1 else if v₀ i = -1 then -1 else 0
  have hw₀_cast : ∀ i ∈ S₀, (w₀ i : ℝ) = v₀ i := by
    intro i hi
    rcases hv₀ i hi with h | h | h
    · simp [w₀, h]; norm_num
    · simp [w₀, h]
    · simp [w₀, h]
  let S₀_nz : Finset (Fin n) := S₀.filter fun i ↦ w₀ i ≠ 0
  have hS₀_nz : S₀_nz = S₀.filter fun i ↦ v₀ i ≠ 0 := by
    ext i
    simp only [S₀_nz, Finset.mem_filter]
    refine ⟨fun ⟨hi, hw⟩ ↦ ⟨hi, fun hv ↦ hw (Int.cast_eq_zero.mp (by rw [hw₀_cast i hi, hv]))⟩,
      fun ⟨hi, hv⟩ ↦ ⟨hi, fun hw ↦ hv (by rw [← hw₀_cast i hi, hw, Int.cast_zero])⟩⟩
  set r := (S₀.filter fun i ↦ v₀ i ≠ 0).card
  have hr' : S₀_nz.card = r := by rw [hS₀_nz]
  let V : Finset (Fin n → ℤ) :=
    (Fintype.piFinset fun _ : Fin n ↦ ({-1, 0, 1} : Finset ℤ)).filter fun v ↦
      (Finset.univ.filter fun i ↦ v i ≠ 0).card = k ∧ ∀ i ∈ S₀, v i = w₀ i
  have himg : (genHyperoctahedron n k).filter (fun x ↦ ∀ i ∈ S₀, x i = v₀ i) = V.image inj := by
    ext x
    simp only [genHyperoctahedron_eq, V, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨v, ⟨hv1, hvcard⟩, rfl⟩, hxv⟩
      exact ⟨v, ⟨hv1, hvcard, fun i hi ↦ Int.cast_inj.mp ((hxv i hi).trans (hw₀_cast i hi).symm)⟩,
        rfl⟩
    · rintro ⟨v, ⟨hv1, hvcard, hvw⟩, rfl⟩
      refine ⟨⟨v, ⟨hv1, hvcard⟩, rfl⟩, fun i hi ↦ ?_⟩
      change (v i : ℝ) = v₀ i
      rw [hvw i hi, hw₀_cast i hi]
  rw [himg, Finset.card_image_of_injective _ hinj]
  let T_all := (Finset.univ \ S₀).powersetCard (k - r)
  let Dom := Σ T : T_all, (T.1 → Bool)
  let φ : Dom → (Fin n → ℤ) := fun ⟨T, b⟩ i ↦
    if i ∈ S₀ then w₀ i else if hi : i ∈ T.1 then (if b ⟨i, hi⟩ then 1 else -1) else 0
  have hbij : (Finset.univ : Finset Dom).card = V.card := by
    refine Finset.card_bij (fun d _ ↦ φ d) ?_ ?_ ?_
    · rintro ⟨⟨T, hT⟩, b⟩ _
      have hT_sub : T ⊆ Finset.univ \ S₀ := (Finset.mem_powersetCard.mp hT).1
      have hT_card : T.card = k - r := (Finset.mem_powersetCard.mp hT).2
      have hsupp : (Finset.univ.filter fun i ↦ φ ⟨⟨T, hT⟩, b⟩ i ≠ 0) = S₀_nz ∪ T := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, S₀_nz, φ]
        by_cases hiS : i ∈ S₀
        · have hiT : i ∉ T := fun h ↦ (Finset.mem_sdiff.mp (hT_sub h)).2 hiS
          simp [hiS, hiT]
        · by_cases hiT : i ∈ T
          · simp only [hiS, ↓reduceIte, hiT, ↓reduceDIte, ne_eq, false_and, false_or]
            split_ifs <;> decide
          · simp [hiS, hiT]
      have hdisj : Disjoint S₀_nz T := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp (hT_sub hi2)).2 (Finset.mem_filter.mp hi1).1
      simp only [V, Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i ↦ ?_, ?_, fun i hiS ↦ by simp [φ, hiS]⟩
      · dsimp [φ, w₀]; split_ifs <;> simp
      · rw [hsupp, Finset.card_union_of_disjoint hdisj, hr', hT_card, Nat.add_sub_of_le hr]
    · rintro ⟨⟨T₁, hT₁⟩, b₁⟩ _ ⟨⟨T₂, hT₂⟩, b₂⟩ _ heq
      have hT₁_sub := (Finset.mem_powersetCard.mp hT₁).1
      have hT₂_sub := (Finset.mem_powersetCard.mp hT₂).1
      have hTeq : T₁ = T₂ := by
        ext i
        have hi := congrFun heq i
        simp only [φ] at hi
        by_cases hiS : i ∈ S₀
        · have hi1 : i ∉ T₁ := fun h ↦ (Finset.mem_sdiff.mp (hT₁_sub h)).2 hiS
          have hi2 : i ∉ T₂ := fun h ↦ (Finset.mem_sdiff.mp (hT₂_sub h)).2 hiS
          simp [hi1, hi2]
        · simp only [hiS, ↓reduceIte] at hi
          by_cases hi1 : i ∈ T₁ <;> by_cases hi2 : i ∈ T₂ <;>
            simp only [hi1, hi2, ↓reduceDIte] at hi <;> simp [hi1, hi2]
          · split_ifs at hi ; omega
          · split_ifs at hi ; omega
      subst hTeq
      congr 1
      ext ⟨i, hiT⟩
      have hiS : i ∉ S₀ := (Finset.mem_sdiff.mp (hT₁_sub hiT)).2
      have hi := congrFun heq i
      simp only [φ, hiS, ↓reduceIte, dite_eq_left hiT] at hi
      cases hb1 : b₁ ⟨i, hiT⟩ <;> cases hb2 : b₂ ⟨i, hiT⟩ <;> simp_all
    · intro v hv
      obtain ⟨hv_pi, hv_card, hv_eq⟩ := Finset.mem_filter.mp hv
      let T : Finset (Fin n) := (Finset.univ \ S₀).filter fun i ↦ v i ≠ 0
      have hdisj : Disjoint S₀_nz T := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi2).1).2 (Finset.mem_filter.mp hi1).1
      have hunion : S₀_nz ∪ T = Finset.univ.filter fun i ↦ v i ≠ 0 := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
          true_and, S₀_nz, T]
        by_cases hiS : i ∈ S₀ <;> simp [hiS, hv_eq i]
      have hT_mem : T ∈ T_all := by
        refine Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, ?_⟩
        have hsum : r + T.card = k := by
          rw [← hr', ← Finset.card_union_of_disjoint hdisj, hunion, hv_card]
        omega
      refine ⟨⟨⟨T, hT_mem⟩, fun ⟨i, _⟩ ↦ decide (v i = 1)⟩, Finset.mem_univ _, ?_⟩
      ext i
      simp only [φ]
      by_cases hiS : i ∈ S₀
      · rw [ite_eq_left hiS, hv_eq i hiS]
      · rw [ite_eq_right hiS]
        by_cases hiT : i ∈ T
        · rw [dite_eq_left hiT]
          have hne : v i ≠ 0 := (Finset.mem_filter.mp hiT).2
          have hmem := Fintype.mem_piFinset.mp hv_pi i
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with h | h | h
          · simp [h]
          · exact False.elim (hne h)
          · simp [h]
        · rw [dite_eq_right hiT]
          by_contra hne
          exact hiT (Finset.mem_filter.mpr
            ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiS⟩, Ne.symm hne⟩)
  rw [← hbij, Finset.card_univ, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
  have hconst : ∀ T : T_all, 2 ^ T.1.card = 2 ^ (k - r) := fun T ↦ by
    rw [(Finset.mem_powersetCard.mp T.2).2]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_comm,
    T_all, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ S₀),
    Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

private lemma card_pair_genHyperoctahedron {n k : ℕ} {i₀ i₁ : Fin n} (hne : i₀ ≠ i₁)
    (a b : ℝ) (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (hr : (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) ≤ k) :
    ((genHyperoctahedron n k).filter fun x ↦ x i₀ = a ∧ x i₁ = b).card =
      2 ^ (k - ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0))) *
        Nat.choose (n - 2) (k - ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0))) := by
  let S₀ : Finset (Fin n) := {i₀, i₁}
  let v₀ : Fin n → ℝ := fun i ↦ if i = i₀ then a else b
  have hr_eq : (S₀.filter fun i ↦ v₀ i ≠ 0).card =
      (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) := by
    by_cases ha0 : a = 0 <;> by_cases hb0 : b = 0
    · have h0 : S₀.filter (fun i ↦ v₀ i ≠ 0) = ∅ := by
        ext i; simp only [S₀, v₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
          Finset.notMem_empty, iff_false, not_and]
        rintro (rfl | rfl) <;> simp [ha0, hb0]
      simp [h0, ha0, hb0]
    · have h1 : S₀.filter (fun i ↦ v₀ i ≠ 0) = {i₁} := by
        ext i; simp only [S₀, v₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl, hi⟩
          · simp [ha0] at hi
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, by simp [hne.symm, hb0]⟩
      simp [h1, ha0, hb0]
    · have h1 : S₀.filter (fun i ↦ v₀ i ≠ 0) = {i₀} := by
        ext i; simp only [S₀, v₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro ⟨rfl | rfl, hi⟩
          · rfl
          · simp [hne.symm, hb0] at hi
        · rintro rfl; exact ⟨Or.inl rfl, by simp [ha0]⟩
      simp [h1, ha0, hb0]
    · have h2 : S₀.filter (fun i ↦ v₀ i ≠ 0) = {i₀, i₁} := by
        ext i; simp only [S₀, v₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun ⟨hi, _⟩ ↦ hi, ?_⟩
        rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, by simp [ha0]⟩
        · exact ⟨Or.inr rfl, by simp [hne.symm, hb0]⟩
      simp [h2, ha0, hb0, Finset.card_pair hne]
  have hfilt : ((genHyperoctahedron n k).filter fun x ↦ x i₀ = a ∧ x i₁ = b) =
      (genHyperoctahedron n k).filter fun x ↦ ∀ i ∈ S₀, x i = v₀ i := by
    ext x
    simp only [S₀, v₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨hx, h0, h1⟩ ↦ ⟨hx, fun i hi ↦ ?_⟩, fun ⟨hx, hall⟩ ↦ ⟨hx, ?_, ?_⟩⟩
    · rcases hi with rfl | rfl <;> simp [h0, h1, hne.symm]
    · simpa using hall i₀ (Or.inl rfl)
    · simpa [hne.symm] using hall i₁ (Or.inr rfl)
  have hv₀ : ∀ i ∈ S₀, v₀ i = -1 ∨ v₀ i = 0 ∨ v₀ i = 1 := by
    intro i hi
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simpa [v₀] using ha
    · simpa [v₀, hne.symm] using hb
  rw [hfilt, card_filter_genHyperoctahedron S₀ v₀ hv₀ (hr_eq.le.trans hr), hr_eq]
  simp [S₀, Finset.card_pair hne]

private lemma sum_pair_genHyperoctahedron {n k : ℕ} (hk1 : 1 ≤ k) (g : StrictMonoEmb n 2)
    (φ : ℝ → ℝ → ℝ) (hφ0 : φ 0 0 = 0)
    (hφ1 : φ 1 0 + φ (-1) 0 + φ 0 1 + φ 0 (-1) = 4 * φ 1 0)
    (hφ2 : φ 1 1 + φ 1 (-1) + φ (-1) 1 + φ (-1) (-1) = 4 * φ 1 1) :
    ∑ x ∈ genHyperoctahedron n k, φ (x (g.1 0)) (x (g.1 1)) =
      2 ^ k * (2 * (Nat.choose (n - 2) (k - 1) : ℝ) * φ 1 0 +
        (if 2 ≤ k then (Nat.choose (n - 2) (k - 2) : ℝ) * φ 1 1 else 0)) := by
  classical
  have hne : g.1 0 ≠ g.1 1 := g.2.injective.ne (by decide)
  let alphabet : Finset ℝ := {-1, 0, 1}
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun x : EuclideanSpace ℝ (Fin n) ↦ (x (g.1 0), x (g.1 1)))
    (t := alphabet ×ˢ alphabet)
    (fun x hx ↦ Finset.mem_product.mpr
      ⟨by simpa [alphabet] using (mem_genHyperoctahedron_iff.mp hx).1 (g.1 0),
       by simpa [alphabet] using (mem_genHyperoctahedron_iff.mp hx).1 (g.1 1)⟩)]
  have hterm : ∀ p ∈ alphabet ×ˢ alphabet,
      (∑ x ∈ (genHyperoctahedron n k).filter fun y ↦ (y (g.1 0), y (g.1 1)) = p,
        φ (x (g.1 0)) (x (g.1 1))) =
      (((genHyperoctahedron n k).filter fun y ↦ y (g.1 0) = p.1 ∧ y (g.1 1) = p.2).card : ℝ) *
        φ p.1 p.2 := by
    intro p _
    have hfilt : ((genHyperoctahedron n k).filter fun y ↦ (y (g.1 0), y (g.1 1)) = p) =
        (genHyperoctahedron n k).filter fun y ↦ y (g.1 0) = p.1 ∧ y (g.1 1) = p.2 := by
      ext y; simp [Prod.ext_iff]
    rw [hfilt, Finset.sum_congr rfl (fun x hx ↦ by
      rcases (Finset.mem_filter.mp hx).2 with ⟨h0, h1⟩; rw [h0, h1]),
      Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_product]
  simp only [alphabet, Finset.sum_insert (by norm_num : (-1 : ℝ) ∉ ({0, 1} : Finset ℝ)),
    Finset.sum_insert (by norm_num : (0 : ℝ) ∉ ({1} : Finset ℝ)), Finset.sum_singleton,
    hφ0, mul_zero, zero_add]
  have hc10 : ∀ a : ℝ, a = -1 ∨ a = 0 ∨ a = 1 → a ≠ 0 →
      (((genHyperoctahedron n k).filter fun y ↦ y (g.1 0) = a ∧ y (g.1 1) = 0).card : ℝ) =
      2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) := by
    intro a ha ha0
    have h := card_pair_genHyperoctahedron hne a 0 ha (Or.inr (Or.inl rfl)) (by simp [ha0]; omega)
    simp only [ha0, ne_eq, not_false_eq_true, ↓reduceIte, not_true_eq_false, add_zero] at h
    exact_mod_cast h
  have hc01 : ∀ b : ℝ, b = -1 ∨ b = 0 ∨ b = 1 → b ≠ 0 →
      (((genHyperoctahedron n k).filter fun y ↦ y (g.1 0) = 0 ∧ y (g.1 1) = b).card : ℝ) =
      2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) := by
    intro b hb hb0
    have h := card_pair_genHyperoctahedron hne 0 b (Or.inr (Or.inl rfl)) hb (by simp [hb0]; omega)
    simp only [hb0, ne_eq, not_true_eq_false, ↓reduceIte, not_false_eq_true, zero_add] at h
    exact_mod_cast h
  rw [hc10 (-1) (Or.inl rfl) (by norm_num), hc10 1 (Or.inr (Or.inr rfl)) (by norm_num),
    hc01 (-1) (Or.inl rfl) (by norm_num), hc01 1 (Or.inr (Or.inr rfl)) (by norm_num)]
  have hpow1 : (2 : ℝ) ^ (k - 1) * 4 = 2 ^ k * 2 := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ]; ring
  by_cases hk2 : 2 ≤ k
  · have hc11 : ∀ a b : ℝ, (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
        a ≠ 0 → b ≠ 0 →
        (((genHyperoctahedron n k).filter fun y ↦ y (g.1 0) = a ∧ y (g.1 1) = b).card : ℝ) =
        2 ^ (k - 2) * Nat.choose (n - 2) (k - 2) := by
      intro a b ha hb ha0 hb0
      have h := card_pair_genHyperoctahedron hne a b ha hb (by simp [ha0, hb0]; omega)
      simp only [ha0, hb0, ne_eq, not_false_eq_true, ↓reduceIte] at h
      exact_mod_cast h
    rw [hc11 (-1) (-1) (Or.inl rfl) (Or.inl rfl) (by norm_num) (by norm_num),
      hc11 (-1) 1 (Or.inl rfl) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num),
      hc11 1 (-1) (Or.inr (Or.inr rfl)) (Or.inl rfl) (by norm_num) (by norm_num),
      hc11 1 1 (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num),
      ite_eq_left hk2]
    have hpow2 : (2 : ℝ) ^ (k - 2) * 4 = 2 ^ k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
      simp [pow_succ]; ring
    have hgrp :
        (2 : ℝ) ^ (k - 2) * Nat.choose (n - 2) (k - 2) * φ (-1) (-1) +
        (2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) * φ (-1) 0 +
         2 ^ (k - 2) * Nat.choose (n - 2) (k - 2) * φ (-1) 1) +
        ((2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) * φ 0 (-1) +
          2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) * φ 0 1) +
         (2 ^ (k - 2) * Nat.choose (n - 2) (k - 2) * φ 1 (-1) +
          (2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) * φ 1 0 +
           2 ^ (k - 2) * Nat.choose (n - 2) (k - 2) * φ 1 1))) =
        (2 ^ (k - 1) * Nat.choose (n - 2) (k - 1)) * (φ 1 0 + φ (-1) 0 + φ 0 1 + φ 0 (-1)) +
        (2 ^ (k - 2) * Nat.choose (n - 2) (k - 2)) *
          (φ 1 1 + φ 1 (-1) + φ (-1) 1 + φ (-1) (-1)) := by ring
    rw [hgrp, hφ1, hφ2]
    linear_combination (Nat.choose (n - 2) (k - 1) : ℝ) * φ 1 0 * hpow1 +
      (Nat.choose (n - 2) (k - 2) : ℝ) * φ 1 1 * hpow2
  · have hc_zero : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        ((genHyperoctahedron n k).filter fun y ↦ y (g.1 0) = a ∧ y (g.1 1) = b) = ∅ := by
      intro a b ha0 hb0
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hy hy0 hy1
      have hsub : ({g.1 0, g.1 1} : Finset (Fin n)) ⊆ Finset.univ.filter fun i ↦ y i ≠ 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy0]; exact ha0⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hy1]; exact hb0⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair hne, (mem_genHyperoctahedron_iff.mp hy).2] at hle
      omega
    rw [hc_zero (-1) (-1) (by norm_num) (by norm_num),
      hc_zero (-1) 1 (by norm_num) (by norm_num),
      hc_zero 1 (-1) (by norm_num) (by norm_num),
      hc_zero 1 1 (by norm_num) (by norm_num), ite_eq_right hk2]
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul, zero_add, add_zero]
    have hgrp :
        2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) * φ (-1) 0 +
        (2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) * φ 0 (-1) +
         2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) * φ 0 1 +
         2 ^ (k - 1) * Nat.choose (n - 2) (k - 1) * φ 1 0) =
        (2 ^ (k - 1) * Nat.choose (n - 2) (k - 1)) * (φ 1 0 + φ (-1) 0 + φ 0 1 + φ 0 (-1)) := by
      ring
    rw [hgrp, hφ1]
    linear_combination (Nat.choose (n - 2) (k - 1) : ℝ) * φ 1 0 * hpow1

private lemma choose_sub_one_eq_add {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (Nat.choose (n - 1) (k - 1) : ℝ) =
      (Nat.choose (n - 2) (k - 2) : ℝ) + (Nat.choose (n - 2) (k - 1) : ℝ) := by
  have hpas : Nat.choose (n - 1) (k - 1) =
      Nat.choose (n - 2) (k - 2) + Nat.choose (n - 2) (k - 1) := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    have h2 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, h2, Nat.choose_succ_succ]
  exact_mod_cast hpas

private lemma choose_abs_sub_one {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    ((n : ℝ) - 1) * (Nat.choose (n - 2) (k - 2) : ℝ) =
      ((k : ℝ) - 1) * (Nat.choose (n - 1) (k - 1) : ℝ) := by
  have habs : (n - 1) * Nat.choose (n - 2) (k - 2) = (k - 1) * Nat.choose (n - 1) (k - 1) := by
    have h1 : n - 1 = (n - 2) + 1 := by omega
    have h2 : k - 1 = (k - 2) + 1 := by omega
    rw [h1, h2, Nat.add_one_mul_choose_eq]
    ring
  have hcast : ((n - 1 : ℕ) : ℝ) * (Nat.choose (n - 2) (k - 2) : ℝ) =
      ((k - 1 : ℕ) : ℝ) * (Nat.choose (n - 1) (k - 1) : ℝ) := by exact_mod_cast habs
  rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hcast

/-- Exact orbit sum of $f_{4,2}^g$ over $\mathcal{I}_k^n$ for $2 \le n$ and $1 \le k$:
$\sum_{x \in \mathcal{I}_k^n} f_{4,2}^g(x) =
2^{k+1} \binom{n-1}{k-1} \left(1 - 3 \frac{k-1}{n-1}\right)$. -/
theorem sum_genHyperoctahedron_polyF42 {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (g : StrictMonoEmb n 2) :
    ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF42 g) x =
      2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
        (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1)) := by
  have heval : ∀ x : EuclideanSpace ℝ (Fin n),
      evalVec (embedMonotone polyF42 g) x =
        x (g.1 0) ^ 4 - 6 * x (g.1 0) ^ 2 * x (g.1 1) ^ 2 + x (g.1 1) ^ 4 := by
    intro x; simp [polyF42_eq, evalVec_embedMonotone]
  simp_rw [heval]
  rw [sum_pair_genHyperoctahedron hk1 g
    (fun a b ↦ a ^ 4 - 6 * a ^ 2 * b ^ 2 + b ^ 4)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · simp [pow_succ]
  · have hk2' : 2 ≤ k := hk2
    simp only [hk2', ↓reduceIte]
    have hpasR := choose_sub_one_eq_add hn hk2'
    have habsR := choose_abs_sub_one hn hk2'
    rw [pow_succ]
    field_simp [hn1]
    linear_combination -2 * ((n : ℝ) - 1) * hpasR - 6 * habsR

/-- Exact two-binomial-term orbit sum of $f_{4,2}^g$ over $\mathcal{I}_k^n$ for $2 \le k$. -/
theorem sum_genHyperoctahedron_polyF42_choose {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k)
    (g : StrictMonoEmb n 2) :
    ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF42 g) x =
      2 ^ k * (2 * (Nat.choose (n - 1) (k - 1) : ℝ) -
        6 * (Nat.choose (n - 2) (k - 2) : ℝ)) := by
  rw [sum_genHyperoctahedron_polyF42 hn (by omega) g]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have habsR := choose_abs_sub_one hn hk2
  rw [pow_succ]
  field_simp [hn1]
  linear_combination 6 * habsR

/-- Exact orbit sum of $f_{8,2}^g$ over $\mathcal{I}_k^n$ for $2 \le n$ and $1 \le k$:
$\sum_{x \in \mathcal{I}_k^n} f_{8,2}^g(x) =
2^k \left(2 \binom{n-1}{k-1} + 14 \binom{n-2}{k-2}\right)$
for $k \ge 2$ (and $2^k \cdot 2 \binom{n-1}{k-1}$ for $k = 1$). -/
theorem sum_genHyperoctahedron_polyF82 {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k)
    (g : StrictMonoEmb n 2) :
    ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF82 g) x =
      2 ^ k * (2 * (Nat.choose (n - 1) (k - 1) : ℝ) +
        if 2 ≤ k then 14 * (Nat.choose (n - 2) (k - 2) : ℝ) else 0) := by
  have heval : ∀ x : EuclideanSpace ℝ (Fin n),
      evalVec (embedMonotone polyF82 g) x =
        x (g.1 0) ^ 8 - 28 * x (g.1 0) ^ 6 * x (g.1 1) ^ 2 +
          70 * x (g.1 0) ^ 4 * x (g.1 1) ^ 4 -
          28 * x (g.1 0) ^ 2 * x (g.1 1) ^ 6 + x (g.1 1) ^ 8 := by
    intro x; simp [polyF82_eq, evalVec_embedMonotone]
  simp_rw [heval]
  rw [sum_pair_genHyperoctahedron hk1 g
    (fun a b ↦ a ^ 8 - 28 * a ^ 6 * b ^ 2 + 70 * a ^ 4 * b ^ 4 - 28 * a ^ 2 * b ^ 6 + b ^ 8)
    (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · simp
  · have hk2' : 2 ≤ k := hk2
    simp only [hk2', ↓reduceIte]
    have hpasR := choose_sub_one_eq_add hn hk2'
    linear_combination -(2 : ℝ) * hpasR

/-- Strict positivity of $\sum_{x \in \mathcal{I}_k^n} f_{8,2}^g(x)$ for all $2 \le n$ and
$1 \le k \le n$. -/
theorem sum_genHyperoctahedron_polyF82_pos {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (g : StrictMonoEmb n 2) :
    0 < ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF82 g) x := by
  rw [sum_genHyperoctahedron_polyF82 hn hk1 g]
  have hch1 : (0 : ℝ) < Nat.choose (n - 1) (k - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hch2 : (0 : ℝ) ≤ if 2 ≤ k then 14 * (Nat.choose (n - 2) (k - 2) : ℝ) else 0 := by
    split_ifs <;> positivity
  positivity

/-- Concrete witness ($n = 3, k = 2$) showing that the alternating binomial combination
$2^k [2\binom{n-1}{k-1} - 28\cdot 2\binom{n-2}{k-2} + 70\cdot 2\binom{n-2}{k-2}]$ evaluates to
$352$,
whereas the actual sum of $f_{8,2}$ over the $12$ vertices of $\mathcal{I}_2^3$ is $72$. -/
theorem sum_genHyperoctahedron_polyF82_tex_counterexample :
    let g : StrictMonoEmb 3 2 :=
      ⟨![0, 1], by intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
    ∑ x ∈ genHyperoctahedron 3 2, evalVec (embedMonotone polyF82 g) x = 72 ∧
    ∑ x ∈ genHyperoctahedron 3 2, evalVec (embedMonotone polyF82 g) x ≠
      (2 : ℝ) ^ 2 * (2 * (Nat.choose (3 - 1) (2 - 1) : ℝ) -
        28 * 2 * (Nat.choose (3 - 2) (2 - 2) : ℝ) +
        70 * 2 * (Nat.choose (3 - 2) (2 - 2) : ℝ)) := by
  intro g
  rw [sum_genHyperoctahedron_polyF82 (by decide) (by decide) g]
  norm_num

private lemma eval_polyF63_of_card_supp {a b c : ℝ}
    (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1) (hc : c = -1 ∨ c = 0 ∨ c = 1) :
    2 * (a ^ 6 + b ^ 6 + c ^ 6) -
      15 * (a ^ 4 * b ^ 2 + a ^ 2 * b ^ 4 + a ^ 4 * c ^ 2 +
            a ^ 2 * c ^ 4 + b ^ 4 * c ^ 2 + b ^ 2 * c ^ 4) +
      180 * a ^ 2 * b ^ 2 * c ^ 2 =
    match (if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0) + (if c ≠ 0 then 1 else 0) with
    | 0 => 0
    | 1 => 2
    | 2 => -26
    | _ => 96 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl <;> norm_num

/-- Exact orbit sum of $f_{6,3}^g$ over $\mathcal{I}_k^n$ for $3 \le n$ and $1 \le k$:
$\sum_{x \in \mathcal{I}_k^n} f_{6,3}^g(x) = 2^{k+1} \binom{n-1}{k-1} q_k(n)$. -/
theorem sum_genHyperoctahedron_polyF63 {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k)
    (g : StrictMonoEmb n 3) :
    ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF63 g) x =
      2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) * polyQ n k := by
  classical
  have h01 : g.1 0 ≠ g.1 1 := g.2.injective.ne (by decide)
  have h02 : g.1 0 ≠ g.1 2 := g.2.injective.ne (by decide)
  have h12 : g.1 1 ≠ g.1 2 := g.2.injective.ne (by decide)
  let S₀ : Finset (Fin n) := {g.1 0, g.1 1, g.1 2}
  have hS₀_card : S₀.card = 3 := by
    simp [S₀, Finset.card_insert_of_notMem, h01, h02, h12]
  let supp3 : EuclideanSpace ℝ (Fin n) → Finset (Fin n) :=
    fun x ↦ S₀.filter fun i ↦ x i ≠ 0
  have hsupp3_card : ∀ x : EuclideanSpace ℝ (Fin n),
      (supp3 x).card =
        (if x (g.1 0) ≠ 0 then 1 else 0) + (if x (g.1 1) ≠ 0 then 1 else 0) +
          (if x (g.1 2) ≠ 0 then 1 else 0) := by
    intro x
    have hsplit : supp3 x =
        (if x (g.1 0) ≠ 0 then {g.1 0} else ∅) ∪
        ((if x (g.1 1) ≠ 0 then {g.1 1} else ∅) ∪
         (if x (g.1 2) ≠ 0 then {g.1 2} else ∅)) := by
      ext i
      simp only [supp3, S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_union]
      by_cases hi0 : i = g.1 0
      · subst hi0; by_cases hx0 : x (g.1 0) = 0 <;> simp [hx0]; split_ifs <;> simp [h01, h02]
      · by_cases hi1 : i = g.1 1
        · subst hi1; by_cases hx1 : x (g.1 1) = 0 <;> simp [hx1, hi0]; split_ifs <;>
            simp [hi0, h12]
        · by_cases hi2 : i = g.1 2
          · subst hi2; by_cases hx2 : x (g.1 2) = 0 <;> simp [hx2, hi0, hi1]; split_ifs <;>
              simp [hi0, hi1]
          · simp only [hi0, hi1, hi2, or_self, false_and, false_iff, not_or]
            refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp [hi0, hi1, hi2]
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs <;> simp [h12]
    · split_ifs <;> simp [h01, h02]
  have hT_card : ∀ T ∈ S₀.powerset,
      ((genHyperoctahedron n k).filter fun x ↦ supp3 x = T).card =
        if T.card ≤ k then 2 ^ k * Nat.choose (n - 3) (k - T.card) else 0 := by
    intro T hT
    have hT_sub : T ⊆ S₀ := Finset.mem_powerset.mp hT
    by_cases hTk : T.card ≤ k
    · simp only [hTk, ↓reduceIte]
      have hfib_congr : ∀ b ∈ (Finset.univ : Finset (T → Bool)),
          (((genHyperoctahedron n k).filter fun x ↦ supp3 x = T).filter fun x ↦
            (fun i : T ↦ decide (x i.1 = 1)) = b).card =
          2 ^ (k - T.card) * Nat.choose (n - 3) (k - T.card) := by
        intro b _
        let v₀ : Fin n → ℝ := fun i ↦ if hi : i ∈ T then (if b ⟨i, hi⟩ then 1 else -1) else 0
        have hnz : S₀.filter (fun i ↦ v₀ i ≠ 0) = T := by
          ext i
          simp only [Finset.mem_filter, v₀]
          by_cases hiT : i ∈ T
          · simp only [hT_sub hiT, true_and, hiT, ↓reduceDIte, ne_eq, iff_true]
            split_ifs <;> norm_num
          · simp [hiT]
        have hfilt_eq : (((genHyperoctahedron n k).filter fun x ↦ supp3 x = T).filter fun x ↦
            (fun i : T ↦ decide (x i.1 = 1)) = b) =
            (genHyperoctahedron n k).filter fun x ↦ ∀ i ∈ S₀, x i = v₀ i := by
          ext x
          simp only [Finset.mem_filter, v₀]
          refine ⟨fun ⟨⟨hx, hsupp⟩, hb⟩ ↦ ⟨hx, fun i hiS ↦ ?_⟩, fun ⟨hx, hall⟩ ↦ ⟨⟨hx, ?_⟩, ?_⟩⟩
          · by_cases hiT : i ∈ T
            · rw [dite_eq_left hiT]
              have hbi := congrFun hb ⟨i, hiT⟩
              rcases (mem_genHyperoctahedron_iff.mp hx).1 i with h | h | h
              · have : decide (x i = 1) = false := by simp [h]; norm_num
                rw [this] at hbi; simp [← hbi, h]
              · exfalso
                have hiT' : i ∈ supp3 x := by rw [hsupp]; exact hiT
                exact (Finset.mem_filter.mp hiT').2 h
              · have : decide (x i = 1) = true := by simp [h]
                rw [this] at hbi; simp [← hbi, h]
            · rw [dite_eq_right hiT]
              by_contra hne
              apply hiT
              rw [← hsupp]
              exact Finset.mem_filter.mpr ⟨hiS, hne⟩
          · ext i
            simp only [supp3, Finset.mem_filter]
            by_cases hiT : i ∈ T
            · have hiS := hT_sub hiT
              have hxi := hall i hiS
              rw [dite_eq_left hiT] at hxi
              simp only [hiS, true_and, hiT, iff_true]
              rw [hxi]; split_ifs <;> norm_num
            · simp only [hiT, iff_false, not_and]
              intro hiS
              have hxi := hall i hiS
              rw [dite_eq_right hiT] at hxi
              exact not_not.mpr hxi
          · ext ⟨i, hiT⟩
            have hxi := hall i (hT_sub hiT)
            rw [dite_eq_left hiT] at hxi
            by_cases h : b ⟨i, hiT⟩ = true
            · simp [h] at hxi; simp [hxi, h]
            · have hfalse : b ⟨i, hiT⟩ = false := Bool.eq_false_iff.mpr h
              simp [hfalse] at hxi; simp [hxi, hfalse]; norm_num
        rw [hfilt_eq, card_filter_genHyperoctahedron S₀ v₀
          (fun i _ ↦ by dsimp [v₀]; split_ifs <;> simp)
          (by rw [hnz]; exact hTk), hnz, hS₀_card]
      have hfib' : ((genHyperoctahedron n k).filter fun x ↦ supp3 x = T).card =
          ∑ b ∈ (Finset.univ : Finset (T → Bool)),
            (((genHyperoctahedron n k).filter fun x ↦ supp3 x = T).filter fun x ↦
              (fun i : T ↦ decide (x i.1 = 1)) = b).card :=
        Finset.card_eq_sum_card_fiberwise (fun _ _ ↦ Finset.mem_univ _)
      rw [hfib', Finset.sum_congr rfl hfib_congr, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, nsmul_eq_mul, ← mul_assoc]
      push_cast
      rw [← pow_add, Nat.add_sub_of_le hTk]
    · simp only [hTk, ↓reduceIte]
      rw [Finset.card_eq_zero]
      ext x
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx hsupp
      have hle : (supp3 x).card ≤ k := by
        rw [← (mem_genHyperoctahedron_iff.mp hx).2]
        exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      rw [hsupp] at hle
      exact hTk hle
  rw [← Finset.sum_fiberwise_of_maps_to (g := supp3) (t := S₀.powerset)
    (fun x _ ↦ Finset.mem_powerset.mpr (Finset.filter_subset _ _))]
  have hfib_sum : ∀ T ∈ S₀.powerset,
      (∑ x ∈ (genHyperoctahedron n k).filter fun y ↦ supp3 y = T,
        evalVec (embedMonotone polyF63 g) x) =
      (((genHyperoctahedron n k).filter fun y ↦ supp3 y = T).card : ℝ) *
        (match T.card with | 0 => 0 | 1 => 2 | 2 => -26 | _ => 96) := by
    intro T _
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    obtain ⟨hx_mem, hx_supp⟩ := Finset.mem_filter.mp hx
    have hx_alph := (mem_genHyperoctahedron_iff.mp hx_mem).1
    have hev : evalVec (embedMonotone polyF63 g) x =
        2 * (x (g.1 0) ^ 6 + x (g.1 1) ^ 6 + x (g.1 2) ^ 6) -
          15 * (x (g.1 0) ^ 4 * x (g.1 1) ^ 2 + x (g.1 0) ^ 2 * x (g.1 1) ^ 4 +
                x (g.1 0) ^ 4 * x (g.1 2) ^ 2 + x (g.1 0) ^ 2 * x (g.1 2) ^ 4 +
                x (g.1 1) ^ 4 * x (g.1 2) ^ 2 + x (g.1 1) ^ 2 * x (g.1 2) ^ 4) +
          180 * x (g.1 0) ^ 2 * x (g.1 1) ^ 2 * x (g.1 2) ^ 2 := by
      simp [polyF63_eq, evalVec_embedMonotone]
    rw [hev, eval_polyF63_of_card_supp (hx_alph _) (hx_alph _) (hx_alph _),
      ← hsupp3_card x, hx_supp]
  rw [Finset.sum_congr rfl hfib_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := ({0, 1, 2, 3} : Finset ℕ))
    (fun T hT ↦ by
      have hle : T.card ≤ 3 := hS₀_card ▸ Finset.card_le_card (Finset.mem_powerset.mp hT)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega)]
  have hr_sum : ∀ r ∈ ({0, 1, 2, 3} : Finset ℕ),
      (∑ T ∈ S₀.powerset.filter fun T ↦ T.card = r,
        (((genHyperoctahedron n k).filter fun y ↦ supp3 y = T).card : ℝ) *
          (match T.card with | 0 => 0 | 1 => 2 | 2 => -26 | _ => 96)) =
      (Nat.choose 3 r : ℝ) *
        (if r ≤ k then (2 : ℝ) ^ k * (Nat.choose (n - 3) (k - r) : ℝ) else 0) *
        (match r with | 0 => 0 | 1 => 2 | 2 => -26 | _ => 96) := by
    intro r _
    have hfilt_eq : S₀.powerset.filter (fun T ↦ T.card = r) = S₀.powersetCard r := by
      ext T; simp [Finset.mem_powersetCard]
    rw [hfilt_eq]
    have hinner : ∀ T ∈ S₀.powersetCard r,
        (((genHyperoctahedron n k).filter fun y ↦ supp3 y = T).card : ℝ) *
          (match T.card with | 0 => 0 | 1 => 2 | 2 => -26 | _ => 96) =
        (if r ≤ k then (2 : ℝ) ^ k * (Nat.choose (n - 3) (k - r) : ℝ) else 0) *
          (match r with | 0 => 0 | 1 => 2 | 2 => -26 | _ => 96) := by
      intro T hT
      have hTr : T.card = r := (Finset.mem_powersetCard.mp hT).2
      rw [hT_card T (Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1), hTr]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard, hS₀_card,
      nsmul_eq_mul, mul_assoc]
  rw [Finset.sum_congr rfl hr_sum]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rcases Nat.eq_or_lt_of_le hk1 with rfl | hk2
  · simp [polyQ, pow_succ]; ring
  · rcases Nat.eq_or_lt_of_le hk2 with rfl | hk3
    · have hch1 : Nat.choose (n - 1) 1 = n - 1 := Nat.choose_one_right _
      have hch3 : Nat.choose (n - 3) 1 = n - 3 := Nat.choose_one_right _
      simp only [Nat.reduceSubDiff, Nat.choose_self, Nat.cast_one, mul_zero,
        le_refl, ↓reduceIte, show ¬ (3 ≤ 2) by decide, hch1, hch3, polyQ]
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 3 ≤ n)]
      norm_num
      field_simp [hn1, hn2]
      ring
    · have hk3' : 3 ≤ k := hk3
      have h1k : 1 ≤ k := by omega
      have h2k : 2 ≤ k := by omega
      simp only [h1k, h2k, hk3', ↓reduceIte, polyQ]
      have hpas1 : (Nat.choose (n - 1) (k - 1) : ℝ) =
          (Nat.choose (n - 3) (k - 1) : ℝ) + 2 * (Nat.choose (n - 3) (k - 2) : ℝ) +
            (Nat.choose (n - 3) (k - 3) : ℝ) := by
        have h1 : n - 1 = (n - 3) + 1 + 1 := by omega
        have h2 : k - 1 = (k - 3) + 1 + 1 := by omega
        have h3 : k - 2 = (k - 3) + 1 := by omega
        rw [h1, h2, h3, Nat.choose_succ_succ ((n - 3) + 1), Nat.choose_succ_succ (n - 3),
          Nat.choose_succ_succ (n - 3)]
        push_cast; ring
      have habs2 : ((n : ℝ) - 1) * (Nat.choose (n - 2) (k - 2) : ℝ) =
          ((k : ℝ) - 1) * (Nat.choose (n - 1) (k - 1) : ℝ) :=
        choose_abs_sub_one (by omega) h2k
      have habs3 : ((n : ℝ) - 2) * (Nat.choose (n - 3) (k - 3) : ℝ) =
          ((k : ℝ) - 2) * (Nat.choose (n - 2) (k - 2) : ℝ) := by
        have h := choose_abs_sub_one (n := n - 1) (k := k - 1) (by omega) (by omega)
        have hcast : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        have hcast' : ((k - 1 : ℕ) : ℝ) - 1 = (k : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        simpa [hcast, hcast', show n - 1 - 2 = n - 3 by omega,
          show k - 1 - 2 = k - 3 by omega, show n - 1 - 1 = n - 2 by omega,
          show k - 1 - 1 = k - 2 by omega] using h
      have hpas2 : (Nat.choose (n - 2) (k - 2) : ℝ) =
          (Nat.choose (n - 3) (k - 2) : ℝ) + (Nat.choose (n - 3) (k - 3) : ℝ) := by
        have h := choose_sub_one_eq_add (n := n - 1) (k := k - 1) (by omega) (by omega)
        have h' : (Nat.choose (n - 2) (k - 2) : ℝ) =
            (Nat.choose (n - 3) (k - 3) : ℝ) + (Nat.choose (n - 3) (k - 2) : ℝ) := by
          simpa [show n - 1 - 1 = n - 2 by omega, show k - 1 - 1 = k - 2 by omega,
            show n - 1 - 2 = n - 3 by omega, show k - 1 - 2 = k - 3 by omega] using h
        linarith
      norm_num
      rw [pow_succ]
      field_simp [hn1, hn2]
      linear_combination -6 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * hpas1 +
        90 * ((n : ℝ) - 1) * ((n : ℝ) - 2) * hpas2 -
        90 * ((n : ℝ) - 2) * habs2 +
        180 * ((n : ℝ) - 1) * habs3 +
        180 * (((k : ℝ) - 2) * habs2)

/-- Exact three-binomial-term orbit sum of $f_{6,3}^g$ over $\mathcal{I}_k^n$ for $3 \le k$. -/
theorem sum_genHyperoctahedron_polyF63_choose {n k : ℕ} (hn : 3 ≤ n) (hk3 : 3 ≤ k)
    (g : StrictMonoEmb n 3) :
    ∑ x ∈ genHyperoctahedron n k, evalVec (embedMonotone polyF63 g) x =
      2 ^ k * (6 * (Nat.choose (n - 1) (k - 1) : ℝ) -
        90 * (Nat.choose (n - 2) (k - 2) : ℝ) +
        180 * (Nat.choose (n - 3) (k - 3) : ℝ)) := by
  rw [sum_genHyperoctahedron_polyF63 hn (by omega) g, polyQ_def]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  have habs2 : ((n : ℝ) - 1) * (Nat.choose (n - 2) (k - 2) : ℝ) =
      ((k : ℝ) - 1) * (Nat.choose (n - 1) (k - 1) : ℝ) :=
    choose_abs_sub_one (by omega) (by omega)
  have habs3 : ((n : ℝ) - 2) * (Nat.choose (n - 3) (k - 3) : ℝ) =
      ((k : ℝ) - 2) * (Nat.choose (n - 2) (k - 2) : ℝ) := by
    have h := choose_abs_sub_one (n := n - 1) (k := k - 1) (by omega) (by omega)
    have hcast : ((n - 1 : ℕ) : ℝ) - 1 = (n : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast' : ((k - 1 : ℕ) : ℝ) - 1 = (k : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    simpa [hcast, hcast', show n - 1 - 2 = n - 3 by omega,
      show k - 1 - 2 = k - 3 by omega, show n - 1 - 1 = n - 2 by omega,
      show k - 1 - 1 = k - 2 by omega] using h
  rw [pow_succ]
  field_simp [hn1, hn2]
  linear_combination 90 * ((n : ℝ) - 2) * habs2 -
    180 * ((n : ℝ) - 1) * habs3 -
    180 * (((k : ℝ) - 2) * habs2)

/-! ### 2. Harmonic Reduction on `hyperoctUnion` -/

private lemma isHomogeneous_finset_sum {j n d : ℕ} (s : Finset (Fin j →₀ ℕ))
    (F : (Fin j →₀ ℕ) → MvPolynomial (Fin n) ℝ)
    (hF : ∀ m ∈ s, (F m).IsHomogeneous d) :
    (∑ m ∈ s, F m).IsHomogeneous d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [isHomogeneous_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact IsHomogeneous.add (hF a (Finset.mem_insert_self a s))
      (ih fun m hm ↦ hF m (Finset.mem_insert_of_mem hm))

private lemma isHomogeneous_rename {j n d : ℕ} (g : Fin j → Fin n)
    {f : MvPolynomial (Fin j) ℝ} (hf : f.IsHomogeneous d) :
    (rename g f).IsHomogeneous d := by
  rw [f.as_sum, map_sum]
  refine isHomogeneous_finset_sum (j := j) (d := d) f.support
    (fun m ↦ rename g (monomial m (f.coeff m))) fun m hm ↦ ?_
  rw [rename_monomial (R := ℝ) g m (f.coeff m)]
  refine @isHomogeneous_monomial (Fin n) ℝ _ (Finsupp.mapDomain g m) (f.coeff m) d ?_
  change (Finsupp.mapDomain g m).sum (fun _ e ↦ e) = d
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; simp)]
  simpa [Finsupp.weight_apply] using hf (Finsupp.mem_support_iff.mp hm)

private lemma isHomogeneous_eval_smul {n d : ℕ} {f : MvPolynomial (Fin n) ℝ}
    (hf : f.IsHomogeneous d) (c : ℝ) (v : Fin n → ℝ) :
    eval (c • v) f = c ^ d * eval v f := by
  rw [f.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : (s.sum fun _ e ↦ e) = d := by
    have h := hf (Finsupp.mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply] using h
  simp only [eval_monomial, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow,
    Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum]
  change f.coeff s * (c ^ (s.sum fun _ e ↦ e) * ∏ x ∈ s.support, v x ^ s x) =
    c ^ d * (f.coeff s * ∏ x ∈ s.support, v x ^ s x)
  rw [hdeg]
  ring

private lemma pderiv_X_pow_apply {m : ℕ} (i j : Fin m) (k : ℕ) :
    pderiv i ((X j : MvPolynomial (Fin m) ℝ) ^ k) =
      if i = j then (k : MvPolynomial (Fin m) ℝ) * (X j : MvPolynomial (Fin m) ℝ) ^ (k - 1)
      else 0 := by
  rw [pderiv_pow, pderiv_X, Pi.single_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma mapDomain_apply_eq {α β : Type*}
    {g : α → β} (hg : Function.Injective g) (s : α →₀ ℕ) (a : α) :
    Finsupp.mapDomain g s (g a) = s a := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum_eq_single a]
  · simp
  · intro b _ hba; simp [hg.ne hba]
  · intro _; simp

private lemma mapDomain_apply_of_notMem_range {α β : Type*}
    {g : α → β} (s : α →₀ ℕ) {i : β} (hi : i ∉ Set.range g) :
    Finsupp.mapDomain g s i = 0 := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  simp [show g b ≠ i from fun h ↦ hi ⟨b, h⟩]

private lemma pderiv_rename_of_injective {j n : ℕ} {g : Fin j → Fin n} (hg : Function.Injective g)
    (a : Fin j) (f : MvPolynomial (Fin j) ℝ) :
    pderiv (g a) (rename g f) = rename g (pderiv a f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [rename_monomial, pderiv_monomial, pderiv_monomial, rename_monomial]
    have hval : (Finsupp.mapDomain g s) (g a) = s a := mapDomain_apply_eq hg s a
    by_cases ha : s a = 0
    · simp [ha, hval]
    · have hsupp : Finsupp.mapDomain g s - Finsupp.single (g a) (1 : ℕ) =
          Finsupp.mapDomain g (s - Finsupp.single a (1 : ℕ)) := by
        ext i
        by_cases hi : ∃ b : Fin j, g b = i
        · rcases hi with ⟨b, rfl⟩
          by_cases hba : b = a
          · subst hba; simp [mapDomain_apply_eq hg]
          · have hgba : g b ≠ g a := hg.ne hba
            simp [hba, hgba, mapDomain_apply_eq hg]
        · have hnot : i ∉ Set.range g := fun ⟨b, hb⟩ ↦ hi ⟨b, hb⟩
          have hga : g a ≠ i := fun h ↦ hi ⟨a, h⟩
          simp [mapDomain_apply_of_notMem_range _ hnot, hga]
      rw [hval, hsupp]
  | add p q hp hq => simp [hp, hq]

private lemma pderiv_rename_of_notMem_range {j n : ℕ} {g : Fin j → Fin n} (i : Fin n)
    (hi : i ∉ Set.range g) (f : MvPolynomial (Fin j) ℝ) :
    pderiv i (rename g f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial s c =>
    rw [rename_monomial, pderiv_monomial]
    simp [mapDomain_apply_of_notMem_range s hi]
  | add p q hp hq => simp [hp, hq]

private lemma laplacian_rename_of_injective {j n : ℕ} {g : Fin j → Fin n}
    (hg : Function.Injective g) (f : MvPolynomial (Fin j) ℝ) :
    laplacian (rename g f) = rename g (laplacian f) := by
  classical
  rw [laplacian_apply, laplacian_apply, map_sum]
  have hsplit : ∑ i : Fin n, pderiv i (pderiv i (rename g f)) =
      ∑ i ∈ (Finset.univ : Finset (Fin j)).image g, pderiv i (pderiv i (rename g f)) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
    have hi' : i ∉ Set.range g := fun ⟨a, ha⟩ ↦ hi (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    rw [pderiv_rename_of_notMem_range i hi', map_zero]
  rw [hsplit, Finset.sum_image (fun a _ b _ h ↦ hg h)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [pderiv_rename_of_injective hg, pderiv_rename_of_injective hg]

private lemma pderiv_mul_apply {m : ℕ} (i : Fin m) (f g : MvPolynomial (Fin m) ℝ) :
    pderiv i (f * g) = pderiv i f * g + f * pderiv i g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]

private lemma pderiv_ofNat_eq_zero {m : ℕ} (i : Fin m) (n : ℕ) [n.AtLeastTwo] :
    pderiv i (ofNat(n) : MvPolynomial (Fin m) ℝ) = 0 := by
  change pderiv i (C (ofNat(n) : ℝ)) = 0
  exact pderiv_C

/-- For any monotone coordinate embedding $g$, `embedMonotone polyF42 g` is a homogeneous
harmonic polynomial of degree $4$ on $\mathbb{R}^n$. -/
theorem embedMonotone_polyF42_mem_harmonicSubmodule {n : ℕ} (g : StrictMonoEmb n 2) :
    embedMonotone polyF42 g ∈ harmonicSubmodule (Fin n) ℝ 4 := by
  have hhom : polyF42.IsHomogeneous 4 := by
    rw [polyF42_eq]
    refine IsHomogeneous.add (IsHomogeneous.sub ?_ ?_) ?_
    · simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow 4
    · simpa [map_ofNat] using ((isHomogeneous_C (Fin 2) (6 : ℝ)).mul
        ((isHomogeneous_X ℝ (0 : Fin 2)).pow 2)).mul ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2)
    · simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow 4
  have hlap : laplacian polyF42 = 0 := by
    rw [laplacian_apply, Fin.sum_univ_two, polyF42_eq]
    simp only [map_add, map_sub, map_zero, Nat.cast_ofNat, pderiv_mul_apply,
      pderiv_X_pow_apply, pderiv_ofNat_eq_zero, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, mul_zero, zero_mul]
    ring
  refine mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_rename g.1 hhom, ?_⟩
  rw [embedMonotone_eq, laplacian_rename_of_injective g.2.injective, hlap, map_zero]

/-- For any monotone coordinate embedding $g$, `embedMonotone polyF63 g` is a homogeneous
harmonic polynomial of degree $6$ on $\mathbb{R}^n$. -/
theorem embedMonotone_polyF63_mem_harmonicSubmodule {n : ℕ} (g : StrictMonoEmb n 3) :
    embedMonotone polyF63 g ∈ harmonicSubmodule (Fin n) ℝ 6 := by
  have hhom : polyF63.IsHomogeneous 6 := by
    rw [polyF63_eq]
    refine IsHomogeneous.add (IsHomogeneous.sub ?_ ?_) ?_
    · simpa [map_ofNat] using (isHomogeneous_C (Fin 3) (2 : ℝ)).mul
        (IsHomogeneous.add (IsHomogeneous.add ((isHomogeneous_X ℝ (0 : Fin 3)).pow 6)
          ((isHomogeneous_X ℝ (1 : Fin 3)).pow 6)) ((isHomogeneous_X ℝ (2 : Fin 3)).pow 6))
    · have h15 : (15 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 := by
        simpa [map_ofNat] using isHomogeneous_C (Fin 3) (15 : ℝ)
      simpa using h15.mul (by
        repeat' apply IsHomogeneous.add
        all_goals simpa using ((isHomogeneous_X ℝ _).pow _).mul ((isHomogeneous_X ℝ _).pow _))
    · simpa [map_ofNat] using (((isHomogeneous_C (Fin 3) (180 : ℝ)).mul
        ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2)).mul
        ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)).mul ((isHomogeneous_X ℝ (2 : Fin 3)).pow 2)
  have hlap : laplacian polyF63 = 0 := by
    rw [laplacian_apply, Fin.sum_univ_three, polyF63_eq]
    simp only [map_add, map_sub, map_zero, Nat.cast_ofNat, pderiv_mul_apply,
      pderiv_X_pow_apply, pderiv_ofNat_eq_zero, ↓reduceIte, show (0 : Fin 3) ≠ 1 by decide,
      show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide,
      show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide, mul_zero, zero_mul]
    ring
  refine mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_rename g.1 hhom, ?_⟩
  rw [embedMonotone_eq, laplacian_rename_of_injective g.2.injective, hlap, map_zero]

/-- For any monotone coordinate embedding $g$, `embedMonotone polyF82 g` is a homogeneous
harmonic polynomial of degree $8$ on $\mathbb{R}^n$. -/
theorem embedMonotone_polyF82_mem_harmonicSubmodule {n : ℕ} (g : StrictMonoEmb n 2) :
    embedMonotone polyF82 g ∈ harmonicSubmodule (Fin n) ℝ 8 := by
  have hhom : polyF82.IsHomogeneous 8 := by
    rw [polyF82_eq]
    refine IsHomogeneous.add (IsHomogeneous.sub (IsHomogeneous.add
      (IsHomogeneous.sub ?_ ?_) ?_) ?_) ?_
    · simpa using (isHomogeneous_X ℝ (0 : Fin 2)).pow 8
    · simpa [map_ofNat] using ((isHomogeneous_C (Fin 2) (28 : ℝ)).mul
        ((isHomogeneous_X ℝ (0 : Fin 2)).pow 6)).mul ((isHomogeneous_X ℝ (1 : Fin 2)).pow 2)
    · simpa [map_ofNat] using ((isHomogeneous_C (Fin 2) (70 : ℝ)).mul
        ((isHomogeneous_X ℝ (0 : Fin 2)).pow 4)).mul ((isHomogeneous_X ℝ (1 : Fin 2)).pow 4)
    · simpa [map_ofNat] using ((isHomogeneous_C (Fin 2) (28 : ℝ)).mul
        ((isHomogeneous_X ℝ (0 : Fin 2)).pow 2)).mul ((isHomogeneous_X ℝ (1 : Fin 2)).pow 6)
    · simpa using (isHomogeneous_X ℝ (1 : Fin 2)).pow 8
  have hlap : laplacian polyF82 = 0 := by
    rw [laplacian_apply, Fin.sum_univ_two, polyF82_eq]
    simp only [map_add, map_sub, map_zero, Nat.cast_ofNat, pderiv_mul_apply,
      pderiv_X_pow_apply, pderiv_ofNat_eq_zero, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide,
      show (1 : Fin 2) ≠ 0 by decide, mul_zero, zero_mul]
    ring
  refine mem_harmonicSubmodule_iff.mpr ⟨isHomogeneous_rename g.1 hhom, ?_⟩
  rw [embedMonotone_eq, laplacian_rename_of_injective g.2.injective, hlap, map_zero]

/-- Reduction of weighted radial-homogeneous sums over `hyperoctUnion n J r` to sums over
the individual hyperoctahedra `genHyperoctahedron n k`. -/
theorem sum_hyperoctUnion_orbitWeight_hom {n s₁ d : ℕ} {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    {f : MvPolynomial (Fin n) ℝ} (hf : f.IsHomogeneous d) :
    ∑ x ∈ hyperoctUnion n J r, orbitWeight n J r w x * ‖x‖ ^ (2 * s₁) * evalVec f x =
      ∑ k ∈ J, w k * r k ^ (2 * s₁) * (r k / Real.sqrt k) ^ d *
        ∑ y ∈ genHyperoctahedron n k, evalVec f y := by
  rw [hyperoctUnion_eq, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (hJ k hk).1
    have hrk : 0 < r k := hr k hk
    have hsc : r k / Real.sqrt k ≠ 0 :=
      div_ne_zero hrk.ne' (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (by omega)))
    rw [Finset.sum_image (fun _ _ _ _ h ↦ smul_right_injective _ hsc h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [orbitWeight_apply_of_mem (fun j hj ↦ (hJ j hj).1) hr hk hy,
      norm_scaled_of_mem_genHyperoctahedron hk1 hrk hy, evalVec_def]
    have hhom := isHomogeneous_eval_smul hf (r k / Real.sqrt k) (fun i ↦ y i)
    have hsmul : (r k / Real.sqrt k) • (fun i ↦ y i) =
        fun i ↦ ((r k / Real.sqrt k) • y) i := rfl
    rw [hsmul] at hhom
    rw [hhom, ← evalVec_def]
    ring
  · intro k₁ hk₁ k₂ hk₂ hne
    exact disjoint_scaled_genHyperoctahedron (hJ k₁ hk₁).1 (hJ k₂ hk₂).1 hne
      (hr k₁ hk₁) (hr k₂ hk₂)

/-- Weighted radial-harmonic moment of `embedMonotone polyF42 g` over `hyperoctUnion n J r`. -/
theorem sum_hyperoctUnion_polyF42 {n s₁ : ℕ} (hn : 2 ≤ n) {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (g : StrictMonoEmb n 2) :
    ∑ x ∈ hyperoctUnion n J r,
        orbitWeight n J r w x * ‖x‖ ^ (2 * s₁) * evalVec (embedMonotone polyF42 g) x =
      ∑ k ∈ J, w k * (r k ^ (2 * s₁ + 4) / (k : ℝ) ^ 2) *
        (2 ^ (k + 1) * (Nat.choose (n - 1) (k - 1) : ℝ) *
          (1 - 3 * ((k : ℝ) - 1) / ((n : ℝ) - 1))) := by
  have hhom : (embedMonotone polyF42 g).IsHomogeneous 4 :=
    (mem_harmonicSubmodule_iff.mp (embedMonotone_polyF42_mem_harmonicSubmodule g)).1
  rw [sum_hyperoctUnion_orbitWeight_hom hJ hr hhom]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (hJ k hk).1
  rw [sum_genHyperoctahedron_polyF42 hn hk1 g]
  have hsq : Real.sqrt k ^ 4 = (k : ℝ) ^ 2 := by
    calc Real.sqrt k ^ 4 = (Real.sqrt k ^ 2) ^ 2 := by ring
      _ = (k : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [div_pow, hsq, pow_add]
  ring

/-- The orbit-weight coefficient
$u_k = w_k \cdot \frac{2^{k+1}}{k^3} \cdot \binom{n-1}{k-1}$ for degree-$6$ and weighted
degree-$4$ harmonic moment equations. -/
noncomputable def orbitCoeffU (n : ℕ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  w k * (2 ^ (k + 1) / (k : ℝ) ^ 3) * (Nat.choose (n - 1) (k - 1) : ℝ)

/-- Definitional unfolding of `orbitCoeffU`. -/
theorem orbitCoeffU_def (n : ℕ) (w : ℕ → ℝ) (k : ℕ) :
    orbitCoeffU n w k =
      w k * (2 ^ (k + 1) / (k : ℝ) ^ 3) * (Nat.choose (n - 1) (k - 1) : ℝ) := rfl

/-- Positivity of `orbitCoeffU n w k` whenever $1 \le k \le n$ and $0 < w_k$. -/
theorem orbitCoeffU_pos {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {w : ℕ → ℝ} (hw : 0 < w k) :
    0 < orbitCoeffU n w k := by
  rw [orbitCoeffU_def]
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hch : (0 : ℝ) < Nat.choose (n - 1) (k - 1) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  positivity

/-- Weighted radial-harmonic moment of `embedMonotone polyF63 g` over `hyperoctUnion n J r`. -/
theorem sum_hyperoctUnion_polyF63 {n s₂ : ℕ} (hn : 3 ≤ n) {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (g : StrictMonoEmb n 3) :
    ∑ x ∈ hyperoctUnion n J r,
        orbitWeight n J r w x * ‖x‖ ^ (2 * s₂) * evalVec (embedMonotone polyF63 g) x =
      ∑ k ∈ J, orbitCoeffU n w k * r k ^ (2 * s₂ + 6) * polyQ n k := by
  have hhom : (embedMonotone polyF63 g).IsHomogeneous 6 :=
    (mem_harmonicSubmodule_iff.mp (embedMonotone_polyF63_mem_harmonicSubmodule g)).1
  rw [sum_hyperoctUnion_orbitWeight_hom hJ hr hhom]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (hJ k hk).1
  rw [sum_genHyperoctahedron_polyF63 hn hk1 g, orbitCoeffU_def]
  have hsq : Real.sqrt k ^ 6 = (k : ℝ) ^ 3 := by
    calc Real.sqrt k ^ 6 = (Real.sqrt k ^ 2) ^ 3 := by ring
      _ = (k : ℝ) ^ 3 := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [div_pow, hsq, pow_add]
  ring

/-- Weighted harmonic moment of `embedMonotone polyF82 g` over `hyperoctUnion n J r`. -/
theorem sum_hyperoctUnion_polyF82 {n : ℕ} (hn : 2 ≤ n) {J : Finset ℕ}
    (hJ : ∀ k ∈ J, 1 ≤ k ∧ k ≤ n) {r w : ℕ → ℝ} (hr : ∀ k ∈ J, 0 < r k)
    (g : StrictMonoEmb n 2) :
    ∑ x ∈ hyperoctUnion n J r, orbitWeight n J r w x * evalVec (embedMonotone polyF82 g) x =
      ∑ k ∈ J, w k * (r k ^ 8 / (k : ℝ) ^ 4) *
        (2 ^ k * (2 * (Nat.choose (n - 1) (k - 1) : ℝ) +
          if 2 ≤ k then 14 * (Nat.choose (n - 2) (k - 2) : ℝ) else 0)) := by
  have hhom : (embedMonotone polyF82 g).IsHomogeneous 8 :=
    (mem_harmonicSubmodule_iff.mp (embedMonotone_polyF82_mem_harmonicSubmodule g)).1
  have h := sum_hyperoctUnion_orbitWeight_hom (s₁ := 0) (w := w) hJ hr hhom
  simp only [mul_zero, pow_zero, mul_one] at h
  rw [h]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (hJ k hk).1
  rw [sum_genHyperoctahedron_polyF82 hn hk1 g]
  have hsq : Real.sqrt k ^ 8 = (k : ℝ) ^ 4 := by
    calc Real.sqrt k ^ 8 = (Real.sqrt k ^ 2) ^ 4 := by ring
      _ = (k : ℝ) ^ 4 := by rw [Real.sq_sqrt (Nat.cast_nonneg k)]
  rw [div_pow, hsq]

/-- Harmonic moment characterization of Euclidean $t$-designs via `prop_FH`, re-exported for
hyperoctahedral orbit reductions. -/
theorem isEuclideanDesign_iff_harmonic_moment {n : ℕ} (hn : 1 ≤ n)
    (X : Finset (EuclideanSpace ℝ (Fin n))) (w : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℕ) :
    IsEuclideanDesign X w t ↔
      (∀ x ∈ X, x ≠ 0) ∧
      (∀ x ∈ X, 0 < w x) ∧
      ∀ (s₁ s : ℕ), 2 * s₁ ≤ t → 1 ≤ s → s ≤ t - 2 * s₁ →
        ∀ f ∈ harmonicSubmodule (Fin n) ℝ s,
          ∑ x ∈ X, w x * ‖x‖ ^ (2 * s₁) * evalVec f x = 0 :=
  prop_FH hn X w t

end Papers.arxiv_2406_04023
