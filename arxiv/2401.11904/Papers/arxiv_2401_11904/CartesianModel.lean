module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Boutry, Stéphane Kastenbaum, Clément
   Saintier, "Towards an Independent Version of Tarski's System of Geometry", arXiv:2401.11904,
   https://arxiv.org/abs/2401.11904, DOI: https://doi.org/10.4204/EPTCS.398.11. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_11904.Axioms
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The $n$-Dimensional Cartesian Model of Tarski's Geometry

This module formalizes Section 3.2 (`main.tex:239-279`) and the arbitrary-dimension results of
Section 3.3 (`main.tex:281-323`) of Boutry, Kastenbaum, and Saintier (`arXiv:2401.11904`).

Over any linearly ordered field `R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`) and
dimension parameter `n : ℕ` (representing `(n + 1)`-dimensional coordinate space `Fin (n + 1) → R`):

- `cartCong`: squared Euclidean norm congruence `(b - a) ⬝ᵥ (b - a) = (d - c) ⬝ᵥ (d - c)`.
- `cartBetE`, `cartRatio`, `cartBetR`, `cartBetS`, `cartBet`: the degenerate/strict split of
  betweenness matching the Coq definitions (`main.tex:259-279`), proved equivalent to Gupta's
  existential characterization `∃ k ∈ [0, 1], b - a = k • (c - a)` (`main.tex:250`).
- `ratio_bet`: the shared ratio helper lemma (`main.tex:297-299`, stated in its sharper minimal-
  hypothesis form) used to prove `A15` (`cart_betInnerTrans`) and `A7'`/`A7` (`cart_innerPasch'`,
  `cart_innerPasch`).
- `cart_segmentConstruction`: axiom `A4` over any Pythagorean ordered field (`IsPythagorean R`)
  and hence over any real closed field (`IsRealClosed R`).
- `cosine_rule` and `cart_fiveSegment`: Makarios's cosine-rule proof of axiom `A5`
  (`main.tex:305-315`).
- `cart_euclid`: Euclid's parallel postulate `A10` (`main.tex:316-321`).
- `cart_continuity_real` and `cart_continuity'_real`: second-order continuity `A11` and `A11'`
  over `ℝ` in arbitrary dimension.

All results are proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2401_11904

section VectorHelpers

/-- The squared Euclidean norm `v ⬝ᵥ v` of any coordinate vector is nonnegative. -/
theorem dotProduct_self_nonneg {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} (v : Fin m → R) : 0 ≤ v ⬝ᵥ v := by
  classical
  change 0 ≤ ∑ i : Fin m, v i * v i
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

/-- The squared Euclidean norm `v ⬝ᵥ v` vanishes iff `v = 0`. -/
theorem dotProduct_self_eq_zero {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} {v : Fin m → R} : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hsum : ∑ j : Fin m, v j * v j = 0 := h
    have hle : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ v j * v j :=
      fun j _ ↦ mul_self_nonneg (v j)
    have hi : v i * v i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hle).mp hsum i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl
    exact zero_dotProduct 0

/-- Positive definiteness of `v ⬝ᵥ v` for nonzero vectors. -/
theorem dotProduct_self_pos {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {m : ℕ} {v : Fin m → R} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nonneg v) (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

/-- The squared Euclidean norm of a vector in a Pythagorean field is a square. -/
theorem isSquare_dotProduct_self {R : Type*} [Field R] [IsPythagorean R] :
    ∀ {m : ℕ} (v : Fin m → R), IsSquare (v ⬝ᵥ v)
  | 0, _ => ⟨0, by simp [dotProduct]⟩
  | m + 1, v => by
    have hsplit : v ⬝ᵥ v =
        (fun i : Fin m ↦ v i.castSucc) ⬝ᵥ (fun i : Fin m ↦ v i.castSucc) +
        v (Fin.last m) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_castSucc, sq]
    rw [hsplit]
    obtain ⟨s, hs⟩ := isSquare_dotProduct_self (fun i : Fin m ↦ v i.castSucc)
    rw [hs, ← sq]
    exact IsPythagorean.isSquare_add_sq s (v (Fin.last m))

/-- Every vector in a Pythagorean ordered field admits a nonnegative Euclidean norm `r ≥ 0`
satisfying `r ^ 2 = v ⬝ᵥ v`. -/
theorem exists_nonneg_sq_eq_dotProduct {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [IsPythagorean R] {m : ℕ} (v : Fin m → R) :
    ∃ r : R, 0 ≤ r ∧ r ^ 2 = v ⬝ᵥ v := by
  obtain ⟨r, hr⟩ := isSquare_dotProduct_self v
  refine ⟨|r|, abs_nonneg r, ?_⟩
  rw [sq_abs, sq, ← hr]

end VectorHelpers

section CartesianDefinitions

/-- Congruence in the `(n + 1)`-dimensional Cartesian model (`cong`, `main.tex:265`):
`ab ≡ cd` iff `(b - a) ⬝ᵥ (b - a) = (d - c) ⬝ᵥ (d - c)`. -/
@[expose] def cartCong {R : Type*} [Field R] {n : ℕ} (a b c d : Fin (n + 1) → R) : Prop :=
  (b - a) ⬝ᵥ (b - a) = (d - c) ⬝ᵥ (d - c)

/-- Degenerate betweenness in the Cartesian model (`betE`, `main.tex:267`). -/
@[expose] def cartBetE {R : Type*} {n : ℕ} (a b c : Fin (n + 1) → R) : Prop :=
  (a = b ∧ b = c) ∨ a = b ∨ b = c

/-- First-nonzero-coordinate ratio of two vectors (`ratio`, `main.tex:269-271`). -/
noncomputable def cartRatio {R : Type*} [Field R] {n : ℕ} (v₁ v₂ : Fin (n + 1) → R) : R := by
  classical
  exact if h : ∃ k : Fin (n + 1), v₂ k ≠ 0 then
    v₁ (Fin.find (fun k : Fin (n + 1) ↦ v₂ k ≠ 0) h) /
      v₂ (Fin.find (fun k : Fin (n + 1) ↦ v₂ k ≠ 0) h)
  else 0

/-- Ratio associated with a triple of points (`betR`, `main.tex:273`). -/
noncomputable def cartBetR {R : Type*} [Field R] {n : ℕ} (a b c : Fin (n + 1) → R) : R :=
  cartRatio (b - a) (c - a)

/-- Strict betweenness in the Cartesian model (`betS`, `main.tex:275-276`). -/
def cartBetS {R : Type*} [Field R] [LinearOrder R] {n : ℕ} (a b c : Fin (n + 1) → R) : Prop :=
  let r := cartBetR a b c
  b - a = r • (c - a) ∧ 0 < r ∧ r < 1

/-- Betweenness in the Cartesian model (`bet`, `main.tex:278`). -/
def cartBet {R : Type*} [Field R] [LinearOrder R] {n : ℕ} (a b c : Fin (n + 1) → R) : Prop :=
  cartBetE a b c ∨ cartBetS a b c

/-- Simplified characterization of degenerate betweenness `cartBetE`. -/
theorem cartBetE_iff {R : Type*} {n : ℕ} (a b c : Fin (n + 1) → R) :
    cartBetE a b c ↔ a = b ∨ b = c := by
  constructor
  · rintro (⟨h1, _⟩ | h1 | h2)
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inr h2
  · rintro (h | h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- If `v₂ = 0`, then `cartRatio v₁ v₂ = 0`. -/
theorem cartRatio_zero_right {R : Type*} [Field R] {n : ℕ} (v₁ : Fin (n + 1) → R) :
    cartRatio v₁ (0 : Fin (n + 1) → R) = 0 := by
  classical
  have h : ¬ ∃ k : Fin (n + 1), (0 : Fin (n + 1) → R) k ≠ 0 := by
    push Not
    intro k
    rfl
  exact dite_eq_right_iff.mpr fun hex ↦ absurd hex h

/-- If `v₁ = r • v₂` and `v₂ ≠ 0`, then `cartRatio v₁ v₂ = r`. -/
theorem cartRatio_smul {R : Type*} [Field R] {n : ℕ} {v₁ v₂ : Fin (n + 1) → R} {r : R}
    (hv₂ : v₂ ≠ 0) (h : v₁ = r • v₂) : cartRatio v₁ v₂ = r := by
  classical
  have hex : ∃ k : Fin (n + 1), v₂ k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv₂ (funext hall)
  have hspec : v₂ (Fin.find (fun k : Fin (n + 1) ↦ v₂ k ≠ 0) hex) ≠ 0 :=
    Fin.find_spec (p := fun k : Fin (n + 1) ↦ v₂ k ≠ 0) hex
  change (if h' : ∃ k : Fin (n + 1), v₂ k ≠ 0 then
    v₁ (Fin.find (fun k : Fin (n + 1) ↦ v₂ k ≠ 0) h') /
      v₂ (Fin.find (fun k : Fin (n + 1) ↦ v₂ k ≠ 0) h')
    else 0) = r
  rw [dite_eq_left_of_eq_true (eq_true hex), h]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_div_cancel_right₀ r hspec

/-- Strict betweenness holds iff `b - a = k • (c - a)` for some `0 < k < 1` with `c ≠ a`. -/
theorem cartBetS_iff_exists {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (a b c : Fin (n + 1) → R) :
    cartBetS a b c ↔ ∃ k : R, 0 < k ∧ k < 1 ∧ c ≠ a ∧ b - a = k • (c - a) := by
  constructor
  · rintro ⟨hba, hpos, hlt⟩
    refine ⟨cartBetR a b c, hpos, hlt, ?_, hba⟩
    intro hca
    have hzero : c - a = 0 := sub_eq_zero.mpr hca
    have hr0 : cartBetR a b c = 0 := by
      change cartRatio (b - a) (c - a) = 0
      rw [hzero]
      exact cartRatio_zero_right (b - a)
    linarith
  · rintro ⟨k, hk0, hk1, hca, hba⟩
    have hne : c - a ≠ 0 := sub_ne_zero.mpr hca
    have hr : cartBetR a b c = k := cartRatio_smul hne hba
    exact ⟨by simpa [hr] using hba, by simpa [hr] using hk0, by simpa [hr] using hk1⟩

/-- Equivalence of `cartBet` with Gupta's existential characterization (`main.tex:250-254`):
`cartBet a b c ↔ ∃ k : R, 0 ≤ k ∧ k ≤ 1 ∧ b - a = k • (c - a)`. -/
theorem cartBet_iff_exists {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    (a b c : Fin (n + 1) → R) :
    cartBet a b c ↔ ∃ k : R, 0 ≤ k ∧ k ≤ 1 ∧ b - a = k • (c - a) := by
  constructor
  · rintro (he | hs)
    · rw [cartBetE_iff] at he
      rcases he with rfl | rfl
      · exact ⟨0, le_rfl, zero_le_one, by simp⟩
      · exact ⟨1, zero_le_one, le_rfl, by simp⟩
    · obtain ⟨k, hk0, hk1, _, hba⟩ := (cartBetS_iff_exists a b c).mp hs
      exact ⟨k, hk0.le, hk1.le, hba⟩
  · rintro ⟨k, hk0, hk1, hba⟩
    by_cases hkzero : k = 0
    · left
      rw [cartBetE_iff]
      left
      rw [hkzero, zero_smul] at hba
      exact (sub_eq_zero.mp hba).symm
    · by_cases hkone : k = 1
      · left
        rw [cartBetE_iff]
        right
        rw [hkone, one_smul] at hba
        exact sub_left_inj.mp hba
      · by_cases hca : c = a
        · left
          rw [cartBetE_iff]
          left
          rw [hca, sub_self, smul_zero] at hba
          exact (sub_eq_zero.mp hba).symm
        · right
          rw [cartBetS_iff_exists]
          exact ⟨k, lt_of_le_of_ne hk0 (Ne.symm hkzero), lt_of_le_of_ne hk1 hkone, hca, hba⟩

/-- Strict betweenness implies the three points are pairwise distinct. -/
theorem cartBetS_ne {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}
    {a b c : Fin (n + 1) → R} (h : cartBetS a b c) :
    a ≠ b ∧ b ≠ c ∧ a ≠ c := by
  obtain ⟨k, hk0, hk1, hca, hba⟩ := (cartBetS_iff_exists a b c).mp h
  have hne : c - a ≠ 0 := sub_ne_zero.mpr hca
  refine ⟨?_, ?_, hca.symm⟩
  · intro hab
    have h0 : k • (c - a) = 0 := by rw [← hba, hab, sub_self]
    rcases smul_eq_zero.mp h0 with hk | hca0
    · linarith
    · exact hne hca0
  · intro hbc
    have h1 : (1 - k) • (c - a) = 0 := by
      rw [sub_smul, one_smul, ← hba, hbc, sub_self]
    rcases smul_eq_zero.mp h1 with hk | hca0
    · linarith
    · exact hne hca0

/-- Non-degenerate betweenness (`a ≠ b` and `b ≠ c`) is equivalent to `cartBetS`. -/
theorem cartBetS_of_cartBet_ne {R : Type*} [Field R] [LinearOrder R] {n : ℕ}
    {a b c : Fin (n + 1) → R} (h : cartBet a b c) (hab : a ≠ b) (hbc : b ≠ c) :
    cartBetS a b c := by
  rcases h with he | hs
  · rw [cartBetE_iff] at he
    rcases he with rfl | rfl
    · exact absurd rfl hab
    · exact absurd rfl hbc
  · exact hs

/-- `cartBetS` directly implies `cartBet`. -/
theorem cartBet_of_cartBetS {R : Type*} [Field R] [LinearOrder R] {n : ℕ}
    {a b c : Fin (n + 1) → R} (h : cartBetS a b c) : cartBet a b c :=
  Or.inr h

/-- `cartBetE` directly implies `cartBet`. -/
theorem cartBet_of_cartBetE {R : Type*} [Field R] [LinearOrder R] {n : ℕ}
    {a b c : Fin (n + 1) → R} (h : cartBetE a b c) : cartBet a b c :=
  Or.inl h

/-- Direct unfolding of `cartBetS` into its defining conjuncts. -/
theorem cartBetS_iff {R : Type*} [Field R] [LinearOrder R] {n : ℕ}
    (a b c : Fin (n + 1) → R) :
    cartBetS a b c ↔
      b - a = cartBetR a b c • (c - a) ∧ 0 < cartBetR a b c ∧ cartBetR a b c < 1 :=
  Iff.rfl

/-- Direct characterization of `cartBet` as `cartBetE ∨ cartBetS`. -/
theorem cartBet_iff {R : Type*} [Field R] [LinearOrder R] {n : ℕ}
    (a b c : Fin (n + 1) → R) :
    cartBet a b c ↔ cartBetE a b c ∨ cartBetS a b c :=
  Iff.rfl

end CartesianDefinitions

section CartesianBasicAxioms

/-- Axiom `A0` in the Cartesian model (`main.tex:285`). -/
theorem cart_pointEqDec {R : Type*} {n : ℕ} : PointEqDec (Fin (n + 1) → R) :=
  fun x y ↦ eq_or_ne x y

/-- Axiom `A1` (symmetry of congruence) in the Cartesian model (`main.tex:284`). -/
theorem cart_congSymm {R : Type*} [Field R] {n : ℕ} :
    CongSymm (cartCong (R := R) (n := n)) := by
  intro a b
  have hba : a - b = -(b - a) := (neg_sub b a).symm
  change (b - a) ⬝ᵥ (b - a) = (a - b) ⬝ᵥ (a - b)
  rw [hba, neg_dotProduct_neg]

/-- Axiom `A2` (pseudo-transitivity) in the Cartesian model. -/
theorem cart_congPseudoTrans {R : Type*} [Field R] {n : ℕ} :
    CongPseudoTrans (cartCong (R := R) (n := n)) :=
  fun _ _ _ _ _ _ h1 h2 ↦ h1.symm.trans h2

/-- Axiom `A2'` (Gupta's pseudo-transitivity) in the Cartesian model (`main.tex:284`). -/
theorem cart_congPseudoTrans' {R : Type*} [Field R] {n : ℕ} :
    CongPseudoTrans' (cartCong (R := R) (n := n)) :=
  fun _ _ _ _ _ _ h1 h2 ↦ h1.trans h2.symm

/-- The Euclidean cosine rule in `Fin m → R` (`main.tex:308`). -/
theorem cosine_rule {R : Type*} [Field R] {m : ℕ} (a b c : Fin m → R) :
    (c - b) ⬝ᵥ (c - b) =
      (c - a) ⬝ᵥ (c - a) + (b - a) ⬝ᵥ (b - a) - 2 * ((b - a) ⬝ᵥ (c - a)) := by
  have hcb : c - b = (c - a) - (b - a) := by abel
  calc
    (c - b) ⬝ᵥ (c - b) = ((c - a) - (b - a)) ⬝ᵥ ((c - a) - (b - a)) := by rw [hcb]
    _ = (c - a) ⬝ᵥ (c - a) - (c - a) ⬝ᵥ (b - a) -
          ((b - a) ⬝ᵥ (c - a) - (b - a) ⬝ᵥ (b - a)) := by
      rw [sub_dotProduct, dotProduct_sub (c - a) (c - a) (b - a),
        dotProduct_sub (b - a) (c - a) (b - a)]
    _ = (c - a) ⬝ᵥ (c - a) + (b - a) ⬝ᵥ (b - a) - 2 * ((b - a) ⬝ᵥ (c - a)) := by
      rw [dotProduct_comm (c - a) (b - a)]
      ring

end CartesianBasicAxioms

section CartesianArbitraryDimAxioms

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {n : ℕ}

/-- Axiom `A3` (identity of congruence) in the Cartesian model (`main.tex:284`). -/
theorem cart_congId : CongId (cartCong (R := R) (n := n)) := by
  intro a b c h
  have h0 : (b - a) ⬝ᵥ (b - a) = 0 := by
    simpa [cartCong, sub_self, zero_dotProduct] using h
  exact (sub_eq_zero.mp (dotProduct_self_eq_zero.mp h0)).symm

/-- Axiom `A14` (symmetry of betweenness) in the Cartesian model (`main.tex:284`). -/
theorem cart_betSymm : BetSymm (cartBet (R := R) (n := n)) := by
  intro a b c h
  rw [cartBet_iff_exists] at h ⊢
  obtain ⟨k, hk0, hk1, hba⟩ := h
  refine ⟨1 - k, sub_nonneg.mpr hk1, by linarith, ?_⟩
  funext i
  have hi : b i - a i = k * (c i - a i) := congr_fun hba i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- Axiom `A6` (identity of betweenness) in the Cartesian model. -/
theorem cart_betId : BetId (cartBet (R := R) (n := n)) := by
  intro a b h
  rw [cartBet_iff_exists] at h
  obtain ⟨k, _, _, hba⟩ := h
  rw [sub_self, smul_zero] at hba
  exact (sub_eq_zero.mp hba).symm

/-- The shared ratio helper lemma (`Lemma ratio_bet`, `main.tex:297-299`), generalized by omitting
the redundant positivity/unit-interval bounds on `k₁, k₂` that follow automatically from
`0 < k₃ < k₁ + k₂ - k₁ * k₂`. -/
theorem ratio_bet (a b c : Fin (n + 1) → R) {k₁ k₂ k₃ : R}
    (hk₃ : 0 < k₃) (hk₃' : k₃ < k₁ + k₂ - k₁ * k₂)
    (h : b - a = ((k₁ + k₂ - k₁ * k₂) / k₃)⁻¹ • (c - a)) :
    cartBet a b c := by
  have hdenom : 0 < k₁ + k₂ - k₁ * k₂ := lt_trans hk₃ hk₃'
  have hinv_eq : ((k₁ + k₂ - k₁ * k₂) / k₃)⁻¹ = k₃ / (k₁ + k₂ - k₁ * k₂) :=
    inv_div (k₁ + k₂ - k₁ * k₂) k₃
  rw [cartBet_iff_exists]
  refine ⟨k₃ / (k₁ + k₂ - k₁ * k₂), (div_pos hk₃ hdenom).le,
    (div_le_one hdenom).mpr hk₃'.le, ?_⟩
  rwa [← hinv_eq]

/-- Axiom `A15` (betweenness inner transitivity) in the Cartesian model, proved via `ratio_bet`
(`main.tex:288-290`). -/
theorem cart_betInnerTrans : BetInnerTrans (cartBet (R := R) (n := n)) := by
  intro a b c d habd hbcd
  by_cases hab : a = b
  · exact cartBet_of_cartBetE ((cartBetE_iff a b c).mpr (Or.inl hab))
  · by_cases hbc : b = c
    · exact cartBet_of_cartBetE ((cartBetE_iff a b c).mpr (Or.inr hbc))
    · by_cases hbd : b = d
      · subst hbd
        exact absurd (cart_betId b c hbcd) hbc
      · by_cases hcd : c = d
        · subst hcd; exact habd
        · have hs1 : cartBetS a b d := cartBetS_of_cartBet_ne habd hab hbd
          have hs2 : cartBetS b c d := cartBetS_of_cartBet_ne hbcd hbc hcd
          obtain ⟨k₁, hk₁0, hk₁1, _, h1⟩ := (cartBetS_iff_exists a b d).mp hs1
          obtain ⟨k₂, hk₂0, _, _, h2⟩ := (cartBetS_iff_exists b c d).mp hs2
          have hlt : k₁ < k₁ + k₂ - k₁ * k₂ := by
            have : 0 < (1 - k₁) * k₂ := mul_pos (sub_pos.mpr hk₁1) hk₂0
            linarith
          have hdenom_ne : k₁ + k₂ - k₁ * k₂ ≠ 0 := by linarith
          apply ratio_bet a b c (k₁ := k₁) (k₂ := k₂) (k₃ := k₁) hk₁0 hlt
          funext i
          have h1i : b i - a i = k₁ * (d i - a i) := congr_fun h1 i
          have h2i : c i - b i = k₂ * (d i - b i) := congr_fun h2 i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [inv_div]
          have hca : c i - a i = (k₁ + k₂ - k₁ * k₂) * (d i - a i) := by
            have hdb : d i - b i = (1 - k₁) * (d i - a i) := by linarith
            have : c i - a i = (b i - a i) + (c i - b i) := by ring
            rw [this, h1i, h2i, hdb]
            ring
          rw [hca, h1i]
          field_simp [hdenom_ne]

/-- Axiom `A7` (inner Pasch) in the Cartesian model, proved via `ratio_bet`
(`main.tex:291-294`). -/
theorem cart_innerPasch : InnerPasch (cartBet (R := R) (n := n)) := by
  intro a b c p q hapc hbqc
  by_cases hap : a = p
  · subst hap
    exact ⟨a, cartBet_of_cartBetE ((cartBetE_iff a a b).mpr (Or.inl rfl)),
      cartBet_of_cartBetE ((cartBetE_iff q a a).mpr (Or.inr rfl))⟩
  · by_cases hpc : p = c
    · subst hpc
      exact ⟨q, cart_betSymm b q p hbqc,
        cartBet_of_cartBetE ((cartBetE_iff q q a).mpr (Or.inl rfl))⟩
    · by_cases hbq : b = q
      · subst hbq
        exact ⟨b, cartBet_of_cartBetE ((cartBetE_iff p b b).mpr (Or.inr rfl)),
          cartBet_of_cartBetE ((cartBetE_iff b b a).mpr (Or.inl rfl))⟩
      · by_cases hqc : q = c
        · subst hqc
          exact ⟨p, cartBet_of_cartBetE ((cartBetE_iff p p b).mpr (Or.inl rfl)),
            cart_betSymm a p q hapc⟩
        · have hs1 : cartBetS a p c := cartBetS_of_cartBet_ne hapc hap hpc
          have hs2 : cartBetS b q c := cartBetS_of_cartBet_ne hbqc hbq hqc
          obtain ⟨k₁, hk₁0, hk₁1, _, h1⟩ := (cartBetS_iff_exists a p c).mp hs1
          obtain ⟨k₂, hk₂0, hk₂1, _, h2⟩ := (cartBetS_iff_exists b q c).mp hs2
          have hdenom : 0 < k₁ + k₂ - k₁ * k₂ := by
            have : 0 < (1 - k₁) * k₂ := mul_pos (sub_pos.mpr hk₁1) hk₂0
            linarith
          have hdenom_ne : k₁ + k₂ - k₁ * k₂ ≠ 0 := ne_of_gt hdenom
          set k₃ := k₁ * (1 - k₂)
          set k₄ := k₂ * (1 - k₁)
          have hk₃0 : 0 < k₃ := mul_pos hk₁0 (sub_pos.mpr hk₂1)
          have hk₄0 : 0 < k₄ := mul_pos hk₂0 (sub_pos.mpr hk₁1)
          have hk₃lt : k₃ < k₁ + k₂ - k₁ * k₂ := by
            have : k₁ + k₂ - k₁ * k₂ - k₃ = k₂ := by simp only [k₃]; ring
            linarith
          have hk₄lt : k₄ < k₁ + k₂ - k₁ * k₂ := by
            have : k₁ + k₂ - k₁ * k₂ - k₄ = k₁ := by simp only [k₄]; ring
            linarith
          let x : Fin (n + 1) → R := p + ((k₁ + k₂ - k₁ * k₂) / k₃)⁻¹ • (b - p)
          refine ⟨x, ?_, ?_⟩
          · apply ratio_bet p x b (k₁ := k₁) (k₂ := k₂) (k₃ := k₃) hk₃0 hk₃lt
            simp [x]
          · apply ratio_bet q x a (k₁ := k₁) (k₂ := k₂) (k₃ := k₄) hk₄0 hk₄lt
            funext i
            have h1i : p i - a i = k₁ * (c i - a i) := congr_fun h1 i
            have h2i : q i - b i = k₂ * (c i - b i) := congr_fun h2 i
            simp only [x, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, inv_div]
            have hpi : p i = (1 - k₁) * a i + k₁ * c i := by linarith
            have hqi : q i = (1 - k₂) * b i + k₂ * c i := by linarith
            rw [hpi, hqi]
            simp only [k₃, k₄]
            field_simp [hdenom_ne]
            ring

/-- Axiom `A7'` (non-degenerate inner Pasch) in the Cartesian model (`main.tex:291-294`). -/
theorem cart_innerPasch' : InnerPasch' (cartBet (R := R) (n := n)) :=
  innerPasch'_of_innerPasch cart_innerPasch

/-- Axiom `A4` (segment construction) in the Cartesian model over any Pythagorean ordered field
(`main.tex:201,303`). -/
theorem cart_segmentConstruction [IsPythagorean R] :
    SegmentConstruction (cartBet (R := R) (n := n)) (cartCong (R := R) (n := n)) := by
  intro a b c d
  obtain ⟨rCD, hrCD0, hrCD2⟩ := exists_nonneg_sq_eq_dotProduct (d - c)
  by_cases hab : a = b
  · let e : Fin (n + 1) → R := b + rCD • Pi.single (0 : Fin (n + 1)) (1 : R)
    refine ⟨e, cartBet_of_cartBetE ((cartBetE_iff a b e).mpr (Or.inl hab)), ?_⟩
    change (e - b) ⬝ᵥ (e - b) = (d - c) ⬝ᵥ (d - c)
    have heb : e - b = rCD • Pi.single (0 : Fin (n + 1)) (1 : R) := by simp [e]
    rw [heb, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_single_one, Pi.single_eq_same, mul_one, ← sq, hrCD2]
  · obtain ⟨rAB, hrAB0, hrAB2⟩ := exists_nonneg_sq_eq_dotProduct (b - a)
    have hABpos : 0 < (b - a) ⬝ᵥ (b - a) := dotProduct_self_pos (sub_ne_zero.mpr (Ne.symm hab))
    have hrABpos : 0 < rAB := by
      rcases eq_or_lt_of_le hrAB0 with h0 | hpos
      · exfalso
        rw [← h0, zero_pow (by decide : 2 ≠ 0)] at hrAB2
        linarith
      · exact hpos
    have hrABne : rAB ≠ 0 := ne_of_gt hrABpos
    set t := rCD / rAB
    have ht0 : 0 ≤ t := div_nonneg hrCD0 hrAB0
    let e : Fin (n + 1) → R := b + t • (b - a)
    refine ⟨e, ?_, ?_⟩
    · rw [cartBet_iff_exists]
      have h1t : 0 < 1 + t := by linarith
      refine ⟨(1 + t)⁻¹, (inv_pos.mpr h1t).le, inv_le_one_of_one_le₀ (by linarith), ?_⟩
      funext i
      simp only [e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      have hne : 1 + t ≠ 0 := ne_of_gt h1t
      field_simp [hne]
      ring
    · change (e - b) ⬝ᵥ (e - b) = (d - c) ⬝ᵥ (d - c)
      have heb : e - b = t • (b - a) := by simp [e]
      rw [heb, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← hrAB2, ← hrCD2]
      simp only [t]
      field_simp [hrABne]

/-- Axiom `A4` in the Cartesian model over any real closed field (`main.tex:216-218`). -/
theorem cart_segmentConstruction_of_isRealClosed [IsRealClosed R] :
    SegmentConstruction (cartBet (R := R) (n := n)) (cartCong (R := R) (n := n)) := by
  have : IsPythagorean R := isPythagorean_of_isRealClosed R
  exact cart_segmentConstruction

/-- Axiom `A5` (five-segment axiom) in the Cartesian model, following Makarios's cosine-rule
proof (`main.tex:305-315`). -/
theorem cart_fiveSegment :
    FiveSegment (cartBet (R := R) (n := n)) (cartCong (R := R) (n := n)) := by
  intro a b c d a' b' c' d' hab hbc had hbd hbet hbet' hne
  have hne' : a' ≠ b' := by
    intro h
    subst h
    exact hne (cart_congId a b a' hab)
  obtain ⟨k, hk0, hk1, hba⟩ := (cartBet_iff_exists a b c).mp hbet
  obtain ⟨k', hk'0, hk'1, hba'⟩ := (cartBet_iff_exists a' b' c').mp hbet'
  have hkpos : 0 < k := by
    rcases eq_or_lt_of_le hk0 with h0 | hp
    · exfalso
      rw [← h0, zero_smul] at hba
      exact hne (sub_eq_zero.mp hba).symm
    · exact hp
  have hk'pos : 0 < k' := by
    rcases eq_or_lt_of_le hk'0 with h0 | hp
    · exfalso
      rw [← h0, zero_smul] at hba'
      exact hne' (sub_eq_zero.mp hba').symm
    · exact hp
  set t := k⁻¹ - 1
  set t' := k'⁻¹ - 1
  have ht0 : 0 ≤ t := sub_nonneg.mpr (one_le_inv₀ hkpos |>.mpr hk1)
  have ht'0 : 0 ≤ t' := sub_nonneg.mpr (one_le_inv₀ hk'pos |>.mpr hk'1)
  have hcb : c - b = t • (b - a) := by
    funext i
    have hi : b i - a i = k * (c i - a i) := congr_fun hba i
    have hkne : k ≠ 0 := ne_of_gt hkpos
    simp only [t, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hci : c i - a i = k⁻¹ * (b i - a i) := by
      rw [hi, ← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
    linarith
  have hcb' : c' - b' = t' • (b' - a') := by
    funext i
    have hi : b' i - a' i = k' * (c' i - a' i) := congr_fun hba' i
    have hkne' : k' ≠ 0 := ne_of_gt hk'pos
    simp only [t', Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hci : c' i - a' i = k'⁻¹ * (b' i - a' i) := by
      rw [hi, ← mul_assoc, inv_mul_cancel₀ hkne', one_mul]
    linarith
  have hABpos : 0 < (b - a) ⬝ᵥ (b - a) := dotProduct_self_pos (sub_ne_zero.mpr (Ne.symm hne))
  have htt' : t = t' := by
    have h1 : t ^ 2 * ((b - a) ⬝ᵥ (b - a)) = t' ^ 2 * ((b - a) ⬝ᵥ (b - a)) := by
      have hl : (c - b) ⬝ᵥ (c - b) = t ^ 2 * ((b - a) ⬝ᵥ (b - a)) := by
        rw [hcb, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
      have hr : (c' - b') ⬝ᵥ (c' - b') = t' ^ 2 * ((b' - a') ⬝ᵥ (b' - a')) := by
        rw [hcb', smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]
      have hhab : (b - a) ⬝ᵥ (b - a) = (b' - a') ⬝ᵥ (b' - a') := hab
      have hhbc : (c - b) ⬝ᵥ (c - b) = (c' - b') ⬝ᵥ (c' - b') := hbc
      rw [← hl, hhbc, hr, ← hhab]
    have hsq : t ^ 2 = t' ^ 2 := mul_right_cancel₀ (ne_of_gt hABpos) h1
    have hdiff : (t - t') * (t + t') = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hsub | hadd
    · linarith
    · linarith
  -- Apply the cosine rule to triangles `ABD` and `A'B'D'` (at vertices `B`, `B'`).
  have hcos1 := cosine_rule b a d
  have hcos1' := cosine_rule b' a' d'
  have hdot_ab_db : (a - b) ⬝ᵥ (d - b) = (a' - b') ⬝ᵥ (d' - b') := by
    have h1 : (a - b) ⬝ᵥ (a - b) = (a' - b') ⬝ᵥ (a' - b') := by
      have := hab
      change (b - a) ⬝ᵥ (b - a) = (b' - a') ⬝ᵥ (b' - a') at this
      rw [show a - b = -(b - a) by abel, show a' - b' = -(b' - a') by abel,
        neg_dotProduct_neg, neg_dotProduct_neg]
      exact this
    have h2 : (d - a) ⬝ᵥ (d - a) = (d' - a') ⬝ᵥ (d' - a') := had
    have h3 : (d - b) ⬝ᵥ (d - b) = (d' - b') ⬝ᵥ (d' - b') := hbd
    linarith
  have hdot_cb_db : (c - b) ⬝ᵥ (d - b) = (c' - b') ⬝ᵥ (d' - b') := by
    rw [hcb, hcb', smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, htt']
    have hneg : (b - a) ⬝ᵥ (d - b) = (b' - a') ⬝ᵥ (d' - b') := by
      rw [show b - a = -(a - b) by abel, show b' - a' = -(a' - b') by abel,
        neg_dotProduct, neg_dotProduct]
      linarith
    rw [hneg]
  -- Apply the cosine rule to triangles `BCD` and `B'C'D'` (at vertices `B`, `B'`).
  have hcos2 := cosine_rule b c d
  have hcos2' := cosine_rule b' c' d'
  change (d - c) ⬝ᵥ (d - c) = (d' - c') ⬝ᵥ (d' - c')
  have hhbc : (c - b) ⬝ᵥ (c - b) = (c' - b') ⬝ᵥ (c' - b') := hbc
  have hhbd : (d - b) ⬝ᵥ (d - b) = (d' - b') ⬝ᵥ (d' - b') := hbd
  linarith

/-- Axiom `A10` (Euclid's parallel postulate) in the `(n + 1)`-dimensional Cartesian model
(`main.tex:316-321`). -/
theorem cart_euclid : EuclidAxiom (cartBet (R := R) (n := n)) := by
  intro a b c d t hadt hbdc had
  obtain ⟨k₁, hk₁0, hk₁1, hda⟩ := (cartBet_iff_exists a d t).mp hadt
  obtain ⟨k₂, hk₂0, hk₂1, hdb⟩ := (cartBet_iff_exists b d c).mp hbdc
  have hk₁pos : 0 < k₁ := by
    rcases eq_or_lt_of_le hk₁0 with h0 | hp
    · exfalso
      rw [← h0, zero_smul] at hda
      exact had (sub_eq_zero.mp hda).symm
    · exact hp
  have hk₁ne : k₁ ≠ 0 := ne_of_gt hk₁pos
  let x : Fin (n + 1) → R := a + k₁⁻¹ • (b - a)
  let y : Fin (n + 1) → R := a + k₁⁻¹ • (c - a)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · rw [cartBet_iff_exists]
    refine ⟨k₁, hk₁0, hk₁1, ?_⟩
    funext i
    simp only [x, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hk₁ne]
    ring
  · rw [cartBet_iff_exists]
    refine ⟨k₁, hk₁0, hk₁1, ?_⟩
    funext i
    simp only [y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hk₁ne]
    ring
  · rw [cartBet_iff_exists]
    refine ⟨k₂, hk₂0, hk₂1, ?_⟩
    funext i
    have h1i : d i - a i = k₁ * (t i - a i) := congr_fun hda i
    have h2i : d i - b i = k₂ * (c i - b i) := congr_fun hdb i
    simp only [x, y, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hti : t i - a i = k₁⁻¹ * (d i - a i) := by
      rw [h1i, ← mul_assoc, inv_mul_cancel₀ hk₁ne, one_mul]
    have htx : t i - (a i + k₁⁻¹ * (b i - a i)) = k₁⁻¹ * (d i - b i) := by
      have : t i - (a i + k₁⁻¹ * (b i - a i)) = (t i - a i) - k₁⁻¹ * (b i - a i) := by ring
      rw [this, hti]
      ring
    rw [htx, h2i]
    ring

end CartesianArbitraryDimAxioms

section CartesianContinuityReal

/-- Axiom `A11` (second-order continuity) holds in the `(n + 1)`-dimensional Cartesian model over
`ℝ`. -/
theorem cart_continuity_real {n : ℕ} :
    ContinuityAxiom (cartBet (R := ℝ) (n := n)) := by
  intro Ξ Υ ⟨a, ha⟩
  by_cases hΞ : ∃ x, Ξ x
  · by_cases hΥ : ∃ y, Υ y
    · obtain ⟨y₀, hy₀⟩ := hΥ
      by_cases hall : ∀ x, Ξ x → x = a
      · refine ⟨a, fun x y hx _ ↦ ?_⟩
        rw [hall x hx]
        exact cartBet_of_cartBetE ((cartBetE_iff a a y).mpr (Or.inl rfl))
      · push Not at hall
        obtain ⟨x₁, hx₁, hx₁ne⟩ := hall
        let v : Fin (n + 1) → ℝ := x₁ - a
        have hvne : v ≠ 0 := sub_ne_zero.mpr hx₁ne
        have hy_param : ∀ y, Υ y → ∃ t : ℝ, 1 ≤ t ∧ y - a = t • v := by
          intro y hy
          obtain ⟨k, hk0, hk1, hba⟩ := (cartBet_iff_exists a x₁ y).mp (ha x₁ y hx₁ hy)
          have hkpos : 0 < k := by
            rcases eq_or_lt_of_le hk0 with h0 | hp
            · exfalso
              rw [← h0, zero_smul] at hba
              exact hx₁ne (sub_eq_zero.mp hba)
            · exact hp
          refine ⟨k⁻¹, one_le_inv₀ hkpos |>.mpr hk1, ?_⟩
          have hkne : k ≠ 0 := ne_of_gt hkpos
          funext i
          have hi : v i = k * (y i - a i) := congr_fun hba i
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          rw [hi, ← mul_assoc, inv_mul_cancel₀ hkne, one_mul]
        obtain ⟨ty₀, hty₀1, hty₀⟩ := hy_param y₀ hy₀
        have hx_param : ∀ x, Ξ x → ∃ s : ℝ, 0 ≤ s ∧ x - a = s • v := by
          intro x hx
          obtain ⟨r, hr0, _, hba⟩ := (cartBet_iff_exists a x y₀).mp (ha x y₀ hx hy₀)
          refine ⟨r * ty₀, mul_nonneg hr0 (by linarith), ?_⟩
          rw [hba, hty₀, smul_smul]
        have hsmul_inj : ∀ {s t : ℝ}, s • v = t • v → s = t := by
          intro s t hst
          have h0 : (s - t) • v = 0 := by rw [sub_smul, hst, sub_self]
          rcases smul_eq_zero.mp h0 with hst0 | hv0
          · linarith
          · exact absurd hv0 hvne
        have hle_param : ∀ x y (s t : ℝ), Ξ x → Υ y → x - a = s • v → y - a = t • v → s ≤ t := by
          intro x y s t hx hy hs ht
          obtain ⟨r, _, hr1, hba⟩ := (cartBet_iff_exists a x y).mp (ha x y hx hy)
          have hst : s = r * t := hsmul_inj (by rw [← hs, hba, ht, smul_smul])
          have ht0 : 0 ≤ t := by
            obtain ⟨t', ht'1, ht'⟩ := hy_param y hy
            have := hsmul_inj (ht.symm.trans ht')
            linarith
          rw [hst]
          nlinarith
        let S : Set ℝ := { s : ℝ | ∃ x, Ξ x ∧ x - a = s • v }
        have hSne : S.Nonempty := ⟨1, x₁, hx₁, by simp [v]⟩
        have hSbdd : BddAbove S := by
          refine ⟨ty₀, fun s hs ↦ ?_⟩
          obtain ⟨x, hx, hxa⟩ := hs
          exact hle_param x y₀ s ty₀ hx hy₀ hxa hty₀
        let tStar : ℝ := sSup S
        refine ⟨a + tStar • v, fun x y hx hy ↦ ?_⟩
        obtain ⟨s, _, hs⟩ := hx_param x hx
        obtain ⟨t, _, ht⟩ := hy_param y hy
        have hs_le : s ≤ tStar := le_csSup hSbdd ⟨x, hx, hs⟩
        have ht_ge : tStar ≤ t := csSup_le hSne fun u ⟨x', hx', hx'a⟩ ↦
          hle_param x' y u t hx' hy hx'a ht
        rw [cartBet_iff_exists]
        by_cases hst : s = t
        · refine ⟨(0 : ℝ), le_rfl, zero_le_one, ?_⟩
          have htStar : tStar = s := le_antisymm (hst ▸ ht_ge) hs_le
          funext i
          have hsi : x i - a i = s * v i := congr_fun hs i
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_mul, htStar]
          linarith
        · have hlt : s < t := lt_of_le_of_ne (hs_le.trans ht_ge) hst
          have hts : 0 < t - s := sub_pos.mpr hlt
          refine ⟨(tStar - s) / (t - s), div_nonneg (sub_nonneg.mpr hs_le) hts.le,
            (div_le_one hts).mpr (by linarith), ?_⟩
          funext i
          have hsi : x i - a i = s * v i := congr_fun hs i
          have hti : y i - a i = t * v i := congr_fun ht i
          have hne : t - s ≠ 0 := ne_of_gt hts
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hxi : x i = a i + s * v i := by linarith
          have hyi : y i = a i + t * v i := by linarith
          rw [hxi, hyi]
          field_simp [hne]
          ring
    · exact ⟨0, fun _ y _ hy ↦ absurd ⟨y, hy⟩ hΥ⟩
  · exact ⟨0, fun x _ hx _ ↦ absurd ⟨x, hx⟩ hΞ⟩

/-- Axiom `A11'` holds in the `(n + 1)`-dimensional Cartesian model over `ℝ`. -/
theorem cart_continuity'_real {n : ℕ} :
    ContinuityAxiom' (cartBet (R := ℝ) (n := n)) :=
  (continuity_iff_continuity'
    (fun a b ↦ cartBet_of_cartBetE ((cartBetE_iff a a b).mpr (Or.inl rfl)))
    (fun a b ↦ cartBet_of_cartBetE ((cartBetE_iff a b b).mpr (Or.inr rfl)))).mp
    cart_continuity_real

end CartesianContinuityReal

end Papers.arxiv_2401_11904
