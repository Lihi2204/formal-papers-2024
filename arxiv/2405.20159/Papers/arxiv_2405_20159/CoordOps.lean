module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v1,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.Defs

import Mathlib.Data.Finsupp.SMul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\mathcal{M}_T$-Coordinate Operations, Support Bounds, and Euclidean Preprocessing

This module sets up the finitely supported $\mathcal{M}_T$-coordinate representation `MTCoords`,
coordinate-level implementations of the symmetries and curve constructors from Section 3.3, the
coordinate support bound `BoundedMTCoords` together with finite support cardinality bounds and
`coordSpan` bounds for `discrepancy`, and the constructive Euclidean $\mathrm{SL}(2, \mathbb{Z})$
preprocessing `euclidSL2` / `preprocessSL2` for Section 5 of Siki Wang and Helen Wong,
*Fast Algorithm for Multiplication on the Skein Algebra of One-hole Torus* (`arXiv:2405.20159v1`).

## Main declarations

* `Papers.arxiv_2405_20159.MTCoords`, `Papers.arxiv_2405_20159.evalMT`:
  finitely supported $\mathcal{M}_T$-coordinates and evaluation into `PuncturedTorusSkein R A`.
* `Papers.arxiv_2405_20159.coordOfCurve`, `Papers.arxiv_2405_20159.coordMulEta`,
  `Papers.arxiv_2405_20159.coordSL2`, `Papers.arxiv_2405_20159.coordTwPow`,
  `Papers.arxiv_2405_20159.coordRev`, `Papers.arxiv_2405_20159.coordOpp`:
  coordinate-level curve embedding, $\eta$-shift, $\mathrm{SL}(2, \mathbb{Z})$ action,
  $\mathrm{tw}^n$, $\mathrm{rev}$, and $\mathrm{opp}$.
* `Papers.arxiv_2405_20159.BoundedMTCoords`,
  `Papers.arxiv_2405_20159.boundedMTCoords_iff_mem_coordSpan`,
  `Papers.arxiv_2405_20159.card_support_le_of_boundedMTCoords`:
  coordinate support bounds, equivalence with `coordSpan`, and explicit support cardinality bound.
* `Papers.arxiv_2405_20159.discrepancy_mem_coordSpan_0_1`,
  `Papers.arxiv_2405_20159.discrepancy_mem_coordSpan_0_s`:
  tight `coordSpan` membership bounds for $D(p, q; 0, 1)$ and $D(p, q; 0, s)$.
* `Papers.arxiv_2405_20159.euclidSL2WithSteps`, `Papers.arxiv_2405_20159.euclidSL2`,
  `Papers.arxiv_2405_20159.euclidSL2Steps`, `Papers.arxiv_2405_20159.preprocessSL2`,
  `Papers.arxiv_2405_20159.preprocessSL2_spec`:
  constructive Euclidean $\mathrm{SL}(2, \mathbb{Z})$ reduction and preprocessing invariants.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Matrix
open scoped MatrixGroups

/-! ### 1. $\mathcal{M}_T$-Coordinate Representation and Basic Evaluation -/

/-- Finitely supported coordinate vectors in the $\mathcal{M}_T$-basis indexed by
$\mathbb{N} \times H$. -/
abbrev MTCoords (R : Type*) [CommRing R] :=
  (ℕ × HalfPlane) →₀ R

variable {R : Type*} [CommRing R]

/-- Evaluation of $\mathcal{M}_T$-coordinates into `PuncturedTorusSkein R A`. -/
noncomputable def evalMT (A : Rˣ) (c : MTCoords R) : PuncturedTorusSkein R A :=
  c.sum fun idx r ↦ r • mtBasisElem A idx

theorem evalMT_def (A : Rˣ) (c : MTCoords R) :
    evalMT (R := R) A c = c.sum fun idx r ↦ r • mtBasisElem A idx := by
  rw [evalMT]

theorem evalMT_eq_repr_symm (A : Rˣ) (c : MTCoords R) :
    evalMT (R := R) A c = (mtBasis (R := R) A).repr.symm c := by
  rw [evalMT_def, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply]
  refine Finsupp.sum_congr fun idx _ ↦ ?_
  rw [mtBasis_apply]

@[simp]
theorem evalMT_zero (A : Rˣ) : evalMT (R := R) A 0 = 0 := by
  simp [evalMT_eq_repr_symm]

@[simp]
theorem evalMT_add (A : Rˣ) (c₁ c₂ : MTCoords R) :
    evalMT (R := R) A (c₁ + c₂) = evalMT A c₁ + evalMT A c₂ := by
  simp [evalMT_eq_repr_symm]

@[simp]
theorem evalMT_sub (A : Rˣ) (c₁ c₂ : MTCoords R) :
    evalMT (R := R) A (c₁ - c₂) = evalMT A c₁ - evalMT A c₂ := by
  simp [evalMT_eq_repr_symm]

@[simp]
theorem evalMT_smul (A : Rˣ) (r : R) (c : MTCoords R) :
    evalMT (R := R) A (r • c) = r • evalMT A c := by
  simp [evalMT_eq_repr_symm]

@[simp]
theorem evalMT_single (A : Rˣ) (idx : ℕ × HalfPlane) (r : R) :
    evalMT (R := R) A (Finsupp.single idx r) = r • mtBasisElem A idx := by
  rw [evalMT_eq_repr_symm, Module.Basis.repr_symm_apply, Finsupp.linearCombination_single,
    mtBasis_apply]

theorem evalMT_injective (A : Rˣ) : Function.Injective (evalMT (R := R) A) := by
  intro c₁ c₂ h
  rw [evalMT_eq_repr_symm, evalMT_eq_repr_symm] at h
  exact (mtBasis (R := R) A).repr.symm.injective h

@[simp]
theorem repr_evalMT (A : Rˣ) (c : MTCoords R) :
    (mtBasis (R := R) A).repr (evalMT A c) = c := by
  rw [evalMT_eq_repr_symm, LinearEquiv.apply_symm_apply]

/-! ### 2. Coordinate-Level Curve and Symmetry Operations -/

/-- $\mathcal{M}_T$-coordinate representation of the Chebyshev curve $\binom{a}{b}_T$. -/
noncomputable def coordOfCurve (a b : ℤ) : MTCoords R :=
  if a = 0 ∧ b = 0 then Finsupp.single (0, HalfPlane.zero) 2
  else Finsupp.single (0, HalfPlane.toHalfPlane a b) 1

private lemma halfPlane_p_nonneg (s : HalfPlane) : 0 ≤ s.p := by
  rcases (isHalfPlane_iff s.p s.q).mp s.hpq with hp | ⟨hp, _⟩ <;> omega

private lemma halfPlane_toHalfPlane_cases (a b : ℤ) :
    ((HalfPlane.toHalfPlane a b).p = a ∧ (HalfPlane.toHalfPlane a b).q = b) ∨
    ((HalfPlane.toHalfPlane a b).p = -a ∧ (HalfPlane.toHalfPlane a b).q = -b) := by
  by_cases hhp : IsHalfPlane a b
  · left
    let s : HalfPlane := ⟨a, b, hhp⟩
    have hs : HalfPlane.toHalfPlane a b = s := HalfPlane.toHalfPlane_self s
    rw [hs]; exact ⟨rfl, rfl⟩
  · right
    have hneg : IsHalfPlane (-a) (-b) := by
      rw [isHalfPlane_iff] at hhp ⊢; omega
    let s : HalfPlane := ⟨-a, -b, hneg⟩
    have hs : HalfPlane.toHalfPlane a b = s := by
      rw [← HalfPlane.toHalfPlane_neg a b]
      exact HalfPlane.toHalfPlane_self s
    rw [hs]; exact ⟨rfl, rfl⟩

private lemma halfPlane_toHalfPlane_eq_zero_iff (a b : ℤ) :
    HalfPlane.toHalfPlane a b = HalfPlane.zero ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hp : (HalfPlane.toHalfPlane a b).p = 0 := by rw [h]; simp
    have hq : (HalfPlane.toHalfPlane a b).q = 0 := by rw [h]; simp
    rcases halfPlane_toHalfPlane_cases a b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  · rintro ⟨rfl, rfl⟩
    exact HalfPlane.toHalfPlane_zero

private lemma torusCurve_halfPlane (A : Rˣ) (a b : ℤ) :
    torusCurve (R := R) A (HalfPlane.toHalfPlane a b).p (HalfPlane.toHalfPlane a b).q =
      torusCurve A a b := by
  rcases halfPlane_toHalfPlane_cases a b with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, torusCurve_neg]

@[simp]
theorem evalMT_coordOfCurve (A : Rˣ) (a b : ℤ) :
    evalMT (R := R) A (coordOfCurve a b) = torusCurve A a b := by
  rw [coordOfCurve]
  by_cases h0 : a = 0 ∧ b = 0
  · rw [ite_eq_left h0, evalMT_single, mtBasisElem_zero_slope, pow_zero, h0.1, h0.2,
      torusCurve_zero_zero]
  · rw [ite_eq_right h0, evalMT_single, one_smul]
    have hne : HalfPlane.toHalfPlane a b ≠ HalfPlane.zero := by
      rwa [ne_eq, halfPlane_toHalfPlane_eq_zero_iff]
    rw [mtBasisElem_of_ne_zero A 0 hne, pow_zero, one_mul, torusCurve_halfPlane]

private lemma evalMT_mapDomain (A : Rˣ) (f : ℕ × HalfPlane → ℕ × HalfPlane) (c : MTCoords R) :
    evalMT (R := R) A (c.mapDomain f) = c.sum fun idx r ↦ r • mtBasisElem A (f idx) := by
  rw [evalMT_def]
  exact Finsupp.sum_mapDomain_index (h := fun idx r ↦ r • mtBasisElem A idx)
    (fun _ ↦ zero_smul R _) (fun _ r₁ r₂ ↦ add_smul r₁ r₂ _)

private lemma evalMT_mapRange (A : Rˣ) (σ : R →+* R) (c : MTCoords R) :
    evalMT (R := R) A (c.mapRange σ (map_zero σ)) = c.sum fun idx r ↦ σ r • mtBasisElem A idx := by
  rw [evalMT_def]
  exact Finsupp.sum_mapRange_index (h := fun idx r ↦ r • mtBasisElem A idx)
    (fun _ ↦ zero_smul R _)

private lemma support_mapDomain_subset {α β : Type*} (f : α → β) (c : α →₀ R) :
    ∀ b ∈ (c.mapDomain f).support, ∃ a ∈ c.support, f a = b := by
  classical
  intro b hb
  exact Finset.mem_image.mp (Finsupp.mapDomain_support hb)

/-- Coordinate shift multiplying an element by $\eta$: $(k, s) \mapsto (k + 1, s)$. -/
noncomputable def coordMulEta (c : MTCoords R) : MTCoords R :=
  c.mapDomain fun idx ↦ (idx.1 + 1, idx.2)

theorem coordMulEta_def (c : MTCoords R) :
    coordMulEta c = c.mapDomain fun idx ↦ (idx.1 + 1, idx.2) := by
  rw [coordMulEta]

@[simp]
theorem evalMT_coordMulEta (A : Rˣ) (c : MTCoords R) :
    evalMT (R := R) A (coordMulEta c) = eta A * evalMT A c := by
  rw [coordMulEta, evalMT_mapDomain, evalMT_def, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun idx _ ↦ ?_
  rw [mul_smul_comm, eta_mul_mtBasisElem]

/-- Action of $\gamma \in \mathrm{SL}(2, \mathbb{Z})$ on half-plane slope representatives. -/
def actHalfPlane (γ : SL(2, ℤ)) (s : HalfPlane) : HalfPlane :=
  HalfPlane.toHalfPlane
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * s.p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s.q)
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * s.p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s.q)

theorem actHalfPlane_def (γ : SL(2, ℤ)) (s : HalfPlane) :
    actHalfPlane γ s = HalfPlane.toHalfPlane
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * s.p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s.q)
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * s.p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s.q) := by
  rw [actHalfPlane]

private lemma actHalfPlane_zero (γ : SL(2, ℤ)) :
    actHalfPlane γ HalfPlane.zero = HalfPlane.zero := by
  simp [actHalfPlane]

private lemma actHalfPlane_eq_zero_iff (γ : SL(2, ℤ)) (s : HalfPlane) :
    actHalfPlane γ s = HalfPlane.zero ↔ s = HalfPlane.zero := by
  rw [actHalfPlane, halfPlane_toHalfPlane_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.prop
    have hp0 : s.p = 0 := by
      linear_combination (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * h1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * h2 - s.p * hdet
    have hq0 : s.q = 0 := by
      linear_combination -(γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * h1 +
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * h2 - s.q * hdet
    ext <;> simp [hp0, hq0]
  · intro hs
    subst hs
    simp

/-- Coordinate-level $\mathrm{SL}(2, \mathbb{Z})$ action on `MTCoords R`. -/
noncomputable def coordSL2 (γ : SL(2, ℤ)) (c : MTCoords R) : MTCoords R :=
  c.mapDomain fun idx ↦ (idx.1, actHalfPlane γ idx.2)

theorem coordSL2_def (γ : SL(2, ℤ)) (c : MTCoords R) :
    coordSL2 γ c = c.mapDomain fun idx ↦ (idx.1, actHalfPlane γ idx.2) := by
  rw [coordSL2]

@[simp]
theorem evalMT_coordSL2 (A : Rˣ) (γ : SL(2, ℤ)) (c : MTCoords R) :
    evalMT (R := R) A (coordSL2 γ c) = sl2Act A γ (evalMT A c) := by
  rw [coordSL2, evalMT_mapDomain, evalMT_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul]
  congr 1
  rcases idx with ⟨k, s⟩
  dsimp only
  by_cases hs : s = HalfPlane.zero
  · subst hs
    rw [actHalfPlane_zero, mtBasisElem_zero_slope, map_pow, sl2Act_eta]
  · have hs' : actHalfPlane γ s ≠ HalfPlane.zero := by
      rwa [ne_eq, actHalfPlane_eq_zero_iff]
    rw [mtBasisElem_of_ne_zero A k hs, mtBasisElem_of_ne_zero A k hs', map_mul, map_pow,
      sl2Act_eta, sl2Act_torusCurve]
    congr 1
    exact torusCurve_halfPlane A _ _

/-- Coordinate-level $n$-th twist $\mathrm{tw}^n$ ($n \in \mathbb{Z}$) on `MTCoords R`. -/
noncomputable def coordTwPow (n : ℤ) (c : MTCoords R) : MTCoords R :=
  c.mapDomain fun idx ↦ (idx.1, HalfPlane.toHalfPlane idx.2.p (idx.2.q + n * idx.2.p))

private lemma coe_tPrime_zpow_alg (n : ℤ) :
    ((TauCeti.ModularGroup.tPrime ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; n, 1] := by
  have hpos (k : ℕ) :
      ((TauCeti.ModularGroup.tPrime ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; (k : ℤ), 1] := by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ k ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, TauCeti.ModularGroup.coe_tPrime]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hinv :
      ((TauCeti.ModularGroup.tPrime⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -1, 1] := by
    have hm_det : (!![1, 0; -1, 1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
      rw [Matrix.det_fin_two]; simp [Matrix.of_apply]
    let invTp : SL(2, ℤ) := ⟨!![1, 0; -1, 1], hm_det⟩
    have hmul : (TauCeti.ModularGroup.tPrime : SL(2, ℤ)) * invTp = 1 := by
      apply Subtype.ext
      rw [Matrix.SpecialLinearGroup.coe_mul, TauCeti.ModularGroup.coe_tPrime,
        Matrix.SpecialLinearGroup.coe_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp [invTp, Matrix.mul_apply, Fin.sum_univ_two]
    rw [inv_eq_of_mul_eq_one_right hmul]
  have hneg (k : ℕ) :
      ((TauCeti.ModularGroup.tPrime⁻¹ ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -(k : ℤ), 1] := by
    induction k with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> rfl
    | succ k ih =>
      rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, hinv]
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  rcases n with k | k
  · simpa using hpos k
  · rw [zpow_negSucc, ← _root_.inv_pow, hneg (k + 1)]; simp [Int.negSucc_eq]

private lemma coordTwPow_eq_coordSL2 (n : ℤ) (c : MTCoords R) :
    coordTwPow n c = coordSL2 (TauCeti.ModularGroup.tPrime ^ n) c := by
  rw [coordTwPow, coordSL2]
  congr 1
  funext idx
  congr 1
  rw [actHalfPlane, coe_tPrime_zpow_alg]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    one_mul, zero_mul, add_zero]
  rw [add_comm (n * idx.2.p)]

@[simp]
theorem evalMT_coordTwPow (A : Rˣ) (n : ℤ) (c : MTCoords R) :
    evalMT (R := R) A (coordTwPow n c) = ((tw A) ^ n) (evalMT A c) := by
  rw [coordTwPow_eq_coordSL2, evalMT_coordSL2, tw_def, tauMinus_def, ← map_zpow]

/-- Coordinate-level reverse involution $\mathrm{rev}$ on `MTCoords R`. -/
noncomputable def coordRev (c : MTCoords R) : MTCoords R :=
  c.mapDomain fun idx ↦ (idx.1, HalfPlane.toHalfPlane idx.2.q idx.2.p)

private lemma rev_eta_pow (A : Rˣ) (k : ℕ) :
    rev (R := R) A (eta A ^ k) = eta A ^ k := by
  induction k with
  | zero => rw [pow_zero, rev_def, revEquiv_one]
  | succ k ih =>
    rw [pow_succ', rev_mul, ih, rev_eta, (commute_eta A (eta A ^ k)).eq]

@[simp]
theorem evalMT_coordRev (A : Rˣ) (c : MTCoords R) :
    evalMT (R := R) A (coordRev c) = rev A (evalMT A c) := by
  rw [coordRev, evalMT_mapDomain, evalMT_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [map_smul]
  congr 1
  rcases idx with ⟨k, s⟩
  dsimp only
  by_cases hs : s = HalfPlane.zero
  · subst hs
    rw [HalfPlane.zero_q, HalfPlane.zero_p, HalfPlane.toHalfPlane_zero, mtBasisElem_zero_slope,
      rev_eta_pow]
  · have hs_ne : ¬(s.q = 0 ∧ s.p = 0) := fun h ↦ hs (by ext <;> simp [h.1, h.2])
    have hs' : HalfPlane.toHalfPlane s.q s.p ≠ HalfPlane.zero := by
      rwa [ne_eq, halfPlane_toHalfPlane_eq_zero_iff]
    rw [mtBasisElem_of_ne_zero A k hs, mtBasisElem_of_ne_zero A k hs', rev_mul, rev_eta_pow,
      rev_torusCurve, torusCurve_halfPlane, ((commute_eta A (torusCurve A s.q s.p)).pow_left k).eq]

/-- Coordinate-level $\sigma$-semilinear opposition involution $\mathrm{opp}$ on `MTCoords R`. -/
noncomputable def coordOpp (σ : R →+* R) (c : MTCoords R) : MTCoords R :=
  (c.mapRange σ (map_zero σ)).mapDomain
    fun idx ↦ (idx.1, HalfPlane.toHalfPlane idx.2.p (idx.2.p - idx.2.q))

@[simp]
theorem evalMT_coordOpp (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (c : MTCoords R) :
    evalMT (R := R) A (coordOpp σ c) = opp σ hσA (evalMT A c) := by
  have heq : evalMT (R := R) A (coordOpp σ c) =
      c.sum fun idx r ↦ σ r • mtBasisElem A
        (idx.1, HalfPlane.toHalfPlane idx.2.p (idx.2.p - idx.2.q)) := by
    rw [coordOpp, evalMT_mapDomain]
    exact Finsupp.sum_mapRange_index
      (h := fun (idx : ℕ × HalfPlane) r ↦ r • mtBasisElem A
        (idx.1, HalfPlane.toHalfPlane idx.2.p (idx.2.p - idx.2.q)))
      (fun _ ↦ zero_smul R _)
  rw [heq, evalMT_def, Finsupp.sum, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [opp_def, oppHom_smul]
  congr 1
  rcases idx with ⟨k, s⟩
  dsimp only
  by_cases hs : s = HalfPlane.zero
  · subst hs
    simp only [HalfPlane.zero_p, HalfPlane.zero_q, sub_self, HalfPlane.toHalfPlane_zero,
      mtBasisElem_zero_slope, map_pow, oppHom_eta]
  · have hs_ne : ¬(s.p = 0 ∧ s.p - s.q = 0) := by
      intro h; apply hs; ext <;> simp <;> omega
    have hs' : HalfPlane.toHalfPlane s.p (s.p - s.q) ≠ HalfPlane.zero := by
      rwa [ne_eq, halfPlane_toHalfPlane_eq_zero_iff]
    rw [mtBasisElem_of_ne_zero A k hs, mtBasisElem_of_ne_zero A k hs', map_mul, map_pow,
      oppHom_eta, oppHom_torusCurve, torusCurve_halfPlane]

/-! ### 3. Coordinate Support Bounds, Cardinality Bound, and `coordSpan` Discrepancy Bounds -/

/-- Coordinate support bound `BoundedMTCoords P Q c`: every `(k, (a, b))` in `c.support` satisfies
$2k + |a| \le P$ and $2k + |b| \le Q$. -/
def BoundedMTCoords (P Q : ℕ) (c : MTCoords R) : Prop :=
  ∀ idx ∈ c.support, 2 * idx.1 + idx.2.p.natAbs ≤ P ∧ 2 * idx.1 + idx.2.q.natAbs ≤ Q

theorem boundedMTCoords_def (P Q : ℕ) (c : MTCoords R) :
    BoundedMTCoords (R := R) P Q c ↔
      ∀ idx ∈ c.support, 2 * idx.1 + idx.2.p.natAbs ≤ P ∧ 2 * idx.1 + idx.2.q.natAbs ≤ Q := by
  rw [BoundedMTCoords]

theorem boundedMTCoords_iff_mem_coordSpan (A : Rˣ) (P Q : ℕ) (c : MTCoords R) :
    BoundedMTCoords P Q c ↔ evalMT A c ∈ coordSpan A P Q := by
  rw [boundedMTCoords_def, mem_coordSpan_mtBasis_iff, repr_evalMT]

theorem boundedMTCoords_zero (P Q : ℕ) : BoundedMTCoords (R := R) P Q 0 := by
  intro idx hidx; simp at hidx

theorem boundedMTCoords_mono {P₁ Q₁ P₂ Q₂ : ℕ} (hP : P₁ ≤ P₂) (hQ : Q₁ ≤ Q₂)
    {c : MTCoords R} (hc : BoundedMTCoords P₁ Q₁ c) : BoundedMTCoords P₂ Q₂ c := by
  intro idx hidx
  obtain ⟨h1, h2⟩ := hc idx hidx
  exact ⟨h1.trans hP, h2.trans hQ⟩

theorem boundedMTCoords_add {P Q : ℕ} {c₁ c₂ : MTCoords R}
    (h₁ : BoundedMTCoords P Q c₁) (h₂ : BoundedMTCoords P Q c₂) :
    BoundedMTCoords P Q (c₁ + c₂) := by
  intro idx hidx
  rcases Finset.mem_union.mp (Finsupp.support_add hidx) with hm | hm
  exacts [h₁ idx hm, h₂ idx hm]

theorem boundedMTCoords_sub {P Q : ℕ} {c₁ c₂ : MTCoords R}
    (h₁ : BoundedMTCoords P Q c₁) (h₂ : BoundedMTCoords P Q c₂) :
    BoundedMTCoords P Q (c₁ - c₂) := by
  intro idx hidx
  rcases Finset.mem_union.mp (Finsupp.support_sub hidx) with hm | hm
  exacts [h₁ idx hm, h₂ idx hm]

theorem boundedMTCoords_smul {P Q : ℕ} (r : R) {c : MTCoords R}
    (hc : BoundedMTCoords P Q c) : BoundedMTCoords P Q (r • c) :=
  fun idx hidx ↦ hc idx (Finsupp.support_smul hidx)

theorem boundedMTCoords_coordOfCurve (a b : ℤ) :
    BoundedMTCoords (R := R) a.natAbs b.natAbs (coordOfCurve a b) := by
  intro idx hidx
  rw [coordOfCurve] at hidx
  by_cases h0 : a = 0 ∧ b = 0
  · rw [ite_eq_left h0] at hidx
    rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hidx) with rfl
    simp [h0.1, h0.2]
  · rw [ite_eq_right h0] at hidx
    rcases Finset.mem_singleton.mp (Finsupp.support_single_subset hidx) with rfl
    rcases halfPlane_toHalfPlane_cases a b with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

theorem boundedMTCoords_coordMulEta {P Q : ℕ} {c : MTCoords R}
    (hc : BoundedMTCoords P Q c) : BoundedMTCoords (P + 2) (Q + 2) (coordMulEta c) := by
  intro idx hidx
  obtain ⟨idx₀, hidx₀, rfl⟩ := support_mapDomain_subset _ c idx hidx
  obtain ⟨h1, h2⟩ := hc idx₀ hidx₀
  dsimp only
  omega

theorem boundedMTCoords_coordRev {P Q : ℕ} {c : MTCoords R}
    (hc : BoundedMTCoords P Q c) : BoundedMTCoords Q P (coordRev c) := by
  intro idx hidx
  obtain ⟨idx₀, hidx₀, rfl⟩ := support_mapDomain_subset _ c idx hidx
  obtain ⟨h1, h2⟩ := hc idx₀ hidx₀
  rcases halfPlane_toHalfPlane_cases idx₀.2.q idx₀.2.p with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    dsimp only <;> rw [hp, hq] <;> simp [h1, h2]

theorem boundedMTCoords_coordOpp (σ : R →+* R) {P Q : ℕ} {c : MTCoords R}
    (hc : BoundedMTCoords P Q c) : BoundedMTCoords P (P + Q) (coordOpp σ c) := by
  intro idx hidx
  obtain ⟨idx₀, hidx₀, rfl⟩ := support_mapDomain_subset _ _ idx hidx
  have hidx₀' : idx₀ ∈ c.support := Finsupp.support_mapRange hidx₀
  obtain ⟨h1, h2⟩ := hc idx₀ hidx₀'
  rcases halfPlane_toHalfPlane_cases idx₀.2.p (idx₀.2.p - idx₀.2.q) with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;>
    dsimp only <;> rw [hp, hq] <;> omega

theorem boundedMTCoords_coordTwPow (n : ℤ) {P Q : ℕ} {c : MTCoords R}
    (hc : BoundedMTCoords P Q c) :
    BoundedMTCoords P (Q + n.natAbs * P) (coordTwPow n c) := by
  intro idx hidx
  obtain ⟨idx₀, hidx₀, rfl⟩ := support_mapDomain_subset _ c idx hidx
  obtain ⟨h1, h2⟩ := hc idx₀ hidx₀
  have hmul : (n * idx₀.2.p).natAbs ≤ n.natAbs * P := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ (by omega)
  rcases halfPlane_toHalfPlane_cases idx₀.2.p (idx₀.2.q + n * idx₀.2.p) with
    ⟨hp, hq⟩ | ⟨hp, hq⟩
  · dsimp only
    rw [hp, hq]
    refine ⟨h1, ?_⟩
    have htri : (idx₀.2.q + n * idx₀.2.p).natAbs ≤
        idx₀.2.q.natAbs + (n * idx₀.2.p).natAbs := Int.natAbs_add_le _ _
    omega
  · dsimp only
    rw [hp, hq, Int.natAbs_neg, Int.natAbs_neg]
    refine ⟨h1, ?_⟩
    have htri : (idx₀.2.q + n * idx₀.2.p).natAbs ≤
        idx₀.2.q.natAbs + (n * idx₀.2.p).natAbs := Int.natAbs_add_le _ _
    omega

/-- Explicit finite cardinality bound on `c.support` from `BoundedMTCoords P Q c`:
since `0 ≤ a ≤ P`, `|b| ≤ Q`, and `2k ≤ min P Q`, the support has at most
`(min P Q / 2 + 1) * (P + 1) * (2 * Q + 1)` elements. -/
theorem card_support_le_of_boundedMTCoords {P Q : ℕ} {c : MTCoords R}
    (hc : BoundedMTCoords P Q c) :
    c.support.card ≤ (min P Q / 2 + 1) * (P + 1) * (2 * Q + 1) := by
  classical
  let enc : ℕ × HalfPlane → ℕ × ℕ × ℕ :=
    fun idx ↦ (idx.1, idx.2.p.toNat, (idx.2.q + (Q : ℤ)).toNat)
  let B : Finset (ℕ × ℕ × ℕ) :=
    Finset.range (min P Q / 2 + 1) ×ˢ
      (Finset.range (P + 1) ×ˢ Finset.range (2 * Q + 1))
  have hinj_on : Set.InjOn enc ↑c.support := by
    rintro ⟨k₁, s₁⟩ h₁ ⟨k₂, s₂⟩ h₂ heq
    have hk : k₁ = k₂ := congr_arg Prod.fst heq
    have hp_toNat : s₁.p.toNat = s₂.p.toNat := congr_arg (fun t ↦ t.2.1) heq
    have hq_toNat : (s₁.q + (Q : ℤ)).toNat = (s₂.q + (Q : ℤ)).toNat :=
      congr_arg (fun t ↦ t.2.2) heq
    have hp₁ : 0 ≤ s₁.p := halfPlane_p_nonneg s₁
    have hp₂ : 0 ≤ s₂.p := halfPlane_p_nonneg s₂
    have hb₁ := (hc (k₁, s₁) h₁).2
    have hb₂ := (hc (k₂, s₂) h₂).2
    dsimp only at hb₁ hb₂
    have hq₁_nn : 0 ≤ s₁.q + (Q : ℤ) := by omega
    have hq₂_nn : 0 ≤ s₂.q + (Q : ℤ) := by omega
    have hp : s₁.p = s₂.p := by omega
    have hq : s₁.q = s₂.q := by omega
    ext <;> simp [hk, hp, hq]
  have hsub : c.support.image enc ⊆ B := by
    intro t ht
    rcases Finset.mem_image.mp ht with ⟨⟨k, s⟩, hmem, rfl⟩
    obtain ⟨h1, h2⟩ := hc (k, s) hmem
    dsimp only at h1 h2
    have hp0 : 0 ≤ s.p := halfPlane_p_nonneg s
    have hk_lt : k < min P Q / 2 + 1 := by omega
    have hp_lt : s.p.toNat < P + 1 := by omega
    have hq_lt : (s.q + (Q : ℤ)).toNat < 2 * Q + 1 := by omega
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk_lt,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_lt, Finset.mem_range.mpr hq_lt⟩⟩
  have hcard : c.support.card ≤ B.card := by
    rw [← Finset.card_image_of_injOn hinj_on]
    exact Finset.card_le_card hsub
  have hB : B.card = (min P Q / 2 + 1) * (P + 1) * (2 * Q + 1) := by
    simp [B, mul_assoc]
  exact hB ▸ hcard

/-- General coordinate-span bound for `discrepancy A p q 0 s` over arbitrary integers. -/
theorem discrepancy_mem_coordSpan_int (A : Rˣ) (p q s : ℤ) :
    discrepancy (R := R) A p q 0 s ∈
      coordSpan A (p.natAbs - 2) (q.natAbs + s.natAbs - 2) := by
  rw [discrepancy_def]
  apply divEta_mem_coordSpan
  rw [fgDefect_def]
  have hprod : torusCurve (R := R) A p q * torusCurve A 0 s ∈
      coordSpan A p.natAbs (q.natAbs + s.natAbs) := by
    simpa only [add_zero, Int.natAbs_zero] using
      coordSpan_mul A (torusCurve_mem_coordSpan A p q) (torusCurve_mem_coordSpan A 0 s)
  have hplus : (A ^ (p * s - 0 * q) : Rˣ) • torusCurve (R := R) A (p + 0) (q + s) ∈
      coordSpan A p.natAbs (q.natAbs + s.natAbs) := by
    refine Submodule.smul_mem _ _ ?_
    rw [add_zero]
    exact coordSpan_mono A le_rfl (Int.natAbs_add_le q s) (torusCurve_mem_coordSpan A p (q + s))
  have hminus : (A ^ (-(p * s - 0 * q)) : Rˣ) • torusCurve (R := R) A (p - 0) (q - s) ∈
      coordSpan A p.natAbs (q.natAbs + s.natAbs) := by
    refine Submodule.smul_mem _ _ ?_
    rw [sub_zero]
    have hle : (q - s).natAbs ≤ q.natAbs + s.natAbs := by omega
    exact coordSpan_mono A le_rfl hle (torusCurve_mem_coordSpan A p (q - s))
  exact Submodule.sub_mem _ (Submodule.sub_mem _ hprod hplus) hminus

/-- Coordinate-span bound for $D\binom{p\ 0}{q\ 1}$ ($p, q \in \mathbb{N}$):
$D\binom{p\ 0}{q\ 1} \in C_{p-2, q-1}$ (matching the paper's bound when $p \ge 2, q \ge 1$ and
holding trivially as $0 \in C_{p-2, q-1}$ on the boundary cases $p \le 1$ or $q = 0$). -/
theorem discrepancy_mem_coordSpan_0_1 (A : Rˣ) (p q : ℕ) :
    discrepancy (R := R) A p q 0 1 ∈ coordSpan A (p - 2) (q - 1) := by
  have h := discrepancy_mem_coordSpan_int (R := R) A p q 1
  exact coordSpan_mono A (by simp) (by simp) h

/-- Coordinate-span bound for $D\binom{p\ 0}{q\ s}$ ($p, q, s \in \mathbb{N}$):
$D\binom{p\ 0}{q\ s} \in C_{p-2, q+s-1}$ (matching Proposition L1046 when $p \ge 2, s \ge 1$, and
actually lying in the slightly sharper $C_{p-2, q+s-2}$). -/
theorem discrepancy_mem_coordSpan_0_s (A : Rˣ) (p q s : ℕ) :
    discrepancy (R := R) A p q 0 s ∈ coordSpan A (p - 2) (q + s - 1) := by
  have h := discrepancy_mem_coordSpan_int (R := R) A p q s
  exact coordSpan_mono A (by simp) (by simp only [Int.natAbs_natCast]; omega) h

/-- For $p = 0$, $D\binom{0\ 0}{q\ s} = 0$ for all $q, s \in \mathbb{Z}$. -/
theorem discrepancy_zero_left (A : Rˣ) (q s : ℤ) :
    discrepancy (R := R) A 0 q 0 s = 0 :=
  discrepancy_eq_zero_of_det_le_one A (by simp)

/-- For $p = 1$, $D\binom{1\ 0}{q\ s} = 0$ for all $q, s \in \mathbb{Z}$. -/
theorem discrepancy_one_left (A : Rˣ) (q s : ℤ) :
    discrepancy (R := R) A 1 q 0 s = 0 := by
  have hnat : ∀ n : ℕ, ∀ q' : ℤ, discrepancy (R := R) A 1 q' 0 n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro q'
      rcases n with _ | _ | n
      · exact discrepancy_eq_zero_of_det_le_one A (by simp)
      · exact discrepancy_eq_zero_of_det_le_one A (by simp)
      · have hrec := discrepancy_s_recursion (R := R) A 1 q' ((n + 1 : ℕ) : ℤ)
        have h1 : discrepancy (R := R) A 1 q' 0 ((n + 1 : ℕ) : ℤ) = 0 := ih (n + 1) (by omega) q'
        have h2 : discrepancy (R := R) A 1 q' 0 (((n + 1 : ℕ) : ℤ) - 1) = 0 := by
          rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega]
          exact ih n (by omega) q'
        have h3 : discrepancy (R := R) A 1 (q' + ((n + 1 : ℕ) : ℤ)) 0 1 = 0 :=
          discrepancy_eq_zero_of_det_le_one A (by simp)
        have h4 : discrepancy (R := R) A 1 (q' - ((n + 1 : ℕ) : ℤ)) 0 1 = 0 :=
          discrepancy_eq_zero_of_det_le_one A (by simp)
        rw [h1, h2, h3, h4, zero_mul, sub_zero, smul_zero, smul_zero, add_zero, add_zero] at hrec
        simpa [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega] using hrec
  rcases s with n | n
  · exact hnat n q
  · rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
      show (0 : ℤ) = -0 by rfl, discrepancy_neg_right]
    exact hnat (n + 1) q

/-! ### 4. Constructive Euclidean $\mathrm{SL}(2, \mathbb{Z})$ Preprocessing -/

/-- Constructive Euclidean algorithm producing `(γ, steps) : SL(2, ℤ) × ℕ` such that
`γ • (r, s)` equals `(0, Int.gcd r s)` in `steps` elementary division-remainder steps. -/
def euclidSL2WithSteps (r s : ℤ) : SL(2, ℤ) × ℕ :=
  if hr : r = 0 then
    (if 0 ≤ s then 1 else -1, 0)
  else
    let q : ℤ := s / r
    let rem : ℤ := s % r
    let recRes := euclidSL2WithSteps rem (-r)
    (recRes.1 * (ModularGroup.S⁻¹ * TauCeti.ModularGroup.tPrime ^ (-q)), recRes.2 + 1)
termination_by r.natAbs
decreasing_by
  have hlt := Int.emod_lt s hr
  have hnn := Int.emod_nonneg s hr
  omega

/-- The $\mathrm{SL}(2, \mathbb{Z})$ matrix computed by `euclidSL2WithSteps r s`. -/
def euclidSL2 (r s : ℤ) : SL(2, ℤ) :=
  (euclidSL2WithSteps r s).1

/-- The number of Euclidean division-remainder steps in `euclidSL2WithSteps r s`. -/
def euclidSL2Steps (r s : ℤ) : ℕ :=
  (euclidSL2WithSteps r s).2

private def actVec (γ : SL(2, ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * v.1 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v.2,
   (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * v.1 + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * v.2)

private lemma actVec_mul (γ₁ γ₂ : SL(2, ℤ)) (v : ℤ × ℤ) :
    actVec (γ₁ * γ₂) v = actVec γ₁ (actVec γ₂ v) := by
  simp only [actVec, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
  ext <;> dsimp <;> ring

private lemma actVec_one (v : ℤ × ℤ) : actVec 1 v = v := by
  simp [actVec]

private lemma actVec_neg (γ : SL(2, ℤ)) (v : ℤ × ℤ) :
    actVec (-γ) v = (-(actVec γ v).1, -(actVec γ v).2) := by
  simp only [actVec, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  ext <;> dsimp <;> ring

private lemma coe_S_inv :
    ((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, 1; -1, 0] := by
  have hSinv : (ModularGroup.S⁻¹ : SL(2, ℤ)) = -ModularGroup.S := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_S]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hSinv, Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_S]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma neg_ediv_mul_add (a b : ℤ) : -(a / b) * b + a = a % b := by
  have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  linarith

private lemma actVec_step (r s : ℤ) :
    actVec (ModularGroup.S⁻¹ * TauCeti.ModularGroup.tPrime ^ (-(s / r))) (r, s) = (s % r, -r) := by
  rw [actVec_mul]
  have ht : actVec (TauCeti.ModularGroup.tPrime ^ (-(s / r))) (r, s) = (r, s % r) := by
    simp only [actVec, coe_tPrime_zpow_alg, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero]
    exact Prod.ext rfl (neg_ediv_mul_add s r)
  rw [ht]
  simp only [actVec, coe_S_inv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, zero_mul, one_mul, neg_mul, zero_add, add_zero]

/-- Correctness of `euclidSL2`: `euclidSL2 r s` maps `(r, s)` to `(0, Int.gcd r s)`. -/
theorem euclidSL2_apply (r s : ℤ) :
    ((euclidSL2 r s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r +
      ((euclidSL2 r s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s = 0 ∧
    ((euclidSL2 r s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
      ((euclidSL2 r s : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s = (Int.gcd r s : ℤ) := by
  suffices h : actVec (euclidSL2 r s) (r, s) = (0, (Int.gcd r s : ℤ)) by
    exact ⟨congr_arg Prod.fst h, congr_arg Prod.snd h⟩
  have hmain : ∀ n : ℕ, ∀ r s : ℤ, r.natAbs = n →
      actVec (euclidSL2 r s) (r, s) = (0, (Int.gcd r s : ℤ)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro r s hn
      rw [euclidSL2, euclidSL2WithSteps]
      by_cases hr : r = 0
      · rw [dite_eq_left hr]
        dsimp only
        subst hr
        simp only [Int.gcd_zero_left]
        by_cases hs : 0 ≤ s
        · rw [ite_eq_left hs, actVec_one]
          exact Prod.ext rfl (by dsimp; omega)
        · rw [ite_eq_right hs, actVec_neg, actVec_one]
          exact Prod.ext (by simp) (by dsimp; omega)
      · rw [dite_eq_right hr]
        dsimp only
        have hlt : (s % r).natAbs < n := by
          have h1 := Int.emod_lt s hr
          have h2 := Int.emod_nonneg s hr
          omega
        have ih_rec := ih (s % r).natAbs hlt (s % r) (-r) rfl
        rw [euclidSL2] at ih_rec
        rw [actVec_mul, actVec_step, ih_rec]
        have hgcd : Int.gcd (s % r) (-r) = Int.gcd r s := by
          rw [Int.gcd_neg, Int.gcd_emod, Int.gcd_comm]
        rw [hgcd]
  exact hmain r.natAbs r s rfl

/-- Full $\mathrm{SL}(2, \mathbb{Z})$ preprocessing matrix sending `(r, s)` to `(0, ±s₁)` and
`(p, q)` to `(p₁, q₁)` with `0 ≤ p₁`, and `0 ≤ q₁ < p₁` whenever `0 < p₁`. -/
def preprocessSL2 (p q r s : ℤ) : SL(2, ℤ) :=
  let γ₀ := euclidSL2 r s
  let p₀ := (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
  let γ₁ := if p₀ < 0 then -γ₀ else γ₀
  let p₁ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
  let q₁ := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
  if 0 < p₁ then TauCeti.ModularGroup.tPrime ^ (-(q₁ / p₁)) * γ₁ else γ₁

/-- Specification of `preprocessSL2`: for `γ = preprocessSL2 p q r s`, writing
`(p₁, q₁) = γ • (p, q)` and `(r₁, s₁) = γ • (r, s)`, we have `r₁ = 0`, `0 ≤ p₁`,
`0 ≤ q₁ < p₁` when `0 < p₁`, `p₁.natAbs * s₁.natAbs = (p * s - r * q).natAbs`, and
`sl2Act A γ (discrepancy A p q r s) = discrepancy A p₁ q₁ 0 (s₁.natAbs : ℤ)`. -/
theorem preprocessSL2_spec (A : Rˣ) (p q r s : ℤ) :
    let γ := preprocessSL2 p q r s
    let p₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
    let q₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
    let r₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s
    let s₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    r₁ = 0 ∧ 0 ≤ p₁ ∧ (0 < p₁ → 0 ≤ q₁ ∧ q₁ < p₁) ∧
      p₁.natAbs * s₁.natAbs = (p * s - r * q).natAbs ∧
      sl2Act (R := R) A γ (discrepancy A p q r s) = discrepancy A p₁ q₁ 0 (s₁.natAbs : ℤ) := by
  dsimp only
  set γ₀ := euclidSL2 r s
  set p₀ := (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ₀ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
  set γ₁ := if p₀ < 0 then -γ₀ else γ₀
  set p₁' := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
  set q₁' := (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
  have hγ₁_p : 0 ≤ p₁' := by
    by_cases hp0 : p₀ < 0
    · have hγ₁ : γ₁ = -γ₀ := ite_eq_left hp0
      have hp1 : p₁' = -p₀ := by
        simp only [p₁', hγ₁, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, p₀]; ring
      omega
    · have hγ₁ : γ₁ = γ₀ := ite_eq_right hp0
      have hp1 : p₁' = p₀ := by simp only [p₁', hγ₁, p₀]
      omega
  have hγ₁_r :
      (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ₁ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s = 0 := by
    have h0 := (euclidSL2_apply r s).1
    by_cases hp0 : p₀ < 0
    · have hγ₁ : γ₁ = -γ₀ := ite_eq_left hp0
      simp only [hγ₁, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      linear_combination -h0
    · have hγ₁ : γ₁ = γ₀ := ite_eq_right hp0
      rw [hγ₁]; exact h0
  set γ := preprocessSL2 p q r s
  have hγ_eq : γ = if 0 < p₁' then TauCeti.ModularGroup.tPrime ^ (-(q₁' / p₁')) * γ₁ else γ₁ := rfl
  have hr₁ :
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s = 0 := by
    by_cases hp1 : 0 < p₁'
    · rw [hγ_eq, ite_eq_left hp1]
      have hact := actVec_mul (TauCeti.ModularGroup.tPrime ^ (-(q₁' / p₁'))) γ₁ (r, s)
      have h1 := congr_arg Prod.fst hact
      simp only [actVec, coe_tPrime_zpow_alg, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero] at h1
      exact h1.trans hγ₁_r
    · rw [hγ_eq, ite_eq_right hp1]; exact hγ₁_r
  have hpq :
      0 ≤ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q ∧
      (0 < (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q →
        0 ≤ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q ∧
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q <
          (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q) := by
    by_cases hp1 : 0 < p₁'
    · rw [hγ_eq, ite_eq_left hp1]
      have hact := actVec_mul (TauCeti.ModularGroup.tPrime ^ (-(q₁' / p₁'))) γ₁ (p, q)
      have h1 := congr_arg Prod.fst hact
      have h2 := congr_arg Prod.snd hact
      simp only [actVec, coe_tPrime_zpow_alg, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero] at h1 h2
      have h1' : ((TauCeti.ModularGroup.tPrime ^ (-(q₁' / p₁')) * γ₁ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
          ((TauCeti.ModularGroup.tPrime ^ (-(q₁' / p₁')) * γ₁ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q = p₁' := h1
      have h2' : ((TauCeti.ModularGroup.tPrime ^ (-(q₁' / p₁')) * γ₁ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p +
          ((TauCeti.ModularGroup.tPrime ^ (-(q₁' / p₁')) * γ₁ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q = q₁' % p₁' :=
        h2.trans (neg_ediv_mul_add q₁' p₁')
      rw [h1', h2']
      exact ⟨hγ₁_p, fun _ ↦ ⟨Int.emod_nonneg q₁' (ne_of_gt hp1), Int.emod_lt_of_pos q₁' hp1⟩⟩
    · rw [hγ_eq, ite_eq_right hp1]
      exact ⟨hγ₁_p, fun hpos ↦ absurd hpos hp1⟩
  have hdet_eq :
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q) *
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s) =
      p * s - r * q := by
    have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact γ.prop
    have hr' := hr₁
    linear_combination (p * s - r * q) * hdet +
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q) * hr'
  have hdet_abs :
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p +
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs *
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs =
      (p * s - r * q).natAbs := by
    rw [← Int.natAbs_mul, hdet_eq]
  have hsl2 : sl2Act (R := R) A γ (discrepancy A p q r s) =
      discrepancy A
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q)
        ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q)
        0
        ((((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r +
          (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs : ℕ) : ℤ) := by
    rw [sl2Act_discrepancy, hr₁]
    set p₁'' := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
    set q₁'' := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
    set s₁ := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    set k : ℕ := s₁.natAbs
    rcases Int.natAbs_eq s₁ with hs_pos | hs_neg
    · rw [hs_pos]
    · have hs_k : s₁ = -(k : ℤ) := hs_neg
      rw [hs_k]
      simpa using discrepancy_neg_right (R := R) A p₁'' q₁'' 0 (k : ℤ)
  exact ⟨hr₁, hpq.1, hpq.2, hdet_abs, hsl2⟩

/-! ### 5. Coordinate Reflection and Twist-Reduction Row Lookups -/

/-- Coordinate-level vertical reflection $\mathrm{refl} = \mathrm{tw}^{-1} \circ \mathrm{opp}$,
corresponding to `reflHom σ hσA` sending $D(p, q; 0, s) \mapsto D(p, -q; 0, s)$. -/
noncomputable def coordRefl (σ : R →+* R) (c : MTCoords R) : MTCoords R :=
  coordTwPow (-1) (coordOpp σ c)

theorem coordRefl_def (σ : R →+* R) (c : MTCoords R) :
    coordRefl σ c = coordTwPow (-1) (coordOpp σ c) := by
  rw [coordRefl]

@[simp]
theorem evalMT_coordRefl (σ : R →+* R) {A : Rˣ} (hσA : σ A.val = (↑A⁻¹ : R)) (c : MTCoords R) :
    evalMT (R := R) A (coordRefl σ c) = reflHom σ hσA (evalMT A c) := by
  rw [coordRefl, evalMT_coordTwPow, evalMT_coordOpp, zpow_neg_one, opp_def, oppHom_def, tw_def]
  exact (tauMinus A).symm_apply_apply _

/-- Lookup of $D(p, q; 0, 1)$ ($p \in \mathbb{N}, q \in \mathbb{Z}$) from a precomputed row table
`row n m = D(m, n; 0, 1)` by Euclidean twist reduction `q = (q / p) * p + (q % p)` when `p ≥ 3`. -/
noncomputable def lookupD01FromRows (row : ℕ → ℕ → MTCoords R) (p : ℕ) (q : ℤ) : MTCoords R :=
  if p ≤ 1 then 0
  else if p = 2 then
    if q % 2 = 0 then 0 else Finsupp.single (0, HalfPlane.zero) 1
  else
    let c : ℕ := (q % (p : ℤ)).toNat
    if c = 0 then 0
    else coordTwPow (q / (p : ℤ)) (row c p)

/-- Correctness of `lookupD01FromRows` when `row c p` is valid at `c = (q % p).toNat` for
`3 ≤ p`. -/
theorem evalMT_lookupD01FromRows {A : Rˣ} {row : ℕ → ℕ → MTCoords R} {p : ℕ} {q : ℤ}
    (hrow : 3 ≤ p → (q % (p : ℤ)).toNat ≠ 0 →
      evalMT A (row (q % (p : ℤ)).toNat p) = discrepancy A p (q % (p : ℤ)) 0 1) :
    evalMT A (lookupD01FromRows row p q) = discrepancy A p q 0 1 := by
  rw [lookupD01FromRows]
  by_cases hp1 : p ≤ 1
  · rw [ite_eq_left hp1, evalMT_zero]
    rcases p with _ | _ | p
    · exact (discrepancy_zero_left A q 1).symm
    · exact (discrepancy_one_left A q 1).symm
    · omega
  · rw [ite_eq_right hp1]
    by_cases hp2 : p = 2
    · rw [ite_eq_left hp2]
      subst hp2
      rw [Nat.cast_ofNat, discrepancy_2_q_0_1]
      by_cases hq2 : q % 2 = 0
      · have hev : Even q := Int.even_iff.mpr hq2
        rw [ite_eq_left hq2, ite_eq_left hev, evalMT_zero]
      · have hodd : ¬Even q := by rw [Int.even_iff]; exact hq2
        rw [ite_eq_right hq2, ite_eq_right hodd, evalMT_single, mtBasisElem_zero_slope, pow_zero,
          one_smul]
    · rw [ite_eq_right hp2]
      have hp3 : 3 ≤ p := by omega
      have hnn : 0 ≤ q % (p : ℤ) := Int.emod_nonneg q (by omega)
      dsimp only
      by_cases hc0 : (q % (p : ℤ)).toNat = 0
      · rw [ite_eq_left hc0, evalMT_zero]
        have hrem0 : q % (p : ℤ) = 0 := by omega
        have hdiv : (q / (p : ℤ)) * (p : ℤ) + 0 = q := by
          have := Int.mul_ediv_add_emod q (p : ℤ); linarith
        have htw := tw_zpow_discrepancy_s (R := R) A (q / (p : ℤ)) p 0 1
        rw [hdiv, discrepancy_p_0_0_1, map_zero] at htw
        exact htw
      · rw [ite_eq_right hc0, evalMT_coordTwPow, hrow hp3 hc0, tw_zpow_discrepancy_s]
        congr 1
        have := Int.mul_ediv_add_emod q (p : ℤ); linarith

/-- Lookup of $D(p, q; 0, 1)$ ($p \in \mathbb{N}, q \in \mathbb{Z}$) from a half-range table
`row c p` ($1 \le c \le \lfloor p / 2 \rfloor$), using `coordOpp σ` when $(q \bmod p) > p / 2$. -/
noncomputable def lookupD01Half (σ : R →+* R) (row : ℕ → ℕ → MTCoords R) (p : ℕ) (q : ℤ) :
    MTCoords R :=
  if p ≤ 1 then 0
  else if p = 2 then
    if q % 2 = 0 then 0 else Finsupp.single (0, HalfPlane.zero) 1
  else
    let c : ℕ := (q % (p : ℤ)).toNat
    if c = 0 then 0
    else if c ≤ p / 2 then coordTwPow (q / (p : ℤ)) (row c p)
    else coordTwPow (q / (p : ℤ)) (coordOpp σ (row (p - c) p))

/-- Correctness of `lookupD01Half` from a half-range table `1 ≤ c ≤ p / 2`. -/
theorem evalMT_lookupD01Half {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {row : ℕ → ℕ → MTCoords R} {p : ℕ} {q : ℤ}
    (hrow : ∀ c : ℕ, 1 ≤ c → c ≤ p / 2 → evalMT A (row c p) = discrepancy A p c 0 1) :
    evalMT A (lookupD01Half σ row p q) = discrepancy A p q 0 1 := by
  rw [lookupD01Half]
  by_cases hp1 : p ≤ 1
  · rw [ite_eq_left hp1, evalMT_zero]
    rcases p with _ | _ | p
    · exact (discrepancy_zero_left A q 1).symm
    · exact (discrepancy_one_left A q 1).symm
    · omega
  · rw [ite_eq_right hp1]
    by_cases hp2 : p = 2
    · rw [ite_eq_left hp2]
      subst hp2
      rw [Nat.cast_ofNat, discrepancy_2_q_0_1]
      by_cases hq2 : q % 2 = 0
      · have hev : Even q := Int.even_iff.mpr hq2
        rw [ite_eq_left hq2, ite_eq_left hev, evalMT_zero]
      · have hodd : ¬Even q := by rw [Int.even_iff]; exact hq2
        rw [ite_eq_right hq2, ite_eq_right hodd, evalMT_single, mtBasisElem_zero_slope, pow_zero,
          one_smul]
    · rw [ite_eq_right hp2]
      have hp_pos : (0 : ℤ) < (p : ℤ) := by omega
      have hnn : 0 ≤ q % (p : ℤ) := Int.emod_nonneg q (by omega)
      have hlt : q % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos q hp_pos
      dsimp only
      set c : ℕ := (q % (p : ℤ)).toNat
      have hc_eq : (c : ℤ) = q % (p : ℤ) := Int.toNat_of_nonneg hnn
      have hc_lt : c < p := by omega
      by_cases hc0 : c = 0
      · rw [ite_eq_left hc0, evalMT_zero]
        have hrem0 : q % (p : ℤ) = 0 := by omega
        have hdiv : (q / (p : ℤ)) * (p : ℤ) + 0 = q := by
          have := Int.mul_ediv_add_emod q (p : ℤ); linarith
        have htw := tw_zpow_discrepancy_s (R := R) A (q / (p : ℤ)) p 0 1
        rw [hdiv, discrepancy_p_0_0_1, map_zero] at htw
        exact htw
      · rw [ite_eq_right hc0]
        by_cases hchalf : c ≤ p / 2
        · rw [ite_eq_left hchalf, evalMT_coordTwPow, hrow c (by omega) hchalf, hc_eq,
            tw_zpow_discrepancy_s]
          congr 1
          have := Int.mul_ediv_add_emod q (p : ℤ); linarith
        · rw [ite_eq_right hchalf, evalMT_coordTwPow, evalMT_coordOpp σ hσA,
            hrow (p - c) (by omega) (by omega), opp_discrepancy σ hσA,
            show (p : ℤ) - ((p - c : ℕ) : ℤ) = (c : ℤ) by omega, hc_eq, tw_zpow_discrepancy_s]
          congr 1
          have := Int.mul_ediv_add_emod q (p : ℤ); linarith

end Papers.arxiv_2405_20159
