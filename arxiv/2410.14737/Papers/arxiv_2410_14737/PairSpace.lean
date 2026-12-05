module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Drory, "Pair Space in Classical
   Mechanics I. The Three-Body Problem", arXiv:2410.14737 (v1),
   https://arxiv.org/abs/2410.14737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14737.Defs
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Pair Space Kinematics, Kinetic Energy, Variational Equations, and Multiplier Elimination

Formalization of Section 2, Appendix A, and Appendix B of Alon Drory's *Pair Space in Classical
Mechanics I. The Three-Body Problem* (`arXiv:2410.14737v1`), proved under standard Lean axioms:

1. **Dimension & Coordinate Bijection** (Section 2, Eqs. `triangle`, `ri`):
   cardinality of `OrderedPair N`, `finrank` of `PairConfig N E` and `PairConfig N Space3`, and
   the inverse correspondence `(pairFromPos, Dynamics.barycenter)` ↔ `posFromPair` on realizable
   pair coordinates.
2. **Kinetic Energy Decomposition** (Eq. `kinetic` and Appendix A):
   exact `configKineticEnergy m (posFromPair m Rdot qdot) = pairKineticEnergy m Rdot qdot`
   even off the realizability surface, plus simplification when `IsRealizable qdot`.
3. **Hamilton's Principle & Pair Euler–Lagrange Equations** (Eqs. `euler`, `motion`):
   antisymmetric triplet-to-pair inner-product transfer
   `sum_orderedTriplet_inner_eq_sum_orderedPair`, the pair-space Euler–Lagrange predicate
   `IsPairEulerLagrangeOn`, and equivalence with `TauCeti.IsActionStationary` for
   `pairLagrangian`.
4. **Algebraic Relations & Multiplier Elimination** (Appendix B, Eqs. `sumjij`–`check2`):
   sum identities for `multiplierSum`, Newton's third law `symPairForce_swap`, total antisymmetry
   and cocycle identity for `tripletForceResidual`, uniqueness of `J_ij = multiplierSumFormula`,
   and equivalence between `IsPairEulerLagrangeOn` and the reduced system with initial triangle
   conditions on an open interval.
-/

public section

namespace Papers.arxiv_2410_14737

open scoped InnerProductSpace RealInnerProductSpace Interval ContDiff Topology
open Set

/-! ### Dimension and coordinate bijection -/

section DimensionAndCoordinates

variable {N : ℕ} {E : Type*}

/-- The cardinality of `OrderedPair N` equals `N * (N - 1) / 2`. -/
theorem card_orderedPair (N : ℕ) : Fintype.card (OrderedPair N) = N * (N - 1) / 2 := by
  have h1 : ∀ i j : Fin N,
      (if i < j then (1 : ℕ) else 0) + (if j < i then 1 else 0) +
        (if i = j then 1 else 0) = 1 := fun i j ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, ne_of_lt h, not_lt_of_gt h]
    · simp
    · simp [h, ne_of_gt h, not_lt_of_gt h]
  have hsum : ∑ i : Fin N, ∑ j : Fin N,
      ((if i < j then (1 : ℕ) else 0) + (if j < i then 1 else 0) +
        (if i = j then 1 else 0)) = N * N := by simp [h1]
  simp only [Finset.sum_add_distrib] at hsum
  have hlt : (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℕ) else 0) =
      Fintype.card (OrderedPair N) := by
    rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero,
      smul_eq_mul, mul_one, add_zero, Fintype.card_subtype]
  have hgt : (∑ i : Fin N, ∑ j : Fin N, if j < i then (1 : ℕ) else 0) =
      Fintype.card (OrderedPair N) := by rw [Finset.sum_comm]; exact hlt
  have heq : (∑ i : Fin N, ∑ j : Fin N, if i = j then (1 : ℕ) else 0) = N := by simp
  rw [hlt, hgt, heq] at hsum
  have hmul : N * N = N * (N - 1) + N := by cases N <;> simp [Nat.mul_succ]
  omega

/-- The real dimension of `PairConfig N E` is `finrank ℝ E * (1 + N * (N - 1) / 2)`. -/
theorem finrank_pairConfig [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] :
    Module.finrank ℝ (PairConfig N E) = Module.finrank ℝ E * (1 + N * (N - 1) / 2) := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, card_orderedPair]; ring

/-- The real dimension of `PairConfig N Space3` is `3 * (1 + N * (N - 1) / 2)`. -/
theorem finrank_pairConfig_space3 :
    Module.finrank ℝ (PairConfig N Space3) = 3 * (1 + N * (N - 1) / 2) := by
  rw [finrank_pairConfig, finrank_euclideanSpace_fin]

/-- Any pair configuration induced by particle positions satisfies the triangle conditions. -/
theorem pairFromPos_isRealizable [AddCommGroup E] (r : Fin N → E) :
    IsRealizable (pairFromPos r) := by
  rw [isRealizable_iff]; intro i j k _ _ _; simp only [pairVec_pairFromPos]; abel

private lemma sum_mul_pairVec_eq_zero [AddCommGroup E] [Module ℝ E]
    (m : Fin N → ℝ) (q : OrderedPair N → E) :
    ∑ i : Fin N, ∑ j : Fin N, (m i * m j / Dynamics.totalMass m) • pairVec q i j = 0 := by
  have h2 : (2 : ℝ) • ∑ i : Fin N, ∑ j : Fin N,
      (m i * m j / Dynamics.totalMass m) • pairVec q i j = 0 := by
    rw [two_smul]; nth_rw 2 [Finset.sum_comm]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [pairVec_swap q j i, smul_neg, mul_comm (m j) (m i), neg_add_cancel]
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Reconstructing positions from center-of-mass and `pairFromPos r` recovers `r` (Eq. `ri`). -/
theorem posFromPair_pairFromPos [AddCommGroup E] [Module ℝ E] {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (r : Fin N → E) :
    posFromPair m (Dynamics.barycenter m r) (pairFromPos r) = r := by
  ext i
  rw [posFromPair_apply, Dynamics.barycenter_def]
  simp only [pairVec_pairFromPos, smul_sub, Finset.sum_sub_distrib]
  have hsum_r : ∑ j : Fin N, (m j / Dynamics.totalMass m) • r i = r i := by
    rw [← Finset.sum_smul, ← Finset.sum_div, ← Dynamics.totalMass_def, div_self hm, one_smul]
  have hsum_j : (Dynamics.totalMass m)⁻¹ • ∑ j : Fin N, m j • r j =
      ∑ j : Fin N, (m j / Dynamics.totalMass m) • r j := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_inv_mul]
  rw [hsum_j, hsum_r]; abel

/-- The barycenter of `posFromPair m R q` is `R` for any pair coordinates `q`. -/
theorem barycenter_posFromPair [AddCommGroup E] [Module ℝ E] {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (R : E) (q : OrderedPair N → E) :
    Dynamics.barycenter m (posFromPair m R q) = R := by
  rw [Dynamics.barycenter_def]; simp only [posFromPair_apply, smul_add, Finset.sum_add_distrib]
  have hR : ∑ i : Fin N, m i • R = Dynamics.totalMass m • R := by
    rw [← Finset.sum_smul, ← Dynamics.totalMass_def]
  have hq : ∑ i : Fin N, m i • ∑ j : Fin N, (m j / Dynamics.totalMass m) • pairVec q i j = 0 := by
    simpa [Finset.smul_sum, smul_smul, mul_div_assoc'] using sum_mul_pairVec_eq_zero m q
  rw [hR, hq, smul_zero, add_zero, smul_smul, inv_mul_cancel₀ hm, one_smul]

/-- Applying `pairFromPos` to `posFromPair m R q` recovers `q` when `q` is realizable. -/
theorem pairFromPos_posFromPair_of_isRealizable [AddCommGroup E] [Module ℝ E] {m : Fin N → ℝ}
    (hm : Dynamics.totalMass m ≠ 0) (R : E) {q : OrderedPair N → E} (hq : IsRealizable q) :
    pairFromPos (posFromPair m R q) = q := by
  ext p
  rw [pairFromPos_apply, posFromPair_apply, posFromPair_apply, add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  have hterm (k : Fin N) : (m k / Dynamics.totalMass m) • pairVec q p.1.1 k -
      (m k / Dynamics.totalMass m) • pairVec q p.1.2 k = (m k / Dynamics.totalMass m) • q p := by
    rw [← smul_sub]; congr 1
    have htri := hq.triangle p.1.1 p.1.2 k
    rw [pairVec_of_lt q p.2, pairVec_swap q p.1.1 k] at htri
    have hsub : pairVec q p.1.1 k - pairVec q p.1.2 k - q p =
        -(q p + pairVec q p.1.2 k + -pairVec q p.1.1 k) := by abel
    exact sub_eq_zero.mp (by rw [hsub, htri, neg_zero])
  simp_rw [hterm, ← Finset.sum_smul, ← Finset.sum_div, ← Dynamics.totalMass_def, div_self hm,
    one_smul]

end DimensionAndCoordinates

/-! ### Combinatorial sum helpers and Appendix A kinetic energy decomposition -/

section KineticEnergy

variable {N : ℕ} {E : Type*}

private lemma sum_orderedPair_eq_sum_univ (f : Fin N → Fin N → ℝ)
    (hsym : ∀ i j, f j i = f i j) (hdiag : ∀ i, f i i = 0) :
    ∑ i : Fin N, ∑ j : Fin N, f i j = 2 * ∑ p : OrderedPair N, f p.1.1 p.1.2 := by
  have hsplit (i j : Fin N) :
      f i j = (if i < j then f i j else 0) + (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, not_lt_of_gt hij]
    · simp [hdiag]
    · simp [hji, not_lt_of_gt hji, hsym i j]
  rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hsplit i j]
  simp_rw [Finset.sum_add_distrib]
  have hlt : ∑ i : Fin N, ∑ j : Fin N, (if i < j then f i j else 0) =
      ∑ p : OrderedPair N, f p.1.1 p.1.2 := by
    rw [← Fintype.sum_prod_type', Finset.sum_ite, Finset.sum_const_zero, add_zero]; symm
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun p _ ↦ by simp [p.2])
      (fun p₁ _ p₂ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hgt : ∑ i : Fin N, ∑ j : Fin N, (if j < i then f j i else 0) =
      ∑ p : OrderedPair N, f p.1.1 p.1.2 := by rw [Finset.sum_comm]; exact hlt
  rw [hlt, hgt, two_mul]

private def permTriplet (t : OrderedTriplet N) (r : Fin 6) : Fin N × Fin N × Fin N :=
  match r with
  | 0 => (t.1.1, t.1.2.1, t.1.2.2) | 1 => (t.1.1, t.1.2.2, t.1.2.1)
  | 2 => (t.1.2.1, t.1.1, t.1.2.2) | 3 => (t.1.2.1, t.1.2.2, t.1.1)
  | 4 => (t.1.2.2, t.1.1, t.1.2.1) | 5 => (t.1.2.2, t.1.2.1, t.1.1)

private lemma permTriplet_inj {t₁ t₂ : OrderedTriplet N} {r₁ r₂ : Fin 6}
    (h : permTriplet t₁ r₁ = permTriplet t₂ r₂) : t₁ = t₂ ∧ r₁ = r₂ := by
  have h₁ := t₁.2; have h₂ := t₂.2; simp only [Fin.lt_def] at h₁ h₂
  fin_cases r₁ <;> fin_cases r₂ <;> simp only [permTriplet, Prod.mk.injEq, Fin.ext_iff] at h
  all_goals first
    | (exfalso; omega)
    | exact ⟨Subtype.ext (Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))), rfl⟩
    | exact ⟨Subtype.ext (Prod.ext (Fin.ext h.1) (Prod.ext (Fin.ext h.2.2) (Fin.ext h.2.1))), rfl⟩
    | exact ⟨Subtype.ext (Prod.ext (Fin.ext h.2.1) (Prod.ext (Fin.ext h.1) (Fin.ext h.2.2))), rfl⟩
    | exact ⟨Subtype.ext (Prod.ext (Fin.ext h.2.2) (Prod.ext (Fin.ext h.1) (Fin.ext h.2.1))), rfl⟩
    | exact ⟨Subtype.ext (Prod.ext (Fin.ext h.2.1) (Prod.ext (Fin.ext h.2.2) (Fin.ext h.1))), rfl⟩
    | exact ⟨Subtype.ext (Prod.ext (Fin.ext h.2.2) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.1))), rfl⟩

private lemma permTriplet_surj {x : Fin N × Fin N × Fin N}
    (h12 : x.1 ≠ x.2.1) (h23 : x.2.1 ≠ x.2.2) (h13 : x.1 ≠ x.2.2) :
    ∃ (t : OrderedTriplet N) (r : Fin 6), permTriplet t r = x := by
  rcases lt_or_gt_of_ne h12 with h12' | h21'
  · rcases lt_or_gt_of_ne h23 with h23' | h32'
    · exact ⟨⟨(x.1, x.2.1, x.2.2), h12', h23'⟩, 0, rfl⟩
    · rcases lt_or_gt_of_ne h13 with h13' | h31'
      · exact ⟨⟨(x.1, x.2.2, x.2.1), h13', h32'⟩, 1, rfl⟩
      · exact ⟨⟨(x.2.2, x.1, x.2.1), h31', h12'⟩, 3, rfl⟩
  · rcases lt_or_gt_of_ne h13 with h13' | h31'
    · exact ⟨⟨(x.2.1, x.1, x.2.2), h21', h13'⟩, 2, rfl⟩
    · rcases lt_or_gt_of_ne h23 with h23' | h32'
      · exact ⟨⟨(x.2.1, x.2.2, x.1), h23', h31'⟩, 4, rfl⟩
      · exact ⟨⟨(x.2.2, x.2.1, x.1), h32', h21'⟩, 5, rfl⟩

private lemma sum_orderedTriplet_eq_sum_univ (g : Fin N → Fin N → Fin N → ℝ)
    (h12 : ∀ i j k, g j i k = g i j k) (h23 : ∀ i j k, g i k j = g i j k)
    (hdiag : ∀ i j k, (i = j ∨ j = k ∨ i = k) → g i j k = 0) :
    ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g i j k =
      6 * ∑ t : OrderedTriplet N, g t.1.1 t.1.2.1 t.1.2.2 := by
  let S : Finset (Fin N × Fin N × Fin N) :=
    Finset.univ.filter (fun x ↦ x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2)
  have hfull : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, g i j k =
      ∑ x ∈ S, g x.1 x.2.1 x.2.2 := by
    simp_rw [← Fintype.sum_prod_type']
    have hsum := (Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin N × Fin N × Fin N))
      (fun x ↦ x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2) (fun x ↦ g x.1 x.2.1 x.2.2)).symm
    have hzero : ∑ x ∈ Finset.univ.filter
        (fun x : Fin N × Fin N × Fin N ↦ ¬(x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧ x.1 ≠ x.2.2)),
        g x.1 x.2.1 x.2.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ hdiag x.1 x.2.1 x.2.2 ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_ne_iff] at hx
      by_cases h1' : x.1 = x.2.1
      · exact Or.inl h1'
      · by_cases h2' : x.2.1 = x.2.2
        · exact Or.inr (Or.inl h2')
        · exact Or.inr (Or.inr (hx h1' h2'))
    rw [hsum, hzero, add_zero]
  have hbij : ∑ x ∈ S, g x.1 x.2.1 x.2.2 =
      ∑ p : OrderedTriplet N × Fin 6, g p.1.1.1 p.1.1.2.1 p.1.1.2.2 := by
    symm
    refine Finset.sum_bij (fun p _ ↦ permTriplet p.1 p.2) ?_ ?_ ?_ ?_
    · rintro ⟨t, r⟩ _; have h := t.2; simp only [Fin.lt_def] at h
      fin_cases r <;>
        simp only [S, permTriplet, Finset.mem_filter, Finset.mem_univ, true_and] <;>
        exact ⟨by omega, by omega, by omega⟩
    · intro p₁ _ p₂ _ h; obtain ⟨ht, hr⟩ := permTriplet_inj h; exact Prod.ext ht hr
    · intro x hx; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨t, r, hr⟩ := permTriplet_surj hx.1 hx.2.1 hx.2.2
      exact ⟨(t, r), Finset.mem_univ _, hr⟩
    · rintro ⟨t, r⟩ _; fin_cases r
      · rfl
      · exact (h23 _ _ _).symm
      · exact (h12 _ _ _).symm
      · exact (h12 _ _ _).symm.trans (h23 _ _ _).symm
      · exact (h23 _ _ _).symm.trans (h12 _ _ _).symm
      · exact ((h12 _ _ _).symm.trans (h23 _ _ _).symm).trans (h12 _ _ _).symm
  rw [hfull, hbij, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [Finset.mul_sum]

/-- Appendix A kinetic energy decomposition (Eq. `kinetic`): for arbitrary `(Rdot, qdot)` (not
restricted to the realizability surface), `configKineticEnergy m (posFromPair m Rdot qdot)`
equals `pairKineticEnergy m Rdot qdot`. -/
theorem configKineticEnergy_posFromPair [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Fin N → ℝ} (hm : Dynamics.totalMass m ≠ 0) (Rdot : E) (qdot : OrderedPair N → E) :
    configKineticEnergy m (posFromPair m Rdot qdot) = pairKineticEnergy m Rdot qdot := by
  set M : ℝ := Dynamics.totalMass m
  let q : Fin N → Fin N → E := pairVec qdot
  let S : Fin N → E := fun i ↦ ∑ j : Fin N, (m j / M) • q i j
  have hcross : ∑ i : Fin N, m i • S i = 0 := by
    simpa [S, q, Finset.smul_sum, smul_smul, mul_div_assoc'] using sum_mul_pairVec_eq_zero m qdot
  have hsum_kin : configKineticEnergy m (posFromPair m Rdot qdot) =
      (1 / 2 : ℝ) * M * ‖Rdot‖ ^ 2 + (1 / 2 : ℝ) * ∑ i : Fin N, m i * ‖S i‖ ^ 2 := by
    rw [configKineticEnergy_eq_sum]
    have hnorm (i : Fin N) : ‖posFromPair m Rdot qdot i‖ ^ 2 =
        ‖Rdot‖ ^ 2 + 2 * ⟪Rdot, S i⟫_ℝ + ‖S i‖ ^ 2 := by
      rw [posFromPair_apply, norm_add_sq_real]
    have h1 : ∑ i : Fin N, m i * ‖Rdot‖ ^ 2 = M * ‖Rdot‖ ^ 2 := by
      rw [← Finset.sum_mul, ← Dynamics.totalMass_def]
    have h2 : ∑ i : Fin N, m i * (2 * ⟪Rdot, S i⟫_ℝ) = 0 := by
      calc ∑ i : Fin N, m i * (2 * ⟪Rdot, S i⟫_ℝ)
          = 2 * ⟪Rdot, ∑ i : Fin N, m i • S i⟫_ℝ := by
            rw [inner_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_right]; ring
        _ = 0 := by rw [hcross, inner_zero_right, mul_zero]
    simp_rw [hnorm, mul_add, Finset.sum_add_distrib, h1, h2, add_zero, mul_add]; ring
  let I : ℝ := ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
    (m i * m j * m k / M ^ 2) * ⟪q i j, q i k⟫_ℝ
  let P : ℝ := ∑ p : OrderedPair N, (m p.1.1 * m p.1.2 / M) * ‖qdot p‖ ^ 2
  have hquad : ∑ i : Fin N, m i * ‖S i‖ ^ 2 = I := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_self_eq_norm_sq, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [inner_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_smul_left, real_inner_smul_right]; ring
  have hq_norm (i j : Fin N) : ‖q j i‖ = ‖q i j‖ := by simp only [q]; rw [pairVec_swap, norm_neg]
  have hpair_norm : ∑ i : Fin N, ∑ j : Fin N, (m i * m j / M) * ‖q i j‖ ^ 2 = 2 * P := by
    have h0 := sum_orderedPair_eq_sum_univ (fun i j ↦ (m i * m j / M) * ‖q i j‖ ^ 2)
      (fun i j ↦ by rw [hq_norm, mul_comm (m j) (m i)]) (fun i ↦ by simp [q])
    exact h0.trans (congrArg (2 * ·)
      (Finset.sum_congr rfl fun p _ ↦ by simp only [q, pairVec_of_lt qdot p.2]))
  have hmass_sum (a b : Fin N) : ∑ c : Fin N, m a * m b * m c / M ^ 2 = m a * m b / M := by
    have hM : Dynamics.totalMass m = M := rfl
    rw [← Finset.sum_div, ← Finset.mul_sum, ← Dynamics.totalMass_def, hM]; field_simp [hm]
  have hsq1 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (m i * m j * m k / M ^ 2) * ‖q i j‖ ^ 2 = 2 * P := by
    simp_rw [← Finset.sum_mul, hmass_sum]; exact hpair_norm
  have hsq2 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (m i * m j * m k / M ^ 2) * ‖q j k‖ ^ 2 = 2 * P := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, ← hsq1]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun i _ ↦ by ring
  have hsq3 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (m i * m j * m k / M ^ 2) * ‖q k i‖ ^ 2 = 2 * P := by
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, ← hsq1]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hq_norm i k]; ring
  have hcr1 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (m i * m j * m k / M ^ 2) * (2 * ⟪q i j, q j k⟫_ℝ) = -(2 * I) := by
    rw [Finset.sum_comm]
    have hs (j i k : Fin N) : (m i * m j * m k / M ^ 2) * (2 * ⟪q i j, q j k⟫_ℝ) =
        -(2 * ((m j * m i * m k / M ^ 2) * ⟪q j i, q j k⟫_ℝ)) := by
      simp only [q]; rw [pairVec_swap qdot i j, inner_neg_left]; ring
    simp_rw [hs, Finset.sum_neg_distrib, ← Finset.mul_sum]; rfl
  have hcr2 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (m i * m j * m k / M ^ 2) * (2 * ⟪q j k, q k i⟫_ℝ) = -(2 * I) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
    have hs (k j i : Fin N) : (m i * m j * m k / M ^ 2) * (2 * ⟪q j k, q k i⟫_ℝ) =
        -(2 * ((m k * m j * m i / M ^ 2) * ⟪q k j, q k i⟫_ℝ)) := by
      simp only [q]; rw [pairVec_swap qdot j k, inner_neg_left]; ring
    simp_rw [hs, Finset.sum_neg_distrib, ← Finset.mul_sum]; rfl
  have hcr3 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (m i * m j * m k / M ^ 2) * (2 * ⟪q k i, q i j⟫_ℝ) = -(2 * I) := by
    have hs (i j k : Fin N) : (m i * m j * m k / M ^ 2) * (2 * ⟪q k i, q i j⟫_ℝ) =
        -(2 * ((m i * m j * m k / M ^ 2) * ⟪q i j, q i k⟫_ℝ)) := by
      rw [real_inner_comm]; simp only [q]; rw [pairVec_swap qdot k i, inner_neg_right]; ring
    simp_rw [hs, Finset.sum_neg_distrib, ← Finset.mul_sum]; rfl
  let g : Fin N → Fin N → Fin N → ℝ := fun i j k ↦
    (m i * m j * m k / M ^ 2) * ‖q i j + q j k + q k i‖ ^ 2
  have hg12 (i j k : Fin N) : g j i k = g i j k := by
    have hv : q j i + q i k + q k j = -(q i j + q j k + q k i) := by
      simp only [q]
      rw [pairVec_swap qdot j i, pairVec_swap qdot i k, pairVec_swap qdot k j]; abel
    simp only [g, hv, norm_neg]; ring
  have hg23 (i j k : Fin N) : g i k j = g i j k := by
    have hv : q i k + q k j + q j i = -(q i j + q j k + q k i) := by
      simp only [q]
      rw [pairVec_swap qdot i k, pairVec_swap qdot k j, pairVec_swap qdot j i]; abel
    simp only [g, hv, norm_neg]; ring
  have hgdiag (i j k : Fin N) (h : i = j ∨ j = k ∨ i = k) : g i j k = 0 := by
    have hz : q i j + q j k + q k i = 0 := by
      rcases h with rfl | rfl | rfl <;>
        simp only [q, pairVec_self, zero_add, add_zero] <;> rw [pairVec_swap] <;> abel
    simp [g, hz]
  have hexpand (i j k : Fin N) : ‖q i j + q j k + q k i‖ ^ 2 =
      ‖q i j‖ ^ 2 + ‖q j k‖ ^ 2 + ‖q k i‖ ^ 2 +
        2 * ⟪q i j, q j k⟫_ℝ + 2 * ⟪q j k, q k i⟫_ℝ + 2 * ⟪q k i, q i j⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq,
      real_inner_comm (q j k) (q i j), real_inner_comm (q k i) (q i j),
      real_inner_comm (q k i) (q j k)]
    ring
  have hcomb : 6 * ∑ t : OrderedTriplet N, g t.1.1 t.1.2.1 t.1.2.2 = 6 * P - 6 * I := by
    rw [← sum_orderedTriplet_eq_sum_univ g hg12 hg23 hgdiag]
    simp_rw [g, hexpand, mul_add, Finset.sum_add_distrib]
    rw [hsq1, hsq2, hsq3, hcr1, hcr2, hcr3]; ring
  have hI : (1 / 2 : ℝ) * I = (1 / 2 : ℝ) * P -
      (1 / 2 : ℝ) * ∑ t : OrderedTriplet N, g t.1.1 t.1.2.1 t.1.2.2 := by linarith
  rw [hsum_kin, hquad, hI, pairKineticEnergy_def]
  simp only [P, g, pairReducedMass_def, tripletReducedMass_def, q, M]
  simp_rw [Finset.mul_sum, ← mul_assoc]; ring

/-- When `qdot` satisfies the triangle conditions, the triplet kinetic correction vanishes. -/
theorem pairKineticEnergy_of_isRealizable [NormedAddCommGroup E] (m : Fin N → ℝ) (Rdot : E)
    {qdot : OrderedPair N → E} (hq : IsRealizable qdot) :
    pairKineticEnergy m Rdot qdot =
      (1 / 2 : ℝ) * Dynamics.totalMass m * ‖Rdot‖ ^ 2 +
        ∑ p : OrderedPair N, (1 / 2 : ℝ) * pairReducedMass m p.1.1 p.1.2 * ‖qdot p‖ ^ 2 := by
  rw [pairKineticEnergy_def, sub_eq_self]
  exact Finset.sum_eq_zero fun t _ ↦ by
    rw [hq.triangle t.1.1 t.1.2.1 t.1.2.2, norm_zero, sq, mul_zero, mul_zero]

end KineticEnergy

/-! ### Hamilton's principle and pair Euler–Lagrange equations -/

section EulerLagrange

variable {N : ℕ} {E : Type*}

private lemma eq_zero_of_eq_neg [AddCommGroup E] [Module ℝ E] {x : E} (h : x = -x) : x = 0 := by
  have h2 : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel x
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma alt3_diag_zero [AddCommGroup E] [Module ℝ E] (X : Fin N → Fin N → Fin N → E)
    (h12 : ∀ i j k, X j i k = -X i j k) (h23 : ∀ i j k, X i k j = -X i j k)
    {i j k : Fin N} (h : i = j ∨ j = k ∨ i = k) : X i j k = 0 := by
  rcases h with rfl | rfl | rfl
  · exact eq_zero_of_eq_neg (h12 i i k)
  · exact eq_zero_of_eq_neg (h23 i j j)
  · rw [h12 j i i, eq_zero_of_eq_neg (h23 j i i), neg_zero]

private lemma alt3_eq_of_lt_lt [AddCommGroup E] [Module ℝ E] (T F : Fin N → Fin N → Fin N → E)
    (hT12 : ∀ i j k, T j i k = -T i j k) (hT23 : ∀ i j k, T i k j = -T i j k)
    (hF12 : ∀ i j k, F j i k = -F i j k) (hF23 : ∀ i j k, F i k j = -F i j k)
    (hlt : ∀ {i j k : Fin N}, i < j → j < k → T i j k = F i j k)
    (a b c : Fin N) : T a b c = F a b c := by
  by_cases hab : a = b
  · rw [alt3_diag_zero T hT12 hT23 (Or.inl hab), alt3_diag_zero F hF12 hF23 (Or.inl hab)]
  by_cases hbc : b = c
  · rw [alt3_diag_zero T hT12 hT23 (Or.inr (Or.inl hbc)),
      alt3_diag_zero F hF12 hF23 (Or.inr (Or.inl hbc))]
  by_cases hac : a = c
  · rw [alt3_diag_zero T hT12 hT23 (Or.inr (Or.inr hac)),
      alt3_diag_zero F hF12 hF23 (Or.inr (Or.inr hac))]
  have hTcyc (i j k : Fin N) : T j k i = T i j k := by rw [hT23 j i k, hT12 i j k, neg_neg]
  have hFcyc (i j k : Fin N) : F j k i = F i j k := by rw [hF23 j i k, hF12 i j k, neg_neg]
  rcases lt_or_gt_of_ne hab with h12 | h21
  · rcases lt_or_gt_of_ne hbc with h23 | h32
    · exact hlt h12 h23
    · rcases lt_or_gt_of_ne hac with h13 | h31
      · rw [hT23 a c b, hF23 a c b, hlt h13 h32]
      · rw [hTcyc c a b, hFcyc c a b, hlt h31 h12]
  · rcases lt_or_gt_of_ne hac with h13 | h31
    · rw [hT12 b a c, hF12 b a c, hlt h21 h13]
    · rcases lt_or_gt_of_ne hbc with h23 | h32
      · rw [← hTcyc a b c, ← hFcyc a b c, hlt h23 h31]
      · rw [hT12 b a c, hF12 b a c, hTcyc c b a, hFcyc c b a, hlt h32 h21]

/-- Transfer identity from sums over `OrderedTriplet N` against `q_{ij} + q_{jk} + q_{ki}` to
sums over `OrderedPair N` against `∑ n, A i j n`, for any totally antisymmetric `A`. -/
theorem sum_orderedTriplet_inner_eq_sum_orderedPair [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Fin N → Fin N → Fin N → E)
    (h12 : ∀ i j k, A j i k = -A i j k) (h23 : ∀ i j k, A i k j = -A i j k)
    (w : OrderedPair N → E) :
    ∑ t : OrderedTriplet N,
        ⟪A t.1.1 t.1.2.1 t.1.2.2,
          pairVec w t.1.1 t.1.2.1 + pairVec w t.1.2.1 t.1.2.2 +
            pairVec w t.1.2.2 t.1.1⟫_ℝ =
      ∑ p : OrderedPair N, ⟪∑ n : Fin N, A p.1.1 p.1.2 n, w p⟫_ℝ := by
  let g : Fin N → Fin N → Fin N → ℝ := fun i j k ↦
    ⟪A i j k, pairVec w i j + pairVec w j k + pairVec w k i⟫_ℝ
  have hg12 (i j k : Fin N) : g j i k = g i j k := by
    have hv : pairVec w j i + pairVec w i k + pairVec w k j =
        -(pairVec w i j + pairVec w j k + pairVec w k i) := by
      rw [pairVec_swap w j i, pairVec_swap w i k, pairVec_swap w k j]; abel
    dsimp only [g]; rw [h12, hv, inner_neg_neg]
  have hg23 (i j k : Fin N) : g i k j = g i j k := by
    have hv : pairVec w i k + pairVec w k j + pairVec w j i =
        -(pairVec w i j + pairVec w j k + pairVec w k i) := by
      rw [pairVec_swap w i k, pairVec_swap w k j, pairVec_swap w j i]; abel
    dsimp only [g]; rw [h23, hv, inner_neg_neg]
  have hgdiag (i j k : Fin N) (h : i = j ∨ j = k ∨ i = k) : g i j k = 0 := by
    dsimp only [g]; rw [alt3_diag_zero A h12 h23 h, inner_zero_left]
  have hcyc₁ (i j k : Fin N) : A i j k = A j k i := by rw [h23 j i k, h12 i j k, neg_neg]
  have hcyc₂ (i j k : Fin N) : A i j k = A k i j := by rw [hcyc₁, hcyc₁]
  have h6 : 6 * ∑ t : OrderedTriplet N, g t.1.1 t.1.2.1 t.1.2.2 =
      3 * ∑ i : Fin N, ∑ j : Fin N, ⟪∑ k : Fin N, A i j k, pairVec w i j⟫_ℝ := by
    rw [← sum_orderedTriplet_eq_sum_univ g hg12 hg23 hgdiag]
    simp only [g, inner_add_right, Finset.sum_add_distrib]
    have hT1 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ⟪A i j k, pairVec w i j⟫_ℝ =
        ∑ i : Fin N, ∑ j : Fin N, ⟪∑ k : Fin N, A i j k, pairVec w i j⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sum_inner _ _ _).symm
    have hT2 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ⟪A i j k, pairVec w j k⟫_ℝ =
        ∑ i : Fin N, ∑ j : Fin N, ⟪∑ k : Fin N, A i j k, pairVec w i j⟫_ℝ := by
      rw [← hT1, Finset.sum_comm, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
        Finset.sum_congr rfl fun i _ ↦ by rw [hcyc₁]
    have hT3 : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, ⟪A i j k, pairVec w k i⟫_ℝ =
        ∑ i : Fin N, ∑ j : Fin N, ⟪∑ k : Fin N, A i j k, pairVec w i j⟫_ℝ := by
      rw [← hT1, Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by rw [hcyc₂]
    rw [hT1, hT2, hT3]; ring
  have h2 : ∑ i : Fin N, ∑ j : Fin N, ⟪∑ k : Fin N, A i j k, pairVec w i j⟫_ℝ =
      2 * ∑ p : OrderedPair N, ⟪∑ n : Fin N, A p.1.1 p.1.2 n, w p⟫_ℝ := by
    refine (sum_orderedPair_eq_sum_univ (fun i j ↦ ⟪∑ k : Fin N, A i j k, pairVec w i j⟫_ℝ)
      (fun i j ↦ ?_) (fun i ↦ by simp)).trans
      (congrArg (2 * ·) (Finset.sum_congr rfl fun p _ ↦ by rw [pairVec_of_lt w p.2]))
    have hA : ∑ k : Fin N, A j i k = -∑ k : Fin N, A i j k := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ ↦ h12 i j k
    rw [hA, pairVec_swap w i j, inner_neg_neg]
  rw [h2] at h6
  change 6 * ∑ t : OrderedTriplet N, g t.1.1 t.1.2.1 t.1.2.2 = _ at h6
  change ∑ t : OrderedTriplet N, g t.1.1 t.1.2.1 t.1.2.2 = _
  linarith

/-- Pair-space Euler–Lagrange equations on `I ⊆ ℝ` (Eqs. `motion:a`, `motion:b`, `motion:c`),
including differentiability of the first and second derivatives of `R` and `q`. -/
def IsPairEulerLagrangeOn [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (z : ℝ → PairState N E) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    DifferentiableAt ℝ (fun s ↦ (z s).1.1) t ∧
    DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.1)) t ∧
    Dynamics.totalMass m • deriv (deriv (fun s ↦ (z s).1.1)) t = 0 ∧
    (∀ p : OrderedPair N,
      DifferentiableAt ℝ (fun s ↦ (z s).1.2 p) t ∧
      DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.2 p)) t ∧
      pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ (z s).1.2 p)) t -
        ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
          tripletReducedMass m p.1.1 p.1.2 n •
            (deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.1 p.1.2)) t +
             deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.2 n)) t +
             deriv (deriv (fun s ↦ pairVec (z s).1.2 n p.1.1)) t) +
        symPairForce v p.1.1 p.1.2 ((z t).1.2 p) -
        multiplierSum (z t).2 p.1.1 p.1.2 = 0) ∧
    IsRealizable (z t).1.2

lemma isPairEulerLagrangeOn_def [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (z : ℝ → PairState N E) (I : Set ℝ) :
    IsPairEulerLagrangeOn m v z I =
      (∀ t ∈ I,
        DifferentiableAt ℝ (fun s ↦ (z s).1.1) t ∧
        DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.1)) t ∧
        Dynamics.totalMass m • deriv (deriv (fun s ↦ (z s).1.1)) t = 0 ∧
        (∀ p : OrderedPair N, DifferentiableAt ℝ (fun s ↦ (z s).1.2 p) t ∧
          DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.2 p)) t ∧
          pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ (z s).1.2 p)) t -
            ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
              tripletReducedMass m p.1.1 p.1.2 n •
                (deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.1 p.1.2)) t +
                 deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.2 n)) t +
                 deriv (deriv (fun s ↦ pairVec (z s).1.2 n p.1.1)) t) +
            symPairForce v p.1.1 p.1.2 ((z t).1.2 p) -
            multiplierSum (z t).2 p.1.1 p.1.2 = 0) ∧ IsRealizable (z t).1.2) := by rfl

lemma isPairEulerLagrangeOn_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : Fin N → ℝ} {v : OrderedPair N → E → ℝ} {z : ℝ → PairState N E} {I : Set ℝ} :
    IsPairEulerLagrangeOn m v z I ↔
      ∀ t ∈ I,
        DifferentiableAt ℝ (fun s ↦ (z s).1.1) t ∧
        DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.1)) t ∧
        Dynamics.totalMass m • deriv (deriv (fun s ↦ (z s).1.1)) t = 0 ∧
        (∀ p : OrderedPair N, DifferentiableAt ℝ (fun s ↦ (z s).1.2 p) t ∧
          DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.2 p)) t ∧
          pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ (z s).1.2 p)) t -
            ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
              tripletReducedMass m p.1.1 p.1.2 n •
                (deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.1 p.1.2)) t +
                 deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.2 n)) t +
                 deriv (deriv (fun s ↦ pairVec (z s).1.2 n p.1.1)) t) +
            symPairForce v p.1.1 p.1.2 ((z t).1.2 p) -
            multiplierSum (z t).2 p.1.1 p.1.2 = 0) ∧ IsRealizable (z t).1.2 := by rfl

private noncomputable def clmR (N : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    PairState N E →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E (OrderedPair N → E)).comp
    (ContinuousLinearMap.fst ℝ (PairConfig N E) (OrderedTriplet N → E))

private noncomputable def clmQ (N : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : OrderedPair N) : PairState N E →L[ℝ] E :=
  (ContinuousLinearMap.proj (R := ℝ) p).comp
    ((ContinuousLinearMap.snd ℝ E (OrderedPair N → E)).comp
      (ContinuousLinearMap.fst ℝ (PairConfig N E) (OrderedTriplet N → E)))

private noncomputable def clmPairVec (N : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (i j : Fin N) : PairState N E →L[ℝ] E :=
  (pairVecCLM i j).comp
    ((ContinuousLinearMap.snd ℝ E (OrderedPair N → E)).comp
      (ContinuousLinearMap.fst ℝ (PairConfig N E) (OrderedTriplet N → E)))

private noncomputable def clmTripletSum (N : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (tr : OrderedTriplet N) : PairState N E →L[ℝ] E :=
  clmPairVec N E tr.1.1 tr.1.2.1 + clmPairVec N E tr.1.2.1 tr.1.2.2 +
    clmPairVec N E tr.1.2.2 tr.1.1

private noncomputable def clmPhi (N : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (tr : OrderedTriplet N) : PairState N E →L[ℝ] E :=
  (ContinuousLinearMap.proj (R := ℝ) tr).comp
    (ContinuousLinearMap.snd ℝ (PairConfig N E) (OrderedTriplet N → E))

section CLMHelpers

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma clmR_apply (x : PairState N E) : clmR N E x = x.1.1 := rfl
private lemma clmQ_apply (p : OrderedPair N) (x : PairState N E) : clmQ N E p x = x.1.2 p := rfl
private lemma clmPairVec_apply (i j : Fin N) (x : PairState N E) :
    clmPairVec N E i j x = pairVec x.1.2 i j := by simp [clmPairVec]
private lemma clmTripletSum_apply (tr : OrderedTriplet N) (x : PairState N E) :
    clmTripletSum N E tr x = pairVec x.1.2 tr.1.1 tr.1.2.1 +
      pairVec x.1.2 tr.1.2.1 tr.1.2.2 + pairVec x.1.2 tr.1.2.2 tr.1.1 := by
  simp [clmTripletSum, clmPairVec_apply]
private lemma clmPhi_apply (tr : OrderedTriplet N) (x : PairState N E) :
    clmPhi N E tr x = x.2 tr := rfl

private lemma contDiffAt_two_deriv {z : ℝ → PairState N E} {t : ℝ} (hz : ContDiffAt ℝ 2 z t) :
    DifferentiableAt ℝ (deriv z) t :=
  ((hz.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const).differentiableAt one_ne_zero

private lemma deriv_deriv_clm_eq {z : ℝ → PairState N E} {t : ℝ} (hz : ContDiffAt ℝ 2 z t)
    (L : PairState N E →L[ℝ] E) :
    DifferentiableAt ℝ (fun s ↦ L (z s)) t ∧
    DifferentiableAt ℝ (deriv (fun s ↦ L (z s))) t ∧
    deriv (deriv (fun s ↦ L (z s))) t = L (deriv (deriv z) t) := by
  have hz1 : DifferentiableAt ℝ z t := (hz.of_le one_le_two).differentiableAt one_ne_zero
  have hz2 : DifferentiableAt ℝ (deriv z) t := contDiffAt_two_deriv hz
  have hEq : (fun s ↦ deriv (fun r ↦ L (z r)) s) =ᶠ[𝓝 t] (fun s ↦ L (deriv z s)) := by
    filter_upwards [hz.eventually (by simp)] with s hs
    exact (L.hasFDerivAt.comp_hasDerivAt s
      ((hs.of_le one_le_two).differentiableAt one_ne_zero).hasDerivAt).deriv
  refine ⟨L.differentiableAt.comp t hz1,
    hEq.differentiableAt_iff.mpr (L.differentiableAt.comp t hz2), ?_⟩
  rw [hEq.deriv_eq]; exact (L.hasFDerivAt.comp_hasDerivAt t hz2.hasDerivAt).deriv

end CLMHelpers

private noncomputable def quadFormDerivCLM {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c : ℝ) (L : PairState N E →L[ℝ] E) :
    PairState N E →L[ℝ] (PairState N E →L[ℝ] ℝ) :=
  c • ((ContinuousLinearMap.compL ℝ (PairState N E) E ℝ).flip L).comp ((innerSL ℝ).comp L)

private lemma quadFormDerivCLM_apply [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (L : PairState N E →L[ℝ] E) (x y : PairState N E) :
    quadFormDerivCLM c L x y = c * ⟪L x, L y⟫_ℝ := by simp [quadFormDerivCLM]

private lemma hasFDerivAt_quadForm [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (c : ℝ) (L : PairState N E →L[ℝ] E) (u : PairState N E) :
    HasFDerivAt (fun x ↦ (1 / 2 : ℝ) * c * ‖L x‖ ^ 2) (quadFormDerivCLM c L u) u := by
  have h := ((L.hasFDerivAt (x := u)).norm_sq).const_mul ((1 / 2 : ℝ) * c)
  convert h using 1; refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [quadFormDerivCLM_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]; ring

private noncomputable def velDerivCLM (N : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : Fin N → ℝ) :
    PairState N E →L[ℝ] (PairState N E →L[ℝ] ℝ) :=
  quadFormDerivCLM (Dynamics.totalMass m) (clmR N E) +
    ∑ p : OrderedPair N, quadFormDerivCLM (pairReducedMass m p.1.1 p.1.2) (clmQ N E p) -
    ∑ tr : OrderedTriplet N,
      quadFormDerivCLM (tripletReducedMass m tr.1.1 tr.1.2.1 tr.1.2.2) (clmTripletSum N E tr)

private lemma fderiv_pairLagrangian_vel [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (s : ℝ) (z₀ u₀ : PairState N E) :
    fderiv ℝ (fun u ↦ pairLagrangian m v s z₀ u) u₀ = velDerivCLM N E m u₀ := by
  have h1 := hasFDerivAt_quadForm (Dynamics.totalMass m) (clmR N E) u₀
  have h2 := HasFDerivAt.fun_sum (u := Finset.univ) fun (p : OrderedPair N) _ ↦
    hasFDerivAt_quadForm (pairReducedMass m p.1.1 p.1.2) (clmQ N E p) u₀
  have h3 := HasFDerivAt.fun_sum (u := Finset.univ) fun (tr : OrderedTriplet N) _ ↦
    hasFDerivAt_quadForm (tripletReducedMass m tr.1.1 tr.1.2.1 tr.1.2.2)
      (clmTripletSum N E tr) u₀
  have hkin : HasFDerivAt (fun u ↦ pairKineticEnergy m u.1.1 u.1.2)
      (velDerivCLM N E m u₀) u₀ := by
    convert (h1.add h2).sub h3 using 1
    · ext u; simp [pairKineticEnergy_def, clmR_apply, clmQ_apply, clmTripletSum_apply]
    · simp only [velDerivCLM, sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply]
  have hconst := hasFDerivAt_const (𝕜 := ℝ)
    (-∑ p : OrderedPair N, v p (z₀.1.2 p) + ∑ tr : OrderedTriplet N,
      ⟪z₀.2 tr, pairVec z₀.1.2 tr.1.1 tr.1.2.1 + pairVec z₀.1.2 tr.1.2.1 tr.1.2.2 +
        pairVec z₀.1.2 tr.1.2.2 tr.1.1⟫_ℝ) u₀
  simpa only [add_zero, pairLagrangian_def, sub_eq_add_neg, add_assoc] using
    (hkin.fun_add hconst).fderiv

private noncomputable def posDerivCLM (N : ℕ) (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : OrderedPair N → E → ℝ) (y₀ : PairState N E) : PairState N E →L[ℝ] ℝ :=
  -(∑ p : OrderedPair N, (fderiv ℝ (v p) (y₀.1.2 p)).comp (clmQ N E p)) +
    ∑ tr : OrderedTriplet N,
      ((innerSL ℝ (clmPhi N E tr y₀)).comp (clmTripletSum N E tr) +
       (innerSL ℝ (clmTripletSum N E tr y₀)).comp (clmPhi N E tr))

private lemma fderiv_pairLagrangian_pos [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (t : ℝ) (vel y₀ : PairState N E)
    (hv : ∀ p : OrderedPair N, DifferentiableAt ℝ (v p) (y₀.1.2 p)) :
    fderiv ℝ (fun y ↦ pairLagrangian m v t y vel) y₀ = posDerivCLM N E v y₀ := by
  have hkin := hasFDerivAt_const (𝕜 := ℝ) (pairKineticEnergy m vel.1.1 vel.1.2) y₀
  have hvsum : HasFDerivAt (fun y : PairState N E ↦ ∑ p : OrderedPair N, v p (clmQ N E p y))
      (∑ p : OrderedPair N, (fderiv ℝ (v p) (y₀.1.2 p)).comp (clmQ N E p)) y₀ :=
    HasFDerivAt.fun_sum fun p _ ↦ (hv p).hasFDerivAt.comp y₀ (clmQ N E p).hasFDerivAt
  have htri : HasFDerivAt
      (fun y : PairState N E ↦ ∑ tr : OrderedTriplet N,
        ⟪clmPhi N E tr y, clmTripletSum N E tr y⟫_ℝ)
      (∑ tr : OrderedTriplet N,
        ((innerSL ℝ (clmPhi N E tr y₀)).comp (clmTripletSum N E tr) +
         (innerSL ℝ (clmTripletSum N E tr y₀)).comp (clmPhi N E tr))) y₀ := by
    refine HasFDerivAt.fun_sum fun tr _ ↦ ?_
    have hi := ((clmPhi N E tr).hasFDerivAt (x := y₀)).inner ℝ
      ((clmTripletSum N E tr).hasFDerivAt (x := y₀))
    convert hi using 1; refine ContinuousLinearMap.ext fun δ ↦ ?_
    simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.prod_apply]
    rw [real_inner_comm (clmTripletSum N E tr y₀) (clmPhi N E tr δ)]
  have hL : (fun y ↦ pairLagrangian m v t y vel) =
      (fun y ↦ pairKineticEnergy m vel.1.1 vel.1.2 -
        ∑ p : OrderedPair N, v p (clmQ N E p y) +
        ∑ tr : OrderedTriplet N, ⟪clmPhi N E tr y, clmTripletSum N E tr y⟫_ℝ) := by
    ext y; simp only [pairLagrangian_def, clmQ_apply, clmPhi_apply, clmTripletSum_apply]
  rw [hL, ((hkin.fun_sub hvsum).fun_add htri).fderiv, zero_sub]; rfl

private lemma contDiffAt_pairLagrangian [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : Fin N → ℝ} {v : OrderedPair N → E → ℝ} {t₀ : ℝ} {st vel : PairState N E}
    (hv : ∀ p : OrderedPair N, ContDiffAt ℝ 2 (v p) (st.1.2 p)) :
    ContDiffAt ℝ 2
      (Function.uncurry (fun t (p : PairState N E × PairState N E) ↦
        pairLagrangian m v t p.1 p.2)) (t₀, (st, vel)) := by
  let pPos : ℝ × PairState N E × PairState N E →L[ℝ] PairState N E :=
    (ContinuousLinearMap.fst ℝ (PairState N E) (PairState N E)).comp
      (ContinuousLinearMap.snd ℝ ℝ (PairState N E × PairState N E))
  let pVel : ℝ × PairState N E × PairState N E →L[ℝ] PairState N E :=
    (ContinuousLinearMap.snd ℝ (PairState N E) (PairState N E)).comp
      (ContinuousLinearMap.snd ℝ ℝ (PairState N E × PairState N E))
  have hT1 : ContDiff ℝ 2 (fun w : ℝ × PairState N E × PairState N E ↦
      (1 / 2 : ℝ) * Dynamics.totalMass m * ‖((clmR N E).comp pVel) w‖ ^ 2) :=
    contDiff_const.mul (((clmR N E).comp pVel).contDiff.norm_sq ℝ)
  have hT2 : ContDiff ℝ 2 (fun w : ℝ × PairState N E × PairState N E ↦
      ∑ p : OrderedPair N,
        (1 / 2 : ℝ) * pairReducedMass m p.1.1 p.1.2 * ‖((clmQ N E p).comp pVel) w‖ ^ 2) :=
    ContDiff.sum fun p _ ↦ contDiff_const.mul (((clmQ N E p).comp pVel).contDiff.norm_sq ℝ)
  have hT3 : ContDiff ℝ 2 (fun w : ℝ × PairState N E × PairState N E ↦
      ∑ tr : OrderedTriplet N,
        (1 / 2 : ℝ) * tripletReducedMass m tr.1.1 tr.1.2.1 tr.1.2.2 *
          ‖((clmTripletSum N E tr).comp pVel) w‖ ^ 2) :=
    ContDiff.sum fun tr _ ↦
      contDiff_const.mul (((clmTripletSum N E tr).comp pVel).contDiff.norm_sq ℝ)
  have hV : ContDiffAt ℝ 2 (fun w : ℝ × PairState N E × PairState N E ↦
      ∑ p : OrderedPair N, v p (((clmQ N E p).comp pPos) w)) (t₀, (st, vel)) :=
    ContDiffAt.sum fun p _ ↦
      (hv p).comp (t₀, (st, vel)) (((clmQ N E p).comp pPos).contDiff.contDiffAt)
  have hC : ContDiff ℝ 2 (fun w : ℝ × PairState N E × PairState N E ↦
      ∑ tr : OrderedTriplet N,
        ⟪((clmPhi N E tr).comp pPos) w, ((clmTripletSum N E tr).comp pPos) w⟫_ℝ) :=
    ContDiff.sum fun tr _ ↦
      ((clmPhi N E tr).comp pPos).contDiff.inner ℝ ((clmTripletSum N E tr).comp pPos).contDiff
  have hcomb :=
    (((hT1.contDiffAt.add hT2.contDiffAt).sub hT3.contDiffAt).sub hV).add hC.contDiffAt
  convert hcomb using 1; ext ⟨t, ⟨pos, vel'⟩⟩
  simp only [Function.uncurry_apply_pair, pairLagrangian_def, pairKineticEnergy_def, pPos, pVel,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    clmR_apply, clmQ_apply, clmPhi_apply, clmTripletSum_apply]

private lemma tripletAccel_sum_filter [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : Fin N → ℝ) (qdd : OrderedPair N → E) (p : OrderedPair N) :
    ∑ n : Fin N, tripletReducedMass m p.1.1 p.1.2 n •
        (pairVec qdd p.1.1 p.1.2 + pairVec qdd p.1.2 n + pairVec qdd n p.1.1) =
      ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
        tripletReducedMass m p.1.1 p.1.2 n •
          (pairVec qdd p.1.1 p.1.2 + pairVec qdd p.1.2 n + pairVec qdd n p.1.1) := by
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun n _ hn ↦ ?_).symm
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_ne_iff] at hn
  rcases eq_or_ne n p.1.1 with rfl | h1
  · simp only [pairVec_self, add_zero]; rw [pairVec_swap qdd _ p.1.2]; simp
  · have h2 := hn h1; subst h2
    simp only [pairVec_self, add_zero]; rw [pairVec_swap qdd p.1.1 _]; simp

private lemma vel_sub_pos_eq_pair_inner [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (st veldd : PairState N E)
    (δR : E) (δq : OrderedPair N → E) (δφ : OrderedTriplet N → E) :
    velDerivCLM N E m veldd ((δR, δq), δφ) - posDerivCLM N E v st ((δR, δq), δφ) =
      Dynamics.totalMass m * ⟪veldd.1.1, δR⟫_ℝ -
        ∑ tr : OrderedTriplet N,
          ⟪δφ tr, pairVec st.1.2 tr.1.1 tr.1.2.1 + pairVec st.1.2 tr.1.2.1 tr.1.2.2 +
            pairVec st.1.2 tr.1.2.2 tr.1.1⟫_ℝ +
        ∑ p : OrderedPair N,
          ⟪pairReducedMass m p.1.1 p.1.2 • veldd.1.2 p -
            ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
              tripletReducedMass m p.1.1 p.1.2 n •
                (pairVec veldd.1.2 p.1.1 p.1.2 + pairVec veldd.1.2 p.1.2 n +
                  pairVec veldd.1.2 n p.1.1) +
            symPairForce v p.1.1 p.1.2 (st.1.2 p) - multiplierSum (N := N) st.2 p.1.1 p.1.2,
            δq p⟫_ℝ := by
  let A₁ : Fin N → Fin N → Fin N → E := fun i j k ↦
    tripletReducedMass m i j k • (pairVec veldd.1.2 i j + pairVec veldd.1.2 j k +
      pairVec veldd.1.2 k i)
  have hA12 (i j k : Fin N) : A₁ j i k = -A₁ i j k := by
    have hv : pairVec veldd.1.2 j i + pairVec veldd.1.2 i k + pairVec veldd.1.2 k j =
        -(pairVec veldd.1.2 i j + pairVec veldd.1.2 j k + pairVec veldd.1.2 k i) := by
      rw [pairVec_swap _ j i, pairVec_swap _ i k, pairVec_swap _ k j]; abel
    simp only [A₁, tripletReducedMass_def, hv, smul_neg]; congr 2; ring
  have hA23 (i j k : Fin N) : A₁ i k j = -A₁ i j k := by
    have hv : pairVec veldd.1.2 i k + pairVec veldd.1.2 k j + pairVec veldd.1.2 j i =
        -(pairVec veldd.1.2 i j + pairVec veldd.1.2 j k + pairVec veldd.1.2 k i) := by
      rw [pairVec_swap _ i k, pairVec_swap _ k j, pairVec_swap _ j i]; abel
    simp only [A₁, tripletReducedMass_def, hv, smul_neg]; congr 2; ring
  have ht1 := sum_orderedTriplet_inner_eq_sum_orderedPair A₁ hA12 hA23 δq
  have ht2 := sum_orderedTriplet_inner_eq_sum_orderedPair (signedMultiplier st.2)
    (signedMultiplier_swap_left _) (signedMultiplier_swap_right _) δq
  have hV : velDerivCLM N E m veldd ((δR, δq), δφ) =
      Dynamics.totalMass m * ⟪veldd.1.1, δR⟫_ℝ +
        ∑ p : OrderedPair N, ⟪pairReducedMass m p.1.1 p.1.2 • veldd.1.2 p, δq p⟫_ℝ -
        ∑ p : OrderedPair N, ⟪∑ n : Fin N, A₁ p.1.1 p.1.2 n, δq p⟫_ℝ := by
    rw [← ht1]
    simp only [velDerivCLM, sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply,
      quadFormDerivCLM_apply, clmR_apply, clmQ_apply, clmTripletSum_apply]
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [real_inner_smul_left]
    · exact Finset.sum_congr rfl fun tr _ ↦ by simp only [A₁, real_inner_smul_left]
  have hP : posDerivCLM N E v st ((δR, δq), δφ) =
      -∑ p : OrderedPair N, ⟪symPairForce v p.1.1 p.1.2 (st.1.2 p), δq p⟫_ℝ +
        ∑ tr : OrderedTriplet N,
          ⟪δφ tr, pairVec st.1.2 tr.1.1 tr.1.2.1 + pairVec st.1.2 tr.1.2.1 tr.1.2.2 +
            pairVec st.1.2 tr.1.2.2 tr.1.1⟫_ℝ +
        ∑ p : OrderedPair N, ⟪multiplierSum st.2 p.1.1 p.1.2, δq p⟫_ℝ := by
    simp_rw [multiplierSum_def]; rw [← ht2]
    simp only [posDerivCLM, add_apply, neg_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, clmQ_apply, clmPhi_apply, clmTripletSum_apply,
      innerSL_apply_apply]
    rw [Finset.sum_add_distrib]; conv_lhs => rhs; rw [add_comm]
    rw [← add_assoc]
    congr 1
    · congr 1
      · congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [symPairForce_def, InnerProductSpace.toDual_symm_apply]
        have hfp : symPairPotential v p.1.1 p.1.2 = v p := by
          ext x; exact symPairPotential_of_lt v p.2 x
        rw [hfp]
      · exact Finset.sum_congr rfl fun tr _ ↦ real_inner_comm _ _
    · exact Finset.sum_congr rfl fun tr _ ↦ by rw [signedMultiplier_of_lt_lt st.2 tr.2.1 tr.2.2]
  rw [hV, hP]; simp_rw [← tripletAccel_sum_filter m veldd.1.2, A₁]
  simp only [inner_sub_left, inner_add_left, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  abel

private lemma velDeriv_eq_posDeriv_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : Fin N → ℝ} {v : OrderedPair N → E → ℝ} {z : ℝ → PairState N E}
    {t : ℝ} (hz2 : ContDiffAt ℝ 2 z t) :
    velDerivCLM N E m (deriv (deriv z) t) = posDerivCLM N E v (z t) ↔
      DifferentiableAt ℝ (fun s ↦ (z s).1.1) t ∧
      DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.1)) t ∧
      Dynamics.totalMass m • deriv (deriv (fun s ↦ (z s).1.1)) t = 0 ∧
      (∀ p : OrderedPair N,
        DifferentiableAt ℝ (fun s ↦ (z s).1.2 p) t ∧
        DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.2 p)) t ∧
        pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ (z s).1.2 p)) t -
          ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
            tripletReducedMass m p.1.1 p.1.2 n •
              (deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.1 p.1.2)) t +
               deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.2 n)) t +
               deriv (deriv (fun s ↦ pairVec (z s).1.2 n p.1.1)) t) +
          symPairForce v p.1.1 p.1.2 ((z t).1.2 p) -
          multiplierSum (z t).2 p.1.1 p.1.2 = 0) ∧
      IsRealizable (z t).1.2 := by
  obtain ⟨hRd₁, hRd₂, hRd_eq⟩ := deriv_deriv_clm_eq hz2 (clmR N E)
  have hR1 : (deriv (deriv z) t).1.1 = deriv (deriv (fun s ↦ (z s).1.1)) t := by
    simpa [clmR_apply] using hRd_eq.symm
  have hqp (p : OrderedPair N) : deriv (deriv (fun s ↦ (z s).1.2 p)) t =
      (deriv (deriv z) t).1.2 p := by
    obtain ⟨_, _, hq_eq⟩ := deriv_deriv_clm_eq hz2 (clmQ N E p); simpa [clmQ_apply] using hq_eq
  have hpv (i j : Fin N) : deriv (deriv (fun s ↦ pairVec (z s).1.2 i j)) t =
      pairVec (deriv (deriv z) t).1.2 i j := by
    obtain ⟨_, _, hpv⟩ := deriv_deriv_clm_eq hz2 (clmPairVec N E i j)
    simpa [clmPairVec_apply] using hpv
  let ode (p : OrderedPair N) : E :=
    pairReducedMass m p.1.1 p.1.2 • (deriv (deriv z) t).1.2 p -
      ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
        tripletReducedMass m p.1.1 p.1.2 n •
          (pairVec (deriv (deriv z) t).1.2 p.1.1 p.1.2 +
           pairVec (deriv (deriv z) t).1.2 p.1.2 n +
           pairVec (deriv (deriv z) t).1.2 n p.1.1) +
      symPairForce v p.1.1 p.1.2 ((z t).1.2 p) - multiplierSum (z t).2 p.1.1 p.1.2
  constructor
  · intro heq
    have hzero (δR : E) (δq : OrderedPair N → E) (δφ : OrderedTriplet N → E) :
        velDerivCLM N E m (deriv (deriv z) t) ((δR, δq), δφ) -
          posDerivCLM N E v (z t) ((δR, δq), δφ) = 0 := by rw [heq, sub_self]
    have hR : Dynamics.totalMass m • deriv (deriv (fun s ↦ (z s).1.1)) t = 0 := by
      refine ext_inner_right ℝ fun δR ↦ ?_
      have h0 := hzero δR 0 0; rw [vel_sub_pos_eq_pair_inner] at h0
      simp only [Pi.zero_apply, inner_zero_right, inner_zero_left, Finset.sum_const_zero,
        sub_zero, add_zero] at h0
      rw [inner_zero_left, ← hR1, real_inner_smul_left, h0]
    have hq_tri (tr : OrderedTriplet N) :
        pairVec (z t).1.2 tr.1.1 tr.1.2.1 + pairVec (z t).1.2 tr.1.2.1 tr.1.2.2 +
          pairVec (z t).1.2 tr.1.2.2 tr.1.1 = 0 := by
      let w := pairVec (z t).1.2 tr.1.1 tr.1.2.1 + pairVec (z t).1.2 tr.1.2.1 tr.1.2.2 +
        pairVec (z t).1.2 tr.1.2.2 tr.1.1
      have h0 := hzero 0 0 (Pi.single tr w); rw [vel_sub_pos_eq_pair_inner] at h0
      simp only [Pi.zero_apply, inner_zero_right, mul_zero, zero_sub, Finset.sum_const_zero,
        add_zero, neg_eq_zero] at h0
      rw [Finset.sum_eq_single tr] at h0
      · simp only [Pi.single_eq_same] at h0; exact inner_self_eq_zero.mp h0
      · intro tr' _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hmem; exact absurd (Finset.mem_univ tr) hmem
    have hreal : IsRealizable (z t).1.2 := by
      rw [isRealizable_iff]; intro i j k _ _ _
      let C : Fin N → Fin N → Fin N → E := fun a b c ↦
        pairVec (z t).1.2 a b + pairVec (z t).1.2 b c + pairVec (z t).1.2 c a
      have hC12 (a b c : Fin N) : C b a c = -C a b c := by
        simp only [C]; rw [pairVec_swap _ b a, pairVec_swap _ a c, pairVec_swap _ c b]; abel
      have hC23 (a b c : Fin N) : C a c b = -C a b c := by
        simp only [C]; rw [pairVec_swap _ a c, pairVec_swap _ c b, pairVec_swap _ b a]; abel
      exact alt3_eq_of_lt_lt C (fun _ _ _ ↦ 0) hC12 hC23 (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun hij hjk ↦ hq_tri ⟨(_, _, _), hij, hjk⟩) i j k
    refine ⟨hRd₁, hRd₂, hR, fun p ↦ ?_, hreal⟩
    obtain ⟨hq₁, hq₂, _⟩ := deriv_deriv_clm_eq hz2 (clmQ N E p)
    refine ⟨hq₁, hq₂, ?_⟩
    have h0 := hzero 0 (Pi.single p (ode p)) 0; rw [vel_sub_pos_eq_pair_inner] at h0
    simp only [Pi.zero_apply, inner_zero_right, inner_zero_left, mul_zero,
      Finset.sum_const_zero, sub_zero, zero_add] at h0
    rw [Finset.sum_eq_single p] at h0
    · simp only [Pi.single_eq_same] at h0
      have h0' := inner_self_eq_zero.mp (by change ⟪ode p, ode p⟫_ℝ = 0 at h0; exact h0)
      rw [hqp p]; simp_rw [hpv]; exact h0'
    · intro p' _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hmem; exact absurd (Finset.mem_univ p) hmem
  · rintro ⟨_, _, hR, hq, hreal⟩
    refine ContinuousLinearMap.ext fun ⟨⟨δR, δq⟩, δφ⟩ ↦ ?_; rw [← sub_eq_zero]
    change velDerivCLM N E m (deriv (deriv z) t) ((δR, δq), δφ) -
        posDerivCLM N E v (z t) ((δR, δq), δφ) = 0
    rw [vel_sub_pos_eq_pair_inner]
    have hR0 : Dynamics.totalMass m * ⟪(deriv (deriv z) t).1.1, δR⟫_ℝ = 0 := by
      rw [← real_inner_smul_left, hR1, hR, inner_zero_left]
    have htri0 : ∑ tr : OrderedTriplet N,
        ⟪δφ tr, pairVec (z t).1.2 tr.1.1 tr.1.2.1 + pairVec (z t).1.2 tr.1.2.1 tr.1.2.2 +
          pairVec (z t).1.2 tr.1.2.2 tr.1.1⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun tr _ ↦ by rw [hreal.triangle, inner_zero_right]
    have hsum0 : ∑ p : OrderedPair N, ⟪ode p, δq p⟫_ℝ = 0 := Finset.sum_eq_zero fun p _ ↦ by
      have hp := (hq p).2.2; rw [hqp p] at hp; simp_rw [hpv] at hp
      change ode p = 0 at hp; rw [hp, inner_zero_left]
    change _ - _ + ∑ p : OrderedPair N, ⟪ode p, δq p⟫_ℝ = 0
    rw [hR0, htri0, hsum0, sub_zero, add_zero]

/-- **Hamilton's Principle in Pair Space (Eqs. `euler`, `motion`)**: for `2 ≤ n ≤ ∞`, a `C^n`
curve `z` on `[a, b]` along which each pairwise potential `v p` is `C^2` is a stationary point of
the pair-space action `pairLagrangian m v` iff it solves `IsPairEulerLagrangeOn m v z (uIoo a b)`.
-/
theorem isActionStationary_pairLagrangian_iff [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {n : WithTop ℕ∞} (hn : 2 ≤ n) (hn' : n ≤ ∞)
    (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) {z : ℝ → PairState N E} {a b : ℝ}
    (hz : ∀ t ∈ uIcc a b, ContDiffAt ℝ n z t)
    (hv : ∀ t ∈ uIcc a b, ∀ p : OrderedPair N, ContDiffAt ℝ 2 (v p) ((z t).1.2 p)) :
    TauCeti.IsActionStationary n (fun t (p : PairState N E × PairState N E) ↦
        pairLagrangian m v t p.1 p.2) z a b ↔
      IsPairEulerLagrangeOn m v z (uIoo a b) := by
  have hL : ∀ t ∈ uIcc a b,
      ContDiffAt ℝ 2 (Function.uncurry
        (fun s (p : PairState N E × PairState N E) ↦ pairLagrangian m v s p.1 p.2))
        (t, (z t, deriv z t)) := fun t ht ↦ contDiffAt_pairLagrangian (hv t ht)
  rw [TauCeti.isActionStationary_iff_eulerLagrange hn hn' hz hL, isPairEulerLagrangeOn_iff]
  have hvel_eq :
      (fun s ↦ fderiv ℝ (fun u ↦ pairLagrangian m v s (z s) u) (deriv z s)) =
        (fun s ↦ velDerivCLM N E m (deriv z s)) :=
    funext fun s ↦ fderiv_pairLagrangian_vel m v s (z s) (deriv z s)
  rw [hvel_eq]
  refine forall₂_congr fun t ht ↦ ?_
  have ht' := uIoo_subset_uIcc_self ht
  have hz2 : ContDiffAt ℝ 2 z t := (hz t ht').of_le hn
  have hvel_deriv : HasDerivAt (fun s ↦ velDerivCLM N E m (deriv z s))
      (velDerivCLM N E m (deriv (deriv z) t)) t :=
    (velDerivCLM N E m).hasFDerivAt.comp_hasDerivAt t (contDiffAt_two_deriv hz2).hasDerivAt
  have hv1 : ∀ p : OrderedPair N, DifferentiableAt ℝ (v p) ((z t).1.2 p) := fun p ↦
    ((hv t ht' p).of_le one_le_two).differentiableAt one_ne_zero
  rw [fderiv_pairLagrangian_pos m v t (deriv z t) (z t) hv1, ← velDeriv_eq_posDeriv_iff hz2]
  exact ⟨fun h ↦ hvel_deriv.unique h, fun h ↦ hvel_deriv.congr_deriv h⟩

end EulerLagrange

/-! ### Appendix B algebraic relations and multiplier elimination -/

section AppendixB

variable {N : ℕ} {E : Type*}

/-- Full-sum version of Eq. `sumjij`: `∑ j : Fin N, multiplierSum phi i j = 0`. -/
theorem sum_univ_multiplierSum_eq_zero [AddCommGroup E] (phi : OrderedTriplet N → E)
    (i : Fin N) : ∑ j : Fin N, multiplierSum phi i j = 0 := by
  simp_rw [multiplierSum_def]; rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (fun p ↦ (p.2, p.1))
    (fun p ↦ by rw [signedMultiplier_swap_right, neg_add_cancel]) ?_
    (fun _ ↦ Finset.mem_univ _) (fun _ ↦ rfl)
  rintro ⟨a, b⟩ hp hsame
  obtain rfl : b = a := (Prod.ext_iff.mp hsame).1
  rw [signedMultiplier_self_right] at hp; exact hp rfl

/-- Eq. `sumjij`: `∑ j ∈ Finset.univ.erase i, multiplierSum phi i j = 0`. -/
theorem sum_multiplierSum_eq_zero [AddCommGroup E] (phi : OrderedTriplet N → E) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, multiplierSum phi i j = 0 := by
  have h := Finset.add_sum_erase Finset.univ (fun j ↦ multiplierSum phi i j) (Finset.mem_univ i)
  rw [multiplierSum_self, zero_add, sum_univ_multiplierSum_eq_zero] at h; exact h

/-- Partial-sum relation (Eq. `sumjijR`):
`∑_{i < R} ∑_{j ≥ R} multiplierSum phi i j = 0`. -/
theorem sum_multiplierSum_partial [AddCommGroup E] (phi : OrderedTriplet N → E) (R : ℕ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < R),
      ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ R ≤ j.1), multiplierSum phi i j = 0 := by
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N ↦ i.1 < R)
  have hS : ∑ i ∈ S, ∑ j : Fin N, multiplierSum phi i j = 0 :=
    Finset.sum_eq_zero fun i _ ↦ sum_univ_multiplierSum_eq_zero phi i
  have hsplit (i : Fin N) : ∑ j : Fin N, multiplierSum phi i j =
      ∑ j ∈ S, multiplierSum phi i j +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ R ≤ j.1), multiplierSum phi i j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.1 < R)]
    congr 2; ext j; simp [not_lt]
  simp_rw [hsplit, Finset.sum_add_distrib] at hS
  have hdiag : ∑ i ∈ S, ∑ j ∈ S, multiplierSum phi i j = 0 := by
    rw [← Finset.sum_product']
    refine Finset.sum_involution (fun p _ ↦ (p.2, p.1))
      (fun p _ ↦ by rw [multiplierSum_swap, neg_add_cancel]) ?_
      (fun _ hp ↦ Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).2,
        (Finset.mem_product.mp hp).1⟩) (fun _ _ ↦ rfl)
    rintro ⟨a, b⟩ _ hp hsame
    obtain rfl : b = a := (Prod.ext_iff.mp hsame).1
    rw [multiplierSum_self] at hp; exact hp rfl
  rw [hdiag, zero_add] at hS; exact hS

/-- Choosing `R = N - 1` in Eq. `sumjijR` gives `∑_{i ≠ last} J_{i, last} = 0` (L683). -/
theorem sum_multiplierSum_last [AddCommGroup E] (hN : 0 < N) (phi : OrderedTriplet N → E) :
    ∑ i ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
      multiplierSum phi i ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ = 0 := by
  let last : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  have hlast : last.val = N - 1 := rfl
  have hpart := sum_multiplierSum_partial phi (N - 1)
  have hfilt₁ : Finset.univ.filter (fun i : Fin N ↦ i.1 < N - 1) = Finset.univ.erase last := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
      Fin.ext_iff, and_true, hlast]
    exact ⟨Nat.ne_of_lt, fun h ↦ lt_of_le_of_ne (Nat.le_pred_of_lt i.isLt) h⟩
  have hfilt₂ : Finset.univ.filter (fun j : Fin N ↦ N - 1 ≤ j.1) = {last} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
      hlast]
    exact ⟨fun h ↦ le_antisymm (Nat.le_pred_of_lt j.isLt) h, fun h ↦ le_of_eq h.symm⟩
  rw [hfilt₁, hfilt₂] at hpart; simpa using hpart

/-- Rewritten form of `sum_multiplierSum_last` matching L683:
`∑_{i ≠ last} J_{i, last} = - ∑_{j ≠ last} J_{last, j}`. -/
theorem sum_multiplierSum_last_eq_neg [AddCommGroup E] (hN : 0 < N) (phi : OrderedTriplet N → E) :
    ∑ i ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
        multiplierSum phi i ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ =
      -∑ j ∈ Finset.univ.erase ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩,
        multiplierSum phi ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ j := by
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ multiplierSum_swap phi _ j

section ForceAndElimination

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

@[simp]
theorem symPairForce_self (v : OrderedPair N → E → ℝ) (i : Fin N) (x : E) :
    symPairForce v i i x = 0 := by
  have h0 : symPairPotential v i i = 0 := by ext y; simp
  rw [symPairForce_def, h0, fderiv_zero]; simp

/-- Newton's third law (L700): `symPairForce v j i (-x) = -symPairForce v i j x`. -/
theorem symPairForce_swap (v : OrderedPair N → E → ℝ) (i j : Fin N) (x : E) :
    symPairForce v j i (-x) = -symPairForce v i j x := by
  rw [symPairForce_def, symPairForce_def, ← map_neg]; congr 1
  have hpot : symPairPotential v j i = fun y ↦ symPairPotential v i j (-y) := by
    ext y; conv_lhs => rw [← neg_neg y]; exact symPairPotential_swap v i j (-y)
  rw [hpot]
  by_cases hf : DifferentiableAt ℝ (symPairPotential v i j) x
  · have hf' : DifferentiableAt ℝ (symPairPotential v i j) (-(-x)) := by rwa [neg_neg]
    have hg := hf'.hasFDerivAt.comp (-x) (hasFDerivAt_id (-x)).neg
    change fderiv ℝ (symPairPotential v i j ∘ Neg.neg) (-x) = _
    rw [hg.fderiv]; refine ContinuousLinearMap.ext fun y ↦ ?_; simp [neg_neg]
  · have hng : ¬DifferentiableAt ℝ (fun y ↦ symPairPotential v i j (-y)) (-x) := by
      intro hg; apply hf; have hcomp := hg.comp x differentiableAt_id.neg
      change DifferentiableAt ℝ (fun y ↦ symPairPotential v i j (-(-y))) x at hcomp
      simpa only [neg_neg] using hcomp
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hng, neg_zero]

theorem tripletForceResidual_cycle (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i j k : Fin N) :
    tripletForceResidual m v q j k i = tripletForceResidual m v q i j k := by
  simp only [tripletForceResidual_def]; abel

theorem tripletForceResidual_swap_left (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i j k : Fin N) :
    tripletForceResidual m v q j i k = -tripletForceResidual m v q i j k := by
  simp only [tripletForceResidual_def]
  rw [pairReducedMass_comm m j i, pairReducedMass_comm m i k, pairReducedMass_comm m k j,
    pairVec_swap q j i, pairVec_swap q i k, pairVec_swap q k j,
    symPairForce_swap, symPairForce_swap, symPairForce_swap, smul_neg, smul_neg, smul_neg]; abel

theorem tripletForceResidual_swap_right (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i j k : Fin N) :
    tripletForceResidual m v q i k j = -tripletForceResidual m v q i j k := by
  rw [tripletForceResidual_cycle m v q j i k, tripletForceResidual_swap_left]

@[simp]
theorem tripletForceResidual_self_left (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i k : Fin N) : tripletForceResidual m v q i i k = 0 := by
  rw [tripletForceResidual_def, pairVec_self, symPairForce_self, smul_zero, zero_add,
    pairReducedMass_comm m k i, pairVec_swap q k i, symPairForce_swap, smul_neg, neg_add_cancel]

@[simp]
theorem tripletForceResidual_self_right (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i j : Fin N) : tripletForceResidual m v q i j j = 0 := by
  rw [← tripletForceResidual_cycle, tripletForceResidual_self_left]

@[simp]
theorem tripletForceResidual_self_outer (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i j : Fin N) : tripletForceResidual m v q i j i = 0 := by
  rw [tripletForceResidual_cycle, tripletForceResidual_self_left]

/-- Cocycle identity for `tripletForceResidual` (Eq. `app:Fijk`, L706). -/
theorem tripletForceResidual_cocycle (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i j k l : Fin N) :
    tripletForceResidual m v q i j k =
      tripletForceResidual m v q i j l + tripletForceResidual m v q j k l +
        tripletForceResidual m v q k i l := by
  simp only [tripletForceResidual_def]
  have hrev (a b : Fin N) : (pairReducedMass m b a)⁻¹ • symPairForce v b a (pairVec q b a) =
      -((pairReducedMass m a b)⁻¹ • symPairForce v a b (pairVec q a b)) := by
    rw [pairReducedMass_comm m b a, pairVec_swap q a b, symPairForce_swap, smul_neg]
  rw [hrev l i, hrev l j, hrev l k]; abel

theorem multiplierSumFormula_swap (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i j : Fin N) :
    multiplierSumFormula m v q j i = -multiplierSumFormula m v q i j := by
  simp only [multiplierSumFormula_def, pairReducedMass_comm m j i, ← smul_neg]; congr 1
  have hfilt : Finset.univ.filter (fun k : Fin N ↦ k ≠ j ∧ k ≠ i) =
      Finset.univ.filter (fun k : Fin N ↦ k ≠ i ∧ k ≠ j) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact and_comm
  rw [hfilt, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [← smul_neg, ← tripletForceResidual_swap_left]

@[simp]
theorem multiplierSumFormula_self (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i : Fin N) : multiplierSumFormula m v q i i = 0 := by
  simp [multiplierSumFormula_def]

private lemma sum_filter_tripletForceResidual_eq_univ (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (f : Fin N → ℝ) (i j : Fin N) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ k ≠ i ∧ k ≠ j),
        f k • tripletForceResidual m v q i j k =
      ∑ k : Fin N, f k • tripletForceResidual m v q i j k := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_ne_iff] at hk
  by_cases h1 : k = i
  · subst h1; simp
  · have h2 := hk h1; subst h2; simp

/-- Full-sum version of Eq. `check1`: `∑ j : Fin N, multiplierSumFormula m v q i j = 0`. -/
theorem sum_univ_multiplierSumFormula_eq_zero (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i : Fin N) : ∑ j : Fin N, multiplierSumFormula m v q i j = 0 := by
  have hterm (j : Fin N) : multiplierSumFormula m v q i j =
      ∑ k : Fin N, (m i * m j * m k / Dynamics.totalMass m ^ 2) •
        tripletForceResidual m v q i j k := by
    rw [multiplierSumFormula_def, sum_filter_tripletForceResidual_eq_univ, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, pairReducedMass_def]; congr 1; ring
  simp_rw [hterm]; rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution (fun p ↦ (p.2, p.1)) ?_ ?_ (fun _ ↦ Finset.mem_univ _)
    (fun _ ↦ rfl)
  · intro p; rw [tripletForceResidual_swap_right, smul_neg]
    have hc : m i * m p.2 * m p.1 / Dynamics.totalMass m ^ 2 =
        m i * m p.1 * m p.2 / Dynamics.totalMass m ^ 2 := by ring
    rw [hc, neg_add_cancel]
  · rintro ⟨a, b⟩ hp hsame
    obtain rfl : b = a := (Prod.ext_iff.mp hsame).1
    rw [tripletForceResidual_self_right, smul_zero] at hp; exact hp rfl

/-- Eq. `check1`: `∑ j ∈ Finset.univ.erase i, multiplierSumFormula m v q i j = 0`. -/
theorem sum_multiplierSumFormula_eq_zero (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ)
    (q : OrderedPair N → E) (i : Fin N) :
    ∑ j ∈ Finset.univ.erase i, multiplierSumFormula m v q i j = 0 := by
  have h := Finset.add_sum_erase Finset.univ
    (fun j ↦ multiplierSumFormula m v q i j) (Finset.mem_univ i)
  rw [multiplierSumFormula_self, zero_add, sum_univ_multiplierSumFormula_eq_zero] at h; exact h

/-- Eq. `check2` (L726–735): `multiplierSumFormula` solves Eq. `eqmotionphi:a`. -/
theorem multiplierSumFormula_triangle {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    (v : OrderedPair N → E → ℝ) (q : OrderedPair N → E) (i j k : Fin N) :
    (pairReducedMass m i j)⁻¹ • multiplierSumFormula m v q i j +
      (pairReducedMass m j k)⁻¹ • multiplierSumFormula m v q j k +
      (pairReducedMass m k i)⁻¹ • multiplierSumFormula m v q k i =
      tripletForceResidual m v q i j k := by
  have hMpos : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (Fin.pos i) hm
  have hM : Dynamics.totalMass m ≠ 0 := ne_of_gt hMpos
  have hexp (a b : Fin N) : (pairReducedMass m a b)⁻¹ • multiplierSumFormula m v q a b =
      ∑ c : Fin N, (m c / Dynamics.totalMass m) • tripletForceResidual m v q a b c := by
    have hμ := ne_of_gt (pairReducedMass_pos hm hMpos a b)
    rw [multiplierSumFormula_def, smul_smul, inv_mul_cancel₀ hμ, one_smul,
      sum_filter_tripletForceResidual_eq_univ]
  rw [hexp i j, hexp j k, hexp k i, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have hsum : ∑ c : Fin N,
      ((m c / Dynamics.totalMass m) • tripletForceResidual m v q i j c +
        (m c / Dynamics.totalMass m) • tripletForceResidual m v q j k c +
        (m c / Dynamics.totalMass m) • tripletForceResidual m v q k i c) =
      ∑ c : Fin N, (m c / Dynamics.totalMass m) • tripletForceResidual m v q i j k :=
    Finset.sum_congr rfl fun c _ ↦ by
      rw [← smul_add, ← smul_add, ← tripletForceResidual_cocycle m v q i j k c]
  rw [hsum, ← Finset.sum_smul, ← Finset.sum_div, ← Dynamics.totalMass_def, div_self hM, one_smul]

/-- Uniqueness of `J_ij` from Eq. `sumjij`, antisymmetry, and Eq. `eqmotionphi:a` (L710–736). -/
theorem eq_multiplierSumFormula_of_relations {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {v : OrderedPair N → E → ℝ} {q : OrderedPair N → E} (J : Fin N → Fin N → E)
    (hswap : ∀ i j, J j i = -J i j)
    (hsum : ∀ i, ∑ j ∈ Finset.univ.erase i, J i j = 0)
    (hrel : ∀ {i j k : Fin N}, i < j → j < k →
      (pairReducedMass m i j)⁻¹ • J i j + (pairReducedMass m j k)⁻¹ • J j k +
        (pairReducedMass m k i)⁻¹ • J k i = tripletForceResidual m v q i j k)
    (i j : Fin N) : J i j = multiplierSumFormula m v q i j := by
  have hsum_univ (a : Fin N) : ∑ b : Fin N, J a b = 0 := by
    have h := Finset.add_sum_erase Finset.univ (fun b ↦ J a b) (Finset.mem_univ a)
    rw [eq_zero_of_eq_neg (hswap a a), zero_add, hsum a] at h; exact h.symm
  let T : Fin N → Fin N → Fin N → E := fun a b c ↦
    (pairReducedMass m a b)⁻¹ • J a b + (pairReducedMass m b c)⁻¹ • J b c +
      (pairReducedMass m c a)⁻¹ • J c a
  have hT12 (a b c : Fin N) : T b a c = -T a b c := by
    simp only [T, pairReducedMass_comm m b a, pairReducedMass_comm m a c,
      pairReducedMass_comm m c b, hswap a b, hswap c a, hswap b c, smul_neg]; abel
  have hT23 (a b c : Fin N) : T a c b = -T a b c := by
    simp only [T, pairReducedMass_comm m a c, pairReducedMass_comm m c b,
      pairReducedMass_comm m b a, hswap b c, hswap c a, hswap a b, smul_neg]; abel
  have hrel_all := alt3_eq_of_lt_lt T (tripletForceResidual m v q) hT12 hT23
    (tripletForceResidual_swap_left m v q) (tripletForceResidual_swap_right m v q) hrel
  have hMpos : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (Fin.pos i) hm
  have hM : Dynamics.totalMass m ≠ 0 := ne_of_gt hMpos
  have hμ : pairReducedMass m i j ≠ 0 := ne_of_gt (pairReducedMass_pos hm hMpos i j)
  have hsum_rel : ∑ c : Fin N, (m c / Dynamics.totalMass m) • T i j c =
      ∑ c : Fin N, (m c / Dynamics.totalMass m) • tripletForceResidual m v q i j c :=
    Finset.sum_congr rfl fun c _ ↦ by rw [hrel_all i j c]
  have h1 : ∑ c : Fin N, (m c / Dynamics.totalMass m) • (pairReducedMass m i j)⁻¹ • J i j =
      (pairReducedMass m i j)⁻¹ • J i j := by
    simp_rw [← Finset.sum_smul, ← Finset.sum_div, ← Dynamics.totalMass_def, div_self hM, one_smul]
  have h2 : ∑ c : Fin N,
      (m c / Dynamics.totalMass m) • (pairReducedMass m j c)⁻¹ • J j c = 0 := by
    have hc (c : Fin N) :
        (m c / Dynamics.totalMass m) • (pairReducedMass m j c)⁻¹ • J j c = (m j)⁻¹ • J j c := by
      rw [smul_smul, pairReducedMass_def]; congr 1
      have hmc := ne_of_gt (hm c); have hmj := ne_of_gt (hm j); field_simp [hM, hmc, hmj]
    simp_rw [hc, ← Finset.smul_sum, hsum_univ j, smul_zero]
  have h3 : ∑ c : Fin N,
      (m c / Dynamics.totalMass m) • (pairReducedMass m c i)⁻¹ • J c i = 0 := by
    have hc (c : Fin N) : (m c / Dynamics.totalMass m) • (pairReducedMass m c i)⁻¹ • J c i =
        (-(m i)⁻¹) • J i c := by
      rw [hswap c i, smul_neg, smul_smul, ← neg_smul, pairReducedMass_def]; congr 1
      have hmc := ne_of_gt (hm c); have hmi := ne_of_gt (hm i); field_simp [hM, hmc, hmi]
    simp_rw [hc, ← Finset.smul_sum, hsum_univ i, smul_zero]
  simp_rw [T, smul_add, Finset.sum_add_distrib, h1, h2, h3, add_zero] at hsum_rel
  have hRHS : ∑ c : Fin N, (m c / Dynamics.totalMass m) • tripletForceResidual m v q i j c =
      (pairReducedMass m i j)⁻¹ • multiplierSumFormula m v q i j := by
    rw [multiplierSumFormula_def, smul_smul, inv_mul_cancel₀ hμ, one_smul,
      sum_filter_tripletForceResidual_eq_univ]
  rw [hRHS] at hsum_rel
  simpa only [smul_smul, mul_inv_cancel₀ hμ, one_smul] using
    congrArg (fun x : E ↦ pairReducedMass m i j • x) hsum_rel

end ForceAndElimination

private lemma deriv_pairVec_eq [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → OrderedPair N → E) (i j : Fin N) (t : ℝ) :
    deriv (fun s ↦ pairVec (q s) i j) t = pairVec (fun p ↦ deriv (fun s ↦ q s p) t) i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [pairVec_of_lt _ hij]
  · simp_rw [pairVec_self, deriv_const]
  · simp_rw [pairVec_of_gt _ hji]
    change deriv (-(fun s ↦ q s ⟨(j, i), hji⟩)) t = -deriv (fun s ↦ q s ⟨(j, i), hji⟩) t
    rw [deriv.neg]

private lemma deriv_deriv_pairVec_eq [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : ℝ → OrderedPair N → E) (i j : Fin N) (t : ℝ) :
    deriv (deriv (fun s ↦ pairVec (q s) i j)) t =
      pairVec (fun p ↦ deriv (deriv (fun s ↦ q s p)) t) i j := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [pairVec_of_lt _ hij]
  · simp_rw [pairVec_self, deriv_const']
  · simp_rw [pairVec_of_gt _ hji]
    have h1 : (deriv fun u ↦ -q u ⟨(j, i), hji⟩) = -deriv fun u ↦ q u ⟨(j, i), hji⟩ := by
      ext s; exact deriv.neg
    rw [h1, deriv.neg]

private lemma differentiableAt_pairVec [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → OrderedPair N → E} {t : ℝ}
    (hq : ∀ p : OrderedPair N, DifferentiableAt ℝ (fun s ↦ q s p) t)
    (i j : Fin N) : DifferentiableAt ℝ (fun s ↦ pairVec (q s) i j) t := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [pairVec_of_lt _ hij]; exact hq _
  · simp_rw [pairVec_self]; exact differentiableAt_const 0
  · simp_rw [pairVec_of_gt _ hji]; exact (hq _).neg

private lemma differentiableAt_deriv_pairVec [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → OrderedPair N → E} {t : ℝ}
    (hq' : ∀ p : OrderedPair N, DifferentiableAt ℝ (deriv (fun s ↦ q s p)) t)
    (i j : Fin N) : DifferentiableAt ℝ (deriv (fun s ↦ pairVec (q s) i j)) t := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp_rw [pairVec_of_lt _ hij]; exact hq' _
  · simp_rw [pairVec_self, deriv_const']; exact differentiableAt_const 0
  · simp_rw [pairVec_of_gt _ hji]
    have h1 : (deriv fun u ↦ -q u ⟨(j, i), hji⟩) = -deriv fun u ↦ q u ⟨(j, i), hji⟩ := by
      ext s; exact deriv.neg
    rw [h1]; exact (hq' _).neg

private lemma deriv_add3_eq [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : ℝ → E} {t : ℝ} (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t)
    (hh : DifferentiableAt ℝ h t) :
    deriv (fun s ↦ f s + g s + h s) t = deriv f t + deriv g t + deriv h t :=
  ((hf.hasDerivAt.add hg.hasDerivAt).add hh.hasDerivAt).deriv

private lemma pairEL_eq_all_pairs [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (m : Fin N → ℝ) (v : OrderedPair N → E → ℝ) (q : ℝ → OrderedPair N → E)
    (J : Fin N → Fin N → E) (hJswap : ∀ a b, J b a = -J a b) (t : ℝ)
    (hode : ∀ p : OrderedPair N,
      pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ q s p)) t +
        symPairForce v p.1.1 p.1.2 (q t p) - J p.1.1 p.1.2 = 0) (a b : Fin N) :
    pairReducedMass m a b • deriv (deriv (fun s ↦ pairVec (q s) a b)) t +
      symPairForce v a b (pairVec (q t) a b) - J a b = 0 := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · simpa only [deriv_deriv_pairVec_eq, pairVec_of_lt _ hab] using hode ⟨(a, b), hab⟩
  · rw [deriv_deriv_pairVec_eq, pairVec_self, symPairForce_self, smul_zero, zero_add,
      eq_zero_of_eq_neg (hJswap a a), sub_zero]
  · have h := hode ⟨(b, a), hba⟩
    rw [pairReducedMass_comm m a b, deriv_deriv_pairVec_eq]
    simp only [pairVec_of_gt _ hba]
    rw [symPairForce_swap, hJswap b a, smul_neg]
    exact neg_eq_zero.mp (by rw [← h]; abel)

private lemma pairEL_isolated [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {m : Fin N → ℝ} (hm : ∀ k, 0 < m k) (v : OrderedPair N → E → ℝ) (q : ℝ → OrderedPair N → E)
    (J : Fin N → Fin N → E) (hJswap : ∀ a b, J b a = -J a b) (t : ℝ)
    (hode : ∀ p : OrderedPair N,
      pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ q s p)) t +
        symPairForce v p.1.1 p.1.2 (q t p) - J p.1.1 p.1.2 = 0) (a b : Fin N) :
    (pairReducedMass m a b)⁻¹ • J a b =
      deriv (deriv (fun s ↦ pairVec (q s) a b)) t +
        (pairReducedMass m a b)⁻¹ • symPairForce v a b (pairVec (q t) a b) := by
  have hMpos : 0 < Dynamics.totalMass m := Dynamics.totalMass_pos (Fin.pos a) hm
  have hμ := ne_of_gt (pairReducedMass_pos hm hMpos a b)
  have h0 := congrArg (fun w : E ↦ (pairReducedMass m a b)⁻¹ • w)
    (pairEL_eq_all_pairs m v q J hJswap t hode a b)
  rw [smul_zero, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hμ, one_smul] at h0
  exact (sub_eq_zero.mp h0).symm

private lemma realizable_of_ddt_triangle [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : ℝ → OrderedPair N → E} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (ht₀ : t₀ ∈ I)
    (hq_diff : ∀ s ∈ I, ∀ p : OrderedPair N, DifferentiableAt ℝ (fun u ↦ q u p) s)
    (hq_diff2 : ∀ s ∈ I, ∀ p : OrderedPair N, DifferentiableAt ℝ (deriv (fun u ↦ q u p)) s)
    (hddt : ∀ s ∈ I, ∀ i j k : Fin N,
      deriv (deriv (fun u ↦ pairVec (q u) i j)) s +
        deriv (deriv (fun u ↦ pairVec (q u) j k)) s +
        deriv (deriv (fun u ↦ pairVec (q u) k i)) s = 0)
    (hq0 : IsRealizable (q t₀)) (hqd0 : IsRealizable (fun p ↦ deriv (fun s ↦ q s p) t₀))
    {t : ℝ} (ht : t ∈ I) : IsRealizable (q t) := by
  rw [isRealizable_iff]; intro i j k _ _ _
  let g : ℝ → E := fun s ↦ pairVec (q s) i j + pairVec (q s) j k + pairVec (q s) k i
  have hg_diff : DifferentiableOn ℝ g I := fun s hs ↦
    (((differentiableAt_pairVec (hq_diff s hs) i j).add
      (differentiableAt_pairVec (hq_diff s hs) j k)).add
      (differentiableAt_pairVec (hq_diff s hs) k i)).differentiableWithinAt
  have hdg_eq (s : ℝ) (hs : s ∈ I) : deriv g s =
      deriv (fun u ↦ pairVec (q u) i j) s + deriv (fun u ↦ pairVec (q u) j k) s +
        deriv (fun u ↦ pairVec (q u) k i) s :=
    deriv_add3_eq (differentiableAt_pairVec (hq_diff s hs) i j)
      (differentiableAt_pairVec (hq_diff s hs) j k)
      (differentiableAt_pairVec (hq_diff s hs) k i)
  have hdg_ev (s : ℝ) (hs : s ∈ I) : deriv g =ᶠ[𝓝 s] fun r ↦
      deriv (fun u ↦ pairVec (q u) i j) r + deriv (fun u ↦ pairVec (q u) j k) r +
        deriv (fun u ↦ pairVec (q u) k i) r := by
    filter_upwards [hI.mem_nhds hs] with r hr; exact hdg_eq r hr
  have hdg_diff : DifferentiableOn ℝ (deriv g) I := fun s hs ↦
    ((((differentiableAt_deriv_pairVec (hq_diff2 s hs) i j).add
      (differentiableAt_deriv_pairVec (hq_diff2 s hs) j k)).add
      (differentiableAt_deriv_pairVec (hq_diff2 s hs) k i)).congr_of_eventuallyEq
        (hdg_ev s hs)).differentiableWithinAt
  have hdg_deriv0 : I.EqOn (deriv (deriv g)) 0 := fun s hs ↦ by
    rw [(hdg_ev s hs).deriv_eq, deriv_add3_eq (differentiableAt_deriv_pairVec (hq_diff2 s hs) i j)
      (differentiableAt_deriv_pairVec (hq_diff2 s hs) j k)
      (differentiableAt_deriv_pairVec (hq_diff2 s hs) k i)]
    exact hddt s hs i j k
  have hdg_const : I.EqOn (deriv g) 0 := fun s hs ↦ by
    rw [hI.is_const_of_deriv_eq_zero hIc.isPreconnected hdg_diff hdg_deriv0 hs ht₀,
      hdg_eq t₀ ht₀]
    simp_rw [deriv_pairVec_eq]; exact hqd0.triangle i j k
  change g t = 0
  rw [hI.is_const_of_deriv_eq_zero hIc.isPreconnected hg_diff hdg_const ht ht₀]
  exact hq0.triangle i j k

/-- **Equivalence with the reduced pair-space equations (L176–185)**: on an open `OrdConnected`
interval `I` containing `t₀`, when all masses are positive, `IsPairEulerLagrangeOn m v z I` is
equivalent to the center-of-mass equation, the reduced pair ODE `eqmotionq` with
`multiplierSumFormula`, identification of `multiplierSum (z t).2` with `multiplierSumFormula`, and
initial realizability conditions at `t₀` for `q` and `q'`. -/
theorem isPairEulerLagrangeOn_iff_reduced_of_init [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : Fin N → ℝ} (hm : ∀ k, 0 < m k)
    {v : OrderedPair N → E → ℝ} {z : ℝ → PairState N E} {I : Set ℝ} {t₀ : ℝ}
    (hI : IsOpen I) (hIc : I.OrdConnected) (ht₀ : t₀ ∈ I) :
    IsPairEulerLagrangeOn m v z I ↔
      (∀ t ∈ I,
        DifferentiableAt ℝ (fun s ↦ (z s).1.1) t ∧
        DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.1)) t ∧
        Dynamics.totalMass m • deriv (deriv (fun s ↦ (z s).1.1)) t = 0 ∧
        (∀ p : OrderedPair N,
          DifferentiableAt ℝ (fun s ↦ (z s).1.2 p) t ∧
          DifferentiableAt ℝ (deriv (fun s ↦ (z s).1.2 p)) t ∧
          pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ (z s).1.2 p)) t +
            symPairForce v p.1.1 p.1.2 ((z t).1.2 p) -
            multiplierSumFormula m v (z t).1.2 p.1.1 p.1.2 = 0 ∧
          multiplierSum (z t).2 p.1.1 p.1.2 =
            multiplierSumFormula m v (z t).1.2 p.1.1 p.1.2)) ∧
      IsRealizable (z t₀).1.2 ∧
      IsRealizable (fun p ↦ deriv (fun s ↦ (z s).1.2 p) t₀) := by
  rw [isPairEulerLagrangeOn_iff]
  constructor
  · intro hEL
    have hq_diff (t : ℝ) (ht : t ∈ I) (p : OrderedPair N) := (hEL t ht).2.2.2.1 p |>.1
    have hq_diff2 (t : ℝ) (ht : t ∈ I) (p : OrderedPair N) := (hEL t ht).2.2.2.1 p |>.2.1
    have htri_dt (t : ℝ) (ht : t ∈ I) (i j k : Fin N) :
        deriv (fun s ↦ pairVec (z s).1.2 i j) t + deriv (fun s ↦ pairVec (z s).1.2 j k) t +
          deriv (fun s ↦ pairVec (z s).1.2 k i) t = 0 := by
      have h0 : (fun s ↦ pairVec (z s).1.2 i j + pairVec (z s).1.2 j k +
          pairVec (z s).1.2 k i) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [hI.mem_nhds ht] with s hs; exact (hEL s hs).2.2.2.2.triangle i j k
      rw [← deriv_add3_eq (differentiableAt_pairVec (hq_diff t ht) i j)
        (differentiableAt_pairVec (hq_diff t ht) j k)
        (differentiableAt_pairVec (hq_diff t ht) k i), h0.deriv_eq, deriv_const]
    have htri_ddt (t : ℝ) (ht : t ∈ I) (i j k : Fin N) :
        deriv (deriv (fun s ↦ pairVec (z s).1.2 i j)) t +
          deriv (deriv (fun s ↦ pairVec (z s).1.2 j k)) t +
          deriv (deriv (fun s ↦ pairVec (z s).1.2 k i)) t = 0 := by
      have h0 : (fun s ↦ deriv (fun u ↦ pairVec (z u).1.2 i j) s +
          deriv (fun u ↦ pairVec (z u).1.2 j k) s +
          deriv (fun u ↦ pairVec (z u).1.2 k i) s) =ᶠ[𝓝 t] fun _ ↦ 0 := by
        filter_upwards [hI.mem_nhds ht] with s hs; exact htri_dt s hs i j k
      rw [← deriv_add3_eq (differentiableAt_deriv_pairVec (hq_diff2 t ht) i j)
        (differentiableAt_deriv_pairVec (hq_diff2 t ht) j k)
        (differentiableAt_deriv_pairVec (hq_diff2 t ht) k i), h0.deriv_eq, deriv_const]
    refine ⟨fun t ht ↦ ?_, (hEL t₀ ht₀).2.2.2.2, ?_⟩
    · obtain ⟨hR₁, hR₂, hR, hq, _⟩ := hEL t ht
      have hode : ∀ p : OrderedPair N,
          pairReducedMass m p.1.1 p.1.2 • deriv (deriv (fun s ↦ (z s).1.2 p)) t +
            symPairForce v p.1.1 p.1.2 ((z t).1.2 p) -
            multiplierSum (z t).2 p.1.1 p.1.2 = 0 := fun p ↦ by
        have hzero : ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
            tripletReducedMass m p.1.1 p.1.2 n •
              (deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.1 p.1.2)) t +
               deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.2 n)) t +
               deriv (deriv (fun s ↦ pairVec (z s).1.2 n p.1.1)) t) = 0 :=
          Finset.sum_eq_zero fun n _ ↦ by rw [htri_ddt t ht p.1.1 p.1.2 n, smul_zero]
        have hmb := (hq p).2.2; rwa [hzero, sub_zero] at hmb
      have hiso := pairEL_isolated hm v (fun s ↦ (z s).1.2) (multiplierSum (z t).2)
        (multiplierSum_swap (z t).2) t hode
      have hJ (a b : Fin N) :
          multiplierSum (z t).2 a b = multiplierSumFormula m v (z t).1.2 a b := by
        refine eq_multiplierSumFormula_of_relations hm (multiplierSum (z t).2)
          (multiplierSum_swap (z t).2) (sum_multiplierSum_eq_zero (z t).2) ?_ a b
        intro x y z' _ _
        rw [← sub_eq_zero, hiso x y, hiso y z', hiso z' x, tripletForceResidual_def]
        conv_rhs => rw [← htri_ddt t ht x y z']
        abel
      refine ⟨hR₁, hR₂, hR, fun p ↦ ⟨hq_diff t ht p, hq_diff2 t ht p, ?_, hJ p.1.1 p.1.2⟩⟩
      have heq := hode p; rwa [hJ p.1.1 p.1.2] at heq
    · rw [isRealizable_iff]; intro i j k _ _ _
      simp_rw [← deriv_pairVec_eq]; exact htri_dt t₀ ht₀ i j k
  · rintro ⟨hred, hq0, hqd0⟩ t ht
    obtain ⟨hR₁, hR₂, hR, hqp⟩ := hred t ht
    have hddt_tri (s : ℝ) (hs : s ∈ I) (a b c : Fin N) :
        deriv (deriv (fun u ↦ pairVec (z u).1.2 a b)) s +
          deriv (deriv (fun u ↦ pairVec (z u).1.2 b c)) s +
          deriv (deriv (fun u ↦ pairVec (z u).1.2 c a)) s = 0 := by
      have hiso (x y : Fin N) : deriv (deriv (fun u ↦ pairVec (z u).1.2 x y)) s =
          (pairReducedMass m x y)⁻¹ • multiplierSumFormula m v (z s).1.2 x y -
            (pairReducedMass m x y)⁻¹ • symPairForce v x y (pairVec (z s).1.2 x y) :=
        eq_sub_of_add_eq (pairEL_isolated hm v (fun u ↦ (z u).1.2)
          (multiplierSumFormula m v (z s).1.2) (multiplierSumFormula_swap m v (z s).1.2) s
          (fun p ↦ ((hred s hs).2.2.2 p).2.2.1) x y).symm
      rw [hiso a b, hiso b c, hiso c a]
      have htriF := multiplierSumFormula_triangle hm v (z s).1.2 a b c
      rw [tripletForceResidual_def] at htriF
      conv_rhs => rw [← sub_eq_zero.mpr htriF]
      abel
    have hreal_t := realizable_of_ddt_triangle hI hIc ht₀
      (fun s hs p ↦ ((hred s hs).2.2.2 p).1)
      (fun s hs p ↦ ((hred s hs).2.2.2 p).2.1) hddt_tri hq0 hqd0 ht
    refine ⟨hR₁, hR₂, hR, fun p ↦ ?_, hreal_t⟩
    obtain ⟨hq1, hq2, hode, hJ⟩ := hqp p
    have hzero : ∑ n ∈ Finset.univ.filter (fun n ↦ n ≠ p.1.1 ∧ n ≠ p.1.2),
        tripletReducedMass m p.1.1 p.1.2 n •
          (deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.1 p.1.2)) t +
           deriv (deriv (fun s ↦ pairVec (z s).1.2 p.1.2 n)) t +
           deriv (deriv (fun s ↦ pairVec (z s).1.2 n p.1.1)) t) = 0 :=
      Finset.sum_eq_zero fun n _ ↦ by rw [hddt_tri t ht p.1.1 p.1.2 n, smul_zero]
    refine ⟨hq1, hq2, ?_⟩
    rw [hzero, sub_zero, hJ]; exact hode

end AppendixB

end Papers.arxiv_2410_14737

end
