module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo Ivan Angulo Olivares, Burak Kocuk,
   Diego Moran Ramirez, "Generator Subadditive Functions for Mixed-Integer Programs",
   arXiv:2410.21467, https://arxiv.org/abs/2410.21467, DOI:
   https://doi.org/10.1007/s11590-025-02211-7. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21467.LagrangianAndGenerators

import PaperLib.Optimization.IntegerProgramming.IntegerHull.Meyer
import TauCeti.Geometry.Convex.Cone.FiniteGeneration
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Subadditive Duality and Generator Functions for Linear Mixed-Integer Programs

Formalization of Section 1 (`\label{eq:subadditiveDualLinear}`, Propositions 1–3) of *Generator
Subadditive Functions for Mixed-Integer Programs* (`arXiv:2410.21467`):
1. **Linear MIP subadditive dual**: `nonnegMixedIntMonoid`,
   `IsLinearMIPSubadditiveDualFeasible`, `linearMIPSubadditiveDualOptVal`, weak duality.
2. **Strong subadditive duality** (`\label{prop:strongSubadditiveLinear}`, Proposition 1):
   `linearMIP_strong_duality_attainment`, `linearMIP_strong_duality_gap`, and
   `erratum_linearMIP_unbounded_no_dual_feasible`.
3. **Optimal generator subadditive functions** (`\label{prop:generatorLinear}`, Proposition 2):
   `IsWellDefinedGenerator.exists_isGreatest_sliceLe` and `linearMIP_optimal_generator`.
4. **Variable-reduced generator representation** (`\label{prop:generatorLinear-withE}`,
   Proposition 3): `linearActiveIntSet`, `linearActiveContSet`, `linearGeneratorFun_eq_restricted`,
   and `linearGeneratorReal_restricted_isGreatest`.
-/

public section

namespace Papers.arxiv_2410_21467

open Filter Matrix
open scoped Pointwise Topology

/-! ### 1. Nonnegative mixed-integer monoid and linear MIP subadditive dual -/

section LinearDual

/-- The nonnegative mixed-integer monoid `ℤ_+^{n₁} × ℝ_+^{n₂}` (`main.tex:311`). -/
def nonnegMixedIntMonoid (n₁ n₂ : ℕ) : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)) where
  carrier := { p | 0 ≤ p.1 ∧ 0 ≤ p.2 }
  zero_mem' := ⟨le_rfl, le_rfl⟩
  add_mem' hp hq := ⟨add_nonneg hp.1 hq.1, add_nonneg hp.2 hq.2⟩

lemma nonnegMixedIntMonoid_def (n₁ n₂ : ℕ) :
    (nonnegMixedIntMonoid n₁ n₂ : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) =
      { p | 0 ≤ p.1 ∧ 0 ≤ p.2 } := by rfl

@[simp, grind =] lemma mem_nonnegMixedIntMonoid_iff {n₁ n₂ : ℕ}
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} :
    p ∈ nonnegMixedIntMonoid n₁ n₂ ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 := by rfl

/-- Dual feasibility for the equality-constrained linear MIP subadditive dual
(`\label{eq:subadditiveDualLinear}`, `main.tex:312-319`). -/
def IsLinearMIPSubadditiveDualFeasible {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (f : (Fin m → ℝ) → ℝ) : Prop :=
  Subadditive f ∧ f 0 = 0 ∧
    (∀ j : Fin n₁, f (Aᵀ j) ≤ c j) ∧
    (∀ j : Fin n₂, Subadditive.upperDirDeriv f (Gᵀ j) ≤ (d j : EReal))

lemma isLinearMIPSubadditiveDualFeasible_def {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (f : (Fin m → ℝ) → ℝ) :
    IsLinearMIPSubadditiveDualFeasible A G c d f =
      (Subadditive f ∧ f 0 = 0 ∧ (∀ j : Fin n₁, f (Aᵀ j) ≤ c j) ∧
        (∀ j : Fin n₂, Subadditive.upperDirDeriv f (Gᵀ j) ≤ (d j : EReal))) := by rfl

@[simp, grind =] lemma isLinearMIPSubadditiveDualFeasible_iff {m n₁ n₂ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ} {f : (Fin m → ℝ) → ℝ} :
    IsLinearMIPSubadditiveDualFeasible A G c d f ↔
      Subadditive f ∧ f 0 = 0 ∧ (∀ j : Fin n₁, f (Aᵀ j) ≤ c j) ∧
        (∀ j : Fin n₂, Subadditive.upperDirDeriv f (Gᵀ j) ≤ (d j : EReal)) := by rfl

/-- Subadditive dual optimal value `ρ* = sup { f(b) | f feasible }` in `EReal` (`main.tex:313`). -/
noncomputable def linearMIPSubadditiveDualOptVal {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) : EReal :=
  sSup ((fun f : (Fin m → ℝ) → ℝ ↦ (f b : EReal)) ''
    { f | IsLinearMIPSubadditiveDualFeasible A G c d f })

lemma linearMIPSubadditiveDualOptVal_def {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) :
    linearMIPSubadditiveDualOptVal A G b c d =
      sSup ((fun f : (Fin m → ℝ) → ℝ ↦ (f b : EReal)) ''
        { f | IsLinearMIPSubadditiveDualFeasible A G c d f }) := by rfl

private lemma subadditive_finset_sum_le {E : Type*} [AddCommMonoid E] {f : E → ℝ}
    (hf : Subadditive f) (hf0 : f 0 = 0) {ι : Type*} (s : Finset ι) (u : ι → E) :
    f (∑ j ∈ s, u j) ≤ ∑ j ∈ s, f (u j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (hf _ _).trans (add_le_add_right ih _)

private lemma subadditive_smul_le_of_upperDirDeriv_le {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {f : E → ℝ} (hf : Subadditive f) (hf0 : f 0 = 0) {u : E} {r : ℝ}
    (hdir : Subadditive.upperDirDeriv f u ≤ (r : EReal)) {lam : ℝ} (hlam : 0 ≤ lam) :
    f (lam • u) ≤ r * lam := by
  have htop : Subadditive.upperDirDeriv f u ≠ ⊤ := (hdir.trans_lt (EReal.coe_lt_top r)).ne
  have hbot : Subadditive.upperDirDeriv f u ≠ ⊥ := Subadditive.upperDirDeriv_ne_bot hf hf0 u
  have hle_smul := Subadditive.map_smul_le_mul_toReal_upperDirDeriv hf hf0 htop hlam
  have hle_r : (Subadditive.upperDirDeriv f u).toReal ≤ r := by
    have h1 := EReal.toReal_le_toReal hdir hbot (EReal.coe_ne_top r)
    simpa using h1
  nlinarith [mul_le_mul_of_nonneg_left hle_r hlam]

private lemma constraintMap_eq_sum_cols {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    constraintMap A G p =
      (∑ j : Fin n₁, (p.1 j : ℝ) • (Aᵀ j)) + (∑ j : Fin n₂, p.2 j • (Gᵀ j)) := by
  ext i; simp [constraintMap_def, mulVec, dotProduct, mul_comm]

/-- Weak duality: `f b ≤ primalObj c d p`. -/
theorem linearMIP_subadditive_weak_duality {m n₁ n₂ : ℕ} {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {b : Fin m → ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hp : p ∈ primalFeasible A G b (nonnegMixedIntMonoid n₁ n₂))
    (hf : IsLinearMIPSubadditiveDualFeasible A G c d f) : f b ≤ primalObj c d p := by
  rcases hp with ⟨⟨hx, hy⟩, hpb⟩; rcases hf with ⟨hSub, h0, hc, hd⟩
  rw [← hpb, constraintMap_eq_sum_cols]; refine (hSub _ _).trans ?_
  have hA : f (∑ j : Fin n₁, (p.1 j : ℝ) • (Aᵀ j)) ≤ dotProduct c (intVec p.1) := by
    refine (subadditive_finset_sum_le hSub h0 Finset.univ _).trans ?_
    rw [dotProduct]; refine Finset.sum_le_sum fun j _ ↦ ?_
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (hx j)
    rw [intVec_apply, hk, Int.cast_natCast]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [h0]
    · exact (hSub.map_natCast_smul_le hk_pos (Aᵀ j)).trans
        (by linarith [mul_le_mul_of_nonneg_left (hc j) (Nat.cast_nonneg k)])
  have hG : f (∑ j : Fin n₂, p.2 j • (Gᵀ j)) ≤ dotProduct d p.2 :=
    (subadditive_finset_sum_le hSub h0 Finset.univ _).trans
      (Finset.sum_le_sum fun j _ ↦ subadditive_smul_le_of_upperDirDeriv_le hSub h0 (hd j) (hy j))
  rw [primalObj_def]; linarith

/-- Optimal-value weak duality. -/
theorem linearMIPSubadditiveDualOptVal_le_primalOptVal {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) :
    linearMIPSubadditiveDualOptVal A G b c d ≤
      primalOptVal A G b c d (nonnegMixedIntMonoid n₁ n₂) := by
  rw [linearMIPSubadditiveDualOptVal_def, primalOptVal_def]
  refine sSup_le fun _ ⟨f, hf, hfb⟩ ↦ hfb ▸ le_sInf fun _ ⟨p, hp, hpo⟩ ↦
    hpo ▸ EReal.coe_le_coe_iff.mpr (linearMIP_subadditive_weak_duality hp hf)

end LinearDual

/-! ### 2. Rational mixed-integer generator construction and inner maximum attainment -/

section RationalGeneratorCore

private def prodSumEquiv (n₁ n₂ : ℕ) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) ≃ₗ[ℝ] (Fin n₁ ⊕ Fin n₂ → ℝ) where
  toFun p := Sum.elim p.1 p.2
  invFun z := (fun j ↦ z (.inl j), fun j ↦ z (.inr j))
  left_inv p := by ext <;> rfl
  right_inv z := by ext k; cases k <;> rfl
  map_add' _ _ := by ext k; cases k <;> rfl
  map_smul' _ _ := by ext k; cases k <;> rfl

private def sliceRatMat {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℚ)
    (G : Matrix (Fin m) (Fin n₂) ℚ) : Matrix ((Fin n₁ ⊕ Fin n₂) ⊕ Fin m) (Fin n₁ ⊕ Fin n₂) ℚ :=
  Matrix.of fun r k ↦ match r with
    | .inl k₀ => if k = k₀ then -1 else 0
    | .inr i => Sum.elim (A i) (G i) k

private lemma mem_sliceRatMat_halfspace_iff {m n₁ n₂ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℚ)
    (G : Matrix (Fin m) (Fin n₂) ℚ) (ω : Fin m → ℝ) (z : Fin n₁ ⊕ Fin n₂ → ℝ) :
    z ∈ ((sliceRatMat A G).map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (Sum.elim 0 ω) ↔
      0 ≤ z ∧ A.map (Rat.cast : ℚ → ℝ) *ᵥ (fun j ↦ z (.inl j)) +
        G.map (Rat.cast : ℚ → ℝ) *ᵥ (fun j ↦ z (.inr j)) ≤ ω := by
  rw [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Pi.le_def, Pi.le_def, Sum.forall]
  simp only [sliceRatMat, mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.add_apply,
    apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_neg, Rat.cast_one, Rat.cast_zero, ite_mul, neg_mul,
    one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_nonpos]

private lemma sliceRatMat_inter_mixedIntPoints_eq {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℚ) (G : Matrix (Fin m) (Fin n₂) ℚ) (ω : Fin m → ℝ) :
    ((sliceRatMat A G).map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (Sum.elim 0 ω) ∩
      mixedIntPoints (Set.range (Sum.inl : Fin n₁ → Fin n₁ ⊕ Fin n₂)) =
      prodSumEquiv n₁ n₂ '' (embedPoint ''
        sliceLe (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
          (nonnegMixedIntMonoid n₁ n₂) ω) := by
  ext z; rw [Set.mem_inter_iff, mem_sliceRatMat_halfspace_iff, mem_mixedIntPoints_iff]
  constructor
  · rintro ⟨⟨hz0, hzle⟩, hint⟩
    choose x hx using fun j : Fin n₁ ↦ hint (.inl j) ⟨j, rfl⟩
    refine ⟨embedPoint (x, fun j ↦ z (.inr j)), ⟨(x, fun j ↦ z (.inr j)), ⟨⟨fun j ↦ ?_,
      fun j ↦ hz0 (.inr j)⟩, ?_⟩, rfl⟩, ?_⟩
    · have h0 : (0 : ℝ) ≤ (x j : ℝ) := (hx j).symm ▸ hz0 (.inl j)
      exact_mod_cast h0
    · rw [constraintMap_def, show intVec x = fun j ↦ z (.inl j) from funext hx]; exact hzle
    · ext k; cases k with | inl j => exact hx j | inr j => rfl
  · rintro ⟨_, ⟨p, ⟨⟨hx, hy⟩, hle⟩, rfl⟩, rfl⟩
    refine ⟨⟨fun | .inl j => ?_ | .inr j => hy j, hle⟩, ?_⟩
    · change (0 : ℝ) ≤ (p.1 j : ℝ); exact_mod_cast hx j
    · rintro _ ⟨j, rfl⟩; exact ⟨p.1 j, rfl⟩

private lemma mixedIntegerHull_sliceRatMat_eq {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℚ) (G : Matrix (Fin m) (Fin n₂) ℚ) (ω : Fin m → ℝ) :
    mixedIntegerHull (Set.range (Sum.inl : Fin n₁ → Fin n₁ ⊕ Fin n₂))
      (((sliceRatMat A G).map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron (Sum.elim 0 ω)) =
      prodSumEquiv n₁ n₂ '' convexHull ℝ (embedPoint ''
        sliceLe (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
          (nonnegMixedIntMonoid n₁ n₂) ω) := by
  rw [mixedIntegerHull_def, sliceRatMat_inter_mixedIntPoints_eq]
  exact ((prodSumEquiv n₁ n₂).toLinearMap.image_convexHull _).symm

private lemma isRationalPolyhedron_sliceRatMat {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℚ) (G : Matrix (Fin m) (Fin n₂) ℚ) (b : Fin m → ℚ) :
    TauCeti.IsRationalPolyhedron (Pi.isIntegralLatticeInt (Fin n₁ ⊕ Fin n₂))
      (((sliceRatMat A G).map (Rat.cast : ℚ → ℝ)).halfspacePolyhedron
        (Sum.elim (0 : Fin n₁ ⊕ Fin n₂ → ℝ) (fun i ↦ (b i : ℝ)))) := by
  have hrhs : (fun r ↦ ((Sum.elim (0 : Fin n₁ ⊕ Fin n₂ → ℚ) b r : ℚ) : ℝ)) =
      Sum.elim (0 : Fin n₁ ⊕ Fin n₂ → ℝ) (fun i ↦ (b i : ℝ)) := by ext r; cases r <;> simp
  exact hrhs ▸ isRationalPolyhedron_rat_halfspacePolyhedron (sliceRatMat A G)
    (Sum.elim (0 : Fin n₁ ⊕ Fin n₂ → ℚ) b)

private lemma farkas_ineq_eq {k m d : Type*} [Fintype k] [Fintype m] [Fintype d]
    (D : Matrix k d ℝ) (r : k → ℝ) (H : Matrix m d ℝ) (b : m → ℝ) (w : d → ℝ) (β : ℝ)
    (hne : ∃ z, D *ᵥ z ≤ r ∧ H *ᵥ z = b)
    (hvalid : ∀ z, D *ᵥ z ≤ r → H *ᵥ z = b → w ⬝ᵥ z ≤ β) :
    ∃ (γ : k → ℝ) (α : m → ℝ), 0 ≤ γ ∧ Dᵀ *ᵥ γ - Hᵀ *ᵥ α = w ∧ γ ⬝ᵥ r - α ⬝ᵥ b ≤ β := by
  let M_lp : Matrix (k ⊕ (m ⊕ m)) d ℝ := Matrix.of fun row col ↦ match row with
    | .inl i => D i col | .inr (.inl i) => H i col | .inr (.inr i) => -H i col
  let rhs_lp : k ⊕ (m ⊕ m) → ℝ := Sum.elim r (Sum.elim b (-b))
  have hmem (z : d → ℝ) : M_lp *ᵥ z ≤ rhs_lp ↔ D *ᵥ z ≤ r ∧ H *ᵥ z = b := by
    refine ⟨fun hz ↦ ⟨fun i ↦ hz (.inl i), funext fun i ↦ ?_⟩, fun ⟨hzD, hzb⟩ ↦ ?_⟩
    · have h1 : (H *ᵥ z) i ≤ b i := hz (.inr (.inl i))
      have h2 : -(H *ᵥ z) i ≤ -b i := by
        simpa [M_lp, rhs_lp, mulVec, dotProduct, Finset.sum_neg_distrib] using hz (.inr (.inr i))
      linarith
    · subst hzb; rintro (i | (i | i))
      · exact hzD i
      · exact le_rfl
      · simp [M_lp, rhs_lp, mulVec, dotProduct, Finset.sum_neg_distrib]
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨u, hu0, hu_eq, hu_val⟩ := (M_lp.farkas_affine ⟨z₀, (hmem z₀).mpr hz₀⟩ w β).mp
    fun z hz ↦ hvalid z ((hmem z).mp hz).1 ((hmem z).mp hz).2
  refine ⟨fun i ↦ u (.inl i), fun i ↦ u (.inr (.inr i)) - u (.inr (.inl i)),
    fun i ↦ hu0 (.inl i), funext fun col ↦ ?_, ?_⟩
  · have hcol := congrFun hu_eq col
    simp only [M_lp, mulVec, dotProduct, Fintype.sum_sum_type, transpose_apply, Matrix.of_apply,
      Pi.sub_apply, neg_mul, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib] at hcol ⊢
    linarith
  · simp only [rhs_lp, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply,
      mul_neg, sub_mul, Finset.sum_neg_distrib, Finset.sum_sub_distrib] at hu_val ⊢
    linarith

private theorem exists_rational_linearMIP_generator {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℚ) (G : Matrix (Fin m) (Fin n₂) ℚ) (b : Fin m → ℚ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (hfeas : (primalFeasible (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) (nonnegMixedIntMonoid n₁ n₂)).Nonempty)
    (hfin : primalOptVal (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) c d (nonnegMixedIntMonoid n₁ n₂) ≠ ⊥) :
    let A_R := A.map (Rat.cast : ℚ → ℝ); let G_R := G.map (Rat.cast : ℚ → ℝ)
    let b_R : Fin m → ℝ := fun i ↦ (b i : ℝ); let M := nonnegMixedIntMonoid n₁ n₂
    ∃ α : Fin m → ℝ, IsWellDefinedGenerator A_R G_R c d M α ∧
      ((generatorReal A_R G_R c d M α b_R : ℝ) : EReal) = primalOptVal A_R G_R b_R c d M := by
  intro A_R G_R b_R M; obtain ⟨p₀, hp₀M, hp₀b⟩ := hfeas
  have hntop : primalOptVal A_R G_R b_R c d M ≠ ⊤ :=
    ne_of_lt ((sInf_le (Set.mem_image_of_mem _ ⟨hp₀M, hp₀b⟩) :
      primalOptVal A_R G_R b_R c d M ≤ (primalObj c d p₀ : EReal)).trans_lt (EReal.coe_lt_top _))
  set z_star : ℝ := (primalOptVal A_R G_R b_R c d M).toReal
  have hz_star : (z_star : EReal) = primalOptVal A_R G_R b_R c d M := EReal.coe_toReal hntop hfin
  let I_int : Set (Fin n₁ ⊕ Fin n₂) := Set.range Sum.inl
  let B_R := (sliceRatMat A G).map (Rat.cast : ℚ → ℝ)
  have hPb_poly := isRationalPolyhedron_sliceRatMat A G b
  let z₀ := prodSumEquiv n₁ n₂ (embedPoint p₀)
  have hz₀_mem : z₀ ∈ B_R.halfspacePolyhedron (Sum.elim 0 b_R) ∩ mixedIntPoints I_int := by
    rw [sliceRatMat_inter_mixedIntPoints_eq]
    exact ⟨embedPoint p₀, ⟨p₀, ⟨hp₀M, hp₀b.le⟩, rfl⟩, rfl⟩
  obtain ⟨k, D_Q, r_Q, hHull_eq⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp
    (isRationalPolyhedron_mixedIntegerHull I_int hPb_poly)
  set D := D_Q.map (Rat.cast : ℚ → ℝ); set r : Fin k → ℝ := fun i ↦ (r_Q i : ℝ)
  have hz₀_D : D *ᵥ z₀ ≤ r := by
    change z₀ ∈ D.halfspacePolyhedron r; rw [← hHull_eq]; exact subset_convexHull ℝ _ hz₀_mem
  have hRec_eq : D.halfspacePolyhedron 0 = B_R.halfspacePolyhedron 0 := by
    have hrec := congrArg (fun C : PointedCone ℝ (Fin n₁ ⊕ Fin n₂ → ℝ) ↦
      (C : Set (Fin n₁ ⊕ Fin n₂ → ℝ)))
      (recessionCone_mixedIntegerHull I_int hPb_poly ⟨z₀, hz₀_mem⟩)
    rwa [hHull_eq, Matrix.recessionCone_halfspacePolyhedron ⟨z₀, hz₀_D⟩,
      Matrix.recessionCone_halfspacePolyhedron ⟨z₀, hz₀_mem.1⟩] at hrec
  let AG : Matrix (Fin m) (Fin n₁ ⊕ Fin n₂) ℝ := Matrix.of fun i ↦ Sum.elim (A_R i) (G_R i)
  have hAG_mul (z : Fin n₁ ⊕ Fin n₂ → ℝ) :
      AG *ᵥ z = A_R *ᵥ (fun j ↦ z (.inl j)) + G_R *ᵥ (fun j ↦ z (.inr j)) := by
    ext i; simp [AG, mulVec, dotProduct, Fintype.sum_sum_type]
  obtain ⟨γ, α, hγ0, hDγ_sub, hgap⟩ :=
    farkas_ineq_eq D r AG b_R (-Sum.elim c d) (-z_star) ⟨z₀, hz₀_D, (hAG_mul z₀).trans hp₀b⟩
      fun z hzD hzAG ↦ by
        have hz_hull : z ∈ mixedIntegerHull I_int (B_R.halfspacePolyhedron (Sum.elim 0 b_R)) :=
          hHull_eq.symm ▸ hzD
        rw [mixedIntegerHull_sliceRatMat_eq] at hz_hull; obtain ⟨w, hw_hull, rfl⟩ := hz_hull
        have hle : (z_star : EReal) ≤ ((dotProduct c w.1 + dotProduct d w.2 : ℝ) : EReal) := by
          rw [hz_star, ← inf_primalObj_convexHull_sliceLe_eq_primalOptVal A_R G_R b_R c d M]
          exact sInf_le (Set.mem_image_of_mem _ ⟨hw_hull, (hAG_mul _).symm.trans hzAG⟩)
        rw [EReal.coe_le_coe_iff] at hle
        have hdot : (-Sum.elim c d) ⬝ᵥ prodSumEquiv n₁ n₂ w =
            -(dotProduct c w.1 + dotProduct d w.2) := by
          simp [prodSumEquiv, dotProduct, Fintype.sum_sum_type]
        linarith
  have hDγ_eq : Dᵀ *ᵥ γ = Sum.elim (A_Rᵀ *ᵥ α - c) (G_Rᵀ *ᵥ α - d) := by
    ext col; have h := congrFun hDγ_sub col
    cases col <;> simp only [AG, mulVec, dotProduct, transpose_apply, Matrix.of_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply] at h ⊢ <;> linarith
  obtain ⟨v, hv0, hv_eq⟩ := (B_R.farkas_homogeneous (Dᵀ *ᵥ γ)).mpr fun z hzB ↦ by
    have hzD : D *ᵥ z ≤ 0 := show z ∈ D.halfspacePolyhedron 0 by rwa [hRec_eq]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hzD i) (hγ0 i)
  rw [hDγ_eq] at hv_eq
  let μ : Fin m → ℝ := fun i ↦ v (.inr i)
  have hμA (j : Fin n₁) : (A_Rᵀ *ᵥ α - c) j ≤ (A_Rᵀ *ᵥ μ) j := by
    have hj' : (B_Rᵀ *ᵥ v) (.inl j) = -v (.inl (.inl j)) + (A_Rᵀ *ᵥ μ) j := by
      simp [A_R, B_R, sliceRatMat, μ, mulVec, dotProduct, Fintype.sum_sum_type,
        apply_ite (Rat.cast : ℚ → ℝ)]
    have hv_j := congrFun hv_eq (.inl j); rw [Sum.elim_inl] at hv_j
    have hv_nn : 0 ≤ v (.inl (.inl j)) := hv0 (.inl (.inl j)); linarith
  have hμG (j : Fin n₂) : (G_Rᵀ *ᵥ α - d) j ≤ (G_Rᵀ *ᵥ μ) j := by
    have hj' : (B_Rᵀ *ᵥ v) (.inr j) = -v (.inl (.inr j)) + (G_Rᵀ *ᵥ μ) j := by
      simp [G_R, B_R, sliceRatMat, μ, mulVec, dotProduct, Fintype.sum_sum_type,
        apply_ite (Rat.cast : ℚ → ℝ)]
    have hv_j := congrFun hv_eq (.inr j); rw [Sum.elim_inr] at hv_j
    have hv_nn : 0 ≤ v (.inl (.inr j)) := hv0 (.inl (.inr j)); linarith
  have hwd : IsWellDefinedGenerator A_R G_R c d M α := fun ω ⟨p_ω, hp_ωM, hp_ωle⟩ ↦ by
    rw [generatorFun_def]; simp only [← genInnerObj_def]
    set U := (fun p ↦ ((genInnerObj A_R G_R c d α p : ℝ) : EReal)) '' sliceLe A_R G_R M ω
    have hlo : (⊥ : EReal) < sSup U :=
      (EReal.bot_lt_coe _).trans_le (le_sSup (s := U) ⟨p_ω, ⟨hp_ωM, hp_ωle⟩, rfl⟩)
    have hhi : sSup U ≤ ((dotProduct μ ω : ℝ) : EReal) :=
      sSup_le fun _ ⟨p, ⟨⟨hx, hy⟩, hple⟩, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (by
        have h1 : dotProduct (A_Rᵀ *ᵥ α - c) (intVec p.1) ≤ dotProduct (A_Rᵀ *ᵥ μ) (intVec p.1) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hμA j)
            (by rw [intVec_apply]; exact_mod_cast (hx j : 0 ≤ p.1 j))
        have h2 : dotProduct (G_Rᵀ *ᵥ α - d) p.2 ≤ dotProduct (G_Rᵀ *ᵥ μ) p.2 :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hμG j) (hy j : 0 ≤ p.2 j)
        have h3 : dotProduct (A_Rᵀ *ᵥ μ) (intVec p.1) + dotProduct (G_Rᵀ *ᵥ μ) p.2 =
            dotProduct μ (constraintMap A_R G_R p) := by
          rw [constraintMap_def, dotProduct_add, dotProduct_mulVec, mulVec_transpose,
            dotProduct_mulVec, mulVec_transpose]
        have h4 : dotProduct μ (constraintMap A_R G_R p) ≤ dotProduct μ ω :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hple i) (hv0 (.inr i))
        rw [genInnerObj_def]; linarith)
    change ((dotProduct α ω : ℝ) : EReal) - sSup U ≠ ⊥ ∧
      ((dotProduct α ω : ℝ) : EReal) - sSup U ≠ ⊤
    rw [← EReal.coe_toReal (hhi.trans_lt (EReal.coe_lt_top _)).ne hlo.ne', ← EReal.coe_sub]
    exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hsup_b : sSup ((fun p ↦ ((genInnerObj A_R G_R c d α p : ℝ) : EReal)) ''
      sliceLe A_R G_R M b_R) ≤ ((dotProduct γ r : ℝ) : EReal) :=
    sSup_le fun _ ⟨p, hpS, hp_eq⟩ ↦ hp_eq ▸ EReal.coe_le_coe_iff.mpr (by
      let zp := prodSumEquiv n₁ n₂ (embedPoint p)
      have hzp_D : D *ᵥ zp ≤ r := by
        change zp ∈ D.halfspacePolyhedron r; rw [← hHull_eq, mixedIntegerHull_sliceRatMat_eq]
        exact ⟨embedPoint p, subset_convexHull ℝ _ ⟨p, hpS, rfl⟩, rfl⟩
      have hobj : genInnerObj A_R G_R c d α p = γ ⬝ᵥ (D *ᵥ zp) := by
        rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm (Dᵀ *ᵥ γ) zp, hDγ_eq]
        simp [zp, prodSumEquiv, embedPoint_def, genInnerObj_def, dotProduct,
          Fintype.sum_sum_type, mul_comm]
      rw [hobj]; exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzp_D i) (hγ0 i))
  have hgen_ge : primalOptVal A_R G_R b_R c d M ≤ generatorFun A_R G_R c d M α b_R := by
    rw [← hz_star, generatorFun_def]; simp only [← genInnerObj_def]
    set s := sSup ((fun p ↦ ((genInnerObj A_R G_R c d α p : ℝ) : EReal)) '' sliceLe A_R G_R M b_R)
    cases hs : s using EReal.rec with
    | bot => rw [EReal.sub_bot (EReal.coe_ne_bot _)]; exact le_top
    | top => rw [hs] at hsup_b; simp at hsup_b
    | coe sv =>
      rw [hs, EReal.coe_le_coe_iff] at hsup_b
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith [dotProduct_comm α b_R]
  exact ⟨α, hwd, (hwd.coe_generatorReal ⟨p₀, hp₀M, hp₀b.le⟩).trans
    (le_antisymm (generatorFun_le_primalOptVal A_R G_R b_R c d M α) hgen_ge)⟩

private lemma halfspacePolyhedron_eq_finset_conv_add_recession {ι d : Type*}
    [Finite ι] [Fintype d] (B : Matrix ι d ℝ) (rhs : ι → ℝ) :
    ∃ V : Finset (d → ℝ),
      B.halfspacePolyhedron rhs = convexHull ℝ (V : Set (d → ℝ)) + B.halfspacePolyhedron 0 := by
  classical
  let _ := Fintype.ofFinite ι
  let p_id : Module.Dual ℝ ((d → ℝ) × ℝ) →ₗ[ℝ] Module.Dual ℝ ((d → ℝ) × ℝ) := LinearMap.id
  let f_row (i : ι) : Module.Dual ℝ ((d → ℝ) × ℝ) :=
    rhs i • LinearMap.snd ℝ (d → ℝ) ℝ -
      (LinearMap.proj i ∘ₗ B.mulVecLin ∘ₗ LinearMap.fst ℝ (d → ℝ) ℝ)
  let F_dual : Finset (Module.Dual ℝ ((d → ℝ) × ℝ)) :=
    insert (LinearMap.snd ℝ (d → ℝ) ℝ) (Finset.univ.image f_row)
  obtain ⟨s, hs_fin, hs_eq'⟩ := Submodule.fg_def.mp
    (PointedCone.DualFG.dual_of_finset (p := p_id) F_dual).fg
  obtain ⟨s_fin, rfl⟩ := hs_fin.exists_finset_coe
  have hmem_C (z : d → ℝ) (t : ℝ) :
      (z, t) ∈ PointedCone.hull ℝ (s_fin : Set ((d → ℝ) × ℝ)) ↔ 0 ≤ t ∧ B *ᵥ z ≤ t • rhs := by
    change (z, t) ∈ Submodule.span _ _ ↔ _; rw [hs_eq', PointedCone.mem_dual]
    simp only [p_id, F_dual, f_row, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, Set.mem_insert_iff, Set.mem_range, forall_eq_or_imp, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.id_coe, id_eq, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.snd_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.fst_apply,
      LinearMap.proj_apply, mulVecLin_apply, smul_eq_mul, sub_nonneg, Pi.le_def, Pi.smul_apply,
      mul_comm (rhs _)]
  have hs_nn : ∀ p ∈ s_fin, 0 ≤ p.2 := fun p hp ↦
    ((hmem_C p.1 p.2).mp (PointedCone.subset_hull hp)).1
  refine ⟨s_fin.positiveSliceGenerators, ?_⟩
  have h0 := congrArg (fun K : PointedCone ℝ (d → ℝ) ↦ (K : Set (d → ℝ)))
    (Finset.comap_inl_hull_eq_hull_zeroSliceGenerators s_fin hs_nn)
  have hzero : (PointedCone.hull ℝ (s_fin.zeroSliceGenerators : Set (d → ℝ)) : Set (d → ℝ)) =
      B.halfspacePolyhedron 0 := by
    rw [← h0]; ext z; change (z, (0 : ℝ)) ∈ PointedCone.hull ℝ (s_fin : Set ((d → ℝ) × ℝ)) ↔ _
    rw [hmem_C, zero_smul, Matrix.mem_halfspacePolyhedron_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_rfl, h⟩⟩
  rw [← hzero, ← Finset.setOf_prod_one_mem_hull_eq_convexHull_add s_fin hs_nn]; ext z
  rw [Matrix.mem_halfspacePolyhedron_iff, Set.mem_ofPred_eq, hmem_C, one_smul]
  exact ⟨fun h ↦ ⟨zero_le_one, h⟩, fun h ↦ h.2⟩

/-- For rational `A`, `G`, well-defined multiplier `α`, and any `ω ∈ OmegaLe`, the inner supremum
in `F_α(ω)` is attained as an `IsGreatest` maximum on `sliceLe`. -/
theorem IsWellDefinedGenerator.exists_isGreatest_sliceLe {m n₁ n₂ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℚ} {G : Matrix (Fin m) (Fin n₂) ℚ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ} {α : Fin m → ℝ}
    (hwd : IsWellDefinedGenerator (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      c d (nonnegMixedIntMonoid n₁ n₂) α) {ω : Fin m → ℝ}
    (hω : ω ∈ OmegaLe (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (nonnegMixedIntMonoid n₁ n₂)) :
    let A_R := A.map (Rat.cast : ℚ → ℝ); let G_R := G.map (Rat.cast : ℚ → ℝ)
    let M := nonnegMixedIntMonoid n₁ n₂
    ∃ p ∈ sliceLe A_R G_R M ω,
      IsGreatest (genInnerObj A_R G_R c d α '' sliceLe A_R G_R M ω)
        (genInnerObj A_R G_R c d α p) ∧
      generatorReal A_R G_R c d M α ω = dotProduct α ω - genInnerObj A_R G_R c d α p := by
  classical
  intro A_R G_R M
  let B_R := (sliceRatMat A G).map (Rat.cast : ℚ → ℝ)
  let P_ω := B_R.halfspacePolyhedron (Sum.elim 0 ω)
  let I_int : Set (Fin n₁ ⊕ Fin n₂) := Set.range Sum.inl
  obtain ⟨V, hP_decomp⟩ := halfspacePolyhedron_eq_finset_conv_add_recession B_R (Sum.elim 0 ω)
  obtain ⟨R_int, _, hR_real⟩ := exists_finset_int_pointedCone_hull_eq (sliceRatMat A G)
  let R : Finset (Fin n₁ ⊕ Fin n₂ → ℝ) := R_int.image fun g k ↦ (g k : ℝ)
  have hRec : B_R.halfspacePolyhedron 0 =
      (PointedCone.hull ℝ (R : Set (Fin n₁ ⊕ Fin n₂ → ℝ)) : Set (Fin n₁ ⊕ Fin n₂ → ℝ)) := by
    rw [Matrix.halfspacePolyhedron_def]; simpa only [B_R, R, Finset.coe_image] using hR_real
  let M_V : ℝ := ∑ v ∈ V, ‖v‖; let M_R : ℝ := ∑ r ∈ R, ‖r‖
  let U₀ : ℤ := max 0 ⌈M_V + M_R⌉
  have hU₀_ge : M_V + M_R ≤ (U₀ : ℝ) :=
    (Int.le_ceil _).trans (by exact_mod_cast le_max_right 0 ⌈M_V + M_R⌉)
  have hconv_V : convexHull ℝ (V : Set (Fin n₁ ⊕ Fin n₂ → ℝ)) ⊆ Metric.closedBall 0 M_V :=
    convexHull_min (fun v₀ hv₀ ↦ Metric.mem_closedBall.mpr ((dist_zero_right v₀).trans_le
      (Finset.single_le_sum (fun v _ ↦ norm_nonneg v) hv₀))) (convex_closedBall 0 M_V)
  obtain ⟨hnbot, _⟩ := hwd ω hω
  rw [generatorFun_def] at hnbot; simp only [← genInnerObj_def] at hnbot
  set U_set := (fun p ↦ ((genInnerObj A_R G_R c d α p : ℝ) : EReal)) '' sliceLe A_R G_R M ω
  have hs_ntop : sSup U_set ≠ ⊤ := fun htop ↦ hnbot (by rw [htop, EReal.sub_top])
  obtain ⟨p₀, hp₀M, hp₀le⟩ := hω
  have hp₀S : p₀ ∈ sliceLe A_R G_R M ω := ⟨hp₀M, hp₀le⟩
  set S_sup : ℝ := (sSup U_set).toReal
  have hS_sup : (S_sup : EReal) = sSup U_set := EReal.coe_toReal hs_ntop
    ((EReal.bot_lt_coe _).trans_le (le_sSup (s := U_set) ⟨p₀, hp₀S, rfl⟩)).ne'
  let w_obj : Fin n₁ ⊕ Fin n₂ → ℝ := Sum.elim (A_Rᵀ *ᵥ α - c) (G_Rᵀ *ᵥ α - d)
  have hw_eq (p) : w_obj ⬝ᵥ prodSumEquiv n₁ n₂ (embedPoint p) = genInnerObj A_R G_R c d α p := by
    simp [w_obj, prodSumEquiv, embedPoint_def, genInnerObj_def, dotProduct, Fintype.sum_sum_type]
  have hw_le_S {z} (hz : z ∈ P_ω ∩ mixedIntPoints I_int) : w_obj ⬝ᵥ z ≤ S_sup := by
    rw [sliceRatMat_inter_mixedIntPoints_eq] at hz; obtain ⟨_, ⟨p, hpS, rfl⟩, rfl⟩ := hz
    rw [hw_eq, ← EReal.coe_le_coe_iff, hS_sup]; exact le_sSup (s := U_set) ⟨p, hpS, rfl⟩
  have hcone_nonpos : ∀ zc ∈ PointedCone.hull ℝ (R : Set _), w_obj ⬝ᵥ zc ≤ 0 := by
    refine fun zc hzc ↦ Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ hu hv ↦ by rw [dotProduct_add]; linarith)
      (fun t _ _ hu ↦ by rw [← Nonneg.coe_smul, dotProduct_smul, smul_eq_mul]; exact
        mul_nonpos_of_nonneg_of_nonpos t.2 hu) hzc
    intro r hr; by_contra! hr_pos
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hr
    let z_b := prodSumEquiv n₁ n₂ (embedPoint p₀)
    obtain ⟨K, hK⟩ := exists_nat_gt ((S_sup - w_obj ⬝ᵥ z_b) / (w_obj ⬝ᵥ fun k ↦ (g k : ℝ)))
    have hz_b : z_b ∈ P_ω := by
      have h : z_b ∈ P_ω ∩ mixedIntPoints I_int := by
        rw [sliceRatMat_inter_mixedIntPoints_eq]; exact ⟨embedPoint p₀, ⟨p₀, hp₀S, rfl⟩, rfl⟩
      exact h.1
    have hg0 : B_R *ᵥ (fun k ↦ (g k : ℝ)) ≤ 0 :=
      show (fun k ↦ (g k : ℝ)) ∈ B_R.halfspacePolyhedron 0 by
        rw [hRec]; exact PointedCone.subset_hull hr
    have hshift : z_b + (K : ℝ) • (fun k ↦ (g k : ℝ)) ∈ P_ω ∩ mixedIntPoints I_int :=
      ⟨fun i ↦ by
        simp only [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith [hz_b i, mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg K) (hg0 i)],
       by rw [mem_mixedIntPoints_iff]; rintro _ ⟨j, rfl⟩
          exact ⟨p₀.1 j + K * g (.inl j), by simp [z_b, prodSumEquiv, embedPoint_def]⟩⟩
    have hle := hw_le_S hshift; rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hle
    linarith [(div_lt_iff₀ hr_pos).mp hK]
  rw [hRec] at hP_decomp
  have hrep : ∀ p ∈ sliceLe A_R G_R M ω, ∃ p_bar ∈ sliceLe A_R G_R M ω,
      (∀ j, p_bar.1 j ≤ U₀) ∧ (∀ j, p_bar.2 j ≤ (U₀ : ℝ)) ∧
      genInnerObj A_R G_R c d α p ≤ genInnerObj A_R G_R c d α p_bar := fun p hpS ↦ by
    let z := prodSumEquiv n₁ n₂ (embedPoint p)
    have hzP : z ∈ P_ω := by
      have hz : z ∈ P_ω ∩ mixedIntPoints I_int := by
        rw [sliceRatMat_inter_mixedIntPoints_eq]; exact ⟨embedPoint p, ⟨p, hpS, rfl⟩, rfl⟩
      exact hz.1
    rw [show P_ω = _ from hP_decomp] at hzP
    obtain ⟨v_part, hv_part, y_cone, hy_cone, hzy⟩ := Set.mem_add.mp hzP
    obtain ⟨μ, -, hμ⟩ := Submodule.mem_span_finset.mp hy_cone
    let z_bar := v_part + ∑ r ∈ R, Int.fract (μ r : ℝ) • r
    let z_cone := ∑ r ∈ R, (⌊(μ r : ℝ)⌋ : ℝ) • r
    have hz_sum : z = z_bar + z_cone := by
      have hy_eq : ∑ r ∈ R, (μ r : ℝ) • r = y_cone := by simpa only [← Nonneg.coe_smul] using hμ
      rw [← hzy, ← hy_eq]; dsimp only [z_bar, z_cone]
      rw [add_assoc, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← add_smul, add_comm, Int.floor_add_fract]
    have hz_bar_P : z_bar ∈ P_ω := by
      rw [show P_ω = _ from hP_decomp]
      exact ⟨v_part, hv_part, _, Submodule.sum_mem _ fun r hr ↦
        PointedCone.smul_mem _ (Int.fract_nonneg _) (PointedCone.subset_hull hr), rfl⟩
    have hz_cone_hull : z_cone ∈ PointedCone.hull ℝ (R : Set _) :=
      Submodule.sum_mem _ fun r hr ↦ PointedCone.smul_mem _
        (by exact_mod_cast Int.floor_nonneg.mpr (Subtype.prop (μ r))) (PointedCone.subset_hull hr)
    have hz_bar_I : z_bar ∈ mixedIntPoints I_int := by
      rw [mem_mixedIntPoints_iff]; rintro _ ⟨j, rfl⟩
      obtain ⟨mc, hmc⟩ : ∃ m : ℤ, (m : ℝ) = z_cone (.inl j) := by
        dsimp only [z_cone]; rw [Finset.sum_apply]
        refine Finset.sum_induction _ (fun y : ℝ ↦ ∃ m : ℤ, (m : ℝ) = y)
          (fun _ _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ ⟨m₁ + m₂, by simp [hm₁, hm₂]⟩) ⟨0, by simp⟩ fun r hr ↦ ?_
        obtain ⟨g, _, hgr⟩ := Finset.mem_image.mp hr
        exact ⟨⌊(μ r : ℝ)⌋ * g (.inl j), by simp [← hgr]⟩
      refine ⟨p.1 j - mc, ?_⟩
      rw [Int.cast_sub, hmc, show z_bar (.inl j) = z (.inl j) - z_cone (.inl j) by
        rw [hz_sum]; simp]
      rfl
    have hzb_norm : ‖z_bar‖ ≤ (U₀ : ℝ) := by
      have hv_b : ‖v_part‖ ≤ M_V := by simpa using Metric.mem_closedBall.mp (hconv_V hv_part)
      have hr_b : ‖∑ r ∈ R, Int.fract (μ r : ℝ) • r‖ ≤ M_R :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ by
          rw [norm_smul, Real.norm_of_nonneg (Int.fract_nonneg _)]
          exact mul_le_of_le_one_left (norm_nonneg r) (Int.fract_lt_one _).le)
      exact (norm_add_le _ _).trans ((add_le_add hv_b hr_b).trans hU₀_ge)
    have hzb_box (k) : z_bar k ≤ (U₀ : ℝ) :=
      ((le_abs_self _).trans (norm_le_pi_norm z_bar k)).trans hzb_norm
    have hzb_in : z_bar ∈ P_ω ∩ mixedIntPoints I_int := ⟨hz_bar_P, hz_bar_I⟩
    rw [sliceRatMat_inter_mixedIntPoints_eq] at hzb_in
    obtain ⟨_, ⟨p_bar, hp_barS, rfl⟩, hzb_eq⟩ := hzb_in
    refine ⟨p_bar, hp_barS, fun j ↦ by exact_mod_cast (show (p_bar.1 j : ℝ) ≤ (U₀ : ℝ) by
        simpa [prodSumEquiv, embedPoint_def] using
          (congrFun hzb_eq (.inl j)).trans_le (hzb_box _)),
      fun j ↦ by simpa [prodSumEquiv, embedPoint_def] using
        (congrFun hzb_eq (.inr j)).trans_le (hzb_box _), ?_⟩
    rw [← hw_eq p, ← hw_eq p_bar, hzb_eq]
    linarith [hcone_nonpos z_cone hz_cone_hull,
      show w_obj ⬝ᵥ z = w_obj ⬝ᵥ z_bar + w_obj ⬝ᵥ z_cone by rw [hz_sum, dotProduct_add]]
  let BoxX : Finset (Fin n₁ → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc 0 U₀
  let K : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    ((BoxX.image intVec : Finset _) : Set _) ×ˢ Set.Icc 0 (fun _ ↦ (U₀ : ℝ)) ∩
      {w | A_R *ᵥ w.1 + G_R *ᵥ w.2 ≤ ω}
  have hmem_K {p} (hpS : p ∈ sliceLe A_R G_R M ω) (hx : ∀ j, p.1 j ≤ U₀)
      (hy : ∀ j, p.2 j ≤ (U₀ : ℝ)) : embedPoint p ∈ K :=
    ⟨⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _
        (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨hpS.1.1 j, hx j⟩)),
      ⟨hpS.1.2, hy⟩⟩, hpS.2⟩
  have hIcc_comp : IsCompact (Set.Icc (0 : Fin n₂ → ℝ) (fun _ ↦ (U₀ : ℝ))) := by
    rw [show Set.Icc (0 : Fin n₂ → ℝ) (fun _ ↦ (U₀ : ℝ)) =
      Set.univ.pi fun _ ↦ Set.Icc 0 (U₀ : ℝ) by ext; simp [Set.mem_Icc, Pi.le_def]]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_comp : IsCompact K :=
    ((Finset.finite_toSet _).isCompact.prod hIcc_comp).inter_right (by
      simp only [Pi.le_def, mulVec, dotProduct, Pi.add_apply, Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_le (by fun_prop) continuous_const)
  let f_obj (w : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : ℝ :=
    dotProduct (A_Rᵀ *ᵥ α - c) w.1 + dotProduct (G_Rᵀ *ᵥ α - d) w.2
  have hf_cont : Continuous f_obj := by simp only [f_obj, dotProduct]; fun_prop
  obtain ⟨p₀_bar, hp₀_barS, hx0, hy0, _⟩ := hrep p₀ hp₀S
  obtain ⟨w_star, ⟨⟨hw_x, hw_y⟩, hw_le⟩, hw_max⟩ :=
    hK_comp.exists_isMaxOn ⟨embedPoint p₀_bar, hmem_K hp₀_barS hx0 hy0⟩ hf_cont.continuousOn
  obtain ⟨x_star, hx_star, hx_eq⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw_x)
  let p_star : (Fin n₁ → ℤ) × (Fin n₂ → ℝ) := (x_star, w_star.2)
  have hp_star_S : p_star ∈ sliceLe A_R G_R M ω :=
    ⟨⟨fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hx_star j)).1, hw_y.1⟩, by
      have hw_le' : A_R *ᵥ w_star.1 + G_R *ᵥ w_star.2 ≤ ω := hw_le
      rwa [constraintMap_def, show intVec p_star.1 = w_star.1 from hx_eq]⟩
  have hp_star_ge : ∀ p ∈ sliceLe A_R G_R M ω,
      genInnerObj A_R G_R c d α p ≤ genInnerObj A_R G_R c d α p_star := fun p hpS ↦ by
    obtain ⟨p_bar, hp_barS, hx_u, hy_u, hle_bar⟩ := hrep p hpS
    have hmax_bar : f_obj (embedPoint p_bar) ≤ f_obj w_star := hw_max (hmem_K hp_barS hx_u hy_u)
    exact hle_bar.trans (by
      simpa only [f_obj, genInnerObj_def, embedPoint_def, p_star, ← hx_eq] using hmax_bar)
  have hsup_eq : sSup U_set = ((genInnerObj A_R G_R c d α p_star : ℝ) : EReal) :=
    le_antisymm
      (sSup_le fun _ ⟨p, hpS, hp_eq⟩ ↦ hp_eq ▸ EReal.coe_le_coe_iff.mpr (hp_star_ge p hpS))
      (le_sSup (s := U_set) ⟨p_star, hp_star_S, rfl⟩)
  refine ⟨p_star, hp_star_S,
    ⟨Set.mem_image_of_mem _ hp_star_S, fun _ ⟨p, hpS, hp_eq⟩ ↦ hp_eq ▸ hp_star_ge p hpS⟩, ?_⟩
  rw [generatorReal_def, generatorFun_def]; simp only [← genInnerObj_def]
  change (((dotProduct α ω : ℝ) : EReal) - sSup U_set).toReal = _
  rw [hsup_eq, ← EReal.coe_sub, EReal.toReal_coe]

end RationalGeneratorCore

/-! ### 3. Proposition 1: Strong subadditive duality for rational linear MIPs -/

section StrongDualityLinear

private def slack1RatMat {m n₂ : ℕ} (G : Matrix (Fin m) (Fin n₂) ℚ) :
    Matrix (Fin m) (Fin (n₂ + 1)) ℚ :=
  Matrix.of fun i ↦ Fin.append (G i) ![-1]

private def slack1Pack {n₂ : ℕ} (y : Fin n₂ → ℝ) (t : ℝ) : Fin (n₂ + 1) → ℝ :=
  Fin.append y ![t]

private def slack1Orig {n₂ : ℕ} (v : Fin (n₂ + 1) → ℝ) : Fin n₂ → ℝ :=
  fun j ↦ v (Fin.castAdd 1 j)

private def slack1Val {n₂ : ℕ} (v : Fin (n₂ + 1) → ℝ) : ℝ :=
  v (Fin.natAdd n₂ 0)

@[simp] private lemma slack1Orig_pack {n₂ : ℕ} (y : Fin n₂ → ℝ) (t : ℝ) :
    slack1Orig (slack1Pack y t) = y := by ext j; simp [slack1Orig, slack1Pack]

@[simp] private lemma slack1Val_pack {n₂ : ℕ} (y : Fin n₂ → ℝ) (t : ℝ) :
    slack1Val (slack1Pack y t) = t := by
  dsimp [slack1Val, slack1Pack]; rw [Fin.append_right]; rfl

private lemma slack1Pack_nonneg {n₂ : ℕ} {y : Fin n₂ → ℝ} {t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    0 ≤ slack1Pack y t :=
  Fin.addCases (fun j ↦ by simpa [slack1Pack] using hy j) fun k ↦ by
    fin_cases k; dsimp [slack1Pack]; rw [Fin.append_right]; exact ht

@[simp] private lemma dotProduct_slack1Pack {n₂ : ℕ} (y : Fin n₂ → ℝ) (t : ℝ)
    (v : Fin (n₂ + 1) → ℝ) :
    dotProduct (slack1Pack y t) v = dotProduct y (slack1Orig v) + t * slack1Val v := by
  dsimp [dotProduct, slack1Pack, slack1Orig, slack1Val]
  rw [Fin.sum_univ_add, Fin.sum_univ_one, Fin.append_right, Matrix.cons_val_zero]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Fin.append_left]

private lemma slack1RatMat_mulVec {m n₂ : ℕ} (G : Matrix (Fin m) (Fin n₂) ℚ)
    (v : Fin (n₂ + 1) → ℝ) :
    (slack1RatMat G).map (Rat.cast : ℚ → ℝ) *ᵥ v =
      G.map (Rat.cast : ℚ → ℝ) *ᵥ slack1Orig v - slack1Val v • (1 : Fin m → ℝ) := by
  ext i; dsimp [slack1RatMat, slack1Orig, slack1Val, mulVec, dotProduct]
  rw [Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [Fin.append_left, Fin.append_right, Matrix.cons_val_zero, Rat.cast_neg, Rat.cast_one,
    neg_one_mul, mul_one, sub_eq_add_neg]

/-- Proposition 1 (`\label{prop:strongSubadditiveLinear}`, `main.tex:322-328`), solvability and
attainment: for any feasible rational linear MIP with `primalOptVal ≠ ⊥`, there exists a feasible
subadditive dual function `f : ℝ^m → ℝ` attaining `f b = primalOptVal`. -/
theorem linearMIP_strong_duality_attainment {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℚ) (G : Matrix (Fin m) (Fin n₂) ℚ) (b : Fin m → ℚ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (hfeas : (primalFeasible (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) (nonnegMixedIntMonoid n₁ n₂)).Nonempty)
    (hfin : primalOptVal (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) c d (nonnegMixedIntMonoid n₁ n₂) ≠ ⊥) :
    let A_R := A.map (Rat.cast : ℚ → ℝ); let G_R := G.map (Rat.cast : ℚ → ℝ)
    let b_R : Fin m → ℝ := fun i ↦ (b i : ℝ); let M := nonnegMixedIntMonoid n₁ n₂
    ∃ f : (Fin m → ℝ) → ℝ, IsLinearMIPSubadditiveDualFeasible A_R G_R c d f ∧
      (f b_R : EReal) = primalOptVal A_R G_R b_R c d M ∧
      linearMIPSubadditiveDualOptVal A_R G_R b_R c d = primalOptVal A_R G_R b_R c d M := by
  intro A_R G_R b_R M; obtain ⟨p₀, hp₀M, hp₀b⟩ := hfeas
  have hntop : primalOptVal A_R G_R b_R c d M ≠ ⊤ :=
    ne_of_lt ((sInf_le (Set.mem_image_of_mem _ ⟨hp₀M, hp₀b⟩) :
      primalOptVal A_R G_R b_R c d M ≤ (primalObj c d p₀ : EReal)).trans_lt (EReal.coe_lt_top _))
  set z_star : ℝ := (primalOptVal A_R G_R b_R c d M).toReal
  have hz_star : (z_star : EReal) = primalOptVal A_R G_R b_R c d M := EReal.coe_toReal hntop hfin
  let G_Q := slack1RatMat G; let G_S := G_Q.map (Rat.cast : ℚ → ℝ)
  let M_S := nonnegMixedIntMonoid n₁ (n₂ + 1)
  let p₀_S : (Fin n₁ → ℤ) × (Fin (n₂ + 1) → ℝ) := (p₀.1, slack1Pack p₀.2 0)
  have hp₀_SM : p₀_S ∈ M_S := ⟨hp₀M.1, slack1Pack_nonneg hp₀M.2 le_rfl⟩
  have hp₀_Sb : constraintMap A_R G_S p₀_S = b_R := by
    rw [constraintMap_def, slack1RatMat_mulVec]
    simp only [p₀_S, slack1Orig_pack, slack1Val_pack, zero_smul, sub_zero]; exact hp₀b
  obtain ⟨k_e, E_Q, q_Q, hHull_S⟩ := isRationalPolyhedron_iff_exists_rat_matrix.mp
    (isRationalPolyhedron_mixedIntegerHull (Set.range Sum.inl)
      (isRationalPolyhedron_sliceRatMat A G_Q b))
  set E_mat := E_Q.map (Rat.cast : ℚ → ℝ); set q_rhs : Fin k_e → ℝ := fun i ↦ (q_Q i : ℝ)
  let X' : Set ((Fin n₁ → ℝ) × (Fin (n₂ + 1) → ℝ)) := {w | 0 ≤ slack1Val w.2}
  let T' : Set ((Fin n₁ → ℝ) × (Fin (n₂ + 1) → ℝ)) := {w | slack1Val w.2 = 0}
  have hX'_conv : Convex ℝ X' := fun _ hw₁ _ hw₂ _ _ ha hb _ ↦
    add_nonneg (mul_nonneg ha hw₁) (mul_nonneg hb hw₂)
  have hT'_face : IsFaceOfConvexSet T' X' := by
    rw [isFaceOfConvexSet_iff]
    refine ⟨fun _ hw ↦ hw.ge, fun w₁ hw₁ w₂ hw₂ a b_c _ _ _ ↦ ?_,
      fun w₁ hw₁ w₂ hw₂ a b_c ha hb _ hcomb ↦ ?_⟩
    · change a * slack1Val w₁.2 + b_c * slack1Val w₂.2 = 0; rw [hw₁, hw₂]; ring
    · change a * slack1Val w₁.2 + b_c * slack1Val w₂.2 = 0 at hcomb
      have hw1' : 0 ≤ slack1Val w₁.2 := hw₁; have hw2' : 0 ≤ slack1Val w₂.2 := hw₂
      change slack1Val w₁.2 = 0 ∧ slack1Val w₂.2 = 0
      exact ⟨by nlinarith, by nlinarith⟩
  let projOrig : ((Fin n₁ → ℝ) × (Fin (n₂ + 1) → ℝ)) →ₗ[ℝ] ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    { toFun := fun w ↦ (w.1, slack1Orig w.2)
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let AGS : Matrix (Fin m) (Fin n₁ ⊕ Fin (n₂ + 1)) ℝ := Matrix.of fun i ↦ Sum.elim (A_R i) (G_S i)
  have hAGS_mul (z : Fin n₁ ⊕ Fin (n₂ + 1) → ℝ) :
      AGS *ᵥ z = A_R *ᵥ (fun j ↦ z (.inl j)) + G_S *ᵥ (fun j ↦ z (.inr j)) := by
    ext i; simp [AGS, mulVec, dotProduct, Fintype.sum_sum_type]
  let D_pen : Matrix (Fin k_e ⊕ Unit) (Fin n₁ ⊕ Fin (n₂ + 1)) ℝ :=
    Matrix.of fun row col ↦ match row with
      | .inl r => E_mat r col
      | .inr () => if col = .inr (Fin.natAdd n₂ 0) then 1 else 0
  let r_pen : Fin k_e ⊕ Unit → ℝ := Sum.elim q_rhs 0
  let z₀_S := prodSumEquiv n₁ (n₂ + 1) (embedPoint p₀_S)
  have hz₀_Dpen : D_pen *ᵥ z₀_S ≤ r_pen := by
    have hz_E : E_mat *ᵥ z₀_S ≤ q_rhs := by
      change z₀_S ∈ E_mat.halfspacePolyhedron q_rhs; rw [← hHull_S, mixedIntegerHull_sliceRatMat_eq]
      exact ⟨embedPoint p₀_S, subset_convexHull ℝ _ ⟨p₀_S, ⟨hp₀_SM, hp₀_Sb.le⟩, rfl⟩, rfl⟩
    rintro (r | ⟨⟩)
    · exact hz_E r
    · exact (show slack1Val p₀_S.2 ≤ 0 by simp [p₀_S]).trans_eq'
        (by simp [D_pen, z₀_S, prodSumEquiv, embedPoint_def, slack1Val, mulVec, dotProduct])
  let c_zero : Fin n₁ ⊕ Fin (n₂ + 1) → ℝ := Sum.elim c (slack1Pack d 0)
  obtain ⟨γ_pen, α_pen, hγ0, hDγ_eq, hgap_pen⟩ :=
    farkas_ineq_eq D_pen r_pen AGS b_R (-c_zero) (-z_star)
      ⟨z₀_S, hz₀_Dpen, (hAGS_mul z₀_S).trans hp₀_Sb⟩ fun z hzD hzAGS ↦ by
        have hz_E : z ∈ E_mat.halfspacePolyhedron q_rhs := fun r ↦ hzD (.inl r)
        rw [← hHull_S, mixedIntegerHull_sliceRatMat_eq] at hz_E; obtain ⟨w, hw_hull, rfl⟩ := hz_E
        have hsub_X' : embedPoint '' sliceLe A_R G_S M_S b_R ⊆ X' := by
          rintro _ ⟨p, ⟨⟨_, hy⟩, _⟩, rfl⟩; exact hy _
        have hw_X' : w ∈ X' := convexHull_min hsub_X' hX'_conv hw_hull
        have ht_le : slack1Val w.2 ≤ 0 := by
          simpa [D_pen, r_pen, mulVec, dotProduct, slack1Val, prodSumEquiv] using hzD (.inr ())
        have hw_T' : w ∈ T' := le_antisymm ht_le hw_X'
        have hw_face : w ∈ convexHull ℝ (T' ∩ embedPoint '' sliceLe A_R G_S M_S b_R) := by
          rw [← convexHull_inter_face_eq _ hX'_conv hT'_face,
            Set.inter_eq_self_of_subset_right hsub_X']
          exact ⟨hw_hull, hw_T'⟩
        have hproj_sub : projOrig '' (T' ∩ embedPoint '' sliceLe A_R G_S M_S b_R) ⊆
            embedPoint '' sliceLe A_R G_R M b_R := by
          rintro _ ⟨_, ⟨hw0, p, ⟨⟨hx, hy⟩, hple⟩, rfl⟩, rfl⟩
          refine ⟨(p.1, slack1Orig p.2), ⟨⟨hx, fun _ ↦ hy _⟩, ?_⟩, rfl⟩
          have h0 : slack1Val p.2 = 0 := hw0
          rw [constraintMap_def, slack1RatMat_mulVec, h0, zero_smul, sub_zero] at hple
          exact hple
        have hproj_hull : projOrig w ∈ convexHull ℝ (embedPoint '' sliceLe A_R G_R M b_R) :=
          convexHull_mono hproj_sub (projOrig.image_convexHull _ ▸ Set.mem_image_of_mem _ hw_face)
        have hw_eq : A_R *ᵥ (projOrig w).1 + G_R *ᵥ (projOrig w).2 = b_R := by
          have h := (hAGS_mul (prodSumEquiv n₁ (n₂ + 1) w)).symm.trans hzAGS
          change A_R *ᵥ w.1 + G_S *ᵥ w.2 = b_R at h
          rw [slack1RatMat_mulVec, show slack1Val w.2 = 0 from hw_T', zero_smul, sub_zero] at h
          exact h
        have hle : (z_star : EReal) ≤
            ((dotProduct c (projOrig w).1 + dotProduct d (projOrig w).2 : ℝ) : EReal) := by
          rw [hz_star, ← inf_primalObj_convexHull_sliceLe_eq_primalOptVal A_R G_R b_R c d M]
          exact sInf_le (Set.mem_image_of_mem _ ⟨hproj_hull, hw_eq⟩)
        rw [EReal.coe_le_coe_iff] at hle
        have hcz : (-c_zero) ⬝ᵥ prodSumEquiv n₁ (n₂ + 1) w =
            -(dotProduct c w.1 + dotProduct d (slack1Orig w.2)) := by
          have hd0 : dotProduct (slack1Pack d 0) w.2 = dotProduct d (slack1Orig w.2) := by simp
          have hs : (-c_zero) ⬝ᵥ prodSumEquiv n₁ (n₂ + 1) w =
              -(dotProduct c w.1 + dotProduct (slack1Pack d 0) w.2) := by
            simp [c_zero, prodSumEquiv, dotProduct, Fintype.sum_sum_type, add_comm]
          linarith
        change z_star ≤ dotProduct c w.1 + dotProduct d (slack1Orig w.2) at hle; linarith
  let lam : ℝ := γ_pen (.inr ()); let d_S : Fin (n₂ + 1) → ℝ := slack1Pack d lam
  have hopt_ge : primalOptVal A_R G_R b_R c d M ≤ primalOptVal A_R G_S b_R c d_S M_S := by
    rw [← hz_star, primalOptVal_def]
    refine le_sInf fun _ ⟨p, ⟨hpM, hpb⟩, hp_eq⟩ ↦ hp_eq ▸ EReal.coe_le_coe_iff.mpr ?_
    let zp := prodSumEquiv n₁ (n₂ + 1) (embedPoint p)
    have hzp_E : E_mat *ᵥ zp ≤ q_rhs := by
      change zp ∈ E_mat.halfspacePolyhedron q_rhs
      rw [← hHull_S, mixedIntegerHull_sliceRatMat_eq]
      exact ⟨embedPoint p, subset_convexHull ℝ _ ⟨p, ⟨hpM, hpb.le⟩, rfl⟩, rfl⟩
    have hpair : γ_pen ⬝ᵥ (D_pen *ᵥ zp) - α_pen ⬝ᵥ b_R = -c_zero ⬝ᵥ zp := by
      have h1 := congrArg (· ⬝ᵥ zp) hDγ_eq
      rw [sub_dotProduct, mulVec_transpose, ← dotProduct_mulVec, mulVec_transpose,
        ← dotProduct_mulVec, (hAGS_mul zp).trans hpb] at h1
      exact h1
    have hD_le : γ_pen ⬝ᵥ (D_pen *ᵥ zp) ≤ γ_pen ⬝ᵥ r_pen + lam * slack1Val p.2 := by
      simp only [D_pen, r_pen, dotProduct, Fintype.sum_sum_type, Fintype.univ_punit,
        Finset.sum_singleton, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, add_zero]
      have hE : ∑ i, γ_pen (.inl i) * (D_pen *ᵥ zp) (.inl i) ≤ ∑ i, γ_pen (.inl i) * q_rhs i :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hzp_E i) (hγ0 (.inl i))
      have ht : (D_pen *ᵥ zp) (.inr ()) = slack1Val p.2 := by
        simp [D_pen, zp, prodSumEquiv, embedPoint_def, slack1Val, mulVec, dotProduct]
      rw [ht]; linarith
    have hcz_p : -c_zero ⬝ᵥ zp = -primalObj c d_S p + lam * slack1Val p.2 := by
      have hd0 : dotProduct (slack1Pack d 0) p.2 = dotProduct d (slack1Orig p.2) := by simp
      have h0 : -c_zero ⬝ᵥ zp = -(dotProduct c (intVec p.1) + dotProduct (slack1Pack d 0) p.2) := by
        simp [c_zero, zp, prodSumEquiv, embedPoint_def, dotProduct, Fintype.sum_sum_type, add_comm]
      have hdS : primalObj c d_S p =
          dotProduct c (intVec p.1) + (dotProduct d (slack1Orig p.2) + lam * slack1Val p.2) := by
        rw [primalObj_def]; dsimp only [d_S]; rw [dotProduct_slack1Pack]
      linarith
    linarith
  have hfin_S : primalOptVal A_R G_S b_R c d_S M_S ≠ ⊥ :=
    ((EReal.bot_lt_coe z_star).trans_le (hz_star.trans_le hopt_ge)).ne'
  obtain ⟨α_S, hwd_S, hval_S⟩ := exists_rational_linearMIP_generator A G_Q b c d_S
    ⟨p₀_S, hp₀_SM, hp₀_Sb⟩ hfin_S
  change ((generatorReal A_R G_S c d_S M_S α_S b_R : ℝ) : EReal) = _ at hval_S
  have hΩ_univ : OmegaLe A_R G_S M_S = Set.univ := by
    ext ω; simp only [Set.mem_univ, iff_true, mem_OmegaLe_iff]
    let t_ω : ℝ := ∑ k : Fin m, |ω k|
    refine ⟨(0, slack1Pack 0 t_ω), ⟨le_rfl, slack1Pack_nonneg le_rfl
      (Finset.sum_nonneg fun k _ ↦ abs_nonneg (ω k))⟩, fun i ↦ ?_⟩
    rw [constraintMap_def, intVec_zero, mulVec_zero, zero_add, slack1RatMat_mulVec]
    simp only [slack1Orig_pack, slack1Val_pack, mulVec_zero, Pi.sub_apply, Pi.smul_apply,
      Pi.zero_apply, Pi.one_apply, smul_eq_mul, mul_one, zero_sub]
    exact neg_le.mp ((neg_le_abs (ω i)).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (ω k)) (Finset.mem_univ i)))
  let f : (Fin m → ℝ) → ℝ := generatorReal A_R G_S c d_S M_S α_S
  have hdual_S := hwd_S.isSubadditiveDualFeasible (isIntegralGeneratingSet_self M_S)
  rw [hΩ_univ, isSubadditiveDualFeasible_iff, isSubadditiveOn_univ_iff] at hdual_S
  have hf_feas : IsLinearMIPSubadditiveDualFeasible A_R G_R c d f := by
    refine ⟨hdual_S.1, hdual_S.2.1, fun j ↦ ?_, fun j ↦ ?_⟩
    · let pj : (Fin n₁ → ℤ) × (Fin (n₂ + 1) → ℝ) := (Pi.single j 1, 0)
      have hpjM : pj ∈ M_S := ⟨fun j' ↦ by by_cases h : j' = j <;> simp [pj, h], le_rfl⟩
      have hc_eq : constraintMap A_R G_S pj = A_Rᵀ j := by
        ext i; simp [pj, constraintMap_def, mulVec, dotProduct, Pi.single_apply, apply_ite]
      have ho_eq : primalObj c d_S pj = c j := by
        simp [pj, primalObj_def, dotProduct, Pi.single_apply, apply_ite]
      change generatorReal A_R G_S c d_S M_S α_S (A_Rᵀ j) ≤ c j
      rw [← hc_eq, ← ho_eq]; exact hdual_S.2.2 pj hpjM
    · rw [Subadditive.upperDirDeriv_def]; refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      let qj : (Fin n₁ → ℤ) × (Fin (n₂ + 1) → ℝ) := (0, slack1Pack (Pi.single j δ) 0)
      have hqjM : qj ∈ M_S := ⟨le_rfl, slack1Pack_nonneg
        (fun j' ↦ by by_cases h : j' = j <;> simp [h, hδ.le]) le_rfl⟩
      have hc_eq : constraintMap A_R G_S qj = δ • (G_Rᵀ j) := by
        rw [constraintMap_def, show qj.1 = 0 from rfl, intVec_zero, mulVec_zero, zero_add,
          slack1RatMat_mulVec]
        simp only [qj, slack1Orig_pack, slack1Val_pack, zero_smul, sub_zero]
        dsimp only [G_R]; ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]
      have ho_eq : primalObj c d_S qj = d j * δ := by
        rw [primalObj_def, show qj.1 = 0 from rfl, intVec_zero, dotProduct_zero, zero_add]
        dsimp only [d_S, qj]
        rw [dotProduct_slack1Pack, slack1Orig_pack, slack1Val_pack, mul_zero, add_zero]
        simp [dotProduct, Pi.single_apply]
      have hle : f (constraintMap A_R G_S qj) ≤ primalObj c d_S qj := hdual_S.2.2 qj hqjM
      rw [hc_eq, ho_eq] at hle
      exact EReal.coe_le_coe_iff.mpr ((div_le_iff₀ hδ).mpr hle)
  have hfb_le_dual : (f b_R : EReal) ≤ linearMIPSubadditiveDualOptVal A_R G_R b_R c d := by
    rw [linearMIPSubadditiveDualOptVal_def]; exact le_sSup (Set.mem_image_of_mem _ hf_feas)
  have hdual_le_opt := linearMIPSubadditiveDualOptVal_le_primalOptVal A_R G_R b_R c d
  have hfb_ge_opt : primalOptVal A_R G_R b_R c d M ≤ (f b_R : EReal) := hopt_ge.trans hval_S.symm.le
  exact ⟨f, hf_feas, le_antisymm (hfb_le_dual.trans hdual_le_opt) hfb_ge_opt,
    le_antisymm hdual_le_opt (hfb_ge_opt.trans hfb_le_dual)⟩

/-- Proposition 1 (`\label{prop:strongSubadditiveLinear}`, `main.tex:322-328`), unconditional zero
duality gap for all feasible rational linear MIPs (including `primalOptVal = ⊥`). -/
theorem linearMIP_strong_duality_gap {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℚ) (G : Matrix (Fin m) (Fin n₂) ℚ) (b : Fin m → ℚ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (hfeas : (primalFeasible (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) (nonnegMixedIntMonoid n₁ n₂)).Nonempty) :
    linearMIPSubadditiveDualOptVal (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) c d =
      primalOptVal (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
        (fun i ↦ (b i : ℝ)) c d (nonnegMixedIntMonoid n₁ n₂) := by
  by_cases hfin : primalOptVal (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) c d (nonnegMixedIntMonoid n₁ n₂) = ⊥
  · rw [hfin]; exact le_bot_iff.mp (hfin ▸ linearMIPSubadditiveDualOptVal_le_primalOptVal _ _ _ c d)
  · exact (linearMIP_strong_duality_attainment A G b c d hfeas hfin).choose_spec.2.2

/-- Counterexample for unbounded rational linear MIPs: on `min { -x₂ : x₁ - x₂ = 1, x ∈ ℤ_+^2
}`, `z* = -∞` (`⊥`), no
`f` is linear-MIP subadditive dual feasible, and no `α` yields a well-defined generator `F_α`. -/
theorem erratum_linearMIP_unbounded_no_dual_feasible :
    let A : Matrix (Fin 1) (Fin 2) ℚ := Matrix.of ![![1, -1]]
    let G : Matrix (Fin 1) (Fin 0) ℚ := Matrix.of ![![ ]]
    let b : Fin 1 → ℚ := ![1]; let c : Fin 2 → ℝ := ![0, -1]; let d : Fin 0 → ℝ := ![]
    let A_R := A.map (Rat.cast : ℚ → ℝ); let G_R := G.map (Rat.cast : ℚ → ℝ)
    let b_R : Fin 1 → ℝ := fun i ↦ (b i : ℝ); let M := nonnegMixedIntMonoid 2 0
    (primalFeasible A_R G_R b_R M).Nonempty ∧ primalOptVal A_R G_R b_R c d M = ⊥ ∧
      (¬ ∃ f, IsLinearMIPSubadditiveDualFeasible A_R G_R c d f) ∧
      (¬ ∃ α, IsWellDefinedGenerator A_R G_R c d M α) := by
  intro A G b c d A_R G_R b_R M
  let pk (k : ℕ) : (Fin 2 → ℤ) × (Fin 0 → ℝ) := (![(k + 1 : ℤ), (k : ℤ)], ![])
  have hpk (k : ℕ) : pk k ∈ primalFeasible A_R G_R b_R M :=
    ⟨⟨fun j ↦ by fin_cases j <;> simp [pk]; omega, fun j ↦ Fin.elim0 j⟩,
      by ext i; fin_cases i; simp [pk, A_R, G_R, b_R, A, b, constraintMap_def, mulVec, dotProduct]⟩
  have hobj (k : ℕ) : primalObj c d (pk k) = -(k : ℝ) := by
    simp [pk, c, d, primalObj_def, dotProduct]
  have hbot : primalOptVal A_R G_R b_R c d M = ⊥ := by
    rw [eq_bot_iff]; refine le_of_forall_gt_imp_ge_of_dense fun v hv ↦ ?_
    cases v using EReal.rec with
    | bot => exact (lt_irrefl ⊥ hv).elim
    | top => exact le_top
    | coe r =>
      obtain ⟨k, hk⟩ := exists_nat_gt (-r)
      exact (sInf_le (Set.mem_image_of_mem _ (hpk k))).trans
        (by rw [hobj k, EReal.coe_le_coe_iff]; linarith)
  refine ⟨⟨pk 0, hpk 0⟩, hbot, ?_, fun ⟨α, hwd⟩ ↦
    EReal.coe_ne_bot _ (le_bot_iff.mp (hbot ▸ hwd.generatorReal_le_primalOptVal b_R))⟩
  rintro ⟨f, hf⟩; set K := ⌈-f b_R⌉₊ + 1
  have h2 := linearMIP_subadditive_weak_duality (hpk K) hf; rw [hobj K] at h2
  linarith [Nat.le_ceil (-f b_R), (show (⌈-f b_R⌉₊ : ℝ) < (K : ℝ) by simp [K])]

end StrongDualityLinear

/-! ### 4. Proposition 2: Optimal generator subadditive functions for rational linear MIPs -/

section OptimalGeneratorLinear

/-- Proposition 2 (`\label{prop:generatorLinear}`, `main.tex:340-351`): for any feasible rational
linear MIP with `primalOptVal ≠ ⊥`, there exists `α : Fin m → ℝ` such that `generatorReal ... α`
is well-defined, subadditive dual feasible on `Ω = OmegaEq`, optimal at `b`, and attains an
`IsGreatest` inner maximum on `sliceLe` for every `ω ∈ OmegaLe` (hence every `ω ∈ OmegaEq`). -/
theorem linearMIP_optimal_generator {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℚ) (G : Matrix (Fin m) (Fin n₂) ℚ) (b : Fin m → ℚ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    (hI : IsIntegralGeneratingSet (nonnegMixedIntMonoid n₁ n₂) I)
    (hfeas : (primalFeasible (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) (nonnegMixedIntMonoid n₁ n₂)).Nonempty)
    (hfin : primalOptVal (A.map (Rat.cast : ℚ → ℝ)) (G.map (Rat.cast : ℚ → ℝ))
      (fun i ↦ (b i : ℝ)) c d (nonnegMixedIntMonoid n₁ n₂) ≠ ⊥) :
    let A_R := A.map (Rat.cast : ℚ → ℝ); let G_R := G.map (Rat.cast : ℚ → ℝ)
    let b_R : Fin m → ℝ := fun i ↦ (b i : ℝ); let M := nonnegMixedIntMonoid n₁ n₂
    ∃ α : Fin m → ℝ, IsWellDefinedGenerator A_R G_R c d M α ∧
      IsSubadditiveDualFeasible A_R G_R c d I (OmegaEq A_R G_R M) (generatorReal A_R G_R c d M α) ∧
      ((generatorReal A_R G_R c d M α b_R : ℝ) : EReal) = primalOptVal A_R G_R b_R c d M ∧
      subadditiveDualOptVal A_R G_R b_R c d I (OmegaEq A_R G_R M) =
        primalOptVal A_R G_R b_R c d M ∧
      (∀ ω ∈ OmegaLe A_R G_R M, ∃ p ∈ sliceLe A_R G_R M ω,
        IsGreatest (genInnerObj A_R G_R c d α '' sliceLe A_R G_R M ω)
          (genInnerObj A_R G_R c d α p) ∧
        generatorReal A_R G_R c d M α ω = dotProduct α ω - genInnerObj A_R G_R c d α p) := by
  intro A_R G_R b_R M
  obtain ⟨α, hwd, hval⟩ := exists_rational_linearMIP_generator A G b c d hfeas hfin
  have hdual_le := hwd.isSubadditiveDualFeasible hI
  have hsub_eq := OmegaEq_subset_OmegaLe A_R G_R M
  have hdual_eq : IsSubadditiveDualFeasible A_R G_R c d I (OmegaEq A_R G_R M)
      (generatorReal A_R G_R c d M α) :=
    ⟨fun u hu v hv huv ↦ hdual_le.1 u (hsub_eq hu) v (hsub_eq hv) (hsub_eq huv),
      hdual_le.2.1, hdual_le.2.2⟩
  refine ⟨α, hwd, hdual_eq, hval,
    le_antisymm (subadditiveDualOptVal_le_primalOptVal Set.Subset.rfl hI) ?_,
    fun _ hω ↦ hwd.exists_isGreatest_sliceLe hω⟩
  rw [← hval, subadditiveDualOptVal_def]; exact le_sSup (Set.mem_image_of_mem _ hdual_eq)

end OptimalGeneratorLinear

/-! ### 5. Proposition 3: Variable-reduced generator representation -/

section RestrictedGeneratorLinear

/-- Active integer variable indices `E_x = { j | αᵀ a^j > c_j ∨ a^j ≱ 0 }` (`main.tex:356`). -/
def linearActiveIntSet {m n₁ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (c : Fin n₁ → ℝ) (α : Fin m → ℝ) : Set (Fin n₁) :=
  { j | c j < dotProduct α (Aᵀ j) ∨ ¬ (0 ≤ Aᵀ j) }

lemma linearActiveIntSet_def {m n₁ : ℕ} (A : Matrix (Fin m) (Fin n₁) ℝ)
    (c : Fin n₁ → ℝ) (α : Fin m → ℝ) :
    linearActiveIntSet A c α = { j | c j < dotProduct α (Aᵀ j) ∨ ¬ (0 ≤ Aᵀ j) } := by rfl

@[simp, grind =] lemma mem_linearActiveIntSet_iff {m n₁ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {c : Fin n₁ → ℝ} {α : Fin m → ℝ} {j : Fin n₁} :
    j ∈ linearActiveIntSet A c α ↔ c j < dotProduct α (Aᵀ j) ∨ ¬ (0 ≤ Aᵀ j) := by rfl

/-- Active continuous variable indices `E_y = { j | αᵀ g^j > d_j ∨ g^j ≱ 0 }` (`main.tex:356`). -/
def linearActiveContSet {m n₂ : ℕ} (G : Matrix (Fin m) (Fin n₂) ℝ)
    (d : Fin n₂ → ℝ) (α : Fin m → ℝ) : Set (Fin n₂) :=
  { j | d j < dotProduct α (Gᵀ j) ∨ ¬ (0 ≤ Gᵀ j) }

lemma linearActiveContSet_def {m n₂ : ℕ} (G : Matrix (Fin m) (Fin n₂) ℝ)
    (d : Fin n₂ → ℝ) (α : Fin m → ℝ) :
    linearActiveContSet G d α = { j | d j < dotProduct α (Gᵀ j) ∨ ¬ (0 ≤ Gᵀ j) } := by rfl

@[simp, grind =] lemma mem_linearActiveContSet_iff {m n₂ : ℕ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {d : Fin n₂ → ℝ} {α : Fin m → ℝ} {j : Fin n₂} :
    j ∈ linearActiveContSet G d α ↔ d j < dotProduct α (Gᵀ j) ∨ ¬ (0 ≤ Gᵀ j) := by rfl

private lemma inactive_col_bounds {m n : ℕ} {H : Matrix (Fin m) (Fin n) ℝ} {r : Fin n → ℝ}
    {α : Fin m → ℝ} {E : Finset (Fin n)} {v : Fin n → ℝ} (hv : 0 ≤ v)
    (hE : ∀ j, j ∈ E ↔ r j < dotProduct α (Hᵀ j) ∨ ¬ (0 ≤ Hᵀ j))
    {j : Fin n} (hj : j ∈ Finset.univ \ E) :
    0 ≤ Hᵀ j ∧ (Hᵀ *ᵥ α - r) j * v j ≤ 0 := by
  have hnot := mt (hE j).mpr (Finset.mem_sdiff.mp hj).2
  rw [not_or, not_lt, not_not] at hnot
  refine ⟨hnot.2, mul_nonpos_of_nonpos_of_nonneg ?_ (hv j)⟩
  have hdot : (Hᵀ *ᵥ α) j = dotProduct α (Hᵀ j) := by simp [mulVec, dotProduct, mul_comm]
  simp only [Pi.sub_apply, hdot]; linarith [hnot.1]

private lemma restricted_le_of_mem_sliceLe {m n₁ n₂ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ} {α ω : Fin m → ℝ}
    {Ex : Finset (Fin n₁)} {Ey : Finset (Fin n₂)}
    (hEx : ∀ j, j ∈ Ex ↔ j ∈ linearActiveIntSet A c α)
    (hEy : ∀ j, j ∈ Ey ↔ j ∈ linearActiveContSet G d α)
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} (hp : p ∈ sliceLe A G (nonnegMixedIntMonoid n₁ n₂) ω) :
    (∑ j ∈ Ex, (p.1 j : ℝ) • (Aᵀ j)) + (∑ j ∈ Ey, p.2 j • (Gᵀ j)) ≤ ω ∧
      genInnerObj A G c d α p ≤ (∑ j ∈ Ex, ((Aᵀ *ᵥ α - c) j * (p.1 j : ℝ))) +
        (∑ j ∈ Ey, ((Gᵀ *ᵥ α - d) j * p.2 j)) := by
  rcases hp with ⟨⟨hx, hy⟩, hple⟩
  have hxR : 0 ≤ intVec p.1 := fun j ↦ by
    change (0 : ℝ) ≤ (p.1 j : ℝ); exact_mod_cast (hx j : 0 ≤ p.1 j)
  have hinactX : ∀ j ∈ Finset.univ \ Ex,
      0 ≤ Aᵀ j ∧ (Aᵀ *ᵥ α - c) j * intVec p.1 j ≤ 0 := fun j hj ↦
    inactive_col_bounds hxR (fun k ↦ (hEx k).trans mem_linearActiveIntSet_iff) hj
  have hinactY : ∀ j ∈ Finset.univ \ Ey,
      0 ≤ Gᵀ j ∧ (Gᵀ *ᵥ α - d) j * p.2 j ≤ 0 := fun j hj ↦
    inactive_col_bounds hy (fun k ↦ (hEy k).trans mem_linearActiveContSet_iff) hj
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hfull := hple i; rw [constraintMap_eq_sum_cols] at hfull
    have hsplitX := (Finset.sum_sdiff (Finset.subset_univ Ex)
      (f := fun j ↦ (p.1 j : ℝ) * (Aᵀ j) i)).symm
    have hsplitY := (Finset.sum_sdiff (Finset.subset_univ Ey)
      (f := fun j ↦ p.2 j * (Gᵀ j) i)).symm
    have hnnX : 0 ≤ ∑ j ∈ Finset.univ \ Ex, (p.1 j : ℝ) * (Aᵀ j) i :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (hxR j) ((hinactX j hj).1 i)
    have hnnY : 0 ≤ ∑ j ∈ Finset.univ \ Ey, p.2 j * (Gᵀ j) i :=
      Finset.sum_nonneg fun j hj ↦ mul_nonneg (hy j) ((hinactY j hj).1 i)
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hfull ⊢; linarith
  · rw [genInnerObj_def, dotProduct, dotProduct,
      ← Finset.sum_sdiff (Finset.subset_univ Ex), ← Finset.sum_sdiff (Finset.subset_univ Ey)]
    have hsx : ∑ j ∈ Finset.univ \ Ex, (Aᵀ *ᵥ α - c) j * (p.1 j : ℝ) ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ by simpa [intVec_apply] using (hinactX j hj).2
    have hsy : ∑ j ∈ Finset.univ \ Ey, (Gᵀ *ᵥ α - d) j * p.2 j ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ (hinactY j hj).2
    simp only [intVec_apply]; linarith

private lemma exists_sliceLe_of_restricted {m n₁ n₂ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ} {α ω : Fin m → ℝ}
    (Ex : Finset (Fin n₁)) (Ey : Finset (Fin n₂))
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} (hpM : p ∈ nonnegMixedIntMonoid n₁ n₂)
    (hple : (∑ j ∈ Ex, (p.1 j : ℝ) • (Aᵀ j)) + (∑ j ∈ Ey, p.2 j • (Gᵀ j)) ≤ ω) :
    ∃ p' ∈ sliceLe A G (nonnegMixedIntMonoid n₁ n₂) ω,
      genInnerObj A G c d α p' = (∑ j ∈ Ex, ((Aᵀ *ᵥ α - c) j * (p.1 j : ℝ))) +
        (∑ j ∈ Ey, ((Gᵀ *ᵥ α - d) j * p.2 j)) := by
  let p' : (Fin n₁ → ℤ) × (Fin n₂ → ℝ) :=
    (fun j ↦ if j ∈ Ex then p.1 j else 0, fun j ↦ if j ∈ Ey then p.2 j else 0)
  have hp'M : p' ∈ nonnegMixedIntMonoid n₁ n₂ :=
    ⟨fun j ↦ by dsimp [p']; split_ifs; exacts [hpM.1 j, le_rfl],
     fun j ↦ by dsimp [p']; split_ifs; exacts [hpM.2 j, le_rfl]⟩
  have hX : ∑ j : Fin n₁, (p'.1 j : ℝ) • (Aᵀ j) = ∑ j ∈ Ex, (p.1 j : ℝ) • (Aᵀ j) :=
    (Finset.sum_subset Ex.subset_univ fun j _ hj ↦ by simp [p', hj]).symm.trans
      (Finset.sum_congr rfl fun j hj ↦ by simp [p', hj])
  have hY : ∑ j : Fin n₂, p'.2 j • (Gᵀ j) = ∑ j ∈ Ey, p.2 j • (Gᵀ j) :=
    (Finset.sum_subset Ey.subset_univ fun j _ hj ↦ by simp [p', hj]).symm.trans
      (Finset.sum_congr rfl fun j hj ↦ by simp [p', hj])
  refine ⟨p', ⟨hp'M, by rwa [constraintMap_eq_sum_cols, hX, hY]⟩, ?_⟩
  rw [genInnerObj_def, dotProduct, dotProduct]
  congr 1
  · exact (Finset.sum_subset Ex.subset_univ fun j _ hj ↦ by simp [p', hj]).symm.trans
      (Finset.sum_congr rfl fun j hj ↦ by simp [p', hj])
  · exact (Finset.sum_subset Ey.subset_univ fun j _ hj ↦ by simp [p', hj]).symm.trans
      (Finset.sum_congr rfl fun j hj ↦ by simp [p', hj])

/-- Proposition 3 (`\label{prop:generatorLinear-withE}`, `main.tex:353-361`): restricting the inner
program of `F_α(ω)` to the active index sets `E_x` and `E_y` leaves `generatorFun` unchanged. -/
theorem linearGeneratorFun_eq_restricted {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (α ω : Fin m → ℝ)
    (Ex : Finset (Fin n₁)) (Ey : Finset (Fin n₂))
    (hEx : ∀ j, j ∈ Ex ↔ j ∈ linearActiveIntSet A c α)
    (hEy : ∀ j, j ∈ Ey ↔ j ∈ linearActiveContSet G d α) :
    generatorFun A G c d (nonnegMixedIntMonoid n₁ n₂) α ω =
      ((dotProduct α ω : ℝ) : EReal) -
        sSup ((fun p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ) ↦
          ((∑ j ∈ Ex, ((Aᵀ *ᵥ α - c) j * (p.1 j : ℝ)) +
            ∑ j ∈ Ey, ((Gᵀ *ᵥ α - d) j * p.2 j) : ℝ) : EReal)) ''
          { p ∈ nonnegMixedIntMonoid n₁ n₂ |
            (∑ j ∈ Ex, (p.1 j : ℝ) • (Aᵀ j)) + (∑ j ∈ Ey, p.2 j • (Gᵀ j)) ≤ ω }) := by
  rw [generatorFun_def]; simp only [← genInnerObj_def]; congr 1; apply le_antisymm
  · refine sSup_le fun _ ⟨p, hpS, h⟩ ↦ ?_
    obtain ⟨hcon, hobj⟩ := restricted_le_of_mem_sliceLe hEx hEy hpS
    exact h ▸ le_sSup_of_le ⟨p, ⟨hpS.1, hcon⟩, rfl⟩ (EReal.coe_le_coe_iff.mpr hobj)
  · refine sSup_le fun _ ⟨p, ⟨hpM, hple⟩, h⟩ ↦ ?_
    obtain ⟨p', hp'S, hp'obj⟩ := exists_sliceLe_of_restricted Ex Ey hpM hple
    exact h ▸ le_sSup ⟨p', hp'S, congrArg Real.toEReal hp'obj⟩

/-- Attainment form of Proposition 3 (`\label{prop:generatorLinear-withE}`, `main.tex:353-361`):
whenever `genInnerObj` attains an `IsGreatest` maximum on `sliceLe`, the restricted `(Ex, Ey)`
inner objective attains the exact same `IsGreatest` maximum on the restricted feasible set. -/
theorem linearGeneratorReal_restricted_isGreatest {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (α ω : Fin m → ℝ)
    (Ex : Finset (Fin n₁)) (Ey : Finset (Fin n₂))
    (hEx : ∀ j, j ∈ Ex ↔ j ∈ linearActiveIntSet A c α)
    (hEy : ∀ j, j ∈ Ey ↔ j ∈ linearActiveContSet G d α)
    {p_max : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)}
    (hmax : IsGreatest (genInnerObj A G c d α '' sliceLe A G (nonnegMixedIntMonoid n₁ n₂) ω)
      (genInnerObj A G c d α p_max)) :
    let S_E := { p ∈ nonnegMixedIntMonoid n₁ n₂ |
      (∑ j ∈ Ex, (p.1 j : ℝ) • (Aᵀ j)) + (∑ j ∈ Ey, p.2 j • (Gᵀ j)) ≤ ω }
    let obj_E (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) : ℝ :=
      (∑ j ∈ Ex, ((Aᵀ *ᵥ α - c) j * (p.1 j : ℝ))) + (∑ j ∈ Ey, ((Gᵀ *ᵥ α - d) j * p.2 j))
    ∃ q ∈ S_E, IsGreatest (obj_E '' S_E) (obj_E q) ∧ obj_E q = genInnerObj A G c d α p_max ∧
      generatorReal A G c d (nonnegMixedIntMonoid n₁ n₂) α ω = dotProduct α ω - obj_E q := by
  intro S_E obj_E; obtain ⟨⟨q, hqS, hq_eq⟩, hq_ge⟩ := hmax
  obtain ⟨hq_con, hq_le⟩ := restricted_le_of_mem_sliceLe hEx hEy hqS
  have hq_SE : q ∈ S_E := ⟨hqS.1, hq_con⟩
  have hall_le : ∀ p ∈ S_E, obj_E p ≤ genInnerObj A G c d α p_max := fun p ⟨hpM, hple⟩ ↦ by
    obtain ⟨p', hp'S, hp'obj⟩ := exists_sliceLe_of_restricted Ex Ey hpM hple
    exact hp'obj.symm.trans_le (hq_ge ⟨p', hp'S, rfl⟩)
  have hq_val : obj_E q = genInnerObj A G c d α p_max :=
    le_antisymm (hall_le q hq_SE) (hq_eq ▸ hq_le)
  have hsup_orig : sSup ((fun p ↦ ((genInnerObj A G c d α p : ℝ) : EReal)) ''
      sliceLe A G (nonnegMixedIntMonoid n₁ n₂) ω) =
      ((genInnerObj A G c d α p_max : ℝ) : EReal) :=
    le_antisymm (sSup_le fun _ ⟨p, hpS, h⟩ ↦ h ▸ EReal.coe_le_coe_iff.mpr (hq_ge ⟨p, hpS, rfl⟩))
      (hq_eq ▸ le_sSup (Set.mem_image_of_mem _ hqS))
  refine ⟨q, hq_SE, ⟨Set.mem_image_of_mem _ hq_SE, fun _ ⟨p, hpSE, h⟩ ↦
    h ▸ (hall_le p hpSE).trans_eq hq_val.symm⟩, hq_val, ?_⟩
  rw [generatorReal_def, generatorFun_def]; simp only [← genInnerObj_def]
  rw [hsup_orig, ← hq_val, ← EReal.coe_sub, EReal.toReal_coe]

end RestrictedGeneratorLinear

end Papers.arxiv_2410_21467
