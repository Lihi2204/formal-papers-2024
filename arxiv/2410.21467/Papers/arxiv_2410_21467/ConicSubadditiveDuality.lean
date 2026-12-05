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

/-!
# Strong Subadditive Duality and Split-Cone Equivalence for Conic Mixed-Integer Programs

Formalization of Sections 3.1–3.2 of `main.tex` (`arXiv:2410.21467`):
- **Section 3.1 (lines 737–863)**: continuous conic relaxation (`contRelaxFeasible`,
  `contRelaxOptVal`, `IsContConicDualFeasible`, `isContConicDualFeasible_iff_exists_slack`),
  inequality-form reduction (`IneqSpace`, `toIneqSpace`, `ineqCone`, `ineqColA`, `ineqColG`,
  `ineqForm_weak_duality`, `strongDual_of_ineqForm_attainment`), Proposition 6
  (`conic_subadditive_strong_duality`), Corollary 1
  (`optimal_of_dual_eq_primal`, `complSlack_iff_of_strongDuality`, `conic_complSlack_iff`), and
  non-vacuity witness `conic_strong_duality_and_complSlack_example`.
- **Section 3.2 (lines 885–970)**: Theorem 3 (`subadditive_map_smul_le_mul_upperDirDeriv`,
  `subadditive_map_smul_le_mul_toReal_upperDirDeriv`), Lemma 3
  (`forall_mem_posCone_le_iff_upperDirDeriv_le`, `forall_mem_cone_le_iff_upperDirDeriv_le`), and
  Proposition 7 (`intConeMonoid`, `contConeMonoid`,
  `prodConicMonoid`, `IsProductSubadditiveDualFeasible`, `productSubadditiveDualOptVal`,
  `isIntegralGeneratingSet_prod_union`,
  `isSubadditiveDualFeasible_iff_isProductSubadditiveDualFeasible`,
  `isSubadditiveDualFeasible_univ_iff_isProductSubadditiveDualFeasible`,
  `productSubadditiveDualOptVal_eq_subadditiveDualOptVal`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_21467

open Filter Matrix
open scoped Topology

/-! ### 1. Section 3.1: Strong subadditive duality and complementary slackness -/

section StrongDualityAndComplSlack

variable {m n₁ n₂ : ℕ}

private lemma inner_joinEucl_eq {k₁ k₂ : ℕ} (x₁ x₂ : Fin k₁ → ℝ) (y₁ y₂ : Fin k₂ → ℝ) :
    inner ℝ (joinEucl x₁ y₁) (joinEucl x₂ y₂) = dotProduct x₁ x₂ + dotProduct y₁ y₂ := by
  rw [joinEucl_def, joinEucl_def, inner_toEucl_eq_dotProduct, dotProduct, dotProduct, dotProduct,
    Fin.sum_univ_add]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]

/-- Feasible set `{(x, y) ∈ ℝ^{n₁} × ℝ^{n₂} : (x, y) ∈ K, A x + G y = b}` of the continuous conic
relaxation of `\eqref{eq:genX_MIP}` over `conicMixedIntMonoid K`. -/
def contRelaxFeasible (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))) :
    Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  { z | joinEucl z.1 z.2 ∈ K ∧ A *ᵥ z.1 + G *ᵥ z.2 = b }
lemma contRelaxFeasible_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))) :
    contRelaxFeasible A G b K = { z | joinEucl z.1 z.2 ∈ K ∧ A *ᵥ z.1 + G *ᵥ z.2 = b } := by rfl
@[simp, grind =] lemma mem_contRelaxFeasible_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {b : Fin m → ℝ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))} {z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    z ∈ contRelaxFeasible A G b K ↔ joinEucl z.1 z.2 ∈ K ∧ A *ᵥ z.1 + G *ᵥ z.2 = b := by rfl

/-- Optimal value `\inf { cᵀ x + dᵀ y : A x + G y = b, (x, y) ∈ K }` of the continuous conic
relaxation in `EReal`. -/
noncomputable def contRelaxOptVal (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))) : EReal :=
  sInf ((fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
    ((dotProduct c z.1 + dotProduct d z.2 : ℝ) : EReal)) '' contRelaxFeasible A G b K)
lemma contRelaxOptVal_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))) :
    contRelaxOptVal A G b c d K = sInf ((fun z : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) ↦
      ((dotProduct c z.1 + dotProduct d z.2 : ℝ) : EReal)) '' contRelaxFeasible A G b K) := by rfl

/-- Conic dual feasibility of `α ∈ ℝ^m` for the continuous relaxation
`\inf { cᵀ x + dᵀ y : A x + G y = b, (x, y) ∈ K }`: `(c - Aᵀ α, d - Gᵀ α) ∈ K_*`
(`main.tex:748`). -/
def IsContConicDualFeasible (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂))))
    (α : Fin m → ℝ) : Prop :=
  joinEucl (c - Aᵀ *ᵥ α) (d - Gᵀ *ᵥ α) ∈
    ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))
lemma isContConicDualFeasible_def (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂))))
    (α : Fin m → ℝ) :
    IsContConicDualFeasible A G c d K α = (joinEucl (c - Aᵀ *ᵥ α) (d - Gᵀ *ᵥ α) ∈
      ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin (n₁ + n₂))))) := by rfl
@[simp, grind =] lemma isContConicDualFeasible_iff {A : Matrix (Fin m) (Fin n₁) ℝ}
    {G : Matrix (Fin m) (Fin n₂) ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
    {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))} {α : Fin m → ℝ} :
    IsContConicDualFeasible A G c d K α ↔ joinEucl (c - Aᵀ *ᵥ α) (d - Gᵀ *ᵥ α) ∈
      ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))) := by rfl

/-- Equivalence of `IsContConicDualFeasible` with the conic dual slack system `Aᵀ α + s₁ = c`,
`Gᵀ α + s₂ = d`, `(s₁, s₂) ∈ K_*` of `\inf { cᵀ x + dᵀ y : A x + G y = b, (x, y) ∈ K }`. -/
theorem isContConicDualFeasible_iff_exists_slack (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))) (α : Fin m → ℝ) :
    IsContConicDualFeasible A G c d K α ↔ ∃ (s₁ : Fin n₁ → ℝ) (s₂ : Fin n₂ → ℝ),
      joinEucl s₁ s₂ ∈ ProperCone.innerDual (K : Set (EuclideanSpace ℝ (Fin (n₁ + n₂)))) ∧
        Aᵀ *ᵥ α + s₁ = c ∧ Gᵀ *ᵥ α + s₂ = d := by
  rw [isContConicDualFeasible_iff]
  refine ⟨fun h ↦ ⟨c - Aᵀ *ᵥ α, d - Gᵀ *ᵥ α, h, add_sub_cancel _ _, add_sub_cancel _ _⟩, ?_⟩
  rintro ⟨s₁, s₂, hs, hc, hd⟩; rwa [← eq_sub_of_add_eq' hc, ← eq_sub_of_add_eq' hd]

/-- Inner Euclidean product `ℝ^m × ℝ^{n₁ + n₂}` for `\eqref{eq:generic-equivalent}`. -/
abbrev IneqInnerSpace (m n₁ n₂ : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n₁ + n₂)))
/-- Ambient `L²` space `ℝ^m × ℝ^m × ℝ^{n₁ + n₂}` of `\eqref{eq:generic-equivalent}`. -/
abbrev IneqSpace (m n₁ n₂ : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin m) × IneqInnerSpace m n₁ n₂)
/-- Canonical `L²` embedding `(u, v, z) ↦ (u, (v, z))` into `IneqSpace m n₁ n₂`. -/
noncomputable def toIneqSpace (u v : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n₁ + n₂))) : IneqSpace m n₁ n₂ :=
  WithLp.toLp 2 (toEucl u, WithLp.toLp 2 (toEucl v, z))
lemma toIneqSpace_def (u v : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    toIneqSpace u v z = WithLp.toLp 2 (toEucl u, WithLp.toLp 2 (toEucl v, z)) := by rfl
/-- Regular product cone `ℝ^m_+ × ℝ^m_+ × K` of `\eqref{eq:generic-equivalent}` (`main.tex:753`). -/
noncomputable def ineqCone (m : ℕ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))) :
    ProperCone ℝ (IneqSpace m n₁ n₂) :=
  (ProperCone.nonnegOrthant (Fin m)).prodLp ((ProperCone.nonnegOrthant (Fin m)).prodLp K)
lemma ineqCone_def (m : ℕ) (K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))) :
    ineqCone m K =
      (ProperCone.nonnegOrthant (Fin m)).prodLp ((ProperCone.nonnegOrthant (Fin m)).prodLp K) := by
  rfl
/-- Integer column `(Aᵀ i, -Aᵀ i, e_i)` in `\eqref{eq:generic-equivalent}` (`main.tex:753`). -/
noncomputable def ineqColA (A : Matrix (Fin m) (Fin n₁) ℝ) (n₂ : ℕ) (i : Fin n₁) :
    IneqSpace m n₁ n₂ :=
  toIneqSpace (Aᵀ i) (-Aᵀ i) (toEucl (Pi.single (Fin.castAdd n₂ i) 1))
lemma ineqColA_def (A : Matrix (Fin m) (Fin n₁) ℝ) (n₂ : ℕ) (i : Fin n₁) :
    ineqColA A n₂ i = toIneqSpace (Aᵀ i) (-Aᵀ i) (toEucl (Pi.single (Fin.castAdd n₂ i) 1)) := by
  rfl
/-- Continuous column `(Gᵀ j, -Gᵀ j, e_{n₁ + j})` in `\eqref{eq:generic-equivalent}`. -/
noncomputable def ineqColG (G : Matrix (Fin m) (Fin n₂) ℝ) (n₁ : ℕ) (j : Fin n₂) :
    IneqSpace m n₁ n₂ :=
  toIneqSpace (Gᵀ j) (-Gᵀ j) (toEucl (Pi.single (Fin.natAdd n₁ j) 1))
lemma ineqColG_def (G : Matrix (Fin m) (Fin n₂) ℝ) (n₁ : ℕ) (j : Fin n₂) :
    ineqColG G n₁ j = toIneqSpace (Gᵀ j) (-Gᵀ j) (toEucl (Pi.single (Fin.natAdd n₁ j) 1)) := by
  rfl
private lemma toIneqSpace_add (u₁ u₂ v₁ v₂ : Fin m → ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    toIneqSpace (u₁ + u₂) (v₁ + v₂) (z₁ + z₂) =
      toIneqSpace u₁ v₁ z₁ + toIneqSpace u₂ v₂ z₂ := rfl
private lemma toIneqSpace_neg (u v : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    toIneqSpace (-u) (-v) (-z) = -toIneqSpace u v z := rfl
private lemma toIneqSpace_smul (r : ℝ) (u v : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    toIneqSpace (r • u) (r • v) (r • z) = r • toIneqSpace u v z := rfl
private lemma toIneqSpace_sum {ι : Type*} (s : Finset ι) (u v : ι → Fin m → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    ∑ k ∈ s, toIneqSpace (u k) (v k) (z k) =
      toIneqSpace (∑ k ∈ s, u k) (∑ k ∈ s, v k) (∑ k ∈ s, z k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, ← toIneqSpace_add]; simp [Finset.sum_insert ha]
private lemma joinEucl_eq_sum_single (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    joinEucl x y = (∑ i : Fin n₁, x i • toEucl (Pi.single (Fin.castAdd n₂ i) 1)) +
      (∑ j : Fin n₂, y j • toEucl (Pi.single (Fin.natAdd n₁ j) 1)) := by
  ext k; simp only [joinEucl_def, toEucl_ofLp, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [Fin.append_left, Pi.single_apply, Fin.castAdd_inj]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      exfalso; have := congrArg Fin.val h; simp at this; omega
  · simp [Fin.append_right, Pi.single_apply, Fin.natAdd_inj]
    exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right_iff.mpr fun h ↦ by
      exfalso; have := congrArg Fin.val h; simp at this; omega
private lemma ineqCone_linear_combo (A : Matrix (Fin m) (Fin n₁) ℝ)
    (G : Matrix (Fin m) (Fin n₂) ℝ) (ω : Fin m → ℝ) (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    (∑ i : Fin n₁, (p.1 i : ℝ) • ineqColA A n₂ i +
      ∑ j : Fin n₂, p.2 j • ineqColG G n₁ j) - toIneqSpace ω (-ω) 0 =
    toIneqSpace (constraintMap A G p - ω) (ω - constraintMap A G p)
      (joinEucl (intVec p.1) p.2) := by
  simp only [ineqColA, ineqColG, ← toIneqSpace_smul, toIneqSpace_sum, ← toIneqSpace_add,
    ← toIneqSpace_neg, sub_eq_add_neg]
  congr 1
  · ext k; simp [constraintMap_def, mulVec, dotProduct, mul_comm]
  · ext k; simp [constraintMap_def, mulVec, dotProduct, mul_comm, add_comm]
  · simpa using (joinEucl_eq_sum_single (intVec p.1) p.2).symm
private lemma conicMIPObj_eq_primalObj (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :
    ProperCone.conicMIPObj c d p = primalObj c d p := by
  rw [ProperCone.conicMIPObj_def, primalObj_def]; rfl
private lemma inner_toIneqSpace (u₁ u₂ v₁ v₂ : Fin m → ℝ)
    (z₁ z₂ : EuclideanSpace ℝ (Fin (n₁ + n₂))) :
    inner ℝ (toIneqSpace u₁ v₁ z₁) (toIneqSpace u₂ v₂ z₂) =
      dotProduct u₁ u₂ + dotProduct v₁ v₂ + inner ℝ z₁ z₂ := by
  change inner ℝ (toEucl u₁) (toEucl u₂) + (inner ℝ (toEucl v₁) (toEucl v₂) + inner ℝ z₁ z₂) = _
  rw [inner_toEucl_eq_dotProduct, inner_toEucl_eq_dotProduct, add_assoc]

section Section31Theorems
variable {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
variable {b : Fin m → ℝ} {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
variable {K : ProperCone ℝ (EuclideanSpace ℝ (Fin (n₁ + n₂)))}

/-- Weak conic duality between `IsContConicDualFeasible` and `contRelaxFeasible`, together with
`contRelaxOptVal ≤ primalOptVal`. -/
theorem IsContConicDualFeasible.le_contRelaxOptVal_and_primalOptVal {α : Fin m → ℝ}
    (hα : IsContConicDualFeasible A G c d K α) :
    ((dotProduct b α : ℝ) : EReal) ≤ contRelaxOptVal A G b c d K ∧
      contRelaxOptVal A G b c d K ≤ primalOptVal A G b c d (conicMixedIntMonoid K) := by
  rw [isContConicDualFeasible_iff] at hα; refine ⟨?_, ?_⟩
  · rw [contRelaxOptVal_def]; refine le_sInf ?_; rintro _ ⟨z, hz, rfl⟩
    rw [mem_contRelaxFeasible_iff] at hz
    have hnn := ProperCone.mem_innerDual.mp hα hz.1
    rw [inner_joinEucl_eq, dotProduct_comm z.1, dotProduct_comm z.2,
      sub_dotProduct, sub_dotProduct] at hnn
    have hb : dotProduct b α = dotProduct (Aᵀ *ᵥ α) z.1 + dotProduct (Gᵀ *ᵥ α) z.2 := by
      rw [← hz.2, add_dotProduct, dotProduct_comm (A *ᵥ z.1) α, dotProduct_comm (G *ᵥ z.2) α,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [EReal.coe_le_coe_iff]; linarith
  · rw [contRelaxOptVal_def, primalOptVal_def]; refine le_sInf ?_; rintro _ ⟨p, hp, rfl⟩
    rw [mem_primalFeasible_iff, mem_conicMixedIntMonoid_iff] at hp
    exact sInf_le (Set.mem_image_of_mem _ (show embedPoint p ∈ contRelaxFeasible A G b K from hp))

/-- Weak duality for the inequality-form subadditive dual:
every `p ∈ conicMixedIntMonoid K` satisfies `H (A x + G y, -(A x + G y), 0) ≤ cᵀ x + dᵀ y`. -/
theorem ineqForm_weak_duality {H : IneqSpace m n₁ n₂ → ℝ}
    (hH : (ineqCone m K).IsConicMIPSubadditiveDualFeasible (ineqColA A n₂) (ineqColG G n₁) c d H)
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} (hp : p ∈ conicMixedIntMonoid K) :
    H (toIneqSpace (constraintMap A G p) (-constraintMap A G p) 0) ≤ primalObj c d p := by
  let h_rhs : IneqSpace m n₁ n₂ := toIneqSpace (constraintMap A G p) (-constraintMap A G p) 0
  have hfeas_p : p ∈ (ineqCone m K).conicMIPFeasible (ineqColA A n₂) (ineqColG G n₁) h_rhs := by
    rw [ProperCone.mem_conicMIPFeasible_iff]
    dsimp only [h_rhs]; rw [ineqCone_linear_combo]; dsimp only [ineqCone, toIneqSpace]
    rw [ProperCone.mem_prodLp_iff, ProperCone.mem_prodLp_iff,
      ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_nonnegOrthant_iff]
    exact ⟨fun _ ↦ by simp, fun _ ↦ by simp, mem_conicMixedIntMonoid_iff.mp hp⟩
  have hle := ProperCone.conicMIPSubadditiveDual_weak_duality hfeas_p hH
  rwa [conicMIPObj_eq_primalObj] at hle

/-- Proposition 6 reduction step (`main.tex:776-784`): if `H` is
feasible for `\eqref{eq:generic-equivalent-sad}` and attains `H (b, -b, 0) = z*`, then
`f ω := H (ω, -ω, 0)` is dual feasible on `I ⊆ conicMixedIntMonoid K` and attains `z*`. -/
theorem strongDual_of_ineqForm_attainment {H : IneqSpace m n₁ n₂ → ℝ}
    (hH : (ineqCone m K).IsConicMIPSubadditiveDualFeasible (ineqColA A n₂) (ineqColG G n₁) c d H)
    (hatt : ((H (toIneqSpace b (-b) 0) : ℝ) : EReal) =
      primalOptVal A G b c d (conicMixedIntMonoid K))
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    (hI : I ⊆ (conicMixedIntMonoid K : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)))) :
    IsSubadditiveDualFeasible A G c d I Set.univ (fun ω ↦ H (toIneqSpace ω (-ω) 0)) ∧
      ((H (toIneqSpace b (-b) 0) : ℝ) : EReal) =
        primalOptVal A G b c d (conicMixedIntMonoid K) := by
  have hH_props := ProperCone.isConicMIPSubadditiveDualFeasible_iff.mp hH
  refine ⟨⟨?_, ?_, fun p hp ↦ ineqForm_weak_duality hH (hI hp)⟩, hatt⟩
  · rw [isSubadditiveOn_univ_iff]; intro ω₁ ω₂
    have heq : toIneqSpace (n₁ := n₁) (n₂ := n₂) (ω₁ + ω₂) (-(ω₁ + ω₂)) 0 =
        toIneqSpace (n₁ := n₁) (n₂ := n₂) ω₁ (-ω₁) 0 +
          toIneqSpace (n₁ := n₁) (n₂ := n₂) ω₂ (-ω₂) 0 := by
      rw [← toIneqSpace_add]; congr 1 <;> simp [add_comm]
    dsimp only; rw [heq]; exact hH_props.1 _ _
  · dsimp only; rw [neg_zero]; exact hH_props.2.1

/-- **Proposition 6 (`\label{prop:strongDual}`, `main.tex:747-785`)**: for a feasible conic
mixed-integer program over a regular cone `K ⊆ ℝ^{n₁ + n₂}` whose continuous relaxation has a
feasible conic dual solution, there exists a subadditive dual feasible function `f : ℝ^m → ℝ`
attaining `f(b) = ρ* = z*`. -/
theorem conic_subadditive_strong_duality (_hK : K.IsRegular)
    (hfeas : (primalFeasible A G b (conicMixedIntMonoid K)).Nonempty)
    (hcont_dual : ∃ α : Fin m → ℝ, IsContConicDualFeasible A G c d K α)
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    (hI : IsIntegralGeneratingSet (conicMixedIntMonoid K) I) :
    ∃ f : (Fin m → ℝ) → ℝ,
      IsSubadditiveDualFeasible A G c d I Set.univ f ∧
      (f b : EReal) = subadditiveDualOptVal A G b c d I Set.univ ∧
      subadditiveDualOptVal A G b c d I Set.univ =
        primalOptVal A G b c d (conicMixedIntMonoid K) := by
  let e_lin := (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × IneqInnerSpace m n₁ n₂)).trans
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ _)
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin (n₁ + n₂)))))
  have hFD : FiniteDimensional ℝ (IneqSpace m n₁ n₂) :=
    FiniteDimensional.of_injective e_lin.toLinearMap e_lin.injective
  have hComp : CompleteSpace (IneqSpace m n₁ n₂) :=
    FiniteDimensional.completeSpace ℝ (IneqSpace m n₁ n₂)
  set C := ineqCone m K
  let h_rhs : IneqSpace m n₁ n₂ := toIneqSpace b (-b) 0
  have hfeas_eq : C.conicMIPFeasible (ineqColA A n₂) (ineqColG G n₁) h_rhs =
      primalFeasible A G b (conicMixedIntMonoid K) := by
    ext p
    rw [ProperCone.mem_conicMIPFeasible_iff, mem_primalFeasible_iff, mem_conicMixedIntMonoid_iff]
    dsimp only [h_rhs]; rw [ineqCone_linear_combo]; dsimp only [C, ineqCone, toIneqSpace]
    rw [ProperCone.mem_prodLp_iff, ProperCone.mem_prodLp_iff, ProperCone.mem_nonnegOrthant_iff,
      ProperCone.mem_nonnegOrthant_iff]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, toEucl_ofLp, Pi.sub_apply, sub_nonneg]
    exact ⟨fun ⟨hge, hle, hKmem⟩ ↦ ⟨hKmem, funext fun k ↦ le_antisymm (hle k) (hge k)⟩,
      fun ⟨hKmem, heq⟩ ↦ ⟨fun k ↦ by rw [heq], fun k ↦ by rw [heq], hKmem⟩⟩
  have hopt_eq : C.conicMIPOptVal (ineqColA A n₂) (ineqColG G n₁) h_rhs c d =
      primalOptVal A G b c d (conicMixedIntMonoid K) := by
    rw [ProperCone.conicMIPOptVal_def, primalOptVal_def, hfeas_eq]
    congr 1; ext v; simp only [Set.mem_image, conicMIPObj_eq_primalObj]
  have hdual_ineq : C.HasContConicDualFeasible (ineqColA A n₂) (ineqColG G n₁) c d := by
    obtain ⟨α, hα⟩ := hcont_dual; rw [isContConicDualFeasible_iff] at hα
    let α_pos : Fin m → ℝ := fun k ↦ max (α k) 0
    let α_neg : Fin m → ℝ := fun k ↦ max (-α k) 0
    have hα_sub : α_pos - α_neg = α := by
      ext k; simp only [Pi.sub_apply, α_pos, α_neg]
      rcases le_total 0 (α k) with hk | hk
      · rw [max_eq_left hk, max_eq_right (neg_nonpos.mpr hk), sub_zero]
      · rw [max_eq_right hk, max_eq_left (neg_nonneg.mpr hk), zero_sub, neg_neg]
    let s := joinEucl (c - Aᵀ *ᵥ α) (d - Gᵀ *ᵥ α)
    rw [ProperCone.hasContConicDualFeasible_iff]
    refine ⟨toIneqSpace α_pos α_neg s, ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [C, ineqCone, toIneqSpace]
      rw [ProperCone.innerDual_prodLp, ProperCone.innerDual_prodLp,
        (ProperCone.isSelfDual_nonnegOrthant (Fin m)).innerDual_eq,
        ProperCone.mem_prodLp_iff, ProperCone.mem_prodLp_iff,
        ProperCone.mem_nonnegOrthant_iff, ProperCone.mem_nonnegOrthant_iff]
      exact ⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, hα⟩
    · dsimp only [ineqColA]
      rw [inner_toIneqSpace, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, hα_sub]
      have hs_i : inner ℝ s (toEucl (Pi.single (Fin.castAdd n₂ i) 1)) = c i - (Aᵀ *ᵥ α) i := by
        dsimp only [s]; rw [joinEucl_def, inner_toEucl_eq_dotProduct, dotProduct_single, mul_one,
          Fin.append_left, Pi.sub_apply]
      have hA_i : dotProduct α (Aᵀ i) = (Aᵀ *ᵥ α) i := by simp [mulVec, dotProduct, mul_comm]
      linarith
    · dsimp only [ineqColG]
      rw [inner_toIneqSpace, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, hα_sub]
      have hs_j : inner ℝ s (toEucl (Pi.single (Fin.natAdd n₁ j) 1)) = d j - (Gᵀ *ᵥ α) j := by
        dsimp only [s]; rw [joinEucl_def, inner_toEucl_eq_dotProduct, dotProduct_single, mul_one,
          Fin.append_right, Pi.sub_apply]
      have hG_j : dotProduct α (Gᵀ j) = (Gᵀ *ᵥ α) j := by simp [mulVec, dotProduct, mul_comm]
      linarith
  obtain ⟨H, hH, hatt⟩ :=
    @ProperCone.exists_optimal_conicMIPSubadditiveDual (IneqSpace m n₁ n₂) _ _ hComp _ _ _ _
      C (ineqColA A n₂) (ineqColG G n₁) h_rhs c d (hfeas_eq.symm ▸ hfeas) hdual_ineq
  rw [hopt_eq] at hatt
  obtain ⟨hf_feas, hf_att⟩ := strongDual_of_ineqForm_attainment hH hatt hI.1
  have hle_opt := subadditiveDualOptVal_le_primalOptVal (A := A) (G := G) (b := b) (c := c) (d := d)
    (D := Set.univ) (Set.subset_univ _) hI
  have hge_opt : primalOptVal A G b c d (conicMixedIntMonoid K) ≤
      subadditiveDualOptVal A G b c d I Set.univ := by
    rw [← hf_att, subadditiveDualOptVal_def]
    exact le_sSup ⟨fun ω ↦ H (toIneqSpace ω (-ω) 0), hf_feas, rfl⟩
  have hgap := le_antisymm hle_opt hge_opt
  exact ⟨fun ω ↦ H (toIneqSpace ω (-ω) 0), hf_feas, hf_att.trans hgap.symm, hgap⟩

/-- Sufficiency direction of complementary slackness. -/
theorem optimal_of_dual_eq_primal {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {D : Set (Fin m → ℝ)}
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hΩ : OmegaEq A G M ⊆ D) (hI : IsIntegralGeneratingSet M I)
    (hp : p ∈ primalFeasible A G b M) (hf : IsSubadditiveDualFeasible A G c d I D f)
    (heq : f (constraintMap A G p) = primalObj c d p) :
    (primalObj c d p : EReal) = primalOptVal A G b c d M ∧
      (f b : EReal) = subadditiveDualOptVal A G b c d I D := by
  have hfb : f b = primalObj c d p := by rwa [(mem_primalFeasible_iff.mp hp).2] at heq
  have hweak_val := subadditiveDualOptVal_le_primalOptVal
    (A := A) (G := G) (b := b) (c := c) (d := d) hΩ hI
  have hf_le : (f b : EReal) ≤ subadditiveDualOptVal A G b c d I D := by
    rw [subadditiveDualOptVal_def]; exact le_sSup ⟨f, hf, rfl⟩
  have hp_ge : primalOptVal A G b c d M ≤ (primalObj c d p : EReal) := by
    rw [primalOptVal_def]; exact sInf_le (Set.mem_image_of_mem _ hp)
  have hcoe : (f b : EReal) = (primalObj c d p : EReal) := congrArg Real.toEReal hfb
  exact ⟨le_antisymm (hcoe.symm.trans_le (hf_le.trans hweak_val)) hp_ge,
    le_antisymm hf_le (hweak_val.trans (hp_ge.trans_eq hcoe.symm))⟩

/-- Complementary slackness under strong subadditive duality. -/
theorem complSlack_iff_of_strongDuality {M : AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {D : Set (Fin m → ℝ)}
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} {f : (Fin m → ℝ) → ℝ}
    (hΩ : OmegaEq A G M ⊆ D) (hI : IsIntegralGeneratingSet M I)
    (hsd : subadditiveDualOptVal A G b c d I D = primalOptVal A G b c d M)
    (hp : p ∈ primalFeasible A G b M) (hf : IsSubadditiveDualFeasible A G c d I D f) :
    ((primalObj c d p : EReal) = primalOptVal A G b c d M ∧
      (f b : EReal) = subadditiveDualOptVal A G b c d I D) ↔
      f (constraintMap A G p) = primalObj c d p := by
  refine ⟨fun ⟨hp_opt, hf_opt⟩ ↦ ?_, fun heq ↦ optimal_of_dual_eq_primal hΩ hI hp hf heq⟩
  rw [(mem_primalFeasible_iff.mp hp).2]
  exact EReal.coe_eq_coe_iff.mp (hf_opt.trans (hsd.trans hp_opt.symm))

/-- **Corollary 1 (`\label{cor:complSlack}`, `main.tex:852-854`)**: for a conic MIP over a regular
cone `K` whose continuous relaxation is conic dual feasible, feasible solutions `p` and `f` are
both optimal if and only if `f (A x + G y) = cᵀ x + dᵀ y`. -/
theorem conic_complSlack_iff (hK : K.IsRegular)
    (hcont_dual : ∃ α : Fin m → ℝ, IsContConicDualFeasible A G c d K α)
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))}
    (hI : IsIntegralGeneratingSet (conicMixedIntMonoid K) I)
    {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} (hp : p ∈ primalFeasible A G b (conicMixedIntMonoid K))
    {f : (Fin m → ℝ) → ℝ} (hf : IsSubadditiveDualFeasible A G c d I Set.univ f) :
    ((primalObj c d p : EReal) = primalOptVal A G b c d (conicMixedIntMonoid K) ∧
      (f b : EReal) = subadditiveDualOptVal A G b c d I Set.univ) ↔
      f (constraintMap A G p) = primalObj c d p := by
  obtain ⟨_, _, _, hsd⟩ := conic_subadditive_strong_duality hK ⟨p, hp⟩ hcont_dual hI
  exact complSlack_iff_of_strongDuality (Set.subset_univ _) hI hsd hp hf

end Section31Theorems

/-- Concrete intended-domain joint non-vacuity check for `conic_subadditive_strong_duality` and
`conic_complSlack_iff` with `m = 1, n₁ = 1, n₂ = 1` (`\min \{ x₀ + y₀ : 2 x₀ + y₀ = 3, (x₀, y₀) ∈
ℤ_+ × ℝ_+ \}`), exhibiting strict integrality gap `3/2 < 2 = z*`, strong subadditive dual
attainment at `2`, complementary slackness at `(1, 1)`, and failure at `(0, 3)`. -/
theorem conic_strong_duality_and_complSlack_example :
    let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
    let G : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let b : Fin 1 → ℝ := ![3]
    let c : Fin 1 → ℝ := ![1]
    let d : Fin 1 → ℝ := ![1]
    let K := ProperCone.nonnegOrthant (Fin (1 + 1))
    let M := conicMixedIntMonoid K
    let p_opt : (Fin 1 → ℤ) × (Fin 1 → ℝ) := (![1], ![1])
    let p_sub : (Fin 1 → ℤ) × (Fin 1 → ℝ) := (![0], ![3])
    K.IsRegular ∧ IsContConicDualFeasible A G c d K ![1 / 2] ∧
      contRelaxOptVal A G b c d K = ((3 / 2 : ℝ) : EReal) ∧
      primalOptVal A G b c d M = (2 : EReal) ∧
      ∃ f : (Fin 1 → ℝ) → ℝ,
        IsSubadditiveDualFeasible A G c d (M : Set _) Set.univ f ∧
        (f b : EReal) = (2 : EReal) ∧
        subadditiveDualOptVal A G b c d (M : Set _) Set.univ = (2 : EReal) ∧
        f (constraintMap A G p_opt) = primalObj c d p_opt ∧
        f (constraintMap A G p_sub) ≠ primalObj c d p_sub := by
  intro A G b c d K M p_opt p_sub
  have hK : K.IsRegular := ProperCone.isRegular_nonnegOrthant (Fin (1 + 1))
  have hmemK : ∀ (u v : Fin 1 → ℝ), 0 ≤ u 0 → 0 ≤ v 0 → joinEucl u v ∈ K := by
    intro u v hu hv; rw [ProperCone.mem_nonnegOrthant_iff]; intro k; fin_cases k
    · change (0 : ℝ) ≤ Fin.append u v (Fin.castAdd 1 0); rwa [Fin.append_left]
    · change (0 : ℝ) ≤ Fin.append u v (Fin.natAdd 1 0); rwa [Fin.append_right]
  have hcont : IsContConicDualFeasible A G c d K ![1 / 2] := by
    rw [isContConicDualFeasible_iff,
      (ProperCone.isSelfDual_nonnegOrthant (Fin (1 + 1))).innerDual_eq]
    refine hmemK _ _ ?_ ?_
    · simp [A, c]
    · simp [G, d]; norm_num
  have hp_opt : p_opt ∈ primalFeasible A G b M :=
    ⟨hmemK _ _ (by simp [p_opt]) (by simp [p_opt]),
      by ext i; fin_cases i; simp [constraintMap_def, A, G, b, p_opt, dotProduct]; norm_num⟩
  have hp_sub : p_sub ∈ primalFeasible A G b M :=
    ⟨hmemK _ _ (by simp [p_sub]) (by simp [p_sub]),
      by ext i; fin_cases i; simp [constraintMap_def, A, G, b, p_sub, dotProduct]⟩
  have hcont_val : contRelaxOptVal A G b c d K = ((3 / 2 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [contRelaxOptVal_def]
      have hz₀ : (![3 / 2], ![0]) ∈ contRelaxFeasible A G b K :=
        ⟨hmemK _ _ (by simp; norm_num) (by simp), by ext i; fin_cases i; simp [A, G, b]⟩
      exact (sInf_le (Set.mem_image_of_mem _ hz₀)).trans_eq (by simp [c, d, dotProduct])
    · have hle := (hcont.le_contRelaxOptVal_and_primalOptVal (b := b)).1
      rwa [show dotProduct b ![1 / 2] = 3 / 2 by simp [b, dotProduct]; ring] at hle
  have hprimal_val : primalOptVal A G b c d M = (2 : EReal) := by
    rw [primalOptVal_def]; refine le_antisymm ?_ ?_
    · refine (sInf_le (Set.mem_image_of_mem _ hp_opt)).trans_eq ?_
      rw [show primalObj c d p_opt = 2 by simp [primalObj_def, c, d, p_opt, dotProduct]; ring]
      norm_cast
    · refine le_sInf ?_; rintro _ ⟨p, ⟨hpM, hpb⟩, rfl⟩
      rw [mem_conicMixedIntMonoid_iff, ProperCone.mem_nonnegOrthant_iff] at hpM
      have hy0 : 0 ≤ p.2 0 := by
        have h := hpM (Fin.natAdd 1 0)
        change (0 : ℝ) ≤ Fin.append (intVec p.1) p.2 (Fin.natAdd 1 0) at h
        rwa [Fin.append_right] at h
      have heq0 : 2 * (p.1 0 : ℝ) + p.2 0 = 3 := by
        simpa [constraintMap_def, A, G, b, dotProduct] using congrFun hpb 0
      have hx_int : 2 * p.1 0 ≤ 3 := by exact_mod_cast (by linarith : (2 * p.1 0 : ℝ) ≤ 3)
      have hx_le : (p.1 0 : ℝ) ≤ 1 := by exact_mod_cast (by omega : p.1 0 ≤ 1)
      have hobj : primalObj c d p = (p.1 0 : ℝ) + p.2 0 := by simp [primalObj_def, c, d, dotProduct]
      have hcoe2 : (2 : EReal) = ((2 : ℝ) : EReal) := by norm_cast
      change (2 : EReal) ≤ (primalObj c d p : EReal)
      rw [hcoe2, EReal.coe_le_coe_iff]; linarith
  have hI := isIntegralGeneratingSet_self M
  obtain ⟨f, hf_feas, hf_opt, hsd⟩ :=
    conic_subadditive_strong_duality hK ⟨p_opt, hp_opt⟩ ⟨![1 / 2], hcont⟩ hI
  have hcs_opt : f (constraintMap A G p_opt) = primalObj c d p_opt := by
    refine (conic_complSlack_iff hK ⟨![1 / 2], hcont⟩ hI hp_opt hf_feas).mp ⟨?_, hf_opt⟩
    rw [hprimal_val]; simp [primalObj_def, c, d, p_opt, dotProduct]; norm_cast
  have hcs_sub : f (constraintMap A G p_sub) ≠ primalObj c d p_sub := by
    intro heq
    have hopt_sub := (conic_complSlack_iff hK ⟨![1 / 2], hcont⟩ hI hp_sub hf_feas).mpr heq
    have hsub_val : (primalObj c d p_sub : EReal) = (3 : EReal) := by
      rw [show primalObj c d p_sub = 3 by simp [primalObj_def, c, d, p_sub, dotProduct]]; norm_cast
    have h23 : (3 : EReal) = (2 : EReal) := hsub_val.symm.trans (hopt_sub.1.trans hprimal_val)
    norm_cast at h23
  exact ⟨hK, hcont, hcont_val, hprimal_val, f, hf_feas,
    by rw [hf_opt, hsd, hprimal_val], by rw [hsd, hprimal_val], hcs_opt, hcs_sub⟩

end StrongDualityAndComplSlack

/-! ### 2. Section 3.2: Directional-derivative bounds and split-cone dual equivalence -/

section ProductConesAndDirDeriv

/-- **Theorem 3 (`\label{g_bar_ineq}`, `main.tex:911-913`, `EReal` form)**: if `g` is subadditive
with `g 0 = 0`, then `((g (lam • ω) : ℝ) : EReal) ≤ (lam : EReal) * Subadditive.upperDirDeriv g ω`
for `lam ≥ 0`. -/
theorem subadditive_map_smul_le_mul_upperDirDeriv {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : E → ℝ} (hg : Subadditive g) (hg0 : g 0 = 0) (ω : E) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((g (lam • ω) : ℝ) : EReal) ≤ (lam : EReal) * Subadditive.upperDirDeriv g ω :=
  Subadditive.map_smul_le_mul_upperDirDeriv hg hg0 ω hlam

/-- **Theorem 3 (`\label{g_bar_ineq}`, `main.tex:911-913`, real-valued form)**: if `g` is
subadditive with `g 0 = 0` and `Subadditive.upperDirDeriv g ω ≠ ⊤`, then
`g (lam • ω) ≤ lam * (Subadditive.upperDirDeriv g ω).toReal` for `lam ≥ 0`. -/
theorem subadditive_map_smul_le_mul_toReal_upperDirDeriv {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {g : E → ℝ} (hg : Subadditive g) (hg0 : g 0 = 0) {ω : E}
    (htop : Subadditive.upperDirDeriv g ω ≠ ⊤) {lam : ℝ} (hlam : 0 ≤ lam) :
    g (lam • ω) ≤ lam * (Subadditive.upperDirDeriv g ω).toReal :=
  Subadditive.map_smul_le_mul_toReal_upperDirDeriv hg hg0 htop hlam

/-- Ray homogeneity bound for functions subadditive on `D ⊆ E` containing `{t • ω | 0 < t}`. -/
theorem IsSubadditiveOn.map_smul_le_mul_upperDirDeriv {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {D : Set E} {g : E → ℝ} (hg : IsSubadditiveOn D g) (hg0 : g 0 = 0) {ω : E}
    (hray : ∀ t : ℝ, 0 < t → t • ω ∈ D) {lam : ℝ} (hlam : 0 ≤ lam) :
    ((g (lam • ω) : ℝ) : EReal) ≤ (lam : EReal) * Subadditive.upperDirDeriv g ω := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [hg0]
  · have hnat_le : ∀ (δ : ℝ), 0 < δ → ∀ k : ℕ,
        g (((k + 1 : ℕ) : ℝ) • (δ • ω)) ≤ ((k + 1 : ℕ) : ℝ) * g (δ • ω) := by
      intro δ hδ k; induction k with
      | zero => simp
      | succ k ih =>
        have hmem1 : ((k + 1 : ℕ) : ℝ) • (δ • ω) ∈ D := by
          rw [smul_smul]; exact hray _ (mul_pos (by exact_mod_cast Nat.succ_pos k) hδ)
        have hsum_eq : ((k + 1 + 1 : ℕ) : ℝ) • (δ • ω) = ((k + 1 : ℕ) : ℝ) • (δ • ω) + δ • ω := by
          push_cast; rw [add_smul, one_smul]
        have hmem12 : ((k + 1 : ℕ) : ℝ) • (δ • ω) + δ • ω ∈ D := by
          rw [← hsum_eq, smul_smul]
          exact hray _ (mul_pos (by exact_mod_cast Nat.succ_pos (k + 1)) hδ)
        rw [hsum_eq]
        have hstep := (hg _ hmem1 _ (hray δ hδ) hmem12).trans (add_le_add_left ih (g (δ • ω)))
        push_cast at hstep ⊢; linarith
    set r : ℝ := g (lam • ω) / lam
    have hr_le : (r : EReal) ≤ Subadditive.upperDirDeriv g ω := by
      rw [Subadditive.upperDirDeriv_def]; refine le_of_forall_gt_imp_ge_of_dense fun u hu ↦ ?_
      by_contra! hlt
      have htend : Tendsto (fun k : ℕ ↦ lam / ((k + 1 : ℕ) : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ⟨⌈lam / ε⌉₊, fun n hn ↦ ?_⟩,
          Eventually.of_forall fun k ↦ div_pos hpos (by exact_mod_cast Nat.succ_pos k)⟩
        have hn' : lam / ε ≤ (n : ℝ) := Nat.le_of_ceil_le hn
        have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos hpos (by exact_mod_cast hpos_n)),
          div_lt_iff₀ (by exact_mod_cast hpos_n)]
        simpa [mul_comm] using (div_lt_iff₀ hε).mp (by linarith : lam / ε < (n : ℝ) + 1)
      obtain ⟨k, hk⟩ := (htend.eventually (eventually_lt_of_limsup_lt hu)).exists
      set δ : ℝ := lam / ((k + 1 : ℕ) : ℝ)
      have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hδ_pos : 0 < δ := div_pos hpos hk_pos
      have hsmul : ((k + 1 : ℕ) : ℝ) • (δ • ω) = lam • ω := by
        rw [smul_smul]; dsimp only [δ]; rw [mul_div_cancel₀ _ hk_pos.ne']
      have hstep : g (lam • ω) ≤ ((k + 1 : ℕ) : ℝ) * g (δ • ω) := hsmul ▸ hnat_le δ hδ_pos k
      have hdiv : r ≤ g (δ • ω) / δ := by
        rw [le_div_iff₀ hδ_pos]
        calc r * δ = g (lam • ω) / ((k + 1 : ℕ) : ℝ) := by
              dsimp only [r, δ]; field_simp [hpos.ne', hk_pos.ne']
          _ ≤ g (δ • ω) := (div_le_iff₀ hk_pos).mpr (by linarith)
      exact not_lt_of_ge (hlt.le.trans (by exact_mod_cast hdiv)) hk
    rw [show ((g (lam • ω) : ℝ) : EReal) = (lam : EReal) * (r : EReal) by
      rw [← EReal.coe_mul]; congr 1; dsimp only [r]; field_simp [hpos.ne']]
    cases hD : Subadditive.upperDirDeriv g ω with
    | bot => rw [hD] at hr_le; simp at hr_le
    | top => rw [EReal.coe_mul_top_of_pos hpos]; exact le_top
    | coe d =>
      rw [hD] at hr_le; simp only [← EReal.coe_mul, EReal.coe_le_coe_iff] at hr_le ⊢
      exact mul_le_mul_of_nonneg_left hr_le hpos.le

/-- **Lemma 3 (`\label{lem:f iff f-bar}`, `main.tex:915-928`, general cone form)**: for any set
`S ⊆ ℝ^n` closed under positive scaling (`∀ v ∈ S, ∀ δ > 0, δ • v ∈ S`) and subadditive `g` with
`g 0 = 0`, `g (N *ᵥ v) ≤ e ⬝ᵥ v` on `S` iff
`Subadditive.upperDirDeriv g (N *ᵥ v) ≤ (e ⬝ᵥ v : EReal)` on `S`. -/
theorem forall_mem_posCone_le_iff_upperDirDeriv_le {m n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : ∀ v ∈ S, ∀ δ : ℝ, 0 < δ → δ • v ∈ S)
    {g : (Fin m → ℝ) → ℝ} (hg : Subadditive g) (hg0 : g 0 = 0)
    (N : Matrix (Fin m) (Fin n) ℝ) (e : Fin n → ℝ) :
    (∀ v ∈ S, g (N *ᵥ v) ≤ dotProduct e v) ↔
      (∀ v ∈ S, Subadditive.upperDirDeriv g (N *ᵥ v) ≤ Real.toEReal (dotProduct e v)) := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [Subadditive.upperDirDeriv_def]; refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hle := h (δ • v) (hS v hv δ hδ)
    rw [mulVec_smul, dotProduct_smul, smul_eq_mul] at hle
    exact_mod_cast (show g (δ • (N *ᵥ v)) / δ ≤ dotProduct e v by rw [div_le_iff₀ hδ]; linarith)
  · have h1 := subadditive_map_smul_le_mul_upperDirDeriv hg hg0 (N *ᵥ v) zero_le_one
    rw [one_smul, EReal.coe_one, one_mul] at h1
    exact EReal.coe_le_coe_iff.mp (h1.trans (h v hv))

/-- **Lemma 3 (`\label{lem:f iff f-bar}`, `ProperCone` specialization)**. -/
theorem forall_mem_cone_le_iff_upperDirDeriv_le {m n : ℕ}
    (K : ProperCone ℝ (EuclideanSpace ℝ (Fin n))) {g : (Fin m → ℝ) → ℝ}
    (hg : Subadditive g) (hg0 : g 0 = 0) (N : Matrix (Fin m) (Fin n) ℝ) (e : Fin n → ℝ) :
    (∀ v : Fin n → ℝ, toEucl v ∈ K → g (N *ᵥ v) ≤ dotProduct e v) ↔
      (∀ v : Fin n → ℝ, toEucl v ∈ K →
        Subadditive.upperDirDeriv g (N *ᵥ v) ≤ Real.toEReal (dotProduct e v)) :=
  forall_mem_posCone_le_iff_upperDirDeriv_le (S := { v | toEucl v ∈ K })
    (fun _ hv _ hδ ↦ by rw [Set.mem_ofPred_eq, toEucl_smul]; exact K.smul_mem hv hδ.le) hg hg0 N e

/-- The additive submonoid `K₁ ∩ ℤ^{n₁}` of integer points in a proper cone `K₁`. -/
def intConeMonoid {n₁ : ℕ} (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₁))) :
    AddSubmonoid (Fin n₁ → ℤ) where
  carrier := { u | toEucl (intVec u) ∈ K₁ }
  zero_mem' := by simp
  add_mem' {_ _} hu hv := by
    change toEucl (intVec (_ + _)) ∈ K₁; rw [intVec_add, toEucl_add]; exact K₁.add_mem hu hv
lemma intConeMonoid_def {n₁ : ℕ} (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₁))) :
    (intConeMonoid K₁ : Set (Fin n₁ → ℤ)) = { u | toEucl (intVec u) ∈ K₁ } := by rfl
@[simp, grind =] lemma mem_intConeMonoid_iff {n₁ : ℕ}
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₁))} {u : Fin n₁ → ℤ} :
    u ∈ intConeMonoid K₁ ↔ toEucl (intVec u) ∈ K₁ := by rfl

/-- The additive submonoid of continuous points in a proper cone `K₂`. -/
def contConeMonoid {n₂ : ℕ} (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₂))) :
    AddSubmonoid (Fin n₂ → ℝ) where
  carrier := { v | toEucl v ∈ K₂ }
  zero_mem' := by simp
  add_mem' {_ _} hu hv := by change toEucl (_ + _) ∈ K₂; rw [toEucl_add]; exact K₂.add_mem hu hv
lemma contConeMonoid_def {n₂ : ℕ} (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₂))) :
    (contConeMonoid K₂ : Set (Fin n₂ → ℝ)) = { v | toEucl v ∈ K₂ } := by rfl
@[simp, grind =] lemma mem_contConeMonoid_iff {n₂ : ℕ}
    {K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₂))} {v : Fin n₂ → ℝ} :
    v ∈ contConeMonoid K₂ ↔ toEucl v ∈ K₂ := by rfl

/-- Product mixed-integer conic monoid `(K₁ ∩ ℤ^{n₁}) × K₂` (`main.tex:889`). -/
def prodConicMonoid {n₁ n₂ : ℕ} (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₁)))
    (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₂))) :
    AddSubmonoid ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)) where
  carrier := { p | toEucl (intVec p.1) ∈ K₁ ∧ toEucl p.2 ∈ K₂ }
  zero_mem' := by simp
  add_mem' {p q} hp hq :=
    ⟨by change toEucl (intVec (p + q).1) ∈ K₁
        rw [Prod.fst_add, intVec_add, toEucl_add]; exact K₁.add_mem hp.1 hq.1,
     by change toEucl (p + q).2 ∈ K₂; rw [Prod.snd_add, toEucl_add]; exact K₂.add_mem hp.2 hq.2⟩
lemma prodConicMonoid_def {n₁ n₂ : ℕ} (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₁)))
    (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₂))) :
    (prodConicMonoid K₁ K₂ : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) =
      { p | toEucl (intVec p.1) ∈ K₁ ∧ toEucl p.2 ∈ K₂ } := by rfl
@[simp, grind =] lemma mem_prodConicMonoid_iff {n₁ n₂ : ℕ}
    {K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₁))}
    {K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₂))} {p : (Fin n₁ → ℤ) × (Fin n₂ → ℝ)} :
    p ∈ prodConicMonoid K₁ K₂ ↔ toEucl (intVec p.1) ∈ K₁ ∧ toEucl p.2 ∈ K₂ := by rfl
lemma prodConicMonoid_eq_prod {n₁ n₂ : ℕ} (K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₁)))
    (K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₂))) :
    prodConicMonoid K₁ K₂ = (intConeMonoid K₁).prod (contConeMonoid K₂) := by ext p; rfl

/-- Dual feasibility for the split-cone subadditive dual. -/
def IsProductSubadditiveDualFeasible {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (I₁ : Set (Fin n₁ → ℤ)) (I₂ : Set (Fin n₂ → ℝ))
    (D : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ) : Prop :=
  IsSubadditiveOn D f ∧ f 0 = 0 ∧ (∀ u ∈ I₁, f (A *ᵥ intVec u) ≤ dotProduct c (intVec u)) ∧
    (∀ v ∈ I₂, Subadditive.upperDirDeriv f (G *ᵥ v) ≤ ((dotProduct d v : ℝ) : EReal))
lemma isProductSubadditiveDualFeasible_def {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ) (I₁ : Set (Fin n₁ → ℤ)) (I₂ : Set (Fin n₂ → ℝ))
    (D : Set (Fin m → ℝ)) (f : (Fin m → ℝ) → ℝ) :
    IsProductSubadditiveDualFeasible A G c d I₁ I₂ D f =
      (IsSubadditiveOn D f ∧ f 0 = 0 ∧ (∀ u ∈ I₁, f (A *ᵥ intVec u) ≤ dotProduct c (intVec u)) ∧
        (∀ v ∈ I₂, Subadditive.upperDirDeriv f (G *ᵥ v) ≤ ((dotProduct d v : ℝ) : EReal))) := by rfl
@[simp, grind =] lemma isProductSubadditiveDualFeasible_iff {m n₁ n₂ : ℕ}
    {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
    {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ} {I₁ : Set (Fin n₁ → ℤ)} {I₂ : Set (Fin n₂ → ℝ)}
    {D : Set (Fin m → ℝ)} {f : (Fin m → ℝ) → ℝ} :
    IsProductSubadditiveDualFeasible A G c d I₁ I₂ D f ↔
      IsSubadditiveOn D f ∧ f 0 = 0 ∧ (∀ u ∈ I₁, f (A *ᵥ intVec u) ≤ dotProduct c (intVec u)) ∧
        (∀ v ∈ I₂, Subadditive.upperDirDeriv f (G *ᵥ v) ≤ ((dotProduct d v : ℝ) : EReal)) := by rfl

/-- Optimal value `ρ*` of the split-cone subadditive dual. -/
noncomputable def productSubadditiveDualOptVal {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (I₁ : Set (Fin n₁ → ℤ)) (I₂ : Set (Fin n₂ → ℝ)) (D : Set (Fin m → ℝ)) : EReal :=
  sSup ((fun f : (Fin m → ℝ) → ℝ ↦ (f b : EReal)) ''
    { f | IsProductSubadditiveDualFeasible A G c d I₁ I₂ D f })
lemma productSubadditiveDualOptVal_def {m n₁ n₂ : ℕ}
    (A : Matrix (Fin m) (Fin n₁) ℝ) (G : Matrix (Fin m) (Fin n₂) ℝ)
    (b : Fin m → ℝ) (c : Fin n₁ → ℝ) (d : Fin n₂ → ℝ)
    (I₁ : Set (Fin n₁ → ℤ)) (I₂ : Set (Fin n₂ → ℝ)) (D : Set (Fin m → ℝ)) :
    productSubadditiveDualOptVal A G b c d I₁ I₂ D =
      sSup ((fun f : (Fin m → ℝ) → ℝ ↦ (f b : EReal)) ''
        { f | IsProductSubadditiveDualFeasible A G c d I₁ I₂ D f }) := by rfl

/-- **Proposition 7 (`\label{prop:Dual equivalence}`, part 1, `main.tex:931-945`)**: if `I₁`
generates `M₁` and `I₂` generates `M₂`, then `(I₁ × {0}) ∪ ({0} × I₂)` generates `M₁.prod M₂`. -/
theorem isIntegralGeneratingSet_prod_union {G₁ G₂ : Type*} [AddCommMonoid G₁] [AddCommMonoid G₂]
    {M₁ : AddSubmonoid G₁} {M₂ : AddSubmonoid G₂} {I₁ : Set G₁} {I₂ : Set G₂}
    (hI₁ : IsIntegralGeneratingSet M₁ I₁) (hI₂ : IsIntegralGeneratingSet M₂ I₂) :
    IsIntegralGeneratingSet (M₁.prod M₂)
      (((fun u ↦ (u, (0 : G₂))) '' I₁) ∪ ((fun v ↦ ((0 : G₁), v)) '' I₂)) := by
  set I := ((fun u ↦ (u, (0 : G₂))) '' I₁) ∪ ((fun v ↦ ((0 : G₁), v)) '' I₂)
  have hsub : I ⊆ (M₁.prod M₂ : Set (G₁ × G₂)) := fun _ h ↦ by
    rcases h with ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩
    exacts [⟨hI₁.1 hu, M₂.zero_mem⟩, ⟨M₁.zero_mem, hI₂.1 hv⟩]
  have hinl : ∀ u ∈ AddSubmonoid.closure I₁, (u, (0 : G₂)) ∈ AddSubmonoid.closure I := fun u hu ↦ by
    induction hu using AddSubmonoid.closure_induction with
    | mem u hu => exact AddSubmonoid.subset_closure (Or.inl ⟨u, hu, rfl⟩)
    | zero => exact (AddSubmonoid.closure I).zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      simpa only [Prod.mk_add_mk, add_zero] using (AddSubmonoid.closure I).add_mem ih₁ ih₂
  have hinr : ∀ v ∈ AddSubmonoid.closure I₂, ((0 : G₁), v) ∈ AddSubmonoid.closure I := fun v hv ↦ by
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv => exact AddSubmonoid.subset_closure (Or.inr ⟨v, hv, rfl⟩)
    | zero => exact (AddSubmonoid.closure I).zero_mem
    | add _ _ _ _ ih₁ ih₂ =>
      simpa only [Prod.mk_add_mk, zero_add] using (AddSubmonoid.closure I).add_mem ih₁ ih₂
  refine ⟨hsub, le_antisymm (AddSubmonoid.closure_le.mpr hsub) fun ⟨x, y⟩ ⟨hxM₁, hyM₂⟩ ↦ ?_⟩
  simpa only [Prod.mk_add_mk, add_zero, zero_add] using
    (AddSubmonoid.closure I).add_mem (hinl x (hI₁.2.symm ▸ hxM₁)) (hinr y (hI₂.2.symm ▸ hyM₂))

section Section32Equivalence
variable {m n₁ n₂ : ℕ} {A : Matrix (Fin m) (Fin n₁) ℝ} {G : Matrix (Fin m) (Fin n₂) ℝ}
variable {c : Fin n₁ → ℝ} {d : Fin n₂ → ℝ}
variable {K₁ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₁))}
variable {K₂ : ProperCone ℝ (EuclideanSpace ℝ (Fin n₂))}

/-- **Proposition 7 (`\label{prop:Dual equivalence}`, part 2, `main.tex:931-969`)**: for any
`D ⊆ ℝ^m` satisfying `OmegaEq A G (prodConicMonoid K₁ K₂) ⊆ D` and integral generating sets `I`,
`I₁`, `I₂`, subadditive dual feasibility `\eqref{eq:dual_genX_MIP}` is equivalent to split-cone
subadditive dual feasibility `\eqref{eq:dualGeneric-product}`. -/
theorem isSubadditiveDualFeasible_iff_isProductSubadditiveDualFeasible
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {I₁ : Set (Fin n₁ → ℤ)} {I₂ : Set (Fin n₂ → ℝ)}
    {D : Set (Fin m → ℝ)} (hΩ : OmegaEq A G (prodConicMonoid K₁ K₂) ⊆ D)
    (hI : IsIntegralGeneratingSet (prodConicMonoid K₁ K₂) I)
    (hI₁ : IsIntegralGeneratingSet (intConeMonoid K₁) I₁)
    (hI₂ : IsIntegralGeneratingSet (contConeMonoid K₂) I₂) {f : (Fin m → ℝ) → ℝ} :
    IsSubadditiveDualFeasible A G c d I D f ↔
      IsProductSubadditiveDualFeasible A G c d I₁ I₂ D f := by
  set I_prod : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ)) :=
    ((fun u ↦ (u, (0 : Fin n₂ → ℝ))) '' I₁) ∪ ((fun v ↦ ((0 : Fin n₁ → ℤ), v)) '' I₂)
  have hprod_gen : IsIntegralGeneratingSet (prodConicMonoid K₁ K₂) I_prod := by
    rw [prodConicMonoid_eq_prod]; exact isIntegralGeneratingSet_prod_union hI₁ hI₂
  have hself_gen := isIntegralGeneratingSet_self (prodConicMonoid K₁ K₂)
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩
  · have hall := (isSubadditiveDualFeasible_iff_of_isIntegralGeneratingSet A G c d hΩ hI
      hself_gen f).mp hf
    refine ⟨hall.1, hall.2.1, fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · simpa using hall.2.2 (u, 0) ⟨mem_intConeMonoid_iff.mp (hI₁.1 hu), K₂.zero_mem⟩
    · have hvK₂ : toEucl v ∈ K₂ := mem_contConeMonoid_iff.mp (hI₂.1 hv)
      rw [Subadditive.upperDirDeriv_def]; refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      have hp : ((0 : Fin n₁ → ℤ), δ • v) ∈ prodConicMonoid K₁ K₂ := by
        rw [mem_prodConicMonoid_iff, intVec_zero, toEucl_zero, toEucl_smul]
        exact ⟨K₁.zero_mem, K₂.smul_mem hvK₂ hδ.le⟩
      have hle : f (G *ᵥ (δ • v)) ≤ dotProduct d (δ • v) := by simpa using hall.2.2 (0, δ • v) hp
      rw [mulVec_smul, dotProduct_smul, smul_eq_mul] at hle
      exact_mod_cast (show f (δ • (G *ᵥ v)) / δ ≤ dotProduct d v from
        (div_le_iff₀ hδ).mpr (by linarith))
  · rcases isProductSubadditiveDualFeasible_iff.mp hf with ⟨hsub, hf0, hu_le, hv_dir⟩
    refine (isSubadditiveDualFeasible_iff_of_isIntegralGeneratingSet A G c d hΩ hprod_gen hI f).mp
      ⟨hsub, hf0, ?_⟩
    rintro p (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · simpa using hu_le u hu
    · have hvK₂ : toEucl v ∈ K₂ := mem_contConeMonoid_iff.mp (hI₂.1 hv)
      have hray : ∀ t : ℝ, 0 < t → t • (G *ᵥ v) ∈ D := fun t ht ↦
        hΩ ⟨(0, t • v), by rw [mem_prodConicMonoid_iff, intVec_zero, toEucl_zero, toEucl_smul]
                           exact ⟨K₁.zero_mem, K₂.smul_mem hvK₂ ht.le⟩,
          by simp [constraintMap_def, mulVec_smul]⟩
      have h1 := hsub.map_smul_le_mul_upperDirDeriv hf0 hray zero_le_one
      rw [one_smul, EReal.coe_one, one_mul] at h1
      simpa using EReal.coe_le_coe_iff.mp (h1.trans (hv_dir v hv))

/-- Specialization of Proposition 7 to `D = Set.univ`. -/
theorem isSubadditiveDualFeasible_univ_iff_isProductSubadditiveDualFeasible
    {I₁ : Set (Fin n₁ → ℤ)} {I₂ : Set (Fin n₂ → ℝ)}
    (hI₁ : IsIntegralGeneratingSet (intConeMonoid K₁) I₁)
    (hI₂ : IsIntegralGeneratingSet (contConeMonoid K₂) I₂) {f : (Fin m → ℝ) → ℝ} :
    IsSubadditiveDualFeasible A G c d
        (prodConicMonoid K₁ K₂ : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))) Set.univ f ↔
      IsProductSubadditiveDualFeasible A G c d I₁ I₂ Set.univ f :=
  isSubadditiveDualFeasible_iff_isProductSubadditiveDualFeasible (Set.subset_univ _)
    (isIntegralGeneratingSet_self _) hI₁ hI₂

/-- **Proposition 7 (`\label{prop:Dual equivalence}`, optimal-value form)**: equality of dual
optimal values between `\eqref{eq:dualGeneric-product}` and `\eqref{eq:dual_genX_MIP}` whenever
`OmegaEq A G (prodConicMonoid K₁ K₂) ⊆ D`. -/
theorem productSubadditiveDualOptVal_eq_subadditiveDualOptVal (b : Fin m → ℝ)
    {I : Set ((Fin n₁ → ℤ) × (Fin n₂ → ℝ))} {I₁ : Set (Fin n₁ → ℤ)} {I₂ : Set (Fin n₂ → ℝ)}
    {D : Set (Fin m → ℝ)} (hΩ : OmegaEq A G (prodConicMonoid K₁ K₂) ⊆ D)
    (hI : IsIntegralGeneratingSet (prodConicMonoid K₁ K₂) I)
    (hI₁ : IsIntegralGeneratingSet (intConeMonoid K₁) I₁)
    (hI₂ : IsIntegralGeneratingSet (contConeMonoid K₂) I₂) :
    productSubadditiveDualOptVal A G b c d I₁ I₂ D = subadditiveDualOptVal A G b c d I D := by
  rw [productSubadditiveDualOptVal_def, subadditiveDualOptVal_def]; congr 2; ext f
  exact (isSubadditiveDualFeasible_iff_isProductSubadditiveDualFeasible hΩ hI hI₁ hI₂).symm

end Section32Equivalence
end ProductConesAndDirDeriv
end Papers.arxiv_2410_21467
