module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Köhldorfer, Peter Balazs, "Wiener
   pairs of Banach algebras of operator-valued matrices", arXiv:2407.16416 (v1),
   https://arxiv.org/abs/2407.16416, DOI: https://doi.org/10.1016/j.jmaa.2025.129525. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_16416.Common
public import PaperLib.Analysis.StarAlgebra.DerivationInverse

import Mathlib.Basic.Real.Basic

/-!
# Anisotropic Decay Conditions on Solid Matrix Algebras (arXiv:2407.16416 §6)

Formalization of Section 6 of Köhldorfer and Balazs, *Wiener pairs of Banach algebras of
operator-valued matrices* (`arXiv:2407.16416`), proved purely under standard Lean axioms.

* `derivation_dim_one_wienerPair`, `commuting_derivations_inverseClosed`: single-derivation and
  multi-index commuting-derivation Wiener pairs and symmetry (Propositions 6.1–6.2).
* `coordDiffWeight`, `coordDerivation`, `coordDerivations`: closed `⋆`-commutator derivations
  `[i M_j, A]`, domain/norm invariance, and `-1` involution sign for `[M_j, A]`.
* `multiDiffWeight`, `anisoFactor`, `mem_iterDomain_iff_anisoDecay`: equivalence between `D(δ^α)`
  and the anisotropic decay condition `∏ j, (1 + |k_j - l_j|)^(α j)`.
* `AnisotropicSolidAlgebra`, `unweightedGraphNorm`, `eqnorm`, `anisotropicA`: solid unital Banach
  `⋆`-algebra structure, left-regular norm equivalence and continuous involution, Wiener-pair
  property in `B(ℓ²(X; H))`, and symmetry (Theorem 6.3).
-/

public section
noncomputable section

open Filter Topology StarAlgebra
open scoped BigOperators

namespace Papers.arxiv_2407_16416

section DerivationWienerPairs

/-- Single-derivation Wiener-pair, symmetry, quotient rule, and inverse graph-norm bound. -/
theorem derivation_dim_one_wienerPair {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] [CompleteSpace A] [IsSymmetricStarAlgebra A] (δ : ClosedStarDerivation A) :
    IsWienerPair δ.valStarAlgHom.toAlgHom ∧ IsSymmetricStarAlgebra δ.GraphDomain ∧
      (∀ u : δ.GraphDomainˣ, δ (↑u⁻¹ : δ.GraphDomain) =
        -(((↑u⁻¹ : δ.GraphDomain) : A) * δ (u : δ.GraphDomain) *
          ((↑u⁻¹ : δ.GraphDomain) : A))) ∧
      (∀ u : δ.GraphDomainˣ, ‖(↑u⁻¹ : δ.GraphDomain)‖ ≤
        ‖((↑u⁻¹ : δ.GraphDomain) : A)‖ ^ 2 * ‖(u : δ.GraphDomain)‖) := by
  have hinj : Function.Injective δ.valStarAlgHom.toAlgHom := fun x y hxy ↦ by
    change δ.valStarAlgHom x = δ.valStarAlgHom y at hxy
    rw [δ.valStarAlgHom_apply, δ.valStarAlgHom_apply] at hxy
    exact ClosedStarDerivation.GraphDomain.val_injective hxy
  refine ⟨(isWienerPair_iff _).mpr ⟨hinj, fun a ha ↦ ?_⟩,
    inferInstance, δ.map_inv, δ.norm_inv_graph_le⟩
  change IsUnit (δ.valStarAlgHom a) at ha; rw [δ.valStarAlgHom_apply] at ha
  exact (δ.isUnit_coe_iff a).mp ha
/-- Direct ambient-unit inversion stability for `δ.GraphDomain`. -/
theorem derivation_dim_one_inv_mem {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] [CompleteSpace A] [IsSymmetricStarAlgebra A] (δ : ClosedStarDerivation A)
    {u : Aˣ} (hu : (u : A) ∈ δ.domain) : ((u⁻¹ : Aˣ) : A) ∈ δ.domain := δ.inv_mem_domain hu
/-- Multi-index commuting-derivation Wiener-pair and symmetry theorem. -/
theorem commuting_derivations_inverseClosed {A : Type*} [NormedRing A] [StarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] [CompleteSpace A] [IsSymmetricStarAlgebra A]
    {d : ℕ} (D : CommutingClosedStarDerivations A d) (α : Fin d → ℕ) :
    IsWienerPair (D.valStarAlgHom α).toAlgHom ∧ IsSymmetricStarAlgebra (D.IterDomain α) ∧
      (∀ u : Aˣ, (u : A) ∈ D.domain α → ((u⁻¹ : Aˣ) : A) ∈ D.domain α) := by
  have hinj : Function.Injective (D.valStarAlgHom α).toAlgHom := fun x y hxy ↦ by
    change D.valStarAlgHom α x = D.valStarAlgHom α y at hxy
    rw [D.valStarAlgHom_apply, D.valStarAlgHom_apply] at hxy
    exact CommutingClosedStarDerivations.IterDomain.val_injective hxy
  refine ⟨(isWienerPair_iff _).mpr ⟨hinj, fun a ha ↦ ?_⟩,
    inferInstance, fun _ hu ↦ D.inv_mem_domain hu⟩
  change IsUnit (D.valStarAlgHom α a) at ha; rw [D.valStarAlgHom_apply] at ha
  exact (D.isUnit_coe_iff a).mp ha

end DerivationWienerPairs

section CoordinateDerivations
variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}

/-- Complex skew-Hermitian coordinate difference weight `i (k_j - l_j)`. -/
def coordDiffWeight (j : Fin d) (k l : X) : ℂ := Complex.I * ((k.1 j - l.1 j : ℝ) : ℂ)
/-- Definitional unfolding of `coordDiffWeight`. -/
theorem coordDiffWeight_def (j : Fin d) (k l : X) :
    coordDiffWeight j k l = Complex.I * ((k.1 j - l.1 j : ℝ) : ℂ) := by rw [coordDiffWeight]
/-- Entrywise evaluation of `coordDiffWeight`. -/
@[simp, grind =] theorem coordDiffWeight_apply (j : Fin d) (k l : X) :
    coordDiffWeight j k l = Complex.I * ((k.1 j - l.1 j : ℝ) : ℂ) := by rw [coordDiffWeight_def]
/-- Diagonal vanishing of `coordDiffWeight`. -/
theorem coordDiffWeight_self (j : Fin d) (k : X) : coordDiffWeight j k k = 0 := by
  simp [coordDiffWeight_apply]
/-- Telescoping additivity of `coordDiffWeight`. -/
theorem coordDiffWeight_add (j : Fin d) (k m l : X) :
    coordDiffWeight j k m + coordDiffWeight j m l = coordDiffWeight j k l := by
  simp only [coordDiffWeight_apply, Complex.ofReal_sub]; ring
/-- Conjugate-transpose symmetry `star (coordDiffWeight j l k) = coordDiffWeight j k l`. -/
theorem star_coordDiffWeight (j : Fin d) (k l : X) :
    star (coordDiffWeight j l k) = coordDiffWeight j k l := by
  rw [coordDiffWeight_apply, coordDiffWeight_apply, star_mul', Complex.star_def,
    Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
/-- Modulus of `coordDiffWeight j k l`. -/
theorem norm_coordDiffWeight (j : Fin d) (k l : X) :
    ‖coordDiffWeight j k l‖ = |k.1 j - l.1 j| := by
  rw [coordDiffWeight_apply, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs]

section DerivationDefs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (𝒜 : SolidMatrixAlgebra X H)

private theorem coordDeriv_mul_mat (j : Fin d) {a b da db : 𝒜.Carrier}
    (hda : ∀ k l : X, 𝒜.mat da k l = coordDiffWeight j k l • 𝒜.mat a k l)
    (hdb : ∀ k l : X, 𝒜.mat db k l = coordDiffWeight j k l • 𝒜.mat b k l) :
    ∀ k l : X, 𝒜.mat (a * db + da * b) k l = coordDiffWeight j k l • 𝒜.mat (a * b) k l := by
  intro k l; ext v
  have hm : ∀ x y : 𝒜.Carrier,
      HasSum (fun n : X ↦ 𝒜.mat x k n (𝒜.mat y n l v)) (𝒜.mat (x * y) k l v) := fun x y ↦ by
    simp only [𝒜.mat_apply, map_mul]; exact opMatrix_comp_hasSum_sot (𝒜.toOp x) (𝒜.toOp y) k l v
  rw [𝒜.mat_add]; exact (((hm a db).add (hm da b)).congr_fun fun n ↦ by
    rw [hda k n, hdb n l, smul_apply, smul_apply, map_smul, ← add_smul, add_comm,
      coordDiffWeight_add]).unique
    (by simpa only [smul_apply] using (hm a b).const_smul (coordDiffWeight j k l))
private noncomputable def coordDerivationDomain (j : Fin d) : StarSubalgebra ℂ 𝒜.Carrier where
  carrier := {a : 𝒜.Carrier | ∃ b : 𝒜.Carrier, ∀ k l : X,
    𝒜.mat b k l = coordDiffWeight j k l • 𝒜.mat a k l}
  zero_mem' := ⟨0, fun _ _ ↦ by rw [𝒜.mat_zero, smul_zero]⟩
  add_mem' := fun ⟨da, hda⟩ ⟨db, hdb⟩ ↦ ⟨da + db, fun k l ↦ by
    rw [𝒜.mat_add, 𝒜.mat_add, hda k l, hdb k l, smul_add]⟩
  one_mem' := ⟨0, fun k l ↦ by
    rw [𝒜.mat_zero]; by_cases hkl : k = l <;> [subst hkl; skip]
    · rw [coordDiffWeight_self, zero_smul]
    · rw [𝒜.mat_one_ne hkl, smul_zero]⟩
  mul_mem' := fun {a b} ⟨da, hda⟩ ⟨db, hdb⟩ ↦ ⟨a * db + da * b, coordDeriv_mul_mat 𝒜 j hda hdb⟩
  algebraMap_mem' _ := ⟨0, fun k l ↦ by
    rw [Algebra.algebraMap_eq_smul_one, 𝒜.mat_zero, 𝒜.mat_smul]
    by_cases hkl : k = l <;> [subst hkl; skip]
    · rw [coordDiffWeight_self, zero_smul]
    · rw [𝒜.mat_one_ne hkl, smul_zero, smul_zero]⟩
  star_mem' := fun ⟨da, hda⟩ ↦ ⟨star da, fun k l ↦ by
    rw [𝒜.mat_star, hda l k, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      ContinuousLinearMap.star_eq_adjoint, ← 𝒜.mat_star, star_coordDiffWeight]⟩
private theorem coordDerivRaw_spec (j : Fin d) (a : coordDerivationDomain 𝒜 j) :
    ∀ k l : X, 𝒜.mat a.2.choose k l = coordDiffWeight j k l • 𝒜.mat (a : 𝒜.Carrier) k l :=
  a.2.choose_spec
/-- The `j`-th coordinate commutator `⋆`-derivation `[i M_j, -]` on a solid matrix algebra `𝒜`. -/
def coordDerivation (j : Fin d) : ClosedStarDerivation 𝒜.Carrier where
  domain := coordDerivationDomain 𝒜 j
  toFun :=
    { toFun := fun a ↦ a.2.choose
      map_add' := fun a b ↦ 𝒜.ext fun k l ↦ by
        rw [coordDerivRaw_spec, 𝒜.mat_add, coordDerivRaw_spec, coordDerivRaw_spec]
        change coordDiffWeight j k l • 𝒜.mat ((a : 𝒜.Carrier) + (b : 𝒜.Carrier)) k l = _
        rw [𝒜.mat_add, smul_add]
      map_smul' := fun c a ↦ 𝒜.ext fun k l ↦ by
        rw [RingHom.id_apply, coordDerivRaw_spec, 𝒜.mat_smul, coordDerivRaw_spec]
        change coordDiffWeight j k l • 𝒜.mat (c • (a : 𝒜.Carrier)) k l = _
        rw [𝒜.mat_smul, smul_comm] }
  leibniz' a b := 𝒜.ext fun k l ↦ by
    change 𝒜.mat (a * b).2.choose k l =
      𝒜.mat ((a : 𝒜.Carrier) * b.2.choose + a.2.choose * (b : 𝒜.Carrier)) k l
    rw [coordDerivRaw_spec,
      coordDeriv_mul_mat 𝒜 j (coordDerivRaw_spec 𝒜 j a) (coordDerivRaw_spec 𝒜 j b) k l]; rfl
  map_star' a := 𝒜.ext fun k l ↦ by
    change 𝒜.mat (star a).2.choose k l = 𝒜.mat (star a.2.choose) k l
    rw [coordDerivRaw_spec, 𝒜.mat_star, coordDerivRaw_spec, ← ContinuousLinearMap.star_eq_adjoint,
      star_smul, ContinuousLinearMap.star_eq_adjoint, star_coordDiffWeight]
    change coordDiffWeight j k l • 𝒜.mat (star (a : 𝒜.Carrier)) k l = _; rw [𝒜.mat_star]
  isClosed_graph' := by
    let S : Set (𝒜.Carrier × 𝒜.Carrier) := ⋂ (k : X) (l : X),
      {p | 𝒜.mat p.2 k l = coordDiffWeight j k l • 𝒜.mat p.1 k l}
    have hS : IsClosed S := isClosed_iInter fun k ↦ isClosed_iInter fun l ↦
      isClosed_eq ((𝒜.continuous_mat_entry k l).comp continuous_snd)
        ((continuous_const (y := coordDiffWeight j k l)).smul
          ((𝒜.continuous_mat_entry k l).comp continuous_fst))
    have hrange : (Set.range fun a : coordDerivationDomain 𝒜 j ↦
        ((a : 𝒜.Carrier), a.2.choose)) = S := by
      ext ⟨a, b⟩; simp only [S, Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq, Prod.mk.injEq]
      exact ⟨fun ⟨x, hx1, hx2⟩ k l ↦ by rw [← hx2, ← hx1, coordDerivRaw_spec],
        fun hab ↦ ⟨⟨a, ⟨b, hab⟩⟩, rfl, 𝒜.ext fun k l ↦ by rw [coordDerivRaw_spec, hab k l]⟩⟩
    exact hrange ▸ hS
private theorem coordDerivation_toFun_mat (j : Fin d) (a : (coordDerivation 𝒜 j).domain)
    (k l : X) : 𝒜.mat ((coordDerivation 𝒜 j).toFun a) k l =
      coordDiffWeight j k l • 𝒜.mat (a : 𝒜.Carrier) k l := by
  unfold coordDerivation; exact coordDerivRaw_spec 𝒜 j a k l
/-- Membership characterization for `(coordDerivation 𝒜 j).domain`. -/
@[simp, grind =] theorem mem_coordDerivation_domain_iff (j : Fin d) (a : 𝒜.Carrier) :
    a ∈ (coordDerivation 𝒜 j).domain ↔ ∃ b : 𝒜.Carrier, ∀ k l : X,
      𝒜.mat b k l = coordDiffWeight j k l • 𝒜.mat a k l := by
  change a ∈ coordDerivationDomain 𝒜 j ↔ _; rfl
/-- Matrix-entry evaluation of `coordDerivation 𝒜 j`. -/
@[grind =] theorem coordDerivation_mat_apply (j : Fin d)
    (a : (coordDerivation 𝒜 j).GraphDomain) (k l : X) :
    𝒜.mat (coordDerivation 𝒜 j a) k l = coordDiffWeight j k l • 𝒜.mat (a : 𝒜.Carrier) k l := by
  rw [ClosedStarDerivation.coe_apply, coordDerivation_toFun_mat,
    ClosedStarDerivation.GraphDomain.val_toSubalgebra]
/-- Uniqueness characterization of `coordDerivation 𝒜 j a = b`. -/
theorem coordDerivation_eq_iff (j : Fin d)
    (a : (coordDerivation 𝒜 j).GraphDomain) (b : 𝒜.Carrier) :
    coordDerivation 𝒜 j a = b ↔ ∀ k l : X,
      𝒜.mat b k l = coordDiffWeight j k l • 𝒜.mat (a : 𝒜.Carrier) k l :=
  ⟨fun h k l ↦ by rw [← h, coordDerivation_mat_apply],
   fun h ↦ 𝒜.ext fun k l ↦ by rw [coordDerivation_mat_apply, h k l]⟩
/-- Domain coincidence between `coordDerivation 𝒜 j` and the un-rotated commutator `[M_j, A]`. -/
theorem mem_coordDerivation_domain_iff_real (j : Fin d) (a : 𝒜.Carrier) :
    a ∈ (coordDerivation 𝒜 j).domain ↔ ∃ b : 𝒜.Carrier, ∀ k l : X,
      𝒜.mat b k l = ((k.1 j - l.1 j : ℝ) : ℂ) • 𝒜.mat a k l := by
  rw [mem_coordDerivation_domain_iff]; refine ⟨fun ⟨b, hb⟩ ↦ ⟨(-Complex.I) • b, fun k l ↦ ?_⟩,
    fun ⟨b, hb⟩ ↦ ⟨Complex.I • b, fun k l ↦ ?_⟩⟩
  · rw [𝒜.mat_smul, hb k l, coordDiffWeight_apply, smul_smul,
      show -Complex.I * (Complex.I * ((k.1 j - l.1 j : ℝ) : ℂ)) =
        -(Complex.I * Complex.I) * ((k.1 j - l.1 j : ℝ) : ℂ) by ring, Complex.I_mul_I]; simp
  · rw [𝒜.mat_smul, hb k l, coordDiffWeight_apply, smul_smul]
/-- Equal norms between `coordDerivation 𝒜 j` and the un-rotated real commutator `[M_j, A]`. -/
theorem norm_coordDerivation_eq_real (j : Fin d) (a : (coordDerivation 𝒜 j).GraphDomain)
    {b : 𝒜.Carrier}
    (hb : ∀ k l : X, 𝒜.mat b k l = ((k.1 j - l.1 j : ℝ) : ℂ) • 𝒜.mat (a : 𝒜.Carrier) k l) :
    ‖b‖ = ‖coordDerivation 𝒜 j a‖ := 𝒜.norm_eq_of_mat_norm_eq fun k l ↦ by
  rw [hb k l, coordDerivation_mat_apply, norm_smul, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, norm_coordDiffWeight]
/-- Explicit `-1` sign defect of the un-rotated real commutator `[(k_j - l_j) A_{k,l}]` under
the `⋆`-involution. -/
theorem realCommutator_star_eq_neg (j : Fin d) {a b : 𝒜.Carrier}
    (hb : ∀ k l : X, 𝒜.mat b k l = ((k.1 j - l.1 j : ℝ) : ℂ) • 𝒜.mat a k l) :
    ∀ k l : X, 𝒜.mat (star b) k l = -(((k.1 j - l.1 j : ℝ) : ℂ) • 𝒜.mat (star a) k l) :=
  fun k l ↦ by
    rw [𝒜.mat_star, hb l k, ← ContinuousLinearMap.star_eq_adjoint, star_smul,
      ContinuousLinearMap.star_eq_adjoint, ← 𝒜.mat_star, Complex.star_def, Complex.conj_ofReal,
      ← neg_smul]; congr 1; push_cast; ring
/-- The `d`-tuple of pairwise commuting coordinate commutator `⋆`-derivations on `𝒜`. -/
def coordDerivations : CommutingClosedStarDerivations 𝒜.Carrier d where
  deriv := coordDerivation 𝒜
  comm' i j x hi hj hij hji := 𝒜.ext fun k l ↦ by
    have h1 := coordDerivation_toFun_mat 𝒜 j ⟨(coordDerivation 𝒜 i).toFun ⟨x, hi⟩, hij⟩ k l
    have h2 := coordDerivation_toFun_mat 𝒜 i ⟨x, hi⟩ k l
    have h3 := coordDerivation_toFun_mat 𝒜 i ⟨(coordDerivation 𝒜 j).toFun ⟨x, hj⟩, hji⟩ k l
    have h4 := coordDerivation_toFun_mat 𝒜 j ⟨x, hj⟩ k l
    change 𝒜.mat ((coordDerivation 𝒜 j).toFun ⟨(coordDerivation 𝒜 i).toFun ⟨x, hi⟩, hij⟩) k l =
      𝒜.mat ((coordDerivation 𝒜 i).toFun ⟨(coordDerivation 𝒜 j).toFun ⟨x, hj⟩, hji⟩) k l
    rw [h1, h3]
    change coordDiffWeight j k l • 𝒜.mat ((coordDerivation 𝒜 i).toFun ⟨x, hi⟩) k l =
      coordDiffWeight i k l • 𝒜.mat ((coordDerivation 𝒜 j).toFun ⟨x, hj⟩) k l
    rw [h2, h4, smul_smul, smul_smul, mul_comm]
/-- Projection of `coordDerivations 𝒜` onto its `j`-th coordinate derivation. -/
@[simp, grind =] theorem coordDerivations_deriv (j : Fin d) :
    (coordDerivations 𝒜).deriv j = coordDerivation 𝒜 j := by unfold coordDerivations; rfl
end DerivationDefs
end CoordinateDerivations

section MultiIndexAnisotropic
variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}

/-- Multi-index coordinate difference weight `∏ j, (i (k_j - l_j))^(β j)`. -/
def multiDiffWeight (β : Fin d → ℕ) (k l : X) : ℂ := ∏ j : Fin d, coordDiffWeight j k l ^ β j
/-- Definitional unfolding of `multiDiffWeight`. -/
theorem multiDiffWeight_def (β : Fin d → ℕ) (k l : X) :
    multiDiffWeight β k l = ∏ j : Fin d, coordDiffWeight j k l ^ β j := by rw [multiDiffWeight]
/-- Entrywise evaluation of `multiDiffWeight`. -/
@[simp, grind =] theorem multiDiffWeight_apply (β : Fin d → ℕ) (k l : X) :
    multiDiffWeight β k l = ∏ j : Fin d, coordDiffWeight j k l ^ β j := by
  rw [multiDiffWeight_def]
/-- Zeroth-order evaluation of `multiDiffWeight`. -/
theorem multiDiffWeight_zero (k l : X) : multiDiffWeight (0 : Fin d → ℕ) k l = 1 := by
  simp [multiDiffWeight_apply]
/-- Single-step factorization of `multiDiffWeight` when `β j ≠ 0`. -/
theorem multiDiffWeight_step {β : Fin d → ℕ} {j : Fin d} (hj : β j ≠ 0) (k l : X) :
    coordDiffWeight j k l * multiDiffWeight (β - Pi.single j 1) k l = multiDiffWeight β k l := by
  let β' : Fin d → ℕ := β - Pi.single j 1
  change coordDiffWeight j k l * multiDiffWeight β' k l = multiDiffWeight β k l
  simp only [multiDiffWeight_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    Finset.prod_congr rfl fun m hm ↦ by
      rw [show β' m = β m by simp [β', Pi.single_eq_of_ne (Finset.mem_erase.mp hm).1]],
    ← mul_assoc, ← pow_succ', show β' j + 1 = β j from by
      simp only [β', Pi.sub_apply, Pi.single_eq_same]
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
/-- Modulus of `multiDiffWeight β k l`. -/
theorem norm_multiDiffWeight (β : Fin d → ℕ) (k l : X) :
    ‖multiDiffWeight β k l‖ = ∏ j : Fin d, |k.1 j - l.1 j| ^ β j := by
  rw [multiDiffWeight_apply, norm_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by rw [norm_pow, norm_coordDiffWeight]

/-- Anisotropic polynomial off-diagonal weight `∏ j, (1 + |k_j - l_j|)^(α j)`. -/
def anisoFactor (α : Fin d → ℕ) (k l : X) : ℝ := ∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ α j
/-- Definitional unfolding of `anisoFactor`. -/
theorem anisoFactor_def (α : Fin d → ℕ) (k l : X) :
    anisoFactor α k l = ∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ α j := by rw [anisoFactor]
/-- Entrywise evaluation of `anisoFactor`. -/
@[simp, grind =] theorem anisoFactor_apply (α : Fin d → ℕ) (k l : X) :
    anisoFactor α k l = ∏ j : Fin d, (1 + |k.1 j - l.1 j|) ^ α j := by rw [anisoFactor_def]
/-- Lower bound `1 ≤ anisoFactor α k l`. -/
theorem one_le_anisoFactor (α : Fin d → ℕ) (k l : X) : 1 ≤ anisoFactor α k l := by
  rw [anisoFactor_apply]
  exact Finset.one_le_prod₀ fun j _ ↦ one_le_pow₀ (by linarith [abs_nonneg (k.1 j - l.1 j)])
/-- Nonnegativity of `anisoFactor`. -/
theorem anisoFactor_nonneg (α : Fin d → ℕ) (k l : X) : 0 ≤ anisoFactor α k l :=
  zero_le_one.trans (one_le_anisoFactor α k l)
/-- Entrywise domination `∏ j, |k_j - l_j|^(β j) ≤ anisoFactor α k l` for `β ≤ α`. -/
theorem prod_abs_sub_le_anisoFactor {α β : Fin d → ℕ} (hβα : β ≤ α) (k l : X) :
    ∏ j : Fin d, |k.1 j - l.1 j| ^ β j ≤ anisoFactor α k l := by
  rw [anisoFactor_apply]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (abs_nonneg _) _) fun j _ ↦ ?_
  exact (pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg (k.1 j - l.1 j)]) _).trans
    (pow_le_pow_right₀ (by linarith [abs_nonneg (k.1 j - l.1 j)]) (hβα j))

private def piIicEquiv (α : Fin d → ℕ) :
    (∀ j : Fin d, ↑(Finset.Iic (α j))) ≃ ↑(Finset.Iic α) where
  toFun f := ⟨fun j ↦ (f j).1, Finset.mem_Iic.mpr fun j ↦ Finset.mem_Iic.mp (f j).2⟩
  invFun β j := ⟨β.1 j, Finset.mem_Iic.mpr (Finset.mem_Iic.mp β.2 j)⟩
  left_inv _ := rfl; right_inv _ := rfl
/-- Multi-index binomial expansion of `anisoFactor α k l`. -/
theorem anisoFactor_eq_sum_multiBinom (α : Fin d → ℕ) (k l : X) :
    anisoFactor α k l = ∑ β : ↑(Finset.Iic α),
      (∏ j : Fin d, (α j).choose (β.1 j) : ℝ) * ∏ j : Fin d, |k.1 j - l.1 j| ^ β.1 j := by
  have hcoord : ∀ j : Fin d, (1 + |k.1 j - l.1 j|) ^ α j =
      ∑ m : ↑(Finset.Iic (α j)), ((α j).choose m.1 : ℝ) * |k.1 j - l.1 j| ^ m.1 := fun j ↦ by
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.Iic (α j))
      (fun m ↦ ((α j).choose m : ℝ) * |k.1 j - l.1 j| ^ m), add_comm, add_pow,
      show Finset.Iic (α j) = Finset.range (α j + 1) by ext; simp]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [anisoFactor_apply, Finset.prod_congr rfl fun j _ ↦ hcoord j, Fintype.prod_sum]
  exact Fintype.sum_equiv (piIicEquiv α)
    (fun f ↦ ∏ j : Fin d, (((α j).choose (f j).1 : ℝ) * |k.1 j - l.1 j| ^ (f j).1))
    (fun β ↦ (∏ j : Fin d, (α j).choose (β.1 j) : ℝ) * ∏ j : Fin d, |k.1 j - l.1 j| ^ β.1 j)
    fun _ ↦ by rw [← Finset.prod_mul_distrib]; rfl
/-- Total multi-index binomial sum `∑_{β ≤ α} ∏_j (α_j).choose(β_j) = 2 ^ |α|`. -/
theorem sum_prod_choose_eq_two_pow (α : Fin d → ℕ) :
    (∑ β : ↑(Finset.Iic α), (∏ j : Fin d, ((α j).choose (β.1 j) : ℝ))) =
      (2 : ℝ) ^ (∑ j : Fin d, α j) := by
  have hcoord : ∀ j : Fin d, (2 : ℝ) ^ α j =
      ∑ m : ↑(Finset.Iic (α j)), ((α j).choose m.1 : ℝ) := fun j ↦ by
    rw [Finset.univ_eq_attach,
      Finset.sum_attach (Finset.Iic (α j)) (fun m ↦ ((α j).choose m : ℝ)),
      show Finset.Iic (α j) = Finset.range (α j + 1) by ext; simp]
    exact_mod_cast (Nat.sum_range_choose (α j)).symm
  rw [(Finset.prod_pow_eq_pow_sum Finset.univ α (2 : ℝ)).symm,
    Finset.prod_congr rfl fun j _ ↦ hcoord j, Fintype.prod_sum]
  exact (Fintype.sum_equiv (piIicEquiv α) (fun f ↦ ∏ j : Fin d, ((α j).choose (f j).1 : ℝ))
    (fun β ↦ ∏ j : Fin d, ((α j).choose (β.1 j) : ℝ)) fun _ ↦ rfl).symm

section AnisoDomain
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (𝒜 : SolidMatrixAlgebra X H)

private theorem sum_sub_single_add_one {β : Fin d → ℕ} {j : Fin d} (hj : β j ≠ 0) :
    ∑ m : Fin d, ((β - Pi.single j 1 : Fin d → ℕ) m) + 1 = ∑ m : Fin d, β m := by
  have hsub : (β - Pi.single j 1) + Pi.single j 1 = β := by
    ext m; by_cases hm : m = j <;> [subst hm; skip]
    · simp; omega
    · simp [Pi.single_eq_of_ne hm]
  simpa [Finset.sum_add_distrib] using congrArg (fun f : Fin d → ℕ ↦ ∑ m, f m) hsub
private theorem coordDerivations_deriv_apply_mat (j : Fin d)
    (y : ((coordDerivations 𝒜).deriv j).GraphDomain) (k l : X) :
    𝒜.mat (((coordDerivations 𝒜).deriv j) y) k l =
      coordDiffWeight j k l • 𝒜.mat (y : 𝒜.Carrier) k l := by
  have hmem : (y : 𝒜.Carrier) ∈ (coordDerivation 𝒜 j).domain := by
    rw [← coordDerivations_deriv 𝒜 j]; exact y.mem_domain
  have heq : ((coordDerivations 𝒜).deriv j) y = coordDerivation 𝒜 j ⟨(y : 𝒜.Carrier), hmem⟩ := by
    rw [ClosedStarDerivation.coe_apply, ClosedStarDerivation.coe_apply]
    unfold coordDerivations; rfl
  rw [heq, coordDerivation_mat_apply]
private theorem coordDerivations_apply_mat_aux :
    ∀ (n : ℕ) (β : Fin d → ℕ), ∑ j, β j = n →
      ∀ (x : (coordDerivations 𝒜).IterDomain β) (k l : X),
        𝒜.mat ((coordDerivations 𝒜).apply β x) k l =
          multiDiffWeight β k l • 𝒜.mat (x : 𝒜.Carrier) k l
  | 0, β, hn, x, k, l => by
    obtain rfl : β = 0 := funext fun j ↦ Finset.sum_eq_zero_iff.mp hn j (Finset.mem_univ j)
    rw [CommutingClosedStarDerivations.apply_zero, multiDiffWeight_zero, one_smul]
  | n + 1, β, hn, x, k, l => by
    have hβ : β ≠ 0 := fun h ↦ by rw [h] at hn; simp at hn
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
    have ih := coordDerivations_apply_mat_aux n (β - Pi.single j 1)
      (by have := sum_sub_single_add_one hj; omega) (x.restrict fun _ ↦ Nat.sub_le _ _) k l
    rw [CommutingClosedStarDerivations.apply_eq_deriv_sub _ hβ x hj,
      coordDerivations_deriv_apply_mat]
    change coordDiffWeight j k l • 𝒜.mat ((coordDerivations 𝒜).apply (β - Pi.single j 1)
      (x.restrict fun _ ↦ Nat.sub_le _ _)) k l = multiDiffWeight β k l • 𝒜.mat (x : 𝒜.Carrier) k l
    rw [ih, CommutingClosedStarDerivations.IterDomain.val_restrict, smul_smul,
      multiDiffWeight_step hj]
/-- Matrix-entry evaluation of `(coordDerivations 𝒜).apply β`. -/
theorem coordDerivations_apply_mat (β : Fin d → ℕ)
    (x : (coordDerivations 𝒜).IterDomain β) (k l : X) :
    𝒜.mat ((coordDerivations 𝒜).apply β x) k l =
      multiDiffWeight β k l • 𝒜.mat (x : 𝒜.Carrier) k l :=
  coordDerivations_apply_mat_aux 𝒜 (∑ j, β j) β rfl x k l
private theorem mem_coordDerivations_domain_aux :
    ∀ (n : ℕ) (β : Fin d → ℕ), ∑ j, β j = n → ∀ {a : 𝒜.Carrier},
      (∀ γ : Fin d → ℕ, γ ≤ β → ∃ b : 𝒜.Carrier, ∀ k l : X,
        𝒜.mat b k l = multiDiffWeight γ k l • 𝒜.mat a k l) → a ∈ (coordDerivations 𝒜).domain β
  | 0, β, hn, _, _ => by
    obtain rfl : β = 0 := funext fun j ↦ Finset.sum_eq_zero_iff.mp hn j (Finset.mem_univ j)
    rw [CommutingClosedStarDerivations.domain_zero]; exact trivial
  | n + 1, β, hn, a, h => by
    have hβ : β ≠ 0 := fun h0 ↦ by rw [h0] at hn; simp at hn
    refine ((coordDerivations 𝒜).mem_domain_iff_of_ne_zero hβ).mpr fun j hj ↦ ?_
    have hsub : a ∈ (coordDerivations 𝒜).domain (β - Pi.single j 1) :=
      mem_coordDerivations_domain_aux n (β - Pi.single j 1)
        (by have := sum_sub_single_add_one hj; omega)
        fun γ hγ ↦ h γ (hγ.trans fun _ ↦ Nat.sub_le _ _)
    refine ⟨hsub, ?_⟩; rw [coordDerivations_deriv, mem_coordDerivation_domain_iff]
    obtain ⟨b, hb⟩ := h β le_rfl
    exact ⟨b, fun k l ↦ by
      rw [hb k l, coordDerivations_apply_mat 𝒜 (β - Pi.single j 1) ⟨a, hsub⟩ k l,
        smul_smul, multiDiffWeight_step hj]⟩
/-- Characterization of multi-index domain membership for `coordDerivations 𝒜`. -/
theorem mem_coordDerivations_domain_iff (β : Fin d → ℕ) (a : 𝒜.Carrier) :
    a ∈ (coordDerivations 𝒜).domain β ↔ ∀ γ : Fin d → ℕ, γ ≤ β →
      ∃ b : 𝒜.Carrier, ∀ k l : X, 𝒜.mat b k l = multiDiffWeight γ k l • 𝒜.mat a k l := by
  refine ⟨fun ha γ hγ ↦ ?_, mem_coordDerivations_domain_aux 𝒜 (∑ j, β j) β rfl⟩
  have hmem : a ∈ (coordDerivations 𝒜).domain γ := (coordDerivations 𝒜).domain_antitone hγ ha
  exact ⟨(coordDerivations 𝒜).apply γ ⟨a, hmem⟩, coordDerivations_apply_mat 𝒜 γ ⟨a, hmem⟩⟩

private theorem solid_mat (a : 𝒜.Carrier) (M : OpMatrix X H)
    (hM : ∀ k l : X, ‖M k l‖ ≤ ‖𝒜.mat a k l‖) :
    ∃ b : 𝒜.Carrier, (∀ k l : X, 𝒜.mat b k l = M k l) ∧ ‖b‖ ≤ ‖a‖ := by
  obtain ⟨b, hbM, hbnorm⟩ := 𝒜.solid a M fun k l ↦ by rw [← 𝒜.mat_apply]; exact hM k l
  exact ⟨b, fun k l ↦ by rw [𝒜.mat_apply, hbM], hbnorm⟩
private theorem mat_sum_finset {ι : Type*} (s : Finset ι) (f : ι → 𝒜.Carrier) (k l : X) :
    𝒜.mat (∑ i ∈ s, f i) k l = ∑ i ∈ s, 𝒜.mat (f i) k l := by
  classical induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, 𝒜.mat_zero]
  | insert _ _ hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, 𝒜.mat_add, ih]
private theorem exists_aniso_weighted (α : Fin d → ℕ) (x : (coordDerivations 𝒜).IterDomain α) :
    ∃ w : 𝒜.Carrier,
      (∀ k l : X, 𝒜.mat w k l = (anisoFactor α k l : ℂ) • 𝒜.mat (x : 𝒜.Carrier) k l) ∧
      ‖w‖ ≤ (2 : ℝ) ^ (∑ j : Fin d, α j) * ‖x‖ := by
  have hpiece : ∀ β : ↑(Finset.Iic α), ∃ p : 𝒜.Carrier, (∀ k l : X, 𝒜.mat p k l =
        ((∏ j : Fin d, |k.1 j - l.1 j| ^ β.1 j : ℝ) : ℂ) • 𝒜.mat (x : 𝒜.Carrier) k l) ∧
      ‖p‖ ≤ ‖(coordDerivations 𝒜).apply β.1 (x.restrict (Finset.mem_Iic.mp β.2))‖ := fun β ↦
    solid_mat 𝒜 ((coordDerivations 𝒜).apply β.1 (x.restrict (Finset.mem_Iic.mp β.2)))
      (fun k l ↦ ((∏ j : Fin d, |k.1 j - l.1 j| ^ β.1 j : ℝ) : ℂ) • 𝒜.mat (x : 𝒜.Carrier) k l)
      fun k l ↦ by
        rw [coordDerivations_apply_mat, CommutingClosedStarDerivations.IterDomain.val_restrict,
          norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (abs_nonneg _) _),
          norm_multiDiffWeight]
  classical choose p hpmat hpnorm using hpiece
  refine ⟨∑ β : ↑(Finset.Iic α), ((∏ j : Fin d, (α j).choose (β.1 j) : ℕ) : ℂ) • p β,
    fun k l ↦ ?_, (norm_sum_le _ _).trans ?_⟩
  · rw [mat_sum_finset, Finset.sum_congr rfl fun β _ ↦ show
        𝒜.mat (((∏ j : Fin d, (α j).choose (β.1 j) : ℕ) : ℂ) • p β) k l =
          (((∏ j : Fin d, (α j).choose (β.1 j) : ℝ) *
            ∏ j : Fin d, |k.1 j - l.1 j| ^ β.1 j : ℝ) : ℂ) • 𝒜.mat (x : 𝒜.Carrier) k l by
        rw [𝒜.mat_smul, hpmat β k l, smul_smul]; push_cast; rfl,
      ← Finset.sum_smul, ← Complex.ofReal_sum, ← anisoFactor_eq_sum_multiBinom]
  · rw [← sum_prod_choose_eq_two_pow α, Finset.sum_mul]; refine Finset.sum_le_sum fun β _ ↦ ?_
    rw [norm_smul, Complex.norm_natCast, show ((∏ j : Fin d, (α j).choose (β.1 j) : ℕ) : ℝ) =
      ∏ j : Fin d, ((α j).choose (β.1 j) : ℝ) by push_cast; rfl]
    exact mul_le_mul_of_nonneg_left ((hpnorm β).trans
      (CommutingClosedStarDerivations.IterDomain.norm_apply_le x (Finset.mem_Iic.mp β.2)))
      (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
/-- Equivalence between `a ∈ D(δ^α)` and membership of `[anisoFactor α k l • A_{k,l}]` in `𝒜`. -/
theorem mem_iterDomain_iff_anisoDecay (α : Fin d → ℕ) (a : 𝒜.Carrier) :
    a ∈ (coordDerivations 𝒜).domain α ↔ ∃ w : 𝒜.Carrier, ∀ k l : X,
      𝒜.mat w k l = (anisoFactor α k l : ℂ) • 𝒜.mat a k l := by
  refine ⟨fun ha ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · obtain ⟨w, hw, _⟩ := exists_aniso_weighted 𝒜 α ⟨a, ha⟩; exact ⟨w, hw⟩
  · rw [mem_coordDerivations_domain_iff]; intro γ hγ
    obtain ⟨b, hbM, _⟩ := solid_mat 𝒜 w
      (fun k l ↦ multiDiffWeight γ k l • 𝒜.mat a k l) fun k l ↦ by
        rw [hw k l, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (anisoFactor_nonneg α k l), norm_multiDiffWeight]
        exact mul_le_mul_of_nonneg_right (prod_abs_sub_le_anisoFactor hγ k l) (norm_nonneg _)
    exact ⟨b, hbM⟩
end AnisoDomain
end MultiIndexAnisotropic

section AnisotropicAlgebra
variable {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Underlying carrier `D(δ^α)` of the anisotropic matrix algebra. -/
abbrev AnisotropicCarrier (𝒜 : SolidMatrixAlgebra X H) (α : Fin d → ℕ) : Type _ :=
  (coordDerivations 𝒜).IterDomain α
/-- Canonical unital `⋆`-algebra embedding of `AnisotropicCarrier 𝒜 α` into `B(ℓ²(X; H))`. -/
def anisotropicToOp (𝒜 : SolidMatrixAlgebra X H) (α : Fin d → ℕ) :
    AnisotropicCarrier 𝒜 α →⋆ₐ[ℂ] BoundedHilbertSeqOp X H :=
  𝒜.toOp.comp ((coordDerivations 𝒜).valStarAlgHom α)
/-- Definitional unfolding of `anisotropicToOp`. -/
theorem anisotropicToOp_def (𝒜 : SolidMatrixAlgebra X H) (α : Fin d → ℕ) :
    anisotropicToOp 𝒜 α = 𝒜.toOp.comp ((coordDerivations 𝒜).valStarAlgHom α) := by
  rw [anisotropicToOp]
/-- Pointwise evaluation of `anisotropicToOp`. -/
@[simp, grind =] theorem anisotropicToOp_apply (𝒜 : SolidMatrixAlgebra X H) (α : Fin d → ℕ)
    (x : AnisotropicCarrier 𝒜 α) : anisotropicToOp 𝒜 α x = 𝒜.toOp (x : 𝒜.Carrier) := by
  rw [anisotropicToOp_def, StarAlgHom.comp_apply,
    CommutingClosedStarDerivations.valStarAlgHom_apply]
private theorem anisotropicToOp_injective (𝒜 : SolidMatrixAlgebra X H) (α : Fin d → ℕ) :
    Function.Injective (anisotropicToOp 𝒜 α) := fun x y hxy ↦
  CommutingClosedStarDerivations.IterDomain.val_injective (𝒜.toOp_injective
    ((anisotropicToOp_apply 𝒜 α x).symm.trans (hxy.trans (anisotropicToOp_apply 𝒜 α y))))
/-- Solid unital Banach `⋆`-algebra of anisotropically decaying matrices over `𝒜`. -/
def AnisotropicSolidAlgebra (𝒜 : SolidMatrixAlgebra X H) (α : Fin d → ℕ) :
    SolidMatrixAlgebra X H where
  Carrier := AnisotropicCarrier 𝒜 α; toOp := anisotropicToOp 𝒜 α
  toOp_injective := anisotropicToOp_injective 𝒜 α
  toOp_continuous := by
    rw [show (anisotropicToOp 𝒜 α : AnisotropicCarrier 𝒜 α → BoundedHilbertSeqOp X H) =
      𝒜.toOp ∘ fun x : AnisotropicCarrier 𝒜 α ↦ (x : 𝒜.Carrier) from
      funext fun x ↦ anisotropicToOp_apply 𝒜 α x]
    exact 𝒜.toOp_continuous.comp (CommutingClosedStarDerivations.IterDomain.continuous_val _ _)
  solid a M hM := by
    have hM' : ∀ k l : X, ‖M k l‖ ≤ ‖𝒜.mat (a : 𝒜.Carrier) k l‖ := fun k l ↦ by
      simpa [𝒜.mat_apply, anisotropicToOp_apply] using hM k l
    obtain ⟨b₀, hb₀_mat, _⟩ := solid_mat 𝒜 (a : 𝒜.Carrier) M hM'
    have hpieces : ∀ γ : Fin d → ℕ, γ ≤ α → ∃ bγ : 𝒜.Carrier,
        (∀ k l : X, 𝒜.mat bγ k l = multiDiffWeight γ k l • 𝒜.mat b₀ k l) ∧
        ∀ hγ' : γ ≤ α, ‖bγ‖ ≤ ‖(coordDerivations 𝒜).apply γ (a.restrict hγ')‖ := fun γ hγ ↦ by
      obtain ⟨bγ, hbγM, hbγnorm⟩ := solid_mat 𝒜
        ((coordDerivations 𝒜).apply γ (a.restrict hγ)) (fun k l ↦ multiDiffWeight γ k l • M k l)
        fun k l ↦ by
          rw [coordDerivations_apply_mat,
            CommutingClosedStarDerivations.IterDomain.val_restrict, norm_smul, norm_smul]
          exact mul_le_mul_of_nonneg_left (hM' k l) (norm_nonneg _)
      refine ⟨bγ, fun k l ↦ by rw [hbγM k l, hb₀_mat k l], fun hγ' ↦ ?_⟩
      rwa [← (CommutingClosedStarDerivations.IterDomain.val_injective (by simp) :
        a.restrict hγ = a.restrict hγ')]
    have hb₀_mem : b₀ ∈ (coordDerivations 𝒜).domain α :=
      (mem_coordDerivations_domain_iff 𝒜 α b₀).mpr fun γ hγ ↦ by
        obtain ⟨bγ, hbγ, _⟩ := hpieces γ hγ; exact ⟨bγ, hbγ⟩
    refine ⟨⟨b₀, hb₀_mem⟩, funext fun k ↦ funext fun l ↦ ?_, ?_⟩
    · rw [anisotropicToOp_apply]; change InnerProductSpace.opMatrix (𝒜.toOp b₀) k l = M k l
      rw [← 𝒜.mat_apply, hb₀_mat k l]
    · rw [CommutingClosedStarDerivations.IterDomain.norm_def,
        CommutingClosedStarDerivations.IterDomain.norm_def]
      refine Finset.sum_le_sum fun β _ ↦ ?_; have hβle : β.1 ≤ α := Finset.mem_Iic.mp β.2
      obtain ⟨bβ, hbβmat, hbβnorm⟩ := hpieces β.1 hβle
      have heq : (coordDerivations 𝒜).apply β.1
          ((⟨b₀, hb₀_mem⟩ : (coordDerivations 𝒜).IterDomain α).restrict hβle) = bβ :=
        𝒜.ext fun k l ↦ by rw [coordDerivations_apply_mat,
          CommutingClosedStarDerivations.IterDomain.val_restrict, hbβmat k l]
      exact mul_le_mul_of_nonneg_left (heq ▸ hbβnorm hβle) (Nat.cast_nonneg _)

/-- Membership characterization for `(AnisotropicSolidAlgebra 𝒜 α).toStarSubalgebra`. -/
theorem mem_anisotropicSolidAlgebra_iff (𝒜 : SolidMatrixAlgebra X H) (α : Fin d → ℕ)
    (T : BoundedHilbertSeqOp X H) :
    T ∈ (AnisotropicSolidAlgebra 𝒜 α).toStarSubalgebra ↔
      ∃ a : 𝒜.Carrier, 𝒜.toOp a = T ∧
        ∃ w : 𝒜.Carrier, ∀ k l : X,
          𝒜.mat w k l = (anisoFactor α k l : ℂ) • 𝒜.mat a k l := by
  rw [(AnisotropicSolidAlgebra 𝒜 α).mem_toStarSubalgebra_iff]
  unfold AnisotropicSolidAlgebra
  simp only [anisotropicToOp_apply]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.1, rfl, (mem_iterDomain_iff_anisoDecay 𝒜 α a.1).mp a.2⟩
  · rintro ⟨a, rfl, hw⟩
    exact ⟨⟨a, (mem_iterDomain_iff_anisoDecay 𝒜 α a).mpr hw⟩, rfl⟩

/-- Symmetry of `AnisotropicSolidAlgebra 𝒜 α` when `𝒜` is a Wiener pair. -/
theorem anisotropicSolidAlgebra_isSymmetric (𝒜 : SolidMatrixAlgebra X H)
    (hW : IsWienerPair 𝒜.toOp.toAlgHom) (α : Fin d → ℕ) :
    IsSymmetricStarAlgebra (AnisotropicSolidAlgebra 𝒜 α).Carrier := by
  have : IsSymmetricStarAlgebra 𝒜.Carrier := 𝒜.isSymmetricStarAlgebra_of_isWienerPair hW
  unfold AnisotropicSolidAlgebra
  infer_instance

section LeftRegularNorm
variable (𝒜 : SolidMatrixAlgebra X H) (α : Fin d → ℕ)

private theorem restrict_eq {β : Fin d → ℕ} (hβ : β ≤ α) {x : AnisotropicCarrier 𝒜 α}
    {y : (coordDerivations 𝒜).IterDomain β} (h : (x : 𝒜.Carrier) = (y : 𝒜.Carrier)) :
    x.restrict hβ = y := CommutingClosedStarDerivations.IterDomain.val_injective (by simp [h])
/-- Unweighted graph norm `∑_{β ≤ α} ‖δ^β a‖_𝒜`. -/
def unweightedGraphNorm (x : AnisotropicCarrier 𝒜 α) : ℝ :=
  ∑ β : ↑(Finset.Iic α), ‖(coordDerivations 𝒜).apply β.1 (x.restrict (Finset.mem_Iic.mp β.2))‖
/-- Definitional unfolding of `unweightedGraphNorm`. -/
theorem unweightedGraphNorm_def (x : AnisotropicCarrier 𝒜 α) :
    unweightedGraphNorm 𝒜 α x = ∑ β : ↑(Finset.Iic α),
      ‖(coordDerivations 𝒜).apply β.1 (x.restrict (Finset.mem_Iic.mp β.2))‖ := by
  rw [unweightedGraphNorm]
/-- Nonnegativity of `unweightedGraphNorm`. -/
theorem unweightedGraphNorm_nonneg (x : AnisotropicCarrier 𝒜 α) :
    0 ≤ unweightedGraphNorm 𝒜 α x := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
/-- Vanishing of `unweightedGraphNorm` at `0`. -/
@[simp, grind =] theorem unweightedGraphNorm_zero : unweightedGraphNorm 𝒜 α 0 = 0 := by
  rw [unweightedGraphNorm_def]; exact Finset.sum_eq_zero fun β _ ↦ by
    rw [restrict_eq 𝒜 α (Finset.mem_Iic.mp β.2) (y := 0) rfl, map_zero, norm_zero]
/-- Subadditivity of `unweightedGraphNorm`. -/
theorem unweightedGraphNorm_add_le (x y : AnisotropicCarrier 𝒜 α) :
    unweightedGraphNorm 𝒜 α (x + y) ≤ unweightedGraphNorm 𝒜 α x + unweightedGraphNorm 𝒜 α y := by
  simp only [unweightedGraphNorm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [restrict_eq 𝒜 α (Finset.mem_Iic.mp β.2)
    (y := x.restrict (Finset.mem_Iic.mp β.2) + y.restrict (Finset.mem_Iic.mp β.2)) (by simp),
    map_add]; exact norm_add_le _ _
/-- Absolute homogeneity of `unweightedGraphNorm`. -/
theorem unweightedGraphNorm_smul (c : ℂ) (x : AnisotropicCarrier 𝒜 α) :
    unweightedGraphNorm 𝒜 α (c • x) = ‖c‖ * unweightedGraphNorm 𝒜 α x := by
  simp only [unweightedGraphNorm_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [restrict_eq 𝒜 α (Finset.mem_Iic.mp β.2)
    (y := c • x.restrict (Finset.mem_Iic.mp β.2)) (by simp), map_smul, norm_smul]
/-- Star invariance of `unweightedGraphNorm`. -/
@[simp, grind =] theorem unweightedGraphNorm_star (x : AnisotropicCarrier 𝒜 α) :
    unweightedGraphNorm 𝒜 α (star x) = unweightedGraphNorm 𝒜 α x := by
  simp only [unweightedGraphNorm_def]; refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [restrict_eq 𝒜 α (Finset.mem_Iic.mp β.2)
    (y := star (x.restrict (Finset.mem_Iic.mp β.2))) (by simp),
    (coordDerivations 𝒜).apply_star, norm_star]
/-- Value of `unweightedGraphNorm` at `1`. -/
@[simp, grind =] theorem unweightedGraphNorm_one :
    unweightedGraphNorm 𝒜 α 1 = ‖(1 : 𝒜.Carrier)‖ := by
  rw [unweightedGraphNorm_def, ← Finset.add_sum_erase _ _
    (Finset.mem_univ (⟨0, Finset.mem_Iic.mpr bot_le⟩ : ↑(Finset.Iic α))),
    Finset.sum_eq_zero fun β hβ ↦ by
      rw [restrict_eq 𝒜 α (Finset.mem_Iic.mp β.2) (y := 1) rfl, (coordDerivations 𝒜).apply_one,
        ite_eq_right_iff.mpr fun h ↦
          absurd (Subtype.ext h) (Finset.mem_erase.mp hβ).1, norm_zero],
    add_zero, restrict_eq 𝒜 α bot_le (y := 1) rfl, (coordDerivations 𝒜).apply_zero]; rfl
/-- Domination `unweightedGraphNorm 𝒜 α x ≤ ‖x‖` by the binomial graph norm. -/
theorem unweightedGraphNorm_le_norm (x : AnisotropicCarrier 𝒜 α) :
    unweightedGraphNorm 𝒜 α x ≤ ‖x‖ := by
  rw [unweightedGraphNorm_def, CommutingClosedStarDerivations.IterDomain.norm_def]
  refine Finset.sum_le_sum fun β _ ↦ le_mul_of_one_le_left (norm_nonneg _) ?_
  exact_mod_cast Nat.succ_le_of_lt (multiBinom_pos (Finset.mem_Iic.mp β.2))
private def binomSumConst (α : Fin d → ℕ) : ℝ := ∑ β : ↑(Finset.Iic α), (multiBinom α β.1 : ℝ)
private theorem binomSumConst_pos (α : Fin d → ℕ) : 0 < binomSumConst α :=
  let z : ↑(Finset.Iic α) := ⟨0, Finset.mem_Iic.mpr bot_le⟩
  lt_of_lt_of_le (by simp [z, multiBinom_zero_right])
    (Finset.single_le_sum (f := fun γ : ↑(Finset.Iic α) ↦ (multiBinom α γ.1 : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ z))
/-- Domination of the binomial graph norm by a constant multiple of `unweightedGraphNorm`. -/
theorem norm_le_const_mul_unweightedGraphNorm (x : AnisotropicCarrier 𝒜 α) :
    ‖x‖ ≤ (∑ β : ↑(Finset.Iic α), (multiBinom α β.1 : ℝ)) * unweightedGraphNorm 𝒜 α x := by
  rw [CommutingClosedStarDerivations.IterDomain.norm_def, unweightedGraphNorm_def, Finset.mul_sum]
  exact Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := fun γ : ↑(Finset.Iic α) ↦ (multiBinom α γ.1 : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ β)) (norm_nonneg _)
/-- Definiteness of `unweightedGraphNorm`. -/
theorem unweightedGraphNorm_eq_zero_iff (x : AnisotropicCarrier 𝒜 α) :
    unweightedGraphNorm 𝒜 α x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ norm_eq_zero.mp ?_, fun hx ↦ hx ▸ unweightedGraphNorm_zero 𝒜 α⟩
  have hle := norm_le_const_mul_unweightedGraphNorm 𝒜 α x
  rw [hx, mul_zero] at hle; exact le_antisymm hle (norm_nonneg _)
/-- Bilateral norm comparison between the graph norms and the anisotropically weighted norm. -/
theorem anisoDecay_norm_bounds (x : AnisotropicCarrier 𝒜 α) {w : 𝒜.Carrier}
    (hw : ∀ k l : X, 𝒜.mat w k l = (anisoFactor α k l : ℂ) • 𝒜.mat (x : 𝒜.Carrier) k l) :
    unweightedGraphNorm 𝒜 α x ≤ (Finset.Iic α).card * ‖w‖ ∧
      ‖x‖ ≤ (∑ β : ↑(Finset.Iic α), (multiBinom α β.1 : ℝ)) * ‖w‖ ∧
      ‖w‖ ≤ (2 : ℝ) ^ (∑ j : Fin d, α j) * ‖x‖ := by
  have hdom : ∀ β : ↑(Finset.Iic α),
      ‖(coordDerivations 𝒜).apply β.1 (x.restrict (Finset.mem_Iic.mp β.2))‖ ≤ ‖w‖ := fun β ↦
    𝒜.norm_le_of_mat_norm_le fun k l ↦ by
      rw [coordDerivations_apply_mat, CommutingClosedStarDerivations.IterDomain.val_restrict,
        hw k l, norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (anisoFactor_nonneg α k l), norm_multiDiffWeight]
      exact mul_le_mul_of_nonneg_right
        (prod_abs_sub_le_anisoFactor (Finset.mem_Iic.mp β.2) k l) (norm_nonneg _)
  obtain ⟨w', hw', hw'_norm⟩ := exists_aniso_weighted 𝒜 α x
  have hww' : w = w' := 𝒜.ext fun k l ↦ by rw [hw k l, hw' k l]
  refine ⟨?_, ?_, hww' ▸ hw'_norm⟩
  · rw [unweightedGraphNorm_def]; exact (Finset.sum_le_sum fun β _ ↦ hdom β).trans_eq (by simp)
  · rw [CommutingClosedStarDerivations.IterDomain.norm_def, Finset.sum_mul]
    exact Finset.sum_le_sum fun β _ ↦ mul_le_mul_of_nonneg_left (hdom β) (Nat.cast_nonneg _)
/-- Left-regular operator norm associated to `unweightedGraphNorm`. -/
def eqnorm (x : AnisotropicCarrier 𝒜 α) : ℝ :=
  sSup {r : ℝ | ∃ y : AnisotropicCarrier 𝒜 α,
    unweightedGraphNorm 𝒜 α y = 1 ∧ r = unweightedGraphNorm 𝒜 α (x * y)}
/-- Definitional unfolding of `eqnorm`. -/
theorem eqnorm_def (x : AnisotropicCarrier 𝒜 α) :
    eqnorm 𝒜 α x = sSup {r : ℝ | ∃ y : AnisotropicCarrier 𝒜 α,
      unweightedGraphNorm 𝒜 α y = 1 ∧ r = unweightedGraphNorm 𝒜 α (x * y)} := by rw [eqnorm]
/-- Nonnegativity of `eqnorm`. -/
theorem eqnorm_nonneg (x : AnisotropicCarrier 𝒜 α) : 0 ≤ eqnorm 𝒜 α x := by
  rw [eqnorm_def]; exact Real.sSup_nonneg fun _ ⟨y, _, hy⟩ ↦ hy ▸ unweightedGraphNorm_nonneg 𝒜 α _
private theorem prod_unweighted_le (x y : AnisotropicCarrier 𝒜 α)
    (hy : unweightedGraphNorm 𝒜 α y = 1) :
    unweightedGraphNorm 𝒜 α (x * y) ≤ binomSumConst α * ‖x‖ :=
  (unweightedGraphNorm_le_norm 𝒜 α (x * y)).trans ((norm_mul_le x y).trans
    ((mul_le_mul_of_nonneg_left (norm_le_const_mul_unweightedGraphNorm 𝒜 α y)
      (norm_nonneg x)).trans_eq (by rw [hy, mul_one, mul_comm]; rfl)))
private theorem eqnorm_bddAbove (x : AnisotropicCarrier 𝒜 α) :
    BddAbove {r : ℝ | ∃ y : AnisotropicCarrier 𝒜 α,
      unweightedGraphNorm 𝒜 α y = 1 ∧ r = unweightedGraphNorm 𝒜 α (x * y)} :=
  ⟨binomSumConst α * ‖x‖, fun _ ⟨_, hy, hr⟩ ↦ hr ▸ prod_unweighted_le 𝒜 α x _ hy⟩
/-- Upper bound on `eqnorm` in terms of the binomial graph norm. -/
theorem eqnorm_le_const_mul_norm (x : AnisotropicCarrier 𝒜 α) :
    eqnorm 𝒜 α x ≤ (∑ β : ↑(Finset.Iic α), (multiBinom α β.1 : ℝ)) * ‖x‖ := by
  rw [eqnorm_def]; exact Real.sSup_le (fun _ ⟨_, hy, hr⟩ ↦ hr ▸ prod_unweighted_le 𝒜 α x _ hy)
    (mul_nonneg (binomSumConst_pos α).le (norm_nonneg x))
/-- Vanishing of `eqnorm` at `0`. -/
@[simp, grind =] theorem eqnorm_zero : eqnorm 𝒜 α 0 = 0 := by
  have hle := eqnorm_le_const_mul_norm 𝒜 α 0
  rw [norm_zero, mul_zero] at hle; exact le_antisymm hle (eqnorm_nonneg 𝒜 α 0)
/-- Triangle inequality for `eqnorm`. -/
theorem eqnorm_add_le (x z : AnisotropicCarrier 𝒜 α) :
    eqnorm 𝒜 α (x + z) ≤ eqnorm 𝒜 α x + eqnorm 𝒜 α z := by
  rw [eqnorm_def]; refine Real.sSup_le (fun _ ⟨y, hy, hr⟩ ↦ ?_)
    (add_nonneg (eqnorm_nonneg 𝒜 α x) (eqnorm_nonneg 𝒜 α z))
  rw [hr, add_mul]; refine (unweightedGraphNorm_add_le 𝒜 α (x * y) (z * y)).trans
    (add_le_add ?_ ?_) <;> (rw [eqnorm_def]; exact le_csSup (eqnorm_bddAbove 𝒜 α _) ⟨y, hy, rfl⟩)
private theorem eqnorm_smul_le (c : ℂ) (x : AnisotropicCarrier 𝒜 α) :
    eqnorm 𝒜 α (c • x) ≤ ‖c‖ * eqnorm 𝒜 α x := by
  rw [eqnorm_def]; refine Real.sSup_le (fun _ ⟨y, hy, hr⟩ ↦ ?_)
    (mul_nonneg (norm_nonneg c) (eqnorm_nonneg 𝒜 α x))
  rw [hr, smul_mul_assoc, unweightedGraphNorm_smul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg c)
  rw [eqnorm_def]; exact le_csSup (eqnorm_bddAbove 𝒜 α x) ⟨y, hy, rfl⟩
/-- Absolute homogeneity of `eqnorm`. -/
theorem eqnorm_smul (c : ℂ) (x : AnisotropicCarrier 𝒜 α) :
    eqnorm 𝒜 α (c • x) = ‖c‖ * eqnorm 𝒜 α x := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, norm_zero, zero_mul, eqnorm_zero]
  · refine le_antisymm (eqnorm_smul_le 𝒜 α c x) ?_
    have hinv := eqnorm_smul_le 𝒜 α c⁻¹ (c • x); rw [inv_smul_smul₀ hc, norm_inv] at hinv
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hmul := mul_le_mul_of_nonneg_left hinv hc_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul] at hmul
/-- Submultiplicativity `eqnorm (x * z) ≤ eqnorm x * eqnorm z` with constant `1`. -/
theorem eqnorm_mul_le (x z : AnisotropicCarrier 𝒜 α) :
    eqnorm 𝒜 α (x * z) ≤ eqnorm 𝒜 α x * eqnorm 𝒜 α z := by
  rw [eqnorm_def]; refine Real.sSup_le (fun _ ⟨y, hy, hr⟩ ↦ ?_)
    (mul_nonneg (eqnorm_nonneg 𝒜 α x) (eqnorm_nonneg 𝒜 α z))
  rw [hr, mul_assoc]; by_cases hzy : z * y = 0
  · rw [hzy, mul_zero, unweightedGraphNorm_zero]
    exact mul_nonneg (eqnorm_nonneg 𝒜 α x) (eqnorm_nonneg 𝒜 α z)
  · set t := unweightedGraphNorm 𝒜 α (z * y)
    have ht_pos : 0 < t := lt_of_le_of_ne (unweightedGraphNorm_nonneg 𝒜 α _)
      (Ne.symm fun h0 ↦ hzy ((unweightedGraphNorm_eq_zero_iff 𝒜 α _).mp h0))
    let w : AnisotropicCarrier 𝒜 α := ((t⁻¹ : ℝ) : ℂ) • (z * y)
    have hw1 : unweightedGraphNorm 𝒜 α w = 1 := by
      rw [unweightedGraphNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos), inv_mul_cancel₀ ht_pos.ne']
    have hxw : unweightedGraphNorm 𝒜 α (x * w) ≤ eqnorm 𝒜 α x := by
      rw [eqnorm_def]; exact le_csSup (eqnorm_bddAbove 𝒜 α x) ⟨w, hw1, rfl⟩
    have hzy_le : t ≤ eqnorm 𝒜 α z := by
      rw [eqnorm_def]; exact le_csSup (eqnorm_bddAbove 𝒜 α z) ⟨y, hy, rfl⟩
    rw [show unweightedGraphNorm 𝒜 α (x * (z * y)) = unweightedGraphNorm 𝒜 α (x * w) * t from by
      rw [show x * w = ((t⁻¹ : ℝ) : ℂ) • (x * (z * y)) from mul_smul_comm _ _ _,
        unweightedGraphNorm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr ht_pos)]; field_simp [ht_pos.ne']]
    exact mul_le_mul hxw hzy_le ht_pos.le (eqnorm_nonneg 𝒜 α x)

section NontrivialEqnorm
variable [Nontrivial 𝒜.Carrier]

private theorem unit_vec_unweighted :
    unweightedGraphNorm 𝒜 α (((‖(1 : 𝒜.Carrier)‖⁻¹ : ℝ) : ℂ) • 1) = 1 := by
  have h1 : 0 < ‖(1 : 𝒜.Carrier)‖ := norm_pos_iff.mpr one_ne_zero
  rw [unweightedGraphNorm_smul, unweightedGraphNorm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr h1), inv_mul_cancel₀ h1.ne']
/-- Normalization `eqnorm 𝒜 α 1 = 1` on nontrivial carriers. -/
theorem eqnorm_one : eqnorm 𝒜 α 1 = 1 := by
  rw [eqnorm_def]; have hy₀ := unit_vec_unweighted 𝒜 α
  rw [show {r : ℝ | ∃ y : AnisotropicCarrier 𝒜 α,
      unweightedGraphNorm 𝒜 α y = 1 ∧ r = unweightedGraphNorm 𝒜 α (1 * y)} = {1} from by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, one_mul]
    exact ⟨fun ⟨_, hy, hr⟩ ↦ hr ▸ hy, fun hr ↦ ⟨_, hy₀, hr.trans hy₀.symm⟩⟩, csSup_singleton]
/-- Lower bound `‖(1 : 𝒜.Carrier)‖⁻¹ * unweightedGraphNorm 𝒜 α x ≤ eqnorm 𝒜 α x`. -/
theorem unweightedGraphNorm_div_one_le_eqnorm (x : AnisotropicCarrier 𝒜 α) :
    ‖(1 : 𝒜.Carrier)‖⁻¹ * unweightedGraphNorm 𝒜 α x ≤ eqnorm 𝒜 α x := by
  rw [eqnorm_def]
  refine le_trans ?_ (le_csSup (eqnorm_bddAbove 𝒜 α x) ⟨_, unit_vec_unweighted 𝒜 α, rfl⟩)
  rw [mul_smul_comm, mul_one, unweightedGraphNorm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (one_ne_zero : (1 : 𝒜.Carrier) ≠ 0)))]
/-- Bilateral norm equivalence between the binomial graph norm and `eqnorm 𝒜 α`. -/
theorem eqnorm_equiv_norm (x : AnisotropicCarrier 𝒜 α) :
    (‖(1 : 𝒜.Carrier)‖ * (∑ β : ↑(Finset.Iic α), (multiBinom α β.1 : ℝ)))⁻¹ * ‖x‖ ≤
      eqnorm 𝒜 α x ∧
    eqnorm 𝒜 α x ≤ (∑ β : ↑(Finset.Iic α), (multiBinom α β.1 : ℝ)) * ‖x‖ :=
  ⟨calc (‖(1 : 𝒜.Carrier)‖ * binomSumConst α)⁻¹ * ‖x‖
      = ‖(1 : 𝒜.Carrier)‖⁻¹ * ((binomSumConst α)⁻¹ * ‖x‖) := by rw [mul_inv, mul_assoc]
    _ ≤ ‖(1 : 𝒜.Carrier)‖⁻¹ * unweightedGraphNorm 𝒜 α x :=
        mul_le_mul_of_nonneg_left ((inv_mul_le_iff₀ (binomSumConst_pos α)).mpr
          (norm_le_const_mul_unweightedGraphNorm 𝒜 α x))
          (inv_pos.mpr (norm_pos_iff.mpr (one_ne_zero : (1 : 𝒜.Carrier) ≠ 0))).le
    _ ≤ eqnorm 𝒜 α x := unweightedGraphNorm_div_one_le_eqnorm 𝒜 α x,
    eqnorm_le_const_mul_norm 𝒜 α x⟩
/-- Definiteness of `eqnorm`. -/
theorem eqnorm_eq_zero_iff (x : AnisotropicCarrier 𝒜 α) : eqnorm 𝒜 α x = 0 ↔ x = 0 :=
  ⟨fun hx ↦ norm_eq_zero.mp (le_antisymm
    (nonpos_of_mul_nonpos_right (hx ▸ (eqnorm_equiv_norm 𝒜 α x).1)
      (inv_pos.mpr (mul_pos (norm_pos_iff.mpr one_ne_zero) (binomSumConst_pos α))))
    (norm_nonneg _)), fun hx ↦ hx ▸ eqnorm_zero 𝒜 α⟩
/-- Continuity bound for the `⋆`-involution with respect to `eqnorm`. -/
theorem eqnorm_star_le (x : AnisotropicCarrier 𝒜 α) :
    eqnorm 𝒜 α (star x) ≤
      ‖(1 : 𝒜.Carrier)‖ * (∑ β : ↑(Finset.Iic α), (multiBinom α β.1 : ℝ)) ^ 2 * eqnorm 𝒜 α x := by
  have h1_pos : 0 < ‖(1 : 𝒜.Carrier)‖ := norm_pos_iff.mpr one_ne_zero
  have hc_pos := binomSumConst_pos α
  have hug : unweightedGraphNorm 𝒜 α x ≤ ‖(1 : 𝒜.Carrier)‖ * eqnorm 𝒜 α x := by
    have h := mul_le_mul_of_nonneg_left (unweightedGraphNorm_div_one_le_eqnorm 𝒜 α x) h1_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ h1_pos.ne', one_mul] at h
  calc eqnorm 𝒜 α (star x) ≤ binomSumConst α * ‖star x‖ := eqnorm_le_const_mul_norm 𝒜 α _
    _ = binomSumConst α * ‖x‖ := by rw [norm_star]
    _ ≤ binomSumConst α * (binomSumConst α * unweightedGraphNorm 𝒜 α x) :=
        mul_le_mul_of_nonneg_left (norm_le_const_mul_unweightedGraphNorm 𝒜 α x) hc_pos.le
    _ ≤ binomSumConst α * (binomSumConst α * (‖(1 : 𝒜.Carrier)‖ * eqnorm 𝒜 α x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hug hc_pos.le) hc_pos.le
    _ = ‖(1 : 𝒜.Carrier)‖ * binomSumConst α ^ 2 * eqnorm 𝒜 α x := by ring
end NontrivialEqnorm
end LeftRegularNorm

private theorem anisotropicToOp_isWienerPair (𝒜 : SolidMatrixAlgebra X H)
    (hW : IsWienerPair 𝒜.toOp.toAlgHom) (α : Fin d → ℕ) :
    IsWienerPair (anisotropicToOp 𝒜 α).toAlgHom := by
  have : IsSymmetricStarAlgebra 𝒜.Carrier := 𝒜.isSymmetricStarAlgebra_of_isWienerPair hW
  rw [anisotropicToOp_def]; exact hW.comp (commuting_derivations_inverseClosed _ α).1
/-- Wiener-pair, symmetry, spectral-invariance, and anisotropic-decay theorem for
`AnisotropicSolidAlgebra 𝒜 α`. -/
theorem anisotropicA (𝒜 : SolidMatrixAlgebra X H) (hW : IsWienerPair 𝒜.toOp.toAlgHom)
    (α : Fin d → ℕ) :
    IsWienerPair (AnisotropicSolidAlgebra 𝒜 α).toOp.toAlgHom ∧
      IsSymmetricStarAlgebra (AnisotropicSolidAlgebra 𝒜 α).Carrier ∧
      (∀ a : (AnisotropicSolidAlgebra 𝒜 α).Carrier,
        spectrum ℂ ((AnisotropicSolidAlgebra 𝒜 α).toOp a) = spectrum ℂ a) ∧
      (∀ a : 𝒜.Carrier, a ∈ (coordDerivations 𝒜).domain α ↔
        ∃ w : 𝒜.Carrier, ∀ k l : X,
          𝒜.mat w k l = (anisoFactor α k l : ℂ) • 𝒜.mat a k l) := by
  have : IsSymmetricStarAlgebra 𝒜.Carrier := 𝒜.isSymmetricStarAlgebra_of_isWienerPair hW
  have hcomm := commuting_derivations_inverseClosed (coordDerivations 𝒜) α
  have hWiener : IsWienerPair (AnisotropicSolidAlgebra 𝒜 α).toOp.toAlgHom := by
    unfold AnisotropicSolidAlgebra; exact anisotropicToOp_isWienerPair 𝒜 hW α
  have hsym : IsSymmetricStarAlgebra (AnisotropicSolidAlgebra 𝒜 α).Carrier := by
    unfold AnisotropicSolidAlgebra; exact hcomm.2.1
  exact ⟨hWiener, hsym, ((isWienerPair_iff_spectrum_eq _).mp hWiener).2,
    mem_iterDomain_iff_anisoDecay 𝒜 α⟩
/-- Inversion stability in `B(ℓ²(X; H))` for `AnisotropicSolidAlgebra 𝒜 α`. -/
theorem anisotropicA_inv_mem (𝒜 : SolidMatrixAlgebra X H) (hW : IsWienerPair 𝒜.toOp.toAlgHom)
    (α : Fin d → ℕ) (a : (AnisotropicSolidAlgebra 𝒜 α).Carrier)
    (hu : IsUnit ((AnisotropicSolidAlgebra 𝒜 α).toOp a)) : IsUnit a :=
  ((isWienerPair_iff _).mp (anisotropicA 𝒜 hW α).1).2 a hu

end AnisotropicAlgebra
end Papers.arxiv_2407_16416
