module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v2), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01634.TriangularPBW

import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Multiset.Sort
import TauCeti.Data.Finsupp.Multiset

/-!
# Negative-Part Polynomial Projection, Derivations, and $I^a(\lambda)$ Invariance

Connects polynomial derivations on `MvPolynomial PosRoot K` to triangular PBW leading monomials in
`UniversalEnvelopingAlgebra K L` and proves top-degree pure-$\mathfrak{n}^-$ projection from
`definingIdeal b lam ∩ pbwFiltration K L d` into `pbwDegenerateIdeal b D.negBasis lam` together with
Borel-derivation invariance of $I_\lambda$ and $I^a(\lambda)$.

## Main declarations

* `Papers.arxiv_2401_01634.liftFromNegPoly` / `projToNegPoly`: polynomial embedding and
  projection between `MvPolynomial PosRoot K` and `MvPolynomial (TriangularPBWIndex PosRoot n) K`,
  transporting `degRevLex` leading degrees and leading coefficients (`degRevLex_liftFromNegPoly`).
* `Papers.arxiv_2401_01634.negDeriv`: polynomial derivation on `MvPolynomial PosRoot K` induced by
  the $\mathfrak{n}^-$-projection of $\mathrm{ad}(x)$, intertwined with `lieDerivPure`.
* `Papers.arxiv_2401_01634.projToNegPoly_homogeneousComponent_mem_pbwDegenerateIdeal`: top-degree
  pure-$\mathfrak{n}^-$ projection from $I_\lambda \cap U(\mathfrak{g})_d$ into $I^a(\lambda)$.
* `Papers.arxiv_2401_01634.negDeriv_mem_pbwDegenerateIdeal_of_mem_borelSubalgebra`: invariance of
  $I^a(\lambda)$ under `negDeriv D y` for all $y \in \mathfrak{b}$.

## Source correspondence

* Sections 2.1–2.2 and Section 3 of `arXiv:2401.01634v2`, verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open MvPolynomial (monomial homogeneousComponent IsHomogeneous lcoeff
  homogeneousComponent_isHomogeneous homogeneousComponent_eq_self homogeneousComponent_of_mem
  isHomogeneous_monomial)
open TauCeti (irreducibleQuotient irreducibleQuotientGenerator IsDominantIntegral
  positiveNilradical negativeNilradical borelSubalgebra posRoots support_subset_posRoots)
open TauCeti.UniversalEnvelopingAlgebra (representation pbwFiltration pbwFiltrationPrevious
  pbwFiltration_mono pbwFiltrationPrevious_le mul_mem_pbwFiltration map_representation)
open scoped MonomialOrder

/-! ### Part 1: Polynomial Embedding, Projection, and `degRevLex` Transport -/

section NegPolyBridge

variable {K : Type*} {PosRoot : Type*} {n : ℕ}

/-- Embeds `MvPolynomial PosRoot K` into the `.neg` variables of
`MvPolynomial (TriangularPBWIndex PosRoot n) K`. -/
noncomputable def liftFromNegPoly [CommSemiring K] :
    MvPolynomial PosRoot K →ₐ[K] MvPolynomial (TriangularPBWIndex PosRoot n) K :=
  MvPolynomial.rename TriangularPBWIndex.neg

/-- Projects `MvPolynomial (TriangularPBWIndex PosRoot n) K` onto `MvPolynomial PosRoot K` by
sending `.neg α ↦ X α` and killing `.cartan _` and `.pos _`. -/
noncomputable def projToNegPoly [CommSemiring K] :
    MvPolynomial (TriangularPBWIndex PosRoot n) K →ₐ[K] MvPolynomial PosRoot K :=
  MvPolynomial.aeval fun x ↦ match x with
    | .neg α => MvPolynomial.X α
    | .cartan _ => 0
    | .pos _ => 0

@[simp] theorem liftFromNegPoly_X [CommSemiring K] (α : PosRoot) :
    (liftFromNegPoly (MvPolynomial.X α) : MvPolynomial (TriangularPBWIndex PosRoot n) K) =
      MvPolynomial.X (.neg α) := by
  simp [liftFromNegPoly]

@[simp] theorem projToNegPoly_X_neg [CommSemiring K] (α : PosRoot) :
    projToNegPoly (MvPolynomial.X (.neg α : TriangularPBWIndex PosRoot n) :
      MvPolynomial (TriangularPBWIndex PosRoot n) K) = MvPolynomial.X α := by
  simp [projToNegPoly]

@[simp] theorem projToNegPoly_X_cartan [CommSemiring K] (i : Fin n) :
    projToNegPoly (MvPolynomial.X (.cartan i : TriangularPBWIndex PosRoot n) :
      MvPolynomial (TriangularPBWIndex PosRoot n) K) = 0 := by
  simp [projToNegPoly]

@[simp] theorem projToNegPoly_X_pos [CommSemiring K] (α : PosRoot) :
    projToNegPoly (MvPolynomial.X (.pos α : TriangularPBWIndex PosRoot n) :
      MvPolynomial (TriangularPBWIndex PosRoot n) K) = 0 := by
  simp [projToNegPoly]

@[simp] theorem projToNegPoly_liftFromNegPoly [CommSemiring K] (p : MvPolynomial PosRoot K) :
    projToNegPoly (liftFromNegPoly p : MvPolynomial (TriangularPBWIndex PosRoot n) K) = p := by
  have h : (projToNegPoly (K := K) (PosRoot := PosRoot) (n := n)).comp liftFromNegPoly =
      AlgHom.id K _ := MvPolynomial.algHom_ext fun α ↦ by simp
  exact DFunLike.congr_fun h p

theorem liftFromNegPoly_injective [CommSemiring K] :
    Function.Injective (liftFromNegPoly (K := K) (PosRoot := PosRoot) (n := n)) :=
  Function.LeftInverse.injective projToNegPoly_liftFromNegPoly

theorem liftFromNegPoly_projToNegPoly [CommRing K]
    (f : MvPolynomial (TriangularPBWIndex PosRoot n) K) :
    liftFromNegPoly (projToNegPoly f) = projPure IsNegPBWIndex f := by
  have h : (liftFromNegPoly (K := K) (PosRoot := PosRoot) (n := n)).comp projToNegPoly =
      projPure IsNegPBWIndex := MvPolynomial.algHom_ext fun x ↦ by
    cases x <;> simp [projPure_X_of_pos, projPure_X_of_neg]
  exact DFunLike.congr_fun h f

@[simp] theorem projToNegPoly_projPure [CommRing K]
    (f : MvPolynomial (TriangularPBWIndex PosRoot n) K) :
    projToNegPoly (projPure IsNegPBWIndex f) = projToNegPoly f := by
  apply liftFromNegPoly_injective
  rw [liftFromNegPoly_projToNegPoly, liftFromNegPoly_projToNegPoly]
  have hidem : (projPure IsNegPBWIndex).comp (projPure IsNegPBWIndex) =
      (projPure (K := K) (ι := TriangularPBWIndex PosRoot n) IsNegPBWIndex) :=
    MvPolynomial.algHom_ext fun x ↦ by
      cases x <;> simp [projPure_X_of_pos, projPure_X_of_neg]
  exact DFunLike.congr_fun hidem f

@[simp] theorem liftFromNegPoly_monomial [CommSemiring K] (s : PosRoot →₀ ℕ) (c : K) :
    (liftFromNegPoly (monomial s c) : MvPolynomial (TriangularPBWIndex PosRoot n) K) =
      monomial (embedNegExponents s) c := by
  rw [liftFromNegPoly, MvPolynomial.rename_monomial, mapDomain_neg_eq_embedNegExponents]

@[simp] theorem coeff_liftFromNegPoly_embedNegExponents [Field K]
    (p : MvPolynomial PosRoot K) (s : PosRoot →₀ ℕ) :
    (liftFromNegPoly p : MvPolynomial (TriangularPBWIndex PosRoot n) K).coeff
      (embedNegExponents s) = p.coeff s := by
  classical
  conv_lhs => rw [as_sum_smul_monomial p]
  rw [map_sum, MvPolynomial.coeff_sum]
  simp only [map_smul, liftFromNegPoly_monomial, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero,
    embedNegExponents_injective.eq_iff]
  by_cases hs : s ∈ p.support
  · rw [Finset.sum_eq_single s (fun t _ hne ↦ ite_eq_right hne) (fun h ↦ absurd hs h),
      ite_eq_left rfl]
  · rw [MvPolynomial.notMem_support_iff.mp hs]
    exact Finset.sum_eq_zero fun t ht ↦ ite_eq_right fun (heq : t = s) ↦ hs (heq ▸ ht)

@[simp] theorem coeff_projToNegPoly [Field K]
    (f : MvPolynomial (TriangularPBWIndex PosRoot n) K) (s : PosRoot →₀ ℕ) :
    (projToNegPoly f).coeff s = f.coeff (embedNegExponents s) := by
  rw [← coeff_liftFromNegPoly_embedNegExponents, liftFromNegPoly_projToNegPoly,
    coeff_projPure_of_pure f (support_embedNegExponents_pure s)]

theorem support_liftFromNegPoly_pure [CommRing K] (p : MvPolynomial PosRoot K) :
    ∀ γ ∈ (liftFromNegPoly p : MvPolynomial (TriangularPBWIndex PosRoot n) K).support,
      ∀ x ∈ γ.support, IsNegPBWIndex x := by
  have heq : (liftFromNegPoly p : MvPolynomial (TriangularPBWIndex PosRoot n) K) =
      projPure IsNegPBWIndex (liftFromNegPoly p) := by
    rw [← liftFromNegPoly_projToNegPoly, projToNegPoly_liftFromNegPoly]
  rw [heq]
  exact support_projPure_pure _

/-- `liftFromNegPoly` transports `degRevLex.degree` via `embedNegExponents` and preserves
`degRevLex.leadingCoeff`. -/
theorem degRevLex_liftFromNegPoly [Field K] [Finite PosRoot] [DecidableEq PosRoot]
    (lo : LinearOrder PosRoot) (p : MvPolynomial PosRoot K) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder lo
    let _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder lo
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    TauCeti.MonomialOrder.degRevLex.degree
        (liftFromNegPoly p : MvPolynomial (TriangularPBWIndex PosRoot n) K) =
      embedNegExponents (TauCeti.MonomialOrder.degRevLex.degree p) ∧
    TauCeti.MonomialOrder.degRevLex.leadingCoeff
        (liftFromNegPoly p : MvPolynomial (TriangularPBWIndex PosRoot n) K) =
      TauCeti.MonomialOrder.degRevLex.leadingCoeff p := by
  intro _ _ _ _
  let _ := Fintype.ofFinite PosRoot
  set mo₁ := TauCeti.MonomialOrder.degRevLex (σ := PosRoot)
  set mo₂ := TauCeti.MonomialOrder.degRevLex (σ := TriangularPBWIndex PosRoot n)
  set P₂ : MvPolynomial (TriangularPBWIndex PosRoot n) K := liftFromNegPoly p
  rcases eq_or_ne p 0 with rfl | hp
  · simp [P₂]
  · have hp₂ : P₂ ≠ 0 := fun h0 ↦ hp (liftFromNegPoly_injective (by simpa [P₂] using h0))
    have hle_iff : ∀ a b : PosRoot →₀ ℕ,
        (embedNegExponents a : TriangularPBWIndex PosRoot n →₀ ℕ) ≼[mo₂] embedNegExponents b ↔
          a ≼[mo₁] b := fun a b ↦ by
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, mo₁.toSyn.injective.eq_iff,
        mo₂.toSyn.injective.eq_iff, embedNegExponents_injective.eq_iff]
      exact or_congr_left (embedNegExponents_degRevLex_lt_iff lo)
    set s₀ := mo₁.degree p
    have hs₀_mem : s₀ ∈ p.support := mo₁.degree_mem_support hp
    have hemb_mem : (embedNegExponents s₀ : TriangularPBWIndex PosRoot n →₀ ℕ) ∈ P₂.support := by
      rw [MvPolynomial.mem_support_iff, coeff_liftFromNegPoly_embedNegExponents]
      exact MvPolynomial.mem_support_iff.mp hs₀_mem
    have hle₁ : embedNegExponents s₀ ≼[mo₂] mo₂.degree P₂ := mo₂.le_degree hemb_mem
    set γ₀ := mo₂.degree P₂
    have hγ₀_mem : γ₀ ∈ P₂.support := mo₂.degree_mem_support hp₂
    have hγ₀_eq : embedNegExponents (extractNegExponents γ₀) = γ₀ :=
      embed_extract_eq_of_pure (support_liftFromNegPoly_pure p γ₀ hγ₀_mem)
    have ht₀_mem : extractNegExponents γ₀ ∈ p.support := by
      rw [MvPolynomial.mem_support_iff, ← coeff_liftFromNegPoly_embedNegExponents (n := n), hγ₀_eq]
      exact MvPolynomial.mem_support_iff.mp hγ₀_mem
    have hle₂ : γ₀ ≼[mo₂] embedNegExponents s₀ := by
      rw [← hγ₀_eq]
      exact (hle_iff _ _).mpr (mo₁.le_degree ht₀_mem)
    have hdeg_eq : γ₀ = embedNegExponents s₀ := mo₂.toSyn.injective (le_antisymm hle₂ hle₁)
    refine ⟨hdeg_eq, ?_⟩
    rw [MonomialOrder.leadingCoeff, MonomialOrder.leadingCoeff,
      show mo₂.degree P₂ = embedNegExponents s₀ from hdeg_eq,
      coeff_liftFromNegPoly_embedNegExponents]

end NegPolyBridge

/-! ### Part 2: Negative-Part Derivations & Top-Degree Projection to $I^a(\lambda)$ -/

section NegDerivAndProjection

variable {K : Type*} {L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot] [DecidableEq PosRoot]
  {n : ℕ}

/-- Every element of `borelSubalgebra H b` has zero `.neg` coordinates in `D.triangularBasis`. -/
theorem triangularBasis_repr_neg_eq_zero_of_mem_borel
    (D : TriangularLieData K L H b PosRoot n) {z : L}
    (hz : z ∈ borelSubalgebra H b) (β : PosRoot) :
    D.triangularBasis.repr z (.neg β) = 0 := by
  classical
  set r := D.triangularBasis.repr z
  set zNeg : L := ∑ x ∈ Finset.univ.filter (@IsNegPBWIndex PosRoot n), r x • D.triangularBasis x
  set zBorel : L :=
    ∑ x ∈ Finset.univ.filter (fun x : TriangularPBWIndex PosRoot n ↦ ¬ IsNegPBWIndex x),
      r x • D.triangularBasis x
  have hsum : zNeg + zBorel = z := by
    rw [Finset.sum_filter_add_sum_filter_not]
    exact D.triangularBasis.sum_repr z
  have hzNeg_mem : zNeg ∈ negativeNilradical H b :=
    Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (D.triangularBasis_mem_neg (Finset.mem_filter.mp hx).2)
  have hzBorel_mem : zBorel ∈ borelSubalgebra H b :=
    Submodule.sum_mem _ fun x hx ↦
      Submodule.smul_mem _ _ (D.triangularBasis_mem_borel (Finset.mem_filter.mp hx).2)
  have hzNeg0 : zNeg = 0 := Submodule.disjoint_def.mp
    (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b).disjoint zNeg hzNeg_mem
    (eq_sub_of_add_eq hsum ▸ Submodule.sub_mem _ hz hzBorel_mem)
  have hcoord : D.triangularBasis.repr zNeg (.neg β) = r (.neg β) := by
    simp only [zNeg, map_sum, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finset.sum_apply', Finsupp.single_apply]
    rw [Finset.sum_eq_single (TriangularPBWIndex.neg β)
      (fun x _ hne ↦ ite_eq_right hne)
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, isNegPBWIndex_neg β⟩) h),
      ite_eq_left rfl]
  rw [← hcoord, hzNeg0, map_zero, Finsupp.zero_apply]

/-- Polynomial derivation on `MvPolynomial PosRoot K` induced by the $\mathfrak{n}^-$-projection of
$\mathrm{ad}(x)$ in `D.triangularBasis`. -/
noncomputable def negDeriv (D : TriangularLieData K L H b PosRoot n) (x : L) :
    Derivation K (MvPolynomial PosRoot K) (MvPolynomial PosRoot K) :=
  MvPolynomial.mkDerivation K fun α ↦
    ∑ β : PosRoot, D.triangularBasis.repr ⁅x, D.rootVecF α⁆ (.neg β) • MvPolynomial.X β

@[simp] theorem negDeriv_X (D : TriangularLieData K L H b PosRoot n) (x : L) (α : PosRoot) :
    negDeriv D x (MvPolynomial.X α) =
      ∑ β : PosRoot, D.triangularBasis.repr ⁅x, D.rootVecF α⁆ (.neg β) • MvPolynomial.X β := by
  simp [negDeriv]

/-- Computes `negDeriv D x (X α)` when `⁅x, f_α⁆ = c • f_β + z` with `z ∈ borelSubalgebra H b`. -/
theorem negDeriv_X_eq_of_eq_smul_rootVecF_add_borel
    (D : TriangularLieData K L H b PosRoot n) {x : L} {α β : PosRoot} {c : K} {z : L}
    (hz : z ∈ borelSubalgebra H b) (h : ⁅x, D.rootVecF α⁆ = c • D.rootVecF β + z) :
    negDeriv D x (MvPolynomial.X α) = c • MvPolynomial.X β := by
  rw [negDeriv_X, h]
  have hrepr : ∀ γ : PosRoot,
      D.triangularBasis.repr (c • D.rootVecF β + z) (.neg γ) = if β = γ then c else 0 := fun γ ↦ by
    rw [map_add, Finsupp.add_apply, triangularBasis_repr_neg_eq_zero_of_mem_borel D hz γ, add_zero,
      ← D.triangularBasis_neg β, map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul,
      mul_one, Finsupp.single_apply]
    by_cases hβγ : β = γ
    · subst hβγ; simp
    · simp [hβγ]
  simp_rw [hrepr]
  simp

/-- Special case of `negDeriv_X_eq_of_eq_smul_rootVecF_add_borel` when `⁅x, f_α⁆ ∈ 𝔟`. -/
theorem negDeriv_X_eq_zero_of_mem_borel
    (D : TriangularLieData K L H b PosRoot n) {x : L} {α : PosRoot}
    (h : ⁅x, D.rootVecF α⁆ ∈ borelSubalgebra H b) :
    negDeriv D x (MvPolynomial.X α) = 0 := by
  simpa using negDeriv_X_eq_of_eq_smul_rootVecF_add_borel D (β := α) (c := 0) h (by simp)

/-- Special case of `negDeriv_X_eq_of_eq_smul_rootVecF_add_borel` when `⁅x, f_α⁆ = c • f_β`. -/
theorem negDeriv_X_eq_smul_of_eq_smul_rootVecF
    (D : TriangularLieData K L H b PosRoot n) {x : L} {α β : PosRoot} {c : K}
    (h : ⁅x, D.rootVecF α⁆ = c • D.rootVecF β) :
    negDeriv D x (MvPolynomial.X α) = c • MvPolynomial.X β :=
  negDeriv_X_eq_of_eq_smul_rootVecF_add_borel D (borelSubalgebra H b).zero_mem (by simp [h])

/-- `liftFromNegPoly` intertwines `negDeriv D x` with `lieDerivPure IsNegPBWIndex`. -/
theorem liftFromNegPoly_negDeriv (D : TriangularLieData K L H b PosRoot n)
    (x : L) (p : MvPolynomial PosRoot K) :
    (liftFromNegPoly (negDeriv D x p) : MvPolynomial (TriangularPBWIndex PosRoot n) K) =
      lieDerivPure IsNegPBWIndex D.triangularBasis x (liftFromNegPoly p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.derivation_C]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f α hf =>
    rw [(negDeriv D x).leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, map_mul,
      liftFromNegPoly_X, (lieDerivPure IsNegPBWIndex D.triangularBasis x).leibniz,
      smul_eq_mul, smul_eq_mul, hf]
    congr 2
    rw [negDeriv_X, map_sum, lieDerivPure_X_of_pos D.triangularBasis x (isNegPBWIndex_neg α),
      lieDeriv_X, D.triangularBasis_neg α, Finsupp.sum, map_sum]
    simp only [map_smul, liftFromNegPoly_X]
    have hsub_sum :
        ∑ j ∈ (D.triangularBasis.repr ⁅x, D.rootVecF α⁆).support,
          (D.triangularBasis.repr ⁅x, D.rootVecF α⁆) j •
            projPure (K := K) IsNegPBWIndex (MvPolynomial.X j) =
        ∑ j : TriangularPBWIndex PosRoot n,
          (D.triangularBasis.repr ⁅x, D.rootVecF α⁆) j •
            projPure (K := K) IsNegPBWIndex (MvPolynomial.X j) :=
      Finset.sum_subset (Finset.subset_univ _)
        (fun j _ hj ↦ by rw [Finsupp.notMem_support_iff.mp hj, zero_smul])
    rw [hsub_sum, ← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (TriangularPBWIndex.neg (PosRoot := PosRoot) (n := n))))
      (fun j _ hj ↦ by
        cases j with
        | neg β =>
          exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ β)) hj
        | cartan i => rw [projPure_X_of_neg (not_isNegPBWIndex_cartan i), smul_zero]
        | pos β => rw [projPure_X_of_neg (not_isNegPBWIndex_pos β), smul_zero]),
      Finset.sum_image (fun _ _ _ _ h ↦ TriangularPBWIndex.neg.inj h)]
    exact Finset.sum_congr rfl fun β _ ↦ by rw [projPure_X_of_pos (isNegPBWIndex_neg β)]

/-- Iterated `liftFromNegPoly_negDeriv` on a list of operators. -/
theorem liftFromNegPoly_foldr_negDeriv (D : TriangularLieData K L H b PosRoot n)
    (xs : List L) (p : MvPolynomial PosRoot K) :
    (liftFromNegPoly (xs.foldr (fun x q ↦ negDeriv D x q) p) :
      MvPolynomial (TriangularPBWIndex PosRoot n) K) =
      xs.foldr (fun x q ↦ lieDerivPure IsNegPBWIndex D.triangularBasis x q)
        (liftFromNegPoly p) := by
  induction xs with
  | nil => rfl
  | cons x tl ih =>
    simp only [List.foldr_cons, liftFromNegPoly_negDeriv, ih]

private theorem eq_of_perm_of_pairwise_le {κ : Type*} [LinearOrder κ]
    {l₁ l₂ : List κ} (hp : l₁.Perm l₂) (hs₁ : l₁.Pairwise (· ≤ ·)) (hs₂ : l₂.Pairwise (· ≤ ·)) :
    l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact hp.nil_eq
  | cons a t₁ ih =>
    cases l₂ with
    | nil => exact absurd hp.symm.nil_eq.symm (List.cons_ne_nil a t₁)
    | cons b t₂ =>
      have hab : a = b := by
        have ha_mem : a ∈ b :: t₂ := hp.subset List.mem_cons_self
        have hb_mem : b ∈ a :: t₁ := hp.symm.subset List.mem_cons_self
        have hba : b ≤ a := by
          rcases List.mem_cons.mp ha_mem with rfl | ha
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs₂).1 a ha
        have hab' : a ≤ b := by
          rcases List.mem_cons.mp hb_mem with rfl | hb
          · exact le_rfl
          · exact (List.pairwise_cons.mp hs₁).1 b hb
        exact le_antisymm hab' hba
      subst hab
      exact congrArg (a :: ·)
        (ih hp.cons_inv (List.pairwise_cons.mp hs₁).2 (List.pairwise_cons.mp hs₂).2)

/-- Exact PBW multiplication formula when every support index of `γ₁` precedes every support index
of `γ₂`. -/
theorem pbwBasis_add_eq_mul_of_forall_le {R₀ L₀ κ : Type*} [CommRing R₀] [LieRing L₀]
    [LieAlgebra R₀ L₀] [LinearOrder κ] (b₀ : Basis κ R₀ L₀) {γ₁ γ₂ : κ →₀ ℕ}
    (hle : ∀ x ∈ γ₁.support, ∀ y ∈ γ₂.support, x ≤ y) :
    b₀.pbwBasis (γ₁ + γ₂) = b₀.pbwBasis γ₁ * b₀.pbwBasis γ₂ := by
  rw [b₀.pbwBasis_apply, b₀.pbwBasis_apply, b₀.pbwBasis_apply,
    ← TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_append]
  refine congrArg (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial R₀ L₀ b₀) ?_
  have hperm : ((γ₁ + γ₂).toMultiset.sort (· ≤ ·)).Perm
      (γ₁.toMultiset.sort (· ≤ ·) ++ γ₂.toMultiset.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
      Multiset.sort_eq, Finsupp.toMultiset_add]
  refine eq_of_perm_of_pairwise_le hperm (Multiset.pairwise_sort _ _)
    (List.pairwise_append.mpr ⟨Multiset.pairwise_sort _ _, Multiset.pairwise_sort _ _, ?_⟩)
  intro x hx y hy
  exact hle x ((Finsupp.mem_toMultiset _ _).mp ((Multiset.mem_sort _).mp hx))
    y ((Finsupp.mem_toMultiset _ _).mp ((Multiset.mem_sort _).mp hy))

/-- Projects a `TriangularPBWIndex` exponent vector onto its Borel (`.cartan` and `.pos`) part. -/
noncomputable def extractBorelExponents
    (γ : TriangularPBWIndex PosRoot n →₀ ℕ) : TriangularPBWIndex PosRoot n →₀ ℕ :=
  γ.filter (fun x ↦ ¬ IsNegPBWIndex x)

omit [DecidableEq PosRoot] in
theorem embed_extract_add_extractBorel (γ : TriangularPBWIndex PosRoot n →₀ ℕ) :
    embedNegExponents (extractNegExponents γ) + extractBorelExponents γ = γ := by
  ext x
  cases x with
  | neg α => simp [extractBorelExponents]
  | cartan i => simp [extractBorelExponents]
  | pos α => simp [extractBorelExponents]

omit [Fintype PosRoot] [DecidableEq PosRoot] in
theorem support_extractBorelExponents_not_neg (γ : TriangularPBWIndex PosRoot n →₀ ℕ)
    {x : TriangularPBWIndex PosRoot n} (hx : x ∈ (extractBorelExponents γ).support) :
    ¬ IsNegPBWIndex x :=
  (Finsupp.mem_support_iff.mp hx |> fun hne ↦ by
    by_contra hneg
    exact hne (Finsupp.filter_apply_neg _ _ (not_not.mpr hneg)))

omit [DecidableEq PosRoot] in
theorem degree_embed_add_extractBorel (γ : TriangularPBWIndex PosRoot n →₀ ℕ) :
    (extractNegExponents γ).degree + (extractBorelExponents γ).degree = γ.degree := by
  simpa [map_add] using congrArg Finsupp.degree (embed_extract_add_extractBorel γ)

/-- Scalar by which a list of Borel basis indices acts on the highest weight generator `v_lam`. -/
noncomputable def borelListScalar (D : TriangularLieData K L H b PosRoot n) (lam : Dual K H) :
    List (TriangularPBWIndex PosRoot n) → K
  | [] => 1
  | .neg _ :: tl => borelListScalar D lam tl
  | .cartan i :: tl => lam (D.simpleCoroot i) * borelListScalar D lam tl
  | .pos _ :: _ => 0

private theorem representation_pbwMonomial_borelListScalar
    (D : TriangularLieData K L H b PosRoot n) (lam : Dual K H)
    (l : List (TriangularPBWIndex PosRoot n)) (hl : ∀ x ∈ l, ¬ IsNegPBWIndex x) :
    representation K L (irreducibleQuotient b lam)
        (TauCeti.UniversalEnvelopingAlgebra.pbwMonomial K L D.triangularBasis l)
        (irreducibleQuotientGenerator b lam) =
      borelListScalar D lam l • irreducibleQuotientGenerator b lam := by
  have hv := TauCeti.isHighestWeightVector_irreducibleQuotientGenerator b lam
  induction l with
  | nil => simp [borelListScalar]
  | cons x tl ih =>
    have htl := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    rw [TauCeti.UniversalEnvelopingAlgebra.pbwMonomial_cons, map_mul, mul_apply_eq_comp, htl,
      map_smul, TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
    cases x with
    | neg α => exact absurd (isNegPBWIndex_neg α) (hl _ List.mem_cons_self)
    | cartan i =>
      rw [D.triangularBasis_cartan i, hv.lie_eq_smul (D.simpleCoroot i), smul_smul, mul_comm]
      rfl
    | pos α =>
      rw [D.triangularBasis_pos α,
        hv.lie_eq_zero_of_mem_positiveNilradical (D.rootVecE_mem_positiveNilradical α),
        smul_zero, borelListScalar, zero_smul]

/-- Action of any `D.triangularBasis.pbwBasis γ` on `v_lam` expressed via `evalNeg`. -/
theorem representation_triangular_pbwBasis_eq_smul_evalNeg
    (D : TriangularLieData K L H b PosRoot n) (lo : LinearOrder PosRoot) (lam : Dual K H)
    (γ : TriangularPBWIndex PosRoot n →₀ ℕ) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder lo
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder lo
    representation K L (irreducibleQuotient b lam) (D.triangularBasis.pbwBasis γ)
        (irreducibleQuotientGenerator b lam) =
      borelListScalar D lam ((extractBorelExponents γ).toMultiset.sort (· ≤ ·)) •
        evalNeg b lam (D.negBasis.pbwBasis (extractNegExponents γ)) := by
  intro _ _
  have hsplit := (embed_extract_add_extractBorel γ).symm
  have hmul : D.triangularBasis.pbwBasis γ =
      D.triangularBasis.pbwBasis (embedNegExponents (extractNegExponents γ)) *
        D.triangularBasis.pbwBasis (extractBorelExponents γ) := by
    conv_lhs => rw [hsplit]
    exact pbwBasis_add_eq_mul_of_forall_le D.triangularBasis fun x hx y hy ↦
      le_of_lt (isNegPBWIndex_lt_of_not lo x y
        (support_embedNegExponents_pure _ x hx) (support_extractBorelExponents_not_neg γ hy))
  have hmap : TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl
      (D.negBasis.pbwBasis (extractNegExponents γ)) =
      D.triangularBasis.pbwBasis (embedNegExponents (extractNegExponents γ)) := by
    rw [Module.Basis.map_pbwBasis D.negBasis D.triangularBasis (negativeNilradical H b).incl
      (negOrderEmb lo) (fun α ↦ by simp) (extractNegExponents γ), embDomain_negOrderEmb]
  rw [hmul, ← hmap, map_mul, mul_apply_eq_comp, D.triangularBasis.pbwBasis_apply,
    representation_pbwMonomial_borelListScalar D lam _ fun x hx ↦
      support_extractBorelExponents_not_neg γ
        ((Finsupp.mem_toMultiset _ _).mp ((Multiset.mem_sort _).mp hx)),
    map_smul, ← evalNeg_apply]

/-- **Top-degree pure-$\mathfrak{n}^-$ projection into $I^a(\lambda)$**: for any `u ∈ I_λ` of PBW
filtration degree `≤ d`, the pure-$\mathfrak{n}^-$ projection of its degree-`d` homogeneous
component belongs to `pbwDegenerateIdeal b D.negBasis lam`. -/
theorem projToNegPoly_homogeneousComponent_mem_pbwDegenerateIdeal
    (D : TriangularLieData K L H b PosRoot n) (lo : LinearOrder PosRoot) (lam : Dual K H)
    {d : ℕ} {u : _root_.UniversalEnvelopingAlgebra K L}
    (hu_id : u ∈ definingIdeal b lam) (hu_filt : u ∈ pbwFiltration K L d) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder lo
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder lo
    projToNegPoly (homogeneousComponent d (D.triangularBasis.pbwEquiv u)) ∈
      pbwDegenerateIdeal b D.negBasis lam := by
  intro _ _
  classical
  have hhom : (projToNegPoly (homogeneousComponent d (D.triangularBasis.pbwEquiv u))).IsHomogeneous
      d := by
    intro s hs
    rw [coeff_projToNegPoly, MvPolynomial.coeff_homogeneousComponent] at hs
    by_contra hne
    have hne' : (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ).degree ≠ d := by
      rwa [degree_embedNegExponents, Finsupp.degree_eq_weight_one]
    exact hs (ite_eq_right hne')
  rw [mem_pbwDegenerateIdeal_of_isHomogeneous b D.negBasis lam hhom]
  set P := D.triangularBasis.pbwEquiv u
  let y : _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b) :=
    ∑ γ ∈ P.support,
      (P.coeff γ * borelListScalar D lam ((extractBorelExponents γ).toMultiset.sort (· ≤ ·))) •
        D.negBasis.pbwBasis (extractNegExponents γ)
  refine ⟨y, ?_, ?_, ?_⟩
  · rw [mem_negIdeal_iff, map_sum]
    have hu0 := (mem_definingIdeal_iff b lam).mp hu_id
    rw [eq_sum_pbwBasis D.triangularBasis u, map_sum, LinearMap.sum_apply] at hu0
    refine Eq.trans ?_ hu0
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, mul_smul, map_smul, LinearMap.smul_apply,
      representation_triangular_pbwBasis_eq_smul_evalNeg D lo lam γ]
  · refine Submodule.sum_mem _ fun γ hγ ↦ Submodule.smul_mem _ _ ?_
    have hdeg_le : (extractNegExponents γ).degree ≤ d := by
      have hγ_le := (mem_pbwFiltration_iff_pbwEquiv D.triangularBasis).mp hu_filt γ hγ
      have hadd := degree_embed_add_extractBorel γ
      omega
    exact (D.negBasis.mem_pbwFiltration_iff_pbwBasis_repr).mpr fun s hs ↦ by
      rw [Basis.repr_self] at hs
      simpa [Finset.mem_singleton.mp (Finsupp.support_single_subset hs)] using hdeg_le
  · ext s
    rw [MvPolynomial.coeff_homogeneousComponent, coeff_projToNegPoly,
      MvPolynomial.coeff_homogeneousComponent]
    by_cases hsd : s.degree = d
    · have hemb_d : (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ).degree = d := by
        simp [hsd]
      rw [ite_eq_left hsd, ite_eq_left hemb_d]
      simp only [y, map_sum, map_smul, D.negBasis.pbwEquiv_apply, D.negBasis.pbwEval_pbwBasis,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
      by_cases hmem : (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ) ∈ P.support
      · rw [Finset.sum_eq_single (embedNegExponents s) (fun γ hγ hne ↦ ?_) (fun h ↦ absurd hmem h)]
        · have hb0 : extractBorelExponents
              (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ) = 0 := by
            ext x; cases x <;> simp [extractBorelExponents]
          simp [hb0, borelListScalar]
        · by_cases hse : extractNegExponents γ = s
          · exfalso
            have hγ_le := (mem_pbwFiltration_iff_pbwEquiv D.triangularBasis).mp hu_filt γ hγ
            have hadd := degree_embed_add_extractBorel γ
            rw [hse, hsd] at hadd
            have hb_deg0 : (extractBorelExponents γ).degree = 0 := by omega
            have hb0 : extractBorelExponents γ = 0 := by
              ext x; simp only [Finsupp.zero_apply]
              by_contra hx
              have := Finset.single_le_sum (f := fun z ↦ (extractBorelExponents γ) z)
                (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hx)
              rw [Finsupp.degree_apply] at hb_deg0; omega
            apply hne
            have heq := (embed_extract_add_extractBorel γ).symm
            rwa [hse, hb0, add_zero] at heq
          · simp [hse]
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        have hse : extractNegExponents γ ≠ s := fun hse ↦ hmem <| by
          have hγ_le := (mem_pbwFiltration_iff_pbwEquiv D.triangularBasis).mp hu_filt γ hγ
          have hadd := degree_embed_add_extractBorel γ
          rw [hse, hsd] at hadd
          have hb_deg0 : (extractBorelExponents γ).degree = 0 := by omega
          have hb0 : extractBorelExponents γ = 0 := by
            ext x; simp only [Finsupp.zero_apply]
            by_contra hx
            have := Finset.single_le_sum (f := fun z ↦ (extractBorelExponents γ) z)
              (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hx)
            rw [Finsupp.degree_apply] at hb_deg0; omega
          have heq := (embed_extract_add_extractBorel γ).symm
          rw [hse, hb0, add_zero] at heq
          exact heq ▸ hγ
        simp [hse]
    · have hemb_nd : (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ).degree ≠ d := by
        simpa using hsd
      rw [ite_eq_right hsd, ite_eq_right hemb_nd]

/-- `adU y` preserves `definingIdeal b lam` for every `y ∈ borelSubalgebra H b`. -/
theorem adU_mem_definingIdeal_of_mem_borelSubalgebra
    (lam : Dual K H) {y : L} (hy : y ∈ borelSubalgebra H b)
    {u : _root_.UniversalEnvelopingAlgebra K L} (hu : u ∈ definingIdeal b lam) :
    adU y u ∈ definingIdeal b lam := by
  let U := _root_.UniversalEnvelopingAlgebra K L
  have hy' : y ∈ H.toSubmodule ⊔ (positiveNilradical H b).toSubmodule := by
    rwa [← TauCeti.borelSubalgebra_toSubmodule H b]
  obtain ⟨h, hh, e, he, rfl⟩ := Submodule.mem_sup.mp hy'
  have hlin : adU (h + e) u = adU h u + adU e u := by
    simp only [adU_apply, map_add, add_mul, mul_add]; abel
  rw [hlin]
  refine Submodule.add_mem _ ?_
    (by rw [adU_apply]; exact commutator_mem_definingIdeal_of_mem_positiveNilradical b lam he hu)
  have hrel := ι_sub_algebraMap_mem_definingIdeal b lam ⟨h, hh⟩
  have hsplit : adU h u = (ι K h : U) * u - u * ((ι K h : U) - algebraMap K U (lam ⟨h, hh⟩)) -
      (algebraMap K U (lam ⟨h, hh⟩)) * u := by
    rw [adU_apply, mul_sub, Algebra.commutes (lam ⟨h, hh⟩) u]
    abel
  rw [hsplit]
  exact Submodule.sub_mem _
    (Submodule.sub_mem _ ((definingIdeal b lam).smul_mem _ hu)
      ((definingIdeal b lam).smul_mem u hrel))
    ((definingIdeal b lam).smul_mem _ hu)

/-- `negDeriv D y` preserves `pbwDegenerateIdeal b D.negBasis lam` for every `y ∈ 𝔟`. -/
theorem negDeriv_mem_pbwDegenerateIdeal_of_mem_borelSubalgebra
    (D : TriangularLieData K L H b PosRoot n) (lo : LinearOrder PosRoot) (lam : Dual K H) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder lo
    ∀ {y : L}, y ∈ borelSubalgebra H b →
      ∀ {p : MvPolynomial PosRoot K}, p ∈ pbwDegenerateIdeal b D.negBasis lam →
        negDeriv D y p ∈ pbwDegenerateIdeal b D.negBasis lam := by
  intro _
  let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder lo
  intro y hy p hp
  rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
  refine Ideal.sum_mem _ fun d _ ↦ ?_
  have hpd := (mem_pbwDegenerateIdeal_iff_homogeneousComponent b D.negBasis lam).mp hp d
  obtain ⟨z, hz_id, hz_filt, hz_eq⟩ := (mem_pbwDegenerateIdeal_of_isHomogeneous b D.negBasis lam
    (homogeneousComponent_isHomogeneous d p)).mp hpd
  let u := TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl z
  have hu_id : u ∈ definingIdeal b lam := (mem_negIdeal_iff_map_mem_definingIdeal b lam).mp hz_id
  have hpbw : D.triangularBasis.pbwEquiv u = liftFromNegPoly (D.negBasis.pbwEquiv z) := by
    conv_lhs => rw [show u = TauCeti.UniversalEnvelopingAlgebra.map K
        (negativeNilradical H b).incl z from rfl, eq_sum_pbwBasis D.negBasis z]
    conv_rhs => rw [eq_sum_pbwBasis D.negBasis z]
    simp only [map_sum, map_smul, D.negBasis.pbwEquiv_apply, D.negBasis.pbwEval_pbwBasis,
      liftFromNegPoly_monomial]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg (_ • ·) ?_
    rw [Module.Basis.map_pbwBasis D.negBasis D.triangularBasis (negativeNilradical H b).incl
      (negOrderEmb lo) (fun α ↦ by simp) s, embDomain_negOrderEmb,
      D.triangularBasis.pbwEquiv_apply, D.triangularBasis.pbwEval_pbwBasis]
  have hu_filt : u ∈ pbwFiltration K L d := by
    rw [mem_pbwFiltration_iff_pbwEquiv D.triangularBasis, hpbw]
    intro γ hγ
    have hγ_eq := embed_extract_eq_of_pure (support_liftFromNegPoly_pure _ γ hγ)
    rw [← hγ_eq, degree_embedNegExponents]
    refine (mem_pbwFiltration_iff_pbwEquiv D.negBasis).mp hz_filt (extractNegExponents γ) ?_
    rw [MvPolynomial.mem_support_iff, ← coeff_liftFromNegPoly_embedNegExponents (n := n), hγ_eq]
    exact MvPolynomial.mem_support_iff.mp hγ
  have had_id : adU y u ∈ definingIdeal b lam :=
    adU_mem_definingIdeal_of_mem_borelSubalgebra lam hy hu_id
  have hpres : ∀ i, ¬ IsNegPBWIndex i → ∀ j, IsNegPBWIndex j →
      D.triangularBasis.repr ⁅y, D.triangularBasis i⁆ j = 0 :=
    (repr_bracket_eq_zero_of_adapted (negativeNilradical H b) (borelSubalgebra H b)
      (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b) D.triangularBasis
      (fun _ hx ↦ D.triangularBasis_mem_neg hx) (fun _ hx ↦ D.triangularBasis_mem_borel hx)
      ⟨y, hy⟩).1
  have ⟨had_filt, htop⟩ := iterated_adU_top_pure_component D.triangularBasis hu_filt [y]
    (fun x hx ↦ (List.mem_singleton.mp hx) ▸ hpres)
  simp only [List.foldr] at had_filt htop
  have hinit : projPure IsNegPBWIndex (homogeneousComponent d (D.triangularBasis.pbwEquiv u)) =
      liftFromNegPoly (homogeneousComponent d p) := by
    rw [← hz_eq, hpbw]
    ext γ
    by_cases hγ : ∀ x ∈ γ.support, IsNegPBWIndex x
    · rw [coeff_projPure_of_pure _ hγ, MvPolynomial.coeff_homogeneousComponent,
        ← embed_extract_eq_of_pure hγ, coeff_liftFromNegPoly_embedNegExponents,
        coeff_liftFromNegPoly_embedNegExponents, MvPolynomial.coeff_homogeneousComponent,
        degree_embedNegExponents]
    · push Not at hγ
      rw [coeff_projPure_of_not_pure _ hγ]
      symm; by_contra hne
      obtain ⟨x, hx, hnot⟩ := hγ
      exact hnot (support_liftFromNegPoly_pure _ γ (MvPolynomial.mem_support_iff.mpr hne) x hx)
  have hproj := projToNegPoly_homogeneousComponent_mem_pbwDegenerateIdeal D lo lam had_id had_filt
  have hEq : projToNegPoly (homogeneousComponent d (D.triangularBasis.pbwEquiv (adU y u))) =
      negDeriv D y (homogeneousComponent d p) := by
    rw [← projToNegPoly_projPure, htop, hinit, ← liftFromNegPoly_negDeriv,
      projToNegPoly_liftFromNegPoly]
  rwa [← hEq]

end NegDerivAndProjection

end Papers.arxiv_2401_01634
