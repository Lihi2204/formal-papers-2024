module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dustin G. Mixon, Brantley Vose, "Recovering
   a group from few orbits", arXiv:2411.17434v1, https://arxiv.org/abs/2411.17434v1 (2024 preprint;
   journal version DOI: https://doi.org/10.1016/j.acha.2025.101836). Original preprint copyright
   (c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17434.OrbitSpan

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Concrete Recovery Threshold and Orbit Span Codimension Equivalence

Formalization of Theorem 3.4 (`\label{thm:complex-orbit-span-equivalence}`) and the multiplicity
threshold `\eqref{eq.threshold for repn}` from Section 3.2 (*Linearly extending the action*) of
*Recovering a group from few orbits* (`arXiv:2411.17434`) by Dustin G. Mixon and Brantley Vose:

1. **Concrete recovery threshold (`\label{eq.threshold for repn}`)**: the multiplicity inequality
   `SatisfiesConcreteRecoveryThreshold ρ k` asserting that
   `(n_S(V) - (r - 1)[S = 1]) / n_S(R) ≤ k` for every simple isomorphism class `S`, together
   with its natural-number form `satisfiesConcreteRecoveryThreshold_iff_nat` and real supremum
   form `satisfiesConcreteRecoveryThreshold_iff_real_sup`.
2. **Orbit-span codimension equivalence (`\label{thm:complex-orbit-span-equivalence}`)**: the
   four-way equivalence `orbit_span_codim_tfae` connecting:
   - generic orbit-span codimension `< r`,
   - existence of a `k`-tuple whose orbits span a subspace of codimension `< r`,
   - existence of a `G`-equivariant linear map `(F[G])^k → V` of corank `< r`, and
   - the multiplicity threshold `SatisfiesConcreteRecoveryThreshold ρ k`.

## Main declarations

- Threshold predicate and forms:
  `Papers.arxiv_2411_17434.SatisfiesConcreteRecoveryThreshold`,
  `Papers.arxiv_2411_17434.satisfiesConcreteRecoveryThreshold_def`,
  `Papers.arxiv_2411_17434.satisfiesConcreteRecoveryThreshold_iff_nat`,
  `Papers.arxiv_2411_17434.satisfiesConcreteRecoveryThreshold_iff_real_sup`.
- Theorem 3.4: `Papers.arxiv_2411_17434.orbit_span_codim_tfae`.

## Source correspondence

- Section 3.2 (`\label{eq.threshold for repn}`): `SatisfiesConcreteRecoveryThreshold`,
  `satisfiesConcreteRecoveryThreshold_iff_nat`, `satisfiesConcreteRecoveryThreshold_iff_real_sup`.
- Section 3.2 (`\label{thm:complex-orbit-span-equivalence}`): `orbit_span_codim_tfae`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped BigOperators Matrix MonoidAlgebra

universe u

namespace Papers.arxiv_2411_17434

section ConcreteRecoveryThreshold

/-- The multiplicity threshold condition `\eqref{eq.threshold for repn}` of Theorem 3.4:
for every simple isomorphism class `S`,
`(n_S(V) - (r - 1) [S = 1]) / n_S(R) ≤ k`. -/
def SatisfiesConcreteRecoveryThreshold {F G V : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (k : ℕ) : Prop :=
  by
    classical
    exact ∀ S : TauCeti.SimpleClasses (FDRep F G),
      ((repMultiplicity ρ S : ℚ) -
        (if isTrivialSimpleClass S then ((minNontrivialRepDim F G - 1 : ℕ) : ℚ) else 0)) /
        (repMultiplicity (Representation.leftRegular F G) S : ℚ) ≤ (k : ℚ)

theorem satisfiesConcreteRecoveryThreshold_def {F G V : Type*} [Field F] [Group G] [Finite G]
    [NeZero (Nat.card G : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (k : ℕ) :
    SatisfiesConcreteRecoveryThreshold ρ k =
      (by
        classical
        exact ∀ S : TauCeti.SimpleClasses (FDRep F G),
          ((repMultiplicity ρ S : ℚ) -
            (if isTrivialSimpleClass S then ((minNontrivialRepDim F G - 1 : ℕ) : ℚ) else 0)) /
            (repMultiplicity (Representation.leftRegular F G) S : ℚ) ≤ (k : ℚ)) := rfl

/-- Natural-number form of `SatisfiesConcreteRecoveryThreshold ρ k`, clearing the positive
regular-representation denominators. -/
theorem satisfiesConcreteRecoveryThreshold_iff_nat {F G V : Type*} [Field F] [Group G]
    [Finite G] [NeZero (Nat.card G : F)] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (k : ℕ) :
    SatisfiesConcreteRecoveryThreshold ρ k ↔
      by
        classical
        exact ∀ S : TauCeti.SimpleClasses (FDRep F G),
          repMultiplicity ρ S -
              (if isTrivialSimpleClass S then minNontrivialRepDim F G - 1 else 0) ≤
            k * repMultiplicity (Representation.leftRegular F G) S := by
  classical
  change (∀ S : TauCeti.SimpleClasses (FDRep F G),
    ((repMultiplicity ρ S : ℚ) -
      (if isTrivialSimpleClass S then ((minNontrivialRepDim F G - 1 : ℕ) : ℚ) else 0)) /
      (repMultiplicity (Representation.leftRegular F G) S : ℚ) ≤ (k : ℚ)) ↔ _
  refine forall_congr' fun S ↦ ?_
  have hpos : (0 : ℚ) < (repMultiplicity (Representation.leftRegular F G) S : ℚ) :=
    Nat.cast_pos.mpr (repMultiplicity_leftRegular_pos S)
  rw [div_le_iff₀ hpos]
  by_cases htriv : isTrivialSimpleClass S
  · simp only [htriv, ↓reduceIte]
    constructor
    · intro h
      have h' : (repMultiplicity ρ S : ℚ) ≤
          (k : ℚ) * (repMultiplicity (Representation.leftRegular F G) S : ℚ) +
            ((minNontrivialRepDim F G - 1 : ℕ) : ℚ) := by linarith
      have hnat : repMultiplicity ρ S ≤
          k * repMultiplicity (Representation.leftRegular F G) S +
            (minNontrivialRepDim F G - 1) := by exact_mod_cast h'
      omega
    · intro h
      have hnat : repMultiplicity ρ S ≤
          k * repMultiplicity (Representation.leftRegular F G) S +
            (minNontrivialRepDim F G - 1) := by omega
      have h' : (repMultiplicity ρ S : ℚ) ≤
          (k : ℚ) * (repMultiplicity (Representation.leftRegular F G) S : ℚ) +
            ((minNontrivialRepDim F G - 1 : ℕ) : ℚ) := by exact_mod_cast hnat
      linarith
  · simp only [htriv, ↓reduceIte, sub_zero, Nat.sub_zero]
    exact_mod_cast Iff.rfl

/-- Real supremum form of `SatisfiesConcreteRecoveryThreshold ρ k`, matching the maximum over
simple representations in `\eqref{eq.threshold for repn}`. -/
theorem satisfiesConcreteRecoveryThreshold_iff_real_sup {F G V : Type*} [Field F] [Group G]
    [Finite G] [NeZero (Nat.card G : F)] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (ρ : Representation F G V) (k : ℕ) :
    SatisfiesConcreteRecoveryThreshold ρ k ↔
      by
        classical
        exact (⨆ S : TauCeti.SimpleClasses (FDRep F G),
          ((repMultiplicity ρ S : ℝ) -
            (if isTrivialSimpleClass S then ((minNontrivialRepDim F G - 1 : ℕ) : ℝ) else 0)) /
            (repMultiplicity (Representation.leftRegular F G) S : ℝ)) ≤ (k : ℝ) := by
  classical
  change (∀ S : TauCeti.SimpleClasses (FDRep F G),
    ((repMultiplicity ρ S : ℚ) -
      (if isTrivialSimpleClass S then ((minNontrivialRepDim F G - 1 : ℕ) : ℚ) else 0)) /
      (repMultiplicity (Representation.leftRegular F G) S : ℚ) ≤ (k : ℚ)) ↔ _
  have : Nonempty (TauCeti.SimpleClasses (FDRep F G)) :=
    ⟨TauCeti.SimpleClasses.classOf (𝟙_ (FDRep F G))⟩
  have : Finite (TauCeti.SimpleClasses (FDRep F G)) := FDRep.instFiniteSimpleClasses
  rw [ciSup_le_iff (Set.Finite.bddAbove (Set.finite_range _))]
  refine forall_congr' fun S ↦ ?_
  by_cases htriv : isTrivialSimpleClass S
  · simp only [htriv, ↓reduceIte]
    exact_mod_cast Iff.rfl
  · simp only [htriv, ↓reduceIte]
    exact_mod_cast Iff.rfl

private lemma finrank_quotient_range_eq_of_equiv {F V₁ V₂ W₁ W₂ : Type*} [Field F]
    [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂]
    [AddCommGroup W₁] [Module F W₁] [FiniteDimensional F W₁]
    [AddCommGroup W₂] [Module F W₂] [FiniteDimensional F W₂]
    (eV : V₁ ≃ₗ[F] V₂) (eW : W₁ ≃ₗ[F] W₂) (f : V₁ →ₗ[F] W₁) :
    Module.finrank F (W₂ ⧸ LinearMap.range ((eW.toLinearMap ∘ₗ f) ∘ₗ eV.symm.toLinearMap)) =
      Module.finrank F (W₁ ⧸ LinearMap.range f) := by
  have hrange : LinearMap.range ((eW.toLinearMap ∘ₗ f) ∘ₗ eV.symm.toLinearMap) =
      (LinearMap.range f).map eW.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe, Submodule.mem_map]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨f (eV.symm x), ⟨eV.symm x, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨eV x, by simp⟩
  rw [hrange]
  have h1 := (LinearMap.range f).finrank_quotient_add_finrank
  have h2 := ((LinearMap.range f).map eW.toLinearMap).finrank_quotient_add_finrank
  have hmap : Module.finrank F ((LinearMap.range f).map eW.toLinearMap) =
      Module.finrank F (LinearMap.range f) :=
    (eW.submoduleMap (LinearMap.range f)).finrank_eq.symm
  have hW : Module.finrank F W₁ = Module.finrank F W₂ := eW.finrank_eq
  omega

private lemma exists_intertwiningMap_codim_lt_iff_threshold {F G V : Type*} [Field F] [Group G]
    [Finite G] [NeZero (Nat.card G : F)] [Nontrivial G]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (k : ℕ) :
    (∃ φ : (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G).IntertwiningMap ρ,
      Module.finrank F (V ⧸ LinearMap.range φ.toLinearMap) < minNontrivialRepDim F G) ↔
      SatisfiesConcreteRecoveryThreshold ρ k := by
  classical
  cases nonempty_fintype (TauCeti.SimpleClasses (FDRep F G))
  let mR : TauCeti.SimpleClasses (FDRep F G) → ℕ :=
    fun S ↦ repMultiplicity (Representation.leftRegular F G) S
  let mV : TauCeti.SimpleClasses (FDRep F G) → ℕ :=
    fun S ↦ repMultiplicity ρ S
  obtain ⟨eR⟩ := exists_isotypic_equiv_directSum (Representation.leftRegular F G)
  obtain ⟨eV⟩ := exists_isotypic_equiv_directSum ρ
  let idxX := Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (k * mR S)
  let idxY := Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (mV S)
  let τX : Representation F G (DirectSum idxX fun p ↦ p.1.repr) :=
    Representation.directSum fun p : idxX ↦ p.1.repr.ρ
  let τY : Representation F G (DirectSum idxY fun q ↦ q.1.repr) :=
    Representation.directSum fun q : idxY ↦ q.1.repr.ρ
  let eIdxX : (Σ _ : Fin k, Σ S : TauCeti.SimpleClasses (FDRep F G), Fin (mR S)) ≃ idxX :=
    { toFun := fun ⟨q, ⟨S, r⟩⟩ ↦ ⟨S, ⟨q.1 * mR S + r.1, by
        calc q.1 * mR S + r.1 < q.1 * mR S + mR S := Nat.add_lt_add_left r.2 _
          _ = (q.1 + 1) * mR S := by ring
          _ ≤ k * mR S := Nat.mul_le_mul_right _ q.2⟩⟩
      invFun := fun ⟨S, idx⟩ ↦
        have hm_pos : 0 < mR S := repMultiplicity_leftRegular_pos S
        ⟨⟨idx.1 / mR S, Nat.div_lt_of_lt_mul (Nat.mul_comm k (mR S) ▸ idx.2)⟩,
          ⟨S, ⟨idx.1 % mR S, Nat.mod_lt _ hm_pos⟩⟩⟩
      left_inv := fun ⟨q, ⟨S, r⟩⟩ ↦ by
        have hm_pos : 0 < mR S := repMultiplicity_leftRegular_pos S
        refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
        · dsimp only
          rw [Nat.mul_comm q.1 (mR S), Nat.mul_add_div hm_pos, Nat.div_eq_of_lt r.2, add_zero]
        · dsimp only
          rw [Nat.mul_comm q.1 (mR S), Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]
      right_inv := fun ⟨S, idx⟩ ↦ by
        refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
        exact Nat.div_add_mod' idx.1 (mR S) }
  let ePiToPi : (Fin k → ∀ p : Σ S, Fin (mR S), p.1.repr) ≃ₗ[F] (∀ p : idxX, p.1.repr) :=
    { toFun := fun f p ↦ f (eIdxX.symm p).1 (eIdxX.symm p).2
      invFun := fun g q r ↦ g (eIdxX ⟨q, r⟩)
      left_inv := fun f ↦ by
        ext q r
        have hlr := eIdxX.symm_apply_apply ⟨q, r⟩
        have h1 : (eIdxX.symm (eIdxX ⟨q, r⟩)).1 = q := congrArg Sigma.fst hlr
        have h2 : (eIdxX.symm (eIdxX ⟨q, r⟩)).2 = r := eq_of_heq (Sigma.mk.inj_iff.mp hlr).2
        change f (eIdxX.symm (eIdxX ⟨q, r⟩)).1 (eIdxX.symm (eIdxX ⟨q, r⟩)).2 = f q r
        rw [h1]
        exact eq_of_heq ((Sigma.mk.inj_iff (β := fun u : Σ S, Fin (mR S) ↦ u.1.repr)).mp
          (congrArg (fun u : Σ S, Fin (mR S) ↦ (⟨u, f q u⟩ : Σ u, u.1.repr)) h2)).2
      right_inv := fun g ↦ by
        ext p
        have hp := eIdxX.apply_symm_apply p
        change g (eIdxX (eIdxX.symm p)) = g p
        exact eq_of_heq ((Sigma.mk.inj_iff (β := fun u : idxX ↦ u.1.repr)).mp
          (congrArg (fun u : idxX ↦ (⟨u, g u⟩ : Σ u, u.1.repr)) hp)).2
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let eDomLin : (Fin k → MonoidAlgebra F G) ≃ₗ[F] DirectSum idxX (fun p ↦ p.1.repr) :=
    (LinearEquiv.piCongrRight fun _ : Fin k ↦
      eR.toLinearEquiv.trans (DirectSum.linearEquivFunOnFintype F _ _)).trans <|
      ePiToPi.trans (DirectSum.linearEquivFunOnFintype F idxX (fun p ↦ p.1.repr)).symm
  let eDom : (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G).Equiv τX :=
    Representation.Equiv.mk eDomLin fun g ↦ by
      refine LinearMap.ext fun x ↦ DirectSum.ext fun ⟨S, idx⟩ ↦ ?_
      have hm_pos : 0 < mR S := repMultiplicity_leftRegular_pos S
      let q : Fin k := ⟨idx.1 / mR S, Nat.div_lt_of_lt_mul (Nat.mul_comm k (mR S) ▸ idx.2)⟩
      let r : Fin (mR S) := ⟨idx.1 % mR S, Nat.mod_lt _ hm_pos⟩
      have hev := DFunLike.congr_fun (eR.isIntertwining' g) (x q)
      have hevr := DFunLike.congr_fun hev ⟨S, r⟩
      change (eR.toLinearMap ((Representation.leftRegular F G g) (x q))) ⟨S, r⟩ =
        (S.repr.ρ g) ((eR.toLinearMap (x q)) ⟨S, r⟩) at hevr
      change (DirectSum.linearEquivFunOnFintype F idxX (fun p ↦ p.1.repr))
          (eDomLin (((Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G) g) x))
          ⟨S, idx⟩ =
        (S.repr.ρ g) ((DirectSum.linearEquivFunOnFintype F idxX (fun p ↦ p.1.repr))
          (eDomLin x) ⟨S, idx⟩)
      simp only [eDomLin, ePiToPi, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
        LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.piCongrRight_apply,
        Representation.pi_apply]
      exact hevr
  have hiff_ds :
      (∃ φ : (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G).IntertwiningMap ρ,
        Module.finrank F (V ⧸ LinearMap.range φ.toLinearMap) < minNontrivialRepDim F G) ↔
      (∃ ψ : τX.IntertwiningMap τY,
        Module.finrank F ((DirectSum idxY fun q ↦ q.1.repr) ⧸ LinearMap.range ψ.toLinearMap) <
          minNontrivialRepDim F G) := by
    constructor
    · rintro ⟨φ, hφ⟩
      refine ⟨eV.toIntertwiningMap.comp (φ.comp eDom.symm.toIntertwiningMap), ?_⟩
      change Module.finrank F ((DirectSum idxY fun q ↦ q.1.repr) ⧸
        LinearMap.range ((eV.toLinearEquiv.toLinearMap ∘ₗ φ.toLinearMap) ∘ₗ
          eDom.toLinearEquiv.symm.toLinearMap)) < minNontrivialRepDim F G
      rw [finrank_quotient_range_eq_of_equiv eDom.toLinearEquiv eV.toLinearEquiv φ.toLinearMap]
      exact hφ
    · rintro ⟨ψ, hψ⟩
      refine ⟨eV.symm.toIntertwiningMap.comp (ψ.comp eDom.toIntertwiningMap), ?_⟩
      change Module.finrank F (V ⧸
        LinearMap.range ((eV.symm.toLinearEquiv.toLinearMap ∘ₗ ψ.toLinearMap) ∘ₗ
          eDom.symm.toLinearEquiv.symm.toLinearMap)) < minNontrivialRepDim F G
      rw [finrank_quotient_range_eq_of_equiv
        eDom.symm.toLinearEquiv eV.symm.toLinearEquiv ψ.toLinearMap]
      exact hψ
  rw [hiff_ds, satisfiesConcreteRecoveryThreshold_iff_nat]
  let r := minNontrivialRepDim F G
  have hr1 : 1 ≤ r := one_le_minNontrivialRepDim
  constructor
  · rintro ⟨ψ, hψ⟩ S₀
    let projS₀ : (DirectSum idxY fun q ↦ q.1.repr) →ₗ[F] (Fin (mV S₀) → S₀.repr) :=
      LinearMap.pi fun j : Fin (mV S₀) ↦ DirectSum.component F idxY (fun q ↦ q.1.repr) ⟨S₀, j⟩
    have hproj_surj : Function.Surjective projS₀ := by
      intro y
      refine ⟨∑ j : Fin (mV S₀), DirectSum.lof F idxY (fun q ↦ q.1.repr) ⟨S₀, j⟩ (y j), ?_⟩
      ext j
      simp only [projS₀, LinearMap.pi_apply, map_sum]
      rw [Finset.sum_eq_single j]
      · exact DirectSum.component.lof_self (R := F) (M := fun q : idxY ↦ q.1.repr)
          (⟨S₀, j⟩ : idxY) (y j)
      · intro j' _ hjj'
        rw [DirectSum.component.of, dite_eq_right]
        intro heq
        exact hjj' (eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
      · intro hj; exact False.elim (hj (Finset.mem_univ j))
    have hrange_proj : LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap) =
        (LinearMap.range ψ.toLinearMap).map projS₀ := by
      ext y; simp [LinearMap.mem_range, Submodule.mem_map]
    have hcod_proj : Module.finrank F ((Fin (mV S₀) → S₀.repr) ⧸
        LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap)) < r := by
      have hle_map : LinearMap.range ψ.toLinearMap ≤
          (LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap)).comap projS₀ := by
        rw [hrange_proj]
        exact Submodule.le_comap_map projS₀ _
      let mapProjQ :
          ((DirectSum idxY fun q ↦ q.1.repr) ⧸ LinearMap.range ψ.toLinearMap) →ₗ[F]
          ((Fin (mV S₀) → S₀.repr) ⧸ LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap)) :=
        Submodule.mapQ (LinearMap.range ψ.toLinearMap)
          (LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap)) projS₀ hle_map
      have hsurjQ : Function.Surjective mapProjQ := by
        rintro ⟨y⟩
        obtain ⟨x, rfl⟩ := hproj_surj y
        exact ⟨Submodule.Quotient.mk x, rfl⟩
      exact (LinearMap.finrank_le_finrank_of_surjective hsurjQ).trans_lt hψ
    have hoff {S : TauCeti.SimpleClasses (FDRep F G)} (hSS : S ≠ S₀) (i : Fin (k * mR S))
        (j : Fin (mV S₀)) (w : S.repr) :
        ψ (DirectSum.lof F idxX (fun p ↦ p.1.repr) ⟨S, i⟩ w) ⟨S₀, j⟩ = 0 := by
      let f_ij : Representation.IntertwiningMap S.repr.ρ S₀.repr.ρ :=
        ⟨DirectSum.component F idxY (fun q ↦ q.1.repr) ⟨S₀, j⟩ ∘ₗ
          ψ.toLinearMap ∘ₗ DirectSum.lof F idxX (fun p ↦ p.1.repr) ⟨S, i⟩, fun g ↦ by
          ext u
          have hc := LinearMap.congr_fun (ψ.isIntertwining' g)
            (DirectSum.lof F idxX (fun p ↦ p.1.repr) ⟨S, i⟩ u)
          have hcj := congrArg (fun z : DirectSum idxY fun q ↦ q.1.repr ↦ z ⟨S₀, j⟩) hc
          change (ψ (DirectSum.lof F idxX (fun p ↦ p.1.repr) ⟨S, i⟩ ((S.repr.ρ g) u))) ⟨S₀, j⟩ =
            (S₀.repr.ρ g) ((ψ (DirectSum.lof F idxX (fun p ↦ p.1.repr) ⟨S, i⟩ u)) ⟨S₀, j⟩)
          simpa [LinearMap.comp_apply, τX, τY] using hcj⟩
      let g_ij : S.repr ⟶ S₀.repr :=
        (FDRep.forget₂HomLinearEquiv S.repr S₀.repr) (Rep.ofHom f_ij)
      have hg0 : g_ij = 0 := TauCeti.SimpleClasses.homOrthogonal_repr.eq_zero hSS g_ij
      exact congrArg (fun t : S.repr ⟶ S₀.repr ↦ t.hom.hom.hom w) hg0
    let ψ₀ : DirectSum (Fin (k * mR S₀)) (fun _ ↦ S₀.repr) →ₗ[F] (Fin (mV S₀) → S₀.repr) :=
      projS₀ ∘ₗ ψ.toLinearMap ∘ₗ
        DirectSum.toModule F (Fin (k * mR S₀)) (DirectSum idxX fun p ↦ p.1.repr) fun i ↦
          DirectSum.lof F idxX (fun p ↦ p.1.repr) ⟨S₀, i⟩
    have hrange_le : LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap) ≤ LinearMap.range ψ₀ := by
      rintro _ ⟨x, rfl⟩
      refine ⟨∑ i : Fin (k * mR S₀),
        DirectSum.lof F (Fin (k * mR S₀)) (fun _ ↦ S₀.repr) i (x ⟨S₀, i⟩), ?_⟩
      have hx : x = ∑ p : idxX, DirectSum.lof F idxX (fun q ↦ q.1.repr) p (x p) := by
        ext p
        rw [DirectSum.sum_apply, Finset.sum_eq_single p]
        · exact (DirectSum.component.lof_self (R := F) (M := fun q : idxX ↦ q.1.repr) p (x p)).symm
        · intro p' _ hpp'
          change DirectSum.component F idxX (fun q ↦ q.1.repr) p
            (DirectSum.lof F idxX (fun q ↦ q.1.repr) p' (x p')) = 0
          rw [DirectSum.component.of, dite_eq_right hpp']
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      ext j
      conv_rhs => rw [hx]
      dsimp only [projS₀, ψ₀, LinearMap.comp_apply]
      rw [LinearMap.pi_apply, LinearMap.pi_apply]
      simp only [map_sum, DirectSum.toModule_lof]
      rw [Fintype.sum_sigma, Finset.sum_eq_single S₀]
      · intro S _ hne
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact hoff hne i j (x ⟨S, i⟩)
      · intro hmem; exact False.elim (hmem (Finset.mem_univ S₀))
    have hfin_range_le : Module.finrank F (LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap)) ≤
        (k * mR S₀) * Module.finrank F S₀.repr := by
      calc
        Module.finrank F (LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap)) ≤
            Module.finrank F (LinearMap.range ψ₀) := Submodule.finrank_mono hrange_le
        _ ≤ Module.finrank F (DirectSum (Fin (k * mR S₀)) fun _ ↦ S₀.repr) :=
            LinearMap.finrank_range_le _
        _ = (k * mR S₀) * Module.finrank F S₀.repr := by
            rw [(DirectSum.linearEquivFunOnFintype F (Fin (k * mR S₀))
              (fun _ ↦ S₀.repr)).finrank_eq,
              Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
    have hsum_proj := (LinearMap.range (projS₀ ∘ₗ ψ.toLinearMap)).finrank_quotient_add_finrank
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at hsum_proj
    by_cases htriv : isTrivialSimpleClass S₀
    · simp only [htriv, ↓reduceIte]
      have hd1 : Module.finrank F S₀.repr = 1 := finrank_eq_one_of_isTrivialSimpleClass htriv
      rw [hd1, mul_one] at hsum_proj hfin_range_le
      dsimp only [mV, mR, r] at *
      omega
    · simp only [htriv, ↓reduceIte, Nat.sub_zero]
      have hrd : r ≤ Module.finrank F S₀.repr := Nat.sInf_le ⟨S₀, htriv, rfl⟩
      by_contra! hgt
      have hmul : (k * mR S₀ + 1) * Module.finrank F S₀.repr ≤ mV S₀ * Module.finrank F S₀.repr :=
        Nat.mul_le_mul_right _ hgt
      have hstep : (k * mR S₀) * Module.finrank F S₀.repr + Module.finrank F S₀.repr =
          (k * mR S₀ + 1) * Module.finrank F S₀.repr := by ring
      omega
  · intro hthresh
    let ψLin : (DirectSum idxX fun p ↦ p.1.repr) →ₗ[F] (DirectSum idxY fun q ↦ q.1.repr) :=
      DirectSum.toModule F idxX (DirectSum idxY fun q ↦ q.1.repr) fun ⟨S, i⟩ ↦
        if h : i.1 < mV S then DirectSum.lof F idxY (fun q ↦ q.1.repr) ⟨S, ⟨i.1, h⟩⟩ else 0
    let ψ : τX.IntertwiningMap τY :=
      ⟨ψLin, fun g ↦ DirectSum.linearMap_ext F fun ⟨S, i⟩ ↦ LinearMap.ext fun w ↦ by
        simp only [ψLin, LinearMap.comp_apply, τX, τY, Representation.directSum_apply,
          DirectSum.lmap_lof, DirectSum.toModule_lof]
        split_ifs with h <;> simp⟩
    refine ⟨ψ, ?_⟩
    let idxGood := Σ S : TauCeti.SimpleClasses (FDRep F G),
      {j : Fin (mV S) // j.1 < k * mR S}
    let inclGood : (DirectSum idxGood fun p ↦ p.1.repr) →ₗ[F] (DirectSum idxY fun q ↦ q.1.repr) :=
      DirectSum.toModule F idxGood (DirectSum idxY fun q ↦ q.1.repr) fun ⟨S, j, _⟩ ↦
        DirectSum.lof F idxY (fun q ↦ q.1.repr) ⟨S, j⟩
    let projGood : (DirectSum idxY fun q ↦ q.1.repr) →ₗ[F] (DirectSum idxGood fun p ↦ p.1.repr) :=
      DirectSum.toModule F idxY (DirectSum idxGood fun p ↦ p.1.repr) fun ⟨S, j⟩ ↦
        if h : j.1 < k * mR S then
          DirectSum.lof F idxGood (fun p ↦ p.1.repr) ⟨S, ⟨j, h⟩⟩
        else 0
    have hleft_inv : Function.LeftInverse projGood inclGood := by
      have hcomp : projGood.comp inclGood = LinearMap.id := by
        refine DirectSum.linearMap_ext F fun ⟨S, j, hj⟩ ↦ LinearMap.ext fun w ↦ ?_
        simp [projGood, inclGood, hj]
      intro z
      exact LinearMap.congr_fun hcomp z
    have hincl_inj : Function.Injective inclGood := hleft_inv.injective
    have hsub_le : LinearMap.range inclGood ≤ LinearMap.range ψ.toLinearMap := by
      rintro _ ⟨z, rfl⟩
      induction z using DirectSum.induction_on with
      | zero => simp
      | of p w =>
        rcases p with ⟨S, j, hj⟩
        refine ⟨DirectSum.lof F idxX (fun p ↦ p.1.repr) ⟨S, ⟨j.1, hj⟩⟩ w, ?_⟩
        rw [← DirectSum.lof_eq_of F]
        simp [ψ, ψLin, inclGood, j.2]
      | add z₁ z₂ ih₁ ih₂ =>
        rw [map_add]
        exact add_mem ih₁ ih₂
    have hfin_good : Module.finrank F (DirectSum idxGood fun p ↦ p.1.repr) =
        ∑ S : TauCeti.SimpleClasses (FDRep F G),
          min (mV S) (k * mR S) * Module.finrank F S.repr := by
      rw [(DirectSum.linearEquivFunOnFintype F idxGood (fun p ↦ p.1.repr)).finrank_eq,
        Module.finrank_pi_fintype, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_const (b := Module.finrank F S.repr), Finset.card_univ, Fintype.card_subtype,
        smul_eq_mul]
      congr 1
      have hflt : Finset.univ.filter (fun j : Fin (mV S) ↦ j.1 < k * mR S) =
          Finset.univ.filter (fun j : Fin (mV S) ↦ j.1 < min (mV S) (k * mR S)) := by
        ext j; simp
      rw [hflt]
      let eSub : {j : Fin (mV S) // j ∈ Finset.univ.filter (fun j : Fin (mV S) ↦
          j.1 < min (mV S) (k * mR S))} ≃ Fin (min (mV S) (k * mR S)) :=
        { toFun := fun x ↦ ⟨x.1.1, (Finset.mem_filter.mp x.2).2⟩
          invFun := fun y ↦ ⟨⟨y.1, lt_of_lt_of_le y.2 (Nat.min_le_left _ _)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun x ↦ by ext; rfl
          right_inv := fun y ↦ by ext; rfl }
      have hcard2 : (Finset.univ.filter (fun j : Fin (mV S) ↦ j.1 < min (mV S) (k * mR S))).card =
          Fintype.card (Fin (min (mV S) (k * mR S))) := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr eSub
      rw [hcard2, Fintype.card_fin]
    have hfin_Y : Module.finrank F (DirectSum idxY fun q ↦ q.1.repr) =
        ∑ S : TauCeti.SimpleClasses (FDRep F G), mV S * Module.finrank F S.repr := by
      rw [(DirectSum.linearEquivFunOnFintype F idxY (fun q ↦ q.1.repr)).finrank_eq,
        Module.finrank_pi_fintype, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.sum_const (b := Module.finrank F S.repr), Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hfin_range_ge : Module.finrank F (DirectSum idxGood fun p ↦ p.1.repr) ≤
        Module.finrank F (LinearMap.range ψ.toLinearMap) := by
      rw [← LinearMap.finrank_range_of_inj hincl_inj]
      exact Submodule.finrank_mono hsub_le
    have hsum_ψ := (LinearMap.range ψ.toLinearMap).finrank_quotient_add_finrank
    have hcod_le_sum :
        Module.finrank F ((DirectSum idxY fun q ↦ q.1.repr) ⧸ LinearMap.range ψ.toLinearMap) ≤
        ∑ S : TauCeti.SimpleClasses (FDRep F G),
          (mV S - min (mV S) (k * mR S)) * Module.finrank F S.repr := by
      have hdiff : Module.finrank F (DirectSum idxY fun q ↦ q.1.repr) -
          Module.finrank F (DirectSum idxGood fun p ↦ p.1.repr) =
          ∑ S : TauCeti.SimpleClasses (FDRep F G),
            (mV S - min (mV S) (k * mR S)) * Module.finrank F S.repr := by
        rw [hfin_Y, hfin_good, ← Finset.sum_tsub_distrib _ fun S _ ↦
          Nat.mul_le_mul_right _ (Nat.min_le_left _ _)]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Nat.mul_sub_right_distrib]
      omega
    have hterm_zero {S : TauCeti.SimpleClasses (FDRep F G)} (hnt : ¬isTrivialSimpleClass S) :
        (mV S - min (mV S) (k * mR S)) * Module.finrank F S.repr = 0 := by
      have hS := hthresh S
      simp only [hnt, ↓reduceIte, Nat.sub_zero] at hS
      rw [Nat.min_eq_left hS, Nat.sub_self, zero_mul]
    have hsum_triv : (∑ S : TauCeti.SimpleClasses (FDRep F G),
        (mV S - min (mV S) (k * mR S)) * Module.finrank F S.repr) ≤ r - 1 := by
      let S_triv := TauCeti.SimpleClasses.classOf (𝟙_ (FDRep F G))
      have honly : ∀ S : TauCeti.SimpleClasses (FDRep F G), S ≠ S_triv →
          (mV S - min (mV S) (k * mR S)) * Module.finrank F S.repr = 0 := by
        intro S hne
        apply hterm_zero
        rintro ⟨eS⟩
        apply hne
        rw [← TauCeti.SimpleClasses.classOf_repr S]
        exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso S.repr (𝟙_ (FDRep F G))).mpr ⟨eS⟩
      rw [Finset.sum_eq_single S_triv (fun S _ hne ↦ honly S hne)
        (fun hmem ↦ False.elim (hmem (Finset.mem_univ S_triv)))]
      have htriv_S : isTrivialSimpleClass S_triv :=
        ⟨TauCeti.SimpleClasses.classOfReprIso (𝟙_ (FDRep F G))⟩
      have hd1 : Module.finrank F S_triv.repr = 1 := finrank_eq_one_of_isTrivialSimpleClass htriv_S
      have hS := hthresh S_triv
      simp only [htriv_S, ↓reduceIte] at hS
      rw [hd1, mul_one]
      dsimp only [mV, mR] at hS ⊢
      omega
    omega

/-! #### Polynomial Nonvanishing for `(2) → (1)` in Theorem 3.4 -/

private noncomputable def realLinearToMvPoly {ι E : Type*} [Finite ι]
    [AddCommGroup E] [Module ℝ E] (b : Module.Basis ι ℝ E) (ℓ : E →ₗ[ℝ] ℝ) :
    MvPolynomial ι ℝ :=
  have : Fintype ι := Fintype.ofFinite ι
  ∑ i : ι, MvPolynomial.C (ℓ (b i)) * MvPolynomial.X i

private lemma eval_realLinearToMvPoly {ι E : Type*} [Finite ι]
    [AddCommGroup E] [Module ℝ E] (b : Module.Basis ι ℝ E) (ℓ : E →ₗ[ℝ] ℝ) (x : E) :
    MvPolynomial.eval (b.equivFun x) (realLinearToMvPoly b ℓ) = ℓ x := by
  let _ : Fintype ι := Fintype.ofFinite ι
  dsimp only [realLinearToMvPoly]
  conv_rhs => rw [← b.sum_equivFun x]
  simp only [map_sum, map_smul, smul_eq_mul, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Module.Basis.equivFun_apply]
  refine Finset.sum_congr (rfl : (Finset.univ : Finset ι) = Finset.univ) fun i _ ↦ mul_comm _ _

private noncomputable def evalComplexPolyPair {ι : Type*}
    (pq : MvPolynomial ι ℝ × MvPolynomial ι ℝ) (y : ι → ℝ) : ℂ :=
  (MvPolynomial.eval y pq.1 : ℂ) + (MvPolynomial.eval y pq.2 : ℂ) * Complex.I

private noncomputable def cPolyMul {ι : Type*} (a b : MvPolynomial ι ℝ × MvPolynomial ι ℝ) :
    MvPolynomial ι ℝ × MvPolynomial ι ℝ :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private lemma evalComplexPolyPair_mul {ι : Type*}
    (a b : MvPolynomial ι ℝ × MvPolynomial ι ℝ) (y : ι → ℝ) :
    evalComplexPolyPair (cPolyMul a b) y =
      evalComplexPolyPair a y * evalComplexPolyPair b y := by
  simp only [evalComplexPolyPair, cPolyMul, MvPolynomial.eval_mul, map_sub, map_add,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  calc
    ((MvPolynomial.eval y a.1 : ℂ) * MvPolynomial.eval y b.1 -
        (MvPolynomial.eval y a.2 : ℂ) * MvPolynomial.eval y b.2) +
        ((MvPolynomial.eval y a.1 : ℂ) * MvPolynomial.eval y b.2 +
          (MvPolynomial.eval y a.2 : ℂ) * MvPolynomial.eval y b.1) * Complex.I
      = ((MvPolynomial.eval y a.1 : ℂ) + (MvPolynomial.eval y a.2 : ℂ) * Complex.I) *
          ((MvPolynomial.eval y b.1 : ℂ) + (MvPolynomial.eval y b.2 : ℂ) * Complex.I) -
          (MvPolynomial.eval y a.2 : ℂ) * (MvPolynomial.eval y b.2 : ℂ) *
            (Complex.I ^ 2 + 1) := by ring
    _ = ((MvPolynomial.eval y a.1 : ℂ) + (MvPolynomial.eval y a.2 : ℂ) * Complex.I) *
          ((MvPolynomial.eval y b.1 : ℂ) + (MvPolynomial.eval y b.2 : ℂ) * Complex.I) := by
        simp [Complex.I_sq]

private lemma exists_mvPoly_normSq_rclikeLinear {ι E F : Type*} [Finite ι] [RCLike F]
    [AddCommGroup E] [Module F E] [Module ℝ E] [IsScalarTower ℝ F E]
    (b : Module.Basis ι ℝ E)
    {m : ℕ} (A : E → Matrix (Fin m) (Fin m) F)
    (hAlin : ∀ i j, ∃ L : E →ₗ[F] F, ∀ x : E, A x i j = L x) :
    ∃ P : MvPolynomial ι ℝ, ∀ x : E,
      ‖(A x).det‖ ^ 2 = MvPolynomial.eval (b.equivFun x) P := by
  choose L hL using hAlin
  have hentry (i j : Fin m) :
      ∃ pq : MvPolynomial ι ℝ × MvPolynomial ι ℝ,
        ∀ x : E, rclikeToComplex F (A x i j) = evalComplexPolyPair pq (b.equivFun x) := by
    let Lre : E →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ RCLike.re (L i j x)
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by
          change RCLike.re (L i j (r • x)) = r * RCLike.re (L i j x)
          rw [← algebraMap_smul F r x, map_smul]; simp }
    let Lim : E →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ RCLike.im (L i j x)
        map_add' := fun x y ↦ by simp
        map_smul' := fun r x ↦ by
          change RCLike.im (L i j (r • x)) = r * RCLike.im (L i j x)
          rw [← algebraMap_smul F r x, map_smul]; simp }
    refine ⟨(realLinearToMvPoly b Lre, realLinearToMvPoly b Lim), fun x ↦ ?_⟩
    rw [hL i j x, rclikeToComplex_apply, evalComplexPolyPair,
      eval_realLinearToMvPoly b Lre x, eval_realLinearToMvPoly b Lim x]
    rfl
  choose pq_entry hpq_entry using hentry
  have hterm (σ : Equiv.Perm (Fin m)) :
      ∃ pq : MvPolynomial ι ℝ × MvPolynomial ι ℝ,
        ∀ x : E, rclikeToComplex F (Equiv.Perm.sign σ • ∏ i : Fin m, A x (σ i) i) =
          evalComplexPolyPair pq (b.equivFun x) := by
    have hexProd : ∃ pqP : MvPolynomial ι ℝ × MvPolynomial ι ℝ,
        ∀ y : ι → ℝ, evalComplexPolyPair pqP y =
          ∏ i : Fin m, evalComplexPolyPair (pq_entry (σ i) i) y := by
      induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
      | empty => exact ⟨(1, 0), fun y ↦ by simp [evalComplexPolyPair]⟩
      | insert a s ha ih =>
        obtain ⟨pqS, hpqS⟩ := ih
        refine ⟨cPolyMul (pq_entry (σ a) a) pqS, fun y ↦ ?_⟩
        rw [evalComplexPolyPair_mul, hpqS y, Finset.prod_insert ha]
    obtain ⟨pqP, hpqP⟩ := hexProd
    let sgn : ℤ := (Equiv.Perm.sign σ : ℤ)
    refine ⟨(MvPolynomial.C (sgn : ℝ) * pqP.1, MvPolynomial.C (sgn : ℝ) * pqP.2), fun x ↦ ?_⟩
    rw [Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
    simp_rw [hpq_entry]
    rw [← hpqP (b.equivFun x)]
    simp only [evalComplexPolyPair, MvPolynomial.eval_mul, MvPolynomial.eval_C,
      Complex.ofReal_mul, Complex.ofReal_intCast]
    ring
  choose pq_term hpq_term using hterm
  let P_re : MvPolynomial ι ℝ := ∑ σ : Equiv.Perm (Fin m), (pq_term σ).1
  let P_im : MvPolynomial ι ℝ := ∑ σ : Equiv.Perm (Fin m), (pq_term σ).2
  refine ⟨P_re ^ 2 + P_im ^ 2, fun x ↦ ?_⟩
  have hdet : rclikeToComplex F ((A x).det) =
      (MvPolynomial.eval (b.equivFun x) P_re : ℂ) +
        (MvPolynomial.eval (b.equivFun x) P_im : ℂ) * Complex.I := by
    rw [Matrix.det_apply, map_sum]
    simp_rw [hpq_term _ x, evalComplexPolyPair]
    simp only [P_re, P_im, MvPolynomial.eval_sum, Complex.ofReal_sum, Finset.sum_add_distrib,
      Finset.sum_mul]
  have hre : (rclikeToComplex F (A x).det).re = MvPolynomial.eval (b.equivFun x) P_re := by
    rw [hdet]; simp
  have him : (rclikeToComplex F (A x).det).im = MvPolynomial.eval (b.equivFun x) P_im := by
    rw [hdet]; simp
  have hnsq : Complex.normSq (rclikeToComplex F (A x).det) = ‖(A x).det‖ ^ 2 := by
    have hrc : Complex.normSq (rclikeToComplex F (A x).det) =
        (RCLike.re (A x).det) ^ 2 + (RCLike.im (A x).det) ^ 2 := by
      simp [Complex.normSq_apply, rclikeToComplex_apply, sq]
    have hnorm_rc : ‖(A x).det‖ ^ 2 =
        (RCLike.re (A x).det) ^ 2 + (RCLike.im (A x).det) ^ 2 := by
      simpa [sq] using (RCLike.norm_sq_eq_def_ax (A x).det)
    rw [hrc, hnorm_rc]
  rw [← hnsq, Complex.normSq_apply, hre, him, sq, sq,
    MvPolynomial.eval_add, MvPolynomial.eval_mul, MvPolynomial.eval_mul]

private lemma finrank_span_range_ge_iff_exists_submatrix_det_ne_zero
    {F V α : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (w : α → V) (m : ℕ) :
    m ≤ Module.finrank F (Submodule.span F (Set.range w)) ↔
      ∃ (I : Fin m ↪ Fin (Module.finrank F V)) (J : Fin m ↪ α),
        ((Matrix.of fun a (p : α) ↦ (Module.finBasis F V).repr (w p) a).submatrix I J).det ≠ 0 := by
  classical
  let b := Module.finBasis F V
  let M : Matrix (Fin (Module.finrank F V)) α F := Matrix.of fun a p ↦ b.repr (w p) a
  constructor
  · intro hrank
    obtain ⟨b_sub, hb_sub, hb_span, hb_li⟩ := exists_linearIndependent F (Set.range w)
    have : Finite b_sub := LinearIndependent.finite hb_li
    have : Fintype b_sub := Fintype.ofFinite b_sub
    have hcard_b : Fintype.card b_sub = Module.finrank F (Submodule.span F (Set.range w)) := by
      rw [← hb_span]
      exact (Set.toFinset_card b_sub).symm.trans (finrank_span_set_eq_card hb_li).symm
    have hm_le_b : m ≤ Fintype.card b_sub := hcard_b ▸ hrank
    let embM : Fin m ↪ b_sub :=
      (Fin.castLEEmb hm_le_b).trans (Fintype.equivFin b_sub).symm.toEmbedding
    let pickJ (j : Fin m) : α := Classical.choose (hb_sub (embM j).2)
    have hpickJ (j : Fin m) : w (pickJ j) = (embM j).1 :=
      Classical.choose_spec (hb_sub (embM j).2)
    let J : Fin m ↪ α :=
      { toFun := pickJ
        inj' := fun j₁ j₂ heq ↦
          embM.injective (Subtype.ext (by rw [← hpickJ j₁, ← hpickJ j₂, heq])) }
    have hJ_li : LinearIndependent F (fun j : Fin m ↦ w (J j)) := by
      have hcomp : (fun j : Fin m ↦ w (J j)) = (fun x : b_sub ↦ x.1) ∘ embM := funext hpickJ
      rw [hcomp]
      exact hb_li.comp embM embM.injective
    have hcols_li :
        LinearIndependent F (fun j : Fin m ↦ fun a : Fin (Module.finrank F V) ↦ M a (J j)) := by
      have hmap : (fun j : Fin m ↦ fun a : Fin (Module.finrank F V) ↦ M a (J j)) =
          b.equivFun ∘ (fun j : Fin m ↦ w (J j)) := by
        ext j a; rfl
      rw [hmap]
      exact hJ_li.map' b.equivFun.toLinearMap b.equivFun.ker
    let A : Matrix (Fin (Module.finrank F V)) (Fin m) F := Matrix.of fun a j ↦ M a (J j)
    have hmulVec_inj : Function.Injective A.mulVecLin := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      rw [Fintype.linearIndependent_iff] at hcols_li
      refine funext (hcols_li u (funext fun a ↦ ?_))
      have hua := congr_fun hu a
      simpa [A, Matrix.mulVec, dotProduct, mul_comm] using hua
    have hspan_cols :
        Submodule.span F
          (Set.range fun a : Fin (Module.finrank F V) ↦ fun j : Fin m ↦ A a j) = ⊤ := by
      have hrange_eq : Submodule.span F
          (Set.range fun a : Fin (Module.finrank F V) ↦ fun j : Fin m ↦ A a j) =
          LinearMap.range Aᵀ.mulVecLin := by
        ext y
        simp only [Submodule.mem_span_range_iff_exists_fun, LinearMap.mem_range,
          Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.transpose_apply, dotProduct, funext_iff,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun j ↦ by simpa [mul_comm] using hc j⟩,
          fun ⟨c, hc⟩ ↦ ⟨c, fun j ↦ by simpa [mul_comm] using hc j⟩⟩
      rw [hrange_eq]
      apply Submodule.eq_top_of_finrank_eq
      have hrankT : Module.finrank F (LinearMap.range Aᵀ.mulVecLin) = Aᵀ.rank := rfl
      have hrankA : Module.finrank F (LinearMap.range A.mulVecLin) = A.rank := rfl
      rw [hrankT, Matrix.rank_transpose, ← hrankA, LinearMap.finrank_range_of_inj hmulVec_inj]
    obtain ⟨t_sub, ht_sub, ht_span, ht_li⟩ :=
      exists_linearIndependent F
        (Set.range fun a : Fin (Module.finrank F V) ↦ fun j : Fin m ↦ A a j)
    have : Finite t_sub := LinearIndependent.finite ht_li
    have : Fintype t_sub := Fintype.ofFinite t_sub
    have hcard_t : Fintype.card t_sub = m := by
      have htop : Submodule.span F t_sub = ⊤ := ht_span.trans hspan_cols
      have hfr := congrArg (fun U : Submodule F (Fin m → F) ↦ Module.finrank F U) htop
      rw [finrank_span_set_eq_card ht_li, finrank_top, Module.finrank_fin_fun] at hfr
      exact (Set.toFinset_card t_sub).symm.trans hfr
    let eI : Fin m ≃ t_sub := (Fintype.equivFinOfCardEq hcard_t).symm
    let pickI (i : Fin m) : Fin (Module.finrank F V) := Classical.choose (ht_sub (eI i).2)
    have hpickI (i : Fin m) : (fun j : Fin m ↦ A (pickI i) j) = (eI i).1 :=
      Classical.choose_spec (ht_sub (eI i).2)
    let I : Fin m ↪ Fin (Module.finrank F V) :=
      { toFun := pickI
        inj' := fun i₁ i₂ heq ↦
          eI.injective (Subtype.ext (by rw [← hpickI i₁, ← hpickI i₂, heq])) }
    have hI_li : LinearIndependent F (fun i : Fin m ↦ fun j : Fin m ↦ A (I i) j) := by
      have hcomp : (fun i : Fin m ↦ fun j : Fin m ↦ A (I i) j) = (fun x : t_sub ↦ x.1) ∘ eI :=
        funext hpickI
      rw [hcomp]
      exact ht_li.comp eI eI.injective
    let bI : Module.Basis (Fin m) F (Fin m → F) :=
      Module.Basis.mk hI_li (by
        have hsp : Submodule.span F (Set.range fun i : Fin m ↦ fun j : Fin m ↦ A (I i) j) = ⊤ :=
          Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card hI_li).trans (by simp))
        exact hsp.ge)
    let B : Matrix (Fin m) (Fin m) F :=
      LinearMap.toMatrix (Pi.basisFun F (Fin m)) (Pi.basisFun F (Fin m)) bI.equivFun.toLinearMap
    have hmul_one : B * (M.submatrix I J)ᵀ = 1 := by
      ext r c
      rw [Matrix.mul_apply, Matrix.one_apply]
      have hvec : bI.equivFun (bI c) r = (if r = c then (1 : F) else 0) := by
        rw [Module.Basis.equivFun_self]
        simp only [eq_comm]
      have hsum : ∑ i : Fin m, B r i * ((M.submatrix I J)ᵀ) i c = bI.equivFun (bI c) r := by
        have hbc : bI c = ∑ i : Fin m, bI c i • Pi.basisFun F (Fin m) i :=
          ((Pi.basisFun F (Fin m)).sum_repr (bI c)).symm
        have happ := congrArg (fun v : Fin m → F ↦ bI.equivFun v r) hbc
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at happ
        rw [happ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [B, LinearMap.toMatrix_apply, LinearEquiv.coe_coe, Pi.basisFun_repr,
          Matrix.transpose_apply, Matrix.submatrix, Matrix.of_apply, A, M, bI,
          Module.Basis.mk_apply]
        exact mul_comm _ _
      rw [hsum, hvec]
    refine ⟨I, J, ?_⟩
    rw [← Matrix.det_transpose]
    exact Matrix.det_ne_zero_of_left_inverse hmul_one
  · rintro ⟨I, J, hdet⟩
    have hcols_sub : LinearIndependent F (fun j : Fin m ↦ fun i : Fin m ↦ (M.submatrix I J) i j) :=
      Matrix.linearIndependent_cols_of_det_ne_zero hdet
    have hcols_full :
        LinearIndependent F (fun j : Fin m ↦ fun a : Fin (Module.finrank F V) ↦ M a (J j)) := by
      rw [Fintype.linearIndependent_iff] at hcols_sub ⊢
      intro c hc
      refine hcols_sub c (funext fun i ↦ ?_)
      have hci := congr_fun hc (I i)
      simpa [M, Matrix.submatrix] using hci
    have hw_li : LinearIndependent F (fun j : Fin m ↦ w (J j)) := by
      have hmap : (fun j : Fin m ↦ fun a : Fin (Module.finrank F V) ↦ M a (J j)) =
          b.equivFun ∘ (fun j : Fin m ↦ w (J j)) := by
        ext j a; rfl
      rw [hmap] at hcols_full
      exact hcols_full.of_comp b.equivFun.toLinearMap
    let hw_sub : Fin m → Submodule.span F (Set.range w) :=
      fun j ↦ ⟨w (J j), Submodule.subset_span ⟨J j, rfl⟩⟩
    have hw_sub_li : LinearIndependent F hw_sub := by
      rw [Fintype.linearIndependent_iff] at hw_li ⊢
      intro c hc
      exact hw_li c (by simpa [hw_sub] using congrArg Subtype.val hc)
    calc
      m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
      _ ≤ Module.finrank F (Submodule.span F (Set.range w)) :=
        hw_sub_li.fintype_card_le_finrank

private lemma generic_orbit_span_codim_of_exists {F G V : Type*} [RCLike F] [Group G]
    [Finite G] [Nontrivial G] [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (k : ℕ)
    (hex : ∃ v : Fin k → V,
      Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
        minNontrivialRepDim F G) :
    IsGenericCond fun v : Fin k → V ↦
      Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
        minNontrivialRepDim F G := by
  classical
  cases nonempty_fintype G
  let d := Module.finrank F V
  let r := minNontrivialRepDim F G
  have hr1 : 1 ≤ r := one_le_minNontrivialRepDim
  by_cases hdr : d < r
  · refine ⟨Set.univ, isGeneric_univ, fun v _ ↦ ?_⟩
    have hcod_le :
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) ≤ d := by
      have hsum := (Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))).finrank_quotient_add_finrank
      omega
    exact lt_of_le_of_lt hcod_le hdr
  · push Not at hdr
    let m := d - r + 1
    have hm_le : m ≤ d := by omega
    let bF := Module.finBasis F V
    let M : (Fin k → V) → Matrix (Fin d) (Fin k × G) F :=
      fun v ↦ Matrix.of fun a p ↦ bF.repr (ρ p.2 (v p.1)) a
    have hrange_eq (v : Fin k → V) :
        (⋃ i : Fin k, repOrbit ρ (v i)) = Set.range (fun p : Fin k × G ↦ ρ p.2 (v p.1)) := by
      ext y
      simp only [Set.mem_iUnion, mem_repOrbit_iff, Set.mem_range, Prod.exists]
    have hcod_iff (v : Fin k → V) :
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) < r ↔
          ∃ (I : Fin m ↪ Fin d) (J : Fin m ↪ Fin k × G),
            ((M v).submatrix I J).det ≠ 0 := by
      have hsum := (Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))).finrank_quotient_add_finrank
      have hlt_iff :
          Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) < r ↔
            m ≤ Module.finrank F (Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) := by
        dsimp only [m, d] at hsum ⊢
        omega
      rw [hlt_iff, hrange_eq v]
      exact finrank_span_range_ge_iff_exists_submatrix_det_ne_zero
        (fun p : Fin k × G ↦ ρ p.2 (v p.1)) m
    let _ : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ F V
    have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ F V
    let bR := Module.finBasis ℝ (Fin k → V)
    have hpoly_pair (p : (Fin m ↪ Fin d) × (Fin m ↪ Fin k × G)) :
        ∃ P : MvPolynomial (Fin (Module.finrank ℝ (Fin k → V))) ℝ,
          ∀ v : Fin k → V, ‖((M v).submatrix p.1 p.2).det‖ ^ 2 =
            MvPolynomial.eval (bR.equivFun v) P := by
      refine exists_mvPoly_normSq_rclikeLinear bR (fun v ↦ (M v).submatrix p.1 p.2) fun i j ↦ ?_
      refine ⟨{ toFun := fun v ↦ bF.repr (ρ (p.2 j).2 (v (p.2 j).1)) (p.1 i)
                map_add' := fun v₁ v₂ ↦ by simp
                map_smul' := fun c v ↦ by simp }, fun v ↦ rfl⟩
    choose P_sub hP_sub using hpoly_pair
    let P_tot : MvPolynomial (Fin (Module.finrank ℝ (Fin k → V))) ℝ :=
      ∑ p : (Fin m ↪ Fin d) × (Fin m ↪ Fin k × G), P_sub p
    let f_tot : (Fin k → V) → ℝ :=
      fun v ↦ ∑ p : (Fin m ↪ Fin d) × (Fin m ↪ Fin k × G), ‖((M v).submatrix p.1 p.2).det‖ ^ 2
    have hf_iff (v : Fin k → V) :
        f_tot v ≠ 0 ↔
          Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) < r := by
      rw [hcod_iff v]
      have hnonneg : ∀ p ∈ (Finset.univ : Finset ((Fin m ↪ Fin d) × (Fin m ↪ Fin k × G))),
          0 ≤ ‖((M v).submatrix p.1 p.2).det‖ ^ 2 := fun _ _ ↦ sq_nonneg _
      rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
      simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, not_forall,
        Prod.exists]
    obtain ⟨v₀, hv₀⟩ := hex
    have hgen : IsGeneric {v : Fin k → V | f_tot v ≠ 0} :=
      isGeneric_of_mvPolynomial_exists_ne_zero bR
        ⟨P_tot, fun v ↦ by simp only [f_tot, P_tot, MvPolynomial.eval_sum, hP_sub]⟩
        ⟨v₀, (hf_iff v₀).mpr hv₀⟩
    exact ⟨{v : Fin k → V | f_tot v ≠ 0}, hgen, fun v hv ↦ (hf_iff v).mp hv⟩

/-- **Theorem 3.4 (`\label{thm:complex-orbit-span-equivalence}`)**: for a finite-dimensional
representation `ρ` of a nontrivial finite group `G` over `F ∈ {ℝ, ℂ}` (`[RCLike F]`), the
following four conditions are equivalent:
1. For generic `(v_0, …, v_{k-1}) ∈ V^k`, `codim(span ⋃_i G v_i) < r`.
2. There exists `(v_0, …, v_{k-1}) ∈ V^k` with `codim(span ⋃_i G v_i) < r`.
3. There exists a `G`-equivariant linear map `φ : (F[G])^k → V` with `corank(φ) < r`.
4. `k` satisfies the multiplicity threshold `SatisfiesConcreteRecoveryThreshold ρ k`. -/
theorem orbit_span_codim_tfae {F G V : Type*} [RCLike F] [Group G] [Finite G] [Nontrivial G]
    [NormedAddCommGroup V] [NormedSpace F V] [FiniteDimensional F V]
    (ρ : Representation F G V) (k : ℕ) :
    List.TFAE [
      IsGenericCond fun v : Fin k → V ↦
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G,
      ∃ v : Fin k → V,
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G,
      ∃ φ : (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G).IntertwiningMap ρ,
        Module.finrank F (V ⧸ LinearMap.range φ.toLinearMap) < minNontrivialRepDim F G,
      SatisfiesConcreteRecoveryThreshold ρ k
    ] := by
  have h12 :
      (IsGenericCond fun v : Fin k → V ↦
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G) →
      (∃ v : Fin k → V,
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G) :=
    fun h ↦ h.exists_mem
  have h23 :
      (∃ v : Fin k → V,
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G) ↔
      (∃ φ : (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G).IntertwiningMap ρ,
        Module.finrank F (V ⧸ LinearMap.range φ.toLinearMap) < minNontrivialRepDim F G) := by
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨φ, hφ⟩ := exists_intertwiningMap_regTuple_eq ρ k v
      refine ⟨φ, ?_⟩
      rw [range_intertwiningMap_regTuple_eq_span ρ k φ]
      have hunion :
          (⋃ i : Fin k, repOrbit ρ (φ (regTupleBasisVec F G k i))) =
            ⋃ i : Fin k, repOrbit ρ (v i) :=
        Set.iUnion_congr fun i ↦ by rw [hφ i]
      rw [hunion]
      exact hv
    · rintro ⟨φ, hφ⟩
      refine ⟨fun i ↦ φ (regTupleBasisVec F G k i), ?_⟩
      rwa [← range_intertwiningMap_regTuple_eq_span ρ k φ]
  have h34 :
      (∃ φ : (Representation.pi fun _ : Fin k ↦ Representation.leftRegular F G).IntertwiningMap ρ,
        Module.finrank F (V ⧸ LinearMap.range φ.toLinearMap) < minNontrivialRepDim F G) ↔
      SatisfiesConcreteRecoveryThreshold ρ k :=
    exists_intertwiningMap_codim_lt_iff_threshold ρ k
  have h21 :
      (∃ v : Fin k → V,
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G) →
      (IsGenericCond fun v : Fin k → V ↦
        Module.finrank F (V ⧸ Submodule.span F (⋃ i : Fin k, repOrbit ρ (v i))) <
          minNontrivialRepDim F G) :=
    generic_orbit_span_codim_of_exists ρ k
  tfae_have 1 → 2 := h12
  tfae_have 2 ↔ 3 := h23
  tfae_have 3 ↔ 4 := h34
  tfae_have 2 → 1 := h21
  tfae_finish

end ConcreteRecoveryThreshold

end Papers.arxiv_2411_17434
