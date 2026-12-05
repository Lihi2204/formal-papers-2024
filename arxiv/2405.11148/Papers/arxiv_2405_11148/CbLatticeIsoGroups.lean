module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timur Oikhberg, Mary Angelica Tursi,
   "Lattice renormings of $C_0(X)$ spaces", arXiv:2405.11148 (v1), https://arxiv.org/abs/2405.11148.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_11148.BoundedLatticeIsoGroups

import PaperLib.Topology.ContinuousMap.ExtremePoints

/-!
# Section 6 (Part 2): Lattice Automorphisms and Displayability on $C_b(X, \mathbb{R})$

Formalizes the final part of Section 6 of Timur Oikhberg and Mary Angelica Tursi,
*Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`, L2072–2094) inside
`Papers.arxiv_2405_11148`:

- **Proposition `\label{p:isomorphisms of Cb}`**: weighted-composition representation of every
  `T : LatticeEquiv (X →ᵇ ℝ)` on a metric space `X` as `(T f) t = a t * f (φ t)` with `inf a > 0`,
  `φ : X ≃ₜ X`, and `‖a‖ = ‖T‖`, bundled with functoriality of `cbLatticeHomeomorph` and
  `cbLatticeWeight`.
- **Canonical restriction `restrictCbToC0 : LatticeEquiv (X →ᵇ ℝ) →* LatticeEquiv C₀(X, ℝ)`**:
  for a locally compact metric space `X`, every `T : LatticeEquiv (X →ᵇ ℝ)` preserves `C₀(X, ℝ)`
  (`(restrictCbToC0 T f).toBCF = T f.toBCF`), `restrictCbToC0` is injective and SOT-continuous, and
  for compact `X` it upgrades to a topological group isomorphism `restrictCbToC0Equiv`.
- **Displayability of `C_b(X)` groups on `C₀(X, ℝ)`**: sharp repaired general theorem
  `isDisplayableOn_c0_of_cb_embedding` (requiring `restrictCbToC0 ∘ Subtype.val` to be a closed SOT
  embedding on `G`; cf. `ErrataCounterexamples.not_isDisplayableOn_erratumTwoGroup` for necessity
  on noncompact `X`) and unconditional compact-domain theorem `isDisplayableOn_c0_of_cb_compact`.

## Source correspondence

- `\label{p:isomorphisms of Cb}` (`arXiv:2405.11148v1`, Sec. 6, L2076–2094):
  `cbLatticeHomeomorph`, `cbLatticeWeight`, `latticeEquiv_cb_representation`,
  `restrictCbToC0`, `toBCF_restrictCbToC0_apply`, `restrictCbToC0_injective`,
  `continuous_restrictCbToC0`, `restrictCbToC0Equiv`, `isDisplayableOn_c0_of_cb_embedding`,
  `isDisplayableOn_c0_of_cb_compact`.

## Formalization Notes

- In `arXiv:2405.11148v1`, L2083, the prose corollary states that any relatively SOT-closed bounded
  group `G ≤ LatticeEquiv (X →ᵇ ℝ)` on a locally compact Polish space `X` satisfying the
  equicontinuity and nowhere-dense orbit conditions can be displayed on `C₀(X, ℝ)`. On noncompact
  `X`, `restrictCbToC0` is injective and SOT-continuous (`C_b`-SOT → `C₀`-SOT) need not be a
  topological embedding nor have `C₀`-SOT-closed image; `ErrataCounterexamples.erratumTwoGroup`
  gives an uncountable `C_b`-SOT-discrete closed subgroup of `LatticeEquiv (ErratumTwoPoint →ᵇ ℝ)`
  satisfying all stated conditions that cannot embed into the second-countable group
  `LatticeIsometry (RenormedLattice N hN)`. Adding `Topology.IsClosedEmbedding` of the restriction
  map on `G` restores the conclusion (`isDisplayableOn_c0_of_cb_embedding`), and when `X` is
  compact this condition holds automatically (`isDisplayableOn_c0_of_cb_compact`).
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace UniformSpace
open scoped Topology Uniformity ZeroAtInfty BoundedContinuousFunction

/-! ### 1. Representation of `LatticeEquiv (X →ᵇ ℝ)` -/

section CbRepresentation

variable {X : Type*} [MetricSpace X]

/-- Underlying homeomorphism `φ_T : X ≃ₜ X` of `T : LatticeEquiv (X →ᵇ ℝ)` on a metric space `X`. -/
noncomputable def cbLatticeHomeomorph (T : LatticeEquiv (X →ᵇ ℝ)) : X ≃ₜ X :=
  BoundedContinuousFunction.latticeHomeomorph T.toContinuousLinearEquiv.toLinearEquiv T.map_sup'

/-- Bounded continuous strictly positive weight `a_T : X →ᵇ ℝ` of `T : LatticeEquiv (X →ᵇ ℝ)`. -/
noncomputable def cbLatticeWeight (T : LatticeEquiv (X →ᵇ ℝ)) : X →ᵇ ℝ :=
  BoundedContinuousFunction.latticeWeight T.toContinuousLinearEquiv.toLinearEquiv T.map_sup'

theorem cbLatticeHomeomorph_def (T : LatticeEquiv (X →ᵇ ℝ)) :
    cbLatticeHomeomorph T =
      BoundedContinuousFunction.latticeHomeomorph T.toContinuousLinearEquiv.toLinearEquiv
        T.map_sup' := rfl

theorem cbLatticeWeight_def (T : LatticeEquiv (X →ᵇ ℝ)) :
    cbLatticeWeight T =
      BoundedContinuousFunction.latticeWeight T.toContinuousLinearEquiv.toLinearEquiv
        T.map_sup' := rfl

/-- Pointwise weighted-composition formula
`(T f) t = cbLatticeWeight T t * f (cbLatticeHomeomorph T t)`. -/
theorem apply_eq_cbLatticeWeight_mul (T : LatticeEquiv (X →ᵇ ℝ)) (f : X →ᵇ ℝ) (t : X) :
    T f t = cbLatticeWeight T t * f (cbLatticeHomeomorph T t) :=
  BoundedContinuousFunction.apply_eq_latticeWeight_mul T.toContinuousLinearEquiv.toLinearEquiv
    T.map_sup' f t

/-- `cbLatticeWeight T` is bounded away from zero (`inf a_T > 0`). -/
theorem exists_lower_bound_cbLatticeWeight (T : LatticeEquiv (X →ᵇ ℝ)) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : X, m ≤ cbLatticeWeight T t :=
  BoundedContinuousFunction.exists_lower_bound_latticeWeight
    T.toContinuousLinearEquiv.toLinearEquiv T.map_sup'

/-- Operator-norm identity `‖cbLatticeWeight T‖ = ‖T‖`. -/
theorem norm_cbLatticeWeight (T : LatticeEquiv (X →ᵇ ℝ)) :
    ‖cbLatticeWeight T‖ = ‖(T.toContinuousLinearEquiv : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))‖ := by
  have heq : (BoundedContinuousFunction.toContinuousLinearEquiv
      T.toContinuousLinearEquiv.toLinearEquiv T.map_sup' : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) =
      (T.toContinuousLinearEquiv : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) := by
    ext f t; rfl
  rw [cbLatticeWeight_def, BoundedContinuousFunction.norm_latticeWeight, heq]

/-- Every `T : LatticeEquiv (X →ᵇ ℝ)` on a metric space `X` is uniquely represented as
`(T f) t = a t * f (φ t)` for a homeomorphism `φ : X ≃ₜ X` and a weight `a : X →ᵇ ℝ` bounded
away from `0` with `‖a‖ = ‖T‖`. -/
theorem latticeEquiv_cb_representation (T : LatticeEquiv (X →ᵇ ℝ)) :
    ∃! p : (X ≃ₜ X) × (X →ᵇ ℝ),
      (∃ m : ℝ, 0 < m ∧ ∀ t : X, m ≤ p.2 t) ∧
      ‖p.2‖ = ‖(T.toContinuousLinearEquiv : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))‖ ∧
      ∀ (f : X →ᵇ ℝ) (t : X), T f t = p.2 t * f (p.1 t) := by
  have heq : (BoundedContinuousFunction.toContinuousLinearEquiv
      T.toContinuousLinearEquiv.toLinearEquiv T.map_sup' : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) =
      (T.toContinuousLinearEquiv : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) := by
    ext f t; rfl
  have h := BoundedContinuousFunction.existsUnique_latticeEquiv
    T.toContinuousLinearEquiv.toLinearEquiv T.map_sup'
  rw [heq] at h
  exact h

@[simp, grind =]
theorem cbLatticeHomeomorph_one :
    cbLatticeHomeomorph (1 : LatticeEquiv (X →ᵇ ℝ)) = Homeomorph.refl X :=
  BoundedContinuousFunction.latticeHomeomorph_refl

@[simp, grind =]
theorem cbLatticeWeight_one :
    cbLatticeWeight (1 : LatticeEquiv (X →ᵇ ℝ)) = 1 :=
  BoundedContinuousFunction.latticeWeight_refl

@[simp, grind =]
theorem cbLatticeHomeomorph_mul (S T : LatticeEquiv (X →ᵇ ℝ)) :
    cbLatticeHomeomorph (S * T) = (cbLatticeHomeomorph S).trans (cbLatticeHomeomorph T) :=
  BoundedContinuousFunction.latticeHomeomorph_trans T.toContinuousLinearEquiv.toLinearEquiv
    T.map_sup' S.toContinuousLinearEquiv.toLinearEquiv S.map_sup' (S * T).map_sup'

@[simp, grind =]
theorem cbLatticeWeight_mul_apply (S T : LatticeEquiv (X →ᵇ ℝ)) (t : X) :
    cbLatticeWeight (S * T) t =
      cbLatticeWeight S t * cbLatticeWeight T (cbLatticeHomeomorph S t) :=
  BoundedContinuousFunction.latticeWeight_trans_apply T.toContinuousLinearEquiv.toLinearEquiv
    T.map_sup' S.toContinuousLinearEquiv.toLinearEquiv S.map_sup' (S * T).map_sup' t

/-- Canonical restriction group homomorphism `LatticeEquiv (X →ᵇ ℝ) →* LatticeEquiv C₀(X, ℝ)`. -/
noncomputable def restrictCbToC0 : LatticeEquiv (X →ᵇ ℝ) →* LatticeEquiv C₀(X, ℝ) where
  toFun T := weightedBCFLatticeEquiv (cbLatticeHomeomorph T) (cbLatticeWeight T)
    (exists_lower_bound_cbLatticeWeight T)
  map_one' := by ext f t; simp
  map_mul' S T := by ext f t; simp [mul_assoc]

@[simp, grind =]
theorem restrictCbToC0_apply (T : LatticeEquiv (X →ᵇ ℝ)) (f : C₀(X, ℝ)) (t : X) :
    restrictCbToC0 T f t = cbLatticeWeight T t * f (cbLatticeHomeomorph T t) := rfl

/-- `restrictCbToC0 T` agrees with `T` on `C₀(X, ℝ)` embedded in `X →ᵇ ℝ` via `toBCF`. -/
@[simp, grind =]
theorem toBCF_restrictCbToC0_apply (T : LatticeEquiv (X →ᵇ ℝ)) (f : C₀(X, ℝ)) :
    (restrictCbToC0 T f).toBCF = T f.toBCF := by
  ext t
  change restrictCbToC0 T f t = T f.toBCF t
  rw [restrictCbToC0_apply, apply_eq_cbLatticeWeight_mul]
  rfl

/-- `restrictCbToC0` is continuous from `C_b`-SOT to `C₀`-SOT. -/
theorem continuous_restrictCbToC0 :
    Continuous (restrictCbToC0 (X := X)) := by
  rw [LatticeEquiv.continuous_iff_forall_continuous_eval]
  intro f
  rw [ZeroAtInftyContinuousMap.isometry_toBCF.isEmbedding.continuous_iff]
  have heq : (ZeroAtInftyContinuousMap.toBCF : C₀(X, ℝ) → X →ᵇ ℝ) ∘
      (fun T : LatticeEquiv (X →ᵇ ℝ) ↦ restrictCbToC0 T f) = fun T ↦ T f.toBCF := by
    ext T t; exact DFunLike.congr_fun (toBCF_restrictCbToC0_apply T f) t
  rw [heq]
  exact continuous_eval_const (F := LatticeEquiv (X →ᵇ ℝ)) f.toBCF

end CbRepresentation

/-! ### 2. Restriction `LatticeEquiv (X →ᵇ ℝ) →* LatticeEquiv C₀(X, ℝ)` and `C_b` displays -/

section CbToC0

variable {X : Type*} [MetricSpace X] [LocallyCompactSpace X]

@[simp, grind =]
theorem latticeHomeomorph_restrictCbToC0 (T : LatticeEquiv (X →ᵇ ℝ)) :
    (restrictCbToC0 T).latticeHomeomorph = cbLatticeHomeomorph T :=
  LatticeEquiv.latticeHomeomorph_weightedBCFLatticeEquiv (cbLatticeHomeomorph T)
    (cbLatticeWeight T) (exists_lower_bound_cbLatticeWeight T)

@[simp, grind =]
theorem latticeWeight_restrictCbToC0 (T : LatticeEquiv (X →ᵇ ℝ)) :
    (restrictCbToC0 T).latticeWeight = cbLatticeWeight T :=
  LatticeEquiv.latticeWeight_weightedBCFLatticeEquiv (cbLatticeHomeomorph T)
    (cbLatticeWeight T) (exists_lower_bound_cbLatticeWeight T)

@[simp, grind =]
theorem opNorm_restrictCbToC0 (T : LatticeEquiv (X →ᵇ ℝ)) :
    ‖((restrictCbToC0 T).toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ =
      ‖(T.toContinuousLinearEquiv : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))‖ := by
  rw [(restrictCbToC0 T).opNorm_eq_norm_latticeWeight, latticeWeight_restrictCbToC0,
    norm_cbLatticeWeight]

/-- On a locally compact metric space, every `T : LatticeEquiv (X →ᵇ ℝ)` is uniquely determined by
its restriction to `C₀(X, ℝ)`. -/
theorem restrictCbToC0_injective :
    Function.Injective (restrictCbToC0 (X := X)) := by
  intro S T hST
  have hlin := BoundedContinuousFunction.eq_of_eqOn_range_toBCF S.map_sup' T.map_sup' fun f ↦ by
    change S f.toBCF = T f.toBCF
    rw [← toBCF_restrictCbToC0_apply, hST, toBCF_restrictCbToC0_apply]
  exact LatticeEquiv.ext fun g ↦ DFunLike.congr_fun hlin g

/-- On a compact space, `ZeroAtInftyContinuousMap.toBCF` upgrades to a `⊔`-preserving surjective
linear isometry `C₀(X, ℝ) ≃ₗᵢ[ℝ] (X →ᵇ ℝ)`. -/
noncomputable def toBCFLinearIsometryEquiv {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] :
    C₀(Y, ℝ) ≃ₗᵢ[ℝ] (Y →ᵇ ℝ) where
  toFun := ZeroAtInftyContinuousMap.toBCF
  invFun g := ⟨g.toContinuousMap, by simp [cocompact_eq_bot]⟩
  left_inv _ := ZeroAtInftyContinuousMap.ext fun _ ↦ rfl
  right_inv _ := BoundedContinuousFunction.ext fun _ ↦ rfl
  map_add' _ _ := BoundedContinuousFunction.ext fun _ ↦ rfl
  map_smul' _ _ := BoundedContinuousFunction.ext fun _ ↦ rfl
  norm_map' f := ZeroAtInftyContinuousMap.norm_toBCF_eq_norm (f := f)

@[simp]
theorem toBCFLinearIsometryEquiv_apply {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (f : C₀(Y, ℝ)) :
    toBCFLinearIsometryEquiv f = f.toBCF := rfl

@[simp]
theorem toBCFLinearIsometryEquiv_symm_apply {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    (g : Y →ᵇ ℝ) (y : Y) :
    (toBCFLinearIsometryEquiv.symm g) y = g y := rfl

omit [LocallyCompactSpace X] in
/-- When `X` is a compact metric space, `restrictCbToC0` upgrades to a topological group
isomorphism `LatticeEquiv (X →ᵇ ℝ) ≃ₜ* LatticeEquiv C₀(X, ℝ)` under SOT. -/
noncomputable def restrictCbToC0Equiv [CompactSpace X] :
    LatticeEquiv (X →ᵇ ℝ) ≃ₜ* LatticeEquiv C₀(X, ℝ) where
  toFun := restrictCbToC0
  invFun U :=
    let e := toBCFLinearIsometryEquiv (Y := X)
    { toContinuousLinearEquiv := e.symm.toContinuousLinearEquiv.trans
        (U.toContinuousLinearEquiv.trans e.toContinuousLinearEquiv)
      map_sup' := fun g₁ g₂ ↦ by
        ext t
        change (U (e.symm (g₁ ⊔ g₂))).toBCF t = max ((U (e.symm g₁)).toBCF t)
          ((U (e.symm g₂)).toBCF t)
        have hsup : e.symm (g₁ ⊔ g₂) = e.symm g₁ ⊔ e.symm g₂ := by ext s; rfl
        rw [hsup, U.map_sup]; rfl }
  left_inv T := by
    let e := toBCFLinearIsometryEquiv (Y := X)
    refine LatticeEquiv.ext fun g ↦ ?_
    change e (restrictCbToC0 T (e.symm g)) = T g
    rw [toBCFLinearIsometryEquiv_apply, toBCF_restrictCbToC0_apply]
    have hg : (e.symm g).toBCF = g := e.apply_symm_apply g
    rw [hg]
  right_inv U := LatticeEquiv.ext fun f ↦
    ZeroAtInftyContinuousMap.toBCF_injective X ℝ <| by
      rw [toBCF_restrictCbToC0_apply]
      change toBCFLinearIsometryEquiv (U (toBCFLinearIsometryEquiv.symm f.toBCF)) = (U f).toBCF
      have hsymm : toBCFLinearIsometryEquiv.symm f.toBCF = f :=
        toBCFLinearIsometryEquiv.symm_apply_apply f
      rw [hsymm]; rfl
  map_mul' := restrictCbToC0.map_mul'
  continuous_toFun := continuous_restrictCbToC0
  continuous_invFun := by
    let e := toBCFLinearIsometryEquiv (Y := X)
    rw [LatticeEquiv.continuous_iff_forall_continuous_eval]
    intro g
    exact e.continuous.comp (continuous_eval_const (F := LatticeEquiv C₀(X, ℝ)) (e.symm g))

omit [LocallyCompactSpace X] in
@[simp]
theorem restrictCbToC0Equiv_apply [CompactSpace X] (T : LatticeEquiv (X →ᵇ ℝ)) :
    restrictCbToC0Equiv T = restrictCbToC0 T := rfl

omit [LocallyCompactSpace X] in
theorem toMonoidHom_restrictCbToC0Equiv [CompactSpace X] :
    (restrictCbToC0Equiv (X := X)).toMonoidHom = restrictCbToC0 := rfl

/-- Displayability criterion for bounded subgroups `G ≤ LatticeEquiv (X →ᵇ ℝ)` on a locally
compact Polish metric space `X`: if `G` is bounded, the restriction `G → LatticeEquiv C₀(X, ℝ)`
is a closed SOT embedding, the weights `{cbLatticeWeight g}` and homeomorphisms
`{cbLatticeHomeomorph g}` are locally equicontinuous, and all orbits in `X` are nowhere dense,
then `G` is displayable on `C₀(X, ℝ)`. -/
theorem isDisplayableOn_c0_of_cb_embedding [PolishSpace X]
    (G : Subgroup (LatticeEquiv (X →ᵇ ℝ)))
    (hG_bdd : IsBoundedLatticeEquivGroup G)
    (hemb : Topology.IsClosedEmbedding
      (fun g : G ↦ restrictCbToC0 (X := X) g.1))
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (cbLatticeWeight g.1 : X → ℝ)))
    (hφ_eq : IsLocallyEquicontinuous (fun g : G ↦ (cbLatticeHomeomorph g.1 : X → X)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ cbLatticeHomeomorph g.1 x)) :
    IsDisplayableOn G C₀(X, ℝ) := by
  let ψ : G →* LatticeEquiv C₀(X, ℝ) := restrictCbToC0.comp G.subtype
  let G₀ : Subgroup (LatticeEquiv C₀(X, ℝ)) := ψ.range
  have heq_range : (G₀ : Set (LatticeEquiv C₀(X, ℝ))) =
      Set.range (fun g : G ↦ restrictCbToC0 g.1) := by
    ext U; simp [G₀, ψ]
  have hG₀_closed : IsClosed (G₀ : Set (LatticeEquiv C₀(X, ℝ))) := by
    rw [heq_range]; exact hemb.isClosed_range
  have hG₀_bdd : IsBoundedLatticeEquivGroup G₀ := by
    rw [isBoundedLatticeEquivGroup_iff_bddAbove_opNorm]
    obtain ⟨M, hM⟩ := (isBoundedLatticeEquivGroup_iff_bddAbove_opNorm G).mp hG_bdd
    refine ⟨M, Set.forall_mem_range.mpr fun g₀ ↦ ?_⟩
    obtain ⟨g, hg⟩ := g₀.2
    have hop : ‖(g₀.1.toContinuousLinearEquiv : C₀(X, ℝ) →L[ℝ] C₀(X, ℝ))‖ =
        ‖(g.1.toContinuousLinearEquiv : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))‖ := by
      have h0 : g₀.1 = restrictCbToC0 g.1 := hg.symm
      rw [h0, opNorm_restrictCbToC0]
    exact hop ▸ hM ⟨g, rfl⟩
  have ha₀_eq : IsLocallyEquicontinuous (fun g₀ : G₀ ↦ (g₀.1.latticeWeight : X → ℝ)) := by
    rw [isLocallyEquicontinuous_iff_metric]
    intro K hK ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := isLocallyEquicontinuous_iff_metric.mp ha_eq K hK ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy g₀ ↦ ?_⟩
    obtain ⟨g, hg⟩ := g₀.2
    have h0 : g₀.1.latticeWeight = cbLatticeWeight g.1 := by
      have h1 : g₀.1 = restrictCbToC0 g.1 := hg.symm
      rw [h1, latticeWeight_restrictCbToC0]
    rw [h0]; exact hδ_bound x hx y hy hxy g
  have hφ₀_eq : IsLocallyEquicontinuous (fun g₀ : G₀ ↦ (g₀.1.latticeHomeomorph : X → X)) := by
    rw [isLocallyEquicontinuous_iff_metric]
    intro K hK ε hε
    obtain ⟨δ, hδ, hδ_bound⟩ := isLocallyEquicontinuous_iff_metric.mp hφ_eq K hK ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy g₀ ↦ ?_⟩
    obtain ⟨g, hg⟩ := g₀.2
    have h0 : g₀.1.latticeHomeomorph = cbLatticeHomeomorph g.1 := by
      have h1 : g₀.1 = restrictCbToC0 g.1 := hg.symm
      rw [h1, latticeHomeomorph_restrictCbToC0]
    rw [h0]; exact hδ_bound x hx y hy hxy g
  have hnd₀ : ∀ x : X, IsNowhereDense (Set.range fun g₀ : G₀ ↦ g₀.1.latticeHomeomorph x) :=
    fun x ↦ by
      have horb : (Set.range fun g₀ : G₀ ↦ g₀.1.latticeHomeomorph x) =
          Set.range fun g : G ↦ cbLatticeHomeomorph g.1 x := by
        ext y; simp only [Set.mem_range]; constructor
        · rintro ⟨g₀, rfl⟩
          obtain ⟨g, hg⟩ := g₀.2
          refine ⟨g, ?_⟩
          have h1 : g₀.1 = restrictCbToC0 g.1 := hg.symm
          rw [h1, latticeHomeomorph_restrictCbToC0]
        · rintro ⟨g, rfl⟩
          refine ⟨⟨ψ g, g, rfl⟩, ?_⟩
          change (restrictCbToC0 g.1).latticeHomeomorph x = cbLatticeHomeomorph g.1 x
          rw [latticeHomeomorph_restrictCbToC0]
      rw [horb]; exact hnd x
  have hdisp₀ : IsDisplayableOn G₀ C₀(X, ℝ) :=
    isDisplayableOn_of_isBounded_isLocallyEquicontinuous G₀ hG₀_bdd hG₀_closed ha₀_eq hφ₀_eq hnd₀
  let e : G ≃ G₀ := Equiv.ofBijective ψ.rangeRestrict
    ⟨fun _ _ h ↦ hemb.injective (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
  have hind : Topology.IsInducing e :=
    Topology.IsInducing.of_comp (hemb.continuous.subtype_mk _) continuous_subtype_val
      hemb.isInducing
  let iso : G ≃ₜ* G₀ :=
    { e.toHomeomorphOfIsInducing hind with map_mul' := ψ.rangeRestrict.map_mul' }
  exact hdisp₀.of_continuousMulEquiv iso

/-- Unconditional compact-domain specialization of `isDisplayableOn_c0_of_cb_embedding`: on a
compact Polish metric space `X`, any bounded, relatively SOT-closed subgroup
`G ≤ LatticeEquiv (X →ᵇ ℝ)` with locally equicontinuous weights and homeomorphisms and
nowhere-dense orbits is displayable on `C₀(X, ℝ)`. -/
theorem isDisplayableOn_c0_of_cb_compact [CompactSpace X] [PolishSpace X]
    (G : Subgroup (LatticeEquiv (X →ᵇ ℝ)))
    (hG_bdd : IsBoundedLatticeEquivGroup G)
    (hG_closed : IsClosed (G : Set (LatticeEquiv (X →ᵇ ℝ))))
    (ha_eq : IsLocallyEquicontinuous (fun g : G ↦ (cbLatticeWeight g.1 : X → ℝ)))
    (hφ_eq : IsLocallyEquicontinuous (fun g : G ↦ (cbLatticeHomeomorph g.1 : X → X)))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦ cbLatticeHomeomorph g.1 x)) :
    IsDisplayableOn G C₀(X, ℝ) := by
  have hemb : Topology.IsClosedEmbedding
      (fun g : G ↦ restrictCbToC0 (X := X) g.1) :=
    (restrictCbToC0Equiv (X := X)).toHomeomorph.isClosedEmbedding.comp
      hG_closed.isClosedEmbedding_subtypeVal
  exact isDisplayableOn_c0_of_cb_embedding G hG_bdd hemb ha_eq hφ_eq hnd

end CbToC0

end Papers.arxiv_2405_11148

end
