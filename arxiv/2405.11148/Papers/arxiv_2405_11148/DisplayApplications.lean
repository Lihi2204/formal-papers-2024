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

public import PaperLib.Topology.Algebra.Group.MalickiSolecki
public import PaperLib.Topology.ContinuousMap.ExtremePoints
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2405_11148.MainTheorem
public import Papers.arxiv_2405_11148.SOTConvergence

import PaperLib.Topology.CompactOpen.Ascoli
import PaperLib.Topology.ContinuousMap.Cocompact.Density
import PaperLib.Topology.ContinuousMap.StoneWeierstrass.Unitization
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Section 5: Applications of the Main Renorming Theorem

Formalizes Section 5 of Timur Oikhberg and Mary Angelica Tursi,
*Lattice renormings of $C_0(X)$ spaces* (`arXiv:2405.11148v1`) inside
`Papers.arxiv_2405_11148`:

- **SOT-compact subgroups**: using the SOT-to-compact-open
  continuity of `T ↦ T.latticeHomeomorph` together with converse Ascoli equicontinuity
  (`ContinuousMap.equicontinuousOn_of_isCompact`), any SOT-compact subgroup of
  `LatticeIsometry C₀(X, ℝ)` with nowhere-dense orbits is realized by a renorming
  `‖·‖ ≤ N ≤ C‖·‖` for every `C > 1`.
- **Lattice-isometric transfer**: transporting `HasDisplay` and `IsDisplayableOn` across any
  `⊔`-preserving surjective linear isometry `e : E ≃ₗᵢ[ℝ] F` (`C₀(X × (ℕ → X), ℝ) ≃ₗᵢ C(ℕ → X, ℝ)`
  and `C₀(Circle × Circle, ℝ) ≃ₗᵢ C(Circle × Circle, ℝ)`).
- **Product extension theorem**: displaying `G` on `C₀(X × L, ℝ)`
  for any locally compact Polish nonempty perfect space `L`, together with the three specializations
  `C₀(X × unitInterval, ℝ)`, `C₀(X × X, ℝ)` (for perfect `X`), and `C(ℕ → X, ℝ)` (for compact `X`).
- **Torus remark & Malicki–Solecki universal display**:
  displayability of `Circle` on `C(Circle × Circle, ℝ)`, and realization of every locally compact
  Polish group `G` and all of its closed subgroups `H ≤ G` on
  `C₀(MalickiSoleckiSpace G × ULift unitInterval, ℝ)` (and `C₀(MalickiSoleckiSpace G × unitInterval,
  ℝ)`).

## Source correspondence

- `\label{p:compact bounded groups}` (`arXiv:2405.11148v1`, Sec. 5, L1846–1855):
  `exists_renorming_of_isCompact_sot`, `exists_renorming_eq_latticeEquiv_range_of_isCompact_sot`,
  `hasDisplay_of_isCompact_sot`, `isDisplayableOn_of_isCompact_sot`.
- `\label{t:expanded-theorem}` (`arXiv:2405.11148v1`, Sec. 5, L1860–1883):
  `liftProdLatticeIsometryHom`, `isClosedEmbedding_liftProdLatticeIsometryHom`,
  `isDisplayableOn_prod_of_perfectSpace`,
  `isDisplayableOn_prod_of_perfectSpace_exists_metric`, `isDisplayableOn_prod_unitInterval`,
  `isDisplayableOn_prod_unitInterval_exists_metric`, `isDisplayableOn_prod_self_of_perfectSpace`,
  `isDisplayableOn_prod_self_of_perfectSpace_exists_metric`,
  `isDisplayableOn_pi_nat_of_compactSpace`, `isDisplayableOn_pi_nat_of_compactSpace_exists_metric`
  (note: Lean's `[PerfectSpace L]` holds vacuously on `Empty`, so `[Nonempty L]` is included as the
  standard empty-space convention guard on the general `X × L` product statement).
- Remark (`arXiv:2405.11148v1`, Sec. 5, L1887–1890): `circleRotRep`,
  `isDisplayableOn_circle_prod`.
- `\label{c:everything displayed}` (`arXiv:2405.11148v1`, Sec. 5, L1894–1902):
  `malickiSoleckiC0Rep`, `isClosedEmbedding_malickiSoleckiC0Rep`,
  `isDisplayableOn_malickiSoleckiSpace_prod_unitInterval`,
  `exists_c0_isDisplayableOn_forall_isClosed_subgroup`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_11148

open Filter Metric Set TopologicalSpace UniformSpace
open scoped Topology Uniformity ZeroAtInfty CompactlySupported

/-! ### 1. SOT-compact subgroups -/

section CompactBoundedGroups

/-- Every Polish space is Hausdorff (`T2Space`). -/
theorem t2Space_of_polishSpace {X : Type*} [TopologicalSpace X] [PolishSpace X] :
    T2Space X := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  infer_instance

/-- If `X` is a locally compact Polish space and `G ≤ LatticeIsometry C₀(X, ℝ)` is compact in the
strong operator topology with nowhere-dense orbits, then for every `C > 1` there exists an
equivalent lattice norm `N` on `C₀(X, ℝ)` with `‖·‖ ≤ N ≤ C‖·‖` whose full lattice isometry group
equals `G` (via conjugation). -/
theorem exists_renorming_of_isCompact_sot {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_compact : IsCompact (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦
      @LatticeIsometry.latticeHomeomorph X _ _ t2Space_of_polishSpace g.1 x))
    {C : ℝ} (hC : 1 < C) :
    ∃ (N : Seminorm ℝ C₀(X, ℝ)) (hN : IsLatticeEquivNorm N),
      (∀ f : C₀(X, ℝ), ‖f‖ ≤ N f ∧ N f ≤ C * ‖f‖) ∧
      Set.range (fun g : G ↦ RenormedLattice.latticeEquivConj N hN g.1.toLatticeEquiv) =
        Set.range (LatticeIsometry.toLatticeEquiv :
          LatticeIsometry (RenormedLattice N hN) → LatticeEquiv (RenormedLattice N hN)) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable X
  have hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))) := hG_compact.isClosed
  let Φ : LatticeIsometry C₀(X, ℝ) → C(X, X) := fun T ↦ (T.latticeHomeomorph : C(X, X))
  have hS_compact : IsCompact (Φ '' (G : Set (LatticeIsometry C₀(X, ℝ)))) :=
    hG_compact.image continuous_latticeHomeomorph_toContinuousMap_isometry
  have hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)) := by
    intro K hK x hx U hU
    have heq := PaperLib.ContinuousMap.equicontinuousOn_of_isCompact hS_compact hK x hx U hU
    exact heq.mono fun _ hy g ↦ hy ⟨Φ g.1, mem_image_of_mem Φ g.2⟩
  exact exists_renorming_isLatticeEquivNorm_eq_isom G hG_closed hnd hG_eq hC

/-- Direct `C₀(X, ℝ)` characterization `range G = {T | ∀ f, N (T f) = N f}` for an SOT-compact
subgroup `G` with nowhere-dense orbits. -/
theorem exists_renorming_eq_latticeEquiv_range_of_isCompact_sot {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_compact : IsCompact (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦
      @LatticeIsometry.latticeHomeomorph X _ _ t2Space_of_polishSpace g.1 x))
    {C : ℝ} (hC : 1 < C) :
    ∃ (N : Seminorm ℝ C₀(X, ℝ)), IsLatticeEquivNorm N ∧
      (∀ f : C₀(X, ℝ), ‖f‖ ≤ N f ∧ N f ≤ C * ‖f‖) ∧
      Set.range (fun g : G ↦ g.1.toLatticeEquiv) =
        {T : LatticeEquiv C₀(X, ℝ) | ∀ f, N (T f) = N f} := by
  obtain ⟨N, hN, hbounds, hrange⟩ :=
    exists_renorming_of_isCompact_sot G hG_compact hnd hC
  refine ⟨N, hN, hbounds, Set.ext fun T ↦ ?_⟩
  rw [← (RenormedLattice.latticeEquivConj N hN).injective.mem_set_image, ← Set.range_comp,
    Function.comp_def]
  change RenormedLattice.latticeEquivConj N hN T ∈
    Set.range (fun g : G ↦ RenormedLattice.latticeEquivConj N hN g.1.toLatticeEquiv) ↔
      ∀ f : C₀(X, ℝ), N (T f) = N f
  rw [hrange, RenormedLattice.mem_range_latticeIsometry_conj_iff]

/-- Subgroup inclusion is a display for any SOT-compact subgroup `G ≤ LatticeIsometry C₀(X, ℝ)`
with nowhere-dense orbits. -/
theorem hasDisplay_of_isCompact_sot {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_compact : IsCompact (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦
      @LatticeIsometry.latticeHomeomorph X _ _ t2Space_of_polishSpace g.1 x)) :
    HasDisplay (subgroupInclusion G) := by
  obtain ⟨N, hN, _, hrange⟩ :=
    exists_renorming_of_isCompact_sot G hG_compact hnd (by norm_num : (1 : ℝ) < 2)
  exact ⟨isTopologicallyFaithful_subgroupInclusion G, N, hN, hrange⟩

/-- Any SOT-compact subgroup of `LatticeIsometry C₀(X, ℝ)` with nowhere-dense orbits is
displayable on `C₀(X, ℝ)`. -/
theorem isDisplayableOn_of_isCompact_sot {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_compact : IsCompact (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hnd : ∀ x : X, IsNowhereDense (Set.range fun g : G ↦
      @LatticeIsometry.latticeHomeomorph X _ _ t2Space_of_polishSpace g.1 x)) :
    IsDisplayableOn G C₀(X, ℝ) :=
  ⟨subgroupInclusion G, hasDisplay_of_isCompact_sot G hG_compact hnd⟩

end CompactBoundedGroups

/-! ### 2. Transfer of displayability across lattice linear isometries -/

section LatticeTransfer

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

private lemma orderIso_symm_map_sup (e : E ≃ₗᵢ[ℝ] F) (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) :
    ∀ u v : F, e.symm (u ⊔ v) = e.symm u ⊔ e.symm v :=
  e.toLinearEquiv.map_sup_symm hsup

/-- Conjugation `T ↦ e ∘ T ∘ e⁻¹` induced by a `⊔`-preserving surjective linear isometry
`e : E ≃ₗᵢ[ℝ] F`, as a topological group isomorphism `LatticeIsometry E ≃ₜ* LatticeIsometry F`
under SOT. -/
noncomputable def conjLatticeIsometry (e : E ≃ₗᵢ[ℝ] F)
    (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) :
    LatticeIsometry E ≃ₜ* LatticeIsometry F where
  toFun T :=
    { toLinearIsometryEquiv := e.symm.trans (T.toLinearIsometryEquiv.trans e)
      map_sup' := fun u v ↦ by
        change e (T (e.symm (u ⊔ v))) = e (T (e.symm u)) ⊔ e (T (e.symm v))
        rw [orderIso_symm_map_sup e hsup, T.map_sup, hsup] }
  invFun S :=
    { toLinearIsometryEquiv := e.trans (S.toLinearIsometryEquiv.trans e.symm)
      map_sup' := fun x y ↦ by
        change e.symm (S (e (x ⊔ y))) = e.symm (S (e x)) ⊔ e.symm (S (e y))
        rw [hsup, S.map_sup, orderIso_symm_map_sup e hsup] }
  left_inv T := LatticeIsometry.ext fun x ↦ by
    change e.symm (e (T (e.symm (e x)))) = T x
    simp
  right_inv S := LatticeIsometry.ext fun y ↦ by
    change e (e.symm (S (e (e.symm y)))) = S y
    simp
  map_mul' S T := LatticeIsometry.ext fun y ↦ by
    change e ((S * T) (e.symm y)) = e (S (e.symm (e (T (e.symm y)))))
    simp
  continuous_toFun := by
    rw [LatticeIsometry.continuous_iff_forall_continuous_eval]; intro y
    exact e.continuous.comp (continuous_eval_const (F := LatticeIsometry E) (e.symm y))
  continuous_invFun := by
    rw [LatticeIsometry.continuous_iff_forall_continuous_eval]; intro x
    exact e.symm.continuous.comp (continuous_eval_const (F := LatticeIsometry F) (e x))

@[simp]
theorem conjLatticeIsometry_apply (e : E ≃ₗᵢ[ℝ] F) (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y)
    (T : LatticeIsometry E) (y : F) :
    conjLatticeIsometry e hsup T y = e (T (e.symm y)) := rfl

@[simp]
theorem conjLatticeIsometry_symm_apply (e : E ≃ₗᵢ[ℝ] F)
    (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) (S : LatticeIsometry F) (x : E) :
    (conjLatticeIsometry e hsup).symm S x = e.symm (S (e x)) := rfl

/-- Conjugation `U ↦ e ∘ U ∘ e⁻¹` on `LatticeEquiv`, induced by `e : E ≃ₗᵢ[ℝ] F`. -/
noncomputable def conjLatticeEquiv (e : E ≃ₗᵢ[ℝ] F)
    (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) :
    LatticeEquiv E ≃* LatticeEquiv F where
  toFun U :=
    { toContinuousLinearEquiv := e.symm.toContinuousLinearEquiv.trans
        (U.toContinuousLinearEquiv.trans e.toContinuousLinearEquiv)
      map_sup' := fun u v ↦ by
        change e (U (e.symm (u ⊔ v))) = e (U (e.symm u)) ⊔ e (U (e.symm v))
        rw [orderIso_symm_map_sup e hsup, U.map_sup, hsup] }
  invFun V :=
    { toContinuousLinearEquiv := e.toContinuousLinearEquiv.trans
        (V.toContinuousLinearEquiv.trans e.symm.toContinuousLinearEquiv)
      map_sup' := fun x y ↦ by
        change e.symm (V (e (x ⊔ y))) = e.symm (V (e x)) ⊔ e.symm (V (e y))
        rw [hsup, V.map_sup, orderIso_symm_map_sup e hsup] }
  left_inv U := LatticeEquiv.ext fun x ↦ by
    change e.symm (e (U (e.symm (e x)))) = U x; simp
  right_inv V := LatticeEquiv.ext fun y ↦ by
    change e (e.symm (V (e (e.symm y)))) = V y; simp
  map_mul' U₁ U₂ := LatticeEquiv.ext fun y ↦ by
    change e ((U₁ * U₂) (e.symm y)) = e (U₁ (e.symm (e (U₂ (e.symm y)))))
    simp

@[simp]
theorem conjLatticeEquiv_apply (e : E ≃ₗᵢ[ℝ] F) (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y)
    (U : LatticeEquiv E) (y : F) :
    conjLatticeEquiv e hsup U y = e (U (e.symm y)) := rfl

@[simp]
theorem conjLatticeEquiv_toLatticeEquiv (e : E ≃ₗᵢ[ℝ] F)
    (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) (T : LatticeIsometry E) :
    (conjLatticeIsometry e hsup T).toLatticeEquiv =
      conjLatticeEquiv e hsup T.toLatticeEquiv :=
  LatticeEquiv.ext fun _ ↦ rfl

private lemma isLatticeEquivNorm_comp_symm (e : E ≃ₗᵢ[ℝ] F)
    (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y)
    {N : Seminorm ℝ E} (hN : IsLatticeEquivNorm N) :
    IsLatticeEquivNorm (N.comp e.symm.toLinearMap) := by
  have hsymm_sup := orderIso_symm_map_sup e hsup
  have hsymm_abs : ∀ y : F, e.symm |y| = |e.symm y| := fun y ↦ by
    change e.symm (y ⊔ -y) = e.symm y ⊔ -e.symm y
    rw [hsymm_sup, map_neg]
  have hsymm_mono : Monotone e.symm := fun a b hab ↦ by
    have h := congrArg e.symm (sup_of_le_right hab)
    rw [hsymm_sup] at h
    exact le_of_sup_eq h
  refine ⟨fun u v huv ↦ hN.1 (e.symm u) (e.symm v) ?_, ?_⟩
  · rw [← hsymm_abs, ← hsymm_abs]; exact hsymm_mono huv
  · obtain ⟨c, C, hc, hbounds⟩ := hN.2
    refine ⟨c, C, hc, fun y ↦ ?_⟩
    have hy := hbounds (e.symm y)
    rwa [e.symm.norm_map] at hy

/-- Transfer `HasDisplay` along a `⊔`-preserving surjective linear isometry `e : E ≃ₗᵢ[ℝ] F`. -/
theorem HasDisplay.comp_latticeLinearIsometryEquiv {G : Type*} [Group G] [TopologicalSpace G]
    {ρ : G →ₜ* LatticeIsometry E} (hρ : HasDisplay ρ) (e : E ≃ₗᵢ[ℝ] F)
    (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) :
    HasDisplay (((conjLatticeIsometry e hsup : LatticeIsometry E →ₜ* LatticeIsometry F)).comp ρ) :=
  by
    rw [hasDisplay_iff_exists_seminorm] at hρ ⊢
    obtain ⟨hfaith, N, hN, hrange⟩ := hρ
    let N' : Seminorm ℝ F := N.comp e.symm.toLinearMap
    have hN' : IsLatticeEquivNorm N' := isLatticeEquivNorm_comp_symm e hsup hN
    refine ⟨(conjLatticeIsometry e hsup).toHomeomorph.isEmbedding.comp hfaith, N', hN',
      Set.ext fun V ↦ ?_⟩
    let U : LatticeEquiv E := (conjLatticeEquiv e hsup).symm V
    have hUV : V = conjLatticeEquiv e hsup U := ((conjLatticeEquiv e hsup).apply_symm_apply V).symm
    have hpres : (∀ y : F, N' (V y) = N' y) ↔ ∀ x : E, N (U x) = N x := by
      constructor
      · intro h x
        have hx : N (e.symm (V (e x))) = N (e.symm (e x)) := h (e x)
        rw [e.symm_apply_apply] at hx
        exact hx
      · intro h y
        rw [hUV]
        change N (e.symm (e (U (e.symm y)))) = N (e.symm y)
        rw [e.symm_apply_apply]
        exact h (e.symm y)
    change (∃ g : G, (conjLatticeIsometry e hsup (ρ g)).toLatticeEquiv = V) ↔
      ∀ x : F, N' (V x) = N' x
    rw [hpres]
    have hU_mem : U ∈ Set.range (fun g : G ↦ (ρ g).toLatticeEquiv) ↔ ∀ x : E, N (U x) = N x := by
      rw [hrange]; rfl
    rw [← hU_mem, Set.mem_range]
    constructor
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      apply (conjLatticeEquiv e hsup).injective
      rw [← hUV, ← conjLatticeEquiv_toLatticeEquiv]
      exact hg
    · rintro ⟨g, hg⟩
      refine ⟨g, ?_⟩
      rw [conjLatticeEquiv_toLatticeEquiv, hg, ← hUV]

/-- Transfer `IsDisplayableOn` along a `⊔`-preserving surjective linear isometry
`e : E ≃ₗᵢ[ℝ] F`. -/
theorem IsDisplayableOn.of_latticeLinearIsometryEquiv {G : Type*} [Group G] [TopologicalSpace G]
    (hG : IsDisplayableOn G E) (e : E ≃ₗᵢ[ℝ] F)
    (hsup : ∀ x y : E, e (x ⊔ y) = e x ⊔ e y) :
    IsDisplayableOn G F :=
  let ⟨_, hρ⟩ := hG
  ⟨_, hρ.comp_latticeLinearIsometryEquiv e hsup⟩

end LatticeTransfer

/-! ### 3. Product extension and Theorem `\label{t:expanded-theorem}` -/

section ExpandedTheorem

/-- Homeomorphism of `X × L` acting on the first factor by `T.latticeHomeomorph` and leaving `L`
fixed, yielding `ψ_T(x, l) = (φ_T x, l)`. -/
noncomputable def prodHomeomorphLift {X L : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [TopologicalSpace L] (T : LatticeIsometry C₀(X, ℝ)) :
    (X × L) ≃ₜ (X × L) :=
  T.latticeHomeomorph.prodCongr (Homeomorph.refl L)

@[simp, grind =]
theorem prodHomeomorphLift_apply {X L : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [TopologicalSpace L] (T : LatticeIsometry C₀(X, ℝ)) (p : X × L) :
    prodHomeomorphLift (L := L) T p = (T.latticeHomeomorph p.1, p.2) := rfl

@[simp, grind =]
theorem prodHomeomorphLift_symm_apply {X L : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [T2Space X] [TopologicalSpace L] (T : LatticeIsometry C₀(X, ℝ)) (p : X × L) :
    (prodHomeomorphLift (L := L) T).symm p = (T.latticeHomeomorph.symm p.1, p.2) := rfl

/-- Group homomorphism `LatticeIsometry C₀(X, ℝ) →* LatticeIsometry C₀(X × L, ℝ)` sending `T`
to composition with `(x, l) ↦ (φ_T x, l)`. -/
noncomputable def liftProdLatticeIsometryHom {X L : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [TopologicalSpace L] :
    LatticeIsometry C₀(X, ℝ) →* LatticeIsometry C₀(X × L, ℝ) where
  toFun T := compHomeomorphLatticeIsometry (prodHomeomorphLift T)
  map_one' := by ext F p; simp
  map_mul' S T := by ext F p; simp

@[simp, grind =]
theorem liftProdLatticeIsometryHom_apply {X L : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [TopologicalSpace L]
    (T : LatticeIsometry C₀(X, ℝ)) (F : C₀(X × L, ℝ)) (p : X × L) :
    liftProdLatticeIsometryHom (L := L) T F p = F (T.latticeHomeomorph p.1, p.2) := rfl

@[simp, grind =]
theorem latticeHomeomorph_liftProdLatticeIsometryHom {X L : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [TopologicalSpace L] [LocallyCompactSpace L] [T2Space L]
    (T : LatticeIsometry C₀(X, ℝ)) :
    (liftProdLatticeIsometryHom (L := L) T).latticeHomeomorph = prodHomeomorphLift T :=
  LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry (prodHomeomorphLift T)

private lemma continuous_liftProdLatticeIsometryHom {X L : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MetricSpace L] [LocallyCompactSpace L] :
    Continuous (liftProdLatticeIsometryHom (X := X) (L := L)) := by
  rw [LatticeIsometry.continuous_iff_forall_continuous_eval]
  intro F
  rw [continuous_iff_continuousAt]
  intro T₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F₀, hF₀⟩ := Metric.denseRange_iff.mp
    (CompactlySupportedContinuousMap.denseRange_toZeroAtInfty (X := X × L) (E := ℝ))
    F (ε / 3) (by positivity)
  have hF₀_le : ‖F - F₀.toZeroAtInfty‖ < ε / 3 := by
    simpa only [dist_eq_norm, norm_sub_rev] using hF₀
  let K : Set (X × L) := tsupport (F₀ : X × L → ℝ)
  let K_X : Set X := Prod.fst '' K
  have hKX_comp : IsCompact K_X := F₀.hasCompactSupport.image continuous_fst
  obtain ⟨r, hr_pos, hr_comp⟩ :=
    exists_isCompact_compactThickening (hKX_comp.image T₀.latticeHomeomorph.symm.continuous)
  let L' : Set X := compactThickening (T₀.latticeHomeomorph.symm '' K_X) r
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous F₀.toZeroAtInfty) (ε / 3) (by positivity)
  have hnhds₁ : {T : LatticeIsometry C₀(X, ℝ) | ∀ x ∈ L',
      dist (T.latticeHomeomorph x) (T₀.latticeHomeomorph x) < δ} ∈ 𝓝 T₀ := by
    have htend : Tendsto (fun T : LatticeIsometry C₀(X, ℝ) ↦
        (T.latticeHomeomorph : C(X, X))) (𝓝 T₀) (𝓝 (T₀.latticeHomeomorph : C(X, X))) :=
      (continuous_latticeHomeomorph_toContinuousMap_isometry (X := X)).continuousAt
    rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at htend
    refine (Metric.tendstoUniformlyOn_iff.mp (htend L' hr_comp) δ hδ_pos).mono fun T hT x hx ↦ ?_
    rw [dist_comm]
    exact hT x hx
  have hnhds₂ : {T : LatticeIsometry C₀(X, ℝ) | T.latticeHomeomorph.symm '' K_X ⊆
      compactThickening (T₀.latticeHomeomorph.symm '' K_X) r} ∈ 𝓝 T₀ :=
    (tendsto_sot_iff_latticeIsometry.mp (tendsto_id : Tendsto _ (𝓝 T₀) (𝓝 T₀))).2
      K_X hKX_comp r hr_pos
  filter_upwards [hnhds₁, hnhds₂] with T hT₁ hT₂
  have hF₀_diff : ‖liftProdLatticeIsometryHom T F₀.toZeroAtInfty -
      liftProdLatticeIsometryHom T₀ F₀.toZeroAtInfty‖ ≤ ε / 3 := by
    refine (ZeroAtInftyContinuousMap.norm_le (by positivity)).mpr fun ⟨x, l⟩ ↦ ?_
    by_cases hx : x ∈ L'
    · have hdist_pt : dist (T.latticeHomeomorph x, l) (T₀.latticeHomeomorph x, l) < δ := by
        simpa only [Prod.dist_eq, dist_self, max_lt_iff] using ⟨hT₁ x hx, hδ_pos⟩
      simpa only [sub_apply, liftProdLatticeIsometryHom_apply,
        CompactlySupportedContinuousMap.coe_toZeroAtInfty, Real.norm_eq_abs, ← Real.dist_eq] using
        (hδ hdist_pt).le
    · have hzero₁ : F₀ (T.latticeHomeomorph x, l) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx <|
          hT₂ ⟨T.latticeHomeomorph x, ⟨_, hmem, rfl⟩, Homeomorph.symm_apply_apply _ _⟩
      have hzero₂ : F₀ (T₀.latticeHomeomorph x, l) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hmem ↦ hx <|
          subset_compactThickening hr_pos.le
            ⟨T₀.latticeHomeomorph x, ⟨_, hmem, rfl⟩, Homeomorph.symm_apply_apply _ _⟩
      change |F₀ (T.latticeHomeomorph x, l) - F₀ (T₀.latticeHomeomorph x, l)| ≤ ε / 3
      rw [hzero₁, hzero₂, sub_zero, abs_zero]
      positivity
  rw [dist_eq_norm]
  have h1 : ‖liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T F₀.toZeroAtInfty‖ <
      ε / 3 := by
    rw [← map_sub, (liftProdLatticeIsometryHom T).norm_map]
    exact hF₀_le
  have h2 : ‖liftProdLatticeIsometryHom T₀ F₀.toZeroAtInfty -
      liftProdLatticeIsometryHom T₀ F‖ < ε / 3 := by
    rw [norm_sub_rev, ← map_sub, (liftProdLatticeIsometryHom T₀).norm_map]
    exact hF₀_le
  have hsplit : liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T₀ F =
      (liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T F₀.toZeroAtInfty) +
        (liftProdLatticeIsometryHom T F₀.toZeroAtInfty -
          liftProdLatticeIsometryHom T₀ F₀.toZeroAtInfty) +
        (liftProdLatticeIsometryHom T₀ F₀.toZeroAtInfty -
          liftProdLatticeIsometryHom T₀ F) := by abel
  have htri : ‖liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T₀ F‖ ≤
      ‖liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T F₀.toZeroAtInfty‖ +
        ‖liftProdLatticeIsometryHom T F₀.toZeroAtInfty -
          liftProdLatticeIsometryHom T₀ F₀.toZeroAtInfty‖ +
        ‖liftProdLatticeIsometryHom T₀ F₀.toZeroAtInfty -
          liftProdLatticeIsometryHom T₀ F‖ := by
    let u₁ := liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T F₀.toZeroAtInfty
    let u₂ := liftProdLatticeIsometryHom T F₀.toZeroAtInfty -
      liftProdLatticeIsometryHom T₀ F₀.toZeroAtInfty
    let u₃ := liftProdLatticeIsometryHom T₀ F₀.toZeroAtInfty - liftProdLatticeIsometryHom T₀ F
    calc ‖liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T₀ F‖
        = ‖u₁ + u₂ + u₃‖ := by rw [hsplit]
      _ ≤ ‖u₁ + u₂‖ + ‖u₃‖ := norm_add_le (u₁ + u₂) u₃
      _ ≤ ‖u₁‖ + ‖u₂‖ + ‖u₃‖ := add_le_add (norm_add_le u₁ u₂) le_rfl
  linarith

private lemma isInducing_liftProdLatticeIsometryHom {X L : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MetricSpace L] [LocallyCompactSpace L] [Nonempty L] :
    Topology.IsInducing (liftProdLatticeIsometryHom (X := X) (L := L)) := by
  let l₀ : L := Classical.arbitrary L
  obtain ⟨η, hηl₀, -⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (𝕜 := ℝ) l₀
  refine Topology.isInducing_iff_nhds.mpr fun T₀ ↦
    le_antisymm (continuous_liftProdLatticeIsometryHom.tendsto T₀).le_comap ?_
  have h_tend : Tendsto (id : LatticeIsometry C₀(X, ℝ) → LatticeIsometry C₀(X, ℝ))
      (Filter.comap (liftProdLatticeIsometryHom (X := X) (L := L))
        (𝓝 (liftProdLatticeIsometryHom T₀)))
      (𝓝 T₀) := by
    rw [LatticeIsometry.tendsto_sot_iff]
    intro f
    rw [Metric.tendsto_nhds]
    intro ε hε
    let F : C₀(X × L, ℝ) := ZeroAtInftyContinuousMap.prodMul f η
    have hpre : {S : LatticeIsometry C₀(X × L, ℝ) |
        dist (S F) (liftProdLatticeIsometryHom T₀ F) < ε} ∈
        𝓝 (liftProdLatticeIsometryHom T₀) :=
      (continuous_eval_const F).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε)
    refine Filter.mem_comap.mpr ⟨_, hpre, fun T hTF ↦ ?_⟩
    have hTF_dist : dist (liftProdLatticeIsometryHom T F) (liftProdLatticeIsometryHom T₀ F) < ε :=
      hTF
    have hTF' : ‖liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T₀ F‖ < ε := by
      rwa [dist_eq_norm] at hTF_dist
    change dist (T f) (T₀ f) < ε
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).mpr fun x ↦ ?_) hTF'
    have hpt : (liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T₀ F) (x, l₀) =
        (T f - T₀ f) x := by
      simp [F, ZeroAtInftyContinuousMap.prodMul_apply, hηl₀,
        LatticeIsometry.apply_eq_comp_latticeHomeomorph]
    have hle := ZeroAtInftyContinuousMap.norm_coe_le_norm
      (liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T₀ F) (x, l₀)
    change |((liftProdLatticeIsometryHom T F - liftProdLatticeIsometryHom T₀ F) (x, l₀))| ≤ _ at hle
    rw [hpt] at hle
    exact hle
  exact h_tend

private lemma injective_liftProdLatticeIsometryHom {X L : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MetricSpace L] [LocallyCompactSpace L] [Nonempty L] :
    Function.Injective (liftProdLatticeIsometryHom (X := X) (L := L)) := by
  let l₀ : L := Classical.arbitrary L
  obtain ⟨η, hηl₀, -⟩ := ZeroAtInftyContinuousMap.exists_apply_eq_one (𝕜 := ℝ) l₀
  intro S T hST
  ext f x
  let F : C₀(X × L, ℝ) := ZeroAtInftyContinuousMap.prodMul f η
  have hpt : liftProdLatticeIsometryHom S F (x, l₀) = liftProdLatticeIsometryHom T F (x, l₀) :=
    congrArg (fun U : LatticeIsometry C₀(X × L, ℝ) ↦ U F (x, l₀)) hST
  simpa [F, ZeroAtInftyContinuousMap.prodMul_apply, hηl₀,
    LatticeIsometry.apply_eq_comp_latticeHomeomorph] using hpt

private lemma isClosed_range_liftProdLatticeIsometryHom {X L : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MetricSpace L] [LocallyCompactSpace L] [Nonempty L] :
    IsClosed (Set.range (liftProdLatticeIsometryHom (X := X) (L := L))) := by
  let l₀ : L := Classical.arbitrary L
  let C₂ : Set (LatticeIsometry C₀(X × L, ℝ)) :=
    {U | ∀ (x : X) (l : L), (U.latticeHomeomorph (x, l)).2 = l}
  let C₁ : Set (LatticeIsometry C₀(X × L, ℝ)) :=
    {U | ∀ (x : X) (l₁ l₂ : L),
      (U.latticeHomeomorph (x, l₁)).1 = (U.latticeHomeomorph (x, l₂)).1}
  let Cinv₂ : Set (LatticeIsometry C₀(X × L, ℝ)) :=
    {U | ∀ (x : X) (l : L), (U⁻¹.latticeHomeomorph (x, l)).2 = l}
  let Cinv₁ : Set (LatticeIsometry C₀(X × L, ℝ)) :=
    {U | ∀ (x : X) (l₁ l₂ : L),
      (U⁻¹.latticeHomeomorph (x, l₁)).1 = (U⁻¹.latticeHomeomorph (x, l₂)).1}
  have hev : ∀ p : X × L, Continuous
      (fun U : LatticeIsometry C₀(X × L, ℝ) ↦ U.latticeHomeomorph p) := fun p ↦
    (continuous_eval_const (F := C(X × L, X × L)) p).comp
      continuous_latticeHomeomorph_toContinuousMap_isometry
  have hC₂ : IsClosed C₂ := by
    have heq : C₂ = ⋂ (x : X) (l : L),
        {U : LatticeIsometry C₀(X × L, ℝ) | (U.latticeHomeomorph (x, l)).2 = l} := by
      ext U; simp [C₂]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun l ↦
      isClosed_eq (continuous_snd.comp (hev (x, l))) (continuous_const (y := l))
  have hC₁ : IsClosed C₁ := by
    have heq : C₁ = ⋂ (x : X) (l₁ : L) (l₂ : L), {U : LatticeIsometry C₀(X × L, ℝ) |
        (U.latticeHomeomorph (x, l₁)).1 = (U.latticeHomeomorph (x, l₂)).1} := by
      ext U; simp [C₁]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun l₁ ↦
      isClosed_iInter fun l₂ ↦ isClosed_eq (continuous_fst.comp (hev (x, l₁)))
        (continuous_fst.comp (hev (x, l₂)))
  have hCinv₂ : IsClosed Cinv₂ := hC₂.preimage continuous_inv
  have hCinv₁ : IsClosed Cinv₁ := hC₁.preimage continuous_inv
  have hrange : Set.range (liftProdLatticeIsometryHom (X := X) (L := L)) =
      C₂ ∩ C₁ ∩ Cinv₂ ∩ Cinv₁ := by
    ext U
    constructor
    · rintro ⟨T, rfl⟩
      refine ⟨⟨⟨fun x l ↦ ?_, fun x l₁ l₂ ↦ ?_⟩, fun x l ↦ ?_⟩, fun x l₁ l₂ ↦ ?_⟩
      · simp
      · simp
      · simp [← map_inv]
      · simp [← map_inv]
    · rintro ⟨⟨⟨hU₂, hU₁⟩, hV₂⟩, hV₁⟩
      let φ : X ≃ₜ X :=
        { toFun := fun x ↦ (U.latticeHomeomorph (x, l₀)).1
          invFun := fun y ↦ (U⁻¹.latticeHomeomorph (y, l₀)).1
          left_inv := fun x ↦ by
            have hinv : U⁻¹.latticeHomeomorph (U.latticeHomeomorph (x, l₀)) = (x, l₀) := by
              rw [LatticeIsometry.latticeHomeomorph_inv]
              exact U.latticeHomeomorph.symm_apply_apply (x, l₀)
            have hpt : U.latticeHomeomorph (x, l₀) =
                ((U.latticeHomeomorph (x, l₀)).1, l₀) := Prod.ext rfl (hU₂ x l₀)
            rw [hpt] at hinv
            exact congrArg Prod.fst hinv
          right_inv := fun y ↦ by
            have hinv : U.latticeHomeomorph (U⁻¹.latticeHomeomorph (y, l₀)) = (y, l₀) := by
              rw [LatticeIsometry.latticeHomeomorph_inv]
              exact U.latticeHomeomorph.apply_symm_apply (y, l₀)
            have hpt : U⁻¹.latticeHomeomorph (y, l₀) =
                ((U⁻¹.latticeHomeomorph (y, l₀)).1, l₀) := Prod.ext rfl (hV₂ y l₀)
            rw [hpt] at hinv
            exact congrArg Prod.fst hinv
          continuous_toFun :=
            continuous_fst.comp (U.latticeHomeomorph.continuous.comp
              (continuous_id.prodMk continuous_const))
          continuous_invFun :=
            continuous_fst.comp (U⁻¹.latticeHomeomorph.continuous.comp
              (continuous_id.prodMk continuous_const)) }
      refine ⟨compHomeomorphLatticeIsometry φ, LatticeIsometry.ext fun F ↦
        ZeroAtInftyContinuousMap.ext fun ⟨x, l⟩ ↦ ?_⟩
      rw [liftProdLatticeIsometryHom_apply,
        LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry,
        U.apply_eq_comp_latticeHomeomorph]
      congr 1
      exact Prod.ext (hU₁ x l₀ l) (hU₂ x l).symm
  rw [hrange]
  exact ((hC₂.inter hC₁).inter hCinv₂).inter hCinv₁

/-- `liftProdLatticeIsometryHom` is a topological closed embedding under SOT whenever `L` is
nonempty. -/
theorem isClosedEmbedding_liftProdLatticeIsometryHom {X L : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MetricSpace L] [LocallyCompactSpace L] [Nonempty L] :
    Topology.IsClosedEmbedding (liftProdLatticeIsometryHom (X := X) (L := L)) where
  toIsEmbedding := ⟨isInducing_liftProdLatticeIsometryHom, injective_liftProdLatticeIsometryHom⟩
  isClosed_range := isClosed_range_liftProdLatticeIsometryHom

private lemma isNowhereDense_univ_prod_singleton {X L : Type*} [TopologicalSpace X]
    [TopologicalSpace L] [T1Space L] [PerfectSpace L] (l : L) :
    IsNowhereDense ((Set.univ : Set X) ×ˢ {l}) := by
  have hcl : closure ((Set.univ : Set X) ×ˢ {l}) = (Set.univ : Set X) ×ˢ {l} := by
    rw [closure_prod_eq, closure_univ, isClosed_singleton.closure_eq]
  rw [IsNowhereDense, hcl, interior_prod_eq, interior_univ]
  have hint : interior ({l} : Set L) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    have hyl : y = l := interior_subset hy
    subst hyl
    have hnhds : ({y} : Set L) ∈ 𝓝 y :=
      Filter.mem_of_superset (isOpen_interior.mem_nhds hy) interior_subset
    obtain ⟨z, ⟨hz₁, _⟩, hz₂⟩ :=
      (accPt_iff_nhds.mp (PerfectSpace.univ_preperfect y (mem_univ y))) {y} hnhds
    exact hz₂ hz₁
  simp [hint]

private lemma isLocallyEquicontinuous_prodLift {X L : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MetricSpace L] [LocallyCompactSpace L]
    {G : Subgroup (LatticeIsometry C₀(X, ℝ))}
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X)))
    (Gtilde : Subgroup (LatticeIsometry C₀(X × L, ℝ)))
    (hGtilde_sub : ∀ g' : Gtilde, ∃ g : G, liftProdLatticeIsometryHom g.1 = g'.1) :
    IsLocallyEquicontinuous
      (fun g' : Gtilde ↦ ((g' : LatticeIsometry C₀(X × L, ℝ)).latticeHomeomorph :
        X × L → X × L)) := by
  rw [isLocallyEquicontinuous_iff_metric]
  intro K hK ε hε
  obtain ⟨δ, hδ, hδ_bound⟩ := isLocallyEquicontinuous_iff_metric.mp hG_eq
    (Prod.fst '' K) (hK.image continuous_fst) ε hε
  refine ⟨min δ ε, lt_min hδ hε, fun ⟨x₁, l₁⟩ hx₁ ⟨x₂, l₂⟩ hx₂ hdist g' ↦ ?_⟩
  obtain ⟨g, hg⟩ := hGtilde_sub g'
  rw [← hg, latticeHomeomorph_liftProdLatticeIsometryHom]
  have hx_dist : dist x₁ x₂ < δ :=
    ((le_max_left (dist x₁ x₂) (dist l₁ l₂)).trans_lt hdist).trans_le (min_le_left δ ε)
  have hl_dist : dist l₁ l₂ < ε :=
    ((le_max_right (dist x₁ x₂) (dist l₁ l₂)).trans_lt hdist).trans_le (min_le_right δ ε)
  have hfx_dist : dist (g.1.latticeHomeomorph x₁) (g.1.latticeHomeomorph x₂) < ε :=
    hδ_bound x₁ (mem_image_of_mem _ hx₁) x₂ (mem_image_of_mem _ hx₂) hx_dist g
  simpa only [prodHomeomorphLift_apply, Prod.dist_eq, max_lt_iff] using ⟨hfx_dist, hl_dist⟩

private noncomputable def continuousMulEquivRange {A B : Type*} [Group A] [TopologicalSpace A]
    [Group B] [TopologicalSpace B] (φ : A →* B) (hemb : Topology.IsEmbedding φ) :
    A ≃ₜ* φ.range :=
  let e : A ≃ φ.range := Equiv.ofBijective φ.rangeRestrict
    ⟨fun _ _ h ↦ hemb.injective (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  have hind : Topology.IsInducing e :=
    Topology.IsInducing.of_comp (hemb.continuous.subtype_mk _) continuous_subtype_val
      hemb.isInducing
  { e.toHomeomorphOfIsInducing hind with map_mul' := φ.rangeRestrict.map_mul' }

/-- If `X` is a locally compact Polish metric space, `G ≤ LatticeIsometry C₀(X, ℝ)` is relatively
SOT-closed and locally equicontinuous, and `L` is a nonempty locally compact Polish space with no
isolated points (`PerfectSpace L`), then `G` is displayable on `C₀(X × L, ℝ)`. -/
theorem isDisplayableOn_prod_of_perfectSpace {X L : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [PolishSpace X] [TopologicalSpace L] [LocallyCompactSpace L]
    [PolishSpace L] [PerfectSpace L] [Nonempty L] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) :
    IsDisplayableOn G C₀(X × L, ℝ) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable L
  let φ : G →* LatticeIsometry C₀(X × L, ℝ) :=
    liftProdLatticeIsometryHom.comp G.subtype
  let Gtilde : Subgroup (LatticeIsometry C₀(X × L, ℝ)) := φ.range
  have hemb_lift : Topology.IsClosedEmbedding (liftProdLatticeIsometryHom (X := X) (L := L)) :=
    isClosedEmbedding_liftProdLatticeIsometryHom
  have hGtilde_closed : IsClosed (Gtilde : Set (LatticeIsometry C₀(X × L, ℝ))) := by
    have heq : (Gtilde : Set (LatticeIsometry C₀(X × L, ℝ))) =
        liftProdLatticeIsometryHom '' (G : Set (LatticeIsometry C₀(X, ℝ))) := by
      ext U; simp [Gtilde, φ]
    rw [heq]
    exact hemb_lift.isClosedMap _ hG_closed
  have hGtilde_sub : ∀ g' : Gtilde, ∃ g : G, liftProdLatticeIsometryHom g.1 = g'.1 := fun g' ↦ by
    obtain ⟨g, hg⟩ := g'.2
    exact ⟨g, hg⟩
  have hGtilde_eq : IsLocallyEquicontinuous
      (fun g' : Gtilde ↦ ((g' : LatticeIsometry C₀(X × L, ℝ)).latticeHomeomorph :
        X × L → X × L)) :=
    isLocallyEquicontinuous_prodLift hG_eq Gtilde hGtilde_sub
  have hGtilde_nd : ∀ p : X × L,
      IsNowhereDense (Set.range fun g' : Gtilde ↦ g'.1.latticeHomeomorph p) := fun ⟨x, l⟩ ↦ by
    refine (isNowhereDense_univ_prod_singleton l).mono ?_
    rintro _ ⟨g', rfl⟩
    dsimp only
    obtain ⟨g, hg⟩ := hGtilde_sub g'
    rw [← hg, latticeHomeomorph_liftProdLatticeIsometryHom, prodHomeomorphLift_apply]
    exact ⟨mem_univ _, rfl⟩
  have hdisp_Gtilde : IsDisplayableOn Gtilde C₀(X × L, ℝ) :=
    isDisplayableOn_of_isClosed_isLocallyEquicontinuous Gtilde hGtilde_closed hGtilde_nd hGtilde_eq
  exact hdisp_Gtilde.of_continuousMulEquiv
    (continuousMulEquivRange φ (hemb_lift.isEmbedding.comp Topology.IsEmbedding.subtypeVal))

/-- If `X` is a locally compact Polish space and `G ≤ LatticeIsometry C₀(X, ℝ)` is relatively
SOT-closed and locally equicontinuous for some compatible complete metric on `X`, then `G` is
displayable on `C₀(X × L, ℝ)` for every nonempty locally compact Polish perfect space `L`. -/
theorem isDisplayableOn_prod_of_perfectSpace_exists_metric {X L : Type*} [t : TopologicalSpace X]
    [LocallyCompactSpace X] [PolishSpace X] [TopologicalSpace L] [LocallyCompactSpace L]
    [PolishSpace L] [PerfectSpace L] [Nonempty L] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hG_eq : ∃ (m : MetricSpace X) (_ : m.toUniformSpace.toTopologicalSpace = t),
      @CompleteSpace X m.toUniformSpace ∧
        @IsLocallyEquicontinuous G X X t m.toUniformSpace
          (fun g : G ↦ ((@LatticeIsometry.latticeHomeomorph X t _ t2Space_of_polishSpace g.1 :
            X ≃ₜ X) : X → X))) :
    IsDisplayableOn G C₀(X × L, ℝ) := by
  rcases hG_eq with ⟨m, hm, _, hm_eq⟩
  subst hm
  let := m
  exact isDisplayableOn_prod_of_perfectSpace G hG_closed hm_eq

/-- Any relatively SOT-closed locally equicontinuous subgroup `G ≤ LatticeIsometry C₀(X, ℝ)` on a
locally compact Polish metric space `X` is displayable on `C₀(X × [0, 1], ℝ)`. -/
theorem isDisplayableOn_prod_unitInterval {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) :
    IsDisplayableOn G C₀(X × unitInterval, ℝ) := by
  have : PolishSpace unitInterval := (isClosed_Icc : IsClosed (unitInterval : Set ℝ)).polishSpace
  have : Nonempty unitInterval := ⟨⟨0, unitInterval.zero_mem⟩⟩
  exact isDisplayableOn_prod_of_perfectSpace G hG_closed hG_eq

/-- Existential complete-metric form of displayability on `C₀(X × [0, 1], ℝ)`. -/
theorem isDisplayableOn_prod_unitInterval_exists_metric {X : Type*} [t : TopologicalSpace X]
    [LocallyCompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hG_eq : ∃ (m : MetricSpace X) (_ : m.toUniformSpace.toTopologicalSpace = t),
      @CompleteSpace X m.toUniformSpace ∧
        @IsLocallyEquicontinuous G X X t m.toUniformSpace
          (fun g : G ↦ ((@LatticeIsometry.latticeHomeomorph X t _ t2Space_of_polishSpace g.1 :
            X ≃ₜ X) : X → X))) :
    IsDisplayableOn G C₀(X × unitInterval, ℝ) := by
  rcases hG_eq with ⟨m, hm, _, hm_eq⟩
  subst hm
  let := m
  exact isDisplayableOn_prod_unitInterval G hG_closed hm_eq

private lemma isDisplayableOn_subsingleton_c0 {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [Subsingleton X] [TopologicalSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] [Subsingleton Y]
    (G : Subgroup (LatticeIsometry C₀(X, ℝ))) :
    IsDisplayableOn G C₀(Y, ℝ) := by
  have hsubX : Subsingleton (LatticeIsometry C₀(X, ℝ)) := ⟨fun S T ↦ by
    rcases isEmpty_or_nonempty X with _ | _
    · exact LatticeIsometry.ext fun f ↦ ZeroAtInftyContinuousMap.ext fun x ↦ isEmptyElim x
    · rw [← S.compHomeomorphLatticeIsometry_latticeHomeomorph,
        ← T.compHomeomorphLatticeIsometry_latticeHomeomorph]
      congr 1; exact Homeomorph.ext fun _ ↦ Subsingleton.elim _ _⟩
  have hsubY : Subsingleton (LatticeIsometry C₀(Y, ℝ)) := ⟨fun S T ↦ by
    rcases isEmpty_or_nonempty Y with _ | _
    · exact LatticeIsometry.ext fun f ↦ ZeroAtInftyContinuousMap.ext fun y ↦ isEmptyElim y
    · rw [← S.compHomeomorphLatticeIsometry_latticeHomeomorph,
        ← T.compHomeomorphLatticeIsometry_latticeHomeomorph]
      congr 1; exact Homeomorph.ext fun _ ↦ Subsingleton.elim _ _⟩
  let ρ : G →ₜ* LatticeIsometry C₀(Y, ℝ) :=
    { toFun := fun _ ↦ 1
      map_one' := rfl
      map_mul' := fun _ _ ↦ (one_mul (1 : LatticeIsometry C₀(Y, ℝ))).symm
      continuous_toFun := continuous_const }
  have hinj : Function.Injective ρ := fun a b _ ↦ Subsingleton.elim a b
  have hind : Topology.IsInducing ρ := ⟨by
    ext s
    refine ⟨fun _ ↦ ?_, fun ⟨t, ht, hts⟩ ↦ hts ▸ ht.preimage ρ.continuous⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨g₀, hg₀⟩
    · exact ⟨∅, isOpen_empty, rfl⟩
    · refine ⟨Set.univ, isOpen_univ, ?_⟩
      simpa only [Set.preimage_univ] using
        (Set.eq_univ_of_forall fun g ↦ Subsingleton.elim g₀ g ▸ hg₀).symm⟩
  have hN : IsLatticeEquivNorm (normSeminorm ℝ C₀(Y, ℝ)) := by
    refine ⟨fun a b h ↦ ?_, 1, 1, zero_lt_one, fun f ↦ ⟨by rw [one_mul]; rfl, by rw [one_mul]; rfl⟩⟩
    change ‖a‖ ≤ ‖b‖
    refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg b)).mpr fun y ↦ ?_
    have hy : |a y| ≤ |b y| := h y
    simpa only [Real.norm_eq_abs] using hy.trans (ZeroAtInftyContinuousMap.norm_coe_le_norm b y)
  refine ⟨ρ, hasDisplay_iff_exists_seminorm.mpr ⟨⟨hind, hinj⟩, normSeminorm ℝ C₀(Y, ℝ), hN,
    Set.ext fun T ↦ ⟨?_, ?_⟩⟩⟩
  · rintro ⟨g, rfl⟩ f
    change ‖(ρ g) f‖ = ‖f‖
    exact (ρ g).norm_map f
  · intro hT
    let S : LatticeIsometry C₀(Y, ℝ) :=
      { toLinearIsometryEquiv :=
          { toLinearEquiv := T.toContinuousLinearEquiv.toLinearEquiv
            norm_map' := hT }
        map_sup' := T.map_sup }
    have hS1 : S = 1 := Subsingleton.elim S 1
    refine ⟨1, ?_⟩
    change (1 : LatticeIsometry C₀(Y, ℝ)).toLatticeEquiv = T
    have hST : S.toLatticeEquiv = T := LatticeEquiv.ext fun _ ↦ rfl
    rw [← hST, hS1]

/-- If `X` is a locally compact Polish metric space with no isolated points (`PerfectSpace X`),
then any relatively SOT-closed locally equicontinuous subgroup `G ≤ LatticeIsometry C₀(X, ℝ)` is
displayable on `C₀(X × X, ℝ)`. -/
theorem isDisplayableOn_prod_self_of_perfectSpace {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [PolishSpace X] [PerfectSpace X]
    (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) :
    IsDisplayableOn G C₀(X × X, ℝ) := by
  by_cases hne : Nonempty X
  · exact isDisplayableOn_prod_of_perfectSpace G hG_closed hG_eq
  · have : IsEmpty X := not_nonempty_iff.mp hne
    exact isDisplayableOn_subsingleton_c0 G

/-- Existential complete-metric form of displayability on `C₀(X × X, ℝ)` when `X` has no isolated
points. -/
theorem isDisplayableOn_prod_self_of_perfectSpace_exists_metric {X : Type*} [t : TopologicalSpace X]
    [LocallyCompactSpace X] [PolishSpace X] [PerfectSpace X]
    (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hG_eq : ∃ (m : MetricSpace X) (_ : m.toUniformSpace.toTopologicalSpace = t),
      @CompleteSpace X m.toUniformSpace ∧
        @IsLocallyEquicontinuous G X X t m.toUniformSpace
          (fun g : G ↦ ((@LatticeIsometry.latticeHomeomorph X t _ t2Space_of_polishSpace g.1 :
            X ≃ₜ X) : X → X))) :
    IsDisplayableOn G C₀(X × X, ℝ) := by
  rcases hG_eq with ⟨m, hm, _, hm_eq⟩
  subst hm
  let := m
  exact isDisplayableOn_prod_self_of_perfectSpace G hG_closed hm_eq

private lemma perfectSpace_nat_arrow {X : Type*} [TopologicalSpace X] [Nontrivial X] :
    PerfectSpace (ℕ → X) := by
  constructor
  rw [preperfect_iff_nhds]
  intro y _ U hU
  rw [nhds_pi, Filter.mem_pi'] at hU
  obtain ⟨J, V, hV_nhds, hJV_sub⟩ := hU
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset J
  obtain ⟨x', hx'⟩ := exists_ne (y n)
  let z : ℕ → X := Function.update y n x'
  have hz_mem : z ∈ Set.pi (J : Set ℕ) V := fun i hi ↦ by
    have hine : i ≠ n := fun heq ↦ hn (heq ▸ hi)
    simpa only [z, Function.update_of_ne hine] using mem_of_mem_nhds (hV_nhds i)
  have hz_ne : z ≠ y := fun h ↦ hx' (by simpa [z] using congrFun h n)
  exact ⟨z, ⟨hJV_sub hz_mem, mem_univ z⟩, hz_ne⟩

private noncomputable def homeomorphNatArrowProd (X : Type*) [TopologicalSpace X] :
    (X × (ℕ → X)) ≃ₜ (ℕ → X) where
  toFun p n := match n with
    | 0 => p.1
    | m + 1 => p.2 m
  invFun f := (f 0, fun n ↦ f (n + 1))
  left_inv p := by ext <;> rfl
  right_inv f := funext fun n ↦ by cases n <;> rfl
  continuous_toFun := continuous_pi fun n ↦ by
    cases n with
    | zero => exact continuous_fst
    | succ m => exact (continuous_apply m).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun n ↦ continuous_apply (n + 1))

/-- If `X` is a compact Polish metric space, then any relatively SOT-closed locally equicontinuous
subgroup `G ≤ LatticeIsometry C₀(X, ℝ)` is displayable on `C(ℕ → X, ℝ)`. -/
theorem isDisplayableOn_pi_nat_of_compactSpace {X : Type*} [MetricSpace X] [CompactSpace X]
    [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(X, ℝ)).latticeHomeomorph : X → X))) :
    IsDisplayableOn G C(ℕ → X, ℝ) := by
  let eLift : C₀(ℕ → X, ℝ) ≃ₗᵢ[ℝ] C(ℕ → X, ℝ) :=
    (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv (ℕ → X) ℝ ℝ).symm
  have heLift_sup : ∀ f g : C₀(ℕ → X, ℝ), eLift (f ⊔ g) = eLift f ⊔ eLift g :=
    fun _ _ ↦ rfl
  rcases subsingleton_or_nontrivial X with hss | hnt
  · exact (isDisplayableOn_subsingleton_c0 (Y := ℕ → X) G).of_latticeLinearIsometryEquiv
      eLift heLift_sup
  · have : PerfectSpace (ℕ → X) := perfectSpace_nat_arrow
    have : Nonempty (ℕ → X) := let ⟨x₀, _, _⟩ := hnt; ⟨fun _ ↦ x₀⟩
    have hprod : IsDisplayableOn G C₀(X × (ℕ → X), ℝ) :=
      isDisplayableOn_prod_of_perfectSpace G hG_closed hG_eq
    let eCongr : C₀(X × (ℕ → X), ℝ) ≃ₗᵢ[ℝ] C₀(ℕ → X, ℝ) :=
      ZeroAtInftyContinuousMap.congrLeft ℝ ℝ (homeomorphNatArrowProd X)
    have heCongr_sup : ∀ f g : C₀(X × (ℕ → X), ℝ),
        eCongr (f ⊔ g) = eCongr f ⊔ eCongr g :=
      fun _ _ ↦ ZeroAtInftyContinuousMap.ext fun y ↦ by simp [eCongr]
    exact (hprod.of_latticeLinearIsometryEquiv eCongr heCongr_sup).of_latticeLinearIsometryEquiv
      eLift heLift_sup

/-- Existential complete-metric form of displayability on `C(ℕ → X, ℝ)` for compact Polish `X`. -/
theorem isDisplayableOn_pi_nat_of_compactSpace_exists_metric {X : Type*} [t : TopologicalSpace X]
    [CompactSpace X] [PolishSpace X] (G : Subgroup (LatticeIsometry C₀(X, ℝ)))
    (hG_closed : IsClosed (G : Set (LatticeIsometry C₀(X, ℝ))))
    (hG_eq : ∃ (m : MetricSpace X) (_ : m.toUniformSpace.toTopologicalSpace = t),
      @CompleteSpace X m.toUniformSpace ∧
        @IsLocallyEquicontinuous G X X t m.toUniformSpace
          (fun g : G ↦ ((@LatticeIsometry.latticeHomeomorph X t _ t2Space_of_polishSpace g.1 :
            X ≃ₜ X) : X → X))) :
    IsDisplayableOn G C(ℕ → X, ℝ) := by
  rcases hG_eq with ⟨m, hm, _, hm_eq⟩
  subst hm
  let := m
  exact isDisplayableOn_pi_nat_of_compactSpace G hG_closed hm_eq

end ExpandedTheorem

/-! ### 4. Circle remark and Malicki–Solecki universal display -/

section CircleAndMalickiSolecki

private lemma circle_dist_eq (a b : Circle) : dist a b = ‖(a : ℂ) - (b : ℂ)‖ := by
  let a' : Metric.sphere (0 : ℂ) 1 := a
  let b' : Metric.sphere (0 : ℂ) 1 := b
  have h1 : dist a b = dist a' b' := rfl
  have h2 : dist a' b' = ‖(a' : ℂ) - (b' : ℂ)‖ := by rw [Subtype.dist_eq, dist_eq_norm]
  exact h1.trans h2

/-- Faithful SOT-continuous rotation representation `Circle →ₜ* LatticeIsometry C₀(Circle, ℝ)`
acting by `(z, f) ↦ (w ↦ f (w * z))`. -/
noncomputable def circleRotRep : Circle →ₜ* LatticeIsometry C₀(Circle, ℝ) where
  toFun z := compHomeomorphLatticeIsometry (Homeomorph.mulRight z)
  map_one' := by ext f w; simp
  map_mul' z₁ z₂ := by ext f w; simp [mul_assoc]
  continuous_toFun := by
    rw [LatticeIsometry.continuous_iff_forall_continuous_eval]
    intro f
    rw [Metric.continuous_iff]
    intro z₀ ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (ZeroAtInftyContinuousMap.uniformContinuous f) (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun z hz ↦ ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ((ZeroAtInftyContinuousMap.norm_le
      (half_pos hε).le).mpr fun w ↦ ?_) (half_lt_self hε)
    have hpt : dist (w * z) (w * z₀) < δ := by
      have hnorm : dist (w * z) (w * z₀) = dist z z₀ := by
        rw [circle_dist_eq, circle_dist_eq, Circle.coe_mul, Circle.coe_mul,
          ← mul_sub, norm_mul, Circle.norm_coe, one_mul]
      rwa [hnorm]
    have hval : |f (w * z) - f (w * z₀)| ≤ ε / 2 := by
      simpa only [Real.dist_eq] using (huc hpt).le
    simpa only [sub_apply, compHomeomorphLatticeIsometry_apply, Homeomorph.coe_mulRight,
      Real.norm_eq_abs] using hval

@[simp, grind =]
theorem circleRotRep_apply (z : Circle) (f : C₀(Circle, ℝ)) (w : Circle) :
    circleRotRep z f w = f (w * z) := rfl

@[simp, grind =]
theorem latticeHomeomorph_circleRotRep (z : Circle) :
    (circleRotRep z).latticeHomeomorph = Homeomorph.mulRight z :=
  LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry (Homeomorph.mulRight z)

/-- `circleRotRep : Circle →ₜ* LatticeIsometry C₀(Circle, ℝ)` is a closed topological embedding. -/
theorem isClosedEmbedding_circleRotRep : Topology.IsClosedEmbedding circleRotRep := by
  refine circleRotRep.continuous.isClosedEmbedding fun z₁ z₂ h ↦ ?_
  have h1 : (circleRotRep z₁).latticeHomeomorph 1 = (circleRotRep z₂).latticeHomeomorph 1 :=
    congrArg (fun T : LatticeIsometry C₀(Circle, ℝ) ↦ T.latticeHomeomorph 1) h
  simpa using h1

private lemma perfectSpace_circle : PerfectSpace Circle := by
  have : ConnectedSpace Circle :=
    Function.Surjective.connectedSpace Circle.exp_surjective Circle.exp.continuous
  have : Nontrivial Circle := ⟨⟨1, -1, (Circle.neg_ne_self 1).symm⟩⟩
  infer_instance

/-- The circle group `Circle` is displayable on `C(Circle × Circle, ℝ)`. -/
theorem isDisplayableOn_circle_prod : IsDisplayableOn Circle C(Circle × Circle, ℝ) := by
  have : PolishSpace Circle :=
    (Metric.isClosed_sphere : IsClosed (Metric.sphere (0 : ℂ) 1)).polishSpace
  have : PerfectSpace Circle := perfectSpace_circle
  let G : Subgroup (LatticeIsometry C₀(Circle, ℝ)) := circleRotRep.toMonoidHom.range
  have hG_closed : IsClosed (G : Set (LatticeIsometry C₀(Circle, ℝ))) := by
    have heq : (G : Set (LatticeIsometry C₀(Circle, ℝ))) = Set.range circleRotRep := by
      ext T; rfl
    rw [heq]
    exact isClosedEmbedding_circleRotRep.isClosed_range
  have hG_eq : IsLocallyEquicontinuous
      (fun g : G ↦ ((g : LatticeIsometry C₀(Circle, ℝ)).latticeHomeomorph :
        Circle → Circle)) := by
    refine (@isLocallyEquicontinuous_iff_metric G Circle Circle
      Circle.instMetricSpace.toPseudoMetricSpace
      Circle.instMetricSpace.toPseudoMetricSpace _).mpr fun _ _ ε hε ↦
      ⟨ε, hε, fun x _ y _ hxy g ↦ ?_⟩
    obtain ⟨z, hz⟩ := g.2
    have hgx : g.1.latticeHomeomorph x = x * z := by
      rw [← hz]; change (circleRotRep z).latticeHomeomorph x = x * z
      rw [latticeHomeomorph_circleRotRep]; rfl
    have hgy : g.1.latticeHomeomorph y = y * z := by
      rw [← hz]; change (circleRotRep z).latticeHomeomorph y = y * z
      rw [latticeHomeomorph_circleRotRep]; rfl
    rw [hgx, hgy]
    have hnorm : dist (x * z) (y * z) = dist x y := by
      rw [circle_dist_eq, circle_dist_eq, Circle.coe_mul, Circle.coe_mul,
        ← sub_mul, norm_mul, Circle.norm_coe, mul_one]
    rwa [hnorm]
  have hdisp_c0 : IsDisplayableOn G C₀(Circle × Circle, ℝ) :=
    isDisplayableOn_prod_self_of_perfectSpace G hG_closed hG_eq
  have hdisp_circle_c0 : IsDisplayableOn Circle C₀(Circle × Circle, ℝ) :=
    hdisp_c0.of_continuousMulEquiv
      (continuousMulEquivRange circleRotRep.toMonoidHom isClosedEmbedding_circleRotRep.isEmbedding)
  let eLift : C₀(Circle × Circle, ℝ) ≃ₗᵢ[ℝ] C(Circle × Circle, ℝ) :=
    (ContinuousMap.liftZeroAtInftyLinearIsometryEquiv (Circle × Circle) ℝ ℝ).symm
  exact hdisp_circle_c0.of_latticeLinearIsometryEquiv eLift fun _ _ ↦ rfl

/-- Canonical SOT-continuous representation of a locally compact Polish group `G` on
`C₀(MalickiSoleckiSpace G, ℝ)` via `g ↦ compHomeomorphLatticeIsometry (malickiSoleckiEquiv G g⁻¹)`.
-/
noncomputable def malickiSoleckiC0Rep (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] :
    G →ₜ* LatticeIsometry C₀(TopologicalGroup.MalickiSoleckiSpace G, ℝ) where
  toFun g := compHomeomorphLatticeIsometry (TopologicalGroup.malickiSoleckiEquiv G g⁻¹).toHomeomorph
  map_one' := by ext f p; simp
  map_mul' g₁ g₂ := by
    ext f p
    simp [mul_inv_rev, IsometryEquiv.mul_apply]
  continuous_toFun := by
    have heq : IsLocallyEquicontinuous (fun g : G ↦
        (((compHomeomorphLatticeIsometry
          (TopologicalGroup.malickiSoleckiEquiv G g⁻¹).toHomeomorph).latticeHomeomorph).symm :
            TopologicalGroup.MalickiSoleckiSpace G →
              TopologicalGroup.MalickiSoleckiSpace G)) := by
      rw [isLocallyEquicontinuous_iff_metric]
      refine fun _ _ ε hε ↦ ⟨ε, hε, fun p₁ _ p₂ _ hp g ↦ ?_⟩
      rw [LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry]
      change dist ((TopologicalGroup.malickiSoleckiEquiv G g⁻¹).symm p₁)
        ((TopologicalGroup.malickiSoleckiEquiv G g⁻¹).symm p₂) < ε
      simpa only [(TopologicalGroup.malickiSoleckiEquiv G g⁻¹).symm.dist_eq] using hp
    rw [continuous_iff_continuousAt]
    intro g₀
    change Tendsto (fun g : G ↦ compHomeomorphLatticeIsometry
      (TopologicalGroup.malickiSoleckiEquiv G g⁻¹).toHomeomorph) (𝓝 g₀)
      (𝓝 (compHomeomorphLatticeIsometry
        (TopologicalGroup.malickiSoleckiEquiv G g₀⁻¹).toHomeomorph))
    rw [tendsto_sot_iff_latticeIsometry_of_isLocallyEquicontinuous_inv heq]
    intro K hK
    have hcont_cmap : Continuous (fun g : G ↦
        ((TopologicalGroup.malickiSoleckiEquiv G g⁻¹).toHomeomorph :
          C(TopologicalGroup.MalickiSoleckiSpace G, TopologicalGroup.MalickiSoleckiSpace G))) :=
      IsometryEquiv.isInducing_toContinuousMap.continuous.comp
        ((TopologicalGroup.malickiSoleckiEquiv G).continuous.comp continuous_inv)
    have htend_at : Tendsto (fun g : G ↦
        ((TopologicalGroup.malickiSoleckiEquiv G g⁻¹).toHomeomorph :
          C(TopologicalGroup.MalickiSoleckiSpace G, TopologicalGroup.MalickiSoleckiSpace G)))
        (𝓝 g₀) (𝓝 (((TopologicalGroup.malickiSoleckiEquiv G g₀⁻¹).toHomeomorph :
          C(TopologicalGroup.MalickiSoleckiSpace G, TopologicalGroup.MalickiSoleckiSpace G)))) :=
      hcont_cmap.continuousAt
    have htend_cmap :=
      ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp htend_at K hK
    rw [LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry]
    exact htend_cmap.congr (Filter.Eventually.of_forall fun g x _ ↦ by
      rw [LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry]; rfl)

@[simp, grind =]
theorem malickiSoleckiC0Rep_apply {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] (g : G)
    (f : C₀(TopologicalGroup.MalickiSoleckiSpace G, ℝ))
    (p : TopologicalGroup.MalickiSoleckiSpace G) :
    malickiSoleckiC0Rep G g f p = f ⟨g⁻¹ * p.fst, p.snd⟩ := rfl

@[simp, grind =]
theorem latticeHomeomorph_malickiSoleckiC0Rep {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] (g : G) :
    (malickiSoleckiC0Rep G g).latticeHomeomorph =
      (TopologicalGroup.malickiSoleckiEquiv G g⁻¹).toHomeomorph :=
  LatticeIsometry.latticeHomeomorph_compHomeomorphLatticeIsometry _

/-- `malickiSoleckiC0Rep G` is a topological closed embedding into
`LatticeIsometry C₀(MalickiSoleckiSpace G, ℝ)` under SOT. -/
theorem isClosedEmbedding_malickiSoleckiC0Rep (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] :
    Topology.IsClosedEmbedding (malickiSoleckiC0Rep G) := by
  let Z := TopologicalGroup.MalickiSoleckiSpace G
  let toCmap : LatticeIsometry C₀(Z, ℝ) → C(Z, Z) := fun T ↦ (T.latticeHomeomorph : C(Z, Z))
  have hcomp : toCmap ∘ malickiSoleckiC0Rep G = fun g : G ↦
      ((TopologicalGroup.malickiSoleckiEquiv G g⁻¹).toHomeomorph : C(Z, Z)) := by
    funext g; apply ContinuousMap.ext; intro p
    change (malickiSoleckiC0Rep G g).latticeHomeomorph p =
      (TopologicalGroup.malickiSoleckiEquiv G g⁻¹).toHomeomorph p
    rw [latticeHomeomorph_malickiSoleckiC0Rep]
  have hcomp_emb : Topology.IsEmbedding (toCmap ∘ malickiSoleckiC0Rep G) := by
    rw [hcomp]
    exact IsometryEquiv.isInducing_toContinuousMap.isEmbedding.comp
      ((TopologicalGroup.malickiSoleckiEquiv G).toHomeomorph.isEmbedding.comp
        (Homeomorph.inv G).isEmbedding)
  have hind : Topology.IsInducing (malickiSoleckiC0Rep G) :=
    Topology.IsInducing.of_comp (malickiSoleckiC0Rep G).continuous
      continuous_latticeHomeomorph_toContinuousMap_isometry hcomp_emb.isInducing
  have hinj : Function.Injective (malickiSoleckiC0Rep G) := fun g₁ g₂ hg ↦ by
    have h1 : (malickiSoleckiC0Rep G g₁).latticeHomeomorph ⟨1, Sum.inl ()⟩ =
        (malickiSoleckiC0Rep G g₂).latticeHomeomorph ⟨1, Sum.inl ()⟩ := by rw [hg]
    simp only [latticeHomeomorph_malickiSoleckiC0Rep, IsometryEquiv.coe_toHomeomorph,
      TopologicalGroup.malickiSoleckiEquiv_apply, mul_one,
      TopologicalGroup.MalickiSoleckiSpace.ext_iff] at h1
    exact inv_injective h1.1
  refine ⟨⟨hind, hinj⟩, ?_⟩
  have hrange : Set.range (malickiSoleckiC0Rep G) =
      ⋂ (p : Z) (q : Z), {T : LatticeIsometry C₀(Z, ℝ) |
        dist (T.latticeHomeomorph p) (T.latticeHomeomorph q) = dist p q} := by
    ext T
    simp only [Set.mem_iInter]
    constructor
    · rintro ⟨g, rfl⟩ p q
      change dist ((malickiSoleckiC0Rep G g).latticeHomeomorph p)
        ((malickiSoleckiC0Rep G g).latticeHomeomorph q) = dist p q
      rw [latticeHomeomorph_malickiSoleckiC0Rep]
      exact (TopologicalGroup.malickiSoleckiEquiv G g⁻¹).dist_eq p q
    · intro hT
      let Ψ : Z ≃ᵢ Z :=
        { toEquiv := T.latticeHomeomorph.toEquiv
          isometry_toFun := Isometry.of_dist_eq fun p q ↦ hT p q }
      let g : G := (TopologicalGroup.malickiSoleckiEquiv G).symm Ψ
      refine ⟨g⁻¹, LatticeIsometry.ext fun f ↦ ZeroAtInftyContinuousMap.ext fun p ↦ ?_⟩
      have hΨ : TopologicalGroup.malickiSoleckiEquiv G g = Ψ :=
        (TopologicalGroup.malickiSoleckiEquiv G).apply_symm_apply Ψ
      rw [malickiSoleckiC0Rep_apply, T.apply_eq_comp_latticeHomeomorph]
      have hpt : T.latticeHomeomorph p = Ψ p := rfl
      rw [hpt, ← hΨ, inv_inv, TopologicalGroup.malickiSoleckiEquiv_apply]
  rw [hrange]
  refine isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ isClosed_eq ?_
    (continuous_const (y := dist p q))
  exact (((continuous_eval_const (F := C(Z, Z)) p).comp
    continuous_latticeHomeomorph_toContinuousMap_isometry).dist
      ((continuous_eval_const (F := C(Z, Z)) q).comp
        continuous_latticeHomeomorph_toContinuousMap_isometry))

/-- Any locally compact Polish group `G` and every closed subgroup `H ≤ G` are simultaneously
displayable on `C₀(MalickiSoleckiSpace G × unitInterval, ℝ)`. -/
theorem isDisplayableOn_malickiSoleckiSpace_prod_unitInterval (G : Type*) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] :
    IsDisplayableOn G C₀(TopologicalGroup.MalickiSoleckiSpace G × unitInterval, ℝ) ∧
      ∀ H : Subgroup G, IsClosed (H : Set G) →
        IsDisplayableOn H C₀(TopologicalGroup.MalickiSoleckiSpace G × unitInterval, ℝ) := by
  let Z := TopologicalGroup.MalickiSoleckiSpace G
  have hdisp_sub : ∀ H : Subgroup G, IsClosed (H : Set G) →
      IsDisplayableOn H C₀(Z × unitInterval, ℝ) := fun H hH_closed ↦ by
    let φH : H →* LatticeIsometry C₀(Z, ℝ) :=
      (malickiSoleckiC0Rep G).toMonoidHom.comp H.subtype
    let Htilde : Subgroup (LatticeIsometry C₀(Z, ℝ)) := φH.range
    have hemb_G : Topology.IsClosedEmbedding (malickiSoleckiC0Rep G) :=
      isClosedEmbedding_malickiSoleckiC0Rep G
    have hHtilde_closed : IsClosed (Htilde : Set (LatticeIsometry C₀(Z, ℝ))) := by
      have heq : (Htilde : Set (LatticeIsometry C₀(Z, ℝ))) =
          malickiSoleckiC0Rep G '' (H : Set G) := by
        ext T; simp [Htilde, φH]
      rw [heq]
      exact hemb_G.isClosedMap _ hH_closed
    have hHtilde_eq : IsLocallyEquicontinuous
        (fun h : Htilde ↦ ((h : LatticeIsometry C₀(Z, ℝ)).latticeHomeomorph : Z → Z)) := by
      rw [isLocallyEquicontinuous_iff_metric]
      refine fun _ _ ε hε ↦ ⟨ε, hε, fun p₁ _ p₂ _ hp h ↦ ?_⟩
      obtain ⟨h₀, hh₀⟩ := h.2
      have h_eq : h.1 = malickiSoleckiC0Rep G h₀.1 := hh₀.symm
      rw [h_eq, latticeHomeomorph_malickiSoleckiC0Rep]
      change dist ((TopologicalGroup.malickiSoleckiEquiv G h₀.1⁻¹) p₁)
        ((TopologicalGroup.malickiSoleckiEquiv G h₀.1⁻¹) p₂) < ε
      simpa only [(TopologicalGroup.malickiSoleckiEquiv G h₀.1⁻¹).dist_eq] using hp
    have hdisp_Htilde : IsDisplayableOn Htilde C₀(Z × unitInterval, ℝ) :=
      isDisplayableOn_prod_unitInterval Htilde hHtilde_closed hHtilde_eq
    exact hdisp_Htilde.of_continuousMulEquiv
      (continuousMulEquivRange φH (hemb_G.isEmbedding.comp Topology.IsEmbedding.subtypeVal))
  have hdisp_top : IsDisplayableOn (⊤ : Subgroup G) C₀(Z × unitInterval, ℝ) :=
    hdisp_sub ⊤ isClosed_univ
  let eTop : G ≃ₜ* (⊤ : Subgroup G) :=
    { toFun := fun g ↦ ⟨g, Subgroup.mem_top g⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      continuous_toFun := continuous_id.subtype_mk _
      continuous_invFun := continuous_subtype_val }
  exact ⟨hdisp_top.of_continuousMulEquiv eTop, hdisp_sub⟩

/-- Same-universe universal display theorem: for any locally compact Polish group `G : Type u`,
there exists a locally compact Polish space `X : Type u` on which `G` and every closed subgroup
`H ≤ G` are displayable via `C₀(X, ℝ)`. -/
theorem exists_c0_isDisplayableOn_forall_isClosed_subgroup.{u} (G : Type u) [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [PolishSpace G] :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      LocallyCompactSpace X ∧ PolishSpace X ∧
      IsDisplayableOn G C₀(X, ℝ) ∧
      ∀ H : Subgroup G, IsClosed (H : Set G) → IsDisplayableOn H C₀(X, ℝ) := by
  have : PolishSpace unitInterval := (isClosed_Icc : IsClosed (unitInterval : Set ℝ)).polishSpace
  let Z := TopologicalGroup.MalickiSoleckiSpace G
  let homeoU : Z × ULift.{u} unitInterval ≃ₜ Z × unitInterval :=
    (Homeomorph.refl Z).prodCongr Homeomorph.ulift
  have : LocallyCompactSpace (ULift.{u} unitInterval) :=
    Homeomorph.ulift.isClosedEmbedding.locallyCompactSpace
  have : PolishSpace (ULift.{u} unitInterval) :=
    Homeomorph.ulift.isClosedEmbedding.polishSpace
  let eCongr : C₀(Z × unitInterval, ℝ) ≃ₗᵢ[ℝ] C₀(Z × ULift.{u} unitInterval, ℝ) :=
    ZeroAtInftyContinuousMap.congrLeft ℝ ℝ homeoU.symm
  have heCongr_sup : ∀ f g : C₀(Z × unitInterval, ℝ),
      eCongr (f ⊔ g) = eCongr f ⊔ eCongr g :=
    fun _ _ ↦ ZeroAtInftyContinuousMap.ext fun y ↦ by simp [eCongr]
  obtain ⟨hG_disp, hH_disp⟩ := isDisplayableOn_malickiSoleckiSpace_prod_unitInterval G
  exact ⟨Z × ULift.{u} unitInterval, inferInstance, inferInstance, inferInstance,
    hG_disp.of_latticeLinearIsometryEquiv eCongr heCongr_sup,
    fun H hH ↦ (hH_disp H hH).of_latticeLinearIsometryEquiv eCongr heCongr_sup⟩

end CircleAndMalickiSolecki

end Papers.arxiv_2405_11148

end
