module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Homogeneous quadratic
   Lie super algebras", arXiv:2411.08830, https://arxiv.org/abs/2411.08830. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08830.DoubleExtension
public import Papers.arxiv_2411_08830.IsotropicComplement

/-!
# Structure of Indecomposable Homogeneous Quadratic Lie Superalgebras

Formalizes Section 3 of *Homogeneous quadratic Lie super algebras* (`arXiv:2411.08830v1`) under
standard Lean axioms on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Decomposable and indecomposable quadratic Lie superalgebras (`IsDecomposableQuadratic`,
  `IsIndecomposableQuadratic`).
- Minimal nonzero graded ideals of finite-dimensional indecomposable non-simple quadratic Lie
  superalgebras of dimension `> 1` are isotropic and abelian
  (`exists_minimal_isotropic_abelian_ideal`).
- Three-way graded orthogonal decomposition `G = A ⊕ H ⊕ I` with `H = B.orthogonal (A ⊔ I)`,
  Claim 3.1 (`claimJunio10`) relating `ξ_δ : I ≃ (P_δ(A))^*` and `ξ : I ≃ A^*`, and the
  metric decomposition formula (`metric_threeWay_decomp`, equation `descripcion de MI`, where
  `β ∈ 𝒢 l ∩ I` already carries the parity of `ξ_δ(β)` since `|ξ_δ| = 0`).
- Induced structure maps `[·, ·]_A`, `λ`, `μ`, `ρ`, `τ`, `[·, ·]_H`, `γ`, `σ`, `ω_δ` along
  `G = A ⊕ H ⊕ I`, the four bracket decomposition equations (`viernes7Junio`), and Claims 3.2–3.8
  (`indLieSuperalgebraA`, `ind_deh2`, `ind_eq18`, `xiDelta_comp_indSigma`,
  `indOmegaDelta_superCyclic`, `xiDelta_comp_indTau`, `ind_deh3`, `indLieSuperalgebraH`,
  `isInvariantMetric_restrict_H`, `isLieSuperderivation_indRho`, `isBilinSkewSuper_indRho`,
  `xiDelta_comp_indGamma`, `supercommutator_indRho_sub`).
- Corollary 3.9 (`corolario_1` and `corolario_1_charZero`): over any field `F` with
  `δ = 0 → (2 : F) ≠ 0` (without requiring algebraic closure or characteristic zero), every
  finite-dimensional indecomposable non-simple quadratic Lie superalgebra of degree `δ` and
  dimension `> 1` is isometrically isomorphic via `Ψ(x + u + α) = (x, (u, ξ_δ(α)))` to a
  generalized double extension of `(H, [·, ·]_H, B_H)` by `(A, [·, ·]_A)` with `A ≠ ⊥` and
  `Module.finrank F H < Module.finrank F G`.

## Main declarations

- `Papers.arxiv_2411_08830.IsDecomposableQuadratic`,
  `Papers.arxiv_2411_08830.IsIndecomposableQuadratic`.
- `Papers.arxiv_2411_08830.exists_minimal_isotropic_abelian_ideal`.
- `Papers.arxiv_2411_08830.exists_threeWay_orthogonal_decomp`,
  `Papers.arxiv_2411_08830.claimJunio10`,
  `Papers.arxiv_2411_08830.metric_threeWay_decomp`.
- `Papers.arxiv_2411_08830.indLieSuperalgebraA`,
  `Papers.arxiv_2411_08830.xiDelta_comp_indSigma`,
  `Papers.arxiv_2411_08830.indOmegaDelta_superCyclic`,
  `Papers.arxiv_2411_08830.xiDelta_comp_indTau`,
  `Papers.arxiv_2411_08830.isInvariantMetric_restrict_H`,
  `Papers.arxiv_2411_08830.isLieSuperderivation_indRho`,
  `Papers.arxiv_2411_08830.isBilinSkewSuper_indRho`,
  `Papers.arxiv_2411_08830.xiDelta_comp_indGamma`,
  `Papers.arxiv_2411_08830.supercommutator_indRho_sub`.
- `Papers.arxiv_2411_08830.corolario_1`,
  `Papers.arxiv_2411_08830.corolario_1_charZero`.

## Source correspondence

- `main.tex` (`arXiv:2411.08830v1`, §3, lines 618–944).
-/

public section

namespace Papers.arxiv_2411_08830

open Superalgebra LieSuperalgebra TauCeti.LinearMap TauCeti.Graded

private lemma map_units_smul {R M N F' : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [FunLike F' M N] [LinearMapClass F' R M N]
    (f : F') (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma koszulSign_tau_lam (i j k : ZMod 2) :
    koszulSign i j * koszulSign j (i + k) = koszulSign j k := by
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    rcases eq_zero_or_eq_one k with rfl | rfl <;> decide

/-! ### Decomposable and indecomposable quadratic Lie superalgebras -/

section Decomposable

variable {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
variable (𝒢 : ZMod 2 → Submodule R G) [DirectSum.Decomposition 𝒢] [LieSuperalgebra R 𝒢]

/-- A quadratic Lie superalgebra `(G, 𝒢, B)` is *decomposable* if there exists a proper nonzero
graded ideal `I` such that `G = I ⊕ B.orthogonal I`. -/
@[nolint defsWithUnderscore] def IsDecomposableQuadratic (B : LinearMap.BilinForm R G) : Prop :=
  ∃ I : Submodule R G, IsLieSuperIdeal 𝒢 I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsCompl I (B.orthogonal I)

@[simp, grind =] theorem isDecomposableQuadratic_iff {B : LinearMap.BilinForm R G} :
    IsDecomposableQuadratic 𝒢 B ↔ ∃ I : Submodule R G,
      IsLieSuperIdeal 𝒢 I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsCompl I (B.orthogonal I) := by rfl

/-- A quadratic Lie superalgebra `(G, 𝒢, B)` is *indecomposable* if it is not decomposable. -/
@[nolint defsWithUnderscore]
def IsIndecomposableQuadratic (B : LinearMap.BilinForm R G) : Prop := ¬ IsDecomposableQuadratic 𝒢 B

@[simp, grind =] theorem isIndecomposableQuadratic_iff {B : LinearMap.BilinForm R G} :
    IsIndecomposableQuadratic 𝒢 B ↔ ¬ IsDecomposableQuadratic 𝒢 B := by rfl

variable {𝒢}

theorem IsIndecomposableQuadratic.not_isCompl_orthogonal {B : LinearMap.BilinForm R G}
    (hind : IsIndecomposableQuadratic 𝒢 B) {I : Submodule R G} (hI : IsLieSuperIdeal 𝒢 I)
    (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤) : ¬ IsCompl I (B.orthogonal I) :=
  fun hcompl ↦ hind ⟨I, hI, hIbot, hItop, hcompl⟩

end Decomposable

/-! ### Minimal graded ideals, isotropy, and abelianity -/

section MinimalIdealIsotropic

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] [FiniteDimensional F G]
variable (𝒢 : ZMod 2 → Submodule F G) [DirectSum.Decomposition 𝒢] [LieSuperalgebra F 𝒢]

/-- Every minimal nonzero graded ideal `I` of a finite-dimensional indecomposable quadratic Lie
superalgebra `(G, 𝒢, B)` is isotropic (`I ≤ B.orthogonal I`) and abelian. -/
theorem le_orthogonal_and_abelian_of_minimal_isLieSuperIdeal {δ : ZMod 2}
    {B : LinearMap.BilinForm F G} (hB : IsInvariantMetric 𝒢 δ B)
    (hind : IsIndecomposableQuadratic 𝒢 B) {I : Submodule F G}
    (hI : IsLieSuperIdeal 𝒢 I) (hIbot : I ≠ ⊥) (hItop : I ≠ ⊤)
    (hImin : ∀ I' ≤ I, IsLieSuperIdeal 𝒢 I' → I' ≠ ⊥ → I' = I) :
    I ≤ B.orthogonal I ∧ IsAbelianSubalgebra 𝒢 I := by
  let J : Submodule F G := I ⊓ B.orthogonal I
  have hJ : IsLieSuperIdeal 𝒢 J := hI.inf (hB.isLieSuperIdeal_orthogonal hI)
  have hJbot : J ≠ ⊥ := fun hbot ↦ hind.not_isCompl_orthogonal hI hIbot hItop
    ((isCompl_orthogonal_iff_disjoint_of_isGraded hB.nondegenerate).mpr (disjoint_iff.mpr hbot))
  have hle : I ≤ B.orthogonal I := inf_eq_left.mp (hImin J inf_le_left hJ hJbot)
  exact ⟨hle, isAbelianSubalgebra_of_le_orthogonal hB hI hle⟩

/-- Over a field `F`, every finite-dimensional indecomposable non-simple quadratic Lie
superalgebra `(G, 𝒢, B)` of dimension `> 1` contains a minimal nonzero graded ideal `I` which is
isotropic (`I ≤ B.orthogonal I`) and abelian. -/
theorem exists_minimal_isotropic_abelian_ideal {δ : ZMod 2}
    {B : LinearMap.BilinForm F G} (hB : IsInvariantMetric 𝒢 δ B)
    (hind : IsIndecomposableQuadratic 𝒢 B) (hns : ¬ IsSimpleLieSuperalgebra 𝒢)
    (hdim : 1 < Module.finrank F G) :
    ∃ I : Submodule F G,
      IsLieSuperIdeal 𝒢 I ∧ I ≠ ⊥ ∧ I ≠ ⊤ ∧
      (∀ I' ≤ I, IsLieSuperIdeal 𝒢 I' → I' ≠ ⊥ → I' = I) ∧
      I ≤ B.orthogonal I ∧ IsAbelianSubalgebra 𝒢 I := by
  obtain ⟨I, hI, hIbot, hItop, hImin⟩ := exists_minimal_isLieSuperIdeal 𝒢 hdim hns
  obtain ⟨hle, hab⟩ :=
    le_orthogonal_and_abelian_of_minimal_isLieSuperIdeal 𝒢 hB hind hI hIbot hItop hImin
  exact ⟨I, hI, hIbot, hItop, hImin, hle, hab⟩

end MinimalIdealIsotropic

/-! ### Three-way graded decomposition `G = A ⊕ H ⊕ I`, Claim 3.1, and metric formula -/

section ThreeWayDecomposition

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
variable {A H I : Submodule F G}
variable (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)

/-- The canonical `F`-linear isomorphism `↥A × (↥H × ↥I) ≃ₗ[F] G` for a three-way direct-sum
decomposition `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore] noncomputable def threeWayEquiv : (↥A × (↥H × ↥I)) ≃ₗ[F] G :=
  let f : (↥A × (↥H × ↥I)) →ₗ[F] G :=
    LinearMap.mk ⟨fun z ↦ (z.1 : G) + (z.2.1 : G) + (z.2.2 : G),
      fun _ _ ↦ by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add]; abel⟩
      (fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_add, RingHom.id_apply])
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]; intro z hz
    have h1 : ((z.1 : G) + (z.2.2 : G)) + (z.2.1 : G) = 0 := by
      calc ((z.1 : G) + (z.2.2 : G)) + (z.2.1 : G)
          = (z.1 : G) + (z.2.1 : G) + (z.2.2 : G) := by abel
        _ = 0 := hz
    have hu_inf : (z.2.1 : G) ∈ (A ⊔ I) ⊓ H :=
      ⟨eq_neg_of_add_eq_zero_right h1 ▸ (A ⊔ I).neg_mem (Submodule.add_mem_sup z.1.2 z.2.2.2),
       z.2.1.2⟩
    rw [hAI_H_compl.inf_eq_bot, Submodule.mem_bot] at hu_inf
    have hw_zero : (z.1 : G) + (z.2.2 : G) = 0 := by rwa [hu_inf, add_zero] at h1
    have ha_inf : (z.1 : G) ∈ A ⊓ I :=
      ⟨z.1.2, eq_neg_of_add_eq_zero_left hw_zero ▸ I.neg_mem z.2.2.2⟩
    rw [hAI_disj.eq_bot, Submodule.mem_bot] at ha_inf
    have hα_zero : (z.2.2 : G) = 0 := by rwa [ha_inf, zero_add] at hw_zero
    exact Prod.ext (Subtype.ext ha_inf) (Prod.ext (Subtype.ext hu_inf) (Subtype.ext hα_zero))
  have hsurj : Function.Surjective f := fun g ↦ by
    obtain ⟨w, hw, u, hu, rfl⟩ :=
      Submodule.mem_sup.mp (show g ∈ (A ⊔ I) ⊔ H by rw [hAI_H_compl.sup_eq_top]; trivial)
    obtain ⟨a, ha, α, hα, rfl⟩ := Submodule.mem_sup.mp hw
    exact ⟨(⟨a, ha⟩, (⟨u, hu⟩, ⟨α, hα⟩)), by change a + u + α = a + α + u; abel⟩
  LinearEquiv.ofBijective f ⟨hinj, hsurj⟩

@[simp] theorem threeWayEquiv_apply (a : ↥A) (u : ↥H) (α : ↥I) :
    threeWayEquiv hAI_disj hAI_H_compl (a, (u, α)) = (a : G) + (u : G) + (α : G) := by rfl

/-- Canonical `F`-linear projection onto `A` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore] noncomputable def projA : G →ₗ[F] ↥A :=
  (LinearMap.fst F ↥A (↥H × ↥I)).comp (threeWayEquiv hAI_disj hAI_H_compl).symm.toLinearMap

/-- Canonical `F`-linear projection onto `H` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore] noncomputable def projH : G →ₗ[F] ↥H :=
  (LinearMap.fst F ↥H ↥I).comp ((LinearMap.snd F ↥A (↥H × ↥I)).comp
    (threeWayEquiv hAI_disj hAI_H_compl).symm.toLinearMap)

/-- Canonical `F`-linear projection onto `I` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore] noncomputable def projI : G →ₗ[F] ↥I :=
  (LinearMap.snd F ↥H ↥I).comp ((LinearMap.snd F ↥A (↥H × ↥I)).comp
    (threeWayEquiv hAI_disj hAI_H_compl).symm.toLinearMap)

@[simp] theorem threeWayEquiv_symm_apply (g : G) :
    (threeWayEquiv hAI_disj hAI_H_compl).symm g =
      (projA hAI_disj hAI_H_compl g,
        (projH hAI_disj hAI_H_compl g, projI hAI_disj hAI_H_compl g)) := by rfl

theorem projA_add_projH_add_projI (g : G) :
    (projA hAI_disj hAI_H_compl g : G) + (projH hAI_disj hAI_H_compl g : G) +
      (projI hAI_disj hAI_H_compl g : G) = g :=
  (threeWayEquiv hAI_disj hAI_H_compl).apply_symm_apply g

@[simp] theorem projA_threeWay (a : ↥A) (u : ↥H) (α : ↥I) :
    projA hAI_disj hAI_H_compl ((a : G) + (u : G) + (α : G)) = a :=
  congrArg Prod.fst ((threeWayEquiv hAI_disj hAI_H_compl).symm_apply_apply (a, (u, α)))

@[simp] theorem projH_threeWay (a : ↥A) (u : ↥H) (α : ↥I) :
    projH hAI_disj hAI_H_compl ((a : G) + (u : G) + (α : G)) = u :=
  congrArg (fun z ↦ z.2.1) ((threeWayEquiv hAI_disj hAI_H_compl).symm_apply_apply (a, (u, α)))

@[simp] theorem projI_threeWay (a : ↥A) (u : ↥H) (α : ↥I) :
    projI hAI_disj hAI_H_compl ((a : G) + (u : G) + (α : G)) = α :=
  congrArg (fun z ↦ z.2.2) ((threeWayEquiv hAI_disj hAI_H_compl).symm_apply_apply (a, (u, α)))

@[simp] theorem projA_of_mem_A (a : ↥A) : projA hAI_disj hAI_H_compl (a : G) = a := by
  simpa using projA_threeWay hAI_disj hAI_H_compl a 0 0
@[simp] theorem projH_of_mem_A (a : ↥A) : projH hAI_disj hAI_H_compl (a : G) = 0 := by
  simpa using projH_threeWay hAI_disj hAI_H_compl a 0 0
@[simp] theorem projI_of_mem_A (a : ↥A) : projI hAI_disj hAI_H_compl (a : G) = 0 := by
  simpa using projI_threeWay hAI_disj hAI_H_compl a 0 0
@[simp] theorem projA_of_mem_H (u : ↥H) : projA hAI_disj hAI_H_compl (u : G) = 0 := by
  simpa using projA_threeWay hAI_disj hAI_H_compl 0 u 0
@[simp] theorem projH_of_mem_H (u : ↥H) : projH hAI_disj hAI_H_compl (u : G) = u := by
  simpa using projH_threeWay hAI_disj hAI_H_compl 0 u 0
@[simp] theorem projI_of_mem_H (u : ↥H) : projI hAI_disj hAI_H_compl (u : G) = 0 := by
  simpa using projI_threeWay hAI_disj hAI_H_compl 0 u 0
@[simp] theorem projA_of_mem_I (α : ↥I) : projA hAI_disj hAI_H_compl (α : G) = 0 := by
  simpa using projA_threeWay hAI_disj hAI_H_compl 0 0 α
@[simp] theorem projH_of_mem_I (α : ↥I) : projH hAI_disj hAI_H_compl (α : G) = 0 := by
  simpa using projH_threeWay hAI_disj hAI_H_compl 0 0 α
@[simp] theorem projI_of_mem_I (α : ↥I) : projI hAI_disj hAI_H_compl (α : G) = α := by
  simpa using projI_threeWay hAI_disj hAI_H_compl 0 0 α

theorem projA_eq_zero_of_mem_sup_HI {g : G} (hg : g ∈ H ⊔ I) :
    projA hAI_disj hAI_H_compl g = 0 := by
  obtain ⟨u, hu, α, hα, rfl⟩ := Submodule.mem_sup.mp hg
  simp [projA_of_mem_H hAI_disj hAI_H_compl ⟨u, hu⟩, projA_of_mem_I hAI_disj hAI_H_compl ⟨α, hα⟩]

/-- **Claim 3.1 (`claimJunio10`)**: `ξ_δ : ↥I ≃ₗ[F] Module.Dual F ↥A` is an even linear
equivalence into `(P_δ(A))^*`, while `ξ := ξ_δ : ↥I ≃ₗ[F] Module.Dual F ↥A` is homogeneous of
degree `δ` into `A^*` and satisfies `P_δ ∘ ξ = ξ_δ`. -/
theorem claimJunio10 (𝒢 : ZMod 2 → Submodule F G) {δ : ZMod 2}
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta) :
    let xi : ↥I ≃ₗ[F] Module.Dual F ↥A := xiDelta
    IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta ∧
      IsHomogeneous xi.toLinearMap (subGrading 𝒢 I) (dualGrading (subGrading 𝒢 A)) δ ∧
      (parityShiftHom F (Module.Dual F ↥A)).toLinearMap.comp xi.toLinearMap =
        xiDelta.toLinearMap := by
  intro xi
  refine ⟨hxiDelta_even, isHomogeneous_def.mpr fun p α hα ↦ ?_,
    LinearMap.ext fun _ ↦ parityShiftHom_apply _ _ _⟩
  have hmem := (hxiDelta_even.map_mem_iff p α).mpr hα
  rwa [← parityShift_dualGrading, parityShift_apply] at hmem

section GradedProjections

variable (𝒢 : ZMod 2 → Submodule F G) [DirectSum.Decomposition 𝒢]

theorem isEvenLinearEquiv_threeWayEquiv (hA_gr : IsGradedSubmodule 𝒢 A)
    (hH_gr : IsGradedSubmodule 𝒢 H) (hI_gr : IsGradedSubmodule 𝒢 I) :
    let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
    let _ := decompositionSubGrading 𝒢 hI_gr
    IsEvenLinearEquiv (sumGrading (subGrading 𝒢 A) (sumGrading (subGrading 𝒢 H) (subGrading 𝒢 I)))
      𝒢 (threeWayEquiv hAI_disj hAI_H_compl) := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := decompositionSubGrading 𝒢 hI_gr
  refine isEvenLinearEquiv_of_isHomogeneous (isHomogeneous_def.mpr fun i z hz ↦ ?_)
  rcases mem_sumGrading_iff.mp hz with ⟨ha, hu, hα⟩
  rw [add_zero]; exact add_mem (add_mem ha hu) hα

private lemma threeWay_symm_mem (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hI_gr : IsGradedSubmodule 𝒢 I) {i : ZMod 2} {g : G} (hg : g ∈ 𝒢 i) :
    projA hAI_disj hAI_H_compl g ∈ subGrading 𝒢 A i ∧
      projH hAI_disj hAI_H_compl g ∈ subGrading 𝒢 H i ∧
      projI hAI_disj hAI_H_compl g ∈ subGrading 𝒢 I i :=
  mem_sumGrading_iff.mp
    (((isEvenLinearEquiv_threeWayEquiv hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI_gr).symm.map_mem_iff
      i g).mpr hg)

theorem isHomogeneous_projA (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hI_gr : IsGradedSubmodule 𝒢 I) :
    IsHomogeneous (projA hAI_disj hAI_H_compl) 𝒢 (subGrading 𝒢 A) 0 :=
  isHomogeneous_def.mpr fun i g hg ↦ by
    rw [add_zero]; exact (threeWay_symm_mem hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI_gr hg).1

theorem isHomogeneous_projH (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hI_gr : IsGradedSubmodule 𝒢 I) :
    IsHomogeneous (projH hAI_disj hAI_H_compl) 𝒢 (subGrading 𝒢 H) 0 :=
  isHomogeneous_def.mpr fun i g hg ↦ by
    rw [add_zero]; exact (threeWay_symm_mem hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI_gr hg).2.1

theorem isHomogeneous_projI (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hI_gr : IsGradedSubmodule 𝒢 I) :
    IsHomogeneous (projI hAI_disj hAI_H_compl) 𝒢 (subGrading 𝒢 I) 0 :=
  isHomogeneous_def.mpr fun i g hg ↦ by
    rw [add_zero]; exact (threeWay_symm_mem hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI_gr hg).2.2

/-- **Metric decomposition formula (equation `descripcion de MI`, L671)**: for `x ∈ 𝒢 i ∩ A`,
`u, v ∈ H = B.orthogonal (A ⊔ I)`, `α ∈ I`, `y ∈ A`, and `β ∈ 𝒢 l ∩ I`,
`B (x + u + α) (y + v + β) = (-1)^{i l} ξ_δ(β)(P_δ(x)) + B(u, v) + ξ_δ(α)(y)`. -/
theorem metric_threeWay_decomp [LieSuperalgebra F 𝒢] {δ : ZMod 2} {B : LinearMap.BilinForm F G}
    (hB : IsInvariantMetric 𝒢 δ B) (hA_gr : IsGradedSubmodule 𝒢 A) (hI_gr : IsGradedSubmodule 𝒢 I)
    (hA_iso : A ≤ B.orthogonal A) (hI_iso : I ≤ B.orthogonal I)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b)
    {i l : ZMod 2} {x u α y v β : G} (hxA : x ∈ A) (hx_gr : x ∈ 𝒢 i) (huH : u ∈ H) (hαI : α ∈ I)
    (hyA : y ∈ A) (hvH : v ∈ H) (hβI : β ∈ I) (hβ_gr : β ∈ 𝒢 l) :
    B (x + u + α) (y + v + β) =
      koszulSign i l • xiDelta ⟨β, hβI⟩ ⟨x, hxA⟩ + B u v + xiDelta ⟨α, hαI⟩ ⟨y, hyA⟩ := by
  have huL := (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hB.superSymm hB.homogeneous
    (IsGradedSubmodule.sup hA_gr hI_gr)).mp (hH_orth ▸ huH)
  have hvR : ∀ w ∈ A ⊔ I, B w v = 0 := fun w hw ↦ (hH_orth ▸ hvH) w hw
  simp only [map_add, LinearMap.add_apply, hA_iso hyA x hxA, hvR x (Submodule.mem_sup_left hxA),
    hB.superSymm.swap hx_gr hβ_gr, hxi ⟨β, hβI⟩ ⟨x, hxA⟩, huL y (Submodule.mem_sup_left hyA),
    huL β (Submodule.mem_sup_right hβI), (hxi ⟨α, hαI⟩ ⟨y, hyA⟩).symm,
    hvR α (Submodule.mem_sup_right hαI), hI_iso hβI α hαI, add_zero, zero_add]
  abel

end GradedProjections

section ThreeWayOrthogonalField

variable [FiniteDimensional F G] (𝒢 : ZMod 2 → Submodule F G) [DirectSum.Decomposition 𝒢]

/-- Given a graded isotropic subspace `I` of a finite-dimensional superspace `(G, 𝒢)` with a
nondegenerate, super-symmetric, parity-`δ` homogeneous bilinear form `B` (`δ = 0 → (2 : F) ≠ 0`),
there exist graded subspaces `A` and `H := B.orthogonal (A ⊔ I)` yielding the three-way graded
orthogonal decomposition `G = A ⊕ H ⊕ I` and even linear equivalence `ξ_δ : I ≃ (P_δ(A))^*`. -/
theorem exists_threeWay_orthogonal_decomp {δ : ZMod 2} (hchar : δ = 0 → (2 : F) ≠ 0)
    {B : LinearMap.BilinForm F G}
    (hnd : B.Nondegenerate) (hsym : IsSuperSymmForm 𝒢 B) (hhom : IsHomogeneousForm 𝒢 δ B)
    {I : Submodule F G} (hI_gr : IsGradedSubmodule 𝒢 I) (hI_iso : I ≤ B.orthogonal I) :
    ∃ (A H : Submodule F G),
      H = B.orthogonal (A ⊔ I) ∧ IsGradedSubmodule 𝒢 A ∧ IsGradedSubmodule 𝒢 H ∧
      A ≤ B.orthogonal A ∧ Module.finrank F A = Module.finrank F I ∧ Disjoint A I ∧
      IsCompl (A ⊔ I) H ∧ Disjoint A H ∧ Disjoint H I ∧ A ⊔ H ⊔ I = ⊤ ∧
      B.orthogonal H = A ⊔ I ∧ B.orthogonal I = H ⊔ I ∧ (B.restrict H).Nondegenerate ∧
      ∃ xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A,
        IsEvenLinearEquiv (subGrading 𝒢 I)
          (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta ∧
        ∀ (x : ↥I) (a : ↥A), xiDelta x a = B x a := by
  obtain ⟨A, hA_gr, hA_iso, hA_dim, hAI_disj, hAI_nd, xiDelta, hxi_even, hxi_apply⟩ :=
    exists_isotropic_graded_compl 𝒢 hchar hnd hsym hhom hI_gr hI_iso
  let H : Submodule F G := B.orthogonal (A ⊔ I)
  have hAI_gr := IsGradedSubmodule.sup hA_gr hI_gr
  have hH_gr := isGradedSubmodule_orthogonal 𝒢 hhom hAI_gr
  have hAI_H :=
    isCompl_orthogonal_of_restrict_nondegenerate_of_isGraded 𝒢 hnd hsym hhom hAI_gr hAI_nd
  have hHI_disj : Disjoint H I := hAI_H.disjoint.symm.mono_right le_sup_right
  have hH_orth : B.orthogonal H = A ⊔ I := orthogonal_orthogonal_of_isGraded 𝒢 hnd hsym hhom hAI_gr
  have hI_orth : B.orthogonal I = H ⊔ I := by
    refine (Submodule.eq_of_le_of_finrank_le
      (sup_le (by dsimp only [H]; rw [orthogonal_sup]; exact inf_le_right) hI_iso) ?_).symm
    have hsum_HI := Submodule.finrank_sup_add_finrank_inf_eq H I
    rw [hHI_disj.eq_bot, finrank_bot, add_zero] at hsum_HI
    have hsum_AI := Submodule.finrank_sup_add_finrank_inf_eq A I
    rw [hAI_disj.eq_bot, finrank_bot, add_zero, hA_dim] at hsum_AI
    have hfr_H : Module.finrank F ↥H = Module.finrank F G - Module.finrank F ↥(A ⊔ I) :=
      LinearMap.BilinForm.finrank_orthogonal hnd (A ⊔ I)
    have hfr_I := LinearMap.BilinForm.finrank_orthogonal hnd I
    have hAI_le : Module.finrank F ↥(A ⊔ I) ≤ Module.finrank F G := Submodule.finrank_le (A ⊔ I)
    omega
  exact ⟨A, H, rfl, hA_gr, hH_gr, hA_iso, hA_dim, hAI_disj, hAI_H,
    hAI_H.disjoint.mono_left le_sup_left, hHI_disj,
    by rw [sup_right_comm A H I, hAI_H.sup_eq_top], hH_orth, hI_orth,
    (nondegenerate_restrict_iff_disjoint_orthogonal_of_isGraded 𝒢 hsym hhom hH_gr).mpr
      (by rw [hH_orth]; exact hAI_H.disjoint.symm), xiDelta, hxi_even, hxi_apply⟩

end ThreeWayOrthogonalField

end ThreeWayDecomposition

/-! ### Induced structure maps and Claims 3.2–3.8 -/

section InducedMaps

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
variable (𝒢 : ZMod 2 → Submodule F G) [DirectSum.Decomposition 𝒢] [LieSuperalgebra F 𝒢]
variable {A H I : Submodule F G}

private noncomputable def projBilin {S₁ S₂ : Submodule F G} {M : Type*} [AddCommGroup M]
    [Module F M] (p : G →ₗ[F] M) : ↥S₁ →ₗ[F] ↥S₂ →ₗ[F] M :=
  LinearMap.mk₂ F (fun x y ↦ p (bracket 𝒢 (x : G) (y : G)))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

/-- The induced bilinear bracket `[·, ·]_A : A →ₗ[F] A →ₗ[F] A` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore]
noncomputable def indBrA (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H) :
    ↥A →ₗ[F] ↥A →ₗ[F] ↥A := projBilin 𝒢 (projA hAI_disj hAI_H_compl)

@[simp, grind =] theorem indBrA_apply (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (x y : ↥A) : indBrA 𝒢 hAI_disj hAI_H_compl x y =
      projA hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (y : G)) := by rfl

/-- The induced cocycle map `λ : A →ₗ[F] A →ₗ[F] H` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore]
noncomputable def indLam (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H) :
    ↥A →ₗ[F] ↥A →ₗ[F] ↥H := projBilin 𝒢 (projH hAI_disj hAI_H_compl)

@[simp, grind =] theorem indLam_apply (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (x y : ↥A) : indLam 𝒢 hAI_disj hAI_H_compl x y =
      projH hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (y : G)) := by rfl

/-- The induced bilinear map `μ : A →ₗ[F] A →ₗ[F] I` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore]
noncomputable def indMu (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H) :
    ↥A →ₗ[F] ↥A →ₗ[F] ↥I := projBilin 𝒢 (projI hAI_disj hAI_H_compl)

@[simp, grind =] theorem indMu_apply (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (x y : ↥A) : indMu 𝒢 hAI_disj hAI_H_compl x y =
      projI hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (y : G)) := by rfl

/-- The induced action `ρ : A →ₗ[F] H →ₗ[F] H` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore]
noncomputable def indRho (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H) :
    ↥A →ₗ[F] ↥H →ₗ[F] ↥H := projBilin 𝒢 (projH hAI_disj hAI_H_compl)

@[simp, grind =] theorem indRho_apply (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (x : ↥A) (u : ↥H) : indRho 𝒢 hAI_disj hAI_H_compl x u =
      projH hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (u : G)) := by rfl

/-- The induced bilinear map `τ : A →ₗ[F] H →ₗ[F] I` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore]
noncomputable def indTau (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H) :
    ↥A →ₗ[F] ↥H →ₗ[F] ↥I := projBilin 𝒢 (projI hAI_disj hAI_H_compl)

@[simp, grind =] theorem indTau_apply (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (x : ↥A) (u : ↥H) : indTau 𝒢 hAI_disj hAI_H_compl x u =
      projI hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (u : G)) := by rfl

/-- The induced bilinear bracket `[·, ·]_H : H →ₗ[F] H →ₗ[F] H` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore]
noncomputable def indBrH (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H) :
    ↥H →ₗ[F] ↥H →ₗ[F] ↥H := projBilin 𝒢 (projH hAI_disj hAI_H_compl)

@[simp, grind =] theorem indBrH_apply (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (u v : ↥H) : indBrH 𝒢 hAI_disj hAI_H_compl u v =
      projH hAI_disj hAI_H_compl (bracket 𝒢 (u : G) (v : G)) := by rfl

/-- The induced cocycle map `γ : H →ₗ[F] H →ₗ[F] I` along `G = A ⊕ H ⊕ I`. -/
@[nolint defsWithUnderscore]
noncomputable def indGamma (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H) :
    ↥H →ₗ[F] ↥H →ₗ[F] ↥I := projBilin 𝒢 (projI hAI_disj hAI_H_compl)

@[simp, grind =] theorem indGamma_apply (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (u v : ↥H) : indGamma 𝒢 hAI_disj hAI_H_compl u v =
      projI hAI_disj hAI_H_compl (bracket 𝒢 (u : G) (v : G)) := by rfl

/-- The induced action `σ : A →ₗ[F] I →ₗ[F] I` defined by `σ(x)(α) = [x, α]` for an ideal `I`. -/
@[nolint defsWithUnderscore] def indSigma (hI : IsLieSuperIdeal 𝒢 I) : ↥A →ₗ[F] ↥I →ₗ[F] ↥I :=
  LinearMap.mk₂ F (fun x α ↦ ⟨bracket 𝒢 (x : G) (α : G), hI.bracket_mem_right (x : G) α.2⟩)
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))
    (fun _ _ _ ↦ Subtype.ext (by simp)) (fun _ _ _ ↦ Subtype.ext (by simp))

@[simp, grind =] theorem indSigma_apply (hI : IsLieSuperIdeal 𝒢 I) (x : ↥A) (α : ↥I) :
    indSigma 𝒢 hI x α = ⟨bracket 𝒢 (x : G) (α : G), hI.bracket_mem_right (x : G) α.2⟩ := by rfl

/-- The induced dual cocycle `ω_δ = ξ_δ ∘₂ μ : A →ₗ[F] A →ₗ[F] Module.Dual F A`. -/
@[nolint defsWithUnderscore]
noncomputable def indOmegaDelta (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A) : ↥A →ₗ[F] ↥A →ₗ[F] Module.Dual F ↥A :=
  projBilin 𝒢 (xiDelta.toLinearMap.comp (projI hAI_disj hAI_H_compl))

@[simp, grind =] theorem indOmegaDelta_apply (hAI_disj : Disjoint A I)
    (hAI_H_compl : IsCompl (A ⊔ I) H) (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A) (x y : ↥A) :
    indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta x y =
      xiDelta (indMu 𝒢 hAI_disj hAI_H_compl x y) := by rfl

variable {𝒢} {δ : ZMod 2} {B : LinearMap.BilinForm F G}

/-! #### Bracket decomposition equations (`viernes7Junio`) and parity/skew-symmetry -/

theorem bracket_aa_decomp (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H) (x y : ↥A) :
    bracket 𝒢 (x : G) (y : G) =
      (indBrA 𝒢 hAI_disj hAI_H_compl x y : G) + (indLam 𝒢 hAI_disj hAI_H_compl x y : G) +
        (indMu 𝒢 hAI_disj hAI_H_compl x y : G) :=
  (projA_add_projH_add_projI hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (y : G))).symm

private lemma mem_orthogonal_sup_AI_of_mem_H (hH_orth : H = B.orthogonal (A ⊔ I)) (u : ↥H) :
    (u : G) ∈ B.orthogonal (A ⊔ I) := hH_orth ▸ u.2

private lemma bilin_h_sup_AI_eq_zero (hB : IsInvariantMetric 𝒢 δ B) (hA_gr : IsGradedSubmodule 𝒢 A)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_gr : IsGradedSubmodule 𝒢 I) (u : ↥H) {w : G}
    (hw : w ∈ A ⊔ I) : B (u : G) w = 0 :=
  (mem_orthogonal_iff_forall_left_of_isGraded 𝒢 hB.superSymm hB.homogeneous
    (IsGradedSubmodule.sup hA_gr hI_gr)).mp (mem_orthogonal_sup_AI_of_mem_H hH_orth u) w hw

private lemma bracket_decomp_hi_of_mem_H (hB : IsInvariantMetric 𝒢 δ B)
    (hI : IsLieSuperIdeal 𝒢 I) (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I) (g : G) (u : ↥H) :
    bracket 𝒢 g (u : G) =
      (projH hAI_disj hAI_H_compl (bracket 𝒢 g (u : G)) : G) +
        (projI hAI_disj hAI_H_compl (bracket 𝒢 g (u : G)) : G) := by
  have hu := mem_orthogonal_sup_AI_of_mem_H hH_orth u
  rw [orthogonal_sup] at hu
  have hmem : bracket 𝒢 g (u : G) ∈ H ⊔ I :=
    hI_orth ▸ (hB.isLieSuperIdeal_orthogonal hI).bracket_mem_right g hu.2
  have htot := projA_add_projH_add_projI hAI_disj hAI_H_compl (bracket 𝒢 g (u : G))
  rw [projA_eq_zero_of_mem_sup_HI hAI_disj hAI_H_compl hmem, Submodule.coe_zero, zero_add] at htot
  exact htot.symm

theorem bracket_ah_decomp (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I) (x : ↥A) (u : ↥H) :
    bracket 𝒢 (x : G) (u : G) =
      (indRho 𝒢 hAI_disj hAI_H_compl x u : G) + (indTau 𝒢 hAI_disj hAI_H_compl x u : G) :=
  bracket_decomp_hi_of_mem_H hB hI hAI_disj hAI_H_compl hH_orth hI_orth (x : G) u

theorem bracket_hh_decomp (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I) (u v : ↥H) :
    bracket 𝒢 (u : G) (v : G) =
      (indBrH 𝒢 hAI_disj hAI_H_compl u v : G) + (indGamma 𝒢 hAI_disj hAI_H_compl u v : G) :=
  bracket_decomp_hi_of_mem_H hB hI hAI_disj hAI_H_compl hH_orth hI_orth (u : G) v

theorem bracket_hi_eq_zero (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (u : ↥H) (α : ↥I) :
    bracket 𝒢 (u : G) (α : G) = 0 := by
  have hu := mem_orthogonal_sup_AI_of_mem_H hH_orth u
  rw [orthogonal_sup] at hu
  exact (mem_centralizerSubmodule_iff 𝒢).mp (hB.orthogonal_le_centralizerSubmodule hI hu.2)
    (α : G) α.2

theorem bracket_ih_eq_zero (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (α : ↥I) (u : ↥H) :
    bracket 𝒢 (α : G) (u : G) = 0 := by
  have hOI_gr := isGradedSubmodule_orthogonal 𝒢 hB.homogeneous hI.isGradedSubmodule
  have huOI : (u : G) ∈ B.orthogonal I :=
    (orthogonal_sup B A I ▸ mem_orthogonal_sup_AI_of_mem_H hH_orth u).2
  have h0 {i j : ZMod 2} : bracket 𝒢 (proj 𝒢 i (α : G)) (proj 𝒢 j (u : G)) = 0 :=
    (bracket_eq_zero_comm_of_mem 𝒢 (proj_mem 𝒢 j (u : G)) (proj_mem 𝒢 i (α : G))).mp
      ((mem_centralizerSubmodule_iff 𝒢).mp (hB.orthogonal_le_centralizerSubmodule hI
        (hOI_gr j _ huOI)) _ (hI.isGradedSubmodule i _ α.2))
  rw [← proj_zero_add_proj_one 𝒢 (α : G), ← proj_zero_add_proj_one 𝒢 (u : G)]
  simp only [map_add, LinearMap.add_apply, h0, add_zero]

private lemma proj_bracket_mem {S : Submodule F G} (p : G →ₗ[F] ↥S)
    (hp : IsHomogeneous p 𝒢 (subGrading 𝒢 S) 0) {i j : ZMod 2} {x y : G}
    (hx : x ∈ 𝒢 i) (hy : y ∈ 𝒢 j) : p (bracket 𝒢 x y) ∈ subGrading 𝒢 S (i + j) := by
  simpa using hp.map_mem (bracket_mem_grading (ℒ := 𝒢) hx hy)

theorem indLam_mem (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hI_gr : IsGradedSubmodule 𝒢 I) {i j : ZMod 2} {x y : ↥A}
    (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) :
    indLam 𝒢 hAI_disj hAI_H_compl x y ∈ subGrading 𝒢 H (i + j) :=
  proj_bracket_mem _ (isHomogeneous_projH hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI_gr) hx hy

private lemma proj_bracket_skew {M : Type*} [AddCommGroup M] [Module F M]
    (p : G →ₗ[F] M) {i j : ZMod 2} {x y : G} (hx : x ∈ 𝒢 i) (hy : y ∈ 𝒢 j) :
    p (bracket 𝒢 x y) = -(koszulSign i j • p (bracket 𝒢 y x)) := by
  rw [bracket_skew (ℒ := 𝒢) hx hy, map_neg, map_units_smul]

theorem indLam_skew (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    {i j : ZMod 2} {x y : ↥A} (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) :
    indLam 𝒢 hAI_disj hAI_H_compl x y = -(koszulSign i j • indLam 𝒢 hAI_disj hAI_H_compl y x) :=
  proj_bracket_skew (projH hAI_disj hAI_H_compl) hx hy

/-! #### Claim 3.2 (`a es superalgebra`) -/

private lemma bracket_aaa_expand (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I) (x y z : ↥A) :
    bracket 𝒢 (x : G) (bracket 𝒢 (y : G) (z : G)) =
      ((indBrA 𝒢 hAI_disj hAI_H_compl x (indBrA 𝒢 hAI_disj hAI_H_compl y z) : G) +
        ((indLam 𝒢 hAI_disj hAI_H_compl x (indBrA 𝒢 hAI_disj hAI_H_compl y z) +
          indRho 𝒢 hAI_disj hAI_H_compl x (indLam 𝒢 hAI_disj hAI_H_compl y z) : ↥H) : G) +
        ((indMu 𝒢 hAI_disj hAI_H_compl x (indBrA 𝒢 hAI_disj hAI_H_compl y z) +
          indTau 𝒢 hAI_disj hAI_H_compl x (indLam 𝒢 hAI_disj hAI_H_compl y z) +
          indSigma 𝒢 hI x (indMu 𝒢 hAI_disj hAI_H_compl y z) : ↥I) : G)) := by
  rw [bracket_aa_decomp hAI_disj hAI_H_compl y z, map_add, map_add,
    bracket_aa_decomp hAI_disj hAI_H_compl x _,
    bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth x _]
  simp only [Submodule.coe_add, indSigma_apply]; abel

/-- **Claim 3.2, Part I (`a es superalgebra`)**: `(↥A, indBrA)` is a Lie superalgebra graded by
`subGrading 𝒢 A`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def indLieSuperalgebraA (hB : IsInvariantMetric 𝒢 δ B)
    (hI : IsLieSuperIdeal 𝒢 I) (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I) :
    let _ := decompositionSubGrading 𝒢 hA_gr
    LieSuperalgebra F (subGrading 𝒢 A) :=
  let _ := decompositionSubGrading 𝒢 hA_gr
  { bracket := indBrA 𝒢 hAI_disj hAI_H_compl
    bracket_mem_grading := fun {_ _ _ _} hx hy ↦ proj_bracket_mem _
      (isHomogeneous_projA hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI.isGradedSubmodule) hx hy
    bracket_skew := fun {_ _ _ _} hx hy ↦ proj_bracket_skew (projA hAI_disj hAI_H_compl) hx hy
    bracket_jacobi := fun {i j x y} z hx hy ↦ by
      have hxG : (x : G) ∈ 𝒢 i := hx; have hyG : (y : G) ∈ 𝒢 j := hy
      have hjac := congrArg (projA hAI_disj hAI_H_compl) (bracket_jacobi (ℒ := 𝒢) (z : G) hxG hyG)
      rw [map_add, map_units_smul,
        bracket_aaa_expand hB hI hAI_disj hAI_H_compl hH_orth hI_orth x y z,
        bracket_aaa_expand hB hI hAI_disj hAI_H_compl hH_orth hI_orth y x z,
        bracket_aa_decomp hAI_disj hAI_H_compl x y] at hjac
      simp only [map_add, LinearMap.add_apply, projA_of_mem_A, projA_of_mem_H,
        projA_of_mem_I, add_zero] at hjac
      rw [bracket_aa_decomp hAI_disj hAI_H_compl _ z] at hjac
      simp only [map_add, projA_of_mem_A, projA_of_mem_H, projA_of_mem_I, add_zero] at hjac
      have hhz : bracket 𝒢 ((indLam 𝒢 hAI_disj hAI_H_compl x y : ↥H) : G) (z : G) ∈ H ⊔ I :=
        hI_orth ▸ (hB.isLieSuperIdeal_orthogonal hI).bracket_mem_left
          (hI_orth.symm ▸ Submodule.mem_sup_left (indLam 𝒢 hAI_disj hAI_H_compl x y).2) (z : G)
      have hiz : bracket 𝒢 ((indMu 𝒢 hAI_disj hAI_H_compl x y : ↥I) : G) (z : G) ∈ H ⊔ I :=
        Submodule.mem_sup_right (hI.bracket_mem_left (indMu 𝒢 hAI_disj hAI_H_compl x y).2 (z : G))
      rwa [projA_eq_zero_of_mem_sup_HI hAI_disj hAI_H_compl hhz,
        projA_eq_zero_of_mem_sup_HI hAI_disj hAI_H_compl hiz, add_zero, add_zero] at hjac }

private lemma cyclic_proj_jacobi (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    {M : Type*} [AddCommGroup M] [Module F M] (p : G →ₗ[F] M)
    {i j k : ZMod 2} {x y z : ↥A}
    (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) (hz : z ∈ subGrading 𝒢 A k) :
    let f := fun a b c : ↥A ↦
      p ((indBrA 𝒢 hAI_disj hAI_H_compl a (indBrA 𝒢 hAI_disj hAI_H_compl b c) : G) +
        ((indLam 𝒢 hAI_disj hAI_H_compl a (indBrA 𝒢 hAI_disj hAI_H_compl b c) +
          indRho 𝒢 hAI_disj hAI_H_compl a (indLam 𝒢 hAI_disj hAI_H_compl b c) : ↥H) : G) +
        ((indMu 𝒢 hAI_disj hAI_H_compl a (indBrA 𝒢 hAI_disj hAI_H_compl b c) +
          indTau 𝒢 hAI_disj hAI_H_compl a (indLam 𝒢 hAI_disj hAI_H_compl b c) +
          indSigma 𝒢 hI a (indMu 𝒢 hAI_disj hAI_H_compl b c) : ↥I) : G))
    koszulSign k i • f x y z + koszulSign i j • f y z x + koszulSign j k • f z x y = 0 := by
  have hxG : (x : G) ∈ 𝒢 i := hx; have hyG : (y : G) ∈ 𝒢 j := hy; have hzG : (z : G) ∈ 𝒢 k := hz
  have hcyc := congrArg p (bracket_jacobi_cyclic 𝒢 hxG hyG hzG)
  rw [map_zero, map_add, map_add, map_units_smul, map_units_smul, map_units_smul,
    bracket_aaa_expand hB hI hAI_disj hAI_H_compl hH_orth hI_orth x y z,
    bracket_aaa_expand hB hI hAI_disj hAI_H_compl hH_orth hI_orth y z x,
    bracket_aaa_expand hB hI hAI_disj hAI_H_compl hH_orth hI_orth z x y,
    koszulSign_comm i k, koszulSign_comm j i, koszulSign_comm k j] at hcyc
  exact hcyc

/-- **Claim 3.2, Part II (equation `17`)**: compatibility cocycle identity connecting `ρ`, `λ`,
and `[·, ·]_A`. -/
theorem ind_deh2 (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    {i j k : ZMod 2} {x y z : ↥A}
    (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) (hz : z ∈ subGrading 𝒢 A k) :
    let term := fun a b c : ↥A ↦
      indRho 𝒢 hAI_disj hAI_H_compl a (indLam 𝒢 hAI_disj hAI_H_compl b c) +
        indLam 𝒢 hAI_disj hAI_H_compl a (indBrA 𝒢 hAI_disj hAI_H_compl b c)
    koszulSign k i • term x y z + koszulSign i j • term y z x +
      koszulSign j k • term z x y = 0 := by
  simpa only [projH_threeWay, add_comm (indLam 𝒢 hAI_disj hAI_H_compl _ _)] using
    cyclic_proj_jacobi hB hI hAI_disj hAI_H_compl hH_orth hI_orth
      (projH hAI_disj hAI_H_compl) hx hy hz

/-- **Claim 3.2, Part III (equation `18`)**: `I`-valued cyclic identity connecting `μ`, `τ`, `λ`,
and `σ`. -/
theorem ind_eq18 (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    {i j k : ZMod 2} {x y z : ↥A}
    (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) (hz : z ∈ subGrading 𝒢 A k) :
    let term := fun a b c : ↥A ↦
      indMu 𝒢 hAI_disj hAI_H_compl a (indBrA 𝒢 hAI_disj hAI_H_compl b c) +
        indTau 𝒢 hAI_disj hAI_H_compl a (indLam 𝒢 hAI_disj hAI_H_compl b c) +
        indSigma 𝒢 hI a (indMu 𝒢 hAI_disj hAI_H_compl b c)
    koszulSign k i • term x y z + koszulSign i j • term y z x +
      koszulSign j k • term z x y = 0 := by
  simpa only [projI_threeWay] using cyclic_proj_jacobi hB hI hAI_disj hAI_H_compl hH_orth hI_orth
    (projI hAI_disj hAI_H_compl) hx hy hz

/-! #### Claim 3.3 (`sigma es representacion`, equation `28`) -/

/-- **Claim 3.3, Part I (`sigma es representacion`, equation `28`)**: `ξ_δ ∘ σ(x) = ad_δ^*(x) ∘ ξ_δ`
for all `x : ↥A`, intertwining the induced action `σ` on `I` with the `δ`-coadjoint representation
on `(P_δ(A))^*`. -/
theorem xiDelta_comp_indSigma (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (hI_iso : I ≤ B.orthogonal I) (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b) (x : ↥A) :
    let _ := decompositionSubGrading 𝒢 hA_gr
    let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    xiDelta.toLinearMap.comp (indSigma 𝒢 hI x) =
      (coadjointRepDelta (subGrading 𝒢 A) δ x).comp xiDelta.toLinearMap := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hI.isGradedSubmodule
  let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  have hhom : ∀ {i : ZMod 2} {a : ↥A}, a ∈ subGrading 𝒢 A i →
      xiDelta.toLinearMap.comp (indSigma 𝒢 hI a) =
        (coadjointRepDelta (subGrading 𝒢 A) δ a).comp xiDelta.toLinearMap := fun {i a} ha ↦ by
    have haG : (a : G) ∈ 𝒢 i := ha
    refine linearMap_ext_of_mem (subGrading 𝒢 I) fun k α hα ↦ LinearMap.ext fun y ↦ ?_
    have hαG : (α : G) ∈ 𝒢 k := hα
    have hα_ay : B (α : G) (bracket 𝒢 (a : G) (y : G)) =
        xiDelta α (indBrA 𝒢 hAI_disj hAI_H_compl a y) := by
      rw [bracket_aa_decomp hAI_disj hAI_H_compl a y, map_add, map_add,
        (mem_orthogonal_sup_AI_of_mem_H hH_orth (indLam 𝒢 hAI_disj hAI_H_compl a y))
          (α : G) (Submodule.mem_sup_right α.2),
        @hI_iso _ (indMu 𝒢 hAI_disj hAI_H_compl a y).2 _ α.2, add_zero, add_zero, hxi]
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hxi, indSigma_apply,
      hB.invariant.bracket_right_neg haG hαG (y : G), hα_ay, LinearMap.comp_apply,
      LinearEquiv.coe_coe, coadjointRepDelta_apply_of_shifted_mem (subGrading 𝒢 A) ha
        ((hxiDelta_even.map_mem_iff k α).mpr hα) y]; rfl
  refine LinearMap.ext fun α ↦ ?_
  have h0 := LinearMap.congr_fun (hhom (proj_mem (subGrading 𝒢 A) 0 x)) α
  have h1 := LinearMap.congr_fun (hhom (proj_mem (subGrading 𝒢 A) 1 x)) α
  rw [← proj_zero_add_proj_one (subGrading 𝒢 A) x]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, map_add, LinearMap.add_apply] at h0 h1 ⊢
  rw [h0, h1]

/-- **Claim 3.3, Part II (`sigma es representacion`)**: `σ : ↥A →ₗ[F] ↥I →ₗ[F] ↥I` is a Lie
superalgebra representation of `(↥A, indBrA)` on `(↥I, subGrading 𝒢 I)`. -/
theorem indSigma_bracket (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (hI_iso : I ≤ B.orthogonal I) (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b)
    {i j : ZMod 2} {x y : ↥A} (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) :
    indSigma 𝒢 hI (indBrA 𝒢 hAI_disj hAI_H_compl x y) =
      supercommutator i j (indSigma 𝒢 hI x) (indSigma 𝒢 hI y) := by
  let _ := decompositionSubGrading 𝒢 hA_gr
  let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  have hc (a : ↥A) (β : ↥I) :
      xiDelta (indSigma 𝒢 hI a β) = coadjointRepDelta (subGrading 𝒢 A) δ a (xiDelta β) :=
    LinearMap.congr_fun (xiDelta_comp_indSigma hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth
      hI_orth hI_iso xiDelta hxiDelta_even hxi a) β
  refine LinearMap.ext fun α ↦ xiDelta.injective ?_
  rw [hc]
  change (coadjointRepDelta (subGrading 𝒢 A) δ (bracket (subGrading 𝒢 A) x y)) (xiDelta α) = _
  rw [coadjointRepDelta_bracket (subGrading 𝒢 A) δ hx hy]
  simp only [supercommutator_linearMap_apply, map_sub, map_units_smul, hc]

/-! #### Claim 3.4 (`condicion ciclica para mu`) -/

theorem indOmegaDelta_mem (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hI_gr : IsGradedSubmodule 𝒢 I) (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta)
    {i j : ZMod 2} {x y : ↥A} (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) :
    indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta x y ∈
      dualGrading (parityShift δ (subGrading 𝒢 A)) (i + j) :=
  (hxiDelta_even.map_mem_iff (i + j) _).mpr
    (proj_bracket_mem _ (isHomogeneous_projI hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI_gr) hx hy)

theorem indOmegaDelta_skew (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A) {i j : ZMod 2} {x y : ↥A}
    (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) :
    indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta x y =
      -(koszulSign i j • indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta y x) := by
  change xiDelta (projI hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (y : G))) = _
  rw [proj_bracket_skew (projI hAI_disj hAI_H_compl) (show (x : G) ∈ 𝒢 i from hx)
    (show (y : G) ∈ 𝒢 j from hy), map_neg, map_units_smul]; rfl

/-- **Claim 3.4 (`condicion ciclica para mu`)**: `ω_δ = ξ_δ ∘ μ` satisfies the super-cyclic
identity `ω_δ(x, y)(z) = (-1)^{(|y|+|z|)|x|} ω_δ(y, z)(x)`. -/
theorem indOmegaDelta_superCyclic (hB : IsInvariantMetric 𝒢 δ B)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hI_gr : IsGradedSubmodule 𝒢 I)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hA_iso : A ≤ B.orthogonal A)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A) (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b)
    {i j k : ZMod 2} {x y z : ↥A}
    (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) (hz : z ∈ subGrading 𝒢 A k) :
    indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta x y z =
      koszulSign (j + k) i • indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta y z x := by
  have hxG : (x : G) ∈ 𝒢 i := hx; have hyG : (y : G) ∈ 𝒢 j := hy; have hzG : (z : G) ∈ 𝒢 k := hz
  have eval_eq (a b c : ↥A) : indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta a b c =
      B (bracket 𝒢 (a : G) (b : G)) (c : G) := by
    rw [indOmegaDelta_apply, hxi, bracket_aa_decomp hAI_disj hAI_H_compl a b, map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply,
      hA_iso c.2 _ (indBrA 𝒢 hAI_disj hAI_H_compl a b).2,
      bilin_h_sup_AI_eq_zero hB hA_gr hH_orth hI_gr _ (Submodule.mem_sup_left c.2),
      zero_add, zero_add]
  rw [eval_eq x y z, eval_eq y z x,
    hB.invariant.bracket_swap_superSymm hB.superSymm hxG hyG hzG, koszulSign_comm]

/-! #### Claim 3.5 (`tau-lambda`) and equation `deh3` -/

/-- **Claim 3.5 (`tau-lambda`)**: `ξ_δ(τ(x)(u)) = χ_δ(x, u)` for all `x : ↥A` and `u : ↥H`, i.e.,
`ξ_δ(τ(x)(u))(y) = -(-1)^{|y||u|} B_H(λ(x, y), u)`. -/
theorem xiDelta_comp_indTau (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b) (x : ↥A) (u : ↥H) :
    let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
    xiDelta (indTau 𝒢 hAI_disj hAI_H_compl x u) =
      chiDelta (subGrading 𝒢 A) (subGrading 𝒢 H) (B.restrict H)
        (indLam 𝒢 hAI_disj hAI_H_compl) x u := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  set lam := indLam 𝒢 hAI_disj hAI_H_compl
  have hhom {i j : ZMod 2} {a : ↥A} {w : ↥H}
      (ha : a ∈ subGrading 𝒢 A i) (hw : w ∈ subGrading 𝒢 H j) :
      xiDelta (indTau 𝒢 hAI_disj hAI_H_compl a w) =
        chiDelta (subGrading 𝒢 A) (subGrading 𝒢 H) (B.restrict H) lam a w := by
    have haG : (a : G) ∈ 𝒢 i := ha; have hwG : (w : G) ∈ 𝒢 j := hw
    refine linearMap_ext_of_mem (subGrading 𝒢 A) fun k y hy ↦ ?_
    have haw_y : B (indTau 𝒢 hAI_disj hAI_H_compl a w : G) (y : G) =
        B (bracket 𝒢 (a : G) (w : G)) (y : G) := by
      rw [bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth a w, map_add,
        LinearMap.add_apply, bilin_h_sup_AI_eq_zero hB hA_gr hH_orth hI.isGradedSubmodule _
          (Submodule.mem_sup_left y.2), zero_add]
    have hw_ay : B (w : G) (bracket 𝒢 (a : G) (y : G)) = B (w : G) (lam a y : G) := by
      rw [bracket_aa_decomp hAI_disj hAI_H_compl a y, map_add, map_add,
        bilin_h_sup_AI_eq_zero hB hA_gr hH_orth hI.isGradedSubmodule w
          (Submodule.mem_sup_left (indBrA 𝒢 hAI_disj hAI_H_compl a y).2),
        bilin_h_sup_AI_eq_zero hB hA_gr hH_orth hI.isGradedSubmodule w
          (Submodule.mem_sup_right (indMu 𝒢 hAI_disj hAI_H_compl a y).2), zero_add, add_zero]
    have hlamG : (lam a y : G) ∈ 𝒢 (i + k) :=
      indLam_mem hAI_disj hAI_H_compl hA_gr hH_gr hI.isGradedSubmodule ha hy
    rw [hxi, haw_y, hB.invariant.bracket_right_neg haG hwG (y : G), hw_ay,
      hB.superSymm.swap hwG hlamG, smul_smul, koszulSign_tau_lam i j k,
      chiDelta_apply_of_mem (subGrading 𝒢 A) (subGrading 𝒢 H) a hw hy]; rfl
  rw [← proj_zero_add_proj_one (subGrading 𝒢 A) x, ← proj_zero_add_proj_one (subGrading 𝒢 H) u]
  simp only [map_add, LinearMap.add_apply,
    hhom (proj_mem (subGrading 𝒢 A) _ x) (proj_mem (subGrading 𝒢 H) _ u)]

/-- **Equation `deh3` (line 927)**: applying `ξ_δ` to equation `18` yields the `3`-cocycle
identity for `(indRho, indLam, indOmegaDelta)`. -/
theorem ind_deh3 (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (hI_iso : I ≤ B.orthogonal I) (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b)
    {i j k : ZMod 2} {x y z : ↥A}
    (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) (hz : z ∈ subGrading 𝒢 A k) :
    let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
    let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    let term := fun a b c : ↥A ↦
      coadjointRepDelta (subGrading 𝒢 A) δ a (indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta b c) +
        indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta a (indBrA 𝒢 hAI_disj hAI_H_compl b c) +
        chiDelta (subGrading 𝒢 A) (subGrading 𝒢 H) (B.restrict H)
          (indLam 𝒢 hAI_disj hAI_H_compl) a (indLam 𝒢 hAI_disj hAI_H_compl b c)
    koszulSign k i • term x y z + koszulSign i j • term y z x +
      koszulSign j k • term z x y = 0 := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  have h18 := congrArg xiDelta.toLinearMap
    (ind_eq18 hB hI hAI_disj hAI_H_compl hH_orth hI_orth hx hy hz)
  have hsig (a : ↥A) (α : ↥I) : xiDelta.toLinearMap (indSigma 𝒢 hI a α) =
      coadjointRepDelta (subGrading 𝒢 A) δ a (xiDelta.toLinearMap α) :=
    LinearMap.congr_fun (xiDelta_comp_indSigma hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth
      hI_orth hI_iso xiDelta hxiDelta_even hxi a) α
  simp only [map_zero, map_add, map_units_smul, hsig,
    xiDelta_comp_indTau hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth xiDelta hxi,
    indOmegaDelta_apply, LinearEquiv.coe_coe] at h18 ⊢
  rw [← h18]; abel

/-! #### Claim 3.6 (`h es cuadratica`) -/

private lemma bilin_ih_eq_zero (hH_orth : H = B.orthogonal (A ⊔ I)) (α : ↥I) (u : ↥H) :
    B (α : G) (u : G) = 0 :=
  mem_orthogonal_sup_AI_of_mem_H hH_orth u (α : G) (Submodule.mem_sup_right α.2)

/-- **Claim 3.6, Part I (`h es cuadratica`)**: `(↥H, indBrH)` is a Lie superalgebra graded by
`subGrading 𝒢 H`. -/
@[instance_reducible, nolint defsWithUnderscore]
noncomputable def indLieSuperalgebraH (hB : IsInvariantMetric 𝒢 δ B)
    (hI : IsLieSuperIdeal 𝒢 I) (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I) :
    let _ := decompositionSubGrading 𝒢 hH_gr
    LieSuperalgebra F (subGrading 𝒢 H) :=
  let _ := decompositionSubGrading 𝒢 hH_gr
  { bracket := indBrH 𝒢 hAI_disj hAI_H_compl
    bracket_mem_grading := fun {_ _ _ _} hu hv ↦ proj_bracket_mem _
      (isHomogeneous_projH hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI.isGradedSubmodule) hu hv
    bracket_skew := fun {_ _ _ _} hu hv ↦ proj_bracket_skew (projH hAI_disj hAI_H_compl) hu hv
    bracket_jacobi := fun {i j u v} w hu hv ↦ by
      have hexp (a b c : ↥H) :
          projH hAI_disj hAI_H_compl (bracket 𝒢 (a : G) (bracket 𝒢 (b : G) (c : G))) =
            indBrH 𝒢 hAI_disj hAI_H_compl a (indBrH 𝒢 hAI_disj hAI_H_compl b c) := by
        rw [bracket_hh_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth b c, map_add,
          bracket_hi_eq_zero hB hI hH_orth a _, add_zero]; rfl
      have hjac := congrArg (projH hAI_disj hAI_H_compl)
        (bracket_jacobi (ℒ := 𝒢) (w : G) (show (u : G) ∈ 𝒢 i from hu) (show (v : G) ∈ 𝒢 j from hv))
      rwa [map_add, map_units_smul, hexp u v w, hexp v u w,
        bracket_hh_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth u v, map_add,
        LinearMap.add_apply, map_add, bracket_ih_eq_zero hB hI hH_orth _ w, map_zero,
        add_zero] at hjac }

/-- **Claim 3.6, Part II (`h es cuadratica`)**: `(↥H, [·, ·]_H, B_H)` is a quadratic Lie
superalgebra of degree `δ`. -/
theorem isInvariantMetric_restrict_H (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (hH_nd : (B.restrict H).Nondegenerate) :
    let _ := decompositionSubGrading 𝒢 hH_gr
    let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    IsInvariantMetric (subGrading 𝒢 H) δ (B.restrict H) := by
  let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  refine (isInvariantMetric_iff _).mpr ⟨hH_nd, (isInvariantForm_iff _).mpr fun u v w ↦ ?_,
    hB.superSymm.restrict, hB.homogeneous.restrict⟩
  change B (indBrH 𝒢 hAI_disj hAI_H_compl u v : G) (w : G) =
    B (u : G) (indBrH 𝒢 hAI_disj hAI_H_compl v w : G)
  have h1 : B (indBrH 𝒢 hAI_disj hAI_H_compl u v : G) (w : G) =
      B (bracket 𝒢 (u : G) (v : G)) (w : G) := by
    rw [bracket_hh_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth u v, map_add,
      LinearMap.add_apply, bilin_ih_eq_zero hH_orth _ w, add_zero]
  have h2 : B (u : G) (indBrH 𝒢 hAI_disj hAI_H_compl v w : G) =
      B (u : G) (bracket 𝒢 (v : G) (w : G)) := by
    rw [bracket_hh_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth v w, map_add,
      bilin_h_sup_AI_eq_zero hB hA_gr hH_orth hI.isGradedSubmodule u
        (Submodule.mem_sup_right (indGamma 𝒢 hAI_disj hAI_H_compl v w).2), add_zero]
  rw [h1, h2]
  exact (isInvariantForm_iff 𝒢).mp hB.invariant (u : G) (v : G) (w : G)

/-! #### Claim 3.7 (`rho es derivacion` and `Phi cociclo para teorema`) -/

private lemma projH_bracket_a_hu (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (x : ↥A) (b : ↥A) (u : ↥H) :
    projH hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (bracket 𝒢 (b : G) (u : G))) =
      indRho 𝒢 hAI_disj hAI_H_compl x (indRho 𝒢 hAI_disj hAI_H_compl b u) := by
  rw [bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth b u, map_add, map_add,
    bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth x _, map_add,
    projH_of_mem_H, projH_of_mem_I, add_zero,
    projH_of_mem_I hAI_disj hAI_H_compl
      ⟨_, hI.bracket_mem_right (x : G) (indTau 𝒢 hAI_disj hAI_H_compl b u).2⟩, add_zero]

/-- **Claim 3.7, Part I (`rho es derivacion`)**: for `x ∈ subGrading 𝒢 A i`, `ρ(x) : ↥H →ₗ[F] ↥H`
is a parity-`i` Lie superderivation of `(↥H, [·, ·]_H)`. -/
theorem isLieSuperderivation_indRho (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    {i : ZMod 2} {x : ↥A} (hx : x ∈ subGrading 𝒢 A i) :
    let _ := decompositionSubGrading 𝒢 hH_gr
    let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    IsLieSuperderivation (subGrading 𝒢 H) i (indRho 𝒢 hAI_disj hAI_H_compl x) := by
  let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  have hxG : (x : G) ∈ 𝒢 i := hx
  rw [isLieSuperderivation_iff]
  refine ⟨isHomogeneous_def.mpr fun j u hu ↦ ?_, fun j u hu v ↦ ?_⟩
  · rw [add_comm j i]; exact proj_bracket_mem _
      (isHomogeneous_projH hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI.isGradedSubmodule) hx hu
  · have huG : (u : G) ∈ 𝒢 j := hu
    have hjac := congrArg (projH hAI_disj hAI_H_compl) (bracket_jacobi (ℒ := 𝒢) (v : G) hxG huG)
    rw [map_add, map_units_smul,
      show projH hAI_disj hAI_H_compl (bracket 𝒢 (x : G) (bracket 𝒢 (u : G) (v : G))) =
        indRho 𝒢 hAI_disj hAI_H_compl x (indBrH 𝒢 hAI_disj hAI_H_compl u v) by
        rw [bracket_hh_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth u v, map_add, map_add,
          bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth x _, map_add,
          projH_of_mem_H, projH_of_mem_I, add_zero,
          projH_of_mem_I hAI_disj hAI_H_compl
            ⟨_, hI.bracket_mem_right (x : G) (indGamma 𝒢 hAI_disj hAI_H_compl u v).2⟩, add_zero],
      show projH hAI_disj hAI_H_compl (bracket 𝒢 (bracket 𝒢 (x : G) (u : G)) (v : G)) =
        indBrH 𝒢 hAI_disj hAI_H_compl (indRho 𝒢 hAI_disj hAI_H_compl x u) v by
        rw [bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth x u, map_add,
          LinearMap.add_apply, bracket_ih_eq_zero hB hI hH_orth _ v, add_zero]; rfl,
      show projH hAI_disj hAI_H_compl (bracket 𝒢 (u : G) (bracket 𝒢 (x : G) (v : G))) =
        indBrH 𝒢 hAI_disj hAI_H_compl u (indRho 𝒢 hAI_disj hAI_H_compl x v) by
        rw [bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth x v, map_add,
          bracket_hi_eq_zero hB hI hH_orth u _, add_zero]; rfl] at hjac
    exact hjac

/-- **Claim 3.7, Part II (`rho es derivacion`)**: for `x ∈ subGrading 𝒢 A i`, `ρ(x) : ↥H →ₗ[F] ↥H`
is `B_H`-super-skew-symmetric of parity `i`. -/
theorem isBilinSkewSuper_indRho (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    {i : ZMod 2} {x : ↥A} (hx : x ∈ subGrading 𝒢 A i) :
    IsBilinSkewSuper (subGrading 𝒢 H) (B.restrict H) i (indRho 𝒢 hAI_disj hAI_H_compl x) := by
  have hxG : (x : G) ∈ 𝒢 i := hx
  rw [isBilinSkewSuper_iff]
  refine ⟨isHomogeneous_def.mpr fun j u hu ↦ ?_, fun j u hu v ↦ ?_⟩
  · rw [add_comm j i]; exact proj_bracket_mem _
      (isHomogeneous_projH hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI.isGradedSubmodule) hx hu
  · have huG : (u : G) ∈ 𝒢 j := hu
    change B (indRho 𝒢 hAI_disj hAI_H_compl x u : G) (v : G) =
      -(koszulSign j i • B (u : G) (indRho 𝒢 hAI_disj hAI_H_compl x v : G))
    have h1 : B (indRho 𝒢 hAI_disj hAI_H_compl x u : G) (v : G) =
        B (bracket 𝒢 (x : G) (u : G)) (v : G) := by
      rw [bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth x u, map_add,
        LinearMap.add_apply, bilin_ih_eq_zero hH_orth _ v, add_zero]
    have h2 : B (u : G) (indRho 𝒢 hAI_disj hAI_H_compl x v : G) =
        B (u : G) (bracket 𝒢 (x : G) (v : G)) := by
      rw [bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth x v, map_add,
        bilin_h_sup_AI_eq_zero hB hA_gr hH_orth hI.isGradedSubmodule u
          (Submodule.mem_sup_right (indTau 𝒢 hAI_disj hAI_H_compl x v).2), add_zero]
    rw [h1, h2, hB.invariant.bracket_right_neg hxG huG (v : G), koszulSign_comm i j]

/-- **Equation `Phi cociclo para teorema` (L882–884)**: `ξ_δ(γ(u, v)) = Φ_δ(u, v)` for all
`u, v : ↥H`. -/
theorem xiDelta_comp_indGamma (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b) (u v : ↥H) :
    let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
    xiDelta (indGamma 𝒢 hAI_disj hAI_H_compl u v) =
      phiDelta (subGrading 𝒢 A) (subGrading 𝒢 H) (B.restrict H)
        (indRho 𝒢 hAI_disj hAI_H_compl) u v := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  set rho := indRho 𝒢 hAI_disj hAI_H_compl
  have hhom {j k : ZMod 2} {w₁ w₂ : ↥H}
      (hw₁ : w₁ ∈ subGrading 𝒢 H j) (hw₂ : w₂ ∈ subGrading 𝒢 H k) :
      xiDelta (indGamma 𝒢 hAI_disj hAI_H_compl w₁ w₂) =
        phiDelta (subGrading 𝒢 A) (subGrading 𝒢 H) (B.restrict H) rho w₁ w₂ := by
    have hw₁G : (w₁ : G) ∈ 𝒢 j := hw₁; have hw₂G : (w₂ : G) ∈ 𝒢 k := hw₂
    refine linearMap_ext_of_mem (subGrading 𝒢 A) fun i x hx ↦ ?_
    have hxG : (x : G) ∈ 𝒢 i := hx
    rw [hxi, ← show B (bracket 𝒢 (w₁ : G) (w₂ : G)) (x : G) =
          B (indGamma 𝒢 hAI_disj hAI_H_compl w₁ w₂ : G) (x : G) by
        rw [bracket_hh_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth w₁ w₂, map_add,
          LinearMap.add_apply, bilin_h_sup_AI_eq_zero hB hA_gr hH_orth hI.isGradedSubmodule _
            (Submodule.mem_sup_left x.2), zero_add],
      (isInvariantForm_iff 𝒢).mp hB.invariant (w₁ : G) (w₂ : G) (x : G),
      bracket_skew (ℒ := 𝒢) hw₂G hxG, map_neg, map_units_smul,
      phiDelta_apply_of_mem (subGrading 𝒢 A) (subGrading 𝒢 H) hx hw₁ hw₂]
    change -(koszulSign k i • B (w₁ : G) (bracket 𝒢 (x : G) (w₂ : G))) =
      koszulSign i (j + k) • B (rho x w₁ : G) (w₂ : G)
    rw [← show B (bracket 𝒢 (x : G) (w₁ : G)) (w₂ : G) = B (rho x w₁ : G) (w₂ : G) by
        rw [bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth x w₁, map_add,
          LinearMap.add_apply, bilin_ih_eq_zero hH_orth _ w₂, add_zero],
      hB.invariant.bracket_right_neg hxG hw₁G (w₂ : G), smul_neg, smul_smul,
      koszulSign_add_right]
    congr 2; rw [mul_right_comm, koszulSign_mul_self, one_mul, koszulSign_comm]
  rw [← proj_zero_add_proj_one (subGrading 𝒢 H) u, ← proj_zero_add_proj_one (subGrading 𝒢 H) v]
  simp only [map_add, LinearMap.add_apply,
    hhom (proj_mem (subGrading 𝒢 H) _ u) (proj_mem (subGrading 𝒢 H) _ v)]

/-! #### Claim 3.8 (`NN2`, equation `23d`) -/

/-- **Claim 3.8 (`NN2`, equation `23d`)**: `[ρ(x), ρ(y)] - ρ([x, y]_A) = ad_H(λ(x, y))` for
homogeneous `x ∈ subGrading 𝒢 A i` and `y ∈ subGrading 𝒢 A j`. -/
theorem supercommutator_indRho_sub (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    {i j : ZMod 2} {x y : ↥A}
    (hx : x ∈ subGrading 𝒢 A i) (hy : y ∈ subGrading 𝒢 A j) :
    let _ := decompositionSubGrading 𝒢 hH_gr
    let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    supercommutator i j (indRho 𝒢 hAI_disj hAI_H_compl x) (indRho 𝒢 hAI_disj hAI_H_compl y) -
        indRho 𝒢 hAI_disj hAI_H_compl (indBrA 𝒢 hAI_disj hAI_H_compl x y) =
      bracket (subGrading 𝒢 H) (indLam 𝒢 hAI_disj hAI_H_compl x y) := by
  let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  have hxG : (x : G) ∈ 𝒢 i := hx; have hyG : (y : G) ∈ 𝒢 j := hy
  refine LinearMap.ext fun u ↦ ?_
  have hjac := congrArg (projH hAI_disj hAI_H_compl) (bracket_bracket_left 𝒢 (u : G) hxG hyG)
  have hL : projH hAI_disj hAI_H_compl (bracket 𝒢 (bracket 𝒢 (x : G) (y : G)) (u : G)) =
      indRho 𝒢 hAI_disj hAI_H_compl (indBrA 𝒢 hAI_disj hAI_H_compl x y) u +
        indBrH 𝒢 hAI_disj hAI_H_compl (indLam 𝒢 hAI_disj hAI_H_compl x y) u := by
    rw [bracket_aa_decomp hAI_disj hAI_H_compl x y, map_add, map_add]
    simp only [LinearMap.add_apply,
      bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth _ u,
      bracket_hh_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth _ u,
      bracket_ih_eq_zero hB hI hH_orth _ u, add_zero, map_add, projH_of_mem_H, projH_of_mem_I]
  rw [map_sub, map_units_smul, hL,
    projH_bracket_a_hu hB hI hAI_disj hAI_H_compl hH_orth hI_orth x y u,
    projH_bracket_a_hu hB hI hAI_disj hAI_H_compl hH_orth hI_orth y x u] at hjac
  simp only [LinearMap.sub_apply, supercommutator_linearMap_apply]
  exact sub_eq_iff_eq_add.mpr (by rw [← hjac, add_comm]; rfl)

/-! #### Induced $\delta$-context and Corollary 3.9 (`corolario 1`) -/

/-- Claims 3.2–3.8 assembled: `(indRho, indLam, indOmegaDelta)` is a `δ`-context of generalized
double extension of `(↥H, [·, ·]_H, B_H)` by `(↥A, [·, ·]_A)`. -/
theorem isDoubleExtContext_induced (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (hA_iso : A ≤ B.orthogonal A) (hI_iso : I ≤ B.orthogonal I)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b) :
    let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
    let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    IsDoubleExtContext (subGrading 𝒢 A) (subGrading 𝒢 H) δ (B.restrict H)
      (indRho 𝒢 hAI_disj hAI_H_compl) (indLam 𝒢 hAI_disj hAI_H_compl)
      (indOmegaDelta 𝒢 hAI_disj hAI_H_compl xiDelta) := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  rw [isDoubleExtContext_def]
  exact ⟨fun _ _ hx ↦ ⟨isLieSuperderivation_indRho hB hI hAI_disj hAI_H_compl hA_gr hH_gr
      hH_orth hI_orth hx, isBilinSkewSuper_indRho hB hI hAI_disj hAI_H_compl hA_gr hH_gr
      hH_orth hI_orth hx⟩,
    fun _ _ _ _ hx hy ↦ indLam_mem hAI_disj hAI_H_compl hA_gr hH_gr hI.isGradedSubmodule hx hy,
    fun _ _ _ _ hx hy ↦ indLam_skew hAI_disj hAI_H_compl hx hy,
    fun _ _ _ _ hx hy ↦
      supercommutator_indRho_sub hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth hx hy,
    fun _ _ _ _ _ _ hx hy hz ↦ ind_deh2 hB hI hAI_disj hAI_H_compl hH_orth hI_orth hx hy hz,
    fun _ _ _ _ hx hy ↦ indOmegaDelta_mem hAI_disj hAI_H_compl hA_gr hH_gr hI.isGradedSubmodule
      xiDelta hxiDelta_even hx hy,
    fun _ _ _ _ hx hy ↦ indOmegaDelta_skew hAI_disj hAI_H_compl xiDelta hx hy,
    fun _ _ _ _ _ _ hx hy hz ↦ ind_deh3 hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
      hI_iso xiDelta hxiDelta_even hxi hx hy hz,
    fun _ _ _ _ _ _ hx hy hz ↦ indOmegaDelta_superCyclic hB hAI_disj hAI_H_compl hA_gr
      hI.isGradedSubmodule hH_orth hA_iso xiDelta hxi hx hy hz⟩

end InducedMaps

section DoubleExtIso

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
variable {A H I : Submodule F G}

/-- The canonical `F`-linear isomorphism `Ψ : G ≃ₗ[F] ↥A × (↥H × Module.Dual F ↥A)` sending
`x + u + α ↦ (x, (u, ξ_δ(α)))` (line 933 of `main.tex`). -/
@[nolint defsWithUnderscore]
noncomputable def doubleExtIso (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A) :
    G ≃ₗ[F] (↥A × (↥H × Module.Dual F ↥A)) :=
  (threeWayEquiv hAI_disj hAI_H_compl).symm.trans
    (LinearEquiv.prodCongr (LinearEquiv.refl F ↥A)
      (LinearEquiv.prodCongr (LinearEquiv.refl F ↥H) xiDelta))

@[simp] theorem doubleExtIso_threeWay (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A) (a : ↥A) (u : ↥H) (α : ↥I) :
    doubleExtIso hAI_disj hAI_H_compl xiDelta ((a : G) + (u : G) + (α : G)) =
      (a, (u, xiDelta α)) := by simp [doubleExtIso]

variable (𝒢 : ZMod 2 → Submodule F G) [DirectSum.Decomposition 𝒢] {δ : ZMod 2}

theorem isEvenLinearEquiv_doubleExtIso (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hI_gr : IsGradedSubmodule 𝒢 I) (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta) :
    let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
    IsEvenLinearEquiv 𝒢 (doubleExtGrading (subGrading 𝒢 A) (subGrading 𝒢 H) δ)
      (doubleExtIso hAI_disj hAI_H_compl xiDelta) := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := decompositionSubGrading 𝒢 hI_gr
  have hg := fun i g ↦
    ((isEvenLinearEquiv_threeWayEquiv hAI_disj hAI_H_compl 𝒢 hA_gr hH_gr hI_gr).symm.map_mem_iff
      i g)
  refine fun i g ↦ ?_
  have hgi := hg i g
  rw [mem_sumGrading_iff, mem_sumGrading_iff] at hgi
  rw [mem_doubleExtGrading_iff (𝒜 := subGrading 𝒢 A) (ℋ := subGrading 𝒢 H) (δ := δ) (i := i)]
  change projA hAI_disj hAI_H_compl g ∈ subGrading 𝒢 A i ∧
      projH hAI_disj hAI_H_compl g ∈ subGrading 𝒢 H i ∧
      xiDelta (projI hAI_disj hAI_H_compl g) ∈ dualGrading (parityShift δ (subGrading 𝒢 A)) i ↔
    g ∈ 𝒢 i
  rwa [hxiDelta_even.map_mem_iff]

variable {𝒢}

theorem doubleExtIso_bilinForm [LieSuperalgebra F 𝒢] {B : LinearMap.BilinForm F G}
    (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I))
    (hA_iso : A ≤ B.orthogonal A) (hI_iso : I ≤ B.orthogonal I)
    (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b) (g₁ g₂ : G) :
    let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
    doubleExtBilinForm (subGrading 𝒢 A) (subGrading 𝒢 H) δ (B.restrict H)
      (doubleExtIso hAI_disj hAI_H_compl xiDelta g₁)
      (doubleExtIso hAI_disj hAI_H_compl xiDelta g₂) = B g₁ g₂ := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := decompositionSubGrading 𝒢 hI.isGradedSubmodule
  have hhom : ∀ {i l : ZMod 2} {x : ↥A} {u₁ : ↥H} {α₁ : ↥I} {a₂ : ↥A} {u₂ : ↥H} {β : ↥I},
      x ∈ subGrading 𝒢 A i → β ∈ subGrading 𝒢 I l →
      doubleExtBilinForm (subGrading 𝒢 A) (subGrading 𝒢 H) δ (B.restrict H)
        (x, (u₁, xiDelta α₁)) (a₂, (u₂, xiDelta β)) =
        B ((x : G) + (u₁ : G) + (α₁ : G)) ((a₂ : G) + (u₂ : G) + (β : G)) :=
    fun {i l x u₁ α₁ a₂ u₂ β} hx hβ ↦ by
      have hβD := (hxiDelta_even.map_mem_iff l β).mpr hβ
      rw [metric_threeWay_decomp 𝒢 hB hA_gr hI.isGradedSubmodule hA_iso hI_iso hH_orth xiDelta hxi
        x.2 hx u₁.2 α₁.2 a₂.2 u₂.2 β.2 hβ, doubleExtBilinForm_apply]
      have hterm : xiDelta β (proj (subGrading 𝒢 A) 0 x) +
          parityInvolution (dualGrading (parityShift δ (subGrading 𝒢 A)))
            (xiDelta β) (proj (subGrading 𝒢 A) 1 x) = koszulSign i l • xiDelta β x := by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [proj_of_mem_same (subGrading 𝒢 A) hx, proj_of_mem_ne (subGrading 𝒢 A) hx (by decide),
            map_zero, add_zero, koszulSign_zero_left, one_smul]
        · rw [proj_of_mem_ne (subGrading 𝒢 A) hx (by decide), proj_of_mem_same (subGrading 𝒢 A) hx,
            map_zero, zero_add]
          rcases eq_zero_or_eq_one l with rfl | rfl
          · rw [parityInvolution_of_mem_zero _ hβD, koszulSign_zero_right, one_smul]
          · rw [parityInvolution_of_mem_one _ hβD, LinearMap.neg_apply, koszulSign_one_one,
              Units.neg_smul, one_smul]
      rw [hterm]; rfl
  have hleft : ∀ {l : ZMod 2} (a₁' : ↥A) (u₁' : ↥H) (α₁' : ↥I) (a₂' : ↥A) (u₂' : ↥H) {β : ↥I},
      β ∈ subGrading 𝒢 I l →
      doubleExtBilinForm (subGrading 𝒢 A) (subGrading 𝒢 H) δ (B.restrict H)
        (a₁', (u₁', xiDelta α₁')) (a₂', (u₂', xiDelta β)) =
        B ((a₁' : G) + (u₁' : G) + (α₁' : G)) ((a₂' : G) + (u₂' : G) + (β : G)) :=
    fun {l a₁' u₁' α₁' a₂' u₂' β} hβ ↦ by
      rw [← proj_zero_add_proj_one (subGrading 𝒢 A) a₁']
      let x₀ := proj (subGrading 𝒢 A) 0 a₁'; let x₁ := proj (subGrading 𝒢 A) 1 a₁'
      have hL : ((x₀ + x₁ : ↥A), (u₁', xiDelta α₁')) = (x₀, (u₁', xiDelta α₁')) + (x₁, (0, 0)) := by
        ext <;> simp
      have hG : (((x₀ + x₁ : ↥A) : G) + (u₁' : G) + (α₁' : G)) =
          ((x₀ : G) + (u₁' : G) + (α₁' : G)) + ((x₁ : G) + ((0 : ↥H) : G) + ((0 : ↥I) : G)) := by
        simp only [Submodule.coe_add, Submodule.coe_zero, add_zero]; abel
      have h0 := hhom (proj_mem (subGrading 𝒢 A) 0 a₁') hβ
        (u₁ := u₁') (α₁ := α₁') (a₂ := a₂') (u₂ := u₂')
      have h1 := hhom (proj_mem (subGrading 𝒢 A) 1 a₁') hβ
        (u₁ := 0) (α₁ := 0) (a₂ := a₂') (u₂ := u₂')
      simp only [map_zero] at h1
      conv_lhs => rw [hL, map_add, LinearMap.add_apply, h0, h1]
      rw [hG]
      exact (B.add_left _ _ _).symm
  rcases (threeWayEquiv hAI_disj hAI_H_compl).surjective g₁ with ⟨⟨a₁, u₁, α₁⟩, rfl⟩
  rcases (threeWayEquiv hAI_disj hAI_H_compl).surjective g₂ with ⟨⟨a₂, u₂, α₂⟩, rfl⟩
  rw [threeWayEquiv_apply, threeWayEquiv_apply, doubleExtIso_threeWay, doubleExtIso_threeWay,
    ← proj_zero_add_proj_one (subGrading 𝒢 I) α₂]
  let β₀ := proj (subGrading 𝒢 I) 0 α₂; let β₁ := proj (subGrading 𝒢 I) 1 α₂
  have hR : (a₂, (u₂, xiDelta (β₀ + β₁))) = (a₂, (u₂, xiDelta β₀)) + (0, (0, xiDelta β₁)) := by
    ext <;> simp
  have hG : ((a₂ : G) + (u₂ : G) + ((β₀ + β₁ : ↥I) : G)) =
      ((a₂ : G) + (u₂ : G) + (β₀ : G)) + (((0 : ↥A) : G) + ((0 : ↥H) : G) + (β₁ : G)) := by
    simp only [Submodule.coe_add, Submodule.coe_zero, zero_add]; abel
  have h0 := hleft a₁ u₁ α₁ a₂ u₂ (proj_mem (subGrading 𝒢 I) 0 α₂)
  have h1 := hleft a₁ u₁ α₁ 0 0 (proj_mem (subGrading 𝒢 I) 1 α₂)
  dsimp only
  conv_lhs => rw [hR, map_add, h0, h1]
  rw [hG]
  exact (map_add (B _) _ _).symm

private lemma doubleExtBracket_zero_fst {A' H' : Type*} [AddCommGroup A'] [Module F A']
    [AddCommGroup H'] [Module F H'] {𝒜 : ZMod 2 → Submodule F A'} {ℋ : ZMod 2 → Submodule F H'}
    [DirectSum.Decomposition 𝒜] [DirectSum.Decomposition ℋ]
    [LieSuperalgebra F 𝒜] [LieSuperalgebra F ℋ] {δ : ZMod 2}
    {B_H : LinearMap.BilinForm F H'} {rho : A' →ₗ[F] H' →ₗ[F] H'} {lam : A' →ₗ[F] A' →ₗ[F] H'}
    {omegaDelta : A' →ₗ[F] A' →ₗ[F] Module.Dual F A'}
    (hctx : IsDoubleExtContext 𝒜 ℋ δ B_H rho lam omegaDelta) (hBH : IsInvariantMetric ℋ δ B_H)
    (u₁ u₂ : H') (f₁ f₂ : Module.Dual F A') :
    let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
    bracket (doubleExtGrading 𝒜 ℋ δ) (0, (u₁, f₁)) (0, (u₂, f₂)) =
      (0, (bracket ℋ u₁ u₂, phiDelta 𝒜 ℋ B_H rho u₁ u₂)) := by
  let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
  let 𝒟 := doubleExtGrading 𝒜 ℋ δ
  let 𝒟_dual := dualGrading (parityShift δ 𝒜)
  have hdual_h_hom {p q : ZMod 2} {α : Module.Dual F A'} {u : H'}
      (hα : α ∈ 𝒟_dual p) (hu : u ∈ ℋ q) :
      bracket 𝒟 (0, (0, α)) (0, (u, 0)) = 0 := by
    rw [bracket_skew (ℒ := 𝒟)
      ((mem_doubleExtGrading_iff (𝒜 := 𝒜) (ℋ := ℋ) (δ := δ) (i := p)).mpr
        ⟨zero_mem _, zero_mem _, hα⟩)
      ((mem_doubleExtGrading_iff (𝒜 := 𝒜) (ℋ := ℋ) (δ := δ) (i := q)).mpr
        ⟨zero_mem _, hu, zero_mem _⟩)]
    change -(koszulSign p q •
      (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        (0, (u, 0)) (0, (0, α))) = 0
    rw [doubleExtBracket_hdual, smul_zero, neg_zero]
  have hdual_h (α : Module.Dual F A') (u : H') : bracket 𝒟 (0, (0, α)) (0, (u, 0)) = 0 := by
    rw [← proj_zero_add_proj_one 𝒟_dual α, ← proj_zero_add_proj_one ℋ u,
      show ((0 : A'), ((0 : H'), proj 𝒟_dual 0 α + proj 𝒟_dual 1 α)) =
        (0, (0, proj 𝒟_dual 0 α)) + (0, (0, proj 𝒟_dual 1 α)) by ext <;> simp,
      show ((0 : A'), (proj ℋ 0 u + proj ℋ 1 u, (0 : Module.Dual F A'))) =
        (0, (proj ℋ 0 u, 0)) + (0, (proj ℋ 1 u, 0)) by ext <;> simp]
    simp only [map_add, LinearMap.add_apply,
      hdual_h_hom (proj_mem 𝒟_dual _ α) (proj_mem ℋ _ u), add_zero]
  dsimp only
  rw [show ((0 : A'), (u₁, f₁)) = (0, (u₁, 0)) + (0, (0, f₁)) by ext <;> simp,
    show ((0 : A'), (u₂, f₂)) = (0, (u₂, 0)) + (0, (0, f₂)) by ext <;> simp]
  simp only [map_add, LinearMap.add_apply]
  rw [doubleExtBracket_hh, doubleExtBracket_hdual, hdual_h, doubleExtBracket_dualdual,
    add_zero, add_zero, add_zero]

variable [LieSuperalgebra F 𝒢]

theorem doubleExtIso_bracket {B : LinearMap.BilinForm F G}
    (hB : IsInvariantMetric 𝒢 δ B) (hI : IsLieSuperIdeal 𝒢 I)
    (hAI_disj : Disjoint A I) (hAI_H_compl : IsCompl (A ⊔ I) H)
    (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H)
    (hH_orth : H = B.orthogonal (A ⊔ I)) (hI_orth : B.orthogonal I = H ⊔ I)
    (hA_iso : A ≤ B.orthogonal A) (hI_iso : I ≤ B.orthogonal I)
    (hH_nd : (B.restrict H).Nondegenerate) (xiDelta : ↥I ≃ₗ[F] Module.Dual F ↥A)
    (hxiDelta_even :
      IsEvenLinearEquiv (subGrading 𝒢 I) (dualGrading (parityShift δ (subGrading 𝒢 A))) xiDelta)
    (hxi : ∀ (a : ↥I) (b : ↥A), xiDelta a b = B a b) (g₁ g₂ : G) :
    let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
    let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    let hctx := isDoubleExtContext_induced hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
      hA_iso hI_iso xiDelta hxiDelta_even hxi
    let hBH := isInvariantMetric_restrict_H hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
      hH_nd
    let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
    doubleExtIso hAI_disj hAI_H_compl xiDelta (bracket 𝒢 g₁ g₂) =
      bracket (doubleExtGrading (subGrading 𝒢 A) (subGrading 𝒢 H) δ)
        (doubleExtIso hAI_disj hAI_H_compl xiDelta g₁)
        (doubleExtIso hAI_disj hAI_H_compl xiDelta g₂) := by
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := decompositionSubGrading 𝒢 hI.isGradedSubmodule
  let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  let hctx := isDoubleExtContext_induced hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    hA_iso hI_iso xiDelta hxiDelta_even hxi
  let hBH := isInvariantMetric_restrict_H hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
    hH_nd
  let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
  let Ψ := doubleExtIso hAI_disj hAI_H_compl xiDelta
  let 𝒟 := doubleExtGrading (subGrading 𝒢 A) (subGrading 𝒢 H) δ
  have hI_ab := isAbelianSubalgebra_of_le_orthogonal hB hI hI_iso
  have haa (a₁ a₂ : ↥A) :
      Ψ (bracket 𝒢 (a₁ : G) (a₂ : G)) = bracket 𝒟 (a₁, (0, 0)) (a₂, (0, 0)) := by
    rw [bracket_aa_decomp hAI_disj hAI_H_compl a₁ a₂, doubleExtIso_threeWay]
    exact (doubleExtBracket_aa hctx hBH.invariant hBH.superSymm hBH.homogeneous a₁ a₂).symm
  have hau (a₁ : ↥A) (u₂ : ↥H) :
      Ψ (bracket 𝒢 (a₁ : G) (u₂ : G)) = bracket 𝒟 (a₁, (0, 0)) (0, (u₂, 0)) := by
    rw [← zero_add (bracket 𝒢 (a₁ : G) (u₂ : G)), ← Submodule.coe_zero (R := F) (p := A),
      bracket_ah_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth a₁ u₂, ← add_assoc,
      doubleExtIso_threeWay,
      xiDelta_comp_indTau hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth xiDelta hxi]
    exact (doubleExtBracket_ah hctx hBH.invariant hBH.superSymm hBH.homogeneous a₁ u₂).symm
  have haα (a₁ : ↥A) (α₂ : ↥I) :
      Ψ (bracket 𝒢 (a₁ : G) (α₂ : G)) = bracket 𝒟 (a₁, (0, 0)) (0, (0, xiDelta α₂)) := by
    have hsig := LinearMap.congr_fun (xiDelta_comp_indSigma hB hI hAI_disj hAI_H_compl hA_gr hH_gr
      hH_orth hI_orth hI_iso xiDelta hxiDelta_even hxi a₁) α₂
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at hsig
    rw [show bracket 𝒢 (a₁ : G) (α₂ : G) =
        ((0 : ↥A) : G) + ((0 : ↥H) : G) + (indSigma 𝒢 hI a₁ α₂ : G) by simp [indSigma_apply],
      doubleExtIso_threeWay, hsig]
    exact (doubleExtBracket_adual hctx hBH.invariant hBH.superSymm hBH.homogeneous a₁ _).symm
  have huu (u₁ u₂ : ↥H) :
      Ψ (bracket 𝒢 (u₁ : G) (u₂ : G)) = bracket 𝒟 (0, (u₁, 0)) (0, (u₂, 0)) := by
    rw [← zero_add (bracket 𝒢 (u₁ : G) (u₂ : G)), ← Submodule.coe_zero (R := F) (p := A),
      bracket_hh_decomp hB hI hAI_disj hAI_H_compl hH_orth hI_orth u₁ u₂, ← add_assoc,
      doubleExtIso_threeWay,
      xiDelta_comp_indGamma hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth xiDelta hxi]
    exact (doubleExtBracket_hh hctx hBH.invariant hBH.superSymm hBH.homogeneous u₁ u₂).symm
  have hzero_br (g₁' g₂' : G) (u₁' u₂' : ↥H) (f₁' f₂' : Module.Dual F ↥A)
      (hbr : bracket 𝒢 g₁' g₂' = 0) (hbrH : bracket (subGrading 𝒢 H) u₁' u₂' = 0)
      (hphi : phiDelta (subGrading 𝒢 A) (subGrading 𝒢 H) (B.restrict H)
        (indRho 𝒢 hAI_disj hAI_H_compl) u₁' u₂' = 0) :
      Ψ (bracket 𝒢 g₁' g₂') = bracket 𝒟 (0, (u₁', f₁')) (0, (u₂', f₂')) := by
    rw [hbr, map_zero]
    change (0 : ↥A × (↥H × Module.Dual F ↥A)) =
      (doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous).bracket
        (0, (u₁', f₁')) (0, (u₂', f₂'))
    rw [doubleExtBracket_zero_fst hctx hBH, hbrH, hphi]; rfl
  have hskew_bilin {S : Submodule F G} (hS_gr : IsGradedSubmodule 𝒢 S)
      (emb : ↥S →ₗ[F] ↥A × (↥H × Module.Dual F ↥A))
      (hemb_gr : ∀ {p : ZMod 2} {s : ↥S}, s ∈ subGrading 𝒢 S p → emb s ∈ 𝒟 p)
      (hswap : ∀ (s : ↥S) (a : ↥A), Ψ (bracket 𝒢 (a : G) (s : G)) = bracket 𝒟 (a, (0, 0)) (emb s))
      (s₁ : ↥S) (a₂ : ↥A) : Ψ (bracket 𝒢 (s₁ : G) (a₂ : G)) = bracket 𝒟 (emb s₁) (a₂, (0, 0)) := by
    let _ := decompositionSubGrading 𝒢 hS_gr
    have hhom {p q : ZMod 2} {s : ↥S} {a : ↥A}
        (hs : s ∈ subGrading 𝒢 S p) (ha : a ∈ subGrading 𝒢 A q) :
        Ψ (bracket 𝒢 (s : G) (a : G)) = bracket 𝒟 (emb s) (a, (0, 0)) := by
      rw [bracket_skew (ℒ := 𝒢) (show (s : G) ∈ 𝒢 p from hs) (show (a : G) ∈ 𝒢 q from ha),
        map_neg, map_units_smul, hswap s a, bracket_skew (ℒ := 𝒟) (hemb_gr hs)
          ((mem_doubleExtGrading_iff (𝒜 := subGrading 𝒢 A) (ℋ := subGrading 𝒢 H)
            (δ := δ) (i := q)).mpr ⟨ha, zero_mem _, zero_mem _⟩)]
    rw [← proj_zero_add_proj_one (subGrading 𝒢 S) s₁, ← proj_zero_add_proj_one (subGrading 𝒢 A) a₂]
    simp only [Submodule.coe_add, map_add, LinearMap.add_apply,
      show ∀ x y : ↥A, ((x + y : ↥A), ((0 : ↥H), (0 : Module.Dual F ↥A))) =
        (x, (0, 0)) + (y, (0, 0)) from fun _ _ ↦ by ext <;> simp,
      hhom (proj_mem (subGrading 𝒢 S) _ s₁) (proj_mem (subGrading 𝒢 A) _ a₂)]
  have hua := hskew_bilin hH_gr
    ((LinearMap.inr F ↥A (↥H × Module.Dual F ↥A)).comp (LinearMap.inl F ↥H (Module.Dual F ↥A)))
    (fun {p u} hu ↦ (mem_doubleExtGrading_iff (𝒜 := subGrading 𝒢 A) (ℋ := subGrading 𝒢 H)
      (δ := δ) (i := p)).mpr ⟨zero_mem _, hu, zero_mem _⟩) (fun u a ↦ hau a u)
  have hαa := hskew_bilin hI.isGradedSubmodule
    ((LinearMap.inr F ↥A (↥H × Module.Dual F ↥A)).comp
      ((LinearMap.inr F ↥H (Module.Dual F ↥A)).comp xiDelta.toLinearMap))
    (fun {p α} hα ↦ (mem_doubleExtGrading_iff (𝒜 := subGrading 𝒢 A) (ℋ := subGrading 𝒢 H)
      (δ := δ) (i := p)).mpr ⟨zero_mem _, zero_mem _, (hxiDelta_even.map_mem_iff p α).mpr hα⟩)
    (fun α a ↦ haα a α)
  have huα (u₁ : ↥H) (α₂ : ↥I) := hzero_br _ _ u₁ 0 0 (xiDelta α₂)
    (bracket_hi_eq_zero hB hI hH_orth u₁ α₂) (map_zero _) (map_zero _)
  have hαu (α₁ : ↥I) (u₂ : ↥H) := hzero_br _ _ 0 u₂ (xiDelta α₁) 0
    (bracket_ih_eq_zero hB hI hH_orth α₁ u₂) (by simp) (by simp)
  have hαα (α₁ α₂ : ↥I) := hzero_br _ _ 0 0 (xiDelta α₁) (xiDelta α₂)
    (hI_ab (α₁ : G) α₁.2 (α₂ : G) α₂.2) (map_zero _) (map_zero _)
  rcases (threeWayEquiv hAI_disj hAI_H_compl).surjective g₁ with ⟨⟨a₁, u₁, α₁⟩, rfl⟩
  rcases (threeWayEquiv hAI_disj hAI_H_compl).surjective g₂ with ⟨⟨a₂, u₂, α₂⟩, rfl⟩
  rw [threeWayEquiv_apply, threeWayEquiv_apply, doubleExtIso_threeWay, doubleExtIso_threeWay,
    show (a₁, (u₁, xiDelta α₁)) = (a₁, (0, 0)) + (0, (u₁, 0)) + (0, (0, xiDelta α₁)) by
      ext <;> simp,
    show (a₂, (u₂, xiDelta α₂)) = (a₂, (0, 0)) + (0, (u₂, 0)) + (0, (0, xiDelta α₂)) by
      ext <;> simp]
  simp only [map_add, LinearMap.add_apply]
  rw [haa, hau, haα, hua, huu, huα, hαa, hαu, hαα]; rfl

end DoubleExtIso

section Corollary39

variable {F G : Type*} [Field F] [AddCommGroup G] [Module F G] [FiniteDimensional F G]
variable (𝒢 : ZMod 2 → Submodule F G) [DirectSum.Decomposition 𝒢] [LieSuperalgebra F 𝒢]

/-- **Corollary 3.9 (`corolario 1`)**: Over any field `F` satisfying `δ = 0 → (2 : F) ≠ 0`, every
finite-dimensional indecomposable non-simple quadratic Lie superalgebra `(G, 𝒢, B)` of degree `δ`
and dimension `> 1` is isometrically isomorphic via `Ψ(x + u + α) = (x, (u, ξ_δ(α)))` to a
generalized double extension of `(H, [·, ·]_H, B_H)` by `(A, [·, ·]_A)` with `A ≠ ⊥` and
`Module.finrank F H < Module.finrank F G`. -/
theorem corolario_1 {δ : ZMod 2} (hchar : δ = 0 → (2 : F) ≠ 0)
    {B : LinearMap.BilinForm F G} (hB : IsInvariantMetric 𝒢 δ B)
    (hind : IsIndecomposableQuadratic 𝒢 B) (hns : ¬ IsSimpleLieSuperalgebra 𝒢)
    (hdim : 1 < Module.finrank F G) :
    ∃ (A H : Submodule F G) (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H),
      A ≠ ⊥ ∧ Module.finrank F H < Module.finrank F G ∧
      let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
      ∃ (_instA : LieSuperalgebra F (subGrading 𝒢 A)) (_instH : LieSuperalgebra F (subGrading 𝒢 H))
        (rho : ↥A →ₗ[F] ↥H →ₗ[F] ↥H) (lam : ↥A →ₗ[F] ↥A →ₗ[F] ↥H)
        (omegaDelta : ↥A →ₗ[F] ↥A →ₗ[F] Module.Dual F ↥A)
        (hctx : IsDoubleExtContext (subGrading 𝒢 A) (subGrading 𝒢 H) δ (B.restrict H)
          rho lam omegaDelta)
        (hBH : IsInvariantMetric (subGrading 𝒢 H) δ (B.restrict H)),
        let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
        ∃ Ψ : G ≃ₗ[F] ↥A × (↥H × Module.Dual F ↥A),
          IsEvenLinearEquiv 𝒢 (doubleExtGrading (subGrading 𝒢 A) (subGrading 𝒢 H) δ) Ψ ∧
          (∀ g₁ g₂ : G, Ψ (bracket 𝒢 g₁ g₂) =
            bracket (doubleExtGrading (subGrading 𝒢 A) (subGrading 𝒢 H) δ) (Ψ g₁) (Ψ g₂)) ∧
          (∀ g₁ g₂ : G, doubleExtBilinForm (subGrading 𝒢 A) (subGrading 𝒢 H) δ (B.restrict H)
            (Ψ g₁) (Ψ g₂) = B g₁ g₂) := by
  obtain ⟨I, hI, hI_bot, _, _, hI_iso, _⟩ :=
    exists_minimal_isotropic_abelian_ideal 𝒢 hB hind hns hdim
  obtain ⟨A, H, hH_orth, hA_gr, hH_gr, hA_iso, hfinA, hAI_disj, hAI_H_compl, _, _, _, _,
      hI_orth, hH_nd, xiDelta, hxiDelta_even, hxi⟩ :=
    exists_threeWay_orthogonal_decomp 𝒢 hchar hB.nondegenerate hB.superSymm hB.homogeneous
      hI.isGradedSubmodule hI_iso
  obtain ⟨x₀, hx₀I, hx₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI_bot
  have : Nontrivial ↥I := ⟨⟨⟨x₀, hx₀I⟩, 0, by simp [hx₀_ne]⟩⟩
  have hI_pos : 0 < Module.finrank F I := Module.finrank_pos
  have hA_pos : 0 < Module.finrank F A := hfinA.symm ▸ hI_pos
  have hA_bot : A ≠ ⊥ := fun h ↦ by subst h; simp at hA_pos
  have hAI_pos := hI_pos.trans_le (Submodule.finrank_mono (le_sup_right : I ≤ A ⊔ I))
  have hsum := Submodule.finrank_add_eq_of_isCompl hAI_H_compl
  have hH_lt : Module.finrank F H < Module.finrank F G := by omega
  let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
  let _ := indLieSuperalgebraA hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  let _ := indLieSuperalgebraH hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
  exact ⟨A, H, hA_gr, hH_gr, hA_bot, hH_lt, _, _, _, _, _,
    isDoubleExtContext_induced hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth
      hA_iso hI_iso xiDelta hxiDelta_even hxi,
    isInvariantMetric_restrict_H hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth hH_nd,
    doubleExtIso hAI_disj hAI_H_compl xiDelta,
    isEvenLinearEquiv_doubleExtIso 𝒢 hAI_disj hAI_H_compl hA_gr hH_gr hI.isGradedSubmodule
      xiDelta hxiDelta_even,
    doubleExtIso_bracket hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hI_orth hA_iso hI_iso
      hH_nd xiDelta hxiDelta_even hxi,
    doubleExtIso_bilinForm hB hI hAI_disj hAI_H_compl hA_gr hH_gr hH_orth hA_iso hI_iso
      xiDelta hxiDelta_even hxi⟩

/-- Specialization of Corollary 3.9 (`corolario 1`) to characteristic zero (the standing field
assumption in Section 3 of `arXiv:2411.08830v1`). -/
theorem corolario_1_charZero [CharZero F] {δ : ZMod 2}
    {B : LinearMap.BilinForm F G} (hB : IsInvariantMetric 𝒢 δ B)
    (hind : IsIndecomposableQuadratic 𝒢 B) (hns : ¬ IsSimpleLieSuperalgebra 𝒢)
    (hdim : 1 < Module.finrank F G) :
    ∃ (A H : Submodule F G) (hA_gr : IsGradedSubmodule 𝒢 A) (hH_gr : IsGradedSubmodule 𝒢 H),
      A ≠ ⊥ ∧ Module.finrank F H < Module.finrank F G ∧
      let _ := decompositionSubGrading 𝒢 hA_gr; let _ := decompositionSubGrading 𝒢 hH_gr
      ∃ (_instA : LieSuperalgebra F (subGrading 𝒢 A)) (_instH : LieSuperalgebra F (subGrading 𝒢 H))
        (rho : ↥A →ₗ[F] ↥H →ₗ[F] ↥H) (lam : ↥A →ₗ[F] ↥A →ₗ[F] ↥H)
        (omegaDelta : ↥A →ₗ[F] ↥A →ₗ[F] Module.Dual F ↥A)
        (hctx : IsDoubleExtContext (subGrading 𝒢 A) (subGrading 𝒢 H) δ (B.restrict H)
          rho lam omegaDelta)
        (hBH : IsInvariantMetric (subGrading 𝒢 H) δ (B.restrict H)),
        let _ := doubleExtLieSuperalgebra hctx hBH.invariant hBH.superSymm hBH.homogeneous
        ∃ Ψ : G ≃ₗ[F] ↥A × (↥H × Module.Dual F ↥A),
          IsEvenLinearEquiv 𝒢 (doubleExtGrading (subGrading 𝒢 A) (subGrading 𝒢 H) δ) Ψ ∧
          (∀ g₁ g₂ : G, Ψ (bracket 𝒢 g₁ g₂) =
            bracket (doubleExtGrading (subGrading 𝒢 A) (subGrading 𝒢 H) δ) (Ψ g₁) (Ψ g₂)) ∧
          (∀ g₁ g₂ : G, doubleExtBilinForm (subGrading 𝒢 A) (subGrading 𝒢 H) δ (B.restrict H)
            (Ψ g₁) (Ψ g₂) = B g₁ g₂) :=
  corolario_1 𝒢 (fun _ ↦ by norm_num) hB hind hns hdim

end Corollary39

end Papers.arxiv_2411_08830
