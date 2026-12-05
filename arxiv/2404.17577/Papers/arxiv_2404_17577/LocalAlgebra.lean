module

public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import PaperLib.Analysis.OperatorSpace.CStarAlgebra
public import Mathlib.Analysis.CStarAlgebra.Hom
public import Mathlib.Data.Finset.Pi
public import TauCeti.Analysis.CStarAlgebra.CStarMatrix
public import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Local Spin Algebras, Canonical Inclusions, and Extended CB Maps (`arxiv-2404.17577`)

Section 2.1 quantum spin system operator-algebra infrastructure over a site index type `Γ` with
site-dependent finite-dimensional Hilbert spaces `ℂ^{S x}`:
- Finite-volume configuration spaces `Config S Λ` and local matrix C⋆-algebras `LocalAlg S Λ`
  (`A_Λ = ⊗_{x ∈ Λ} B(H_x)`).
- Configuration splitting `configEquiv`, single-region site updates `configUpdate`, and canonical
  unital `⋆`-inclusions `localInclusion h : LocalAlg S X →⋆ₐ[ℂ] LocalAlg S Λ` (complete linear
  isometries commuting on disjoint supports).
- Block-splitting equivalence `blockSplitEquiv`, automatic complete boundedness `toCB` on finite
  local algebras, tensor extensions `extendMap h Φ` (`Φ ⊗ id_{Λ \ X}`) with exact CB norm
  invariance `‖extendMap h Φ‖ = ‖Φ‖` (`(208)`), disjoint vanishing and commutation, and `CB_0(Y)`
  (`IsCBZero`) including commutators `commutatorCB`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder

namespace Papers.arxiv_2404_17577

/-! ### 1. Configurations, local observable algebras, and canonical inclusions -/

section LocalAlgebras

variable {Γ : Type*} [DecidableEq Γ] (S : Γ → Type*)

/-- Spin configurations on a finite region `Λ : Finset Γ` for site basis types `S x`. -/
abbrev Config (Λ : Finset Γ) : Type _ :=
  ∀ i : Λ, S i.1

/-- Configurations on the complement `Λ \ X`. -/
abbrev ConfigComp (X Λ : Finset Γ) : Type _ :=
  ∀ i : {i : Λ // i.1 ∉ X}, S i.1

/-- Local C⋆-algebra of observables `A_Λ = ⊗_{x ∈ Λ} B(H_x)` on a finite region `Λ`. -/
abbrev LocalAlg (Λ : Finset Γ) : Type _ :=
  CStarMatrix (Config S Λ) (Config S Λ) ℂ

omit [DecidableEq Γ] in
lemma finiteDimensional_localAlg [∀ x, Finite (S x)] (Λ : Finset Γ) :
    FiniteDimensional ℂ (LocalAlg S Λ) := by
  have : ∀ x, Fintype (S x) := fun x ↦ Fintype.ofFinite (S x)
  exact (CStarMatrix.ofMatrixₗ.symm : LocalAlg S Λ ≃ₗ[ℂ]
    Matrix (Config S Λ) (Config S Λ) ℂ).symm.finiteDimensional

variable {S}

/-- Splitting `Config S Λ ≃ Config S X × ConfigComp S X Λ` for `h : X ⊆ Λ`. -/
def configEquiv {X Λ : Finset Γ} (h : X ⊆ Λ) :
    Config S Λ ≃ Config S X × ConfigComp S X Λ where
  toFun σ := (Finset.restrict₂ h σ, fun i ↦ σ i.1)
  invFun p i := if hi : i.1 ∈ X then p.1 ⟨i.1, hi⟩ else p.2 ⟨i, hi⟩
  left_inv σ := by
    ext i
    dsimp only
    split_ifs with hi
    · rfl
    · rfl
  right_inv p := by
    ext i
    · simp [Finset.restrict₂, i.2]
    · simp [i.2]

@[simp]
lemma configEquiv_apply_fst {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ) :
    (configEquiv h σ).1 = Finset.restrict₂ h σ := (rfl)

@[simp]
lemma configEquiv_apply_snd {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ)
    (i : {i : Λ // i.1 ∉ X}) :
    (configEquiv h σ).2 i = σ i.1 := (rfl)

@[simp]
lemma configEquiv_symm_apply_of_mem {X Λ : Finset Γ} (h : X ⊆ Λ)
    (p : Config S X × ConfigComp S X Λ) {i : Λ} (hi : i.1 ∈ X) :
    (configEquiv h).symm p i = p.1 ⟨i.1, hi⟩ := by
  change (if hi' : i.1 ∈ X then p.1 ⟨i.1, hi'⟩ else p.2 ⟨i, hi'⟩) = p.1 ⟨i.1, hi⟩
  simp [hi]

@[simp]
lemma configEquiv_symm_apply_of_notMem {X Λ : Finset Γ} (h : X ⊆ Λ)
    (p : Config S X × ConfigComp S X Λ) {i : Λ} (hi : i.1 ∉ X) :
    (configEquiv h).symm p i = p.2 ⟨i, hi⟩ := by
  change (if hi' : i.1 ∈ X then p.1 ⟨i.1, hi'⟩ else p.2 ⟨i, hi'⟩) = p.2 ⟨i, hi⟩
  simp [hi]

/-- Replace the `X`-coordinates of `σ : Config S Λ` by `σ₀ : Config S X` while keeping `Λ \ X`
coordinates unchanged. -/
def configUpdate {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ) (σ₀ : Config S X) :
    Config S Λ :=
  (configEquiv h).symm (σ₀, (configEquiv h σ).2)

lemma configUpdate_def {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ) (σ₀ : Config S X) :
    configUpdate h σ σ₀ = (configEquiv h).symm (σ₀, (configEquiv h σ).2) := (rfl)

@[simp]
lemma configUpdate_apply_of_mem {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ)
    (σ₀ : Config S X) {i : Λ} (hi : i.1 ∈ X) :
    configUpdate h σ σ₀ i = σ₀ ⟨i.1, hi⟩ :=
  configEquiv_symm_apply_of_mem h _ hi

@[simp]
lemma configUpdate_apply_of_notMem {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ)
    (σ₀ : Config S X) {i : Λ} (hi : i.1 ∉ X) :
    configUpdate h σ σ₀ i = σ i :=
  configEquiv_symm_apply_of_notMem h _ hi

@[simp]
lemma configUpdate_restrict {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ)
    (σ₀ : Config S X) :
    Finset.restrict₂ h (configUpdate h σ σ₀) = σ₀ := by
  ext i
  exact configUpdate_apply_of_mem h σ σ₀ i.2

@[simp]
lemma configUpdate_snd {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ) (σ₀ : Config S X) :
    (configEquiv h (configUpdate h σ σ₀)).2 = (configEquiv h σ).2 := by
  ext i
  exact configUpdate_apply_of_notMem h σ σ₀ i.2

@[simp]
lemma configUpdate_self {X Λ : Finset Γ} (h : X ⊆ Λ) (σ : Config S Λ) :
    configUpdate h σ (Finset.restrict₂ h σ) = σ := by
  ext i
  by_cases hi : i.1 ∈ X
  · simp [hi, Finset.restrict₂]
  · simp [hi]

private lemma eq_configUpdate_of_snd_eq {X Λ : Finset Γ} (h : X ⊆ Λ) {σ ρ : Config S Λ}
    (hσρ : (configEquiv h σ).2 = (configEquiv h ρ).2) :
    configUpdate h σ (Finset.restrict₂ h ρ) = ρ :=
  (configEquiv h).injective <| Prod.ext (configUpdate_restrict h σ _)
    ((configUpdate_snd h σ _).trans hσρ)

lemma configUpdate_comm_of_disjoint {Z₁ Z₂ Λ : Finset Γ} (h₁ : Z₁ ⊆ Λ) (h₂ : Z₂ ⊆ Λ)
    (hdisj : Disjoint Z₁ Z₂) (σ : Config S Λ) (σ₁ : Config S Z₁) (σ₂ : Config S Z₂) :
    configUpdate h₁ (configUpdate h₂ σ σ₂) σ₁ =
      configUpdate h₂ (configUpdate h₁ σ σ₁) σ₂ := by
  ext i
  by_cases hi₁ : i.1 ∈ Z₁
  · have hi₂ : i.1 ∉ Z₂ := Finset.disjoint_left.mp hdisj hi₁
    simp [hi₁, hi₂]
  · by_cases hi₂ : i.1 ∈ Z₂
    · simp [hi₁, hi₂]
    · simp [hi₁, hi₂]

lemma restrict_configUpdate_of_disjoint {Z₁ Z₂ Λ : Finset Γ} (h₁ : Z₁ ⊆ Λ) (h₂ : Z₂ ⊆ Λ)
    (hdisj : Disjoint Z₁ Z₂) (σ : Config S Λ) (σ₂ : Config S Z₂) :
    Finset.restrict₂ h₁ (configUpdate h₂ σ σ₂) = Finset.restrict₂ h₁ σ := by
  ext i
  have hi₂ : i.1 ∉ Z₂ := Finset.disjoint_left.mp hdisj i.2
  simp [Finset.restrict₂, hi₂]

end LocalAlgebras

section Inclusion

variable {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
  [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

omit [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] in
lemma configEquiv_snd_eq_iff {X Λ : Finset Γ} (h : X ⊆ Λ) (σ τ : Config S Λ) :
    (configEquiv h σ).2 = (configEquiv h τ).2 ↔ ∀ i : Λ, i.1 ∉ X → σ i = τ i := by
  simp only [funext_iff, configEquiv_apply_snd, Subtype.forall]

/-- Canonical unital `⋆`-algebra inclusion `LocalAlg S X →⋆ₐ[ℂ] LocalAlg S Λ` for `X ⊆ Λ`,
acting as `x` on `X` and as the identity on `Λ \ X`. -/
def localInclusion {X Λ : Finset Γ} (h : X ⊆ Λ) :
    LocalAlg S X →⋆ₐ[ℂ] LocalAlg S Λ where
  toFun x := CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦
    if (configEquiv h σ).2 = (configEquiv h τ).2 then
      x (Finset.restrict₂ h σ) (Finset.restrict₂ h τ)
    else 0
  map_one' := by
    ext σ τ
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.one_apply]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · simp only [hστ, ↓reduceIte]
      split_ifs with hout heq
      · exfalso
        exact hστ ((configEquiv h).injective (Prod.ext heq hout))
      · rfl
      · rfl
  map_mul' x y := by
    ext σ τ
    simp only [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    by_cases hout : (configEquiv h σ).2 = (configEquiv h τ).2
    · rw [ite_eq_left hout]
      have hsum :
          (∑ ρ : Config S Λ,
            (if (configEquiv h σ).2 = (configEquiv h ρ).2 then
              x (Finset.restrict₂ h σ) (Finset.restrict₂ h ρ) else 0) *
            (if (configEquiv h ρ).2 = (configEquiv h τ).2 then
              y (Finset.restrict₂ h ρ) (Finset.restrict₂ h τ) else 0)) =
          ∑ ρ₀ : Config S X,
            x (Finset.restrict₂ h σ) ρ₀ * y ρ₀ (Finset.restrict₂ h τ) := by
        have hinj : Function.Injective (configUpdate h σ) := fun ρ₁ ρ₂ heq ↦ by
          simpa using congrArg (Finset.restrict₂ h) heq
        symm
        refine Fintype.sum_of_injective (configUpdate h σ) hinj _ _ (fun ρ hρ ↦ ?_) (fun ρ₀ ↦ ?_)
        · by_cases hσρ : (configEquiv h σ).2 = (configEquiv h ρ).2
          · exact absurd ⟨Finset.restrict₂ h ρ, eq_configUpdate_of_snd_eq h hσρ⟩ hρ
          · simp [hσρ]
        · have h1 : (configEquiv h σ).2 = (configEquiv h (configUpdate h σ ρ₀)).2 := by simp
          have h2 : (configEquiv h (configUpdate h σ ρ₀)).2 = (configEquiv h τ).2 := by
            simp [hout]
          simp [h1, h2]
      exact hsum.symm
    · rw [ite_eq_right hout]
      symm
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      by_cases hσρ : (configEquiv h σ).2 = (configEquiv h ρ).2
      · have hρτ : (configEquiv h ρ).2 ≠ (configEquiv h τ).2 := fun h' ↦ hout (hσρ.trans h')
        simp [hρτ]
      · simp [hσρ]
  map_zero' := by ext σ τ; simp
  map_add' x y := by
    ext σ τ
    simp only [CStarMatrix.add_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    split_ifs <;> simp
  commutes' c := by
    ext σ τ
    simp only [Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply, CStarMatrix.one_apply,
      CStarMatrix.ofMatrix_apply, Matrix.of_apply, smul_eq_mul]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · simp only [hστ, ↓reduceIte, mul_zero]
      split_ifs with hout heq
      · exfalso
        exact hστ ((configEquiv h).injective (Prod.ext heq hout))
      · simp
      · rfl
  map_star' x := by
    ext σ τ
    simp only [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
    by_cases hστ : (configEquiv h σ).2 = (configEquiv h τ).2
    · rw [ite_eq_left hστ, ite_eq_left hστ.symm]
    · have hτσ : (configEquiv h τ).2 ≠ (configEquiv h σ).2 := fun h' ↦ hστ h'.symm
      rw [ite_eq_right hστ, ite_eq_right hτσ, star_zero]

lemma localInclusion_apply {X Λ : Finset Γ} (h : X ⊆ Λ) (x : LocalAlg S X)
    (σ τ : Config S Λ) :
    localInclusion h x σ τ =
      if (configEquiv h σ).2 = (configEquiv h τ).2 then
        x (Finset.restrict₂ h σ) (Finset.restrict₂ h τ)
      else 0 := by
  simp [localInclusion, CStarMatrix.ofMatrix_apply, Matrix.of_apply]

@[simp]
lemma localInclusion_self {Λ : Finset Γ} :
    localInclusion (S := S) (subset_refl Λ) = StarAlgHom.id ℂ (LocalAlg S Λ) := by
  ext x σ τ
  have hout : (configEquiv (subset_refl Λ) σ).2 = (configEquiv (subset_refl Λ) τ).2 := by
    ext i; exact absurd i.1.2 i.2
  rw [localInclusion_apply, ite_eq_left hout]
  rfl

@[simp]
lemma localInclusion_trans {X Λ' Λ : Finset Γ} (h₁ : X ⊆ Λ') (h₂ : Λ' ⊆ Λ)
    (x : LocalAlg S X) :
    localInclusion h₂ (localInclusion h₁ x) = localInclusion (h₁.trans h₂) x := by
  ext σ τ
  have hagree : ((configEquiv h₂ σ).2 = (configEquiv h₂ τ).2 ∧
      (configEquiv h₁ (Finset.restrict₂ h₂ σ)).2 = (configEquiv h₁ (Finset.restrict₂ h₂ τ)).2) ↔
      (configEquiv (h₁.trans h₂) σ).2 = (configEquiv (h₁.trans h₂) τ).2 := by
    simp only [configEquiv_snd_eq_iff]
    refine ⟨fun ⟨h', h''⟩ i hi ↦ ?_, fun H ↦ ⟨fun i hi ↦ H i fun hX ↦ hi (h₁ hX),
      fun i hi ↦ H _ hi⟩⟩
    by_cases hi' : i.1 ∈ Λ'
    · exact h'' ⟨i.1, hi'⟩ hi
    · exact h' i hi'
  simp only [localInclusion_apply, ← ite_and]
  exact if_congr hagree rfl rfl

lemma localInclusion_injective [∀ x, Nonempty (S x)] {X Λ : Finset Γ} (h : X ⊆ Λ) :
    Function.Injective (localInclusion (S := S) h) := by
  intro x y hxy
  ext σ₀ τ₀
  let σ : Config S Λ := (configEquiv h).symm (σ₀, fun _ ↦ Classical.arbitrary _)
  let τ : Config S Λ := (configEquiv h).symm (τ₀, fun _ ↦ Classical.arbitrary _)
  have hout : (configEquiv h σ).2 = (configEquiv h τ).2 := by simp [σ, τ]
  have hσ : Finset.restrict₂ h σ = σ₀ := by
    ext i; simp [σ, Finset.restrict₂, i.2]
  have hτ : Finset.restrict₂ h τ = τ₀ := by
    ext i; simp [τ, Finset.restrict₂, i.2]
  have he := congrArg (fun M : LocalAlg S Λ ↦ M σ τ) hxy
  simpa only [localInclusion_apply, hout, ↓reduceIte, hσ, hτ] using he

@[simp]
lemma norm_localInclusion [∀ x, Nonempty (S x)] {X Λ : Finset Γ} (h : X ⊆ Λ)
    (x : LocalAlg S X) :
    ‖localInclusion h x‖ = ‖x‖ :=
  NonUnitalStarAlgHom.norm_map (localInclusion h).toNonUnitalStarAlgHom
    (localInclusion_injective h) x

lemma localInclusion_isCompleteLinearIsometry [∀ x, Nonempty (S x)] {X Λ : Finset Γ}
    (h : X ⊆ Λ) :
    ((localInclusion (S := S) h).toNonUnitalStarAlgHom.toContinuousLinearMap)
      |>.IsCompleteLinearIsometry ℂ :=
  NonUnitalStarAlgHom.isCompleteLinearIsometry_toContinuousLinearMap (localInclusion_injective h)

private lemma localInclusion_mul_localInclusion_apply {X₁ X₂ Λ : Finset Γ}
    (h₁ : X₁ ⊆ Λ) (h₂ : X₂ ⊆ Λ) (hd : Disjoint X₁ X₂)
    (x : LocalAlg S X₁) (y : LocalAlg S X₂) (σ τ : Config S Λ) :
    (localInclusion h₁ x * localInclusion h₂ y) σ τ =
      if ∀ i : Λ, i.1 ∉ X₁ → i.1 ∉ X₂ → σ i = τ i then
        x (Finset.restrict₂ h₁ σ) (Finset.restrict₂ h₁ τ) *
          y (Finset.restrict₂ h₂ σ) (Finset.restrict₂ h₂ τ)
      else 0 := by
  let ρ : Config S Λ := fun i ↦ if i.1 ∈ X₁ then τ i else σ i
  have hρ₁ : Finset.restrict₂ h₁ ρ = Finset.restrict₂ h₁ τ := by
    ext i; simp [ρ, Finset.restrict₂, i.2]
  have hρ₂ : Finset.restrict₂ h₂ ρ = Finset.restrict₂ h₂ σ := by
    ext i; simp [ρ, Finset.restrict₂, Finset.disjoint_right.1 hd i.2]
  have hσρ : (configEquiv h₁ σ).2 = (configEquiv h₁ ρ).2 := by
    rw [configEquiv_snd_eq_iff]; intro i hi; simp [ρ, hi]
  have hρτ : ((configEquiv h₂ ρ).2 = (configEquiv h₂ τ).2) ↔
      ∀ i : Λ, i.1 ∉ X₁ → i.1 ∉ X₂ → σ i = τ i := by
    rw [configEquiv_snd_eq_iff]
    refine ⟨fun H i hi₁ hi₂ ↦ by simpa [ρ, hi₁] using H i hi₂, fun H i hi₂ ↦ ?_⟩
    by_cases hi₁ : i.1 ∈ X₁
    · simp [ρ, hi₁]
    · simpa [ρ, hi₁] using H i hi₁ hi₂
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single ρ]
  · simp only [localInclusion_apply, hρ₁, hρ₂, eq_true hσρ, ↓reduceIte, mul_ite, mul_zero]
    exact if_congr hρτ rfl rfl
  · intro ρ' _ hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    simp only [localInclusion_apply]
    by_cases hi₁ : i.1 ∈ X₁
    · have : (configEquiv h₂ ρ').2 ≠ (configEquiv h₂ τ).2 := by
        rw [ne_eq, configEquiv_snd_eq_iff]
        intro h'
        exact hi (by simpa [ρ, hi₁] using h' i (Finset.disjoint_left.1 hd hi₁))
      simp only [this, ↓reduceIte, mul_zero]
    · have : (configEquiv h₁ σ).2 ≠ (configEquiv h₁ ρ').2 := by
        rw [ne_eq, configEquiv_snd_eq_iff]
        intro h'
        exact hi (by simpa [ρ, hi₁] using (h' i hi₁).symm)
      simp only [this, ↓reduceIte, zero_mul]
  · simp

lemma commute_localInclusion_of_disjoint {X₁ X₂ Λ : Finset Γ}
    (h₁ : X₁ ⊆ Λ) (h₂ : X₂ ⊆ Λ) (hd : Disjoint X₁ X₂)
    (x : LocalAlg S X₁) (y : LocalAlg S X₂) :
    Commute (localInclusion h₁ x) (localInclusion h₂ y) := by
  ext σ τ
  change (localInclusion h₁ x * localInclusion h₂ y) σ τ =
    (localInclusion h₂ y * localInclusion h₁ x) σ τ
  rw [localInclusion_mul_localInclusion_apply h₁ h₂ hd,
    localInclusion_mul_localInclusion_apply h₂ h₁ hd.symm, mul_comm (x _ _)]
  exact if_congr ⟨fun H i hi₂ hi₁ ↦ H i hi₁ hi₂, fun H i hi₁ hi₂ ↦ H i hi₂ hi₁⟩ rfl rfl

end Inclusion

/-! ### 2. Block splitting, automatic CB lifting, and `Φ ⊗ id` extensions -/

section ExtendMap

variable {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*} [∀ x, Fintype (S x)]

/-- Unital `⋆`-algebra equivalence `LocalAlg S Λ ≃⋆ₐ[ℂ] M_{ConfigComp S Z Λ}(LocalAlg S Z)`
separating subsystem `Z` from its complement `Λ \ Z`. -/
def blockSplitEquiv {Z Λ : Finset Γ} (h : Z ⊆ Λ) :
    LocalAlg S Λ ≃⋆ₐ[ℂ] CStarMatrix (ConfigComp S Z Λ) (ConfigComp S Z Λ) (LocalAlg S Z) where
  toFun X := CStarMatrix.ofMatrix <| Matrix.of fun ζ₁ ζ₂ ↦
    CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
      X ((configEquiv h).symm (σ₀, ζ₁)) ((configEquiv h).symm (τ₀, ζ₂))
  invFun M := CStarMatrix.ofMatrix <| Matrix.of fun σ τ ↦
    M (configEquiv h σ).2 (configEquiv h τ).2 (configEquiv h σ).1 (configEquiv h τ).1
  left_inv X := by
    ext σ τ
    change X ((configEquiv h).symm (configEquiv h σ)) ((configEquiv h).symm (configEquiv h τ)) =
      X σ τ
    simp
  right_inv M := by
    ext ζ₁ ζ₂ σ₀ τ₀
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, Equiv.apply_symm_apply]
  map_mul' X Y := by
    ext ζ₁ ζ₂ σ₀ τ₀
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      CStarMatrix.sum_apply]
    rw [Fintype.sum_equiv (configEquiv h) _ (fun p ↦
      X ((configEquiv h).symm (σ₀, ζ₁)) ((configEquiv h).symm p) *
        Y ((configEquiv h).symm p) ((configEquiv h).symm (τ₀, ζ₂))) (fun ρ ↦ by simp),
      Fintype.sum_prod_type]
    exact Finset.sum_comm
  map_add' _ _ := by
    ext ζ₁ ζ₂ σ₀ τ₀
    simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  map_smul' _ _ := by
    ext ζ₁ ζ₂ σ₀ τ₀
    simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  map_star' _ := by
    ext ζ₁ ζ₂ σ₀ τ₀
    simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.star_apply]

@[simp]
lemma blockSplitEquiv_apply {Z Λ : Finset Γ} (h : Z ⊆ Λ) (X : LocalAlg S Λ)
    (ζ₁ ζ₂ : ConfigComp S Z Λ) (σ₀ τ₀ : Config S Z) :
    blockSplitEquiv h X ζ₁ ζ₂ σ₀ τ₀ =
      X ((configEquiv h).symm (σ₀, ζ₁)) ((configEquiv h).symm (τ₀, ζ₂)) := by
  simp [blockSplitEquiv, CStarMatrix.ofMatrix_apply, Matrix.of_apply]

@[simp]
lemma blockSplitEquiv_symm_apply {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (M : CStarMatrix (ConfigComp S Z Λ) (ConfigComp S Z Λ) (LocalAlg S Z)) (σ τ : Config S Λ) :
    (blockSplitEquiv h).symm M σ τ =
      M (configEquiv h σ).2 (configEquiv h τ).2 (configEquiv h σ).1 (configEquiv h τ).1 := by
  simp [blockSplitEquiv, CStarMatrix.ofMatrix_apply, Matrix.of_apply]

private def reindexCStarMatrix {α β A : Type*} [Fintype α] [Fintype β]
    [NonUnitalCStarAlgebra A] (e : α ≃ β) :
    CStarMatrix α α A ≃⋆ₐ[ℂ] CStarMatrix β β A where
  toFun M := CStarMatrix.ofMatrix <| Matrix.of fun b₁ b₂ ↦ M (e.symm b₁) (e.symm b₂)
  invFun N := CStarMatrix.ofMatrix <| Matrix.of fun a₁ a₂ ↦ N (e a₁) (e a₂)
  left_inv M := by ext a₁ a₂; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  right_inv N := by ext b₁ b₂; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  map_mul' M₁ M₂ := by
    ext b₁ b₂
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply]
    exact (Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl).symm
  map_add' _ _ := by ext; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  map_smul' _ _ := by ext; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  map_star' _ := by ext; simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.star_apply]

private def mapBlockSplitEquiv (k : ℕ) {Z Λ : Finset Γ} (h : Z ⊆ Λ) :
    CStarMatrix (Fin k) (Fin k) (LocalAlg S Λ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin k) (Fin k)
        (CStarMatrix (ConfigComp S Z Λ) (ConfigComp S Z Λ) (LocalAlg S Z)) where
  toFun X := X.map (blockSplitEquiv h)
  invFun Y := Y.map (blockSplitEquiv h).symm
  left_inv X := CStarMatrix.ext fun i j ↦ (blockSplitEquiv h).left_inv (X i j)
  right_inv Y := CStarMatrix.ext fun i j ↦ (blockSplitEquiv h).right_inv (Y i j)
  map_mul' X Y := by
    ext i j
    simp only [CStarMatrix.map_apply, CStarMatrix.mul_apply, map_sum, map_mul]
  map_add' _ _ := by ext i j; simp
  map_smul' _ _ := by ext i j; simp
  map_star' _ := by ext i j; simp [CStarMatrix.star_apply]

private def flatBlockSplitEquiv (k : ℕ) {Z Λ : Finset Γ} (h : Z ⊆ Λ) :
    CStarMatrix (Fin k) (Fin k) (LocalAlg S Λ) ≃⋆ₐ[ℂ]
      CStarMatrix (Fin (Fintype.card (Fin k × ConfigComp S Z Λ)))
        (Fin (Fintype.card (Fin k × ConfigComp S Z Λ))) (LocalAlg S Z) :=
  (mapBlockSplitEquiv k h).trans
    (CStarMatrix.blockNonUnitalStarAlgEquiv.trans (reindexCStarMatrix (Fintype.equivFin _)))

private lemma flatBlockSplitEquiv_apply (k : ℕ) {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (M : CStarMatrix (Fin k) (Fin k) (LocalAlg S Λ))
    (p q : Fin (Fintype.card (Fin k × ConfigComp S Z Λ))) :
    let e := Fintype.equivFin (Fin k × ConfigComp S Z Λ)
    flatBlockSplitEquiv k h M p q =
      blockSplitEquiv h (M (e.symm p).1 (e.symm q).1) (e.symm p).2 (e.symm q).2 := by
  simp [flatBlockSplitEquiv, mapBlockSplitEquiv, reindexCStarMatrix,
    CStarMatrix.ofMatrix_apply, Matrix.of_apply]

private def cbCoeff [∀ x, DecidableEq (S x)] {Z : Finset Γ}
    (Φ : Module.End ℂ (LocalAlg S Z))
    (p : (Config S Z × Config S Z) × (Config S Z × Config S Z)) : ℂ :=
  Φ (CStarMatrix.stdBasis p.1.1 p.1.2) p.2.1 p.2.2

/-- Lift any `ℂ`-linear endomorphism of `LocalAlg S Z` to a `CompletelyBoundedMap` via
`CStarAlgebra.bimoduleCBMap` and standard matrix units. -/
def toCB [∀ x, DecidableEq (S x)] {Z : Finset Γ} (Φ : Module.End ℂ (LocalAlg S Z)) :
    CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z) :=
  CStarAlgebra.bimoduleCBMap (NonUnitalStarAlgHom.id ℂ (LocalAlg S Z))
    (fun p : (Config S Z × Config S Z) × (Config S Z × Config S Z) ↦
      cbCoeff Φ p • CStarMatrix.stdBasis p.2.1 p.1.1)
    (fun p : (Config S Z × Config S Z) × (Config S Z × Config S Z) ↦
      CStarMatrix.stdBasis p.1.2 p.2.2)

@[simp]
lemma toCB_apply [∀ x, DecidableEq (S x)] {Z : Finset Γ} (Φ : Module.End ℂ (LocalAlg S Z))
    (M : LocalAlg S Z) :
    toCB Φ M = Φ M := by
  dsimp [toCB]
  conv_lhs => rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [CStarMatrix.matrix_eq_sum_stdBasis M]
  simp_rw [map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_lhs => arg 2; ext j; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  conv_rhs =>
    rw [CStarMatrix.matrix_eq_sum_stdBasis (Φ (CStarMatrix.stdBasis i j)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  conv_rhs => rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hmul : CStarMatrix.stdBasis k i * M * CStarMatrix.stdBasis j l =
      M i j • CStarMatrix.stdBasis k l := by
    ext a b
    simp only [CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply, CStarMatrix.smul_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single j (fun c _ hc ↦ by simp [hc.symm])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    rw [Finset.sum_eq_single i (fun d _ hd ↦ by simp [hd.symm])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    by_cases hka : k = a <;> by_cases hlb : l = b <;> simp [hka, hlb]
  simp only [smul_mul_assoc, hmul, smul_smul, cbCoeff, mul_comm]

/-- Linear extension `Φ ⊗ id_{Λ \ Z}` of a linear map `Φ : LocalAlg S Z →ₗ[ℂ] LocalAlg S Z`
to `LocalAlg S Λ` for `h : Z ⊆ Λ`. -/
def extendLinearMap {Z Λ : Finset Γ} (h : Z ⊆ Λ) (Φ : Module.End ℂ (LocalAlg S Z)) :
    Module.End ℂ (LocalAlg S Λ) where
  toFun X := (blockSplitEquiv h).symm ((blockSplitEquiv h X).map Φ)
  map_add' X Y := by
    ext σ τ
    simp [map_add]
  map_smul' c X := by
    ext σ τ
    simp [map_smul]

lemma extendLinearMap_apply_entry {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : Module.End ℂ (LocalAlg S Z)) (X : LocalAlg S Λ) (σ τ : Config S Λ) :
    extendLinearMap h Φ X σ τ =
      Φ (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
          X (configUpdate h σ σ₀) (configUpdate h τ τ₀))
        (Finset.restrict₂ h σ) (Finset.restrict₂ h τ) := by
  simp only [extendLinearMap, LinearMap.coe_mk, AddHom.coe_mk, blockSplitEquiv_symm_apply,
    CStarMatrix.map_apply, configEquiv_apply_fst]
  rfl

private lemma norm_extendLinearMap_cstarMatrix {Z Λ : Finset Γ}
    (h : Z ⊆ Λ) (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z))
    (n : ℕ) (M : CStarMatrix (Fin n) (Fin n) (LocalAlg S Λ)) :
    ‖M.map (extendLinearMap h Φ.toLinearMap)‖ ≤ ‖Φ‖ * ‖M‖ := by
  let ψ := flatBlockSplitEquiv (S := S) n h
  have hnormN : ‖ψ M‖ = ‖M‖ := StarAlgEquiv.norm_map ψ M
  have hNmap : (ψ M).map Φ = ψ (M.map (extendLinearMap h Φ.toLinearMap)) := by
    refine CStarMatrix.ext fun p q ↦ ?_
    rw [CStarMatrix.map_apply, flatBlockSplitEquiv_apply, flatBlockSplitEquiv_apply,
      CStarMatrix.map_apply]
    simp [extendLinearMap]
  have hnorm_map : ‖M.map (extendLinearMap h Φ.toLinearMap)‖ = ‖(ψ M).map Φ‖ := by
    rw [hNmap, StarAlgEquiv.norm_map ψ]
  rw [hnorm_map, ← hnormN]
  have hcb := Φ.matrixNorm_map_le (Fintype.card (Fin n × ConfigComp S Z Λ))
    (Fintype.card (Fin n × ConfigComp S Z Λ)) (CStarMatrix.ofMatrix.symm (ψ M))
  rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq, Equiv.apply_symm_apply]
    at hcb
  have heq : CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (ψ M)).map Φ) = (ψ M).map Φ := by
    refine CStarMatrix.ext fun p q ↦ rfl
  exact heq ▸ hcb

/-- Tensor extension `Φ ⊗ id_{Λ \ Z}` of a completely bounded map on `LocalAlg S Z` to
`LocalAlg S Λ`, for `h : Z ⊆ Λ`. -/
def extendMap {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) :=
  let u : LocalAlg S Λ →L[ℂ] LocalAlg S Λ :=
    LinearMap.mkContinuous (extendLinearMap h Φ.toLinearMap) ‖Φ‖ fun X ↦ by
      have h1 := norm_extendLinearMap_cstarMatrix h Φ 1
        (CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ X))
      have hX : ‖(CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ X) :
          CStarMatrix (Fin 1) (Fin 1) (LocalAlg S Λ))‖ = ‖X‖ :=
        CStarMatrix.norm_ofMatrix_fin_one X
      have hm : (CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ X) :
          CStarMatrix (Fin 1) (Fin 1) (LocalAlg S Λ)).map (extendLinearMap h Φ.toLinearMap) =
          CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ extendLinearMap h Φ.toLinearMap X) := by
        ext; rfl
      rw [hm, CStarMatrix.norm_ofMatrix_fin_one, hX] at h1
      exact h1
  CompletelyBoundedMap.mkOfBound u ‖Φ‖ (norm_nonneg Φ) fun n x ↦ by
    rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
    exact norm_extendLinearMap_cstarMatrix h Φ n (CStarMatrix.ofMatrix x)

lemma extendMap_apply {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (X : LocalAlg S Λ) :
    extendMap h Φ X = (blockSplitEquiv h).symm ((blockSplitEquiv h X).map Φ) := (rfl)

lemma extendMap_apply_entry {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (X : LocalAlg S Λ)
    (σ τ : Config S Λ) :
    extendMap h Φ X σ τ =
      Φ (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
          X (configUpdate h σ σ₀) (configUpdate h τ τ₀))
        (Finset.restrict₂ h σ) (Finset.restrict₂ h τ) :=
  extendLinearMap_apply_entry h Φ.toLinearMap X σ τ

@[simp]
lemma extendMap_localInclusion_self [∀ x, DecidableEq (S x)] {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (A : LocalAlg S Z) :
    extendMap h Φ (localInclusion h A) = localInclusion h (Φ A) := by
  ext σ τ
  rw [extendMap_apply_entry, localInclusion_apply]
  by_cases hout : (configEquiv h σ).2 = (configEquiv h τ).2
  · rw [ite_eq_left hout]
    have hM : (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
        localInclusion h A (configUpdate h σ σ₀) (configUpdate h τ τ₀)) = A := by
      ext σ₀ τ₀
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      rw [localInclusion_apply]
      have hout' : (configEquiv h (configUpdate h σ σ₀)).2 =
          (configEquiv h (configUpdate h τ τ₀)).2 := by
        simp [hout]
      simp [hout']
    rw [hM]
  · rw [ite_eq_right hout]
    have hM : (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
        localInclusion h A (configUpdate h σ σ₀) (configUpdate h τ τ₀)) = 0 := by
      ext σ₀ τ₀
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply]
      rw [localInclusion_apply]
      have hout' : (configEquiv h (configUpdate h σ σ₀)).2 ≠
          (configEquiv h (configUpdate h τ τ₀)).2 := by
        simpa using hout
      rw [ite_eq_right hout']
    rw [hM, map_zero, CStarMatrix.zero_apply]

lemma extendMap_localInclusion_eq_zero_of_disjoint [∀ x, DecidableEq (S x)]
    {X Z Λ : Finset Γ} (hX : X ⊆ Λ) (hZ : Z ⊆ Λ) (hdisj : Disjoint X Z)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (hΦ1 : Φ 1 = 0)
    (A : LocalAlg S X) :
    extendMap hZ Φ (localInclusion hX A) = 0 := by
  ext σ τ
  rw [extendMap_apply_entry, CStarMatrix.zero_apply]
  by_cases hres : ∀ i : Λ, i.1 ∉ X → i.1 ∉ Z → σ i = τ i
  · let c : ℂ := A (Finset.restrict₂ hX σ) (Finset.restrict₂ hX τ)
    have hM : (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
        localInclusion hX A (configUpdate hZ σ σ₀) (configUpdate hZ τ τ₀)) = c • 1 := by
      ext σ₀ τ₀
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.smul_apply,
        CStarMatrix.one_apply, smul_eq_mul]
      rw [localInclusion_apply]
      by_cases hσ₀ : σ₀ = τ₀
      · subst hσ₀
        have hout : (configEquiv hX (configUpdate hZ σ σ₀)).2 =
            (configEquiv hX (configUpdate hZ τ σ₀)).2 := by
          rw [configEquiv_snd_eq_iff]
          intro i hi
          by_cases hiZ : i.1 ∈ Z
          · simp [hiZ]
          · simp [hiZ, hres i hi hiZ]
        rw [ite_eq_left hout, restrict_configUpdate_of_disjoint hX hZ hdisj,
          restrict_configUpdate_of_disjoint hX hZ hdisj]
        simp [c]
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hσ₀
        have hout : (configEquiv hX (configUpdate hZ σ σ₀)).2 ≠
            (configEquiv hX (configUpdate hZ τ τ₀)).2 := by
          rw [ne_eq, configEquiv_snd_eq_iff]
          intro H
          apply hi₀
          have hiX : i₀.1 ∉ X := Finset.disjoint_right.mp hdisj i₀.2
          simpa [i₀.2] using H ⟨i₀.1, hZ i₀.2⟩ hiX
        rw [ite_eq_right hout]
        simp [hσ₀]
    rw [hM, map_smul, hΦ1, smul_zero, CStarMatrix.zero_apply]
  · have hM : (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
        localInclusion hX A (configUpdate hZ σ σ₀) (configUpdate hZ τ τ₀)) = 0 := by
      ext σ₀ τ₀
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply]
      rw [localInclusion_apply]
      have hout : (configEquiv hX (configUpdate hZ σ σ₀)).2 ≠
          (configEquiv hX (configUpdate hZ τ τ₀)).2 := by
        rw [ne_eq, configEquiv_snd_eq_iff]
        intro H
        exact hres fun i hiX hiZ ↦ by simpa [hiZ] using H i hiX
      rw [ite_eq_right hout]
    rw [hM, map_zero, CStarMatrix.zero_apply]

lemma extendMap_localInclusion_of_subset [∀ x, DecidableEq (S x)]
    {Z Λ₀ Λ : Finset Γ} (h₁ : Z ⊆ Λ₀) (h₂ : Λ₀ ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (M : LocalAlg S Λ₀) :
    extendMap (h₁.trans h₂) Φ (localInclusion h₂ M) =
      localInclusion h₂ (extendMap h₁ Φ M) := by
  ext σ τ
  rw [extendMap_apply_entry, localInclusion_apply]
  by_cases hout : (configEquiv h₂ σ).2 = (configEquiv h₂ τ).2
  · rw [ite_eq_left hout, extendMap_apply_entry]
    have hM : (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
        localInclusion h₂ M (configUpdate (h₁.trans h₂) σ σ₀)
          (configUpdate (h₁.trans h₂) τ τ₀)) =
        (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
          M (configUpdate h₁ (Finset.restrict₂ h₂ σ) σ₀)
            (configUpdate h₁ (Finset.restrict₂ h₂ τ) τ₀)) := by
      ext σ₀ τ₀
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply]
      have hout' : (configEquiv h₂ (configUpdate (h₁.trans h₂) σ σ₀)).2 =
          (configEquiv h₂ (configUpdate (h₁.trans h₂) τ τ₀)).2 := by
        rw [configEquiv_snd_eq_iff]
        intro i hi
        have hiZ : i.1 ∉ Z := fun hZ ↦ hi (h₁ hZ)
        have hστ : σ i = τ i := (configEquiv_snd_eq_iff h₂ σ τ).mp hout i hi
        simp [hiZ, hστ]
      rw [localInclusion_apply, ite_eq_left hout']
      congr 1
    have hres : Finset.restrict₂ (h₁.trans h₂) σ =
        Finset.restrict₂ h₁ (Finset.restrict₂ h₂ σ) := rfl
    have hres' : Finset.restrict₂ (h₁.trans h₂) τ =
        Finset.restrict₂ h₁ (Finset.restrict₂ h₂ τ) := rfl
    rw [hM, hres, hres']
  · rw [ite_eq_right hout]
    have hM : (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
        localInclusion h₂ M (configUpdate (h₁.trans h₂) σ σ₀)
          (configUpdate (h₁.trans h₂) τ τ₀)) = 0 := by
      ext σ₀ τ₀
      simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.zero_apply]
      have hout' : (configEquiv h₂ (configUpdate (h₁.trans h₂) σ σ₀)).2 ≠
          (configEquiv h₂ (configUpdate (h₁.trans h₂) τ τ₀)).2 := by
        rw [ne_eq, configEquiv_snd_eq_iff]
        intro H
        apply hout
        rw [configEquiv_snd_eq_iff]
        intro i hi
        have hiZ : i.1 ∉ Z := fun hZ ↦ hi (h₁ hZ)
        simpa [hiZ] using H i hi
      rw [localInclusion_apply, ite_eq_right hout']
    rw [hM, map_zero, CStarMatrix.zero_apply]

lemma extendMap_localInclusion_mul_of_disjoint [∀ x, DecidableEq (S x)]
    {X Z Λ : Finset Γ} (hX : X ⊆ Λ) (hZ : Z ⊆ Λ) (hdisj : Disjoint X Z)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z))
    (A : LocalAlg S X) (M : LocalAlg S Λ) :
    extendMap hZ Φ (localInclusion hX A * M) = localInclusion hX A * extendMap hZ Φ M := by
  ext σ τ
  rw [extendMap_apply_entry, CStarMatrix.mul_apply]
  have hsum : (∑ ρ : Config S Λ, localInclusion hX A σ ρ * extendMap hZ Φ M ρ τ) =
      ∑ ρ₀ : Config S X, A (Finset.restrict₂ hX σ) ρ₀ *
        extendMap hZ Φ M (configUpdate hX σ ρ₀) τ := by
    have hinj : Function.Injective (configUpdate hX σ) := fun ρ₁ ρ₂ heq ↦ by
      simpa using congrArg (Finset.restrict₂ hX) heq
    symm
    refine Fintype.sum_of_injective (configUpdate hX σ) hinj _ _ (fun ρ hρ ↦ ?_) (fun ρ₀ ↦ ?_)
    · by_cases hout : (configEquiv hX σ).2 = (configEquiv hX ρ).2
      · exact absurd ⟨Finset.restrict₂ hX ρ, eq_configUpdate_of_snd_eq hX hout⟩ hρ
      · rw [localInclusion_apply, ite_eq_right hout, zero_mul]
    · have hout : (configEquiv hX σ).2 = (configEquiv hX (configUpdate hX σ ρ₀)).2 := by simp
      rw [localInclusion_apply, ite_eq_left hout, configUpdate_restrict]
  rw [hsum]
  have hmat : (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
      (localInclusion hX A * M) (configUpdate hZ σ σ₀) (configUpdate hZ τ τ₀)) =
      ∑ ρ₀ : Config S X, A (Finset.restrict₂ hX σ) ρ₀ •
        CStarMatrix.ofMatrix (Matrix.of fun σ₀ τ₀ ↦
          M (configUpdate hX (configUpdate hZ σ σ₀) ρ₀) (configUpdate hZ τ τ₀)) := by
    ext σ₀ τ₀
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
    have hinj : Function.Injective (configUpdate hX (configUpdate hZ σ σ₀)) := fun ρ₁ ρ₂ heq ↦ by
      simpa using congrArg (Finset.restrict₂ hX) heq
    symm
    refine Fintype.sum_of_injective _ hinj _ _ (fun ρ hρ ↦ ?_) (fun ρ₀ ↦ ?_)
    · by_cases hout : (configEquiv hX (configUpdate hZ σ σ₀)).2 = (configEquiv hX ρ).2
      · exact absurd ⟨Finset.restrict₂ hX ρ, eq_configUpdate_of_snd_eq hX hout⟩ hρ
      · rw [localInclusion_apply, ite_eq_right hout, zero_mul]
    · have hout : (configEquiv hX (configUpdate hZ σ σ₀)).2 =
          (configEquiv hX (configUpdate hX (configUpdate hZ σ σ₀) ρ₀)).2 := by simp
      rw [localInclusion_apply, ite_eq_left hout,
        restrict_configUpdate_of_disjoint hX hZ hdisj σ σ₀, configUpdate_restrict]
  rw [hmat, map_sum, CStarMatrix.sum_apply]
  refine Finset.sum_congr rfl fun ρ₀ _ ↦ ?_
  rw [map_smul, CStarMatrix.smul_apply, smul_eq_mul, extendMap_apply_entry,
    restrict_configUpdate_of_disjoint hZ hX hdisj.symm σ ρ₀]
  refine congrArg (fun m ↦ A (Finset.restrict₂ hX σ) ρ₀ * m) ?_
  refine congrArg (fun M₀ : LocalAlg S Z ↦
    Φ M₀ (Finset.restrict₂ hZ σ) (Finset.restrict₂ hZ τ)) ?_
  ext σ₀ τ₀
  simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, configUpdate_comm_of_disjoint hX hZ hdisj]

lemma extendMap_mul_localInclusion_of_disjoint [∀ x, DecidableEq (S x)]
    {X Z Λ : Finset Γ} (hX : X ⊆ Λ) (hZ : Z ⊆ Λ) (hdisj : Disjoint X Z)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z))
    (M : LocalAlg S Λ) (A : LocalAlg S X) :
    extendMap hZ Φ (M * localInclusion hX A) = extendMap hZ Φ M * localInclusion hX A := by
  ext σ τ
  rw [extendMap_apply_entry, CStarMatrix.mul_apply]
  have hsum : (∑ ρ : Config S Λ, extendMap hZ Φ M σ ρ * localInclusion hX A ρ τ) =
      ∑ ρ₀ : Config S X, extendMap hZ Φ M σ (configUpdate hX τ ρ₀) *
        A ρ₀ (Finset.restrict₂ hX τ) := by
    have hinj : Function.Injective (configUpdate hX τ) := fun ρ₁ ρ₂ heq ↦ by
      simpa using congrArg (Finset.restrict₂ hX) heq
    symm
    refine Fintype.sum_of_injective (configUpdate hX τ) hinj _ _ (fun ρ hρ ↦ ?_) (fun ρ₀ ↦ ?_)
    · by_cases hout : (configEquiv hX ρ).2 = (configEquiv hX τ).2
      · exact absurd ⟨Finset.restrict₂ hX ρ, eq_configUpdate_of_snd_eq hX hout.symm⟩ hρ
      · rw [localInclusion_apply, ite_eq_right hout, mul_zero]
    · have hout : (configEquiv hX (configUpdate hX τ ρ₀)).2 = (configEquiv hX τ).2 := by simp
      rw [localInclusion_apply, ite_eq_left hout, configUpdate_restrict]
  rw [hsum]
  have hmat : (CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
      (M * localInclusion hX A) (configUpdate hZ σ σ₀) (configUpdate hZ τ τ₀)) =
      ∑ ρ₀ : Config S X, A ρ₀ (Finset.restrict₂ hX τ) •
        CStarMatrix.ofMatrix (Matrix.of fun σ₀ τ₀ ↦
          M (configUpdate hZ σ σ₀) (configUpdate hX (configUpdate hZ τ τ₀) ρ₀)) := by
    ext σ₀ τ₀
    simp only [CStarMatrix.ofMatrix_apply, Matrix.of_apply, CStarMatrix.mul_apply,
      CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul]
    have hinj : Function.Injective (configUpdate hX (configUpdate hZ τ τ₀)) := fun ρ₁ ρ₂ heq ↦ by
      simpa using congrArg (Finset.restrict₂ hX) heq
    symm
    refine Fintype.sum_of_injective _ hinj _ _ (fun ρ hρ ↦ ?_) (fun ρ₀ ↦ ?_)
    · by_cases hout : (configEquiv hX ρ).2 = (configEquiv hX (configUpdate hZ τ τ₀)).2
      · exact absurd ⟨Finset.restrict₂ hX ρ, eq_configUpdate_of_snd_eq hX hout.symm⟩ hρ
      · rw [localInclusion_apply, ite_eq_right hout, mul_zero]
    · have hout : (configEquiv hX (configUpdate hX (configUpdate hZ τ τ₀) ρ₀)).2 =
          (configEquiv hX (configUpdate hZ τ τ₀)).2 := by simp
      rw [localInclusion_apply, ite_eq_left hout,
        restrict_configUpdate_of_disjoint hX hZ hdisj τ τ₀, configUpdate_restrict, mul_comm]
  rw [hmat, map_sum, CStarMatrix.sum_apply]
  refine Finset.sum_congr rfl fun ρ₀ _ ↦ ?_
  rw [map_smul, CStarMatrix.smul_apply, smul_eq_mul, extendMap_apply_entry,
    restrict_configUpdate_of_disjoint hZ hX hdisj.symm τ ρ₀, mul_comm]
  refine congrArg (fun m ↦ m * A ρ₀ (Finset.restrict₂ hX τ)) ?_
  refine congrArg (fun M₀ : LocalAlg S Z ↦
    Φ M₀ (Finset.restrict₂ hZ σ) (Finset.restrict₂ hZ τ)) ?_
  ext σ₀ τ₀
  simp [CStarMatrix.ofMatrix_apply, Matrix.of_apply, configUpdate_comm_of_disjoint hX hZ hdisj]

private lemma extendMap_stdBasis_formula [∀ x, DecidableEq (S x)] {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z))
    (X : LocalAlg S Λ) (α β : Config S Λ) :
    extendMap h Φ X α β =
      ∑ σ₀ : Config S Z, ∑ τ₀ : Config S Z,
        Φ (CStarMatrix.stdBasis σ₀ τ₀) (Finset.restrict₂ h α) (Finset.restrict₂ h β) *
          X (configUpdate h α σ₀) (configUpdate h β τ₀) := by
  rw [extendMap_apply_entry]
  let M : LocalAlg S Z := CStarMatrix.ofMatrix <| Matrix.of fun σ₀ τ₀ ↦
    X (configUpdate h α σ₀) (configUpdate h β τ₀)
  change Φ M (Finset.restrict₂ h α) (Finset.restrict₂ h β) = _
  conv_lhs => rw [CStarMatrix.matrix_eq_sum_stdBasis M]
  simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply, smul_eq_mul,
    M, CStarMatrix.ofMatrix_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun σ₀ _ ↦ Finset.sum_congr rfl fun τ₀ _ ↦ ?_
  ring

lemma commute_extendMap {Z₁ Z₂ Λ : Finset Γ}
    (h₁ : Z₁ ⊆ Λ) (h₂ : Z₂ ⊆ Λ) (hdisj : Disjoint Z₁ Z₂)
    (Φ₁ : CompletelyBoundedMap ℂ (LocalAlg S Z₁) (LocalAlg S Z₁))
    (Φ₂ : CompletelyBoundedMap ℂ (LocalAlg S Z₂) (LocalAlg S Z₂))
    (X : LocalAlg S Λ) :
    extendMap h₁ Φ₁ (extendMap h₂ Φ₂ X) = extendMap h₂ Φ₂ (extendMap h₁ Φ₁ X) := by
  classical
  ext α β
  rw [extendMap_stdBasis_formula h₁ Φ₁ (extendMap h₂ Φ₂ X) α β,
    extendMap_stdBasis_formula h₂ Φ₂ (extendMap h₁ Φ₁ X) α β]
  simp_rw [extendMap_stdBasis_formula h₂ Φ₂ X, extendMap_stdBasis_formula h₁ Φ₁ X,
    Finset.mul_sum]
  conv_lhs =>
    arg 2; ext σ₁
    rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext σ₂
    rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext σ₁
    arg 2; ext σ₂
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ₁ _ ↦ Finset.sum_congr rfl fun σ₂ _ ↦
    Finset.sum_congr rfl fun τ₁ _ ↦ Finset.sum_congr rfl fun τ₂ _ ↦ ?_
  rw [restrict_configUpdate_of_disjoint h₂ h₁ hdisj.symm α σ₁,
    restrict_configUpdate_of_disjoint h₂ h₁ hdisj.symm β τ₁,
    restrict_configUpdate_of_disjoint h₁ h₂ hdisj α σ₂,
    restrict_configUpdate_of_disjoint h₁ h₂ hdisj β τ₂,
    configUpdate_comm_of_disjoint h₁ h₂ hdisj α σ₁ σ₂,
    configUpdate_comm_of_disjoint h₁ h₂ hdisj β τ₁ τ₂]
  ring

/-- Complete boundedness norm invariance `‖Φ ⊗ id_{Λ \ Z}‖_{cb} = ‖Φ‖_{cb}` (`(208)`). -/
@[simp]
lemma norm_extendMap [∀ x, Nonempty (S x)] {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) :
    ‖extendMap h Φ‖ = ‖Φ‖ := by
  classical
  refine le_antisymm ?_ ?_
  · refine CompletelyBoundedMap.norm_mkOfBound_le _ ‖Φ‖ (norm_nonneg Φ) fun n x ↦ ?_
    rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
    exact norm_extendLinearMap_cstarMatrix h Φ n (CStarMatrix.ofMatrix x)
  · refine (CompletelyBoundedMap.norm_le_iff Φ (norm_nonneg _)).mpr fun n ↦ ?_
    refine (ContinuousLinearMap.norm_opAmplify_le_iff Φ.toContinuousLinearMap
      (norm_nonneg (extendMap h Φ))).mpr fun x ↦ ?_
    let inc : LocalAlg S Z →L[ℂ] LocalAlg S Λ :=
      (localInclusion (S := S) h).toNonUnitalStarAlgHom.toContinuousLinearMap
    have hmap : (x.map inc).map (extendMap h Φ) = (x.map Φ).map inc := by
      refine Matrix.ext fun i j ↦ ?_
      exact extendMap_localInclusion_self h Φ (x i j)
    have hcli := localInclusion_isCompleteLinearIsometry (S := S) h n n
    have hle := (extendMap h Φ).matrixNorm_map_le n n (x.map inc)
    rw [hmap, hcli (x.map Φ), hcli x] at hle
    exact hle

lemma extendMap_one [∀ x, DecidableEq (S x)] {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z)) (h1 : Φ 1 = 1) :
    extendMap h Φ 1 = 1 := by
  have h1' : (localInclusion h) 1 = (1 : LocalAlg S Λ) := map_one _
  calc extendMap h Φ 1 = extendMap h Φ (localInclusion h 1) := by rw [h1']
    _ = localInclusion h (Φ 1) := extendMap_localInclusion_self h Φ 1
    _ = 1 := by rw [h1, map_one]

lemma extendMap_isCompletelyPositive {Z Λ : Finset Γ} (h : Z ⊆ Λ)
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Z) (LocalAlg S Z))
    (hcp : ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (LocalAlg S Z)), 0 ≤ M → 0 ≤ M.map Φ) :
    ∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (LocalAlg S Λ)),
      0 ≤ M → 0 ≤ M.map (extendMap h Φ) := by
  intro k M hM
  let ψ := flatBlockSplitEquiv (S := S) k h
  have hM1 : 0 ≤ ψ M := by
    simpa using (NonUnitalStarAlgHom.map_le_map_iff ψ.toNonUnitalStarAlgHom
      ψ.injective (x := 0) (y := M)).mpr hM
  have hM2 : 0 ≤ (ψ M).map Φ := hcp _ _ hM1
  have heq : (ψ M).map Φ = ψ (M.map (extendMap h Φ)) := by
    refine CStarMatrix.ext fun p q ↦ ?_
    rw [CStarMatrix.map_apply, flatBlockSplitEquiv_apply, flatBlockSplitEquiv_apply,
      CStarMatrix.map_apply]
    simp [extendMap_apply]
  rw [heq] at hM2
  exact (NonUnitalStarAlgHom.map_le_map_iff ψ.toNonUnitalStarAlgHom ψ.injective
    (x := 0) (y := M.map (extendMap h Φ))).mp (by simpa using hM2)

/-! ### 3. `CB_0(Y)` maps and commutators -/

/-- `Φ ∈ CB_0(Y)`: completely bounded map on `LocalAlg S Y` vanishing at the identity `1`. -/
def IsCBZero [∀ x, DecidableEq (S x)] {Y : Finset Γ}
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y)) : Prop :=
  Φ 1 = 0

lemma isCBZero_iff [∀ x, DecidableEq (S x)] {Y : Finset Γ}
    (Φ : CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y)) :
    IsCBZero Φ ↔ Φ 1 = 0 := Iff.rfl

private def commutatorCLM {Y : Finset Γ} (B : LocalAlg S Y) : LocalAlg S Y →L[ℂ] LocalAlg S Y :=
  let f : Module.End ℂ (LocalAlg S Y) :=
    { toFun := fun A ↦ B * A - A * B
      map_add' := fun A₁ A₂ ↦ by simp [mul_add, add_mul]; abel
      map_smul' := fun c A ↦ by simp [mul_smul_comm, smul_mul_assoc, smul_sub] }
  LinearMap.mkContinuous f (2 * ‖B‖) fun A ↦ by
    calc ‖B * A - A * B‖ ≤ ‖B * A‖ + ‖A * B‖ := norm_sub_le _ _
      _ ≤ ‖B‖ * ‖A‖ + ‖A‖ * ‖B‖ :=
        add_le_add (CStarMatrix.norm_mul_le _ _) (CStarMatrix.norm_mul_le _ _)
      _ = (2 * ‖B‖) * ‖A‖ := by ring

private lemma norm_cstarMatrix_commutatorCLM {Y : Finset Γ} (B : LocalAlg S Y)
    (n : ℕ) (x : Matrix (Fin n) (Fin n) (LocalAlg S Y)) :
    OperatorSpace.matrixNorm ℂ n n (x.map (commutatorCLM B)) ≤
      (2 * ‖B‖) * OperatorSpace.matrixNorm ℂ n n x := by
  rw [CStarAlgebra.cstar_matrixNorm_eq, CStarAlgebra.cstar_matrixNorm_eq]
  let X : CStarMatrix (Fin n) (Fin n) (LocalAlg S Y) := CStarMatrix.ofMatrix x
  let D : CStarMatrix (Fin n) (Fin n) (LocalAlg S Y) :=
    CStarMatrix.ofMatrix (Matrix.of fun i j : Fin n ↦ if i = j then B else 0)
  have hD : ‖D‖ ≤ ‖B‖ := CStarMatrix.norm_ofMatrix_diag_const_le n B
  have hsplit : CStarMatrix.ofMatrix (x.map (commutatorCLM B)) = D * X - X * D := by
    refine CStarMatrix.ext fun i j ↦ ?_
    rw [CStarMatrix.ofMatrix_apply, Matrix.map_apply, CStarMatrix.sub_apply]
    change B * X i j - X i j * B = (D * X) i j - (X * D) i j
    rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply,
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [D, hk.symm])
        (fun hi ↦ absurd (Finset.mem_univ i) hi),
      Finset.sum_eq_single j (fun k _ hk ↦ by simp [D, hk])
        (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp [D]
  rw [hsplit]
  calc ‖D * X - X * D‖ ≤ ‖D * X‖ + ‖X * D‖ := norm_sub_le _ _
    _ ≤ ‖D‖ * ‖X‖ + ‖X‖ * ‖D‖ :=
      add_le_add (CStarMatrix.norm_mul_le _ _) (CStarMatrix.norm_mul_le _ _)
    _ ≤ ‖B‖ * ‖X‖ + ‖X‖ * ‖B‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
    _ = (2 * ‖B‖) * ‖X‖ := by ring

/-- Commutator map `A ↦ [B, A] = B * A - A * B` bundled as a `CompletelyBoundedMap` on
`LocalAlg S Y`. -/
def commutatorCB {Y : Finset Γ} (B : LocalAlg S Y) :
    CompletelyBoundedMap ℂ (LocalAlg S Y) (LocalAlg S Y) :=
  CompletelyBoundedMap.mkOfBound (commutatorCLM B) (2 * ‖B‖) (by positivity)
    (norm_cstarMatrix_commutatorCLM B)

@[simp]
lemma commutatorCB_apply {Y : Finset Γ} (B A : LocalAlg S Y) :
    commutatorCB B A = B * A - A * B := (rfl)

lemma isCBZero_commutatorCB [∀ x, DecidableEq (S x)] {Y : Finset Γ} (B : LocalAlg S Y) :
    IsCBZero (commutatorCB B) := by
  simp [IsCBZero]

lemma norm_commutatorCB_le {Y : Finset Γ} (B : LocalAlg S Y) :
    ‖commutatorCB B‖ ≤ 2 * ‖B‖ :=
  CompletelyBoundedMap.norm_mkOfBound_le (commutatorCLM B) (2 * ‖B‖) (by positivity)
    (norm_cstarMatrix_commutatorCLM B)

end ExtendMap

end Papers.arxiv_2404_17577
