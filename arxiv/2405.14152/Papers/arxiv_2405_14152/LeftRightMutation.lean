module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takeshi Yoshizawa, "Mutations of ordinary
   torsion theories and generalized torsion theories connected by a Serre subcategory",
   arXiv:2405.14152, https://arxiv.org/abs/2405.14152, DOI:
   https://doi.org/10.1080/00927872.2025.2580536. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14152.Mutations

/-!
# Left and Right Mutations of Serre Torsion Theories

This module formalizes Section 3 of Takeshi Yoshizawa, *Mutations of ordinary torsion theories
and generalized torsion theories connected by a Serre subcategory* (`arXiv:2405.14152`),
characterizing when an $\mathcal{S}$-torsion theory $(\mathcal{T}, \mathcal{F})$ admits a left
or right mutation at its heart $\mathcal{S}$ and when an ordinary torsion theory
$(\mathcal{X}, \mathcal{Y})$ admits a left or right $\mathcal{S}$-mutation.

## Main declarations

* `Papers.arxiv_2405_14152.isLeftHeartMutation_of_isCanonicalPair`,
  `Papers.arxiv_2405_14152.isDicksonTorsionPair_leftSeparation_iff`,
  `Papers.arxiv_2405_14152.isLeftHeartMutation_iff_of_wellPowered`,
  `Papers.arxiv_2405_14152.isLeftHeartMutation_moduleCat_iff`:
  characterization of when the left $\mathcal{S}$-separation
  $\Psi^L_{\mathcal{S}}(\mathcal{T}, \mathcal{F}) = (\mathcal{T} \cap {}^{\perp}\mathcal{S},
  $\mathcal{F})$ is a Dickson torsion pair / torsion theory in terms of
  $(\mathcal{T}, \mathcal{F})$ being canonical and $\mathcal{S}$ being left canonical.
* `Papers.arxiv_2405_14152.isDicksonTorsionPair_leftConnectedSeparation_iff`,
  `Papers.arxiv_2405_14152.isLeftSerreMutation_iff_of_wellPowered`,
  `Papers.arxiv_2405_14152.isLeftSerreMutation_moduleCat_iff`:
  characterization of when an ordinary torsion theory $(\mathcal{X}, \mathcal{Y})$ admits the
  left $\mathcal{S}$-mutation $\Psi^{CL}_{\mathcal{S}}(\mathcal{X}, \mathcal{Y})$.
* `Papers.arxiv_2405_14152.isRightHeartMutation_of_isCanonicalPair`,
  `Papers.arxiv_2405_14152.isDicksonTorsionPair_rightSeparation_iff`,
  `Papers.arxiv_2405_14152.isRightHeartMutation_iff_of_wellPowered`,
  `Papers.arxiv_2405_14152.isRightHeartMutation_moduleCat_iff`:
  dual characterization of when the right $\mathcal{S}$-separation
  $\Psi^R_{\mathcal{S}}(\mathcal{T}, \mathcal{F}) = (\mathcal{T}, \mathcal{S}^{\perp} \cap
  \mathcal{F})$ is a Dickson torsion pair / torsion theory, deduced via opposite-category
  duality.
* `Papers.arxiv_2405_14152.isDicksonTorsionPair_rightConnectedSeparation_iff`,
  `Papers.arxiv_2405_14152.isRightSerreMutation_iff_of_wellPowered`,
  `Papers.arxiv_2405_14152.isRightSerreMutation_moduleCat_iff`:
  characterization of when an ordinary torsion theory $(\mathcal{X}, \mathcal{Y})$ admits the
  right $\mathcal{S}$-mutation $\Psi^{CR}_{\mathcal{S}}(\mathcal{X}, \mathcal{Y})$.

## Source correspondence

* Section `\label{section-left-right-mutation}`
  (`main.tex`, lines 771–1027):
  - `Theorem \ref{left-mutation}` (lines 789–855):
    `isLeftHeartMutation_of_isCanonicalPair`, `isDicksonTorsionPair_leftSeparation_iff`,
    `isLeftHeartMutation_iff_of_wellPowered`, `isLeftHeartMutation_moduleCat_iff`.
  - `Corollary \ref{corollary-left-mutation}` (lines 872–892):
    `isDicksonTorsionPair_leftConnectedSeparation_iff`,
    `isLeftSerreMutation_iff_of_wellPowered`, `isLeftSerreMutation_moduleCat_iff`.
  - `Theorem \ref{right-mutation}` (lines 929–994):
    `isRightHeartMutation_of_isCanonicalPair`, `isDicksonTorsionPair_rightSeparation_iff`,
    `isRightHeartMutation_iff_of_wellPowered`, `isRightHeartMutation_moduleCat_iff`.
  - `Corollary \ref{corollary-right-mutation}` (lines 1012–1026):
    `isDicksonTorsionPair_rightConnectedSeparation_iff`,
    `isRightSerreMutation_iff_of_wellPowered`, `isRightSerreMutation_moduleCat_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14152

open CategoryTheory CategoryTheory.Limits ZeroObject

universe w v u

/-! ### Auxiliary Lemmas for Left Separation and Well-Powered Torsion Theories -/

private lemma isClosedUnderIsomorphisms_inf {C : Type*} [Category* C] {P Q : ObjectProperty C}
    [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms] :
    (P ⊓ Q).IsClosedUnderIsomorphisms where
  of_iso e h := ⟨P.prop_of_iso e h.1, Q.prop_of_iso e h.2⟩

section Helpers

variable {C : Type*} [Category* C] [Abelian C]

private lemma isDicksonTorsionPair_iff_torsionTheory_of_wellPowered_pair
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {P Q : ObjectProperty C} :
    Abelian.IsDicksonTorsionPair P Q ↔ Abelian.TorsionTheory P Q := by
  refine ⟨Abelian.IsDicksonTorsionPair.torsionTheory, fun hPQ ↦ ?_⟩
  have : P.IsClosedUnderIsomorphisms := hPQ.leftOrthogonal_eq ▸ inferInstance
  rw [← hPQ.rightOrthogonal_eq]
  exact (Abelian.isDicksonTorsionPair_iff_torsionTheory_of_wellPowered.{w} P).mpr
    (hPQ.rightOrthogonal_eq.symm ▸ hPQ)

private lemma leftSeparation_hom_eq_zero {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) {A B : C} (φ : A ⟶ B)
    (hA : (T ⊓ S.leftOrthogonal) A) (hB : F B) :
    φ = 0 := by
  have him : S (Limits.image φ) := hTF.image_mem φ hA.1 hB
  have hfac : Limits.factorThruImage φ = 0 :=
    (S.leftOrthogonal_iff A).mp hA.2 (Limits.factorThruImage φ) him
  rw [← Limits.image.fac φ, hfac, zero_comp]

private lemma leftSeparation_tt2 {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) {M : C}
    (hM : ∀ ⦃B : C⦄ (φ : M ⟶ B), F B → φ = 0) :
    (T ⊓ S.leftOrthogonal) M := by
  have := hTF.isSerreClass
  refine ⟨hTF.mem_left_of_forall_image fun B φ hFB ↦ ?_, ?_⟩
  · rw [hM φ hFB]
    exact S.prop_of_isZero (IsZero.of_iso (isZero_zero C) Limits.imageZero)
  · exact (S.leftOrthogonal_iff M).mpr fun B φ hSB ↦ hM φ (hTF.le_right B hSB)

private lemma leftSeparation_tt3 {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F)
    (hCan : IsCanonicalPair T F) (hLeft : IsLeftCanonicalHeart S T) {M : C}
    (hM : ∀ ⦃A : C⦄ (φ : A ⟶ M), (T ⊓ S.leftOrthogonal) A → φ = 0) :
    F M := by
  have := hTF.isSerreClass
  have hTF_top : extensionSubcategory T F = ⊤ := isCanonicalPair_iff.mp hCan
  have hT_eq : extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) = T :=
    isLeftCanonicalHeart_iff.mp hLeft
  have hM₁ : extensionSubcategory T F M := hTF_top ▸ trivial
  obtain ⟨T₀, F₀, φ, π₁, w₁, hE₁, hT₀, hF₀⟩ :=
    extensionSubcategory_iff_exists_shortExact.mp hM₁
  have hM₂ : extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S) T₀ := by rw [hT_eq]; exact hT₀
  obtain ⟨T₁, T₂, ψ, π₂, w₂, hE₂, hT₁, hT₂⟩ :=
    extensionSubcategory_iff_exists_shortExact.mp hM₂
  have := hE₁.mono_f
  have := hE₂.mono_f
  have hzero : ψ ≫ φ = 0 := hM (ψ ≫ φ) hT₁
  have hZ : IsZero T₁ := IsZero.of_mono_eq_zero (ψ ≫ φ) hzero
  have : IsIso π₂ := hE₂.isIso_g_iff.mpr hZ
  have hST₀ : S T₀ := S.prop_of_iso (asIso π₂).symm hT₂.2
  have hSFM : extensionSubcategory S F M :=
    extensionSubcategory_iff_exists_shortExact.mpr ⟨T₀, F₀, φ, π₁, w₁, hE₁, hST₀, hF₀⟩
  exact hTF.extensionSubcategory_heart_left ▸ hSFM

end Helpers

/-! ### Characterization of Left Mutations -/

section LeftMutation

variable {C : Type*} [Category* C] [Abelian C]

/-- If `(T, F)` is a canonical `S`-torsion theory and `S` is left canonical for `T`, then
`Ψ^L_S(T, F) = (T ⊓ ^⊥ S, F)` is a torsion theory in any abelian category. -/
theorem isLeftHeartMutation_of_isCanonicalPair {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F)
    (hCan : IsCanonicalPair T F) (hLeft : IsLeftCanonicalHeart S T) :
    IsLeftHeartMutation S (T, F) := by
  rw [isLeftHeartMutation_iff, torsionTheory_iff_hom_eq_zero]
  exact ⟨fun _ _ φ hA hB ↦ leftSeparation_hom_eq_zero hTF φ hA hB,
    fun _ hM ↦ leftSeparation_tt2 hTF hM,
    fun _ hM ↦ leftSeparation_tt3 hTF hCan hLeft hM⟩

/-- **Left mutation criterion (general abelian category)**: for an `S`-torsion theory `(T, F)`,
the left `S`-separation `Ψ^L_S(T, F) = (T ⊓ ^⊥ S, F)` is a Dickson torsion pair if and only if
`(T, F)` is canonical and `S` is left canonical for `T`. -/
theorem isDicksonTorsionPair_leftSeparation_iff {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    Abelian.IsDicksonTorsionPair (leftSeparation S (T, F)).1 (leftSeparation S (T, F)).2 ↔
      IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T := by
  rw [leftSeparation_fst, leftSeparation_snd]
  constructor
  · intro hD
    have hsep_top : extensionSubcategory (T ⊓ S.leftOrthogonal) F = ⊤ :=
      eq_top_iff.mpr fun M _ ↦ extensionSubcategory_iff.mpr (hD.exists_shortExact M)
    refine ⟨?_, ?_⟩
    · rw [isCanonicalPair_iff]
      exact eq_top_iff.mpr (hsep_top ▸ extensionSubcategory_mono_left inf_le_left F)
    · rw [isLeftCanonicalHeart_iff]
      refine le_antisymm hTF.left_canonical_le fun X hTX ↦ ?_
      have hX : extensionSubcategory (T ⊓ S.leftOrthogonal) F X := hsep_top ▸ trivial
      obtain ⟨T', F', f, g, w, hE, hT', hF'⟩ :=
        extensionSubcategory_iff_exists_shortExact.mp hX
      have := hE.epi_g
      have : Epi (Limits.image.ι g) := Limits.epi_image_of_epi g
      have : IsIso (Limits.image.ι g) := isIso_of_mono_of_epi _
      have := hTF.isSerreClass
      have hSF' : S F' := S.prop_of_iso (asIso (Limits.image.ι g)) (hTF.image_mem g hTX hF')
      exact extensionSubcategory_iff_exists_shortExact.mpr
        ⟨T', F', f, g, w, hE, hT', ⟨hTF.le_left _ hSF', hSF'⟩⟩
  · rintro ⟨hCan, hLeft⟩
    have := hTF.isSerreClass
    have := hTF.isClosedUnderIsomorphisms_left
    have := hTF.isClosedUnderIsomorphisms_right
    have := isClosedUnderIsomorphisms_inf (P := T) (Q := S.leftOrthogonal)
    refine Abelian.IsDicksonTorsionPair.of_exists_shortExact
      (fun _ _ φ hA hB ↦ leftSeparation_hom_eq_zero hTF φ hA hB) fun M ↦ ?_
    have hM₁ : extensionSubcategory T F M := isCanonicalPair_iff.mp hCan ▸ trivial
    have hM₂ : extensionSubcategory (extensionSubcategory (T ⊓ S.leftOrthogonal) (T ⊓ S)) F M :=
      (isLeftCanonicalHeart_iff.mp hLeft).symm ▸ hM₁
    rw [extensionSubcategory_assoc] at hM₂
    have hsub : extensionSubcategory (T ⊓ S.leftOrthogonal) (extensionSubcategory (T ⊓ S) F) ≤
        extensionSubcategory (T ⊓ S.leftOrthogonal) F :=
      extensionSubcategory_mono_right (T ⊓ S.leftOrthogonal)
        ((extensionSubcategory_mono_left inf_le_right F).trans
          hTF.extensionSubcategory_heart_left.le)
    obtain ⟨T', F', σ, τ, w, hE, hT', hF'⟩ :=
      extensionSubcategory_iff_exists_shortExact.mp (hsub M hM₂)
    exact ⟨T', F', σ, τ, w, hE, hT', hF'⟩

/-- **Left mutation criterion (well-powered abelian category)**: in a `w`-locally small,
`w`-well-powered abelian category with `w`-small coproducts, an `S`-torsion theory `(T, F)`
has the left mutation at `S` if and only if `(T, F)` is canonical and `S` is left canonical for
`T`. -/
theorem isLeftHeartMutation_iff_of_wellPowered
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    IsLeftHeartMutation S (T, F) ↔ IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T := by
  refine ⟨fun hL ↦ ?_, fun ⟨hCan, hLeft⟩ ↦ isLeftHeartMutation_of_isCanonicalPair hTF hCan hLeft⟩
  rw [isLeftHeartMutation_iff, ← leftSeparation_fst S (T, F),
    ← leftSeparation_snd S (T, F)] at hL
  exact (isDicksonTorsionPair_leftSeparation_iff hTF).mp
    (isDicksonTorsionPair_iff_torsionTheory_of_wellPowered_pair.{w}.mpr hL)

/-- **Left mutation criterion in `ModuleCat R`**: for an `S`-torsion theory `(T, F)` in
`ModuleCat R`, `Ψ^L_S(T, F) = (T ⊓ ^⊥ S, F)` is a torsion theory if and only if `(T, F)` is
canonical and `S` is left canonical for `T`. -/
theorem isLeftHeartMutation_moduleCat_iff {R : Type u} [Ring R]
    {S T F : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F) :
    IsLeftHeartMutation S (T, F) ↔ IsCanonicalPair T F ∧ IsLeftCanonicalHeart S T := by
  rw [isLeftHeartMutation_iff, ← leftSeparation_fst S (T, F), ← leftSeparation_snd S (T, F),
    ← isDicksonTorsionPair_iff_torsionTheory_moduleCat]
  exact isDicksonTorsionPair_leftSeparation_iff hTF

/-! ### Corollary: Left `S`-Mutation of an Ordinary Torsion Theory -/

/-- The left connected separation `Ψ^{CL}_S(P)` equals the left separation of the
`S`-connection `Ψ^L_S(Φ_S(P))`. -/
theorem leftConnectedSeparation_eq_leftSeparation_serreConnection (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    leftConnectedSeparation S P = leftSeparation S (serreConnection S P) :=
  Prod.ext (by rw [leftConnectedSeparation_fst, leftSeparation_fst, serreConnection_fst])
    (by rw [leftConnectedSeparation_snd, leftSeparation_snd, serreConnection_snd])

/-- `P` has the left `S`-mutation if and only if `Φ_S(P)` has the left mutation at `S`. -/
theorem isLeftSerreMutation_iff_isLeftHeartMutation_serreConnection (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    IsLeftSerreMutation S P ↔ IsLeftHeartMutation S (serreConnection S P) := by
  rw [isLeftSerreMutation_iff, isLeftHeartMutation_iff, serreConnection_fst, serreConnection_snd]

/-- **Connected left mutation criterion (general abelian category)**: for a Serre class `S` and a
Dickson torsion pair `(X, Y)`, the connected left separation `Ψ^{CL}_S(X, Y)` is a Dickson
torsion pair if and only if `S` is left canonical for `(serreConnection S (X, Y)).1`. -/
theorem isDicksonTorsionPair_leftConnectedSeparation_iff {S X Y : ObjectProperty C}
    [S.IsSerreClass] (hXY : Abelian.IsDicksonTorsionPair X Y) :
    Abelian.IsDicksonTorsionPair (leftConnectedSeparation S (X, Y)).1
        (leftConnectedSeparation S (X, Y)).2 ↔
      IsLeftCanonicalHeart S (serreConnection S (X, Y)).1 := by
  rw [leftConnectedSeparation_eq_leftSeparation_serreConnection]
  have hSerre := isSerreTorsionTheory_serreConnection_of_isDicksonTorsionPair (S := S) hXY
  have hCan := isCanonicalPair_serreConnection_of_isDicksonTorsionPair (S := S) hXY
  exact (isDicksonTorsionPair_leftSeparation_iff hSerre).trans (and_iff_right hCan)

/-- **Connected left mutation criterion (well-powered abelian category)**: in a `w`-locally small,
`w`-well-powered abelian category with `w`-small coproducts, an ordinary torsion theory `(X, Y)`
has the left `S`-mutation if and only if `S` is left canonical for `(serreConnection S (X, Y)).1`.
-/
theorem isLeftSerreMutation_iff_of_wellPowered
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {S X Y : ObjectProperty C} [S.IsSerreClass] (hXY : Abelian.TorsionTheory X Y) :
    IsLeftSerreMutation S (X, Y) ↔ IsLeftCanonicalHeart S (serreConnection S (X, Y)).1 := by
  have hD : Abelian.IsDicksonTorsionPair X Y :=
    isDicksonTorsionPair_iff_torsionTheory_of_wellPowered_pair.{w}.mpr hXY
  have hSerre := isSerreTorsionTheory_serreConnection_of_isDicksonTorsionPair (S := S) hD
  have hCan := isCanonicalPair_serreConnection_of_isDicksonTorsionPair (S := S) hD
  rw [isLeftSerreMutation_iff_isLeftHeartMutation_serreConnection]
  exact (isLeftHeartMutation_iff_of_wellPowered.{w} hSerre).trans (and_iff_right hCan)

/-- **Connected left mutation criterion in `ModuleCat R`**: an ordinary torsion theory `(X, Y)`
in `ModuleCat R` has the left `S`-mutation if and only if `S` is left canonical for
`extensionSubcategory X S`. -/
theorem isLeftSerreMutation_moduleCat_iff {R : Type u} [Ring R]
    {S X Y : ObjectProperty (ModuleCat.{v} R)} [S.IsSerreClass]
    (hXY : Abelian.TorsionTheory X Y) :
    IsLeftSerreMutation S (X, Y) ↔ IsLeftCanonicalHeart S (serreConnection S (X, Y)).1 := by
  have hSerre := isSerreTorsionTheory_serreConnection (S := S) hXY
  have hCan := isCanonicalPair_serreConnection (S := S) hXY
  rw [isLeftSerreMutation_iff_isLeftHeartMutation_serreConnection]
  exact (isLeftHeartMutation_moduleCat_iff hSerre).trans (and_iff_right hCan)

end LeftMutation

/-! ### Characterization of Right Mutations via Opposite Duality -/

section RightMutation

variable {C : Type*} [Category* C] [Abelian C]

/-- If `(T, F)` is a canonical `S`-torsion theory and `S` is right canonical for `F`, then
`Ψ^R_S(T, F) = (T, S^⊥ ⊓ F)` is a torsion theory in any abelian category. -/
theorem isRightHeartMutation_of_isCanonicalPair {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F)
    (hCan : IsCanonicalPair T F) (hRight : IsRightCanonicalHeart S F) :
    IsRightHeartMutation S (T, F) :=
  isLeftHeartMutation_op.mp
    (isLeftHeartMutation_of_isCanonicalPair hTF.op
      (isCanonicalPair_op.mpr hCan) (isLeftCanonicalHeart_op.mpr hRight))

/-- **Right mutation criterion (general abelian category)**: for an `S`-torsion theory `(T, F)`,
the right `S`-separation `Ψ^R_S(T, F) = (T, S^⊥ ⊓ F)` is a Dickson torsion pair if and only if
`(T, F)` is canonical and `S` is right canonical for `F`. -/
theorem isDicksonTorsionPair_rightSeparation_iff {S T F : ObjectProperty C}
    (hTF : IsSerreTorsionTheory S T F) :
    Abelian.IsDicksonTorsionPair (rightSeparation S (T, F)).1 (rightSeparation S (T, F)).2 ↔
      IsCanonicalPair T F ∧ IsRightCanonicalHeart S F := by
  rw [rightSeparation_fst, rightSeparation_snd]
  have hLeft := isDicksonTorsionPair_leftSeparation_iff hTF.op
  rw [leftSeparation_fst, leftSeparation_snd, isCanonicalPair_op,
    isLeftCanonicalHeart_op] at hLeft
  have hEq : F.op ⊓ S.op.leftOrthogonal = (S.rightOrthogonal ⊓ F).op := by
    rw [ObjectProperty.leftOrthogonal_op]
    ext ⟨M⟩
    exact and_comm
  rw [hEq] at hLeft
  refine Iff.trans ?_ hLeft
  refine ⟨fun h ↦ h.op, fun h ↦ ?_⟩
  have hUnop := h.unop
  rw [ObjectProperty.unop_op, ObjectProperty.unop_op] at hUnop
  exact hUnop

/-- **Right mutation criterion (well-powered abelian category)**: in a `w`-locally small,
`w`-well-powered abelian category with `w`-small coproducts, an `S`-torsion theory `(T, F)`
has the right mutation at `S` if and only if `(T, F)` is canonical and `S` is right canonical for
`F`. -/
theorem isRightHeartMutation_iff_of_wellPowered
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {S T F : ObjectProperty C} (hTF : IsSerreTorsionTheory S T F) :
    IsRightHeartMutation S (T, F) ↔ IsCanonicalPair T F ∧ IsRightCanonicalHeart S F := by
  refine ⟨fun hR ↦ ?_, fun ⟨hCan, hRight⟩ ↦
    isRightHeartMutation_of_isCanonicalPair hTF hCan hRight⟩
  rw [isRightHeartMutation_iff, ← rightSeparation_fst S (T, F),
    ← rightSeparation_snd S (T, F)] at hR
  exact (isDicksonTorsionPair_rightSeparation_iff hTF).mp
    (isDicksonTorsionPair_iff_torsionTheory_of_wellPowered_pair.{w}.mpr hR)

/-- **Right mutation criterion in `ModuleCat R`**: for an `S`-torsion theory `(T, F)` in
`ModuleCat R`, `Ψ^R_S(T, F) = (T, S^⊥ ⊓ F)` is a torsion theory if and only if `(T, F)` is
canonical and `S` is right canonical for `F`. -/
theorem isRightHeartMutation_moduleCat_iff {R : Type u} [Ring R]
    {S T F : ObjectProperty (ModuleCat.{v} R)} (hTF : IsSerreTorsionTheory S T F) :
    IsRightHeartMutation S (T, F) ↔ IsCanonicalPair T F ∧ IsRightCanonicalHeart S F := by
  rw [isRightHeartMutation_iff, ← rightSeparation_fst S (T, F), ← rightSeparation_snd S (T, F),
    ← isDicksonTorsionPair_iff_torsionTheory_moduleCat]
  exact isDicksonTorsionPair_rightSeparation_iff hTF

/-! ### Corollary: Right `S`-Mutation of an Ordinary Torsion Theory -/

/-- The right connected separation `Ψ^{CR}_S(P)` equals the right separation of the
`S`-connection `Ψ^R_S(Φ_S(P))`. -/
theorem rightConnectedSeparation_eq_rightSeparation_serreConnection (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    rightConnectedSeparation S P = rightSeparation S (serreConnection S P) :=
  Prod.ext (by rw [rightConnectedSeparation_fst, rightSeparation_fst, serreConnection_fst])
    (by rw [rightConnectedSeparation_snd, rightSeparation_snd, serreConnection_snd])

/-- `P` has the right `S`-mutation if and only if `Φ_S(P)` has the right mutation at `S`. -/
theorem isRightSerreMutation_iff_isRightHeartMutation_serreConnection (S : ObjectProperty C)
    (P : ObjectProperty C × ObjectProperty C) :
    IsRightSerreMutation S P ↔ IsRightHeartMutation S (serreConnection S P) := by
  rw [isRightSerreMutation_iff, isRightHeartMutation_iff, serreConnection_fst,
    serreConnection_snd]

/-- **Connected right mutation criterion (general abelian category)**: for a Serre class `S` and
a Dickson torsion pair `(X, Y)`, the connected right separation `Ψ^{CR}_S(X, Y)` is a Dickson
torsion pair if and only if `S` is right canonical for `(serreConnection S (X, Y)).2`. -/
theorem isDicksonTorsionPair_rightConnectedSeparation_iff {S X Y : ObjectProperty C}
    [S.IsSerreClass] (hXY : Abelian.IsDicksonTorsionPair X Y) :
    Abelian.IsDicksonTorsionPair (rightConnectedSeparation S (X, Y)).1
        (rightConnectedSeparation S (X, Y)).2 ↔
      IsRightCanonicalHeart S (serreConnection S (X, Y)).2 := by
  rw [rightConnectedSeparation_eq_rightSeparation_serreConnection]
  have hSerre := isSerreTorsionTheory_serreConnection_of_isDicksonTorsionPair (S := S) hXY
  have hCan := isCanonicalPair_serreConnection_of_isDicksonTorsionPair (S := S) hXY
  exact (isDicksonTorsionPair_rightSeparation_iff hSerre).trans (and_iff_right hCan)

/-- **Connected right mutation criterion (well-powered abelian category)**: in a `w`-locally
small, `w`-well-powered abelian category with `w`-small coproducts, an ordinary torsion theory
`(X, Y)` has the right `S`-mutation if and only if `S` is right canonical for
`(serreConnection S (X, Y)).2`. -/
theorem isRightSerreMutation_iff_of_wellPowered
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasCoproducts.{w} C]
    {S X Y : ObjectProperty C} [S.IsSerreClass] (hXY : Abelian.TorsionTheory X Y) :
    IsRightSerreMutation S (X, Y) ↔ IsRightCanonicalHeart S (serreConnection S (X, Y)).2 := by
  have hD : Abelian.IsDicksonTorsionPair X Y :=
    isDicksonTorsionPair_iff_torsionTheory_of_wellPowered_pair.{w}.mpr hXY
  have hSerre := isSerreTorsionTheory_serreConnection_of_isDicksonTorsionPair (S := S) hD
  have hCan := isCanonicalPair_serreConnection_of_isDicksonTorsionPair (S := S) hD
  rw [isRightSerreMutation_iff_isRightHeartMutation_serreConnection]
  exact (isRightHeartMutation_iff_of_wellPowered.{w} hSerre).trans (and_iff_right hCan)

/-- **Connected right mutation criterion in `ModuleCat R`**: an ordinary torsion theory `(X, Y)`
in `ModuleCat R` has the right `S`-mutation if and only if `S` is right canonical for
`extensionSubcategory S Y`. -/
theorem isRightSerreMutation_moduleCat_iff {R : Type u} [Ring R]
    {S X Y : ObjectProperty (ModuleCat.{v} R)} [S.IsSerreClass]
    (hXY : Abelian.TorsionTheory X Y) :
    IsRightSerreMutation S (X, Y) ↔ IsRightCanonicalHeart S (serreConnection S (X, Y)).2 := by
  have hSerre := isSerreTorsionTheory_serreConnection (S := S) hXY
  have hCan := isCanonicalPair_serreConnection (S := S) hXY
  rw [isRightSerreMutation_iff_isRightHeartMutation_serreConnection]
  exact (isRightHeartMutation_moduleCat_iff hSerre).trans (and_iff_right hCan)

end RightMutation

end Papers.arxiv_2405_14152
