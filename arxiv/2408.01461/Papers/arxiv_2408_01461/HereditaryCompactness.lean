module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AliReza Olfati and Eliza Wajch,
   "Characterizations of $\mathbb{N}$-compactness and realcompactness via ultrafilters in the
   absence of the axiom of choice", arXiv:2408.01461 (v1), https://arxiv.org/abs/2408.01461.
   Original paper copyright (c) 2024 AliReza Olfati and Eliza Wajch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2408_01461.Applications

/-!
# Hereditary Realcompactness and Hereditary $\mathbb{N}$-Compactness

This module formalizes Definition 6.11, Theorem 6.12, and Corollary 6.13 of Olfati and Wajch
(`arXiv:2408.01461v1`), proving in $\mathbf{ZF}$:

1. **Definition 6.11** (`IsHereditarilyRealcompactSpace`, `IsHereditarilyNCompactSpace`):
   hereditary realcompactness and hereditary $\mathbb{N}$-compactness of a topological space.
2. **Theorem 6.12** (`isHereditarilyRealcompactSpace_tfae`, `isHereditarilyNCompactSpace_tfae`):
   four-way $\mathbf{ZF}$ equivalences characterizing hereditary realcompactness (resp. hereditary
   $\mathbb{N}$-compactness) via deleted singletons $X \setminus \{x\}$, continuous surjections
   with compact fibres, and continuous bijections.
3. **Corollary 6.13** (`isHereditarilyRealcompactSpace_iff_forall_le`,
   `isHereditarilyNCompactSpace_iff_forall_le`): a Tychonoff $T_1$ (resp. zero-dimensional $T_1$)
   space $\langle X, \tau_X \rangle$ is hereditarily realcompact (resp. hereditarily
   $\mathbb{N}$-compact) if and only if $\langle X, \tau \rangle$ is realcompact (resp.
   $\mathbb{N}$-compact) for every finer Tychonoff (resp. zero-dimensional) topology $\tau$ on $X$.

## Main declarations

- `IsHereditarilyRealcompactSpace`, `IsHereditarilyNCompactSpace`
- `isHereditarilyRealcompactSpace_tfae`, `isHereditarilyNCompactSpace_tfae`
- `isHereditarilyRealcompactSpace_iff_forall_le`, `isHereditarilyNCompactSpace_iff_forall_le`

## Source correspondence

- `main.tex` (`\label{s6:d13}`, `\label{s6:t14}`, `\label{s6:c15}`):
  `IsHereditarilyRealcompactSpace`, `IsHereditarilyNCompactSpace`,
  `isHereditarilyRealcompactSpace_tfae`, `isHereditarilyNCompactSpace_tfae`,
  `isHereditarilyRealcompactSpace_iff_forall_le`, `isHereditarilyNCompactSpace_iff_forall_le`.
-/

@[expose] public section

namespace Papers.arxiv_2408_01461

open Filter Function Set Topology TopologicalSpace unitInterval
open scoped OnePoint Papers.arxiv_2408_01461

universe u

/-- **Definition 6.11(i)**: A topological space $\mathbf{X}$ is *hereditarily realcompact* if
every subspace of $\mathbf{X}$ is realcompact. -/
def IsHereditarilyRealcompactSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, IsRealcompactSpace S

/-- **Definition 6.11(ii)**: A topological space $\mathbf{X}$ is *hereditarily
$\mathbb{N}$-compact* if every subspace of $\mathbf{X}$ is $\mathbb{N}$-compact. -/
def IsHereditarilyNCompactSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ S : Set X, IsNCompactSpace S

private lemma zeroDimensionalSpace_subtype {X : Type*} [TopologicalSpace X]
    [ZeroDimensionalSpace X] (S : Set X) : ZeroDimensionalSpace S :=
  zeroDimensionalSpace_iff_forall_isOpen.mpr fun x U hUo hxU ↦ by
    obtain ⟨W, hWo, hWeq⟩ := IsInducing.subtypeVal.isOpen_iff.mp hUo
    obtain ⟨V, hVc, hxV, hVW⟩ := exists_isClopen_mem_of_isOpen hWo (hWeq ▸ hxU)
    exact ⟨Subtype.val ⁻¹' V, hVc.preimage continuous_subtype_val, hxV,
      fun y hy ↦ hWeq ▸ hVW hy⟩

private lemma zeroDimensionalSpace_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [ZeroDimensionalSpace A] [ZeroDimensionalSpace B] : ZeroDimensionalSpace (A ⊕ B) :=
  zeroDimensionalSpace_iff_forall_isOpen.mpr fun x U hUo hxU ↦ by
    cases x with
    | inl a =>
      obtain ⟨V, hVc, haV, hVU⟩ :=
        exists_isClopen_mem_of_isOpen (hUo.preimage continuous_inl) hxU
      refine ⟨Sum.inl '' V, ?_, mem_image_of_mem _ haV, ?_⟩
      · exact ⟨isClosedMap_inl (X := A) (Y := B) _ hVc.isClosed,
          isOpenMap_inl (X := A) (Y := B) _ hVc.isOpen⟩
      · rintro _ ⟨y, hyV, rfl⟩; exact hVU hyV
    | inr b =>
      obtain ⟨V, hVc, hbV, hVU⟩ :=
        exists_isClopen_mem_of_isOpen (hUo.preimage continuous_inr) hxU
      refine ⟨Sum.inr '' V, ?_, mem_image_of_mem _ hbV, ?_⟩
      · exact ⟨isClosedMap_inr (X := A) (Y := B) _ hVc.isClosed,
          isOpenMap_inr (X := A) (Y := B) _ hVc.isOpen⟩
      · rintro _ ⟨y, hyV, rfl⟩; exact hVU hyV

private theorem isClosedEmbedding_sum_inl {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] :
    IsClosedEmbedding (Sum.inl : A → A ⊕ B) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_inl Sum.inl_injective
    (isClosedMap_inl (X := A) (Y := B))

private theorem t35Space_sum {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [T35Space A] [T35Space B] : T35Space (A ⊕ B) where
  completely_regular := by
    intro z s hs hzs
    cases z with
    | inl a =>
      have ha : a ∉ Sum.inl ⁻¹' s := hzs
      obtain ⟨fA, hfA_cont, hfA0, hfA1⟩ :=
        (inferInstance : CompletelyRegularSpace A).1 a (Sum.inl ⁻¹' s)
          (hs.preimage continuous_inl) ha
      refine ⟨Sum.elim fA (fun _ ↦ 1), Continuous.sumElim hfA_cont continuous_const,
        hfA0, fun y hy ↦ ?_⟩
      cases y with
      | inl a' => exact hfA1 hy
      | inr b' => rfl
    | inr b =>
      have hb : b ∉ Sum.inr ⁻¹' s := hzs
      obtain ⟨fB, hfB_cont, hfB0, hfB1⟩ :=
        (inferInstance : CompletelyRegularSpace B).1 b (Sum.inr ⁻¹' s)
          (hs.preimage continuous_inr) hb
      refine ⟨Sum.elim (fun _ ↦ 1) fB, Continuous.sumElim continuous_const hfB_cont,
        hfB0, fun y hy ↦ ?_⟩
      cases y with
      | inl a' => rfl
      | inr b' => exact hfB1 hy

/-- **Theorem 6.12(i)** (in $\mathbf{ZF}$): for every Tychonoff $T_1$ space
$\mathbf{X} : \mathrm{Type}\ u$, the following are equivalent:
1. $\mathbf{X}$ is hereditarily realcompact;
2. for every $x \in X$, the subspace $X \setminus \{x\}$ is realcompact;
3. every Tychonoff $T_1$ space $Y : \mathrm{Type}\ u$ mapping continuously onto $\mathbf{X}$ with
   compact fibres is realcompact;
4. every Tychonoff $T_1$ space $Y : \mathrm{Type}\ u$ mapping continuously and injectively onto
   $\mathbf{X}$ is realcompact. -/
theorem isHereditarilyRealcompactSpace_tfae (X : Type u) [TopologicalSpace X] [T35Space X] :
    [ IsHereditarilyRealcompactSpace X,
      ∀ x : X, IsRealcompactSpace ↥({x}ᶜ : Set X),
      ∀ (Y : Type u) [TopologicalSpace Y] [T35Space Y] (f : C(Y, X)),
        Function.Surjective f → (∀ x : X, IsCompact (f ⁻¹' {x})) → IsRealcompactSpace Y,
      ∀ (Y : Type u) [TopologicalSpace Y] [T35Space Y] (f : C(Y, X)),
        Function.Surjective f → Function.Injective f → IsRealcompactSpace Y ].TFAE := by
  have _ : T2Space X := inferInstance
  tfae_have 1 → 2 := fun h1 x ↦ h1 ({x}ᶜ : Set X)
  tfae_have 2 → 3 := fun h2 Y _ _ f _ hfib ↦ by
    have _ : T2Space Y := inferInstance
    have hX_real : IsRealcompactSpace X := by
      rcases isEmpty_or_nonempty X with hemp | ⟨⟨x₀⟩⟩
      · exact (isECompact_real_iff_isRealcompactSpace X).mp (IsECompact.of_isEmpty ℝ X)
      · exact isRealcompactSpace_of_union_isCompact
          (show ({x₀}ᶜ : Set X) ∪ {x₀} = univ by simp) isCompact_singleton (h2 x₀)
    let vX := hewittECompactExtension ℝ X
      ((isECompletelyRegular_real_iff_t35Space X).mpr inferInstance)
    have hvX := hewittECompactExtension_isHewittECompactExtension
      ((isECompletelyRegular_real_iff_t35Space X).mpr inferInstance)
    have hX_cl : IsClosed (range (evalMap (univ : Set C(X, ℝ)))) :=
      ((isECompact_tfae ((isECompletelyRegular_real_iff_t35Space X).mpr inferInstance)).out 1 3).mp
        ((isECompact_real_iff_isRealcompactSpace X).mpr hX_real)
    have hvX_surj : Function.Surjective vX.emb := by
      rintro ⟨p, hp⟩
      rw [genExtensionCarrier_def, hX_cl.closure_eq] at hp
      obtain ⟨x, hx⟩ := hp
      exact ⟨x, Subtype.ext hx⟩
    let φX : X ≃ₜ vX.carrier := vX.isEmbedding.toHomeomorphOfSurjective hvX_surj
    let vY := hewittECompactExtension ℝ Y
      ((isECompletelyRegular_real_iff_t35Space Y).mpr inferInstance)
    have hvY := hewittECompactExtension_isHewittECompactExtension
      ((isECompletelyRegular_real_iff_t35Space Y).mpr inferInstance)
    have _ : T2Space vY.carrier := hvY.1.t2Space
    have _ : T35Space vY.carrier := IsEmbedding.subtypeVal.t35Space
    let fEmb : C(Y, vX.carrier) :=
      ⟨fun y ↦ vX.emb (f y), vX.continuous_emb.comp f.continuous⟩
    obtain ⟨ftilde, hftilde, _⟩ := hvY.existsUnique_continuousMap_of_isECompact hvX.1 fEmb
    let g : C(vY.carrier, X) :=
      ⟨fun q ↦ φX.symm (ftilde q), φX.symm.continuous.comp ftilde.continuous⟩
    have hg_emb : ∀ y : Y, g (vY.emb y) = f y := fun y ↦ by
      change φX.symm (ftilde (vY.emb y)) = f y
      rw [hftilde y]
      exact φX.symm_apply_apply (f y)
    have hvY_surj : Function.Surjective vY.emb := by
      intro p
      by_contra hp_not
      let x₀ : X := g p
      let W : Set vY.carrier := g ⁻¹' ({x₀}ᶜ : Set X) ∪ vY.emb '' (f ⁻¹' {x₀})
      have h1_real : IsRealcompactSpace ↥(g ⁻¹' ({x₀}ᶜ : Set X)) :=
        (isECompact_real_iff_isRealcompactSpace _).mp
          (hvY.1.preimage g ((isECompact_real_iff_isRealcompactSpace _).mpr (h2 x₀)))
      have h2_comp : IsCompact (vY.emb '' (f ⁻¹' {x₀})) :=
        (hfib x₀).image vY.continuous_emb
      let eSub : ↥(g ⁻¹' ({x₀}ᶜ : Set X)) ≃ₜ {q : W | q.1 ∈ g ⁻¹' ({x₀}ᶜ : Set X)} :=
        { toFun := fun z ↦ ⟨⟨z.1, Or.inl z.2⟩, z.2⟩
          invFun := fun q ↦ ⟨q.1.1, q.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun :=
            Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
          continuous_invFun :=
            Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
      have hW_real : IsRealcompactSpace W :=
        isRealcompactSpace_of_union_isCompact
          (S := {q : W | q.1 ∈ g ⁻¹' ({x₀}ᶜ : Set X)})
          (K := {q : W | q.1 ∈ vY.emb '' (f ⁻¹' {x₀})})
          (by ext q; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact q.2)
          (IsInducing.subtypeVal.isCompact_iff.mpr <| by
            convert h2_comp using 1
            ext z; simp only [mem_image, Subtype.exists, mem_ofPred_eq, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hzK⟩ ↦ hzK, fun hzK ↦ ⟨Or.inr hzK, hzK⟩⟩)
          (IsRealcompactSpace.of_isClosedEmbedding h1_real eSub.symm.isClosedEmbedding)
      have hrange_W : range vY.emb ⊆ W := by
        rintro _ ⟨y, rfl⟩
        by_cases hfy : f y = x₀
        · exact Or.inr ⟨y, hfy, rfl⟩
        · exact Or.inl (by change g (vY.emb y) ≠ x₀; rw [hg_emb]; exact hfy)
      have hdense_W : DenseRange (Subtype.val : W → vY.carrier) := by
        rw [denseRange_iff_closure_range, Subtype.range_val, ← univ_subset_iff,
          ← vY.denseRange_emb.closure_range]
        exact closure_mono hrange_W
      have hdenseEmb_W : IsDenseEmbedding (Subtype.val : W → vY.carrier) :=
        ⟨⟨IsEmbedding.subtypeVal.isInducing, hdense_W⟩, Subtype.val_injective⟩
      have hex_ext : ∀ φ : C(W, ℝ), ∃ φtilde : C(vY.carrier, ℝ), ∀ w : W, φtilde w.1 = φ w := by
        intro φ
        let embW : C(Y, W) :=
          ⟨fun y ↦ ⟨vY.emb y, hrange_W ⟨y, rfl⟩⟩, Continuous.subtype_mk vY.continuous_emb _⟩
        obtain ⟨φtilde, hφtilde⟩ := hvY.2 (φ.comp embW)
        refine ⟨φtilde, fun w ↦ ?_⟩
        have hcl_eq : IsClosed {z : W | φtilde z.1 = φ z} :=
          isClosed_eq (φtilde.continuous.comp continuous_subtype_val) φ.continuous
        have hw_mem : w ∈ closure {z : W | φtilde z.1 = φ z} := by
          rw [mem_closure_iff]; intro U hUo hwU
          obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
          obtain ⟨_, hyV, y, rfl⟩ :=
            mem_closure_iff.mp (vY.denseRange_emb w.1) V hVo hwU
          exact ⟨embW y, hyV, hφtilde y⟩
        rwa [hcl_eq.closure_eq] at hw_mem
      have htfae12 :=
        (isECompact_tfae ((isECompletelyRegular_real_iff_t35Space W).mpr inferInstance)).out 1 2
      have hsurj_W : Function.Surjective (Subtype.val : W → vY.carrier) :=
        htfae12.mp ((isECompact_real_iff_isRealcompactSpace W).mpr hW_real)
          vY.carrier Subtype.val hdenseEmb_W hex_ext
      obtain ⟨w, hw⟩ := hsurj_W p
      have hpW : p ∈ W := hw ▸ w.2
      rcases hpW with hpg | ⟨y, _, hyp⟩
      · exact hpg rfl
      · exact hp_not ⟨y, hyp⟩
    have hY_cl : IsClosed (range (evalMap (univ : Set C(Y, ℝ)))) := by
      have heq :
          range (evalMap (univ : Set C(Y, ℝ))) = genExtensionCarrier (univ : Set C(Y, ℝ)) := by
        ext t; refine ⟨fun ⟨y, hy⟩ ↦ subset_closure ⟨y, hy⟩, fun ht ↦ ?_⟩
        obtain ⟨y, hy⟩ := hvY_surj ⟨t, ht⟩
        exact ⟨y, congrArg Subtype.val hy⟩
      rw [heq, genExtensionCarrier_def]
      exact isClosed_closure
    have htfae13 :=
      (isECompact_tfae ((isECompletelyRegular_real_iff_t35Space Y).mpr inferInstance)).out 1 3
    exact (isECompact_real_iff_isRealcompactSpace Y).mp (htfae13.mpr hY_cl)
  tfae_have 3 → 4 := fun h3 Y _ _ f hsurj hinj ↦
    h3 Y f hsurj fun x ↦ (Set.subsingleton_singleton.preimage hinj).isCompact
  tfae_have 4 → 1 := fun h4 S ↦ by
    have _ : T35Space ↥S := IsEmbedding.subtypeVal.t35Space
    have _ : T35Space ↥(Sᶜ : Set X) := IsEmbedding.subtypeVal.t35Space
    have _ : T35Space (↥S ⊕ ↥(Sᶜ : Set X)) := t35Space_sum
    let f : C(↥S ⊕ ↥(Sᶜ : Set X), X) :=
      ⟨Sum.elim Subtype.val Subtype.val,
        Continuous.sumElim continuous_subtype_val continuous_subtype_val⟩
    have hY_real : IsRealcompactSpace (↥S ⊕ ↥(Sᶜ : Set X)) := h4 (↥S ⊕ ↥(Sᶜ : Set X)) f
      (fun x ↦ by
        by_cases hx : x ∈ S
        · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩)
      (fun a b hab ↦ by
        cases a with
        | inl a =>
          cases b with
          | inl b => exact congrArg Sum.inl (Subtype.ext hab)
          | inr b =>
            have hab' : a.1 = b.1 := hab
            exact False.elim (b.2 (hab' ▸ a.2))
        | inr a =>
          cases b with
          | inl b =>
            have hab' : a.1 = b.1 := hab
            exact False.elim (a.2 (hab' ▸ b.2))
          | inr b => exact congrArg Sum.inr (Subtype.ext hab))
    exact IsRealcompactSpace.of_isClosedEmbedding hY_real isClosedEmbedding_sum_inl
  tfae_finish

/-- **Theorem 6.12(ii)** (in $\mathbf{ZF}$): for every zero-dimensional $T_1$ space
$\mathbf{X} : \mathrm{Type}\ u$, the following are equivalent:
1. $\mathbf{X}$ is hereditarily $\mathbb{N}$-compact;
2. for every $x \in X$, the subspace $X \setminus \{x\}$ is $\mathbb{N}$-compact;
3. every zero-dimensional $T_1$ space $Y : \mathrm{Type}\ u$ mapping continuously onto
   $\mathbf{X}$ with compact fibres is $\mathbb{N}$-compact;
4. every zero-dimensional $T_1$ space $Y : \mathrm{Type}\ u$ mapping continuously and injectively
   onto $\mathbf{X}$ is $\mathbb{N}$-compact. -/
theorem isHereditarilyNCompactSpace_tfae (X : Type u) [TopologicalSpace X]
    [ZeroDimensionalSpace X] [T1Space X] :
    [ IsHereditarilyNCompactSpace X,
      ∀ x : X, IsNCompactSpace ↥({x}ᶜ : Set X),
      ∀ (Y : Type u) [TopologicalSpace Y] [ZeroDimensionalSpace Y] [T1Space Y] (f : C(Y, X)),
        Function.Surjective f → (∀ x : X, IsCompact (f ⁻¹' {x})) → IsNCompactSpace Y,
      ∀ (Y : Type u) [TopologicalSpace Y] [ZeroDimensionalSpace Y] [T1Space Y] (f : C(Y, X)),
        Function.Surjective f → Function.Injective f → IsNCompactSpace Y ].TFAE := by
  have hcrX := (isECompletelyRegular_nat_iff_zeroDimensional_and_t1 X).mpr
    (⟨inferInstance, inferInstance⟩ : ZeroDimensionalSpace X ∧ T1Space X)
  let vX := hewittECompactExtension ℕ X hcrX
  have hvX := hewittECompactExtension_isHewittECompactExtension hcrX
  have _ : T2Space vX.carrier := hvX.1.t2Space
  have _ : T2Space X := vX.isEmbedding.t2Space
  tfae_have 1 → 2 := fun h1 x ↦ h1 ({x}ᶜ : Set X)
  tfae_have 2 → 3 := fun h2 Y _ _ _ f _ hfib ↦ by
    have hcrY := (isECompletelyRegular_nat_iff_zeroDimensional_and_t1 Y).mpr
      (⟨inferInstance, inferInstance⟩ : ZeroDimensionalSpace Y ∧ T1Space Y)
    let vY := hewittECompactExtension ℕ Y hcrY
    have hvY := hewittECompactExtension_isHewittECompactExtension hcrY
    have _ : T2Space vY.carrier := hvY.1.t2Space
    have _ : T2Space Y := vY.isEmbedding.t2Space
    have hX_N : IsNCompactSpace X := by
      rcases isEmpty_or_nonempty X with hemp | ⟨⟨x₀⟩⟩
      · exact IsECompact.of_isEmpty ℕ X
      · exact isNCompactSpace_of_union_isCompact
          (show ({x₀}ᶜ : Set X) ∪ {x₀} = univ by simp) isCompact_singleton (h2 x₀)
    have hX_cl : IsClosed (range (evalMap (univ : Set C(X, ℕ)))) :=
      ((isECompact_tfae hcrX).out 1 3).mp hX_N
    have hvX_surj : Function.Surjective vX.emb := by
      rintro ⟨p, hp⟩
      rw [genExtensionCarrier_def, hX_cl.closure_eq] at hp
      obtain ⟨x, hx⟩ := hp
      exact ⟨x, Subtype.ext hx⟩
    let φX : X ≃ₜ vX.carrier := vX.isEmbedding.toHomeomorphOfSurjective hvX_surj
    have _ : ZeroDimensionalSpace vY.carrier :=
      ((isECompletelyRegular_nat_iff_zeroDimensional_and_t1 _).mp hvY.1.isECompletelyRegular).1
    have _ : T1Space vY.carrier :=
      ((isECompletelyRegular_nat_iff_zeroDimensional_and_t1 _).mp hvY.1.isECompletelyRegular).2
    let fEmb : C(Y, vX.carrier) :=
      ⟨fun y ↦ vX.emb (f y), vX.continuous_emb.comp f.continuous⟩
    obtain ⟨ftilde, hftilde, _⟩ := hvY.existsUnique_continuousMap_of_isECompact hvX.1 fEmb
    let g : C(vY.carrier, X) :=
      ⟨fun q ↦ φX.symm (ftilde q), φX.symm.continuous.comp ftilde.continuous⟩
    have hg_emb : ∀ y : Y, g (vY.emb y) = f y := fun y ↦ by
      change φX.symm (ftilde (vY.emb y)) = f y
      rw [hftilde y]
      exact φX.symm_apply_apply (f y)
    have hvY_surj : Function.Surjective vY.emb := by
      intro p
      by_contra hp_not
      let x₀ : X := g p
      let W : Set vY.carrier := g ⁻¹' ({x₀}ᶜ : Set X) ∪ vY.emb '' (f ⁻¹' {x₀})
      have _ : ZeroDimensionalSpace W := zeroDimensionalSpace_subtype W
      have h1_N : IsNCompactSpace ↥(g ⁻¹' ({x₀}ᶜ : Set X)) := hvY.1.preimage g (h2 x₀)
      have h2_comp : IsCompact (vY.emb '' (f ⁻¹' {x₀})) :=
        (hfib x₀).image vY.continuous_emb
      let eSub : ↥(g ⁻¹' ({x₀}ᶜ : Set X)) ≃ₜ {q : W | q.1 ∈ g ⁻¹' ({x₀}ᶜ : Set X)} :=
        { toFun := fun z ↦ ⟨⟨z.1, Or.inl z.2⟩, z.2⟩
          invFun := fun q ↦ ⟨q.1.1, q.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          continuous_toFun :=
            Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _
          continuous_invFun :=
            Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _ }
      have hW_N : IsNCompactSpace W :=
        isNCompactSpace_of_union_isCompact
          (S := {q : W | q.1 ∈ g ⁻¹' ({x₀}ᶜ : Set X)})
          (K := {q : W | q.1 ∈ vY.emb '' (f ⁻¹' {x₀})})
          (by ext q; simp only [mem_union, mem_ofPred_eq, mem_univ, iff_true]; exact q.2)
          (IsInducing.subtypeVal.isCompact_iff.mpr <| by
            convert h2_comp using 1
            ext z; simp only [mem_image, Subtype.exists, mem_ofPred_eq, exists_and_right,
              exists_eq_right]
            exact ⟨fun ⟨_, hzK⟩ ↦ hzK, fun hzK ↦ ⟨Or.inr hzK, hzK⟩⟩)
          (h1_N.of_isClosedEmbedding eSub.symm.isClosedEmbedding)
      have hrange_W : range vY.emb ⊆ W := by
        rintro _ ⟨y, rfl⟩
        by_cases hfy : f y = x₀
        · exact Or.inr ⟨y, hfy, rfl⟩
        · exact Or.inl (by change g (vY.emb y) ≠ x₀; rw [hg_emb]; exact hfy)
      have hdense_W : DenseRange (Subtype.val : W → vY.carrier) := by
        rw [denseRange_iff_closure_range, Subtype.range_val, ← univ_subset_iff,
          ← vY.denseRange_emb.closure_range]
        exact closure_mono hrange_W
      have hdenseEmb_W : IsDenseEmbedding (Subtype.val : W → vY.carrier) :=
        ⟨⟨IsEmbedding.subtypeVal.isInducing, hdense_W⟩, Subtype.val_injective⟩
      have hex_ext : ∀ φ : C(W, ℕ), ∃ φtilde : C(vY.carrier, ℕ), ∀ w : W, φtilde w.1 = φ w := by
        intro φ
        let embW : C(Y, W) :=
          ⟨fun y ↦ ⟨vY.emb y, hrange_W ⟨y, rfl⟩⟩, Continuous.subtype_mk vY.continuous_emb _⟩
        obtain ⟨φtilde, hφtilde⟩ := hvY.2 (φ.comp embW)
        refine ⟨φtilde, fun w ↦ ?_⟩
        have hcl_eq : IsClosed {z : W | φtilde z.1 = φ z} :=
          isClosed_eq (φtilde.continuous.comp continuous_subtype_val) φ.continuous
        have hw_mem : w ∈ closure {z : W | φtilde z.1 = φ z} := by
          rw [mem_closure_iff]; intro U hUo hwU
          obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
          obtain ⟨_, hyV, y, rfl⟩ :=
            mem_closure_iff.mp (vY.denseRange_emb w.1) V hVo hwU
          exact ⟨embW y, hyV, hφtilde y⟩
        rwa [hcl_eq.closure_eq] at hw_mem
      have htfae12 :=
        (isECompact_tfae ((isECompletelyRegular_nat_iff_zeroDimensional_and_t1 W).mpr
          ⟨inferInstance, inferInstance⟩)).out 1 2
      have hsurj_W : Function.Surjective (Subtype.val : W → vY.carrier) :=
        htfae12.mp hW_N vY.carrier Subtype.val hdenseEmb_W hex_ext
      obtain ⟨w, hw⟩ := hsurj_W p
      have hpW : p ∈ W := hw ▸ w.2
      rcases hpW with hpg | ⟨y, _, hyp⟩
      · exact hpg rfl
      · exact hp_not ⟨y, hyp⟩
    have hY_cl : IsClosed (range (evalMap (univ : Set C(Y, ℕ)))) := by
      have heq :
          range (evalMap (univ : Set C(Y, ℕ))) = genExtensionCarrier (univ : Set C(Y, ℕ)) := by
        ext t; refine ⟨fun ⟨y, hy⟩ ↦ subset_closure ⟨y, hy⟩, fun ht ↦ ?_⟩
        obtain ⟨y, hy⟩ := hvY_surj ⟨t, ht⟩
        exact ⟨y, congrArg Subtype.val hy⟩
      rw [heq, genExtensionCarrier_def]
      exact isClosed_closure
    have htfae13 := (isECompact_tfae hcrY).out 1 3
    exact htfae13.mpr hY_cl
  tfae_have 3 → 4 := fun h3 Y _ _ _ f hsurj hinj ↦
    h3 Y f hsurj fun x ↦ (Set.subsingleton_singleton.preimage hinj).isCompact
  tfae_have 4 → 1 := fun h4 S ↦ by
    have _ : ZeroDimensionalSpace S := zeroDimensionalSpace_subtype S
    have _ : ZeroDimensionalSpace ↥(Sᶜ : Set X) := zeroDimensionalSpace_subtype Sᶜ
    have _ : ZeroDimensionalSpace (↥S ⊕ ↥(Sᶜ : Set X)) := zeroDimensionalSpace_sum
    let f : C(↥S ⊕ ↥(Sᶜ : Set X), X) :=
      ⟨Sum.elim Subtype.val Subtype.val,
        Continuous.sumElim continuous_subtype_val continuous_subtype_val⟩
    have hY_N : IsNCompactSpace (↥S ⊕ ↥(Sᶜ : Set X)) := h4 (↥S ⊕ ↥(Sᶜ : Set X)) f
      (fun x ↦ by
        by_cases hx : x ∈ S
        · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
        · exact ⟨Sum.inr ⟨x, hx⟩, rfl⟩)
      (fun a b hab ↦ by
        cases a with
        | inl a =>
          cases b with
          | inl b => exact congrArg Sum.inl (Subtype.ext hab)
          | inr b =>
            have hab' : a.1 = b.1 := hab
            exact False.elim (b.2 (hab' ▸ a.2))
        | inr a =>
          cases b with
          | inl b =>
            have hab' : a.1 = b.1 := hab
            exact False.elim (a.2 (hab' ▸ b.2))
          | inr b => exact congrArg Sum.inr (Subtype.ext hab))
    exact hY_N.of_isClosedEmbedding isClosedEmbedding_sum_inl
  tfae_finish

private theorem isClosedEmbedding_sum_inr {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] :
    IsClosedEmbedding (Sum.inr : B → A ⊕ B) :=
  IsClosedEmbedding.of_continuous_injective_isClosedMap continuous_inr Sum.inr_injective
    (isClosedMap_inr (X := A) (Y := B))

private def FinerCarrier (X : Type u) : Type u := X

private def IsolatedPoint (X : Type u) (_ : X) : Type u := X

private noncomputable def finerIsolatedEquiv {X : Type u} (x₀ : X) :
    ↥({x₀} : Set X) ⊕ ↥({x₀}ᶜ : Set X) ≃ IsolatedPoint X x₀ := by
  classical
  exact Equiv.Set.sumCompl ({x₀} : Set X)

private noncomputable instance instTopIsolatedPoint {X : Type u} [TopologicalSpace X] (x₀ : X) :
    TopologicalSpace (IsolatedPoint X x₀) :=
  TopologicalSpace.coinduced (finerIsolatedEquiv x₀) inferInstance

private noncomputable def finerIsolatedHomeomorph {X : Type u} [TopologicalSpace X] (x₀ : X) :
    (↥({x₀} : Set X) ⊕ ↥({x₀}ᶜ : Set X)) ≃ₜ IsolatedPoint X x₀ where
  toEquiv := finerIsolatedEquiv x₀
  continuous_toFun := continuous_coinduced_rng
  continuous_invFun := continuous_coinduced_dom.mpr <| by
    convert (continuous_id : Continuous (id : ↥({x₀} : Set X) ⊕ ↥({x₀}ᶜ : Set X) → _))
    ext z
    exact (finerIsolatedEquiv x₀).symm_apply_apply z

private theorem finerIsolatedTopology_le {X : Type u} [tX : TopologicalSpace X] (x₀ : X) :
    @LE.le (TopologicalSpace X) _ (instTopIsolatedPoint x₀) tX := by
  rw [← @continuous_id_iff_le X (instTopIsolatedPoint x₀) tX]
  refine continuous_coinduced_dom.mpr ?_
  convert (Continuous.sumElim continuous_subtype_val continuous_subtype_val :
    Continuous (Sum.elim Subtype.val Subtype.val :
      ↥({x₀} : Set X) ⊕ ↥({x₀}ᶜ : Set X) → X))
  ext z
  cases z <;> rfl

private theorem isRealcompactSpace_compl_singleton_of_finer
    {X : Type u} [tX : TopologicalSpace X] [T35Space X] (x₀ : X)
    (hfiner : ∀ (t : TopologicalSpace X), t ≤ tX → @T35Space X t → @IsRealcompactSpace X t) :
    IsRealcompactSpace ↥({x₀}ᶜ : Set X) := by
  have hle : @LE.le (TopologicalSpace X) _ (instTopIsolatedPoint x₀) tX :=
    finerIsolatedTopology_le x₀
  have _ : T35Space ↥({x₀} : Set X) := IsEmbedding.subtypeVal.t35Space
  have _ : T35Space ↥({x₀}ᶜ : Set X) := IsEmbedding.subtypeVal.t35Space
  have _ : T35Space (↥({x₀} : Set X) ⊕ ↥({x₀}ᶜ : Set X)) := t35Space_sum
  let he := finerIsolatedHomeomorph x₀
  have ht35 : T35Space (IsolatedPoint X x₀) :=
    Topology.IsEmbedding.t35Space he.symm.isEmbedding
  have ht_real : IsRealcompactSpace (IsolatedPoint X x₀) :=
    hfiner (instTopIsolatedPoint x₀) hle ht35
  have hsum_real : IsRealcompactSpace (↥({x₀} : Set X) ⊕ ↥({x₀}ᶜ : Set X)) :=
    IsRealcompactSpace.of_isClosedEmbedding ht_real he.isClosedEmbedding
  exact IsRealcompactSpace.of_isClosedEmbedding hsum_real isClosedEmbedding_sum_inr

private theorem isNCompactSpace_compl_singleton_of_finer
    {X : Type u} [tX : TopologicalSpace X] [ZeroDimensionalSpace X] (x₀ : X)
    (hfiner : ∀ (t : TopologicalSpace X),
      t ≤ tX → @ZeroDimensionalSpace X t → @IsNCompactSpace X t) :
    IsNCompactSpace ↥({x₀}ᶜ : Set X) := by
  have hle : @LE.le (TopologicalSpace X) _ (instTopIsolatedPoint x₀) tX :=
    finerIsolatedTopology_le x₀
  have _ : ZeroDimensionalSpace ↥({x₀} : Set X) := zeroDimensionalSpace_subtype _
  have _ : ZeroDimensionalSpace ↥({x₀}ᶜ : Set X) := zeroDimensionalSpace_subtype _
  have _ : ZeroDimensionalSpace (↥({x₀} : Set X) ⊕ ↥({x₀}ᶜ : Set X)) := zeroDimensionalSpace_sum
  let he := finerIsolatedHomeomorph x₀
  have htz : ZeroDimensionalSpace (IsolatedPoint X x₀) :=
    zeroDimensionalSpace_iff_forall_isOpen.mpr fun x U hUo hxU ↦ by
      obtain ⟨V, hVc, hxV, hVU⟩ :=
        exists_isClopen_mem_of_isOpen (hUo.preimage he.continuous) (he.apply_symm_apply x ▸ hxU)
      refine ⟨he '' V, ?_, ⟨he.symm x, hxV, he.apply_symm_apply x⟩, ?_⟩
      · exact ⟨he.isClosedMap _ hVc.isClosed, he.isOpenMap _ hVc.isOpen⟩
      · rintro _ ⟨y, hyV, rfl⟩; exact hVU hyV
  have ht_N : IsNCompactSpace (IsolatedPoint X x₀) :=
    hfiner (instTopIsolatedPoint x₀) hle htz
  have hsum_N : IsNCompactSpace (↥({x₀} : Set X) ⊕ ↥({x₀}ᶜ : Set X)) :=
    ht_N.of_isClosedEmbedding he.isClosedEmbedding
  exact hsum_N.of_isClosedEmbedding isClosedEmbedding_sum_inr

/-- **Corollary 6.13(i)** (in $\mathbf{ZF}$): a Tychonoff $T_1$ space $\langle X, \tau_X \rangle$
is hereditarily realcompact if and only if for every Tychonoff topology $\tau$ on $X$ finer than
$\tau_X$ (`τ ≤ τ_X` in Mathlib's order on `TopologicalSpace X`), $\langle X, \tau \rangle$ is
realcompact. -/
theorem isHereditarilyRealcompactSpace_iff_forall_le (X : Type u) [tX : TopologicalSpace X]
    [T35Space X] :
    IsHereditarilyRealcompactSpace X ↔
      ∀ (t : TopologicalSpace X), t ≤ tX → @T35Space X t → @IsRealcompactSpace X t := by
  have h14 : IsHereditarilyRealcompactSpace X ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [T35Space Y] (f : C(Y, X)),
        Function.Surjective f → Function.Injective f → IsRealcompactSpace Y :=
    (isHereditarilyRealcompactSpace_tfae X).out 1 4
  refine ⟨fun hher t hle ht35 ↦ ?_, fun hfiner ↦ ?_⟩
  · let idMap : @ContinuousMap (FinerCarrier X) X t tX :=
      @ContinuousMap.mk (FinerCarrier X) X t tX id (continuous_id_iff_le.mpr hle)
    exact @h14.mp hher (FinerCarrier X) t ht35 idMap
      Function.surjective_id Function.injective_id
  · exact ((isHereditarilyRealcompactSpace_tfae X).out 2 1).mp fun x₀ ↦
      isRealcompactSpace_compl_singleton_of_finer x₀ hfiner

/-- **Corollary 6.13(ii)** (in $\mathbf{ZF}$): a zero-dimensional $T_1$ space
$\langle X, \tau_X \rangle$ is hereditarily $\mathbb{N}$-compact if and only if for every
zero-dimensional topology $\tau$ on $X$ finer than $\tau_X$ (`τ ≤ τ_X` in Mathlib's order on
`TopologicalSpace X`), $\langle X, \tau \rangle$ is $\mathbb{N}$-compact. -/
theorem isHereditarilyNCompactSpace_iff_forall_le (X : Type u) [tX : TopologicalSpace X]
    [ZeroDimensionalSpace X] [instT1 : T1Space X] :
    IsHereditarilyNCompactSpace X ↔
      ∀ (t : TopologicalSpace X), t ≤ tX → @ZeroDimensionalSpace X t → @IsNCompactSpace X t := by
  have h14 : IsHereditarilyNCompactSpace X ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [ZeroDimensionalSpace Y] [T1Space Y] (f : C(Y, X)),
        Function.Surjective f → Function.Injective f → IsNCompactSpace Y :=
    (isHereditarilyNCompactSpace_tfae X).out 1 4
  refine ⟨fun hher t hle htz ↦ ?_, fun hfiner ↦ ?_⟩
  · have ht1 : @T1Space X t :=
      ⟨fun x ↦ (@isOpen_compl_iff X {x}).mp (hle _ (@isOpen_compl_singleton X tX instT1 x))⟩
    let idMap : @ContinuousMap (FinerCarrier X) X t tX :=
      @ContinuousMap.mk (FinerCarrier X) X t tX id (continuous_id_iff_le.mpr hle)
    exact @h14.mp hher (FinerCarrier X) t htz ht1 idMap
      Function.surjective_id Function.injective_id
  · exact ((isHereditarilyNCompactSpace_tfae X).out 2 1).mp fun x₀ ↦
      isNCompactSpace_compl_singleton_of_finer x₀ hfiner

end Papers.arxiv_2408_01461
