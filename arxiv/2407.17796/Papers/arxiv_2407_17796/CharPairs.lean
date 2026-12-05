module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murali K. Srinivasan, "Eigenbasis for a
   weighted adjacency matrix associated with the projective geometry $B_q(n)$",
   arXiv:2407.17796, https://arxiv.org/abs/2407.17796. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17796.InductiveOps

/-!
# Pair Isomorphisms for Nontrivial Isotypical Components $W(\chi)$

Formalizes the pair isomorphisms in Section 3 of Srinivasan (`arXiv:2407.17796v1`) for nontrivial
characters $\chi \in \mathcal{N}_q(n)$ and $X = X(\chi)$:
- `charSubspaceMap`: the canonical isomorphism $\lambda(\chi) : \mathbb{C}[B_q(X(\chi))]
  \xrightarrow{\sim} W(\chi)$ sending $Y \mapsto q^{-\dim Y} p(\chi)(\widehat{Y})$.
- `charSubspaceMap_upOp` and `charSubspaceMap_downOp`: $\lambda(\chi)$ is an isomorphism of pairs
  $(\mathbb{C}[B_q(X)], q U_X) \simeq (W(\chi), U_{n+1})$ and
  $(\mathbb{C}[B_q(X)], D_X) \simeq (W(\chi), D_{n+1})$.
- `charSubspaceMap_schubertVecEquiv_adjOp`: for $\chi \in \mathcal{N}_q(n + 1)$,
  $\lambda(\chi) \circ \mu(X(\chi))$ is an isomorphism of pairs
  $(\mathbb{C}[B_q(n)], q \mathcal{A}_n) \simeq (W(\chi), \mathcal{A}_{n+2})$.

## Main declarations

- `charSubspaceMap`, `range_charSubspaceMap`: linear isomorphism $\lambda(\chi) :
  \mathbb{C}[B_q(X(\chi))] \xrightarrow{\sim} W(\chi)$.
- `charSubspaceMap_upOp`, `charSubspaceMap_downOp`, `charSubspaceMap_projOp`: intertwining of
  up, down, and projection operators.
- `charSubspaceMap_schubertVecEquiv_adjOp`: intertwining of $q \mathcal{A}_n$ with
  $\mathcal{A}_{n+2}$ under $\lambda(\chi) \circ \mu(X(\chi))$.

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`), Section 3 (lines 849–919):
- Theorem 3.1: `range_charSubspaceMap`, `charSubspaceMap_upOp`,
  `charSubspaceMap_downOp`.
- Theorem 3.2: `charSubspaceMap_schubertVecEquiv_adjOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Papers.arxiv_2407_17796

section CharPairIsomorphisms

variable (F : Type*) [Field F] [Fintype F]

/-- The canonical linear map $\lambda(\chi) : \mathbb{C}[B_q(X(\chi))] \to \mathbb{C}[B_q(n + 1)]$
defined by $Y \mapsto q^{-\dim Y} p(\chi)(\widehat{Y})$. -/
noncomputable def charSubspaceMap {n : ℕ} (χ : NontrivialChar F n) :
    (Submodule F (uniqueHyperplaneOfChar F χ) → ℂ) →ₗ[ℂ]
      (Submodule F (Fin (n + 1) → F) → ℂ) where
  toFun v :=
    ∑ Y : Submodule F (uniqueHyperplaneOfChar F χ),
      (v Y * ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ)) •
        charProjOp F n χ.1 (stdVec F (liftHat F n (Y.map (uniqueHyperplaneOfChar F χ).subtype)))
  map_add' u v := by
    simp only [Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun Y _ ↦ ?_
    rw [smul_smul]
    congr 1
    ring

lemma charSubspaceMap_stdVecSub {n : ℕ} (χ : NontrivialChar F n)
    (Y : Submodule F (uniqueHyperplaneOfChar F χ)) :
    charSubspaceMap F χ (stdVecSub F (uniqueHyperplaneOfChar F χ) Y) =
      ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) •
        charProjOp F n χ.1
          (stdVec F (liftHat F n (Y.map (uniqueHyperplaneOfChar F χ).subtype))) := by
  rw [charSubspaceMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_eq_single Y]
  · simp [stdVecSub_apply_self]
  · intro Z _ hZY; simp [stdVecSub_apply_of_ne F _ hZY]
  · intro hm; exact absurd (Finset.mem_univ Y) hm

lemma vecSub_eq_sum_stdVecSub {n : ℕ} (X : Submodule F (Fin n → F))
    (v : Submodule F X → ℂ) :
    v = ∑ Y : Submodule F X, v Y • stdVecSub F X Y := by
  classical
  ext Z
  rw [Finset.sum_apply, Finset.sum_eq_single Z]
  · rw [Pi.smul_apply, smul_eq_mul, stdVecSub_apply_self, mul_one]
  · intro Y _ hYZ
    rw [Pi.smul_apply, smul_eq_mul, stdVecSub_apply_of_ne F X (Ne.symm hYZ), mul_zero]
  · intro hm; exact absurd (Finset.mem_univ Z) hm

/-- $\lambda(\chi)$ maps $\mathbb{C}[B_q(X(\chi))]$ isomorphically onto $W(\chi)$. -/
theorem range_charSubspaceMap {n : ℕ} (χ : NontrivialChar F n) :
    LinearMap.range (charSubspaceMap F χ) = isotypicSubmodule F n χ.1 ∧
      Function.Injective (charSubspaceMap F χ) := by
  classical
  let Xχ := uniqueHyperplaneOfChar F χ
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨le_antisymm ?_ ?_, fun u v h ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact Submodule.sum_mem _ fun Y _ ↦
      Submodule.smul_mem _ _ (charProjOp_mem_isotypicSubmodule F n χ.1 _)
  · intro w hw
    have hcard_ne : (Fintype.card (Fin n → F) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [show w = (Fintype.card (Fin n → F) : ℂ)⁻¹ • charProjOp F n χ.1 w by
      rw [charProjOp_eq_card_smul_of_mem F hw, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]]
    refine Submodule.smul_mem _ _ ?_
    rw [vec_eq_sum_stdVec F w, map_sum]
    refine Submodule.sum_mem _ fun W _ ↦ ?_
    by_cases hWn : W ≤ hyperplaneSubmodule F n
    · rw [hw.1 W hWn, zero_smul, map_zero]; exact zero_mem _
    · rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      let Z := intersectHyperplane F n W
      have horb : (⟨W, hWn⟩ : PartialSubspace F n) ∈
          MulAction.orbit (UnipotentGroup F n) (liftHatPartial F n Z) := by
        rw [orbit_partialSubspace_eq_equivClass, mem_partialEquivClass_iff,
          liftHatPartial_coe, intersectHyperplane_liftHat]
      obtain ⟨h, hh⟩ := horb
      have hh' : (h • liftHatPartial F n Z).1 = W := congr_arg Subtype.val hh
      rw [← hh', charProjOp_smul]
      refine Submodule.smul_mem _ _ ?_
      change charProjOp F n χ.1 (stdVec F (liftHat F n Z)) ∈ LinearMap.range (charSubspaceMap F χ)
      by_cases hp0 : charProjOp F n χ.1 (stdVec F (liftHat F n Z)) = 0
      · rw [hp0]; exact zero_mem _
      · have hZX : Z ≤ Xχ := (charProjOp_liftHat_ne_zero_iff_le F χ Z).mp hp0
        let Y : Submodule F Xχ := Z.comap Xχ.subtype
        have hYmap : Y.map Xχ.subtype = Z := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hZX]
        refine ⟨(((Fintype.card F : ℝ) ^ Module.finrank F Y : ℝ) : ℂ) • stdVecSub F Xχ Y, ?_⟩
        rw [map_smul, charSubspaceMap_stdVecSub, smul_smul, hYmap]
        have h1 : (((Fintype.card F : ℝ) ^ Module.finrank F Y : ℝ) : ℂ) *
            ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) = 1 := by
          push_cast
          rw [← mul_pow, mul_inv_cancel₀ hq_ne, one_pow]
        rw [h1, one_smul]
  · suffices h0 : ∀ u : Submodule F Xχ → ℂ, charSubspaceMap F χ u = 0 → u = 0 by
      exact sub_eq_zero.mp (h0 (u - v) (by rw [map_sub, h, sub_self]))
    intro u hu
    ext Y
    have hY_ne : charProjOp F n χ.1 (stdVec F (liftHat F n (Y.map Xχ.subtype))) ≠ 0 :=
      (charProjOp_liftHat_ne_zero_iff_le F χ _).mpr (by rintro _ ⟨y, _, rfl⟩; exact y.2)
    obtain ⟨W, hW⟩ := Function.ne_iff.mp hY_ne
    have hval := congr_fun hu W
    rw [charSubspaceMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.zero_apply] at hval
    rw [Finset.sum_eq_single Y] at hval
    · simp only [Pi.smul_apply, smul_eq_mul] at hval
      have hpow_ne : ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) ≠ 0 := by
        push_cast; exact pow_ne_zero _ (inv_ne_zero hq_ne)
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hval).resolve_right hW)).resolve_right hpow_ne
    · intro Z _ hZY
      have hmap_ne : Z.map Xχ.subtype ≠ Y.map Xχ.subtype := fun h ↦
        hZY (Submodule.map_injective_of_injective (Submodule.subtype_injective Xχ) h)
      have hdisj := Set.disjoint_left.mp (charProjOp_liftHat_disjoint F n χ.1 hmap_ne)
      have hzero : charProjOp F n χ.1 (stdVec F (liftHat F n (Z.map Xχ.subtype))) W = 0 := by
        by_contra hne0; exact hdisj hne0 hW
      simp [Xχ, hzero]
    · intro hm; exact absurd (Finset.mem_univ Y) hm

/-- Theorem 3.1(i): $\lambda(\chi)$ intertwines $q\,U_{X(\chi)}$ with
$U_{n+1}$. -/
theorem charSubspaceMap_upOp {n : ℕ} (χ : NontrivialChar F n)
    (v : Submodule F (uniqueHyperplaneOfChar F χ) → ℂ) :
    upOp F (n + 1) (charSubspaceMap F χ v) =
      charSubspaceMap F χ
        (((Fintype.card F : ℝ) : ℂ) • upOpSub F (uniqueHyperplaneOfChar F χ) v) := by
  classical
  let Xχ := uniqueHyperplaneOfChar F χ
  rw [vecSub_eq_sum_stdVecSub F Xχ v]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [charSubspaceMap_stdVecSub]
  let Yt := Y.map Xχ.subtype
  have hYdim : Module.finrank F Yt = Module.finrank F Y :=
    (Y.equivMapOfInjective Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq.symm
  have hup_hat : upOp F (n + 1) (stdVec F (liftHat F n Yt)) =
      ∑ T ∈ geomFilter F n (fun T ↦ Yt ≤ T ∧ Module.finrank F T = Module.finrank F Yt + 1),
        stdVec F (liftHat F n T) := by
    rw [upOp_stdVec]
    refine Finset.sum_bij (fun W hW ↦ intersectHyperplane F n W) ?_ ?_ ?_ ?_
    · intro W hW
      have hW' := (mem_geomFilter F).mp hW
      have hWn : ¬ (W ≤ hyperplaneSubmodule F n) := fun hle ↦
        liftHat_not_le_hyperplane F n Yt (hW'.1.trans hle)
      have := (finrank_intersectHyperplane F ⟨W, hWn⟩).1
      rw [finrank_liftHat] at hW'
      dsimp at this
      exact (mem_geomFilter F).mpr ⟨by
        rw [← intersectHyperplane_liftHat F n Yt]; exact Submodule.comap_mono hW'.1, by omega⟩
    · intro W₁ hW₁ W₂ hW₂ heq
      have hW₁' := (mem_geomFilter F).mp hW₁
      have hW₂' := (mem_geomFilter F).mp hW₂
      have hW₁n : ¬ (W₁ ≤ hyperplaneSubmodule F n) := fun hle ↦
        liftHat_not_le_hyperplane F n Yt (hW₁'.1.trans hle)
      have hW₂n : ¬ (W₂ ≤ hyperplaneSubmodule F n) := fun hle ↦
        liftHat_not_le_hyperplane F n Yt (hW₂'.1.trans hle)
      have hcov := biregular_cover_partialEquivClass F (X := liftHatPartial F n Yt)
        (Y := liftHatPartial F n (intersectHyperplane F n W₁))
        ((embedSubspace_le_iff_liftHat_le F _ _).mp (by
          rw [← intersectHyperplane_liftHat F n Yt]; exact Submodule.comap_mono hW₁'.1))
        (by
          have := (finrank_intersectHyperplane F ⟨W₁, hW₁n⟩).1
          rw [liftHatPartial_coe, liftHatPartial_coe, finrank_liftHat, finrank_liftHat] at *
          dsimp at this; omega)
      have hcard1 := hcov.2 (liftHatPartial F n Yt)
        (by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat])
      rw [Nat.card_eq_one_iff_unique] at hcard1
      obtain ⟨huniq, _⟩ := hcard1
      have h1 := @Subsingleton.elim _ huniq
        ⟨⟨W₁, hW₁n⟩,
          by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat],
          hW₁'.1, hW₁'.2⟩
        ⟨⟨W₂, hW₂n⟩,
          by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat]
             exact heq.symm,
          hW₂'.1, hW₂'.2⟩
      exact congr_arg Subtype.val (congr_arg Subtype.val h1)
    · intro T hT
      have hT' := (mem_geomFilter F).mp hT
      refine ⟨liftHat F n T, (mem_geomFilter F).mpr
        ⟨(embedSubspace_le_iff_liftHat_le F Yt T).mp hT'.1,
         by rw [finrank_liftHat, finrank_liftHat, hT'.2]⟩, intersectHyperplane_liftHat F n T⟩
    · intro W hW
      have hW' := (mem_geomFilter F).mp hW
      have hWn : ¬ (W ≤ hyperplaneSubmodule F n) := fun hle ↦
        liftHat_not_le_hyperplane F n Yt (hW'.1.trans hle)
      have hcov := biregular_cover_partialEquivClass F (X := liftHatPartial F n Yt)
        (Y := liftHatPartial F n (intersectHyperplane F n W))
        ((embedSubspace_le_iff_liftHat_le F _ _).mp (by
          rw [← intersectHyperplane_liftHat F n Yt]; exact Submodule.comap_mono hW'.1))
        (by
          have := (finrank_intersectHyperplane F ⟨W, hWn⟩).1
          rw [liftHatPartial_coe, liftHatPartial_coe, finrank_liftHat, finrank_liftHat] at *
          dsimp at this; omega)
      have hcard1 := hcov.2 (liftHatPartial F n Yt)
        (by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat])
      rw [Nat.card_eq_one_iff_unique] at hcard1
      obtain ⟨huniq, _⟩ := hcard1
      have h1 := @Subsingleton.elim _ huniq
        ⟨⟨W, hWn⟩,
          by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat],
          hW'.1, hW'.2⟩
        ⟨liftHatPartial F n (intersectHyperplane F n W),
          by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat],
          (embedSubspace_le_iff_liftHat_le F _ _).mp (by
            rw [← intersectHyperplane_liftHat F n Yt]; exact Submodule.comap_mono hW'.1),
          by have hdimW : Module.finrank F (intersectHyperplane F n W) = Module.finrank F W - 1 :=
               (finrank_intersectHyperplane F ⟨W, hWn⟩).1
             have hposW : 1 ≤ Module.finrank F W := finrank_partial_pos hWn
             rw [finrank_liftHat] at hW'
             change Module.finrank F (liftHat F n (intersectHyperplane F n W)) =
               Module.finrank F (liftHat F n Yt) + 1
             rw [finrank_liftHat, finrank_liftHat]
             omega⟩
      have hW_eq : W = liftHat F n (intersectHyperplane F n W) := by
        simpa [liftHatPartial_coe] using congr_arg (fun x ↦ x.1.1) h1
      conv_lhs => rw [hW_eq]
  have hcomm : upOp F (n + 1) (charProjOp F n χ.1 (stdVec F (liftHat F n Yt))) =
      charProjOp F n χ.1 (upOp F (n + 1) (stdVec F (liftHat F n Yt))) := by
    rw [charProjOp_def]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, ← unipotentVecOp_upOp_comm]
    congr 1
    rw [partialProjOp_eq_self F (fun W hW ↦ stdVec_apply_of_ne F fun h ↦
      liftHat_not_le_hyperplane F n Yt (by rw [← h]; exact hW)),
      partialProjOp_eq_self F fun W hW ↦ by
        rw [upOp_stdVec, Finset.sum_apply]
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        exact stdVec_apply_of_ne F fun h ↦
          liftHat_not_le_hyperplane F n Yt
            (((mem_geomFilter F).mp hU).1.trans (by rw [← h]; exact hW))]
  rw [map_smul, hcomm, hup_hat, map_sum, Finset.smul_sum]
  have hdrop :
      (∑ T ∈ geomFilter F n (fun T ↦ Yt ≤ T ∧ Module.finrank F T = Module.finrank F Yt + 1),
        ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) •
          charProjOp F n χ.1 (stdVec F (liftHat F n T))) =
      ∑ T ∈ geomFilter F n
          (fun T ↦ (Yt ≤ T ∧ Module.finrank F T = Module.finrank F Yt + 1) ∧ T ≤ Xχ),
        ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) •
          charProjOp F n χ.1 (stdVec F (liftHat F n T)) := by
    symm
    refine Finset.sum_subset (fun T hT ↦ (mem_geomFilter F).mpr ((mem_geomFilter F).mp hT).1) ?_
    intro T hT hnot
    have hp0 : charProjOp F n χ.1 (stdVec F (liftHat F n T)) = 0 := by
      by_contra hne
      exact hnot ((mem_geomFilter F).mpr
        ⟨(mem_geomFilter F).mp hT, (charProjOp_liftHat_ne_zero_iff_le F χ T).mp hne⟩)
    rw [hp0, smul_zero]
  rw [hdrop, upOpSub_stdVecSub, map_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
  symm
  refine Finset.sum_bij (fun (Z : Submodule F Xχ) _ ↦ Z.map Xχ.subtype) ?_ ?_ ?_ ?_
  · intro Z hZ
    have hZ' := mem_subFilter.mp hZ
    have hZdim : Module.finrank F (Submodule.map Xχ.subtype Z) = Module.finrank F Z :=
      (Z.equivMapOfInjective Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq.symm
    have hYdim' : Module.finrank F (Submodule.map Xχ.subtype Y) = Module.finrank F Y := hYdim
    exact (mem_geomFilter F).mpr
      ⟨⟨Submodule.map_mono hZ'.1, by rw [hZdim, hYdim']; exact hZ'.2⟩,
       by rintro _ ⟨y, _, rfl⟩; exact y.2⟩
  · intro Z₁ _ Z₂ _ h
    exact Submodule.map_injective_of_injective (Submodule.subtype_injective Xχ) h
  · intro T hT
    obtain ⟨hT', hTX⟩ := (mem_geomFilter F).mp hT
    let Z : Submodule F Xχ := T.comap Xχ.subtype
    have hZmap : Z.map Xχ.subtype = T := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hTX]
    have hZdim : Module.finrank F Z = Module.finrank F T := by
      rw [← hZmap]
      exact (Z.equivMapOfInjective Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq
    refine ⟨Z, mem_subFilter.mpr ⟨fun y hy ↦ hT'.1 (Submodule.mem_map_of_mem hy),
      by rw [hZdim, ← hYdim]; exact hT'.2⟩, hZmap⟩
  · intro Z hZ
    have hZ' := mem_subFilter.mp hZ
    rw [charSubspaceMap_stdVecSub, smul_smul, smul_smul, smul_smul, hZ'.2]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp
    ring

/-- Theorem 3.1(ii): $\lambda(\chi)$ intertwines $D_{X(\chi)}$ with
$D_{n+1}$. -/
theorem charSubspaceMap_downOp {n : ℕ} (χ : NontrivialChar F n)
    (v : Submodule F (uniqueHyperplaneOfChar F χ) → ℂ) :
    downOp F (n + 1) (charSubspaceMap F χ v) =
      charSubspaceMap F χ (downOpSub F (uniqueHyperplaneOfChar F χ) v) := by
  classical
  let Xχ := uniqueHyperplaneOfChar F χ
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [vecSub_eq_sum_stdVecSub F Xχ v, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, charSubspaceMap_stdVecSub, map_smul,
    downOpSub_stdVecSub, map_sum, Finset.smul_sum]
  let Yt := Y.map Xχ.subtype
  have hYdim : Module.finrank F Yt = Module.finrank F Y :=
    (Y.equivMapOfInjective Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq.symm
  have hYt_le : Yt ≤ Xχ := by rintro _ ⟨y, _, rfl⟩; exact y.2
  have hcomm : downOp F (n + 1) (charProjOp F n χ.1 (stdVec F (liftHat F n Yt))) =
      charProjOp F n χ.1 (downOp F (n + 1) (stdVec F (liftHat F n Yt))) := by
    have hsum_op : ∀ u : Submodule F (Fin (n + 1) → F) → ℂ,
        downOp F (n + 1) u = ∑ k ∈ Finset.range (n + 2), downLevelOp F (n + 1) k u :=
      fun u ↦ by rw [downOp_def, LinearMap.sum_apply]
    have hchar_comm : ∀ (k : ℕ) (u : Submodule F (Fin (n + 1) → F) → ℂ),
        downLevelOp F (n + 1) k (charProjOp F n χ.1 u) =
          charProjOp F n χ.1 (downLevelOp F (n + 1) k u) := fun k u ↦ by
      rw [charProjOp_def]
      simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
        map_sum, map_smul]
      have hcomm_proj :
          (∑ g : UnipotentGroup F n,
            star (χ.1 ((unipotentIso F n).symm g).toAdd) •
              unipotentVecOp F n g (downLevelOp F (n + 1) k (partialProjOp F n u))) =
          ∑ g : UnipotentGroup F n,
            star (χ.1 ((unipotentIso F n).symm g).toAdd) •
              unipotentVecOp F n g (partialProjOp F n (downLevelOp F (n + 1) k u)) := by
        ext W
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        by_cases hWn : W ≤ hyperplaneSubmodule F n
        · have hfix : ∀ g : UnipotentGroup F n, g⁻¹ • W = W := fun g ↦
            smul_sub_hyperplane_eq F g⁻¹ hWn
          have hlhs_const : ∀ g : UnipotentGroup F n,
              unipotentVecOp F n g (downLevelOp F (n + 1) k (partialProjOp F n u)) W =
                downLevelOp F (n + 1) k (partialProjOp F n u) W := fun g ↦ by
            rw [unipotentVecOp_apply, hfix g]
          have hrhs0 : ∀ g : UnipotentGroup F n,
              unipotentVecOp F n g (partialProjOp F n (downLevelOp F (n + 1) k u)) W = 0 :=
            fun g ↦ by
              rw [unipotentVecOp_apply, hfix g, partialProjOp_apply_of_le F _ hWn]
          simp_rw [hlhs_const, hrhs0, mul_zero, Finset.sum_const_zero, ← Finset.sum_mul]
          have hchar0 : ∑ g : UnipotentGroup F n,
              star (χ.1 ((unipotentIso F n).symm g).toAdd) = 0 := by
            rw [← star_sum]
            have h0 : ∑ g : UnipotentGroup F n, χ.1 ((unipotentIso F n).symm g).toAdd = 0 := by
              refine (Fintype.sum_equiv
                ((unipotentIso F n).symm.toEquiv.trans Multiplicative.toAdd)
                _ _ fun _ ↦ rfl).trans ?_
              exact AddChar.sum_eq_zero_of_ne_one χ.2
            rw [h0, star_zero]
          rw [hchar0, zero_mul]
        · refine Finset.sum_congr rfl fun g _ ↦ ?_
          have hgn : ¬ (g⁻¹ • W ≤ hyperplaneSubmodule F n) :=
            (smul_not_le_hyperplane_iff F g⁻¹ W).mpr hWn
          congr 1
          rw [unipotentVecOp_apply, unipotentVecOp_apply, partialProjOp_apply_of_not_le F _ hgn,
            downLevelOp_apply, downLevelOp_apply]
          split_ifs with hWk
          · refine Finset.sum_congr rfl fun X hX ↦ ?_
            have hX' := (mem_geomFilter F).mp hX
            have hXn : ¬ (X ≤ hyperplaneSubmodule F n) := fun hle ↦ hgn (hX'.1.trans hle)
            rw [partialProjOp_apply_of_not_le F _ hXn]
          · rfl
      simp_rw [← unipotentVecOp_downLevelOp_comm]
      rw [← hcomm_proj]
    rw [hsum_op, hsum_op, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ hchar_comm k _
  rw [hcomm, downOp_stdVec, map_sum, Finset.smul_sum]
  have hproj_down : ∀ W ∈ geomFilter F (n + 1)
      (fun W ↦ W ≤ liftHat F n Yt ∧ Module.finrank F (liftHat F n Yt) = Module.finrank F W + 1),
      charProjOp F n χ.1 (stdVec F W) =
        if ¬ (W ≤ hyperplaneSubmodule F n) then
          charProjOp F n χ.1 (stdVec F (liftHat F n (intersectHyperplane F n W)))
        else 0 := fun W hW ↦ by
    have hW' := (mem_geomFilter F).mp hW
    split_ifs with hWn
    · have h0 : partialProjOp F n (stdVec F W) = 0 := by
        ext Y
        by_cases hYn : Y ≤ hyperplaneSubmodule F n
        · exact partialProjOp_apply_of_le F _ hYn
        · rw [partialProjOp_apply_of_not_le F _ hYn]
          exact stdVec_apply_of_ne F fun h ↦ hYn (h ▸ hWn)
      rw [charProjOp_def, LinearMap.comp_apply, h0, map_zero]
    · obtain ⟨g, hg⟩ := (orbit_partialSubspace_eq_equivClass F
        (liftHatPartial F n (intersectHyperplane F n W))).symm ▸
        (by
          rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat] :
          (⟨W, hWn⟩ : PartialSubspace F n) ∈
            partialEquivClass F n (liftHatPartial F n (intersectHyperplane F n W)))
      have hg' : (g • liftHatPartial F n (intersectHyperplane F n W)).1 = W :=
        congr_arg Subtype.val hg
      conv_lhs => rw [← hg']
      rw [charProjOp_smul, liftHatPartial_coe]
      let a := ((unipotentIso F n).symm g).toAdd
      have ha_eq : g = unipotentIso F n (Multiplicative.ofAdd a) := by simp [a]
      have ha_mem : a ∈ Yt := by
        have hact : unipotentActionLin F n g (Pi.single (Fin.last n) 1) = Fin.snoc a 1 := by
          rw [ha_eq, show Pi.single (Fin.last n) (1 : F) =
            (Fin.snoc (0 : Fin n → F) 1 : Fin (n + 1) → F) by
              ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Pi.single_eq_of_ne],
            unipotentIso_mulVec_snoc, one_smul, zero_add]
        have hsnoc_mem : Fin.snoc a 1 ∈ liftHat F n Yt := by
          apply hW'.1
          rw [← hg', unipotent_smul_partial_coe, unipotent_smul_sub_def, Submodule.mem_map]
          exact ⟨_, Submodule.mem_sup_right (Submodule.mem_span_singleton_self _), hact⟩
        have hemb_mem : embedHyperplane F n a ∈ liftHat F n Yt := by
          have hdiff : embedHyperplane F n a = Fin.snoc a (1 : F) - Pi.single (Fin.last n) 1 := by
            ext i; refine Fin.lastCases ?_ ?_ i <;> simp [Pi.single_eq_of_ne]
          rw [hdiff]
          exact (liftHat F n Yt).sub_mem hsnoc_mem
            (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
        have hcomap : a ∈ intersectHyperplane F n (liftHat F n Yt) := hemb_mem
        rwa [intersectHyperplane_liftHat] at hcomap
      have hχa : χ.1 (-a) = 1 := by
        have hall := (charProjOp_liftHat_ne_zero_iff F n χ.1 Yt).mp
          ((charProjOp_liftHat_ne_zero_iff_le F χ Yt).mpr hYt_le)
        exact hall (-a) (Yt.neg_mem ha_mem)
      have hstar1 : star (χ.1 ((unipotentIso F n).symm g⁻¹).toAdd) = 1 := by
        rw [iso_symm_toAdd_inv]
        change star (χ.1 (-a)) = 1
        rw [hχa, star_one]
      rw [hstar1, one_smul]
  have hfib_sum :
      (∑ W ∈ geomFilter F (n + 1)
          (fun W ↦ W ≤ liftHat F n Yt ∧ Module.finrank F (liftHat F n Yt) = Module.finrank F W + 1),
        ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) •
          charProjOp F n χ.1 (stdVec F W)) =
      ∑ T ∈ geomFilter F n (fun T ↦ T ≤ Yt ∧ Module.finrank F Yt = Module.finrank F T + 1),
        ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) •
          (((Fintype.card F : ℝ) : ℂ) • charProjOp F n χ.1 (stdVec F (liftHat F n T))) := by
    rw [← Finset.smul_sum, Finset.sum_congr rfl hproj_down, Finset.smul_sum]
    simp only [smul_ite, smul_zero]
    rw [← Finset.sum_filter]
    have hmaps : ∀ W ∈ (geomFilter F (n + 1)
        (fun W ↦ W ≤ liftHat F n Yt ∧
          Module.finrank F (liftHat F n Yt) = Module.finrank F W + 1)).filter
        (fun W ↦ ¬ (W ≤ hyperplaneSubmodule F n)),
        intersectHyperplane F n W ∈
          geomFilter F n (fun T ↦ T ≤ Yt ∧ Module.finrank F Yt = Module.finrank F T + 1) := by
      intro W hW
      obtain ⟨hW', hWn⟩ := Finset.mem_filter.mp hW
      have hW'' := (mem_geomFilter F).mp hW'
      have hdim_int : Module.finrank F (intersectHyperplane F n W) = Module.finrank F W - 1 :=
        (finrank_intersectHyperplane F ⟨W, hWn⟩).1
      have hposW : 1 ≤ Module.finrank F W := finrank_partial_pos hWn
      rw [finrank_liftHat] at hW''
      exact (mem_geomFilter F).mpr ⟨by
        rw [← intersectHyperplane_liftHat F n Yt]; exact Submodule.comap_mono hW''.1, by omega⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hT' := (mem_geomFilter F).mp hT
    have hcov := biregular_cover_partialEquivClass F (X := liftHatPartial F n T)
      (Y := liftHatPartial F n Yt) ((embedSubspace_le_iff_liftHat_le F T Yt).mp hT'.1)
      (by rw [liftHatPartial_coe, liftHatPartial_coe, finrank_liftHat, finrank_liftHat, hT'.2])
    have hcardq := hcov.1 (liftHatPartial F n Yt)
      (by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat])
    have hbij : {W : Submodule F (Fin (n + 1) → F) //
        (W ∈ (geomFilter F (n + 1)
          (fun W ↦ W ≤ liftHat F n Yt ∧
            Module.finrank F (liftHat F n Yt) = Module.finrank F W + 1)).filter
          (fun W ↦ ¬ (W ≤ hyperplaneSubmodule F n))) ∧ intersectHyperplane F n W = T} ≃
        {X' : PartialSubspace F n // X' ∈ partialEquivClass F n (liftHatPartial F n T) ∧
          X'.1 ≤ (liftHatPartial F n Yt).1 ∧
          Module.finrank F (liftHatPartial F n Yt).1 = Module.finrank F X'.1 + 1} :=
      ⟨fun ⟨W, hW, hWT⟩ ↦ by
        obtain ⟨hW', hWn⟩ := Finset.mem_filter.mp hW
        have hW'' := (mem_geomFilter F).mp hW'
        exact ⟨⟨W, hWn⟩,
          by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat]
             exact hWT,
          hW''.1, hW''.2⟩,
       fun ⟨X', hX'mem, hX'le, hX'dim⟩ ↦
        ⟨X'.1, Finset.mem_filter.mpr ⟨(mem_geomFilter F).mpr ⟨hX'le, hX'dim⟩, X'.2⟩,
         by rwa [mem_partialEquivClass_iff, liftHatPartial_coe,
           intersectHyperplane_liftHat] at hX'mem⟩,
       fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
    have hconst : ∀ i ∈ ((geomFilter F (n + 1)
        (fun W ↦ W ≤ liftHat F n Yt ∧
          Module.finrank F (liftHat F n Yt) = Module.finrank F W + 1)).filter
        (fun W ↦ ¬ (W ≤ hyperplaneSubmodule F n))).filter
        (fun W ↦ intersectHyperplane F n W = T),
        ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) •
          charProjOp F n χ.1 (stdVec F (liftHat F n (intersectHyperplane F n i))) =
        ((((Fintype.card F : ℝ)⁻¹) ^ Module.finrank F Y : ℝ) : ℂ) •
          charProjOp F n χ.1 (stdVec F (liftHat F n T)) := fun i hi ↦ by
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← smul_eq_mul, smul_comm]
    congr 2
    push_cast
    congr 1
    rw [(Fintype.card_coe _).symm,
      Fintype.card_congr ((Equiv.subtypeEquivRight (fun _ ↦ Finset.mem_filter)).trans hbij),
      ← Nat.card_eq_fintype_card, hcardq]
  rw [hfib_sum, Finset.smul_sum]
  symm
  refine Finset.sum_bij (fun (Z : Submodule F Xχ) _ ↦ Z.map Xχ.subtype) ?_ ?_ ?_ ?_
  · intro Z hZ
    have hZ' := mem_subFilter.mp hZ
    have hZdim : Module.finrank F (Submodule.map (uniqueHyperplaneOfChar F χ).subtype Z) =
        Module.finrank F Z :=
      (Z.equivMapOfInjective Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq.symm
    have hYdim' : Module.finrank F (Submodule.map (uniqueHyperplaneOfChar F χ).subtype Y) =
        Module.finrank F Y := hYdim
    exact (mem_geomFilter F).mpr ⟨Submodule.map_mono hZ'.1, by rw [hZdim, hYdim']; exact hZ'.2⟩
  · intro Z₁ _ Z₂ _ h
    exact Submodule.map_injective_of_injective (Submodule.subtype_injective Xχ) h
  · intro T hT
    have hT' := (mem_geomFilter F).mp hT
    have hTX : T ≤ Xχ := hT'.1.trans hYt_le
    let Z : Submodule F Xχ := T.comap Xχ.subtype
    have hZmap : Z.map Xχ.subtype = T := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right hTX]
    have hZdim : Module.finrank F Z = Module.finrank F T := by
      rw [← hZmap]
      exact (Z.equivMapOfInjective Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq
    have hT'' := hT'
    rw [← hZmap] at hT''
    refine ⟨Z, mem_subFilter.mpr ⟨fun y hy ↦ by
      obtain ⟨w, hw, hwy⟩ := hT''.1 (Submodule.mem_map_of_mem hy)
      rwa [← Submodule.subtype_injective Xχ hwy],
      by rw [hZdim, ← hYdim]; omega⟩, hZmap⟩
  · intro Z hZ
    have hZ' := mem_subFilter.mp hZ
    rw [charSubspaceMap_stdVecSub, smul_smul, smul_smul, smul_smul, hZ'.2]
    congr 1
    push_cast
    rw [pow_succ]
    field_simp

lemma charSubspaceMap_projOp {n k : ℕ} (χ : NontrivialChar F n)
    (v : Submodule F (uniqueHyperplaneOfChar F χ) → ℂ) :
    projOp F (n + 1) (k + 1) (charSubspaceMap F χ v) =
      charSubspaceMap F χ (projOpSub F (uniqueHyperplaneOfChar F χ) k v) := by
  classical
  let Xχ := uniqueHyperplaneOfChar F χ
  rw [vecSub_eq_sum_stdVecSub F Xχ v, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun Y _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul, charSubspaceMap_stdVecSub, map_smul,
    projOpSub_stdVecSub]
  congr 1
  let Yt := Y.map Xχ.subtype
  have hYdim : Module.finrank F Yt = Module.finrank F Y :=
    (Y.equivMapOfInjective Xχ.subtype (Submodule.subtype_injective Xχ)).finrank_eq.symm
  split_ifs with hYk
  · rw [charSubspaceMap_stdVecSub]
    ext W
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, projOp_apply]
    split_ifs with hWk
    · rfl
    · symm
      rw [← liftHatPartial_coe, charProjOp_stdVec_partial,
        Finset.sum_apply, Finset.sum_eq_zero, mul_zero]
      intro g _
      have hgdim : Module.finrank F (g • liftHatPartial F n Yt).1 = k + 1 := by
        rw [finrank_smul_partialSubspace, liftHatPartial_coe, finrank_liftHat, hYdim, hYk]
      rw [Pi.smul_apply, smul_eq_mul,
        stdVec_apply_of_ne F (X := (g • liftHatPartial F n Yt).1)
          (fun h ↦ hWk (by rw [h]; exact hgdim)), mul_zero]
  · rw [map_zero]
    ext W
    rw [Pi.smul_apply, smul_eq_mul, projOp_apply, Pi.zero_apply]
    split_ifs with hWk
    · rw [← liftHatPartial_coe, charProjOp_stdVec_partial,
        Finset.sum_apply, Finset.sum_eq_zero, mul_zero]
      intro g _
      have hgdim : Module.finrank F (g • liftHatPartial F n Yt).1 ≠ k + 1 := by
        intro h
        rw [finrank_smul_partialSubspace, liftHatPartial_coe, finrank_liftHat] at h
        rw [hYdim] at h
        have hYeq : Module.finrank F Y = k := by omega
        exact hYk (by convert hYeq)
      rw [Pi.smul_apply, smul_eq_mul,
        stdVec_apply_of_ne F (X := (g • liftHatPartial F n Yt).1)
          (fun h ↦ hgdim (h ▸ hWk)), mul_zero]
    · simp

private lemma downLevelOp_succ_eq_projOp_comp_downOp (m k : ℕ)
    (u : Submodule F (Fin m → F) → ℂ) :
    downLevelOp F m (k + 1) u = projOp F m k (downOp F m u) := by
  ext W
  rw [downLevelOp_apply, projOp_apply]
  by_cases hWk : Module.finrank F W = k
  · simp only [hWk, ↓reduceIte]
    conv_lhs => rw [vec_eq_sum_stdVec F u]
    conv_rhs => rw [vec_eq_sum_stdVec F u]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [← Finset.mul_sum, downOp_stdVec, Finset.sum_apply]
    congr 1
    by_cases hWX : W ≤ X ∧ Module.finrank F X = k + 1
    · rw [Finset.sum_eq_single X, Finset.sum_eq_single W]
      · simp [stdVec_apply_self]
      · intro Z _ hZW; exact stdVec_apply_of_ne F (Ne.symm hZW)
      · intro hm; exact absurd ((mem_geomFilter F).mpr ⟨hWX.1, by omega⟩) hm
      · intro Y _ hYX; exact stdVec_apply_of_ne F hYX
      · intro hm; exact absurd ((mem_geomFilter F).mpr hWX) hm
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro Z hZ
        have hZ' := (mem_geomFilter F).mp hZ
        exact stdVec_apply_of_ne F fun h ↦ hWX ⟨h ▸ hZ'.1, by rw [← h, hWk] at hZ'; omega⟩
      · intro Y hY
        have hY' := (mem_geomFilter F).mp hY
        exact stdVec_apply_of_ne F fun h ↦ hWX (h ▸ hY')
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hWk)]
    split_ifs with h1
    · omega
    · rfl

private lemma downLevelOpSub_succ_eq_projOpSub_comp_downOpSub {n : ℕ}
    (X : Submodule F (Fin n → F)) (k : ℕ) (u : Submodule F X → ℂ) :
    downLevelOpSub F X (k + 1) u = projOpSub F X k (downOpSub F X u) := by
  ext W
  rw [downLevelOpSub_apply, projOpSub_apply]
  by_cases hWk : Module.finrank F W = k
  · simp only [hWk, ↓reduceIte]
    conv_lhs => rw [vecSub_eq_sum_stdVecSub F X u]
    conv_rhs => rw [vecSub_eq_sum_stdVecSub F X u]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_
    rw [← Finset.mul_sum, downOpSub_stdVecSub, Finset.sum_apply]
    congr 1
    by_cases hWZ : W ≤ Z ∧ Module.finrank F Z = k + 1
    · rw [Finset.sum_eq_single Z, Finset.sum_eq_single W]
      · simp [stdVecSub_apply_self]
      · intro Y _ hYW; exact stdVecSub_apply_of_ne F X (Ne.symm hYW)
      · intro hm; exact absurd (mem_subFilter.mpr ⟨hWZ.1, by omega⟩) hm
      · intro Y _ hYZ; exact stdVecSub_apply_of_ne F X hYZ
      · intro hm; exact absurd (mem_subFilter.mpr hWZ) hm
    · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro Y hY
        have hY' := mem_subFilter.mp hY
        exact stdVecSub_apply_of_ne F X fun h ↦ hWZ ⟨h ▸ hY'.1, by rw [← h, hWk] at hY'; omega⟩
      · intro Y hY
        have hY' := mem_subFilter.mp hY
        exact stdVecSub_apply_of_ne F X fun h ↦ hWZ (h ▸ hY')
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hWk)]
    split_ifs with h1
    · omega
    · rfl

lemma charSubspaceMap_downLevelOp {n k : ℕ} (χ : NontrivialChar F n)
    (v : Submodule F (uniqueHyperplaneOfChar F χ) → ℂ) :
    downLevelOp F (n + 1) (k + 2) (charSubspaceMap F χ v) =
      charSubspaceMap F χ (downLevelOpSub F (uniqueHyperplaneOfChar F χ) (k + 1) v) := by
  rw [downLevelOp_succ_eq_projOp_comp_downOp, charSubspaceMap_downOp, charSubspaceMap_projOp,
    ← downLevelOpSub_succ_eq_projOpSub_comp_downOpSub]

/-- Theorem 3.2: for $\chi \in \mathcal{N}_q(n + 1)$ and $X = X(\chi)$,
$\lambda(\chi) \circ \mu(X)$ intertwines $q\,\mathcal{A}_n$ with $\mathcal{A}_{n+2}$. -/
theorem charSubspaceMap_schubertVecEquiv_adjOp {n : ℕ} (χ : NontrivialChar F (n + 1))
    (φ : ℝ) (v : Submodule F (Fin n → F) → ℂ) :
    adjOp F (n + 2) φ
        (charSubspaceMap F χ
          (schubertVecEquiv F (uniqueHyperplaneOfChar F χ)
            (by simpa using (uniqueHyperplaneOfChar_spec F χ).1) v)) =
      charSubspaceMap F χ
        (schubertVecEquiv F (uniqueHyperplaneOfChar F χ)
          (by simpa using (uniqueHyperplaneOfChar_spec F χ).1)
          (((Fintype.card F : ℝ) : ℂ) • adjOp F n φ v)) := by
  let Xχ := uniqueHyperplaneOfChar F χ
  have hk : Module.finrank F Xχ = n := by simpa using (uniqueHyperplaneOfChar_spec F χ).1
  let w := schubertVecEquiv F Xχ hk v
  have hadj_sub :
      adjOpSub F Xχ φ w =
        upOpSub F Xχ w +
          ∑ k ∈ Finset.range n,
            ((φ * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • downLevelOpSub F Xχ (k + 1) w +
          ∑ k ∈ Finset.range (n + 1),
            (((φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) •
              projOpSub F Xχ k w := by
    have h1 := congr_arg (schubertVecEquiv F Xχ hk)
      (LinearMap.congr_fun (adjOp_eq_sum_operators F n φ) v)
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum,
      map_smul, schubertVecEquiv_adjOp, schubertVecEquiv_upOp, schubertVecEquiv_downLevelOp,
      schubertVecEquiv_projOp] at h1
    exact h1
  have hdown1 : downLevelOp F (n + 2) 1 (charSubspaceMap F χ w) = 0 := by
    rw [downLevelOp_succ_eq_projOp_comp_downOp, charSubspaceMap_downOp]
    ext W
    rw [projOp_apply, Pi.zero_apply]
    split_ifs with hW0
    · rw [vecSub_eq_sum_stdVecSub F Xχ (downOpSub F Xχ w), map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun Y _ ↦ ?_
      rw [map_smul, charSubspaceMap_stdVecSub, Pi.smul_apply, Pi.smul_apply]
      change _ * (_ * charProjOp F (n + 1) χ.1
        (stdVec F (liftHatPartial F (n + 1) (Y.map Xχ.subtype)).1) W) = 0
      rw [charProjOp_stdVec_partial, Finset.sum_apply, Finset.sum_eq_zero, mul_zero, mul_zero]
      intro g _
      have hpos : 1 ≤ Module.finrank F
          (g • liftHatPartial F (n + 1) (Y.map Xχ.subtype)).1 := by
        rw [finrank_smul_partialSubspace, liftHatPartial_coe, finrank_liftHat]
        omega
      rw [Pi.smul_apply, smul_eq_mul,
        stdVec_apply_of_ne F (X := (g • liftHatPartial F (n + 1) (Y.map Xχ.subtype)).1)
          (fun h ↦ by rw [← h, hW0] at hpos; omega), mul_zero]
    · rfl
  have hproj0 : projOp F (n + 2) 0 (charSubspaceMap F χ w) = 0 := by
    ext W
    rw [projOp_apply, Pi.zero_apply]
    split_ifs with hW0
    · rw [vecSub_eq_sum_stdVecSub F Xχ w, map_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun Y _ ↦ ?_
      rw [map_smul, charSubspaceMap_stdVecSub, Pi.smul_apply, Pi.smul_apply]
      change _ * (_ * charProjOp F (n + 1) χ.1
        (stdVec F (liftHatPartial F (n + 1) (Y.map Xχ.subtype)).1) W) = 0
      rw [charProjOp_stdVec_partial, Finset.sum_apply, Finset.sum_eq_zero, mul_zero, mul_zero]
      intro g _
      have hpos : 1 ≤ Module.finrank F
          (g • liftHatPartial F (n + 1) (Y.map Xχ.subtype)).1 := by
        rw [finrank_smul_partialSubspace, liftHatPartial_coe, finrank_liftHat]
        omega
      rw [Pi.smul_apply, smul_eq_mul,
        stdVec_apply_of_ne F (X := (g • liftHatPartial F (n + 1) (Y.map Xχ.subtype)).1)
          (fun h ↦ by rw [← h, hW0] at hpos; omega), mul_zero]
    · rfl
  have hdown_top : downLevelOpSub F Xχ (n + 1) w = 0 := by
    ext Z
    rw [downLevelOpSub_apply, Pi.zero_apply]
    split_ifs with hZn
    · refine Finset.sum_eq_zero fun Y hY ↦ ?_
      have hY' := mem_subFilter.mp hY
      have hYle := Submodule.finrank_le Y
      omega
    · rfl
  have hproj_top : projOpSub F Xχ (n + 1) w = 0 := by
    ext Z
    rw [projOpSub_apply, Pi.zero_apply]
    split_ifs with hZn
    · have hZle := Submodule.finrank_le Z
      omega
    · rfl
  change adjOp F (n + 2) φ (charSubspaceMap F χ w) =
    charSubspaceMap F χ (schubertVecEquiv F Xχ hk (((Fintype.card F : ℝ) : ℂ) • adjOp F n φ v))
  rw [map_smul, schubertVecEquiv_adjOp, hadj_sub, adjOp_eq_sum_operators]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum,
    map_smul, charSubspaceMap_upOp, smul_add, Finset.smul_sum]
  rw [Finset.sum_range_succ' _ (n + 1), hdown1, smul_zero, add_zero,
    Finset.sum_range_succ' _ (n + 2), hproj0, smul_zero, add_zero]
  simp only [charSubspaceMap_downLevelOp, charSubspaceMap_projOp, smul_smul]
  rw [Finset.sum_range_succ _ n, hdown_top, map_zero, smul_zero, add_zero,
    Finset.sum_range_succ _ (n + 1), hproj_top, map_zero, smul_zero, add_zero]
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    push_cast
    rw [pow_succ]
    ring
  · apply Finset.sum_congr rfl
    intro k _
    congr 1
    push_cast
    rw [pow_succ]
    ring

end CharPairIsomorphisms

end Papers.arxiv_2407_17796
