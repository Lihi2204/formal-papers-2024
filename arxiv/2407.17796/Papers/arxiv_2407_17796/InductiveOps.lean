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

public import Papers.arxiv_2407_17796.Isotypic
public import Papers.arxiv_2407_17796.Schubert

/-!
# Inductive Operator Relations and Isomorphisms for $\mathcal{A}_{n+1}$

Formalizes the operator recursion and pair isomorphisms in the first half of Section 3 of
Srinivasan (`arXiv:2407.17796v1`):
- Canonical embedding `embedVecOp` of $\mathbb{C}[B_q(n)]$ into $\mathbb{C}[B_q(n + 1)]$ with range
  $\mathbb{C}[B_q(n)]$.
- Closure of $\mathbb{C}[B_q(n)] \oplus W(0)$ and $W(\chi)$ ($\chi \in \mathcal{N}_q(n)$) under
  $I_{n+1, k}$, $D_{n+1, k}$, and $\mathcal{A}_{n+1}$.
- Inductive formulas for $\mathcal{A}_{n+1}(v)$ and $\mathcal{A}_{n+1}(\theta_n(v))$ for
  $v \in \mathbb{C}[B_q(n)]$, together with $D'_{n+1, k+1}$ and $\mathcal{A}'_n$.
- The isomorphism $\lambda(\chi) : \mathbb{C}[B_q(X(\chi))] \xrightarrow{\sim} W(\chi)$
  (`charSubspaceMap`) intertwining $(q U_X, D_X)$ with $(U_{n+1}, D_{n+1})$ and
  $\lambda(\chi) \circ \mu(X(\chi))$ intertwining $q \mathcal{A}_{n-1}$ with $\mathcal{A}_{n+1}$.

## Main declarations

- `embedVecOp`: linear embedding $\mathbb{C}[B_q(n)] \hookrightarrow \mathbb{C}[B_q(n + 1)]$.
- `downLevelOp_mem_isotypicSubmodule_nontrivial`, `adjOp_mem_isotypicSubmodule_nontrivial`,
  `adjOp_mem_embed_sup_isotypic_one`: closure of isotypical blocks under $D_{n+1, k}$ and
  $\mathcal{A}_{n+1}$.
- `adjOp_embedVecOp`, `downPrimeOp`, `adjPrimeOp`, `adjPrimeOp_thetaOp`, `adjOp_thetaOp`:
  inductive action of $\mathcal{A}_{n+1}$ on $\mathbb{C}[B_q(n)] \oplus W(0)$.

## Source correspondence

Source: `main.tex` (`arXiv:2407.17796v1`), Section 3 (lines 763–847):
- Eq., Eq., Eq., Eq.:
  `downLevelOp_thetaOp`, `adjOp_embedVecOp`, `adjPrimeOp_thetaOp`, `adjOp_thetaOp`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_17796

open scoped BigOperators Papers.arxiv_2407_17796

section EmbedAndTheta

variable (F : Type*) [Field F]

/-- Canonical linear embedding $\mathbb{C}[B_q(n)] \to \mathbb{C}[B_q(n + 1)]$ induced by
$Z \mapsto \iota(Z) \subseteq \mathbb{F}_q^n \subseteq \mathbb{F}_q^{n+1}$. -/
noncomputable def embedVecOp (n : ℕ) :
    (Submodule F (Fin n → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin (n + 1) → F) → ℂ) where
  toFun v Y := by
    classical
    exact if Y ≤ hyperplaneSubmodule F n then v (intersectHyperplane F n Y) else 0
  map_add' _ _ := by classical ext Y; dsimp; split_ifs <;> simp
  map_smul' _ _ := by classical ext Y; dsimp; split_ifs <;> simp

@[simp] lemma intersectHyperplane_embedSubspace {n : ℕ} (Z : Submodule F (Fin n → F)) :
    intersectHyperplane F n (embedSubspace n Z) = Z := by
  apply embedSubspace_injective F n
  rw [embedSubspace_intersectHyperplane_of_le F (embedSubspace_le_hyperplaneSubmodule Z)]

lemma embedVecOp_stdVec (n : ℕ) (Z : Submodule F (Fin n → F)) :
    embedVecOp F n (stdVec F Z) = stdVec F (embedSubspace n Z) := by
  classical
  ext Y
  dsimp [embedVecOp]
  by_cases hY : Y ≤ hyperplaneSubmodule F n
  · simp only [hY, ↓reduceIte]
    by_cases hYZ : intersectHyperplane F n Y = Z
    · subst hYZ
      rw [embedSubspace_intersectHyperplane_of_le F hY, stdVec_apply_self, stdVec_apply_self]
    · rw [stdVec_apply_of_ne F hYZ,
        stdVec_apply_of_ne F (X := embedSubspace n Z) (Y := Y) fun h ↦
          hYZ (h ▸ intersectHyperplane_embedSubspace F Z)]
  · simp only [hY, ↓reduceIte]
    rw [stdVec_apply_of_ne F (X := embedSubspace n Z) (Y := Y) fun h ↦
      hY (h ▸ embedSubspace_le_hyperplaneSubmodule Z)]

lemma range_embedVecOp (n : ℕ) :
    LinearMap.range (embedVecOp F n) = embedVecSubmodule F n ∧
      Function.Injective (embedVecOp F n) := by
  classical
  refine ⟨le_antisymm ?_ ?_, fun _ _ h ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩ Y hY
    simp [embedVecOp, hY]
  · intro w hw
    refine ⟨fun Z ↦ w (embedSubspace n Z), funext fun Y ↦ ?_⟩
    dsimp [embedVecOp]
    by_cases hY : Y ≤ hyperplaneSubmodule F n
    · simp [hY, embedSubspace_intersectHyperplane_of_le F hY]
    · simp [hY, hw Y hY]
  · ext Z
    simpa [embedVecOp, embedSubspace_le_hyperplaneSubmodule Z] using congr_fun h (embedSubspace n Z)

lemma thetaOp_stdVec [Fintype F] (n : ℕ) (Z : Submodule F (Fin n → F)) :
    thetaOp F n (stdVec F Z) =
      ∑ Y ∈ geomFilter F (n + 1)
        (fun Y ↦ ¬ (Y ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n Y = Z),
        stdVec F Y := by
  classical
  ext W
  rw [Finset.sum_apply]
  by_cases hW : W ≤ hyperplaneSubmodule F n
  · rw [thetaOp_apply_of_le F _ hW]
    symm
    refine Finset.sum_eq_zero fun Y hY ↦ ?_
    exact stdVec_apply_of_ne F fun h ↦ ((mem_geomFilter F).mp hY).1 (h ▸ hW)
  · rw [thetaOp_apply_of_not_le F _ hW]
    by_cases hWZ : intersectHyperplane F n W = Z
    · subst hWZ
      rw [stdVec_apply_self]
      symm
      rw [Finset.sum_eq_single W]
      · simp
      · intro Y _ hYW; exact stdVec_apply_of_ne F (Ne.symm hYW)
      · intro hm; exact absurd ((mem_geomFilter F).mpr ⟨hW, rfl⟩) hm
    · rw [stdVec_apply_of_ne F hWZ]
      symm
      refine Finset.sum_eq_zero fun Y hY ↦ ?_
      have hYW : W ≠ Y := fun h ↦ hWZ (h ▸ ((mem_geomFilter F).mp hY).2)
      exact stdVec_apply_of_ne F hYW

end EmbedAndTheta

section BlockInvariance

variable (F : Type*) [Field F]

lemma unipotentVecOp_projOp_comm (n k : ℕ) (g : UnipotentGroup F n)
    (v : Submodule F (Fin (n + 1) → F) → ℂ) :
    unipotentVecOp F n g (projOp F (n + 1) k v) =
      projOp F (n + 1) k (unipotentVecOp F n g v) := by
  ext Y
  rw [unipotentVecOp_apply, projOp_apply, projOp_apply,
    unipotentVecOp_apply, finrank_unipotent_smul]

lemma unipotentVecOp_downLevelOp_comm [Fintype F] (n k : ℕ) (g : UnipotentGroup F n)
    (v : Submodule F (Fin (n + 1) → F) → ℂ) :
    unipotentVecOp F n g (downLevelOp F (n + 1) k v) =
      downLevelOp F (n + 1) k (unipotentVecOp F n g v) := by
  classical
  rw [vec_eq_sum_stdVec F v, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  simp only [map_smul, unipotentVecOp_stdVec, downLevelOp_stdVec]
  by_cases hXk : Module.finrank F X = k
  · have hgk : Module.finrank F ↥(g • X) = k := by rw [finrank_unipotent_smul F g X, hXk]
    simp only [hXk, hgk, ↓reduceIte, map_sum]
    congr 1
    refine Finset.sum_bij (fun (Y : Submodule F (Fin (n + 1) → F)) _ ↦ g • Y)
      (fun Y hY ↦ by
        rw [mem_geomFilter] at hY ⊢
        exact ⟨Submodule.map_mono hY.1,
          by rw [finrank_unipotent_smul F g Y, hY.2]⟩)
      (fun Y₁ _ Y₂ _ heq ↦ inv_smul_smul g Y₁ ▸ inv_smul_smul g Y₂ ▸ congr_arg (g⁻¹ • ·) heq)
      (fun Z hZ ↦ by
        rw [mem_geomFilter] at hZ
        have hle := Submodule.map_mono (f := (unipotentActionLin F n g⁻¹).toLinearMap) hZ.1
        rw [← unipotent_smul_sub_def, ← unipotent_smul_sub_def, inv_smul_smul] at hle
        exact ⟨g⁻¹ • Z, (mem_geomFilter F).mpr ⟨hle,
          by rw [finrank_unipotent_smul F g⁻¹ Z, hZ.2]⟩, smul_inv_smul g Z⟩)
      (fun Y _ ↦ unipotentVecOp_stdVec F n g Y)
  · have hgk : ¬ Module.finrank F ↥(g • X) = k := by
      rw [finrank_unipotent_smul F g X]
      exact hXk
    simp [hXk, hgk]

lemma projOp_mem_isotypicSubmodule (n k : ℕ) (χ : AddChar (Fin n → F) ℂ)
    {v : Submodule F (Fin (n + 1) → F) → ℂ} (hv : v ∈ isotypicSubmodule F n χ) :
    projOp F (n + 1) k v ∈ isotypicSubmodule F n χ :=
  ⟨fun Y hY ↦ by rw [projOp_apply, hv.1 Y hY, ite_self],
   fun g ↦ by rw [unipotentVecOp_projOp_comm, hv.2 g, map_smul]⟩

lemma projOp_mem_embed_sup_isotypic_one (n k : ℕ)
    {v : Submodule F (Fin (n + 1) → F) → ℂ}
    (hv : v ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1) :
    projOp F (n + 1) k v ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1 := by
  rcases Submodule.mem_sup.mp hv with ⟨u1, hu1, u2, hu2, rfl⟩
  rw [map_add]
  refine Submodule.add_mem_sup (fun Y hY ↦ by rw [projOp_apply, hu1 Y hY, ite_self]) ?_
  simpa using projOp_mem_isotypicSubmodule F n k 1 hu2

lemma downLevelOp_mem_embed_sup_isotypic_one [Fintype F] (n k : ℕ)
    {v : Submodule F (Fin (n + 1) → F) → ℂ}
    (hv : v ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1) :
    downLevelOp F (n + 1) k v ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1 := by
  have hu1_fix : ∀ g : UnipotentGroup F n, ∀ u1 ∈ embedVecSubmodule F n,
      unipotentVecOp F n g u1 = u1 := fun g u1 hu1 ↦ funext fun X ↦ by
    rw [unipotentVecOp_apply]
    by_cases hX : X ≤ hyperplaneSubmodule F n
    · rw [smul_sub_hyperplane_eq F g⁻¹ hX]
    · rw [hu1 X hX, hu1 (g⁻¹ • X) ((smul_not_le_hyperplane_iff F g⁻¹ X).mpr hX)]
  have hfix_iff : ∀ u, u ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1 ↔
      ∀ g : UnipotentGroup F n, unipotentVecOp F n g u = u := fun u ↦
    ⟨fun hu g ↦ by
      rcases Submodule.mem_sup.mp hu with ⟨u1, hu1, u2, hu2, rfl⟩
      rw [map_add, hu1_fix g u1 hu1]
      simpa using hu2.2 g,
     fun hfix ↦ by
      obtain ⟨u1, hu1, u2, hu2, hu_eq⟩ := Submodule.mem_sup.mp
        ((isCompl_embedVecSubmodule_partialVecSubmodule F n).codisjoint.eq_top ▸
          (Submodule.mem_top : u ∈ ⊤))
      rw [← hu_eq]
      refine Submodule.mem_sup.mpr ⟨u1, hu1, u2, ⟨hu2, fun g ↦ ?_⟩, rfl⟩
      have htot := hfix g
      rw [← hu_eq, map_add, hu1_fix g u1 hu1] at htot
      simpa using add_left_cancel htot⟩
  rw [hfix_iff] at hv ⊢
  intro g
  rw [unipotentVecOp_downLevelOp_comm, hv g]

lemma adjOp_mem_embed_sup_isotypic_one [Fintype F] (n : ℕ) (φ : ℝ)
    {v : Submodule F (Fin (n + 1) → F) → ℂ}
    (hv : v ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1) :
    adjOp F (n + 1) φ v ∈ embedVecSubmodule F n ⊔ isotypicSubmodule F n 1 := by
  rw [adjOp_eq_sum_operators]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  exact add_mem
    (add_mem (upOp_mem_embed_sup_isotypic_one F n hv)
      (Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (downLevelOp_mem_embed_sup_isotypic_one F n (k + 1) hv)))
    (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (projOp_mem_embed_sup_isotypic_one F n k hv))

/-- Orbit-sum identity over $H(n + 1, \mathbb{F}_q)$ for any function on $B_q^\partial(n + 1)$. -/
lemma sum_unipotent_liftHat_eq [Fintype F] {n : ℕ} (Z : Submodule F (Fin n → F))
    (f : Submodule F (Fin (n + 1) → F) → ℂ) :
    ∑ g : UnipotentGroup F n, f (g • liftHat F n Z) =
      (Nat.card (partialStab F n (liftHatPartial F n Z)) : ℂ) *
        ∑ X ∈ geomFilter F (n + 1)
          (fun X ↦ ¬ (X ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n X = Z), f X := by
  classical
  let orbFin := geomFilter F (n + 1)
    (fun X ↦ ¬ (X ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n X = Z)
  have hmaps : ∀ g ∈ (Finset.univ : Finset (UnipotentGroup F n)),
      g • liftHat F n Z ∈ orbFin := fun g _ ↦ by
    rw [mem_geomFilter]
    refine ⟨?_, (intersectHyperplane_smul F g _).trans (intersectHyperplane_liftHat F n Z)⟩
    change ¬ (g • liftHatPartial F n Z).1 ≤ hyperplaneSubmodule F n
    exact (g • liftHatPartial F n Z).2
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : UnipotentGroup F n ↦ g • liftHat F n Z)
    (t := orbFin) hmaps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X hX ↦ ?_
  have hX' := (mem_geomFilter F).mp hX
  have horb : (⟨X, hX'.1⟩ : PartialSubspace F n) ∈
      MulAction.orbit (UnipotentGroup F n) (liftHatPartial F n Z) := by
    rw [orbit_partialSubspace_eq_equivClass, mem_partialEquivClass_iff,
      liftHatPartial_coe, intersectHyperplane_liftHat]
    exact hX'.2
  obtain ⟨g₀, hg₀⟩ := horb
  have hfib_card : (Finset.univ.filter fun g : UnipotentGroup F n ↦ g • liftHat F n Z = X).card =
      Nat.card (partialStab F n (liftHatPartial F n Z)) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr
      ⟨fun ⟨g, hg⟩ ↦ ⟨g₀⁻¹ * g, Subtype.ext <| by
        have hg' : g • liftHat F n Z = X := (Finset.mem_filter.mp hg).2
        have hg₀' : g₀ • liftHat F n Z = X := congr_arg Subtype.val hg₀
        change (g₀⁻¹ * g) • liftHat F n Z = liftHat F n Z
        rw [mul_smul, hg', ← hg₀', inv_smul_smul]⟩,
       fun ⟨s, hs⟩ ↦ ⟨g₀ * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hs' : s • liftHat F n Z = liftHat F n Z := congr_arg Subtype.val hs
        have hg₀' : g₀ • liftHat F n Z = X := congr_arg Subtype.val hg₀
        rw [mul_smul, hs', hg₀']⟩⟩,
       fun ⟨g, _⟩ ↦ Subtype.ext (mul_inv_cancel_left g₀ g),
       fun ⟨s, _⟩ ↦ Subtype.ext (inv_mul_cancel_left g₀ s)⟩
  rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2]]
  simp [Finset.sum_const, hfib_card, nsmul_eq_mul]

lemma downLevelOp_mem_isotypicSubmodule_nontrivial [Fintype F] (n k : ℕ) (χ : NontrivialChar F n)
    {v : Submodule F (Fin (n + 1) → F) → ℂ} (hv : v ∈ isotypicSubmodule F n χ.1) :
    downLevelOp F (n + 1) k v ∈ isotypicSubmodule F n χ.1 := by
  classical
  refine ⟨fun Y hY ↦ ?_, fun g ↦ by rw [unipotentVecOp_downLevelOp_comm, hv.2 g, map_smul]⟩
  rw [downLevelOp_apply]
  split_ifs with hYk
  · let Z := intersectHyperplane F n Y
    have hYZ : Y = embedSubspace n Z := (embedSubspace_intersectHyperplane_of_le F hY).symm
    have hZdim : Module.finrank F Z = Module.finrank F Y := by
      rw [← finrank_embedSubspace (F := F) Z, ← hYZ]
    have hpart : ∀ X ∈ geomFilter F (n + 1) (fun X ↦ Y ≤ X ∧ Module.finrank F X = k),
        v X = if ¬ (X ≤ hyperplaneSubmodule F n) then v X else 0 := fun X _ ↦ by
      by_cases hXn : X ≤ hyperplaneSubmodule F n
      · simp [hXn, hv.1 X hXn]
      · simp [hXn]
    rw [Finset.sum_congr rfl hpart, ← Finset.sum_filter]
    have hfilter_eq : (geomFilter F (n + 1) (fun X ↦ Y ≤ X ∧ Module.finrank F X = k)).filter
        (fun X ↦ ¬ (X ≤ hyperplaneSubmodule F n)) =
        geomFilter F (n + 1)
          (fun X ↦ ¬ (X ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n X = Z) := by
      ext X
      simp only [Finset.mem_filter, mem_geomFilter]
      refine ⟨fun ⟨⟨hYX, hXk⟩, hXn⟩ ↦ ⟨hXn, ?_⟩, fun ⟨hXn, hXZ⟩ ↦ ⟨⟨?_, ?_⟩, hXn⟩⟩
      · have hle : Z ≤ intersectHyperplane F n X := fun a ha ↦
          (hYZ ▸ hYX) (Submodule.mem_map_of_mem ha)
        refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
        have h1 := (finrank_intersectHyperplane F ⟨X, hXn⟩).1
        have h2 := finrank_partial_pos hXn
        change Module.finrank F (intersectHyperplane F n X) = Module.finrank F X - 1 at h1
        change 1 ≤ Module.finrank F X at h2
        omega
      · rw [hYZ, ← hXZ, embedSubspace_intersectHyperplane]
        exact inf_le_left
      · have h1 := (finrank_intersectHyperplane F ⟨X, hXn⟩).1
        have h2 := finrank_partial_pos hXn
        change Module.finrank F (intersectHyperplane F n X) = Module.finrank F X - 1 at h1
        change 1 ≤ Module.finrank F X at h2
        rw [hXZ] at h1
        omega
    rw [hfilter_eq]
    have horb_sum := sum_unipotent_liftHat_eq F Z v
    have hlhs : ∑ g : UnipotentGroup F n, v (g • liftHat F n Z) = 0 := by
      have hterm : ∀ g : UnipotentGroup F n,
          v (g • liftHat F n Z) =
            χ.1 (-((unipotentIso F n).symm g).toAdd) * v (liftHat F n Z) := fun g ↦ by
        have h1 := congr_fun (hv.2 g⁻¹) (liftHat F n Z)
        rw [unipotentVecOp_apply, inv_inv, iso_symm_toAdd_inv] at h1
        exact h1
      simp_rw [hterm, ← Finset.sum_mul]
      have hchar0 : ∑ g : UnipotentGroup F n, χ.1 (-((unipotentIso F n).symm g).toAdd) = 0 := by
        refine (Fintype.sum_equiv
          ((unipotentIso F n).symm.toEquiv.trans
            (Multiplicative.toAdd.trans (Equiv.neg (Fin n → F)))) _ _ fun _ ↦ rfl).trans ?_
        exact AddChar.sum_eq_zero_of_ne_one χ.2
      rw [hchar0, zero_mul]
    rw [hlhs] at horb_sum
    have hstab_ne : (Nat.card (partialStab F n (liftHatPartial F n Z)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.card_pos (α := partialStab F n (liftHatPartial F n Z))).ne'
    exact (mul_eq_zero.mp horb_sum.symm).resolve_left hstab_ne
  · rfl

lemma adjOp_mem_isotypicSubmodule_nontrivial [Fintype F] (n : ℕ) (φ : ℝ) (χ : NontrivialChar F n)
    {v : Submodule F (Fin (n + 1) → F) → ℂ} (hv : v ∈ isotypicSubmodule F n χ.1) :
    adjOp F (n + 1) φ v ∈ isotypicSubmodule F n χ.1 := by
  rw [adjOp_eq_sum_operators]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  exact add_mem
    (add_mem (upOp_mem_isotypicSubmodule F n χ.1 hv)
      (Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (downLevelOp_mem_isotypicSubmodule_nontrivial F n (k + 1) χ hv)))
    (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (projOp_mem_isotypicSubmodule F n k χ.1 hv))

end BlockInvariance

section InductiveRelations

variable (F : Type*) [Field F] [Fintype F]

private lemma embedVecOp_sum_filter {n : ℕ}
    (P : Submodule F (Fin n → F) → Prop)
    (Q : Submodule F (Fin (n + 1) → F) → Prop)
    (hQ_le : ∀ Y, Q Y → Y ≤ hyperplaneSubmodule F n)
    (hPQ : ∀ Z : Submodule F (Fin n → F), P Z ↔ Q (embedSubspace n Z)) :
    embedVecOp F n (∑ Z ∈ geomFilter F n P, stdVec F Z) =
      ∑ Y ∈ geomFilter F (n + 1) Q, stdVec F Y := by
  rw [map_sum]
  simp only [embedVecOp_stdVec]
  refine Finset.sum_bij (fun Z _ ↦ embedSubspace n Z) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro Z hZ
    exact (mem_geomFilter F).mpr ((hPQ Z).mp ((mem_geomFilter F).mp hZ))
  · intro Z₁ _ Z₂ _ h; exact embedSubspace_injective F n h
  · intro Y hY
    have hY' := (mem_geomFilter F).mp hY
    have hYeq := embedSubspace_intersectHyperplane_of_le F (hQ_le Y hY')
    refine ⟨intersectHyperplane F n Y, (mem_geomFilter F).mpr ((hPQ _).mpr ?_), hYeq⟩
    rwa [hYeq]

/-- Equation: $\mathcal{A}_{n+1}(\iota_n(v)) = \iota_n(\mathcal{A}_n(v)) +
\theta_n(v)$ for $v \in \mathbb{C}[B_q(n)]$. -/
theorem adjOp_embedVecOp (n : ℕ) (φ : ℝ) (v : Submodule F (Fin n → F) → ℂ) :
    adjOp F (n + 1) φ (embedVecOp F n v) =
      embedVecOp F n (adjOp F n φ v) + thetaOp F n v := by
  classical
  rw [vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun Z _ ↦ ?_
  rw [embedVecOp_stdVec, adjOp_eq_sum_operators, adjOp_eq_sum_operators]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, map_sum,
    map_smul]
  have hup : upOp F (n + 1) (stdVec F (embedSubspace n Z)) =
      embedVecOp F n (upOp F n (stdVec F Z)) + thetaOp F n (stdVec F Z) := by
    rw [upOp_stdVec, upOp_stdVec, thetaOp_stdVec,
      ← Finset.sum_filter_add_sum_filter_not
        (geomFilter F (n + 1) (fun Y ↦ embedSubspace n Z ≤ Y ∧
          Module.finrank F Y = Module.finrank F (embedSubspace n Z) + 1))
        (fun Y ↦ Y ≤ hyperplaneSubmodule F n)]
    congr 1
    · have hf1 : (geomFilter F (n + 1) (fun Y ↦ embedSubspace n Z ≤ Y ∧
          Module.finrank F Y = Module.finrank F (embedSubspace n Z) + 1)).filter
          (fun Y ↦ Y ≤ hyperplaneSubmodule F n) =
          geomFilter F (n + 1) (fun Y ↦ Y ≤ hyperplaneSubmodule F n ∧ embedSubspace n Z ≤ Y ∧
            Module.finrank F Y = Module.finrank F (embedSubspace n Z) + 1) := by
        ext Y; simp only [Finset.mem_filter, mem_geomFilter]; tauto
      rw [hf1]
      symm
      refine embedVecOp_sum_filter F _ _ (fun _ h ↦ h.1) fun W ↦ ?_
      rw [finrank_embedSubspace, finrank_embedSubspace]
      exact ⟨fun ⟨hZW, hWdim⟩ ↦
          ⟨embedSubspace_le_hyperplaneSubmodule W, Submodule.map_mono hZW, hWdim⟩,
        fun ⟨_, hZW, hWdim⟩ ↦ ⟨fun a ha ↦ by
          obtain ⟨b, hb, hab⟩ := hZW ⟨a, ha, rfl⟩
          rwa [← injective_embedHyperplane F n hab], hWdim⟩⟩
    · have hf2 : (geomFilter F (n + 1) (fun Y ↦ embedSubspace n Z ≤ Y ∧
          Module.finrank F Y = Module.finrank F (embedSubspace n Z) + 1)).filter
          (fun Y ↦ ¬ (Y ≤ hyperplaneSubmodule F n)) =
          geomFilter F (n + 1)
            (fun Y ↦ ¬ (Y ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n Y = Z) := by
        ext Y
        simp only [Finset.mem_filter, mem_geomFilter]
        refine ⟨fun ⟨⟨hZY, hYdim⟩, hYn⟩ ↦ ⟨hYn, ?_⟩, fun ⟨hYn, hYZ⟩ ↦ ⟨⟨?_, ?_⟩, hYn⟩⟩
        · have hle : Z ≤ intersectHyperplane F n Y := fun a ha ↦ hZY ⟨a, ha, rfl⟩
          have h1 := (finrank_intersectHyperplane F ⟨Y, hYn⟩).1
          change Module.finrank F (intersectHyperplane F n Y) = Module.finrank F Y - 1 at h1
          rw [finrank_embedSubspace] at hYdim
          exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
        · rw [← hYZ, embedSubspace_intersectHyperplane]; exact inf_le_left
        · have h1 := (finrank_intersectHyperplane F ⟨Y, hYn⟩).1
          have h2 := finrank_partial_pos hYn
          change Module.finrank F (intersectHyperplane F n Y) = Module.finrank F Y - 1 at h1
          change 1 ≤ Module.finrank F Y at h2
          rw [hYZ] at h1
          rw [finrank_embedSubspace]
          omega
      rw [hf2]
  have hdown_sum :
      (∑ k ∈ Finset.range (n + 1),
        ((φ * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) •
          downLevelOp F (n + 1) (k + 1) (stdVec F (embedSubspace n Z))) =
      embedVecOp F n (∑ k ∈ Finset.range n,
        ((φ * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • downLevelOp F n (k + 1) (stdVec F Z)) := by
    rw [Finset.sum_range_succ, map_sum]
    have htop0 : downLevelOp F (n + 1) (n + 1) (stdVec F (embedSubspace n Z)) = 0 := by
      rw [downLevelOp_stdVec, finrank_embedSubspace]
      have hle : Module.finrank F Z ≤ n := by simpa using Submodule.finrank_le Z
      simp [show Module.finrank F Z ≠ n + 1 by omega]
    rw [htop0, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    congr 1
    rw [downLevelOp_stdVec, downLevelOp_stdVec, finrank_embedSubspace]
    split_ifs with hZk
    · symm
      refine embedVecOp_sum_filter F _ _
        (fun Y hY ↦ hY.1.trans (embedSubspace_le_hyperplaneSubmodule Z)) fun W ↦ ?_
      rw [finrank_embedSubspace]
      exact ⟨fun ⟨hWZ, hWdim⟩ ↦ ⟨Submodule.map_mono hWZ, hWdim⟩,
        fun ⟨hWZ, hWdim⟩ ↦ ⟨fun a ha ↦ by
          obtain ⟨b, hb, hab⟩ := hWZ ⟨a, ha, rfl⟩
          rwa [← injective_embedHyperplane F n hab], hWdim⟩⟩
    · simp
  have hproj_sum :
      (∑ k ∈ Finset.range (n + 2),
        (((φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) •
          projOp F (n + 1) k (stdVec F (embedSubspace n Z))) =
      embedVecOp F n (∑ k ∈ Finset.range (n + 1),
        (((φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) •
          projOp F n k (stdVec F Z)) := by
    rw [Finset.sum_range_succ, map_sum]
    have htop0 : projOp F (n + 1) (n + 1) (stdVec F (embedSubspace n Z)) = 0 := by
      rw [projOp_stdVec, finrank_embedSubspace]
      have hle : Module.finrank F Z ≤ n := by simpa using Submodule.finrank_le Z
      simp [show Module.finrank F Z ≠ n + 1 by omega]
    rw [htop0, smul_zero, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    congr 1
    rw [projOp_stdVec, projOp_stdVec, finrank_embedSubspace]
    split_ifs
    · exact (embedVecOp_stdVec F n Z).symm
    · simp
  rw [hup, hdown_sum, hproj_sum]
  simp only [map_sum, map_smul, smul_add]
  abel

/-- The restricted down operator $D'_{n+1, k+1} : \mathbb{C}[B_q(n + 1)] \to \mathbb{C}[B_q(n + 1)]$
projecting $D_{n+1, k+1}$ onto $\mathbb{C}[B_q^\partial(n + 1)]$. -/
noncomputable def downPrimeOp (n k : ℕ) :
    (Submodule F (Fin (n + 1) → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin (n + 1) → F) → ℂ) :=
  partialProjOp F n ∘ₗ downLevelOp F (n + 1) (k + 1)

/-- The restricted adjacency operator $\mathcal{A}'_n$ on $\mathbb{C}[B_q(n + 1)]$. -/
noncomputable def adjPrimeOp (n : ℕ) (φ : ℝ) :
    (Submodule F (Fin (n + 1) → F) → ℂ) →ₗ[ℂ] (Submodule F (Fin (n + 1) → F) → ℂ) :=
  upOp F (n + 1) +
    ∑ k ∈ Finset.range (n + 1),
      ((φ * (Fintype.card F : ℝ) ^ k : ℝ) : ℂ) • downPrimeOp F n k +
    ∑ k ∈ Finset.range (n + 1),
      (((φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (k + 1) : ℝ) : ℂ) •
        projOp F (n + 1) (k + 1)

/-- Equation: $D_{n+1, k+1}(\theta_n(Z)) = q^{n - k}\,\iota_n(Z) +
\theta_n(D_{n, k}(Z))$ for $Z \in B_q(n, k)$. -/
theorem downLevelOp_thetaOp {n k : ℕ} (Z : Submodule F (Fin n → F))
    (hZk : Module.finrank F Z = k) :
    downLevelOp F (n + 1) (k + 1) (thetaOp F n (stdVec F Z)) =
      (((Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) • embedVecOp F n (stdVec F Z) +
        thetaOp F n (downLevelOp F n k (stdVec F Z)) := by
  classical
  ext W
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, embedVecOp_stdVec]
  by_cases hW : W ≤ hyperplaneSubmodule F n
  · have htheta0 : thetaOp F n (downLevelOp F n k (stdVec F Z)) W = 0 :=
      thetaOp_apply_of_le F _ hW
    rw [htheta0, add_zero, downLevelOp_apply]
    split_ifs with hWk
    · rw [thetaOp_stdVec]
      by_cases hWZ : W = embedSubspace n Z
      · subst hWZ
        rw [stdVec_apply_self, mul_one]
        have hterm : ∀ Y ∈ geomFilter F (n + 1)
            (fun Y ↦ embedSubspace n Z ≤ Y ∧ Module.finrank F Y = k + 1),
            (∑ X ∈ geomFilter F (n + 1)
              (fun X ↦ ¬ (X ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n X = Z),
              stdVec F X) Y = if ¬ (Y ≤ hyperplaneSubmodule F n) then 1 else 0 := fun Y hY ↦ by
          have hY' := (mem_geomFilter F).mp hY
          by_cases hYn : Y ≤ hyperplaneSubmodule F n
          · simp only [hYn, not_true_eq_false, ↓reduceIte, Finset.sum_apply]
            refine Finset.sum_eq_zero fun X hX ↦ ?_
            exact stdVec_apply_of_ne F fun heq ↦ ((mem_geomFilter F).mp hX).1 (heq ▸ hYn)
          · simp only [hYn, not_false_eq_true, ↓reduceIte]
            have hXZ : intersectHyperplane F n Y = Z := by
              have hle : Z ≤ intersectHyperplane F n Y := fun a ha ↦ hY'.1 ⟨a, ha, rfl⟩
              have h1 := (finrank_intersectHyperplane F ⟨Y, hYn⟩).1
              have h2 := finrank_partial_pos hYn
              dsimp at h1 h2
              exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
            rw [Finset.sum_apply, Finset.sum_eq_single Y]
            · exact stdVec_apply_self F Y
            · intro X _ hXY; exact stdVec_apply_of_ne F (Ne.symm hXY)
            · intro hm; exact absurd ((mem_geomFilter F).mpr ⟨hYn, hXZ⟩) hm
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcard_eq : ((geomFilter F (n + 1)
            (fun Y ↦ embedSubspace n Z ≤ Y ∧ Module.finrank F Y = k + 1)).filter
            (fun Y ↦ ¬ (Y ≤ hyperplaneSubmodule F n))).card =
            (Fintype.card F) ^ (n - k) := by
          have hbij : {Y : Submodule F (Fin (n + 1) → F) //
              (embedSubspace n Z ≤ Y ∧ Module.finrank F Y = k + 1) ∧
              ¬ (Y ≤ hyperplaneSubmodule F n)} ≃
              {Z' : PartialSubspace F n // intersectHyperplane F n Z'.1 = Z} :=
            ⟨fun ⟨Y, ⟨hZY, hYdim⟩, hYn⟩ ↦
              ⟨⟨Y, hYn⟩, by
                have hle : Z ≤ intersectHyperplane F n Y := fun a ha ↦ hZY ⟨a, ha, rfl⟩
                have h1 := (finrank_intersectHyperplane F ⟨Y, hYn⟩).1
                have h2 := finrank_partial_pos hYn
                change Module.finrank F (intersectHyperplane F n Y) = Module.finrank F Y - 1 at h1
                exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm⟩,
             fun ⟨Y, hYZ⟩ ↦ ⟨Y.1,
              ⟨by rw [← hYZ, embedSubspace_intersectHyperplane]; exact inf_le_left,
               by have h1 := (finrank_intersectHyperplane F Y).1
                  have h2 := finrank_partial_pos Y.2
                  change Module.finrank F (intersectHyperplane F n Y.1) =
                    Module.finrank F Y.1 - 1 at h1
                  change 1 ≤ Module.finrank F Y.1 at h2
                  rw [hYZ, hZk] at h1
                  omega⟩, Y.2⟩,
             fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
          rw [← Fintype.card_coe,
            Fintype.card_congr (Equiv.subtypeEquivRight
              (q := fun x : Submodule F (Fin (n + 1) → F) ↦
                (embedSubspace n Z ≤ x ∧ Module.finrank F x = k + 1) ∧
                ¬ (x ≤ hyperplaneSubmodule F n))
              fun _ ↦ by simp only [Finset.mem_filter, mem_geomFilter]),
            Fintype.card_congr hbij, ← Nat.card_eq_fintype_card, card_partialEquivClass F Z, hZk]
        rw [hcard_eq]
        norm_cast
      · rw [stdVec_apply_of_ne F hWZ, mul_zero]
        refine Finset.sum_eq_zero fun Y hY ↦ ?_
        have hY' := (mem_geomFilter F).mp hY
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun X hX ↦ ?_
        have hX' := (mem_geomFilter F).mp hX
        by_cases hXY : Y = X
        · subst hXY
          exfalso
          apply hWZ
          rw [← hX'.2, embedSubspace_intersectHyperplane]
          refine Submodule.eq_of_le_of_finrank_eq (le_inf hY'.1 hW) ?_
          rw [← embedSubspace_intersectHyperplane, finrank_embedSubspace, hX'.2, hZk]
          omega
        · exact stdVec_apply_of_ne F hXY
    · have hWZ : W ≠ embedSubspace n Z := fun h ↦ hWk (by rw [h, finrank_embedSubspace, hZk])
      rw [stdVec_apply_of_ne F hWZ, mul_zero]
  · rw [stdVec_apply_of_ne F (X := embedSubspace n Z) (Y := W) fun h ↦
        hW (h ▸ embedSubspace_le_hyperplaneSubmodule Z),
      mul_zero, zero_add, downLevelOp_apply]
    split_ifs with hWk
    · let T := intersectHyperplane F n W
      have hTdim : Module.finrank F T + 1 = k := by
        have h1 := (finrank_intersectHyperplane F ⟨W, hW⟩).1
        have h2 := finrank_partial_pos hW
        change Module.finrank F T = Module.finrank F W - 1 at h1
        omega
      have hlhs : (∑ Y ∈ geomFilter F (n + 1) (fun Y ↦ W ≤ Y ∧ Module.finrank F Y = k + 1),
          thetaOp F n (stdVec F Z) Y) =
          if T ≤ Z then 1 else 0 := by
        have hterm : ∀ Y ∈ geomFilter F (n + 1) (fun Y ↦ W ≤ Y ∧ Module.finrank F Y = k + 1),
            thetaOp F n (stdVec F Z) Y =
              if intersectHyperplane F n Y = Z then 1 else 0 := fun Y hY ↦ by
          have hY' := (mem_geomFilter F).mp hY
          have hYn : ¬ (Y ≤ hyperplaneSubmodule F n) := fun hle ↦ hW (hY'.1.trans hle)
          rw [thetaOp_apply_of_not_le F _ hYn]
          by_cases hYZ : intersectHyperplane F n Y = Z
          · subst hYZ; simp [stdVec_apply_self]
          · simp [hYZ]
        rw [Finset.sum_congr rfl hterm]
        by_cases hTZ : T ≤ Z
        · simp only [hTZ, ↓reduceIte]
          have huniq : ∃! Y : Submodule F (Fin (n + 1) → F),
              (W ≤ Y ∧ Module.finrank F Y = k + 1) ∧ intersectHyperplane F n Y = Z := by
            have hcov := biregular_cover_partialEquivClass F (X := liftHatPartial F n T)
              (Y := liftHatPartial F n Z) ((embedSubspace_le_iff_liftHat_le F T Z).mp hTZ)
              (by rw [liftHatPartial_coe, liftHatPartial_coe, finrank_liftHat, finrank_liftHat]
                  omega)
            have hWmem : (⟨W, hW⟩ : PartialSubspace F n) ∈
                partialEquivClass F n (liftHatPartial F n T) := by
              rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat]
            have hcard1 := hcov.2 ⟨W, hW⟩ hWmem
            rw [Nat.card_eq_one_iff_unique] at hcard1
            obtain ⟨hsub, ⟨⟨Y₀, hY₀mem, hWY₀, hY₀dim⟩⟩⟩ := hcard1
            refine ⟨Y₀.1, ⟨⟨hWY₀, by rw [hY₀dim]; exact hWk⟩,
              by rwa [mem_partialEquivClass_iff, liftHatPartial_coe,
                intersectHyperplane_liftHat] at hY₀mem⟩, fun Y ⟨⟨hWY, hYdim⟩, hYZ⟩ ↦ ?_⟩
            have hYn : ¬ (Y ≤ hyperplaneSubmodule F n) := fun hle ↦ hW (hWY.trans hle)
            exact congr_arg (fun x ↦ x.1.1) (hsub.elim ⟨⟨Y, hYn⟩,
              by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat]
                 exact hYZ,
              hWY, by rw [hYdim]; exact hWk.symm⟩
              ⟨Y₀, hY₀mem, hWY₀, hY₀dim⟩)
          obtain ⟨Y₀, hY₀, hY₀u⟩ := huniq
          rw [Finset.sum_eq_single Y₀]
          · simp [hY₀.2]
          · intro Y _ hYY₀
            have hne : intersectHyperplane F n Y ≠ Z := fun h ↦
              hYY₀ (hY₀u Y ⟨(mem_geomFilter F).mp ‹_›, h⟩)
            simp [hne]
          · intro hm; exact absurd ((mem_geomFilter F).mpr hY₀.1) hm
        · simp only [hTZ, ↓reduceIte]
          refine Finset.sum_eq_zero fun Y hY ↦ ?_
          have hY' := (mem_geomFilter F).mp hY
          have hne : intersectHyperplane F n Y ≠ Z := fun h ↦
            hTZ (h ▸ Submodule.comap_mono hY'.1)
          simp [hne]
      rw [hlhs, thetaOp_apply_of_not_le F _ hW, downLevelOp_apply]
      change (if T ≤ Z then 1 else 0) = if Module.finrank F T + 1 = k then _ else 0
      simp only [hTdim, ↓reduceIte]
      by_cases hTZ : T ≤ Z
      · simp only [hTZ, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single Z]
        · exact stdVec_apply_self F Z
        · intro X _ hXZ; exact stdVec_apply_of_ne F hXZ
        · intro hm; exact absurd ((mem_geomFilter F).mpr ⟨hTZ, hZk⟩) hm
      · simp only [hTZ, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun X hX ↦ ?_
        have hX' := (mem_geomFilter F).mp hX
        exact stdVec_apply_of_ne F fun h ↦ hTZ (h ▸ hX'.1)
    · rw [thetaOp_apply_of_not_le F _ hW, downLevelOp_apply]
      have hTne : ¬ Module.finrank F (intersectHyperplane F n W) + 1 = k := by
        have h1 := (finrank_intersectHyperplane F ⟨W, hW⟩).1
        have h2 := finrank_partial_pos hW
        change Module.finrank F (intersectHyperplane F n W) = Module.finrank F W - 1 at h1
        omega
      simp [hTne]

private lemma downLevelOp_thetaOp_of_ne {n j : ℕ} (Z : Submodule F (Fin n → F))
    (hkj : Module.finrank F Z ≠ j) :
    downLevelOp F (n + 1) (j + 1) (thetaOp F n (stdVec F Z)) = 0 := by
  ext W
  rw [downLevelOp_apply]
  split_ifs with hWj
  · refine Finset.sum_eq_zero fun X hX ↦ ?_
    have hX' := (mem_geomFilter F).mp hX
    rw [thetaOp_stdVec, Finset.sum_apply]
    refine Finset.sum_eq_zero fun Y hY ↦ ?_
    have hY' := (mem_geomFilter F).mp hY
    have h1 := (finrank_intersectHyperplane F ⟨Y, hY'.1⟩).1
    have h2 := finrank_partial_pos hY'.1
    change Module.finrank F (intersectHyperplane F n Y) = Module.finrank F Y - 1 at h1
    change 1 ≤ Module.finrank F Y at h2
    rw [hY'.2] at h1
    exact stdVec_apply_of_ne F fun h ↦ by subst h; omega
  · rfl

/-- Equation: $\mathcal{A}'_n(\theta_n(v)) = q\,\theta_n(\mathcal{A}_n(v))$
for $v \in \mathbb{C}[B_q(n)]$. -/
theorem adjPrimeOp_thetaOp (n : ℕ) (φ : ℝ) (v : Submodule F (Fin n → F) → ℂ) :
    adjPrimeOp F n φ (thetaOp F n v) =
      ((Fintype.card F : ℝ) : ℂ) • thetaOp F n (adjOp F n φ v) := by
  classical
  rw [vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [smul_comm]
  congr 1
  set k := Module.finrank F Z
  have hle : k ≤ n := by simpa [k] using Submodule.finrank_le Z
  have hup : upOp F (n + 1) (thetaOp F n (stdVec F Z)) =
      ((Fintype.card F : ℝ) : ℂ) • thetaOp F n (upOp F n (stdVec F Z)) := by
    ext W
    rw [upOp_stdVec]
    simp only [Pi.smul_apply, smul_eq_mul, map_sum, Finset.sum_apply]
    by_cases hW : W ≤ hyperplaneSubmodule F n
    · have hlhs : upOp F (n + 1) (thetaOp F n (stdVec F Z)) W = 0 := by
        rw [vec_eq_sum_stdVec F (thetaOp F n (stdVec F Z)), map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_eq_zero fun Y _ ↦ ?_
        by_cases hYn : Y ≤ hyperplaneSubmodule F n
        · rw [thetaOp_apply_of_le F _ hYn, zero_mul]
        · rw [upOp_stdVec, Finset.sum_apply]
          have h0 : (∑ U ∈ geomFilter F (n + 1)
              (fun U ↦ Y ≤ U ∧ Module.finrank F U = Module.finrank F Y + 1), stdVec F U W) = 0 := by
            refine Finset.sum_eq_zero (s := geomFilter F (n + 1)
              (fun U ↦ Y ≤ U ∧ Module.finrank F U = Module.finrank F Y + 1)) fun U hU ↦ ?_
            exact stdVec_apply_of_ne F fun heq ↦ hYn (((mem_geomFilter F).mp hU).1.trans (heq ▸ hW))
          rw [h0, mul_zero]
      rw [hlhs]
      symm
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun T _ ↦ thetaOp_apply_of_le F _ hW)
    · let U := intersectHyperplane F n W
      have hUdim : Module.finrank F U + 1 = Module.finrank F W := by
        have h1 := (finrank_intersectHyperplane F ⟨W, hW⟩).1
        have h2 := finrank_partial_pos hW
        change Module.finrank F U = Module.finrank F W - 1 at h1
        omega
      have hlhs : upOp F (n + 1) (thetaOp F n (stdVec F Z)) W =
          if Z ≤ U ∧ Module.finrank F U = k + 1 then (Fintype.card F : ℂ) else 0 := by
        rw [thetaOp_stdVec, map_sum, Finset.sum_apply]
        have hterm : ∀ Y ∈ geomFilter F (n + 1)
            (fun Y ↦ ¬ (Y ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n Y = Z),
            upOp F (n + 1) (stdVec F Y) W =
              if Y ≤ W ∧ Module.finrank F W = Module.finrank F Y + 1 then 1 else 0 := fun Y _ ↦ by
          rw [upOp_stdVec, Finset.sum_apply]
          by_cases hYW : Y ≤ W ∧ Module.finrank F W = Module.finrank F Y + 1
          · simp only [hYW]
            rw [Finset.sum_eq_single W]
            · exact stdVec_apply_self F W
            · intro X _ hXW; exact stdVec_apply_of_ne F (Ne.symm hXW)
            · intro hm; exact absurd ((mem_geomFilter F).mpr hYW) hm
          · simp only [hYW, ↓reduceIte]
            refine Finset.sum_eq_zero fun X hX ↦ ?_
            exact stdVec_apply_of_ne F fun heq ↦ hYW (heq ▸ (mem_geomFilter F).mp hX)
        rw [Finset.sum_congr rfl hterm]
        by_cases hZU : Z ≤ U ∧ Module.finrank F U = k + 1
        · simp only [hZU, and_self, ↓reduceIte]
          have hcov := biregular_cover_partialEquivClass F (X := liftHatPartial F n Z)
            (Y := liftHatPartial F n U) ((embedSubspace_le_iff_liftHat_le F Z U).mp hZU.1)
            (by rw [liftHatPartial_coe, liftHatPartial_coe, finrank_liftHat, finrank_liftHat,
                  hZU.2])
          have hWmem : (⟨W, hW⟩ : PartialSubspace F n) ∈
              partialEquivClass F n (liftHatPartial F n U) := by
            rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat]
          have hcardq := hcov.1 ⟨W, hW⟩ hWmem
          have hbij : {Y : Submodule F (Fin (n + 1) → F) //
              (¬ (Y ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n Y = Z) ∧
              Y ≤ W ∧ Module.finrank F W = Module.finrank F Y + 1} ≃
              {Y' : PartialSubspace F n // Y' ∈ partialEquivClass F n (liftHatPartial F n Z) ∧
                Y'.1 ≤ W ∧ Module.finrank F W = Module.finrank F Y'.1 + 1} :=
            ⟨fun ⟨Y, ⟨hYn, hYZ⟩, hYW, hWdim⟩ ↦
              ⟨⟨Y, hYn⟩,
                by rw [mem_partialEquivClass_iff, liftHatPartial_coe, intersectHyperplane_liftHat]
                   exact hYZ,
                hYW, hWdim⟩,
             fun ⟨Y', hY'mem, hYW, hWdim⟩ ↦
              ⟨Y'.1, ⟨Y'.2,
                by rwa [mem_partialEquivClass_iff, liftHatPartial_coe,
                  intersectHyperplane_liftHat] at hY'mem⟩,
                hYW, hWdim⟩,
             fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext (Subtype.ext rfl)⟩
          have hsum_card : (∑ Y ∈ geomFilter F (n + 1)
              (fun Y ↦ ¬ (Y ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n Y = Z),
              if Y ≤ W ∧ Module.finrank F W = Module.finrank F Y + 1 then (1 : ℂ) else 0) =
              ((geomFilter F (n + 1)
                (fun Y ↦ (¬ (Y ≤ hyperplaneSubmodule F n) ∧ intersectHyperplane F n Y = Z) ∧
                  Y ≤ W ∧ Module.finrank F W = Module.finrank F Y + 1)).card : ℂ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            congr 2
            ext Y
            simp only [Finset.mem_filter, mem_geomFilter]
          rw [hsum_card, ← Fintype.card_coe,
            Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ mem_geomFilter F),
            Fintype.card_congr hbij, ← Nat.card_eq_fintype_card, hcardq]
        · simp only [hZU, ↓reduceIte]
          refine Finset.sum_eq_zero fun Y hY ↦ ?_
          have hY' := (mem_geomFilter F).mp hY
          have hnot : ¬ (Y ≤ W ∧ Module.finrank F W = Module.finrank F Y + 1) := fun ⟨hYW, hWdim⟩ ↦
            hZU ⟨hY'.2 ▸ Submodule.comap_mono hYW, by
              have h1 := (finrank_intersectHyperplane F ⟨Y, hY'.1⟩).1
              have h2 := finrank_partial_pos hY'.1
              change Module.finrank F (intersectHyperplane F n Y) = Module.finrank F Y - 1 at h1
              change 1 ≤ Module.finrank F Y at h2
              rw [hY'.2] at h1
              omega⟩
          simp [hnot]
      rw [hlhs]
      by_cases hZU : Z ≤ U ∧ Module.finrank F U = k + 1
      · simp only [hZU, and_self, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single U]
        · rw [thetaOp_apply_of_not_le F _ hW, stdVec_apply_self]
          simp
        · intro T _ hTU
          rw [thetaOp_apply_of_not_le F _ hW, stdVec_apply_of_ne F (Ne.symm hTU)]
        · intro hm; exact absurd ((mem_geomFilter F).mpr hZU) hm
      · simp only [hZU, ↓reduceIte]
        symm
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun T hT ↦ ?_)
        have hT' := (mem_geomFilter F).mp hT
        have hUT : U ≠ T := fun h ↦ hZU (h ▸ hT')
        rw [thetaOp_apply_of_not_le F _ hW, stdVec_apply_of_ne F hUT]
  have hdown_sum :
      (∑ j ∈ Finset.range (n + 1),
        ((φ * (Fintype.card F : ℝ) ^ j : ℝ) : ℂ) •
          downPrimeOp F n j (thetaOp F n (stdVec F Z))) =
      ((Fintype.card F : ℝ) : ℂ) • thetaOp F n
        (∑ j ∈ Finset.range n,
          ((φ * (Fintype.card F : ℝ) ^ j : ℝ) : ℂ) • downLevelOp F n (j + 1) (stdVec F Z)) := by
    have hprime : ∀ j : ℕ,
        downPrimeOp F n j (thetaOp F n (stdVec F Z)) =
          if k = j then thetaOp F n (downLevelOp F n j (stdVec F Z)) else 0 := fun j ↦ by
      split_ifs with hkj
      · subst hkj
        dsimp [downPrimeOp]
        rw [downLevelOp_thetaOp F Z rfl, map_add, LinearMap.map_smul (partialProjOp F n)]
        have hp0 : partialProjOp F n (embedVecOp F n (stdVec F Z)) = 0 := by
          ext Y
          by_cases hY : Y ≤ hyperplaneSubmodule F n
          · exact partialProjOp_apply_of_le F _ hY
          · rw [partialProjOp_apply_of_not_le F _ hY]
            simp [embedVecOp, hY]
        have hp1 : partialProjOp F n (thetaOp F n (downLevelOp F n k (stdVec F Z))) =
            thetaOp F n (downLevelOp F n k (stdVec F Z)) :=
          partialProjOp_eq_self F fun Y hY ↦ thetaOp_apply_of_le F _ hY
        rw [hp0, smul_zero, zero_add, hp1]
      · simp only [downPrimeOp, LinearMap.comp_apply, downLevelOp_thetaOp_of_ne F Z hkj, map_zero]
    simp_rw [hprime]
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0, downLevelOp_zero, LinearMap.zero_apply, map_zero, smul_zero]
        symm
        refine smul_eq_zero_of_right _ ?_
        rw [map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [map_smul, downLevelOp_stdVec]
        simp [k, hk0]
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
        rw [hm, map_sum, Finset.smul_sum, Finset.sum_eq_single m]
        · rw [map_smul, smul_smul]
          congr 1
          push_cast
          rw [pow_succ]
          ring
        · intro j _ hjm
          rw [map_smul, downLevelOp_stdVec]
          simp [k, hm, Ne.symm hjm]
        · intro hmem
          exfalso; apply hmem; rw [Finset.mem_range]; omega
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hm
  have hproj_sum :
      (∑ j ∈ Finset.range (n + 1),
        (((φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ (j + 1) : ℝ) : ℂ) •
          projOp F (n + 1) (j + 1) (thetaOp F n (stdVec F Z))) =
      ((Fintype.card F : ℝ) : ℂ) • thetaOp F n
        (∑ j ∈ Finset.range (n + 1),
          (((φ - 1) / ((Fintype.card F : ℝ) - 1) * (Fintype.card F : ℝ) ^ j : ℝ) : ℂ) •
            projOp F n j (stdVec F Z)) := by
    have hpt : ∀ j : ℕ,
        projOp F (n + 1) (j + 1) (thetaOp F n (stdVec F Z)) =
          thetaOp F n (projOp F n j (stdVec F Z)) := fun j ↦ by
      ext W
      by_cases hWn : W ≤ hyperplaneSubmodule F n
      · rw [projOp_apply, thetaOp_apply_of_le F _ hWn, thetaOp_apply_of_le F _ hWn, ite_self]
      · rw [projOp_apply, thetaOp_apply_of_not_le F _ hWn, thetaOp_apply_of_not_le F _ hWn,
          projOp_apply]
        have h1 := (finrank_intersectHyperplane F ⟨W, hWn⟩).1
        have h2 := finrank_partial_pos hWn
        dsimp at h1 h2
        by_cases hZj : Module.finrank F (intersectHyperplane F n W) = j
        · have hWk : Module.finrank F W = j + 1 := by omega
          simp [hZj, hWk]
        · have hWk : Module.finrank F W ≠ j + 1 := by omega
          simp [hZj, hWk]
    simp_rw [hpt, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, smul_smul]
    congr 1
    push_cast
    rw [pow_succ]
    ring
  rw [adjPrimeOp, adjOp_eq_sum_operators]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_add, smul_add]
  rw [hup, hdown_sum, hproj_sum]

/-- Equation: $\mathcal{A}_{n+1}(\theta_n(v)) = \varphi q^n\,\iota_n(v) +
\mathcal{A}'_n(\theta_n(v))$ for $v \in \mathbb{C}[B_q(n)]$. -/
theorem adjOp_thetaOp_eq_add_adjPrimeOp (n : ℕ) (φ : ℝ) (v : Submodule F (Fin n → F) → ℂ) :
    adjOp F (n + 1) φ (thetaOp F n v) =
      ((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ) • embedVecOp F n v +
        adjPrimeOp F n φ (thetaOp F n v) := by
  classical
  rw [vec_eq_sum_stdVec F v]
  simp only [map_sum, map_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [smul_comm]
  set k := Module.finrank F Z
  have hle : k ≤ n := by simpa [k] using Submodule.finrank_le Z
  have hdown_diff :
      (∑ j ∈ Finset.range (n + 1),
        ((φ * (Fintype.card F : ℝ) ^ j : ℝ) : ℂ) •
          downLevelOp F (n + 1) (j + 1) (thetaOp F n (stdVec F Z))) =
      ((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ) • embedVecOp F n (stdVec F Z) +
        ∑ j ∈ Finset.range (n + 1),
          ((φ * (Fintype.card F : ℝ) ^ j : ℝ) : ℂ) •
            downPrimeOp F n j (thetaOp F n (stdVec F Z)) := by
    have hterm : ∀ j : ℕ,
        downLevelOp F (n + 1) (j + 1) (thetaOp F n (stdVec F Z)) =
          (if k = j then (((Fintype.card F : ℝ) ^ (n - k) : ℝ) : ℂ) • embedVecOp F n (stdVec F Z)
           else 0) +
          downPrimeOp F n j (thetaOp F n (stdVec F Z)) := fun j ↦ by
      split_ifs with hkj
      · subst hkj
        rw [downLevelOp_thetaOp F Z rfl, downPrimeOp, LinearMap.comp_apply,
          downLevelOp_thetaOp F Z rfl, map_add, LinearMap.map_smul (partialProjOp F n)]
        have hp0 : partialProjOp F n (embedVecOp F n (stdVec F Z)) = 0 := by
          ext Y
          by_cases hY : Y ≤ hyperplaneSubmodule F n
          · exact partialProjOp_apply_of_le F _ hY
          · rw [partialProjOp_apply_of_not_le F _ hY]
            simp [embedVecOp, hY]
        have hp1 : partialProjOp F n (thetaOp F n (downLevelOp F n k (stdVec F Z))) =
            thetaOp F n (downLevelOp F n k (stdVec F Z)) :=
          partialProjOp_eq_self F fun Y hY ↦ thetaOp_apply_of_le F _ hY
        rw [hp0, smul_zero, zero_add, hp1]
      · simp only [downPrimeOp, LinearMap.comp_apply, downLevelOp_thetaOp_of_ne F Z hkj, map_zero,
          add_zero]
    simp_rw [hterm, smul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, smul_smul]
      congr 1
      push_cast
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle]
    · intro j _ hjk; simp [Ne.symm hjk]
    · intro hm; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hm
  have hproj0 : projOp F (n + 1) 0 (thetaOp F n (stdVec F Z)) = 0 := by
    ext W
    rw [projOp_apply, Pi.zero_apply]
    by_cases hWn : W ≤ hyperplaneSubmodule F n
    · rw [thetaOp_apply_of_le F _ hWn, ite_self]
    · have := finrank_partial_pos hWn
      have hW0 : Module.finrank F W ≠ 0 := by omega
      simp [hW0]
  rw [adjOp_eq_sum_operators, adjPrimeOp]
  simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_range_succ' _ (n + 1), hproj0, smul_zero, add_zero, hdown_diff]
  simp only [smul_add]
  abel

/-- Combined inductive formula for $\mathcal{A}_{n+1}(\theta_n(v))$. -/
theorem adjOp_thetaOp (n : ℕ) (φ : ℝ) (v : Submodule F (Fin n → F) → ℂ) :
    adjOp F (n + 1) φ (thetaOp F n v) =
      ((φ * (Fintype.card F : ℝ) ^ n : ℝ) : ℂ) • embedVecOp F n v +
        ((Fintype.card F : ℝ) : ℂ) • thetaOp F n (adjOp F n φ v) := by
  rw [adjOp_thetaOp_eq_add_adjPrimeOp, adjPrimeOp_thetaOp]

end InductiveRelations

end Papers.arxiv_2407_17796
