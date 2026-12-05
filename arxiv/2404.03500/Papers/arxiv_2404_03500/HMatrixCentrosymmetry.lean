module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v1),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03500.Subdivisions

import Mathlib.Data.Nat.Choose.Vandermonde
import Papers.arxiv_2404_03500.SimplexCofaceEuler
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph

/-!
# Centrosymmetry of the Face-Uniform `h`-Vector Transformation Matrix

Formalization under standard Lean axioms of the centrosymmetry `h_{i,j} = h_{d-i,d-j}` of the
`h`-vector transformation matrix `H_F` of any geometric face-uniform triangulation `F`
(second part of Proposition 2.1 `[Atha22]`, `main.tex` lines 269–271) in Lili Mu and Volkmar
Welker, *Total positivity and two inequalities by Athanasiadis and Tzanaki*
(`arXiv:2404.03500v1`).

## Main declarations

* `Papers.«arxiv-2404.03500».hMatrix_rev_eq`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v1`), lines 262–271, Proposition 2.1
  (`[Atha22]`): `hMatrix_rev_eq`.

-/

public section

open scoped Matrix BigOperators

namespace Papers.arxiv_2404_03500

section Centrosymmetry

private lemma val_rev_eq {d : ℕ} (i : Fin (d + 1)) : i.rev.val = d - i.val := by
  cases i; simp [Fin.rev]

/-- Geometric local coface Euler characteristic identities for a `FaceUniformTriangulation d`. -/
private theorem coface_identities_of_faceUniformTriangulation {d : ℕ}
    (F : FaceUniformTriangulation d) {u : ℕ} (hu1 : 1 ≤ u) (hud : u ≤ d) :
    (∑ s ∈ Finset.Icc 1 u, (-1 : ℤ) ^ (s - 1) * (F.f (s - 1) (u - 1) : ℤ) = 1) ∧
    ∀ r ∈ Finset.Icc 1 u,
      ∑ s ∈ Finset.Icc r u, (-1 : ℤ) ^ (d - s) * (s.choose r : ℤ) * (F.f (s - 1) (u - 1) : ℤ) =
        (-1 : ℤ) ^ (d - u) * interiorFaceCount F r u := by
  classical
  obtain ⟨s₀, -, hs₀_card⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin d))) (n := u) (by simp [hud])
  have hs₀_ne : s₀.Nonempty := Finset.card_pos.mp (by omega)
  let e : Fin u ≃ s₀ :=
    (finCongr ((Fintype.card_coe s₀).trans hs₀_card)).symm.trans (Fintype.equivFin s₀).symm
  let Δs₀ : Set (Fin d →₀ ℝ) :=
    convexHull ℝ ((s₀.image (stdFinsuppVertex d) : Finset (Fin d →₀ ℝ)) : Set (Fin d →₀ ℝ))
  let faces_u : Finset (Finset (Fin d →₀ ℝ)) :=
    F.finite_model.toFinset.filter fun τ ↦ convexHull ℝ (τ : Set (Fin d →₀ ℝ)) ⊆ Δs₀
  let V_u : Finset (Fin d →₀ ℝ) := faces_u.biUnion id
  let Γ : AbstractSimplicialComplex V_u :=
    { faces := {ρ : Finset V_u | ρ.image Subtype.val ∈ faces_u}
      isRelLowerSet_faces := fun ρ hρ ↦ by
        obtain ⟨hτM, hτsub⟩ := Finset.mem_filter.mp hρ
        have hτM' := F.finite_model.mem_toFinset.mp hτM
        refine ⟨Finset.image_nonempty.mp (F.model.nonempty_of_mem_faces hτM'),
          fun η hηρ hη_ne ↦ Finset.mem_filter.mpr ⟨F.finite_model.mem_toFinset.mpr
            (F.model.down_closed hτM' (Finset.image_subset_image hηρ) (hη_ne.image _)),
            (convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image hηρ))).trans
              hτsub⟩⟩
      singleton_mem := fun v ↦ by
        obtain ⟨τ, hτ, hvτ⟩ := Finset.mem_biUnion.mp v.2
        obtain ⟨hτM, hτsub⟩ := Finset.mem_filter.mp hτ
        have hτM' := F.finite_model.mem_toFinset.mp hτM
        simp only [Set.mem_ofPred_eq, Finset.image_singleton]
        exact Finset.mem_filter.mpr ⟨F.finite_model.mem_toFinset.mpr
          (F.model.down_closed hτM' (Finset.singleton_subset_iff.mpr hvτ)
            (Finset.singleton_nonempty _)),
          (convexHull_mono (by simpa using hvτ)).trans hτsub⟩ }
  have hρ_iff : ∀ ρ : Finset V_u, ρ ∈ Γ ↔ ρ.image Subtype.val ∈ faces_u := fun _ ↦ Iff.rfl
  have hbij_faces : ∀ k : ℕ, (Finset.univ.filter fun ρ : Finset V_u ↦ ρ ∈ Γ ∧ ρ.card = k).card =
      (faces_u.filter fun τ ↦ τ.card = k).card := fun k ↦
    Finset.card_bij (fun ρ _ ↦ ρ.image Subtype.val)
      (fun ρ hρ ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hρ).2.1, by
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
          (Finset.mem_filter.mp hρ).2.2]⟩)
      (fun _ _ _ _ h ↦ Finset.image_injective Subtype.val_injective h)
      fun τ hτ ↦ by
        obtain ⟨hτu, hτc⟩ := Finset.mem_filter.mp hτ
        let ρ : Finset V_u := V_u.attach.filter fun v ↦ v.1 ∈ τ
        have himg : ρ.image Subtype.val = τ := by
          ext y; simp only [ρ, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
            Subtype.exists]
          exact ⟨fun ⟨a, _, ha, hya⟩ ↦ hya ▸ ha,
            fun hy ↦ ⟨y, Finset.mem_biUnion.mpr ⟨τ, hτu, hy⟩, hy, rfl⟩⟩
        exact ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hρ_iff ρ).mpr (himg.symm ▸ hτu),
          by rw [← Finset.card_image_of_injective ρ Subtype.val_injective, himg, hτc]⟩, himg⟩
  have hf_card : ∀ s ∈ Finset.Icc 1 u,
      (Finset.univ.filter fun ρ : Finset V_u ↦ ρ ∈ Γ ∧ ρ.card = s).card =
        F.f (s - 1) (u - 1) := fun s hs ↦ by
    obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs
    rw [hbij_faces s, ← hs₀_card, ← F.face_uniform hs₀_ne (s - 1), ← Set.ncard_coe_finset]
    congr 1; ext τ; simp only [Finset.mem_coe, Finset.mem_filter, faces_u, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Nat.sub_add_cancel hs1, Δs₀, and_assoc]
  have hv_mem : ∀ v : V_u, (∀ c, 0 ≤ v.1 c) ∧ v.1.sum (fun _ r ↦ r) = 1 ∧ v.1.support ⊆ s₀ := by
    intro v; obtain ⟨τ, hτ, hvτ⟩ := Finset.mem_biUnion.mp v.2
    exact mem_convexHull_stdFinsuppVertex_iff.mp
      ((Finset.mem_filter.mp hτ).2 (subset_convexHull ℝ _ (Finset.mem_coe.mpr hvτ)))
  let ψ : AbstractSimplicialComplex.Realization Γ → Fin d →₀ ℝ :=
    fun x ↦ Finsupp.linearCombination ℝ (Subtype.val : V_u → Fin d →₀ ℝ) x.1
  have hψ_mem : ∀ x, (∀ c, 0 ≤ ψ x c) ∧ (ψ x).sum (fun _ r ↦ r) = 1 ∧ (ψ x).support ⊆ s₀ := by
    intro x
    have hsupp := (Finsupp.mem_supported ℝ x.1).mpr Finset.Subset.rfl
    have hmem : ψ x ∈ Δs₀ := by
      have hρ := AbstractSimplicialComplex.support_mem Γ x
      refine (Finset.mem_filter.mp hρ).2 ?_
      rw [show ψ x = ∑ v ∈ x.1.support, x.1 v • v.1 from
        Finsupp.linearCombination_apply_of_mem_supported ℝ hsupp]
      exact (convex_convexHull ℝ _).sum_mem
        (fun v _ ↦ AbstractSimplicialComplex.Realization.nonneg Γ x v)
        (by rw [← Finsupp.sum_of_support_subset x.1 Finset.Subset.rfl (fun _ r ↦ r) (by simp)]
            exact AbstractSimplicialComplex.Realization.sum_eq_one Γ x)
        fun v hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
    exact mem_convexHull_stdFinsuppVertex_iff.mp hmem
  have hψ_inj : Function.Injective ψ := by
    intro x₁ x₂ hψ_eq
    have hconv : ∀ x : AbstractSimplicialComplex.Realization Γ,
        ψ x ∈ convexHull ℝ ((x.1.support.image Subtype.val : Finset _) : Set _) := fun x ↦ by
      rw [show ψ x = ∑ v ∈ x.1.support, x.1 v • v.1 from
        Finsupp.linearCombination_apply_of_mem_supported ℝ
          ((Finsupp.mem_supported ℝ x.1).mpr Finset.Subset.rfl)]
      exact (convex_convexHull ℝ _).sum_mem
        (fun v _ ↦ AbstractSimplicialComplex.Realization.nonneg Γ x v)
        (by rw [← Finsupp.sum_of_support_subset x.1 Finset.Subset.rfl (fun _ r ↦ r) (by simp)]
            exact AbstractSimplicialComplex.Realization.sum_eq_one Γ x)
        fun v hv ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hv))
    have hτ₁ : x₁.1.support.image Subtype.val ∈ F.model.faces :=
      F.finite_model.mem_toFinset.mp (Finset.mem_filter.mp
        (AbstractSimplicialComplex.support_mem Γ x₁)).1
    have hτ₂ : x₂.1.support.image Subtype.val ∈ F.model.faces :=
      F.finite_model.mem_toFinset.mp (Finset.mem_filter.mp
        (AbstractSimplicialComplex.support_mem Γ x₂)).1
    have hinter := F.model.inter_subset_convexHull hτ₁ hτ₂ ⟨hconv x₁, hψ_eq ▸ hconv x₂⟩
    rw [← Finset.coe_inter, Finset.convexHull_eq] at hinter
    obtain ⟨w, _, hw_sum, hw_cm⟩ := hinter
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hw_cm; simp only [id_eq] at hw_cm
    have hind_x : ∀ (x : AbstractSimplicialComplex.Realization Γ)
        (hI : x₁.1.support.image Subtype.val ∩ x₂.1.support.image Subtype.val ⊆
          x.1.support.image Subtype.val)
        (hx_eq : ψ x = ∑ y ∈ x₁.1.support.image Subtype.val ∩
          x₂.1.support.image Subtype.val, w y • y) (v : V_u),
        x.1 v = if v.1 ∈ x₁.1.support.image Subtype.val ∩
          x₂.1.support.image Subtype.val then w v.1 else 0 := by
      intro x hI hx_eq v
      let τ := x.1.support.image Subtype.val
      let I := x₁.1.support.image Subtype.val ∩ x₂.1.support.image Subtype.val
      have hτM : τ ∈ F.model.faces := F.finite_model.mem_toFinset.mp
        (Finset.mem_filter.mp (AbstractSimplicialComplex.support_mem Γ x)).1
      let emb : x.1.support ↪ τ :=
        ⟨fun a ↦ ⟨a.1.1, Finset.mem_image_of_mem _ a.2⟩,
          fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun q : τ ↦ q.1) h))⟩
      have hind_supp : AffineIndependent ℝ (fun a : x.1.support ↦ a.1.1) :=
        (F.model.indep hτM).comp_embedding emb
      let c₁ : x.1.support → ℝ := fun a ↦ x.1 a.1
      let c₂ : x.1.support → ℝ := fun a ↦ if a.1.1 ∈ I then w a.1.1 else 0
      have hs₁ : ∑ a : x.1.support, c₁ a = 1 := by
        change ∑ a ∈ x.1.support.attach, x.1 a.1 = 1
        rw [Finset.sum_attach x.1.support (fun v' ↦ x.1 v')]
        simpa [Finsupp.sum] using AbstractSimplicialComplex.Realization.sum_eq_one Γ x
      have hs₂ : ∑ a : x.1.support, c₂ a = 1 := by
        change ∑ a ∈ x.1.support.attach, (if a.1.1 ∈ I then w a.1.1 else 0) = 1
        rw [Finset.sum_attach x.1.support (fun v' ↦ if v'.1 ∈ I then w v'.1 else 0),
          ← Finset.sum_image (f := fun y ↦ if y ∈ I then w y else 0) Subtype.val_injective.injOn,
          show x.1.support.image Subtype.val = τ from rfl, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hI, hw_sum]
      have hcomb : ∑ a : x.1.support, c₁ a • a.1.1 = ∑ a : x.1.support, c₂ a • a.1.1 := by
        have hl : ∑ a : x.1.support, c₁ a • a.1.1 = ψ x := by
          change ∑ a ∈ x.1.support.attach, x.1 a.1 • a.1.1 = ψ x
          rw [Finset.sum_attach x.1.support (fun v' ↦ x.1 v' • v'.1)]
          exact (Finsupp.linearCombination_apply_of_mem_supported ℝ
            ((Finsupp.mem_supported ℝ x.1).mpr Finset.Subset.rfl)).symm
        have hr : ∑ a : x.1.support, c₂ a • a.1.1 = ∑ y ∈ I, w y • y := by
          have hite : ∀ y : Fin d →₀ ℝ, (if y ∈ I then w y else 0) • y =
              if y ∈ I then w y • y else 0 := fun y ↦ by by_cases hy : y ∈ I <;> simp [hy]
          change ∑ a ∈ x.1.support.attach, (if a.1.1 ∈ I then w a.1.1 else 0) • a.1.1 = _
          rw [Finset.sum_attach x.1.support (fun v' ↦ (if v'.1 ∈ I then w v'.1 else 0) • v'.1),
            ← Finset.sum_image (f := fun y ↦ (if y ∈ I then w y else 0) • y)
              Subtype.val_injective.injOn, show x.1.support.image Subtype.val = τ from rfl,
            Finset.sum_congr rfl fun y _ ↦ hite y, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.mpr hI]
        rw [hl, hr, hx_eq]
      have heq_c := hind_supp.eq_of_sum_eq_sum (hs₁.trans hs₂.symm) hcomb
      by_cases hv : v ∈ x.1.support
      · exact heq_c ⟨v, hv⟩ (Finset.mem_univ _)
      · rw [Finsupp.notMem_support_iff.mp hv, ite_eq_right fun hvI ↦ hv ?_]
        obtain ⟨v', hv', hv'eq⟩ := Finset.mem_image.mp (hI hvI)
        exact Subtype.val_injective hv'eq ▸ hv'
    exact Subtype.ext (Finsupp.ext fun v ↦
      (hind_x x₁ Finset.inter_subset_left hw_cm.symm v).trans
        (hind_x x₂ Finset.inter_subset_right (hψ_eq.symm.trans hw_cm.symm) v).symm)
  let φ : AbstractSimplicialComplex.Realization Γ → ↥(CoordSimplex u) := fun x ↦
    ⟨fun k ↦ ψ x (e k).1, ⟨fun k ↦ (hψ_mem x).1 (e k).1, by
      have hs1 := (hψ_mem x).2.1
      rw [Finsupp.sum_of_support_subset (ψ x) (hψ_mem x).2.2 (fun _ r ↦ r) (by simp),
        ← Finset.sum_attach s₀ (fun c ↦ ψ x c)] at hs1
      rw [← hs1, ← Finset.univ_eq_attach]
      exact Fintype.sum_equiv e (fun k ↦ ψ x (e k).1) (fun a ↦ ψ x a.1) fun _ ↦ rfl⟩⟩
  have hφ_inj : Function.Injective φ := fun x₁ x₂ hφ_eq ↦ hψ_inj <| by
    ext c; by_cases hc : c ∈ s₀
    · have := congrFun (congrArg Subtype.val hφ_eq) (e.symm ⟨c, hc⟩)
      simpa [φ] using this
    · rw [Finsupp.notMem_support_iff.mp fun hm ↦ hc ((hψ_mem x₁).2.2 hm),
        Finsupp.notMem_support_iff.mp fun hm ↦ hc ((hψ_mem x₂).2.2 hm)]
  have hφ_surj : Function.Surjective φ := fun z ↦ by
    let y : Fin d →₀ ℝ := ∑ k : Fin u, z.1 k • stdFinsuppVertex d (e k).1
    have hy_Δ : y ∈ Δs₀ := (convex_convexHull ℝ _).sum_mem (fun k _ ↦ z.2.1 k) z.2.2
      fun k _ ↦ subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (e k).2))
    dsimp only [Δs₀] at hy_Δ; rw [F.face_union hs₀_ne] at hy_Δ
    obtain ⟨τ, hτM, hsub_u⟩ := Set.mem_iUnion₂.mp hy_Δ
    obtain ⟨hτ_Δ, hy_τ⟩ := Set.mem_iUnion.mp hsub_u
    have hτ_fu : τ ∈ faces_u := Finset.mem_filter.mpr ⟨F.finite_model.mem_toFinset.mpr hτM, hτ_Δ⟩
    let ρ : Finset V_u := V_u.attach.filter fun v ↦ v.1 ∈ τ
    have himg : ρ.image Subtype.val = τ := by
      ext q; simp only [ρ, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
        Subtype.exists]
      exact ⟨fun ⟨a, _, ha, hqa⟩ ↦ hqa ▸ ha,
        fun hq ↦ ⟨q, Finset.mem_biUnion.mpr ⟨τ, hτ_fu, hq⟩, hq, rfl⟩⟩
    have hρ : ρ ∈ Γ := (hρ_iff ρ).mpr (himg.symm ▸ hτ_fu)
    have hrange_ρ : (Subtype.val : V_u → Fin d →₀ ℝ) '' (ρ : Set V_u) =
        Set.range ((Subtype.val : V_u → Fin d →₀ ℝ) ∘ (Subtype.val : ρ → V_u)) := by
      ext q; simp
    rw [← himg, Finset.coe_image, hrange_ρ, ← Finset.range_linearCombination_standardSimplex]
      at hy_τ
    obtain ⟨z₀, hz₀⟩ := hy_τ
    let x := AbstractSimplicialComplex.faceInclusion Γ ⟨ρ, hρ⟩ z₀
    have hψx : ψ x = y := by
      have hsupp : z₀.1 ∈ Finsupp.supported ℝ ℝ (ρ : Set V_u) :=
        (Finsupp.mem_supported ℝ z₀.1).mpr
          (AbstractSimplicialComplex.StandardSimplex.support_subset z₀)
      rw [← hz₀]; simp only [ψ, x, AbstractSimplicialComplex.faceInclusion_val,
        Finsupp.linearCombination_apply_of_mem_supported ℝ hsupp, Fintype.linearCombination_apply,
        Finset.univ_eq_attach]
      exact (Finset.sum_attach ρ fun v ↦ z₀.1 v • v.1).symm
    refine ⟨x, Subtype.ext <| funext fun k ↦ ?_⟩
    change ψ x (e k).1 = z.1 k
    rw [hψx]; simp only [y, Finset.sum_apply', Finsupp.smul_apply, smul_eq_mul,
      stdFinsuppVertex_apply]
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ by
      have hne : (e k').1 ≠ (e k).1 := fun h ↦ hk' (e.injective (Subtype.ext h))
      rw [ite_eq_right hne, mul_zero]) (by simp), ite_eq_left rfl, mul_one]
  have hφ_cont : Continuous φ := by
    have hφ_coord : ∀ x k, (φ x).1 k = ∑ v : V_u, x.1 v * v.1 (e k).1 := fun x k ↦ by
      simp [φ, ψ, Finsupp.linearCombination_apply, Finsupp.sum_fintype, Finset.sum_apply']
    refine Continuous.subtype_mk (continuous_pi fun k ↦ ?_) _
    change Continuous fun x ↦ (φ x).1 k
    simp_rw [hφ_coord]
    exact continuous_finsetSum _ fun v _ ↦
      ((continuous_apply v).comp (AbstractSimplicialComplex.continuous_realization_coe Γ)).mul
        continuous_const
  let homeo : AbstractSimplicialComplex.Realization Γ ≃ₜ ↥(CoordSimplex u) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩) hφ_cont
  have hcard_le_u : ∀ σ : TauCeti.SetLike.Face Γ, σ.1.card ∈ Finset.Icc 1 u := fun σ ↦ by
    have hne := Γ.isRelLowerSet_faces.prop_of_mem σ.2
    have hpos : 1 ≤ σ.1.card := Finset.card_pos.mpr hne
    refine Finset.mem_Icc.mpr ⟨hpos, ?_⟩
    by_contra! hgt
    have hf0 : F.f (σ.1.card - 1) (u - 1) = 0 := F.f_eq_zero_of_lt (by omega) (by omega)
    have hpos_f : 0 < F.f (σ.1.card - 1) (u - 1) := by
      have heq_set : ((faces_u.filter fun τ ↦ τ.card = σ.1.card) : Set _) =
          {τ | τ ∈ F.model.faces ∧ convexHull ℝ (τ : Set _) ⊆ Δs₀ ∧
            τ.card = σ.1.card - 1 + 1} := by
        ext τ; simp [faces_u, Nat.sub_add_cancel hpos, and_assoc]
      have hmem_f : σ.1.image Subtype.val ∈ faces_u.filter (fun τ ↦ τ.card = σ.1.card) :=
        Finset.mem_filter.mpr ⟨σ.2, Finset.card_image_of_injective _ Subtype.val_injective⟩
      rw [← hs₀_card, ← F.face_uniform hs₀_ne (σ.1.card - 1)]
      change 0 < {τ | τ ∈ F.model.faces ∧ convexHull ℝ (τ : Set _) ⊆ Δs₀ ∧
        τ.card = σ.1.card - 1 + 1}.ncard
      rw [← heq_set, Set.ncard_coe_finset]
      exact Finset.card_pos.mpr ⟨_, hmem_f⟩
    omega
  have hpart1 : ∑ s ∈ Finset.Icc 1 u, (-1 : ℤ) ^ (s - 1) * (F.f (s - 1) (u - 1) : ℤ) = 1 := by
    have hec : TauCeti.eulerChar (AbstractSimplicialComplex.Realization Γ) = 1 := by
      have := contractibleSpace_coordSimplex hu1
      rw [homeo.eulerChar_eq]; exact eulerChar_coordSimplex hu1
    rw [AbstractSimplicialComplex.eulerChar_realization Γ, finsum_eq_sum_of_fintype] at hec
    refine Eq.trans ?_ hec; symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : TauCeti.SetLike.Face Γ ↦ σ.1.card)
      (fun σ _ ↦ hcard_le_u σ)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs
    have hcard_f : (Finset.univ.filter fun σ : TauCeti.SetLike.Face Γ ↦ σ.1.card = s).card =
        F.f (s - 1) (u - 1) := by
      rw [← hf_card s hs]
      exact Finset.card_bij (fun σ _ ↦ σ.1)
        (fun σ hσ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2, (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun ρ hρ ↦ ⟨⟨ρ, (Finset.mem_filter.mp hρ).2.1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hρ).2.2⟩, rfl⟩
    rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2], Finset.sum_const,
      hcard_f, nsmul_eq_mul, mul_comm,
      show (-1 : ℤ) ^ (s + 1) = (-1 : ℤ) ^ (s - 1) by
        obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' hs1; simp [pow_add]]
  refine ⟨hpart1, fun r hr ↦ ?_⟩
  obtain ⟨hr1, hru⟩ := Finset.mem_Icc.mp hr
  let faces_r := Finset.univ.filter fun σ : TauCeti.SetLike.Face Γ ↦ σ.1.card = r
  have hdouble : (∑ σ ∈ faces_r, ∑ τ ∈ Finset.univ.filter (fun τ : Finset V_u ↦ τ ∈ Γ ∧ σ.1 ⊆ τ),
      (-1 : ℤ) ^ (τ.card - 1)) =
      ∑ s ∈ Finset.Icc r u, (-1 : ℤ) ^ (s - 1) * (s.choose r : ℤ) * (F.f (s - 1) (u - 1) : ℤ) := by
    have hswap : (∑ σ ∈ faces_r, ∑ τ ∈ Finset.univ.filter (fun τ : Finset V_u ↦ τ ∈ Γ ∧ σ.1 ⊆ τ),
        (-1 : ℤ) ^ (τ.card - 1)) =
        ∑ τ ∈ Finset.univ.filter (fun τ : Finset V_u ↦ τ ∈ Γ ∧ r ≤ τ.card),
          (τ.card.choose r : ℤ) * (-1 : ℤ) ^ (τ.card - 1) := by
      have hl : (∑ σ ∈ faces_r, ∑ τ ∈ Finset.univ.filter (fun τ : Finset V_u ↦ τ ∈ Γ ∧ σ.1 ⊆ τ),
          (-1 : ℤ) ^ (τ.card - 1)) =
          ∑ p ∈ (faces_r ×ˢ Finset.univ.filter (fun τ : Finset V_u ↦ τ ∈ Γ ∧ r ≤ τ.card)).filter
            (fun p ↦ p.1.1 ⊆ p.2), (-1 : ℤ) ^ (p.2.card - 1) := by
        symm; rw [Finset.sum_filter, Finset.sum_product]; symm
        refine Finset.sum_congr rfl fun σ hσ ↦ ?_
        rw [← Finset.sum_filter]
        congr 1; ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨hτΓ, hsub⟩ ↦
            ⟨⟨hτΓ, (Finset.mem_filter.mp hσ).2 ▸ Finset.card_le_card hsub⟩, hsub⟩,
          fun ⟨⟨hτΓ, _⟩, hsub⟩ ↦ ⟨hτΓ, hsub⟩⟩
      rw [hl, Finset.sum_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun τ hτ ↦ ?_
      obtain ⟨_, hτΓ, _⟩ := Finset.mem_filter.mp hτ
      dsimp only
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 2
      rw [← Finset.card_powersetCard r τ]
      exact Finset.card_bij (fun σ _ ↦ σ.1)
        (fun σ hσ ↦ Finset.mem_powersetCard.mpr ⟨(Finset.mem_filter.mp hσ).2,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        fun ρ hρ ↦ by
          obtain ⟨hρτ, hρc⟩ := Finset.mem_powersetCard.mp hρ
          exact ⟨⟨ρ, Γ.isRelLowerSet_faces.mem_of_le hτΓ hρτ (Finset.card_pos.mp (by omega))⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hρc⟩, hρτ⟩, rfl⟩
    rw [hswap, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc r u) (g := Finset.card)
      fun τ hτ ↦ Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hτ).2.2,
        (Finset.mem_Icc.mp (hcard_le_u ⟨τ, (Finset.mem_filter.mp hτ).2.1⟩)).2⟩]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    obtain ⟨hrs, hsu⟩ := Finset.mem_Icc.mp hs
    have hfilt_s : (Finset.univ.filter (fun τ : Finset V_u ↦ τ ∈ Γ ∧ r ≤ τ.card)).filter
        (fun τ ↦ τ.card = s) = Finset.univ.filter (fun τ : Finset V_u ↦ τ ∈ Γ ∧ τ.card = s) := by
      ext τ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2 ▸ hrs⟩, h2⟩⟩
    rw [hfilt_s, Finset.sum_congr rfl fun τ hτ ↦ by rw [(Finset.mem_filter.mp hτ).2.2],
      Finset.sum_const, hf_card s (Finset.mem_Icc.mpr ⟨by omega, hsu⟩), nsmul_eq_mul]
    ring
  have hint_iff : ∀ σ ∈ faces_r,
      (∀ k : Fin u, 0 < (homeo (faceBarycenterPoint Γ σ)).1 k) ↔
        (σ.1.biUnion fun v ↦ v.1.support) = s₀ := fun σ hσ ↦ by
    have hσ_c : σ.1.card = r := (Finset.mem_filter.mp hσ).2
    have hcoord_σ : ∀ k : Fin u,
        (homeo (faceBarycenterPoint Γ σ)).1 k =
          (r : ℝ)⁻¹ * ∑ v ∈ σ.1, v.1 (e k).1 := fun k ↦ by
      change Finsupp.linearCombination ℝ (Subtype.val : V_u → Fin d →₀ ℝ)
        (faceBarycenterPoint Γ σ : V_u →₀ ℝ) (e k).1 = _
      have hv_eq : (faceBarycenterPoint Γ σ : V_u →₀ ℝ) =
          AbstractSimplicialComplex.faceBarycenter Γ σ :=
        faceBarycenterPoint_coe Γ σ
      have hsupp : (AbstractSimplicialComplex.faceBarycenter Γ σ) ∈
          Finsupp.supported ℝ ℝ (σ.1 : Set V_u) :=
        (Finsupp.mem_supported ℝ _).mpr fun v hv ↦ by
          by_contra hnot
          have hfb := AbstractSimplicialComplex.faceBarycenter_apply Γ σ v
          rw [ite_eq_right (show v ∉ σ.1 from hnot)] at hfb
          exact (Finsupp.mem_support_iff.mp hv) hfb
      rw [hv_eq, Finsupp.linearCombination_apply_of_mem_supported ℝ hsupp, Finset.sum_apply']
      simp only [Finsupp.smul_apply, smul_eq_mul, AbstractSimplicialComplex.faceBarycenter_apply]
      rw [Finset.sum_congr rfl fun v hv ↦ by rw [ite_eq_left hv], ← Finset.mul_sum, hσ_c]
    have hsub_s₀ : (σ.1.biUnion fun v ↦ v.1.support) ⊆ s₀ :=
      Finset.biUnion_subset.mpr fun v _ ↦ (hv_mem v).2.2
    refine ⟨fun hall ↦ Finset.Subset.antisymm hsub_s₀ fun c hc ↦ ?_, fun heq_s₀ k ↦ ?_⟩
    · have hpos_k := hall (e.symm ⟨c, hc⟩)
      rw [hcoord_σ, show (e (e.symm ⟨c, hc⟩)).1 = c by simp] at hpos_k
      have hsum_pos : 0 < ∑ v ∈ σ.1, v.1 c :=
        (mul_pos_iff_of_pos_left (inv_pos.mpr (by positivity))).mp hpos_k
      have hlt_sum : ∑ _ ∈ σ.1, (0 : ℝ) < ∑ v ∈ σ.1, v.1 c := by
        rwa [Finset.sum_const_zero]
      obtain ⟨v, hvσ, hvc⟩ := Finset.exists_lt_of_sum_lt hlt_sum
      exact Finset.mem_biUnion.mpr ⟨v, hvσ, Finsupp.mem_support_iff.mpr hvc.ne'⟩
    · rw [hcoord_σ]
      have hm_e : (e k).1 ∈ σ.1.biUnion fun v ↦ v.1.support := heq_s₀.symm ▸ (e k).2
      obtain ⟨v, hvσ, hvk⟩ := Finset.mem_biUnion.mp hm_e
      have hv_pos : 0 < v.1 (e k).1 :=
        ((hv_mem v).1 (e k).1).lt_of_ne' (Finsupp.mem_support_iff.mp hvk)
      exact mul_pos (inv_pos.mpr (by positivity))
        (Finset.sum_pos' (fun w _ ↦ (hv_mem w).1 (e k).1) ⟨v, hvσ, hv_pos⟩)
  let N_int (ω : Finset (Fin d)) : ℕ :=
    (faces_r.filter fun σ ↦ (σ.1.biUnion fun v ↦ v.1.support) = ω).card
  have hclosed_η : ∀ η : Finset (Fin d), η.Nonempty → η ⊆ s₀ →
      ∑ ω ∈ η.powerset.filter Finset.Nonempty, (N_int ω : ℤ) =
        (F.f (r - 1) (η.card - 1) : ℤ) := fun η hη_ne hη_s₀ ↦ by
    rw [← F.face_uniform hη_ne (r - 1)]
    have hset_eq : {τ : Finset (Fin d →₀ ℝ) | τ ∈ F.model.faces ∧
        convexHull ℝ (τ : Set (Fin d →₀ ℝ)) ⊆
          convexHull ℝ ((η.image (stdFinsuppVertex d) : Finset (Fin d →₀ ℝ)) :
            Set (Fin d →₀ ℝ)) ∧
        τ.card = r - 1 + 1} =
        (fun σ : TauCeti.SetLike.Face Γ ↦ σ.1.image Subtype.val) ''
          ((faces_r.filter fun σ ↦ (σ.1.biUnion fun v ↦ v.1.support) ⊆ η) : Set _) := by
      ext τ; simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
        faces_r, Finset.mem_univ, true_and, Nat.sub_add_cancel hr1]
      refine ⟨fun ⟨hτM, hτ_η, hτc⟩ ↦ ?_, fun ⟨σ, ⟨hσc, hσ_η⟩, hστ⟩ ↦ ?_⟩
      · have hτ_s₀ : convexHull ℝ (τ : Set _) ⊆ Δs₀ :=
          hτ_η.trans (convexHull_mono (Finset.coe_subset.mpr (Finset.image_subset_image hη_s₀)))
        have hτ_fu : τ ∈ faces_u :=
          Finset.mem_filter.mpr ⟨F.finite_model.mem_toFinset.mpr hτM, hτ_s₀⟩
        let ρ : Finset V_u := V_u.attach.filter fun v ↦ v.1 ∈ τ
        have himg : ρ.image Subtype.val = τ := by
          ext y; simp only [ρ, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
            Subtype.exists]
          exact ⟨fun ⟨a, _, ha, hya⟩ ↦ hya ▸ ha,
            fun hy ↦ ⟨y, Finset.mem_biUnion.mpr ⟨τ, hτ_fu, hy⟩, hy, rfl⟩⟩
        refine ⟨⟨ρ, (hρ_iff ρ).mpr (himg.symm ▸ hτ_fu)⟩, ⟨by
          rw [← Finset.card_image_of_injective ρ Subtype.val_injective, himg, hτc],
          Finset.biUnion_subset.mpr fun v hv ↦ ?_⟩, himg⟩
        have hv_τ : v.1 ∈ convexHull ℝ (τ : Set _) :=
          subset_convexHull ℝ _ (Finset.mem_coe.mpr (himg ▸ Finset.mem_image_of_mem _ hv))
        exact (mem_convexHull_stdFinsuppVertex_iff.mp (hτ_η hv_τ)).2.2
      · subst hστ
        refine ⟨F.finite_model.mem_toFinset.mp (Finset.mem_filter.mp σ.2).1,
          convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _),
          by rw [Finset.card_image_of_injective _ Subtype.val_injective, hσc]⟩
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        exact mem_convexHull_stdFinsuppVertex_iff.mpr
          ⟨(hv_mem v).1, (hv_mem v).2.1,
            (Finset.subset_biUnion_of_mem (fun u : V_u ↦ u.1.support) hv).trans hσ_η⟩
    rw [hset_eq, Set.ncard_image_of_injective _ (fun _ _ h ↦ Subtype.ext
      (Finset.image_injective Subtype.val_injective h)), Set.ncard_coe_finset]
    norm_cast; symm
    rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      hne (h1.symm.trans h2))]
    congr 1; ext σ; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_powerset]
    refine ⟨fun ⟨hσr, hsub⟩ ↦ ⟨σ.1.biUnion fun v ↦ v.1.support, ⟨hsub, ?_⟩, hσr, rfl⟩,
      fun ⟨_, ⟨hωη, _⟩, hσr, rfl⟩ ↦ ⟨hσr, hωη⟩⟩
    obtain ⟨v, hv⟩ := Γ.isRelLowerSet_faces.prop_of_mem σ.2
    have hv_ne : v.1.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]; rintro h0
      have hs1 := (hv_mem v).2.1; simp [h0] at hs1
    exact hv_ne.mono (Finset.subset_biUnion_of_mem (fun u : V_u ↦ u.1.support) hv)
  have hN_int_eq : ∀ m : ℕ, ∀ ω : Finset (Fin d), ω.Nonempty → ω ⊆ s₀ → ω.card = m →
      (N_int ω : ℤ) = interiorFaceCount F r m := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro ω hω_ne hω_s₀ hm_card
      have hm_pos : 1 ≤ m := hm_card ▸ Finset.card_pos.mpr hω_ne
      have htot := hclosed_η ω hω_ne hω_s₀
      rw [show (ω.powerset.filter Finset.Nonempty) =
          insert ω (ω.powerset.filter fun t ↦ t.Nonempty ∧ t ⊂ ω) by
        ext t; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert,
          Finset.ssubset_iff_subset_ne]; grind, Finset.sum_insert (by simp)] at htot
      have hprop : ∑ η ∈ ω.powerset.filter (fun t ↦ t.Nonempty ∧ t ⊂ ω), (N_int η : ℤ) =
          ∑ k ∈ Finset.Icc 1 (m - 1), (m.choose k : ℤ) * interiorFaceCount F r k := by
        rw [Finset.sum_congr rfl fun η hη ↦ by
            obtain ⟨_, hne_η, hss_η⟩ := Finset.mem_filter.mp hη
            exact ih η.card (hm_card ▸ Finset.card_lt_card hss_η) η hne_η
              (hss_η.subset.trans hω_s₀) rfl,
          show (ω.powerset.filter fun t ↦ t.Nonempty ∧ t ⊂ ω) =
              (Finset.Icc 1 (m - 1)).biUnion fun k ↦ ω.powersetCard k by
            ext η; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
              Finset.mem_Icc, Finset.mem_powersetCard, Finset.ssubset_def]
            refine ⟨fun ⟨hηω, hne_η, _, hnot⟩ ↦ ?_, fun ⟨k, ⟨hk1, hkm⟩, hηω, hkc⟩ ↦ ?_⟩
            · have := hm_card ▸ Finset.card_lt_card ⟨hηω, hnot⟩
              exact ⟨η.card, ⟨Finset.card_pos.mpr hne_η, by omega⟩, hηω, rfl⟩
            · refine ⟨hηω, Finset.card_pos.mp (by omega), hηω, fun hωη ↦ ?_⟩
              have := Finset.card_le_card hωη; omega,
          Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
            hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_congr rfl (fun η hη ↦
            congrArg (interiorFaceCount F r) (Finset.mem_powersetCard.mp hη).2),
          Finset.sum_const, Finset.card_powersetCard, hm_card, nsmul_eq_mul]
      have hfull := sum_choose_mul_interiorFaceCount F hr1 hm_pos
      rw [show Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp; omega), Nat.choose_self, Nat.cast_one, one_mul] at hfull
      rw [hm_card, hprop] at htot; linarith
  have hrhs_sum : (∑ σ ∈ faces_r,
      if ∀ k : Fin u, 0 < (homeo (faceBarycenterPoint Γ σ)).1 k
      then (-1 : ℤ) ^ (u - 1) else 0) = (-1 : ℤ) ^ (u - 1) * interiorFaceCount F r u := by
    rw [Finset.sum_congr rfl fun σ hσ ↦ if_congr (hint_iff σ hσ) rfl rfl,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      hN_int_eq u s₀ hs₀_ne Finset.Subset.rfl hs₀_card]
  have heq_base : ∑ s ∈ Finset.Icc r u,
      (-1 : ℤ) ^ (s - 1) * (s.choose r : ℤ) * (F.f (s - 1) (u - 1) : ℤ) =
      (-1 : ℤ) ^ (u - 1) * interiorFaceCount F r u := by
    rw [← hdouble, ← hrhs_sum]
    exact Finset.sum_congr rfl fun σ hσ ↦
      coface_sum_of_simplicialComplex Γ hu1 homeo σ (Finset.mem_filter.mp hσ).2
  have hmul_d := congrArg ((-1 : ℤ) ^ (d - 1) * ·) heq_base
  rw [Finset.mul_sum, ← mul_assoc, ← pow_add,
    show (d - 1) + (u - 1) = (d - u) + 2 * (u - 1) by omega, pow_add, pow_mul, neg_one_sq,
    one_pow, mul_one] at hmul_d
  rw [← hmul_d]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hrs, hsu⟩ := Finset.mem_Icc.mp hs
  rw [← mul_assoc, ← mul_assoc, ← pow_add,
    show (d - 1) + (s - 1) = (d - s) + 2 * (s - 1) by omega, pow_add, pow_mul, neg_one_sq,
    one_pow, mul_one]

private def revPerm (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun i j ↦ if i.rev = j then 1 else 0

private theorem revPerm_mul_revPerm (d : ℕ) : revPerm d * revPerm d = 1 := by
  ext i j; simp [Matrix.mul_apply, revPerm, Matrix.one_apply, Fin.rev_eq_iff]

private def invM (d : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun r u ↦
    if r.val ≤ u.val then (-1 : ℤ) ^ (d - u.val) * (u.val.choose r.val : ℤ) else 0

private theorem coeff_X_sub_one_pow_int (n m : ℕ) :
    ((Polynomial.X - 1 : Polynomial ℤ) ^ n).coeff m =
      if m ≤ n then (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) else 0 := by
  rw [show (Polynomial.X - 1 : Polynomial ℤ) = Polynomial.X + Polynomial.C (-1) by
      simp [sub_eq_add_neg],
    (Commute.all Polynomial.X (Polynomial.C (-1 : ℤ))).add_pow, Polynomial.finsetSum_coeff]
  have hterm : ∀ k : ℕ,
      (Polynomial.X ^ k * Polynomial.C (-1 : ℤ) ^ (n - k) * (n.choose k : Polynomial ℤ)).coeff m =
      if m = k then (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) else 0 := fun k ↦ by
    rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, mul_assoc, ← Polynomial.C_mul,
      mul_comm (Polynomial.X ^ k), Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  by_cases hm : m ≤ n
  · rw [ite_eq_left hm, Finset.sum_eq_single m
      (fun k _ hkm ↦ ite_eq_right (Ne.symm hkm))
      (fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hmem), ite_eq_left rfl]
  · rw [ite_eq_right hm]
    exact Finset.sum_eq_zero fun k hk ↦
      ite_eq_right (by have := Finset.mem_range.mp hk; omega)

private theorem revPerm_mul_fToHMatrix (d : ℕ) :
    revPerm d * fToHMatrix d = fToHMatrix d * invM d := by
  ext i u
  have hf_coeff : ∀ a b : Fin (d + 1),
      fToHMatrix d a b = ((Polynomial.X - 1 : Polynomial ℤ) ^ (d - b.val)).coeff (d - a.val) :=
    fun a b ↦ by
      rw [fToHMatrix_def, Matrix.of_apply, coeff_X_sub_one_pow_int]
      have had : a.val ≤ d := Nat.lt_succ_iff.mp a.isLt
      have hbd : b.val ≤ d := Nat.lt_succ_iff.mp b.isLt
      by_cases hba : b.val ≤ a.val
      · rw [ite_eq_left hba, ite_eq_left (by omega), show (d - b.val) - (d - a.val) = a.val - b.val
          by omega, ← Nat.choose_symm (by omega : d - a.val ≤ d - b.val),
          show (d - b.val) - (d - a.val) = a.val - b.val by omega]
      · rw [ite_eq_right hba, ite_eq_right (by omega)]
  let P : Polynomial ℤ := Polynomial.X ^ u.val * (1 - Polynomial.X) ^ (d - u.val)
  have hlhs : (revPerm d * fToHMatrix d) i u = P.coeff (d - i.val) := by
    have hmul : (revPerm d * fToHMatrix d) i u = fToHMatrix d i.rev u := by
      simp only [Matrix.mul_apply, revPerm, Matrix.of_apply, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_eq_single i.rev (fun j _ hj ↦ ite_eq_right (Ne.symm hj)) (by simp),
        ite_eq_left rfl]
    rw [hmul, fToHMatrix_apply, val_rev_eq]
    have h1mX : (1 - Polynomial.X : Polynomial ℤ) ^ (d - u.val) =
        ∑ k ∈ Finset.range (d - u.val + 1),
          Polynomial.C ((-1 : ℤ) ^ k * ((d - u.val).choose k : ℤ)) * Polynomial.X ^ k := by
      rw [show (1 - Polynomial.X : Polynomial ℤ) = (-Polynomial.X) + 1 by ring,
        (Commute.all (-Polynomial.X : Polynomial ℤ) 1).add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, show (-Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * Polynomial.X
        by simp, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_eq_natCast,
        mul_comm _ (Polynomial.C _), ← mul_assoc, ← Polynomial.C_mul,
        mul_comm (((d - u.val).choose k : ℤ))]
    simp only [P, h1mX, Finset.mul_sum, Polynomial.finsetSum_coeff]
    simp_rw [← mul_assoc, mul_comm (Polynomial.X ^ u.val), mul_assoc, ← pow_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    by_cases hui : u.val ≤ d - i.val
    · rw [ite_eq_left hui, Finset.sum_eq_single (d - i.val - u.val)
        (fun k _ hk ↦ ite_eq_right (by omega))
        (fun hmem ↦ absurd (Finset.mem_range.mpr (by omega)) hmem), ite_eq_left (by omega)]
    · rw [ite_eq_right hui]; symm
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right (by omega)
  have hrhs : (fToHMatrix d * invM d) i u = P.coeff (d - i.val) := by
    have hP_alt : P = ∑ r ∈ Finset.range (u.val + 1),
        Polynomial.C ((-1 : ℤ) ^ (d - u.val) * (u.val.choose r : ℤ)) *
          (Polynomial.X - 1) ^ (d - r) := by
      have hsub : (1 - Polynomial.X : Polynomial ℤ) ^ (d - u.val) =
          Polynomial.C ((-1 : ℤ) ^ (d - u.val)) * (Polynomial.X - 1) ^ (d - u.val) := by
        rw [show (1 - Polynomial.X : Polynomial ℤ) = Polynomial.C (-1) * (Polynomial.X - 1) by
          simp only [Polynomial.C_neg, Polynomial.C_1]; ring, mul_pow, Polynomial.C_pow]
      have hX : (Polynomial.X : Polynomial ℤ) ^ u.val =
          ∑ r ∈ Finset.range (u.val + 1),
            Polynomial.C (u.val.choose r : ℤ) * (Polynomial.X - 1) ^ (u.val - r) := by
        conv_lhs => rw [show (Polynomial.X : Polynomial ℤ) = 1 + (Polynomial.X - 1) by ring]
        rw [(Commute.all (1 : Polynomial ℤ) (Polynomial.X - 1)).add_pow]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [one_pow, one_mul, ← Polynomial.C_eq_natCast, mul_comm]
      rw [show P = Polynomial.X ^ u.val * (1 - Polynomial.X) ^ (d - u.val) from rfl, hX, hsub,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hru : r ≤ u.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hexp : (u.val - r) + (d - u.val) = d - r := by omega
      calc Polynomial.C (u.val.choose r : ℤ) * (Polynomial.X - 1) ^ (u.val - r) *
            (Polynomial.C ((-1 : ℤ) ^ (d - u.val)) * (Polynomial.X - 1) ^ (d - u.val))
          = (Polynomial.C ((-1 : ℤ) ^ (d - u.val)) * Polynomial.C (u.val.choose r : ℤ)) *
              ((Polynomial.X - 1) ^ (u.val - r) * (Polynomial.X - 1) ^ (d - u.val)) := by ring
        _ = Polynomial.C ((-1 : ℤ) ^ (d - u.val) * (u.val.choose r : ℤ)) *
              (Polynomial.X - 1) ^ (d - r) := by rw [← Polynomial.C_mul, ← pow_add, hexp]
    rw [hP_alt, Polynomial.finsetSum_coeff, Matrix.mul_apply]
    simp_rw [Polynomial.coeff_C_mul, hf_coeff, invM, Matrix.of_apply, mul_ite, mul_zero,
      ← Finset.sum_filter]
    exact Finset.sum_bij (fun r _ ↦ r.val)
      (fun r hr ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hr).2; omega))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; have := Finset.mem_range.mp hm; omega⟩, rfl⟩)
      fun _ _ ↦ mul_comm _ _
  exact hlhs.trans hrhs.symm

/-- Second part of Athanasiadis's transformation proposition: the `h`-vector transformation matrix
`H_F` of every geometric face-uniform triangulation `F` is centrosymmetric,
`(H_F)_{d - i, d - j} = (H_F)_{i, j}`. -/
theorem hMatrix_rev_eq {d : ℕ} (F : FaceUniformTriangulation d) (i j : Fin (d + 1)) :
    hMatrix F i.rev j.rev = hMatrix F i j := by
  suffices hint : revPerm d * intHMatrix F * revPerm d = intHMatrix F by
    have heq := congrFun (congrFun hint i) j
    have hcalc : (revPerm d * intHMatrix F * revPerm d) i j = intHMatrix F i.rev j.rev := by
      simp only [Matrix.mul_apply, revPerm, Matrix.of_apply, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j.rev (fun b _ hb ↦ ite_eq_right
            (fun h : b.rev = j ↦ hb (Fin.rev_inj.mp (h.trans j.rev_rev.symm)))) (by simp),
        ite_eq_left (Fin.rev_rev j),
        Finset.sum_eq_single i.rev (fun a _ ha ↦ ite_eq_right (Ne.symm ha)) (by simp),
        ite_eq_left rfl]
    rw [hMatrix_apply, hMatrix_apply, ← heq, hcalc]
  have hinvM_sq : invM d * invM d = 1 := by
    have h1 : fToHMatrix d * (invM d * invM d) = fToHMatrix d := by
      rw [← Matrix.mul_assoc, ← revPerm_mul_fToHMatrix d, Matrix.mul_assoc,
        ← revPerm_mul_fToHMatrix d, ← Matrix.mul_assoc, revPerm_mul_revPerm d, Matrix.one_mul]
    calc invM d * invM d = (hToFMatrix d * fToHMatrix d) * (invM d * invM d) := by
          rw [hToFMatrix_mul_fToHMatrix, Matrix.one_mul]
      _ = hToFMatrix d * (fToHMatrix d * (invM d * invM d)) := by rw [Matrix.mul_assoc]
      _ = hToFMatrix d * fToHMatrix d := by rw [h1]
      _ = 1 := hToFMatrix_mul_fToHMatrix d
  let diagD : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
    Matrix.diagonal fun u ↦ (-1 : ℤ) ^ (d - u.val)
  have hdiagD_sq : diagD * diagD = 1 := by
    ext a b; simp only [diagD, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply]
    split_ifs with h
    · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    · rfl
  let binomB : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := invM d * diagD
  have hbinomB_apply : ∀ m u : Fin (d + 1),
      binomB m u = if m.val ≤ u.val then (u.val.choose m.val : ℤ) else 0 := fun m u ↦ by
    simp only [binomB, diagD, Matrix.mul_diagonal, invM, Matrix.of_apply]
    split_ifs with h
    · rw [mul_assoc, mul_comm ((u.val.choose m.val : ℤ)), ← mul_assoc, ← pow_add,
        ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · simp
  have hclosed_mat : ∀ s u : Fin (d + 1),
      (fcMatrix F * binomB) s u =
        if s.val = 0 then 1
        else if s.val ≤ u.val then (F.f (s.val - 1) (u.val - 1) : ℤ) else 0 := fun s u ↦ by
    rw [Matrix.mul_apply]
    simp_rw [fcMatrix_apply, hbinomB_apply]
    by_cases hs0 : s.val = 0
    · rw [ite_eq_left hs0, Finset.sum_eq_single 0
        (fun k _ hk0 ↦ by
          obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0))
          rw [hs0, hk', interiorFaceCount_zero_succ, zero_mul])
        (by simp)]
      simp [hs0]
    · rw [ite_eq_right hs0]
      by_cases hsu : s.val ≤ u.val
      · rw [ite_eq_left hsu]
        have hs1 : 1 ≤ s.val := Nat.pos_of_ne_zero hs0
        have hu1 : 1 ≤ u.val := le_trans hs1 hsu
        rw [← sum_choose_mul_interiorFaceCount F hs1 hu1]
        have hite_k : ∀ k : Fin (d + 1),
            interiorFaceCount F s.val k.val *
              (if k.val ≤ u.val then (u.val.choose k.val : ℤ) else 0) =
            if 1 ≤ k.val ∧ k.val ≤ u.val then
              (u.val.choose k.val : ℤ) * interiorFaceCount F s.val k.val else 0 := fun k ↦ by
          by_cases hk0 : k.val = 0
          · obtain ⟨s', hs'⟩ := Nat.exists_eq_add_of_le' hs1
            rw [hk0, hs', interiorFaceCount_succ_zero, zero_mul, ite_eq_right (by omega)]
          · by_cases hku : k.val ≤ u.val
            · rw [ite_eq_left hku, ite_eq_left ⟨Nat.pos_of_ne_zero hk0, hku⟩, mul_comm]
            · rw [ite_eq_right hku, ite_eq_right (by omega), mul_zero]
        simp_rw [hite_k, ← Finset.sum_filter]
        exact Finset.sum_bij (fun k _ ↦ k.val)
          (fun k hk ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by have := Finset.mem_Icc.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hm⟩, rfl⟩) fun _ _ ↦ rfl
      · rw [ite_eq_right hsu]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hku : k.val ≤ u.val
        · rw [interiorFaceCount_eq_zero_of_lt F (Nat.lt_succ_iff.mp k.isLt) (by omega), zero_mul]
        · rw [ite_eq_right hku, mul_zero]
  have hkey : invM d * (fcMatrix F * binomB) = fcMatrix F * diagD := by
    ext r u
    have hrhs_diag : (fcMatrix F * diagD) r u =
        interiorFaceCount F r.val u.val * (-1 : ℤ) ^ (d - u.val) := by
      simp [diagD, Matrix.mul_diagonal]
    rw [hrhs_diag, Matrix.mul_apply]
    simp_rw [invM, Matrix.of_apply, hclosed_mat]
    by_cases hru : r.val ≤ u.val
    · by_cases hr0 : r.val = 0
      · by_cases hu0 : u.val = 0
        · rw [Finset.sum_eq_single 0 (fun s _ hs0 ↦ by
              have hne : s.val ≠ 0 := Fin.val_ne_of_ne hs0
              rw [ite_eq_right hne, ite_eq_right (by omega : ¬ s.val ≤ u.val), mul_zero])
            (by simp)]
          simp [hr0, hu0]
        · have hu1 : 1 ≤ u.val := Nat.pos_of_ne_zero hu0
          obtain ⟨u', hu'⟩ := Nat.exists_eq_add_of_le' hu1
          rw [hr0, hu', interiorFaceCount_zero_succ, zero_mul, ← hu']
          have h1 := (coface_identities_of_faceUniformTriangulation F hu1
            (Nat.lt_succ_iff.mp u.isLt)).1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))]
          have h0_term :
              (if 0 ≤ (0 : Fin (d + 1)).val then
                (-1 : ℤ) ^ (d - (0 : Fin (d + 1)).val) *
                  (Nat.choose (0 : Fin (d + 1)).val 0 : ℤ) else 0) *
              (if (0 : Fin (d + 1)).val = 0 then 1
                else if (0 : Fin (d + 1)).val ≤ u.val then
                  (F.f ((0 : Fin (d + 1)).val - 1) (u.val - 1) : ℤ) else 0) =
              (-1 : ℤ) ^ d := by simp
          rw [h0_term]
          have hrest : ∑ s ∈ Finset.univ.erase (0 : Fin (d + 1)),
              (if 0 ≤ s.val then (-1 : ℤ) ^ (d - s.val) * (s.val.choose 0 : ℤ) else 0) *
                (if s.val = 0 then 1 else if s.val ≤ u.val then
                  (F.f (s.val - 1) (u.val - 1) : ℤ) else 0) =
              - (-1 : ℤ) ^ d *
                ∑ m ∈ Finset.Icc 1 u.val, (-1 : ℤ) ^ (m - 1) * (F.f (m - 1) (u.val - 1) : ℤ) := by
            have hite_s : ∀ s ∈ Finset.univ.erase (0 : Fin (d + 1)),
                (if 0 ≤ s.val then (-1 : ℤ) ^ (d - s.val) * (s.val.choose 0 : ℤ) else 0) *
                  (if s.val = 0 then 1 else if s.val ≤ u.val then
                    (F.f (s.val - 1) (u.val - 1) : ℤ) else 0) =
                if s.val ≤ u.val then
                  (- (-1 : ℤ) ^ d) * ((-1 : ℤ) ^ (s.val - 1) * (F.f (s.val - 1) (u.val - 1) : ℤ))
                else 0 := fun s hs ↦ by
              have hs_ne : s.val ≠ 0 := Fin.val_ne_of_ne (Finset.mem_erase.mp hs).1
              rw [ite_eq_left (Nat.zero_le _), Nat.choose_zero_right, Nat.cast_one, mul_one,
                ite_eq_right hs_ne]
              by_cases hsu : s.val ≤ u.val
              · rw [ite_eq_left hsu, ite_eq_left hsu, ← mul_assoc]
                congr 1
                have hs1 : 1 ≤ s.val := Nat.pos_of_ne_zero hs_ne
                have hsd : s.val ≤ d := Nat.lt_succ_iff.mp s.isLt
                rw [show (-1 : ℤ) ^ d =
                    - ((-1 : ℤ) ^ (d - s.val) * (-1 : ℤ) ^ (s.val - 1)) by
                  rw [← pow_add, show (d - s.val) + (s.val - 1) = d - 1 by omega]
                  obtain ⟨d', hd'⟩ := Nat.exists_eq_add_of_le' (le_trans hs1 hsd)
                  rw [hd']; simp [pow_succ]]
                calc (-1 : ℤ) ^ (d - s.val)
                    = (-1 : ℤ) ^ (d - s.val) * ((-1 : ℤ) ^ (s.val - 1)) ^ 2 := by
                      rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, mul_one]
                  _ = - -((-1 : ℤ) ^ (d - s.val) * (-1 : ℤ) ^ (s.val - 1)) *
                        (-1 : ℤ) ^ (s.val - 1) := by ring
              · rw [ite_eq_right hsu, ite_eq_right hsu, mul_zero]
            rw [Finset.sum_congr rfl hite_s, ← Finset.sum_filter, Finset.mul_sum]
            exact Finset.sum_bij (fun s _ ↦ s.val)
              (fun s hs ↦ Finset.mem_Icc.mpr
                ⟨Nat.pos_of_ne_zero (Fin.val_ne_of_ne
                  (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1),
                  (Finset.mem_filter.mp hs).2⟩)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun m hm ↦ ⟨⟨m, by have := Finset.mem_Icc.mp hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h0 ↦ by
                  have := Finset.mem_Icc.mp hm
                  have := congrArg Fin.val h0; dsimp at this; omega, Finset.mem_univ _⟩,
                  (Finset.mem_Icc.mp hm).2⟩, rfl⟩)
              fun _ _ ↦ rfl
          rw [hrest, h1]; ring
      · have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero hr0
        have hu1 : 1 ≤ u.val := le_trans hr1 hru
        have h2 := (coface_identities_of_faceUniformTriangulation F hu1
          (Nat.lt_succ_iff.mp u.isLt)).2 r.val (Finset.mem_Icc.mpr ⟨hr1, hru⟩)
        rw [mul_comm (interiorFaceCount F r.val u.val), ← h2]
        have hite_s : ∀ s : Fin (d + 1),
            (if r.val ≤ s.val then (-1 : ℤ) ^ (d - s.val) * (s.val.choose r.val : ℤ) else 0) *
              (if s.val = 0 then 1 else if s.val ≤ u.val then
                (F.f (s.val - 1) (u.val - 1) : ℤ) else 0) =
            if r.val ≤ s.val ∧ s.val ≤ u.val then
              (-1 : ℤ) ^ (d - s.val) * (s.val.choose r.val : ℤ) *
                (F.f (s.val - 1) (u.val - 1) : ℤ) else 0 := fun s ↦ by
          by_cases hrs : r.val ≤ s.val
          · rw [ite_eq_left hrs, ite_eq_right (by omega : s.val ≠ 0)]
            by_cases hsu : s.val ≤ u.val
            · rw [ite_eq_left hsu, ite_eq_left ⟨hrs, hsu⟩]
            · rw [ite_eq_right hsu, ite_eq_right (fun h : r.val ≤ s.val ∧ s.val ≤ u.val ↦ hsu h.2),
                mul_zero]
          · rw [ite_eq_right hrs, zero_mul,
              ite_eq_right (fun h : r.val ≤ s.val ∧ s.val ≤ u.val ↦ hrs h.1)]
        simp_rw [hite_s, ← Finset.sum_filter]
        exact Finset.sum_bij (fun s _ ↦ s.val)
          (fun s hs ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hs).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun m hm ↦ ⟨⟨m, by have := Finset.mem_Icc.mp hm; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp hm⟩, rfl⟩) fun _ _ ↦ rfl
    · rw [interiorFaceCount_eq_zero_of_lt F (Nat.lt_succ_iff.mp u.isLt) (by omega), zero_mul]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      by_cases hrs : r.val ≤ s.val
      · rw [ite_eq_right (by omega : s.val ≠ 0), ite_eq_right (by omega : ¬ s.val ≤ u.val),
          mul_zero]
      · rw [ite_eq_right hrs, zero_mul]
  have hcomm_fc : invM d * fcMatrix F = fcMatrix F * invM d := by
    have h1 := congrArg (· * diagD) hkey
    change invM d * (fcMatrix F * (invM d * diagD)) * diagD = fcMatrix F * diagD * diagD at h1
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hdiagD_sq, Matrix.mul_one,
      Matrix.mul_assoc, hdiagD_sq, Matrix.mul_one] at h1
    have h2 := congrArg (invM d * ·) h1
    change invM d * (invM d * (fcMatrix F * invM d)) = invM d * fcMatrix F at h2
    rw [← Matrix.mul_assoc, hinvM_sq, Matrix.one_mul] at h2
    exact h2.symm
  have hhToF_rev : invM d * hToFMatrix d = hToFMatrix d * revPerm d := by
    calc invM d * hToFMatrix d
        = hToFMatrix d * (fToHMatrix d * invM d) * hToFMatrix d := by
          rw [← Matrix.mul_assoc, hToFMatrix_mul_fToHMatrix, Matrix.one_mul]
      _ = hToFMatrix d * (revPerm d * fToHMatrix d) * hToFMatrix d := by
          rw [revPerm_mul_fToHMatrix]
      _ = hToFMatrix d * revPerm d * (fToHMatrix d * hToFMatrix d) := by
          simp only [Matrix.mul_assoc]
      _ = hToFMatrix d * revPerm d := by rw [fToHMatrix_mul_hToFMatrix, Matrix.mul_one]
  calc revPerm d * intHMatrix F * revPerm d
      = (revPerm d * fToHMatrix d) * fcMatrix F * hToFMatrix d * revPerm d := by
        simp only [intHMatrix_def, Matrix.mul_assoc]
    _ = fToHMatrix d * (invM d * fcMatrix F) * hToFMatrix d * revPerm d := by
        rw [revPerm_mul_fToHMatrix]; simp only [Matrix.mul_assoc]
    _ = fToHMatrix d * fcMatrix F * (invM d * hToFMatrix d) * revPerm d := by
        rw [hcomm_fc]; simp only [Matrix.mul_assoc]
    _ = fToHMatrix d * fcMatrix F * hToFMatrix d * (revPerm d * revPerm d) := by
        rw [hhToF_rev]; simp only [Matrix.mul_assoc]
    _ = intHMatrix F := by rw [revPerm_mul_revPerm, Matrix.mul_one, ← intHMatrix_def]

end Centrosymmetry

end Papers.arxiv_2404_03500
