module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talia Fernós, "Le Conte de la Mesure sur
   les Complexes Cubiques CAT(0)", arXiv:2403.16360v1, https://arxiv.org/abs/2403.16360. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16360.Defs
public import Papers.arxiv_2403_16360.WalledAndRoller

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Topology.Constructions

/-!
# Dimension Lemma, Product Splitting, and Caprace–Sageev Decomposition

Combinatorial halfspace dichotomy, the dimension lemma, product splitting of median cube sets
and Roller compactifications, irreducibility, the canonical Caprace–Sageev factor decomposition
(`Proposition 2.6`), equivariance under Hamming actions, and signed-permutation rigidity on
`Fin D' → Bool` for Fernós (*Le Conte de la Mesure sur les Complexes Cubiques CAT(0)*,
`arXiv:2403.16360v1`), proved under standard Lean axioms.

## Source correspondence

- `LeConte.tex`:
  - §2.3 (`286-299`, `311`): `halfspace_dichotomy`, `halfspace_dichotomy_strict`,
    `isFacing_iff_flip_subset`, `areTransverseHyp_iff_roller`.
  - §2.3 (`301-303`): `hull_subset_of_isConvexIn`, `subcubeIn_iff_exists_transverse`,
    `subcubeIn_iff_exists_transverseHyp`, `hasDimAtMost_iff_transverse_le`,
    `sSup_subcubeIn_eq_sSup_transverse`.
  - §2.3 (`305`): `productSplittingEquiv`, `productSplittingCubeProdEquiv`,
    `productSplittingRollerEquiv`, `productSplittingEquiv_of_halfspacePartition`,
    `productSplittingRollerEquiv_of_halfspacePartition`.
  - §2.3 & unnumbered 4th section *Proof of the Main Theorem* (`305-309`, `411, 415`):
    `IsIrreducibleCubeSet`, `NonTransverseRel`, `IrredComponent`,
    `componentCoords`, `irredFactor`, `finite_irredComponent_of_hasDimAtMost`,
    `isIrreducibleCubeSet_irredFactor`, `caprace_sageev_vertexEquiv`,
    `caprace_sageev_rollerEquiv`, `caprace_sageev_equivariant`,
    `existsUnique_signedPerm_finBool`, `signedPermHammingIsoEquiv`.

## Formalization notes

None.
-/

public section

open Set

open PaperLib
open PaperLib.Wallspace

namespace Papers.arxiv_2403_16360

/-! ### Section 2.3: Comparing halfspaces -/

section ComparingHalfspaces

variable {H : Type*}

private lemma subset_of_disjoint_flip {V : Set (H → Bool)} (p q : HalfspaceIdx V)
    (hdisj : Disjoint (cubeHalfspace V p) (cubeHalfspace V (halfspaceFlip q))) :
    cubeHalfspace V p ⊆ cubeHalfspace V q := fun _ hv ↦
  (cubeHalfspace_union_flip V q ▸ cubeHalfspace_subset V p hv).resolve_right
    (Set.disjoint_left.mp hdisj hv)

/-- Combinatorial dichotomy for pairs of oriented halfspaces (`LeConte.tex:286-299`). -/
theorem halfspace_dichotomy {V : Set (H → Bool)} (p q : HalfspaceIdx V)
    (_hq₁ : q ≠ p) (_hq₂ : q ≠ halfspaceFlip p) :
    AreTransverse V p q ∨ cubeHalfspace V q ⊆ cubeHalfspace V p ∨
      cubeHalfspace V p ⊆ cubeHalfspace V q ∨
      Disjoint (cubeHalfspace V (halfspaceFlip p)) (cubeHalfspace V (halfspaceFlip q)) ∨
      Disjoint (cubeHalfspace V p) (cubeHalfspace V q) := by
  by_cases h1 : (cubeHalfspace V p ∩ cubeHalfspace V q).Nonempty
  · by_cases h2 : (cubeHalfspace V p ∩ cubeHalfspace V (halfspaceFlip q)).Nonempty
    · by_cases h3 : (cubeHalfspace V (halfspaceFlip p) ∩ cubeHalfspace V q).Nonempty
      · by_cases h4 :
            (cubeHalfspace V (halfspaceFlip p) ∩ cubeHalfspace V (halfspaceFlip q)).Nonempty
        · exact Or.inl (areTransverse_iff.mpr ⟨h1, h2, h3, h4⟩)
        · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <|
            Set.disjoint_left.mpr fun _ hp hq ↦ h4 ⟨_, hp, hq⟩
      · exact Or.inr <| Or.inl <| subset_of_disjoint_flip q p <|
          Set.disjoint_left.mpr fun _ hq hp ↦ h3 ⟨_, hp, hq⟩
    · exact Or.inr <| Or.inr <| Or.inl <| subset_of_disjoint_flip p q <|
        Set.disjoint_left.mpr fun _ hp hq ↦ h2 ⟨_, hp, hq⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
      Set.disjoint_left.mpr fun _ hp hq ↦ h1 ⟨_, hp, hq⟩

private lemma mem_cubeWallspace_halfspace_iff {V : Set (H → Bool)}
    {h : CubicalComplex.activeCoords V} {b : Bool} {v : V} :
    v ∈ IndexedWallspace.halfspace (cubeWallspace V) h b ↔ v.1 ∈ cubeHalfspace V (h, b) := by
  cases b <;> simp [Wallspace.IndexedWallspace.halfspace_false,
    Wallspace.IndexedWallspace.halfspace_true, cubeWallspace_wall, mem_cubeWall_left_iff,
    mem_cubeWall_right_iff, v.2]

private lemma cubeHalfspace_injective {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] :
    Function.Injective (cubeHalfspace V) := fun p q heq ↦ by
  have heq' : IndexedWallspace.halfspace (cubeWallspace V) p.1 p.2 =
      IndexedWallspace.halfspace (cubeWallspace V) q.1 q.2 := by
    ext v; simpa only [mem_cubeWallspace_halfspace_iff] using Set.ext_iff.mp heq v.1
  exact Prod.ext
    ((cubeWallspace_isReducedBipartitionWallspace V).halfspace_injective heq').1
    ((cubeWallspace_isReducedBipartitionWallspace V).halfspace_injective heq').2

/-- Strict dichotomy for pairs of oriented halfspaces in a median cube set. -/
theorem halfspace_dichotomy_strict {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (p q : HalfspaceIdx V) (hq₁ : q ≠ p) (hq₂ : q ≠ halfspaceFlip p) :
    AreTransverse V p q ∨ cubeHalfspace V q ⊂ cubeHalfspace V p ∨
      cubeHalfspace V p ⊂ cubeHalfspace V q ∨ IsFacing V p q ∨
      IsFacing V (halfspaceFlip p) (halfspaceFlip q) := by
  have hpq : p ≠ halfspaceFlip q :=
    fun h ↦ hq₂ (by simpa [halfspaceFlip_flip] using (congrArg halfspaceFlip h).symm)
  rcases halfspace_dichotomy p q hq₁ hq₂ with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr <| Or.inl ⟨h, fun hsup ↦ hq₁ (cubeHalfspace_injective (Subset.antisymm h hsup))⟩
  · exact Or.inr <| Or.inr <| Or.inl
      ⟨h, fun hsup ↦ hq₁.symm (cubeHalfspace_injective (Subset.antisymm h hsup))⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inl <| isFacing_iff.mpr ⟨hpq, h⟩
  · exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| isFacing_iff.mpr
      ⟨by simpa [halfspaceFlip_flip] using hq₂.symm, by simpa [halfspaceFlip_flip] using h⟩

/-- Facing characterization via flip-inclusion (`LeConte.tex:311`). -/
theorem isFacing_iff_flip_subset {V : Set (H → Bool)} {p q : HalfspaceIdx V} :
    IsFacing V p q ↔
      p ≠ halfspaceFlip q ∧ cubeHalfspace V (halfspaceFlip p) ⊆ cubeHalfspace V q := by
  rw [isFacing_iff]
  exact ⟨fun ⟨hne, hdisj⟩ ↦ ⟨hne, subset_of_disjoint_flip _ _ hdisj⟩, fun ⟨hne, hsub⟩ ↦
    ⟨hne, Set.disjoint_left.mpr fun _ hp hq ↦
      Set.disjoint_left.mp (cubeHalfspace_disjoint_flip V q) (hsub hp) hq⟩⟩

/-- Active hyperplane transversality characterized via Roller halfspaces. -/
theorem areTransverseHyp_iff_roller {V : Set (H → Bool)}
    {h₁ h₂ : CubicalComplex.activeCoords V} :
    AreTransverseHyp V h₁ h₂ ↔
      ∀ b₁ b₂ : Bool, (rollerHalfspace V (h₁, b₁) ∩ rollerHalfspace V (h₂, b₂)).Nonempty := by
  simp only [areTransverseHyp_iff, rollerHalfspace_inter_nonempty_iff]

end ComparingHalfspaces

/-! ### Dimension lemma -/

section DimensionLemma

variable {H : Type*}

/-- The hyperplane convex hull of a finite nonempty subset of a convex `C ⊆ V` stays in `C`. -/
theorem hull_subset_of_isConvexIn {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    {C F : Set (H → Bool)} (hCV : C ⊆ V) (hconv : CubicalComplex.IsConvexIn V C)
    (hFC : F ⊆ C) (hF : F.Finite) (hne : F.Nonempty) :
    CubicalComplex.hull V F ⊆ C := by
  let D := CubicalComplex.hull V F ∩ C
  have hFV : F ⊆ V := hFC.trans hCV
  have hFD : F ⊆ D := fun _ hx ↦ ⟨CubicalComplex.subset_hull hFV hx, hFC hx⟩
  have hDV : D ⊆ V := fun _ hx ↦ CubicalComplex.hull_subset V F hx.1
  have hD_fin : D.Finite := (CubicalComplex.finite_hull hFV hF).subset Set.inter_subset_left
  have hD_ne : D.Nonempty := let ⟨x, hx⟩ := hne; ⟨x, hFD hx⟩
  have hD_conv : CubicalComplex.IsConvexIn V D := fun _ _ _ hu hv hw hbet ↦
    ⟨CubicalComplex.isConvexIn_hull V F hu.1 hv.1 hw hbet, hconv hu.2 hv.2 hw hbet⟩
  intro v hvK; have hvV : v ∈ V := CubicalComplex.hull_subset V F hvK
  have hgv : CubicalComplex.convexGate hDV hD_fin hD_ne hD_conv v = v := by
    ext h; by_contra hne_h
    have hdiff : ∀ u ∈ F, v h ≠ u h := fun u hu heq ↦
      hne_h (CubicalComplex.convexGate_between hDV hD_fin hD_ne hD_conv hvV (hFD hu) heq)
    have hconst : ∀ u ∈ F, ∀ w ∈ F, u h = w h := fun u hu w hw ↦ by
      have h1 := hdiff u hu; have h2 := hdiff w hw
      revert h1 h2; cases v h <;> cases u h <;> cases w h <;> decide
    exact hdiff hne.some hne.some_mem
      ((CubicalComplex.mem_hull_iff.mp hvK).2.2 h hconst _ hne.some_mem)
  exact hgv ▸ (CubicalComplex.convexGate_mem hDV hD_fin hD_ne hD_conv hvV).2

private lemma activeCoords_of_subcube {V : Set (H → Bool)} {c : Subcube H}
    (hcV : c.verts ⊆ V) {k : H} (hk : k ∈ c.freeSet) : k ∈ CubicalComplex.activeCoords V := by
  let u := c.lowerVertex; let u' := CubicalComplex.flipCoord u k
  have hu' : u' ∈ c.verts := fun i b hi ↦ by
    by_cases hik : i = k
    · subst hik; rw [Subcube.mem_freeSet_iff.mp hk] at hi; cases hi
    · dsimp only [u']; rw [CubicalComplex.flipCoord_ne _ hik]; exact c.lowerVertex_mem_verts i b hi
  exact ⟨u, hcV c.lowerVertex_mem_verts, u', hcV hu', by simp [u', CubicalComplex.flipCoord_self]⟩

private lemma exists_subcube_of_pairwise_transverseHyp {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] :
    ∀ S' : Finset (CubicalComplex.activeCoords V),
      (S' : Set (CubicalComplex.activeCoords V)).Pairwise (AreTransverseHyp V) →
      ∃ Q : Subcube H, Q.verts ⊆ V ∧
        Q.freeSet = Subtype.val '' (S' : Set (CubicalComplex.activeCoords V)) := by
  classical
  intro S'; induction S' using Finset.induction_on with
  | empty =>
    intro _; obtain ⟨v₀⟩ := ‹Nonempty V›; exact ⟨Subcube.vertex v₀.1, by simp [v₀.2], by simp⟩
  | @insert h₀ S' hh₀ ih =>
    intro hpair
    obtain ⟨Q, hQV, hQfree⟩ := ih (hpair.mono (Finset.coe_subset.mpr (Finset.subset_insert _ _)))
    have hx₀ := CubicalComplex.nonempty_carrier_of_mem_activeCoords h₀.2
    have hex_pt : ∀ h : S', ∀ b : Bool, ∃ x ∈ CubicalComplex.carrier V h₀.1, x h.1.1 = b := by
      intro h b
      have htr := areTransverseHyp_iff.mp (hpair (Finset.mem_coe.mpr (Finset.mem_insert_of_mem h.2))
        (Finset.mem_coe.mpr (Finset.mem_insert_self _ _)) fun heq ↦ hh₀ (heq ▸ h.2))
      let _ := CubicalComplex.IsMedianCubeSet.halfspace (V := V) h.1.1 b
      obtain ⟨u₁, hu₁p, hu₁q⟩ := htr b false; obtain ⟨u₂, hu₂p, hu₂q⟩ := htr b true
      rw [mem_cubeHalfspace_iff] at hu₁p hu₁q hu₂p hu₂q
      obtain ⟨x, hx⟩ := CubicalComplex.nonempty_carrier_of_mem_activeCoords
        (V := CubicalComplex.halfspace V h.1.1 b) (h := h₀.1)
        ⟨u₁, ⟨hu₁p.1, hu₁p.2⟩, u₂, ⟨hu₂p.1, hu₂p.2⟩,
          by rw [hu₁q.2, hu₂q.2]; exact Bool.false_ne_true⟩
      rw [CubicalComplex.mem_carrier_iff, CubicalComplex.mem_halfspace_iff,
        CubicalComplex.mem_halfspace_iff] at hx
      exact ⟨x, ⟨hx.1.1, hx.2.1, hx.2.2.1⟩, hx.1.2⟩
    let pt : S' × Bool → H → Bool := fun p ↦ (hex_pt p.1 p.2).choose
    let F : Set (H → Bool) :=
      insert hx₀.some ((Finset.univ : Finset (S' × Bool)).image pt : Finset (H → Bool))
    have hFC : F ⊆ CubicalComplex.carrier V h₀.1 := by
      rintro x (rfl | hx); · exact hx₀.some_mem
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact (hex_pt p.1 p.2).choose_spec.1
    have hF_fin : F.Finite := ((Finset.univ.image pt).finite_toSet).insert hx₀.some
    have hFV := hFC.trans (CubicalComplex.carrier_subset V h₀.1)
    have hC_car := hull_subset_of_isConvexIn (CubicalComplex.carrier_subset V h₀.1)
      (CubicalComplex.isConvexIn_carrier h₀.1) hFC hF_fin ⟨hx₀.some, Or.inl rfl⟩
    let hCV := CubicalComplex.hull_subset V F; let hC_fin := CubicalComplex.finite_hull hFV hF_fin
    let hC_ne : (CubicalComplex.hull V F).Nonempty :=
      ⟨hx₀.some, CubicalComplex.subset_hull hFV (Or.inl rfl)⟩
    let hC_conv := CubicalComplex.isConvexIn_hull V F
    let g := CubicalComplex.convexGate hCV hC_fin hC_ne hC_conv
    have hg_free : ∀ u ∈ Q.verts, ∀ h ∈ S', g u h.1 = u h.1 := fun u hu h hhS ↦
      CubicalComplex.convexGate_between hCV hC_fin hC_ne hC_conv (hQV hu)
        (CubicalComplex.subset_hull hFV (Or.inr (Finset.mem_coe.mpr
          (Finset.mem_image_of_mem pt (Finset.mem_univ (⟨h, hhS⟩, u h.1))))))
        (hex_pt ⟨h, hhS⟩ (u h.1)).choose_spec.2.symm
    have hg_fixed : ∀ k ∉ Q.freeSet, ∀ u ∈ Q.verts, ∀ v ∈ Q.verts, g u k = g v k :=
      fun k hk u hu v hv ↦ by
        rcases CubicalComplex.convexGate_subcube_dichotomy hCV hC_fin hC_ne hC_conv hQV k with
          hconst | hid
        · exact hconst u hu v hv
        · cases hQk : Q k with
          | none => exact absurd (Subcube.mem_freeSet_iff.mpr hQk) hk
          | some b => exact (hid u hu).trans ((hu k b hQk).trans ((hv k b hQk).symm.trans
              (hid v hv).symm))
    let u₀ := Q.lowerVertex; have hu₀ := Q.lowerVertex_mem_verts
    refine ⟨Subcube.ofVertexFinset (g u₀) ((insert h₀ S').image Subtype.val),
      fun y hy ↦ ?_, by rw [Subcube.freeSet_ofVertexFinset]; ext k; simp⟩
    rw [Subcube.mem_verts_ofVertexFinset_iff] at hy
    let u : H → Bool := fun k ↦ if k ∈ Q.freeSet then y k else u₀ k
    have huQ : u ∈ Q.verts := fun k b hQk ↦ by
      have hk_not : k ∉ Q.freeSet := by rw [Subcube.mem_freeSet_iff, hQk]; simp
      dsimp only [u]; rw [ite_eq_right_iff.mpr fun hk ↦ absurd hk hk_not]; exact hu₀ k b hQk
    have hgu_car : g u ∈ CubicalComplex.carrier V h₀.1 :=
      hC_car (CubicalComplex.convexGate_mem hCV hC_fin hC_ne hC_conv (hQV huQ))
    rw [CubicalComplex.mem_carrier_iff] at hgu_car
    have hagree_ne : ∀ k : H, k ≠ h₀.1 → g u k = y k := fun k hk_ne ↦ by
      by_cases hkQ : k ∈ Q.freeSet
      · rw [hQfree] at hkQ; obtain ⟨h, hhS, rfl⟩ := hkQ
        rw [hg_free u huQ h hhS]; dsimp only [u]
        exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hQfree ▸ ⟨h, hhS, rfl⟩) hnot
      · have hk_not : k ∉ (insert h₀ S').image Subtype.val := fun hmem ↦ by
          obtain ⟨h, hh, hval⟩ := Finset.mem_image.mp hmem
          rcases Finset.mem_insert.mp hh with rfl | hhS
          exacts [hk_ne hval.symm, hkQ (hQfree ▸ ⟨h, hhS, hval⟩)]
        rw [hy k hk_not]; exact hg_fixed k hkQ u huQ u₀ hu₀
    cases hy₀ : y h₀.1
    · exact (funext fun k ↦ if hk : k = h₀.1 then hk ▸ hy₀.trans hgu_car.2.1.symm
        else (hagree_ne k hk).symm : y = g u) ▸ hgu_car.1
    · exact (funext fun k ↦ if hk : k = h₀.1 then
          by subst hk; rw [CubicalComplex.flipCoord_self, hgu_car.2.1, hy₀]; rfl
        else by rw [CubicalComplex.flipCoord_ne _ hk]; exact (hagree_ne k hk).symm :
        y = CubicalComplex.flipCoord (g u) h₀.1) ▸ hgu_car.2.2

/-- **Dimension Lemma** (`LeConte.tex:301-303`), active-hyperplane form. -/
theorem subcubeIn_iff_exists_transverseHyp {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {d : ℕ} :
    SubcubeIn V d ↔ ∃ S : Finset (CubicalComplex.activeCoords V),
        S.card = d ∧ (S : Set (CubicalComplex.activeCoords V)).Pairwise (AreTransverseHyp V) := by
  classical
  rw [subcubeIn_iff]; constructor
  · rintro ⟨c, hc, hcV, rfl⟩
    let f : hc.freeFinset → CubicalComplex.activeCoords V := fun k ↦
      ⟨k.1, activeCoords_of_subcube hcV (Subcube.mem_freeSet_iff.mpr
        ((Subcube.mem_freeFinset_iff hc).mp k.2))⟩
    have hf : Function.Injective f :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun a : CubicalComplex.activeCoords V ↦ a.1) h)
    refine ⟨hc.freeFinset.attach.image f, by rw [Finset.card_image_of_injective _ hf,
      Finset.card_attach, hc.card_freeFinset], fun h₁ hh₁ h₂ hh₂ hne ↦ ?_⟩
    obtain ⟨k₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh₁)
    obtain ⟨k₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh₂)
    rw [areTransverseHyp_iff]; intro b₁ b₂
    let w : H → Bool := fun i ↦ if i = k₁.1 then b₁ else if i = k₂.1 then b₂ else c.lowerVertex i
    have hw : w ∈ c.verts := fun i b hi ↦ by
      have hi₁ : i ≠ k₁.1 := fun e ↦ by
        rw [e, (Subcube.mem_freeFinset_iff hc).mp k₁.2] at hi; cases hi
      have hi₂ : i ≠ k₂.1 := fun e ↦ by
        rw [e, (Subcube.mem_freeFinset_iff hc).mp k₂.2] at hi; cases hi
      simp only [w, ite_eq_right_iff.mpr fun h ↦ absurd h hi₁,
        ite_eq_right_iff.mpr fun h ↦ absurd h hi₂]
      exact c.lowerVertex_mem_verts i b hi
    have hne12 : k₂.1 ≠ k₁.1 := fun heq ↦ hne (Subtype.ext heq.symm)
    exact ⟨w, mem_cubeHalfspace_iff.mpr ⟨hcV hw, by simp [w, f]⟩,
      mem_cubeHalfspace_iff.mpr ⟨hcV hw, by simp [w, f, hne12]⟩⟩
  · rintro ⟨S', hcard, hpair⟩
    obtain ⟨Q, hQV, hQfree⟩ := exists_subcube_of_pairwise_transverseHyp S' hpair
    exact ⟨Q, by rw [Subcube.isFiniteDim_iff, hQfree]; exact S'.finite_toSet.image Subtype.val,
      hQV, by rw [Subcube.dim_def, hQfree, Set.ncard_image_of_injective _ Subtype.val_injective,
        Set.ncard_coe_finset, hcard]⟩

/-- **Dimension Lemma** (`LeConte.tex:301-303`), oriented-halfspace form. -/
theorem subcubeIn_iff_exists_transverse {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {d : ℕ} :
    SubcubeIn V d ↔ ∃ S : Finset (HalfspaceIdx V),
        S.card = d ∧ (S : Set (HalfspaceIdx V)).Pairwise (AreTransverse V) := by
  classical
  rw [subcubeIn_iff_exists_transverseHyp]; constructor
  · rintro ⟨S', rfl, hpair⟩
    refine ⟨S'.image (fun h ↦ (h, false)),
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).1), fun p hp q hq hpq ↦ ?_⟩
    obtain ⟨h₁, hh₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
    obtain ⟨h₂, hh₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
    exact areTransverseHyp_iff_areTransverse.mp (hpair hh₁ hh₂ fun heq ↦ hpq (heq ▸ rfl))
  · rintro ⟨S, rfl, hpair⟩
    have hinj : Set.InjOn Prod.fst (S : Set (HalfspaceIdx V)) :=
      fun p hp q hq hfst ↦ by by_contra hpq; exact (hpair hp hq hpq).ne_fst hfst
    refine ⟨S.image Prod.fst, Finset.card_image_of_injOn hinj, fun h₁ hh₁ h₂ hh₂ hne ↦ ?_⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh₁)
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh₂)
    exact (hpair hp hq fun heq ↦ hne (congrArg Prod.fst heq)).areTransverseHyp

private lemma nonempty_of_subcubeIn {V : Set (H → Bool)} {d : ℕ} (h : SubcubeIn V d) :
    Nonempty V :=
  let ⟨c, _, hcV, _⟩ := subcubeIn_iff.mp h; let ⟨v, hv⟩ := c.verts_nonempty; ⟨⟨v, hcV hv⟩⟩

/-- Positive-dimension Dimension Lemma without `[Nonempty V]` (active-hyperplane form). -/
theorem subcubeIn_iff_exists_transverseHyp_of_pos {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {d : ℕ} (hd : 1 ≤ d) :
    SubcubeIn V d ↔ ∃ S : Finset (CubicalComplex.activeCoords V),
        S.card = d ∧ (S : Set (CubicalComplex.activeCoords V)).Pairwise (AreTransverseHyp V) :=
  ⟨fun h ↦ have _ := nonempty_of_subcubeIn h; subcubeIn_iff_exists_transverseHyp.mp h,
   fun ⟨S, hcard, hpair⟩ ↦ by
     obtain ⟨h, _⟩ := Finset.card_pos.mp (hcard ▸ hd); obtain ⟨u, hu, _⟩ := h.2
     have _ : Nonempty V := ⟨⟨u, hu⟩⟩
     exact subcubeIn_iff_exists_transverseHyp.mpr ⟨S, hcard, hpair⟩⟩

/-- Positive-dimension Dimension Lemma without `[Nonempty V]` (oriented-halfspace form). -/
theorem subcubeIn_iff_exists_transverse_of_pos {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {d : ℕ} (hd : 1 ≤ d) :
    SubcubeIn V d ↔ ∃ S : Finset (HalfspaceIdx V),
        S.card = d ∧ (S : Set (HalfspaceIdx V)).Pairwise (AreTransverse V) :=
  ⟨fun h ↦ have _ := nonempty_of_subcubeIn h; subcubeIn_iff_exists_transverse.mp h,
   fun ⟨S, hcard, hpair⟩ ↦ by
     obtain ⟨p, _⟩ := Finset.card_pos.mp (hcard ▸ hd); obtain ⟨u, hu, _⟩ := p.1.2
     have _ : Nonempty V := ⟨⟨u, hu⟩⟩; exact subcubeIn_iff_exists_transverse.mpr ⟨S, hcard, hpair⟩⟩

/-- Dimension bound characterization via pairwise transverse halfspaces. -/
theorem hasDimAtMost_iff_transverse_le {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} :
    HasDimAtMost V D ↔ ∀ S : Finset (HalfspaceIdx V),
        (S : Set (HalfspaceIdx V)).Pairwise (AreTransverse V) → S.card ≤ D := by
  rw [hasDimAtMost_iff]
  exact ⟨fun hdim S hp ↦ hdim S.card (subcubeIn_iff_exists_transverse.mpr ⟨S, rfl, hp⟩),
    fun hS d hd ↦ let ⟨S, hc, hp⟩ := subcubeIn_iff_exists_transverse.mp hd; hc ▸ hS S hp⟩

/-- Dimension bound characterization via pairwise transverse active hyperplanes. -/
theorem hasDimAtMost_iff_transverseHyp_le {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} :
    HasDimAtMost V D ↔ ∀ S : Finset (CubicalComplex.activeCoords V),
        (S : Set (CubicalComplex.activeCoords V)).Pairwise (AreTransverseHyp V) → S.card ≤ D := by
  rw [hasDimAtMost_iff]
  exact ⟨fun hdim S hp ↦ hdim S.card (subcubeIn_iff_exists_transverseHyp.mpr ⟨S, rfl, hp⟩),
    fun hS d hd ↦ let ⟨S, hc, hp⟩ := subcubeIn_iff_exists_transverseHyp.mp hd; hc ▸ hS S hp⟩

/-- Equality of supremum cube dimension and supremum transverse family size
(`LeConte.tex:301-303`). -/
theorem sSup_subcubeIn_eq_sSup_transverse {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D) :
    sSup {d : ℕ | SubcubeIn V d} = sSup {k : ℕ | ∃ S : Finset (HalfspaceIdx V),
        (S : Set (HalfspaceIdx V)).Pairwise (AreTransverse V) ∧ S.card = k} :=
  le_antisymm
    (csSup_le ⟨0, subcubeIn_iff_exists_transverse.mpr ⟨∅, rfl, by simp⟩⟩ fun d hd ↦
      le_csSup ⟨D, by rintro _ ⟨S, hp, rfl⟩; exact hasDimAtMost_iff_transverse_le.mp hdim S hp⟩
        (let ⟨S, hc, hp⟩ := subcubeIn_iff_exists_transverse.mp hd; ⟨S, hp, hc⟩))
    (csSup_le ⟨0, ∅, by simp, rfl⟩ fun _ ⟨S, hp, hc⟩ ↦
      le_csSup ⟨D, fun _ hd ↦ hasDimAtMost_iff.mp hdim _ hd⟩
        (subcubeIn_iff_exists_transverse.mpr ⟨S, hc, hp⟩))

end DimensionLemma

/-! ### Product splitting -/

section ProductSplitting

variable {H : Type*}

private lemma cubeWallspace_principalOrientation_apply {V : Set (H → Bool)} (v : V)
    (h : CubicalComplex.activeCoords V) :
    IndexedWallspace.principalOrientation (cubeWallspace V) v h = v.1 h.1 := by
  cases hv : v.1 h.1 <;> simp [Wallspace.IndexedWallspace.principalOrientation_eq_false_iff,
    Wallspace.IndexedWallspace.principalOrientation_eq_true_iff, hv]

private lemma sageevCubeEquiv_apply_val {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (v₀ : V) (σ : IndexedWallspace.sageevCubeSet (cubeWallspace V) v₀)
    (h : CubicalComplex.activeCoords V) :
    (sageevCubeEquiv v₀ σ).1 h.1 = σ.1 h := by
  have heq := congrFun (principalOrientation_sageevCubeEquiv v₀ σ) h
  rwa [cubeWallspace_principalOrientation_apply] at heq

private lemma continuous_sumElim_restrict {K₁ K₂ : Set H} :
    Continuous (fun f : H → Bool ↦ Sum.elim (fun k : K₁ ↦ f k.1) (fun k : K₂ ↦ f k.1)) :=
  continuous_pi fun s ↦ by rcases s with k | k <;> exact continuous_apply k.1

private lemma nonempty_of_roller_cubeProd {V : Set (H → Bool)} {K₁ K₂ : Set H}
    (w : Roller (cubeProd (restrictCubeSet V K₁) (restrictCubeSet V K₂))) : V.Nonempty :=
  let ⟨_, hw₀⟩ := (nonempty_roller_iff (V := cubeProd _ _)).mp ⟨w⟩
  let ⟨v, hv, _⟩ := mem_restrictCubeSet_iff.mp (mem_cubeProd_iff.mp hw₀).1; ⟨v, hv⟩

private lemma exists_mem_V_of_consistent {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (v₀ : V) (σ : CubicalComplex.activeCoords V → Bool)
    (hcons : IndexedWallspace.IsConsistentOrientation (cubeWallspace V) σ)
    (hfin : (CubicalComplex.diffSet σ
      (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).Finite) :
    ∃ v : V, ∀ h : CubicalComplex.activeCoords V, v.1 h.1 = σ h :=
  let σ' : IndexedWallspace.sageevCubeSet (cubeWallspace V) v₀ :=
    ⟨σ, (Wallspace.IndexedWallspace.mem_sageevCubeSet_iff).mpr ⟨hcons, hfin⟩⟩
  ⟨sageevCubeEquiv v₀ σ', sageevCubeEquiv_apply_val v₀ σ'⟩

private lemma subtype_ext_of_eq_active {V : Set (H → Bool)} {v₁ v₂ : V}
    (h : ∀ k ∈ CubicalComplex.activeCoords V, v₁.1 k = v₂.1 k) : v₁ = v₂ := by
  classical
  exact Subtype.ext <| funext fun k ↦ if hk : k ∈ CubicalComplex.activeCoords V then h k hk
    else eq_on_inactive_of_mem_closure hk (subset_closure v₁.2) (subset_closure v₂.2)

section SplitMaps

variable {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V] {K₁ K₂ : Set H}
  (hdisj : Disjoint K₁ K₂) (hcov : CubicalComplex.activeCoords V ⊆ K₁ ∪ K₂)
  (htrans : ∀ h₁ : CubicalComplex.activeCoords V, h₁.1 ∈ K₁ →
    ∀ h₂ : CubicalComplex.activeCoords V, h₂.1 ∈ K₂ → AreTransverseHyp V h₁ h₂)

include hdisj hcov htrans

private lemma existsUnique_product_merge (p : restrictCubeSet V K₁ × restrictCubeSet V K₂) :
    ∃! v : V, (∀ k : K₁, v.1 k.1 = p.1.1 k) ∧ (∀ k : K₂, v.1 k.1 = p.2.1 k) := by
  classical
  obtain ⟨u₁, hu₁, hu₁_eq⟩ := mem_restrictCubeSet_iff.mp p.1.2
  obtain ⟨u₂, hu₂, hu₂_eq⟩ := mem_restrictCubeSet_iff.mp p.2.2
  let v₀ : V := ⟨u₁, hu₁⟩
  let σ : CubicalComplex.activeCoords V → Bool := fun h ↦ if h.1 ∈ K₁ then u₁ h.1 else u₂ h.1
  have hcons : IndexedWallspace.IsConsistentOrientation (cubeWallspace V) σ := by
    rw [Wallspace.IndexedWallspace.isConsistentOrientation_iff]; intro h₁ h₂
    by_cases hk₁ : h₁.1 ∈ K₁ <;> by_cases hk₂ : h₂.1 ∈ K₁
    · exact ⟨⟨u₁, hu₁⟩,
        mem_cubeWallspace_halfspace_iff.mpr (mem_cubeHalfspace_iff.mpr ⟨hu₁, by simp [σ, hk₁]⟩),
        mem_cubeWallspace_halfspace_iff.mpr (mem_cubeHalfspace_iff.mpr ⟨hu₁, by simp [σ, hk₂]⟩)⟩
    · obtain ⟨w, hw₁, hw₂⟩ := (areTransverseHyp_iff.mp
        (htrans h₁ hk₁ h₂ ((hcov h₂.2).resolve_left hk₂))) (σ h₁) (σ h₂)
      exact ⟨⟨w, cubeHalfspace_subset V _ hw₁⟩,
        mem_cubeWallspace_halfspace_iff.mpr hw₁, mem_cubeWallspace_halfspace_iff.mpr hw₂⟩
    · obtain ⟨w, hw₂, hw₁⟩ := (areTransverseHyp_iff.mp
        (htrans h₂ hk₂ h₁ ((hcov h₁.2).resolve_left hk₁))) (σ h₂) (σ h₁)
      exact ⟨⟨w, cubeHalfspace_subset V _ hw₁⟩,
        mem_cubeWallspace_halfspace_iff.mpr hw₁, mem_cubeWallspace_halfspace_iff.mpr hw₂⟩
    · exact ⟨⟨u₂, hu₂⟩,
        mem_cubeWallspace_halfspace_iff.mpr (mem_cubeHalfspace_iff.mpr ⟨hu₂, by simp [σ, hk₁]⟩),
        mem_cubeWallspace_halfspace_iff.mpr (mem_cubeHalfspace_iff.mpr ⟨hu₂, by simp [σ, hk₂]⟩)⟩
  have hfin : (CubicalComplex.diffSet σ
      (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).Finite := by
    have hsub : Subtype.val '' CubicalComplex.diffSet σ
        (IndexedWallspace.principalOrientation (cubeWallspace V) v₀) ⊆
        CubicalComplex.diffSet u₁ u₂ := by
      rintro _ ⟨h, hh, rfl⟩
      rw [CubicalComplex.mem_diffSet_iff, cubeWallspace_principalOrientation_apply] at hh
      dsimp only [σ, v₀] at hh; split_ifs at hh; exacts [absurd rfl hh, Ne.symm hh]
    exact Set.Finite.of_finite_image
      ((CubicalComplex.IsMedianCubeSet.finite_diffSet hu₁ hu₂).subset hsub)
      Subtype.val_injective.injOn
  obtain ⟨v, hv_eq⟩ := exists_mem_V_of_consistent v₀ σ hcons hfin
  refine ⟨v, ⟨fun k ↦ ?_, fun k ↦ ?_⟩, fun w ⟨hw₁, hw₂⟩ ↦ subtype_ext_of_eq_active fun k hk ↦ ?_⟩
  · rw [← hu₁_eq]; by_cases hk : k.1 ∈ CubicalComplex.activeCoords V
    · rw [hv_eq ⟨k.1, hk⟩]; simp [σ, k.2]
    · exact eq_on_inactive_of_mem_closure hk (subset_closure v.2) (subset_closure hu₁)
  · rw [← hu₂_eq]; by_cases hk : k.1 ∈ CubicalComplex.activeCoords V
    · rw [hv_eq ⟨k.1, hk⟩]; simp [σ, Set.disjoint_right.mp hdisj k.2]
    · exact eq_on_inactive_of_mem_closure hk (subset_closure v.2) (subset_closure hu₂)
  · rcases hcov hk with hk₁ | hk₂
    · rw [hw₁ ⟨k, hk₁⟩, hv_eq ⟨k, hk⟩, ← hu₁_eq]; simp [σ, hk₁]
    · rw [hw₂ ⟨k, hk₂⟩, hv_eq ⟨k, hk⟩, ← hu₂_eq]; simp [σ, Set.disjoint_right.mp hdisj hk₂]

/-- Canonical product splitting of a median cube set `V` across a transverse partition
`K₁, K₂` (`LeConte.tex:305`). -/
noncomputable def productSplittingEquiv : V ≃ restrictCubeSet V K₁ × restrictCubeSet V K₂ where
  toFun v := (⟨fun k ↦ v.1 k.1, mem_restrictCubeSet_iff.mpr ⟨v.1, v.2, rfl⟩⟩,
    ⟨fun k ↦ v.1 k.1, mem_restrictCubeSet_iff.mpr ⟨v.1, v.2, rfl⟩⟩)
  invFun p := (existsUnique_product_merge hdisj hcov htrans p).choose
  left_inv v := ((existsUnique_product_merge hdisj hcov htrans _).choose_spec.2 v
    ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩).symm
  right_inv p := by
    have h := (existsUnique_product_merge hdisj hcov htrans p).choose_spec.1
    ext k <;> [exact h.1 k; exact h.2 k]

@[simp, grind =] lemma productSplittingEquiv_fst_apply (v : V) (k : K₁) :
    (productSplittingEquiv hdisj hcov htrans v).1.1 k = v.1 k.1 := by rfl

@[simp, grind =] lemma productSplittingEquiv_snd_apply (v : V) (k : K₂) :
    (productSplittingEquiv hdisj hcov htrans v).2.1 k = v.1 k.1 := by rfl

@[simp, grind =] theorem productSplittingEquiv_symm_apply_left
    (p : restrictCubeSet V K₁ × restrictCubeSet V K₂) (k : K₁) :
    ((productSplittingEquiv hdisj hcov htrans).symm p).1 k.1 = p.1.1 k :=
  congrFun (congrArg Subtype.val
    (congrArg Prod.fst ((productSplittingEquiv hdisj hcov htrans).apply_symm_apply p))) k

@[simp, grind =] theorem productSplittingEquiv_symm_apply_right
    (p : restrictCubeSet V K₁ × restrictCubeSet V K₂) (k : K₂) :
    ((productSplittingEquiv hdisj hcov htrans).symm p).1 k.1 = p.2.1 k :=
  congrFun (congrArg Subtype.val
    (congrArg Prod.snd ((productSplittingEquiv hdisj hcov htrans).apply_symm_apply p))) k

theorem ncard_diffSet_productSplittingEquiv (u v : V) :
    (CubicalComplex.diffSet u.1 v.1).ncard =
      (CubicalComplex.diffSet (productSplittingEquiv hdisj hcov htrans u).1.1
          (productSplittingEquiv hdisj hcov htrans v).1.1).ncard +
        (CubicalComplex.diffSet (productSplittingEquiv hdisj hcov htrans u).2.1
          (productSplittingEquiv hdisj hcov htrans v).2.1).ncard := by
  let _ := isMedianCubeSet_restrictCubeSet V K₁; let _ := isMedianCubeSet_restrictCubeSet V K₂
  let e := productSplittingEquiv hdisj hcov htrans
  let S₁ := Subtype.val '' CubicalComplex.diffSet (e u).1.1 (e v).1.1
  let S₂ := Subtype.val '' CubicalComplex.diffSet (e u).2.1 (e v).2.1
  have hSdisj : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨k₁, _, h₁⟩ ⟨k₂, _, h₂⟩ ↦
    Set.disjoint_left.mp hdisj k₁.2 ((h₁.trans h₂.symm) ▸ k₂.2)
  have heq : CubicalComplex.diffSet u.1 v.1 = S₁ ∪ S₂ := by
    ext k; simp only [S₁, S₂, e, Set.mem_union, Set.mem_image, CubicalComplex.mem_diffSet_iff,
      productSplittingEquiv_fst_apply, productSplittingEquiv_snd_apply, Subtype.exists]
    exact ⟨fun hne ↦ (hcov ⟨u.1, u.2, v.1, v.2, hne⟩).elim
        (fun h1 ↦ Or.inl ⟨k, h1, hne, rfl⟩) (fun h2 ↦ Or.inr ⟨k, h2, hne, rfl⟩),
      fun | Or.inl ⟨_, _, h, rfl⟩ => h | Or.inr ⟨_, _, h, rfl⟩ => h⟩
  rw [heq, Set.ncard_union_eq hSdisj
    ((CubicalComplex.IsMedianCubeSet.finite_diffSet (e u).1.2 (e v).1.2).image Subtype.val)
    ((CubicalComplex.IsMedianCubeSet.finite_diffSet (e u).2.2 (e v).2.2).image Subtype.val),
    Set.ncard_image_of_injective _ Subtype.val_injective,
    Set.ncard_image_of_injective _ Subtype.val_injective]

theorem productSplittingEquiv_median (x y z : V) :
    let e := productSplittingEquiv hdisj hcov htrans
    e ⟨Subcube.median x.1 y.1 z.1, CubicalComplex.IsMedianCubeSet.isMedianClosed x.2 y.2 z.2⟩ =
      (⟨Subcube.median (e x).1.1 (e y).1.1 (e z).1.1,
          (isMedianCubeSet_restrictCubeSet V K₁).isMedianClosed (e x).1.2 (e y).1.2 (e z).1.2⟩,
       ⟨Subcube.median (e x).2.1 (e y).2.1 (e z).2.1,
          (isMedianCubeSet_restrictCubeSet V K₂).isMedianClosed
            (e x).2.2 (e y).2.2 (e z).2.2⟩) := by
  ext <;> rfl

private noncomputable def splitCubeFun (hV : V.Nonempty) (K₁ K₂ : Set H)
    (f : K₁ ⊕ K₂ → Bool) (k : H) : Bool := by
  classical
  exact if hk₁ : k ∈ K₁ then f (Sum.inl ⟨k, hk₁⟩)
    else if hk₂ : k ∈ K₂ then f (Sum.inr ⟨k, hk₂⟩) else hV.some k

private noncomputable def splitCubeInvFun
    (w : Roller (cubeProd (restrictCubeSet V K₁) (restrictCubeSet V K₂))) : Roller V := by
  classical
  have hV := nonempty_of_roller_cubeProd w
  have hψ_cont : Continuous (splitCubeFun hV K₁ K₂) := continuous_pi fun k ↦ by
    dsimp only [splitCubeFun]; split_ifs
    exacts [continuous_apply _, continuous_apply _, continuous_const]
  have hψ_maps : Set.MapsTo (splitCubeFun hV K₁ K₂)
      (cubeProd (restrictCubeSet V K₁) (restrictCubeSet V K₂)) V := by
    intro f hf; rw [mem_cubeProd_iff] at hf
    let p : restrictCubeSet V K₁ × restrictCubeSet V K₂ :=
      (⟨f ∘ Sum.inl, hf.1⟩, ⟨f ∘ Sum.inr, hf.2⟩)
    let v := (productSplittingEquiv hdisj hcov htrans).symm p
    have heq : splitCubeFun hV K₁ K₂ f = v.1 := by
      ext k; dsimp only [splitCubeFun]; split_ifs with hk₁ hk₂
      · exact (productSplittingEquiv_symm_apply_left hdisj hcov htrans p ⟨k, hk₁⟩).symm
      · exact (productSplittingEquiv_symm_apply_right hdisj hcov htrans p ⟨k, hk₂⟩).symm
      · exact eq_on_inactive_of_mem_closure (fun hact ↦ (hcov hact).elim hk₁ hk₂)
          (subset_closure hV.some_mem) (subset_closure v.2)
    exact heq ▸ v.2
  exact ⟨splitCubeFun hV K₁ K₂ w, hψ_maps.closure hψ_cont w.mem_closure'⟩

/-- Canonical homeomorphism `Roller V ≃ₜ Roller (cubeProd (restrictCubeSet V K₁)
(restrictCubeSet V K₂))` (`LeConte.tex:305`). -/
noncomputable def productSplittingCubeProdEquiv :
    Roller V ≃ₜ Roller (cubeProd (restrictCubeSet V K₁) (restrictCubeSet V K₂)) where
  toFun u := ⟨Sum.elim (fun k ↦ u k.1) (fun k ↦ u k.1),
    (Set.MapsTo.closure (s := V) (t := cubeProd (restrictCubeSet V K₁) (restrictCubeSet V K₂))
      (f := fun f ↦ Sum.elim (fun k ↦ f k.1) (fun k ↦ f k.1))
      (fun v hv ↦ mem_cubeProd_iff.mpr
        ⟨mem_restrictCubeSet_iff.mpr ⟨v, hv, rfl⟩, mem_restrictCubeSet_iff.mpr ⟨v, hv, rfl⟩⟩)
      continuous_sumElim_restrict) u.mem_closure'⟩
  invFun := splitCubeInvFun hdisj hcov htrans
  left_inv u := by
    classical
    have hV : V.Nonempty := (nonempty_roller_iff (V := V)).mp ⟨u⟩
    ext k; dsimp only [splitCubeInvFun, splitCubeFun, roller_coe_mk_apply]
    split_ifs with hk₁ hk₂
    exacts [rfl, rfl, eq_on_inactive_of_mem_closure (fun hact ↦ (hcov hact).elim hk₁ hk₂)
      (subset_closure hV.some_mem) u.mem_closure']
  right_inv w := by
    classical
    ext s; dsimp only [splitCubeInvFun, splitCubeFun, roller_coe_mk_apply]; rcases s with k₁ | k₂
    · simp
    · simp [Set.disjoint_right.mp hdisj k₂.2]
  continuous_toFun := isInducing_rollerToFun.continuous_iff.mpr
    (continuous_sumElim_restrict.comp isInducing_rollerToFun.continuous)
  continuous_invFun := by
    classical
    by_cases hV : V.Nonempty
    · rw [isInducing_rollerToFun.continuous_iff]; refine continuous_pi fun k ↦ ?_
      change Continuous fun
        w : Roller (cubeProd (restrictCubeSet V K₁) (restrictCubeSet V K₂)) ↦
          splitCubeFun hV K₁ K₂ w.toFun k
      dsimp only [splitCubeFun]; split_ifs
      exacts [(continuous_apply _).comp isInducing_rollerToFun.continuous,
        (continuous_apply _).comp isInducing_rollerToFun.continuous, continuous_const]
    · have _ : IsEmpty (Roller (cubeProd (restrictCubeSet V K₁) (restrictCubeSet V K₂))) :=
        ⟨fun w ↦ hV (nonempty_of_roller_cubeProd w)⟩
      exact continuous_of_discreteTopology

/-- Canonical homeomorphism `Roller V ≃ₜ Roller (restrictCubeSet V K₁) ×
Roller (restrictCubeSet V K₂)` (`LeConte.tex:305`). -/
noncomputable def productSplittingRollerEquiv :
    Roller V ≃ₜ Roller (restrictCubeSet V K₁) × Roller (restrictCubeSet V K₂) :=
  (productSplittingCubeProdEquiv hdisj hcov htrans).trans
    (rollerProdEquiv (restrictCubeSet V K₁) (restrictCubeSet V K₂))

@[simp, grind =] theorem productSplittingRollerEquiv_fst (u : Roller V) :
    (productSplittingRollerEquiv hdisj hcov htrans u).1 = rollerRestrict V K₁ u := by
  ext k; dsimp only [productSplittingRollerEquiv, Homeomorph.trans_apply]
  rw [rollerProdEquiv_fst_apply, rollerRestrict_apply]; rfl

@[simp, grind =] theorem productSplittingRollerEquiv_snd (u : Roller V) :
    (productSplittingRollerEquiv hdisj hcov htrans u).2 = rollerRestrict V K₂ u := by
  ext k; dsimp only [productSplittingRollerEquiv, Homeomorph.trans_apply]
  rw [rollerProdEquiv_snd_apply, rollerRestrict_apply]; rfl

theorem productSplittingRollerEquiv_median (x y z : Roller V) :
    let _ := isMedianCubeSet_restrictCubeSet V K₁; let _ := isMedianCubeSet_restrictCubeSet V K₂
    productSplittingRollerEquiv hdisj hcov htrans (MedianAlgebra.median x y z) =
      MedianAlgebra.median (productSplittingRollerEquiv hdisj hcov htrans x)
        (productSplittingRollerEquiv hdisj hcov htrans y)
        (productSplittingRollerEquiv hdisj hcov htrans z) := by
  let _ := isMedianCubeSet_restrictCubeSet V K₁; let _ := isMedianCubeSet_restrictCubeSet V K₂
  ext k <;> simp [prod_median_apply, roller_median_apply]

theorem rollerDist_productSplittingRollerEquiv (u v : Roller V) :
    rollerDist u v =
      rollerDist (productSplittingRollerEquiv hdisj hcov htrans u).1
          (productSplittingRollerEquiv hdisj hcov htrans v).1 +
        rollerDist (productSplittingRollerEquiv hdisj hcov htrans u).2
          (productSplittingRollerEquiv hdisj hcov htrans v).2 := by
  simp only [productSplittingRollerEquiv_fst, productSplittingRollerEquiv_snd]
  let S₁ := {h : CubicalComplex.activeCoords (restrictCubeSet V K₁) |
    rollerRestrict V K₁ u h.1 ≠ rollerRestrict V K₁ v h.1}
  let S₂ := {h : CubicalComplex.activeCoords (restrictCubeSet V K₂) |
    rollerRestrict V K₂ u h.1 ≠ rollerRestrict V K₂ v h.1}
  let f₁ : CubicalComplex.activeCoords (restrictCubeSet V K₁) → CubicalComplex.activeCoords V :=
    fun h ↦ ⟨h.1.1, (activeCoords_restrictCubeSet V K₁ h.1).mp h.2⟩
  let f₂ : CubicalComplex.activeCoords (restrictCubeSet V K₂) → CubicalComplex.activeCoords V :=
    fun h ↦ ⟨h.1.1, (activeCoords_restrictCubeSet V K₂ h.1).mp h.2⟩
  have hf₁ : Function.Injective f₁ :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : CubicalComplex.activeCoords V ↦ a.1) h))
  have hf₂ : Function.Injective f₂ :=
    fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun a : CubicalComplex.activeCoords V ↦ a.1) h))
  have hdisjS : Disjoint (f₁ '' S₁) (f₂ '' S₂) := Set.disjoint_left.mpr fun _ ⟨h₁, _, e₁⟩
    ⟨h₂, _, e₂⟩ ↦ Set.disjoint_left.mp hdisj h₁.1.2
      ((congrArg Subtype.val (e₁.trans e₂.symm)) ▸ h₂.1.2)
  have hunion : {h : CubicalComplex.activeCoords V | u h.1 ≠ v h.1} = (f₁ '' S₁) ∪ (f₂ '' S₂) := by
    ext h; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, S₁, S₂, f₁, f₂,
      rollerRestrict_apply]
    exact ⟨fun hne ↦ (hcov h.2).elim
        (fun hk₁ ↦ Or.inl ⟨⟨⟨h.1, hk₁⟩, (activeCoords_restrictCubeSet V K₁ _).mpr h.2⟩, hne, rfl⟩)
        (fun hk₂ ↦ Or.inr ⟨⟨⟨h.1, hk₂⟩, (activeCoords_restrictCubeSet V K₂ _).mpr h.2⟩, hne, rfl⟩),
      fun | Or.inl ⟨_, hne, heq⟩ => (congrArg Subtype.val heq) ▸ hne
          | Or.inr ⟨_, hne, heq⟩ => (congrArg Subtype.val heq) ▸ hne⟩
  rw [rollerDist_def, rollerDist_def, rollerDist_def, hunion, Set.encard_union_eq hdisjS,
    hf₁.encard_image, hf₂.encard_image]

end SplitMaps

private lemma halfspacePartition_coords_disjoint {V : Set (H → Bool)}
    {𝔓₁ 𝔓₂ : Set (HalfspaceIdx V)} (hdisj : Disjoint 𝔓₁ 𝔓₂)
    (hflip₁ : ∀ p ∈ 𝔓₁, halfspaceFlip p ∈ 𝔓₁) (hflip₂ : ∀ p ∈ 𝔓₂, halfspaceFlip p ∈ 𝔓₂) :
    Disjoint {h : H | ∃ p ∈ 𝔓₁, p.1.1 = h} {h : H | ∃ p ∈ 𝔓₂, p.1.1 = h} := by
  rw [Set.disjoint_left]; rintro k ⟨p, hp, rfl⟩ ⟨q, hq, hqk⟩
  have h1 : p.1 = q.1 := Subtype.ext hqk.symm
  let p' := if p.2 then halfspaceFlip p else p; let q' := if q.2 then halfspaceFlip q else q
  have hp' : p' ∈ 𝔓₁ := by cases hp2 : p.2 <;> simp [p', hp2, hp, hflip₁ p hp]
  have hq' : q' ∈ 𝔓₂ := by cases hq2 : q.2 <;> simp [q', hq2, hq, hflip₂ q hq]
  have heq : p' = q' := by
    ext
    · cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp [p', q', hp2, hq2, halfspaceFlip_fst, h1]
    · cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp [p', q', hp2, hq2, halfspaceFlip_snd]
  exact Set.disjoint_left.mp hdisj hp' (heq ▸ hq')

private lemma halfspacePartition_coords_cover {V : Set (H → Bool)}
    {𝔓₁ 𝔓₂ : Set (HalfspaceIdx V)} (hcov : 𝔓₁ ∪ 𝔓₂ = Set.univ) :
    CubicalComplex.activeCoords V ⊆
      {h : H | ∃ p ∈ 𝔓₁, p.1.1 = h} ∪ {h : H | ∃ p ∈ 𝔓₂, p.1.1 = h} := fun k hk ↦
  (show ((⟨k, hk⟩, false) : HalfspaceIdx V) ∈ 𝔓₁ ∪ 𝔓₂ from hcov ▸ trivial).elim
    (fun h1 ↦ Or.inl ⟨(⟨k, hk⟩, false), h1, rfl⟩)
    (fun h2 ↦ Or.inr ⟨(⟨k, hk⟩, false), h2, rfl⟩)

private lemma halfspacePartition_coords_trans {V : Set (H → Bool)}
    {𝔓₁ 𝔓₂ : Set (HalfspaceIdx V)} (htrans : ∀ p ∈ 𝔓₁, ∀ q ∈ 𝔓₂, AreTransverse V p q) :
    ∀ h₁ : CubicalComplex.activeCoords V, h₁.1 ∈ {h : H | ∃ p ∈ 𝔓₁, p.1.1 = h} →
      ∀ h₂ : CubicalComplex.activeCoords V, h₂.1 ∈ {h : H | ∃ p ∈ 𝔓₂, p.1.1 = h} →
        AreTransverseHyp V h₁ h₂ := by
  rintro h₁ ⟨p, hp, hp1⟩ h₂ ⟨q, hq, hq1⟩
  rw [← (Subtype.ext hp1 : p.1 = h₁), ← (Subtype.ext hq1 : q.1 = h₂)]
  exact (htrans p hp q hq).areTransverseHyp

/-- Canonical product splitting induced by an involution-invariant transverse halfspace
partition `𝔓₁ ⊔ 𝔓₂ = HalfspaceIdx V` (`LeConte.tex:305`). -/
noncomputable def productSplittingEquiv_of_halfspacePartition {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {𝔓₁ 𝔓₂ : Set (HalfspaceIdx V)}
    (hdisj : Disjoint 𝔓₁ 𝔓₂) (hcov : 𝔓₁ ∪ 𝔓₂ = Set.univ)
    (hflip₁ : ∀ p ∈ 𝔓₁, halfspaceFlip p ∈ 𝔓₁) (hflip₂ : ∀ p ∈ 𝔓₂, halfspaceFlip p ∈ 𝔓₂)
    (htrans : ∀ p ∈ 𝔓₁, ∀ q ∈ 𝔓₂, AreTransverse V p q) :
    V ≃ restrictCubeSet V {h : H | ∃ p ∈ 𝔓₁, p.1.1 = h} ×
      restrictCubeSet V {h : H | ∃ p ∈ 𝔓₂, p.1.1 = h} :=
  productSplittingEquiv (halfspacePartition_coords_disjoint hdisj hflip₁ hflip₂)
    (halfspacePartition_coords_cover hcov) (halfspacePartition_coords_trans htrans)

/-- Roller product homeomorphism induced by an involution-invariant transverse halfspace
partition `𝔓₁ ⊔ 𝔓₂ = HalfspaceIdx V` (`LeConte.tex:305`). -/
noncomputable def productSplittingRollerEquiv_of_halfspacePartition {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {𝔓₁ 𝔓₂ : Set (HalfspaceIdx V)}
    (hdisj : Disjoint 𝔓₁ 𝔓₂) (hcov : 𝔓₁ ∪ 𝔓₂ = Set.univ)
    (hflip₁ : ∀ p ∈ 𝔓₁, halfspaceFlip p ∈ 𝔓₁) (hflip₂ : ∀ p ∈ 𝔓₂, halfspaceFlip p ∈ 𝔓₂)
    (htrans : ∀ p ∈ 𝔓₁, ∀ q ∈ 𝔓₂, AreTransverse V p q) :
    Roller V ≃ₜ Roller (restrictCubeSet V {h : H | ∃ p ∈ 𝔓₁, p.1.1 = h}) ×
      Roller (restrictCubeSet V {h : H | ∃ p ∈ 𝔓₂, p.1.1 = h}) :=
  productSplittingRollerEquiv (halfspacePartition_coords_disjoint hdisj hflip₁ hflip₂)
    (halfspacePartition_coords_cover hcov) (halfspacePartition_coords_trans htrans)

end ProductSplitting

/-! ### Irreducibility and Caprace–Sageev Proposition 2.6 -/

section CapraceSageevDecomposition

variable {H : Type*}

/-- A median cube set `V` is **irreducible** if it admits no nontrivial involution-invariant
transverse partition of its halfspaces (`LeConte.tex:305`). -/
def IsIrreducibleCubeSet {H : Type*} (V : Set (H → Bool)) : Prop :=
  CubicalComplex.IsMedianCubeSet V ∧
    ∀ 𝔓₁ 𝔓₂ : Set (HalfspaceIdx V), Disjoint 𝔓₁ 𝔓₂ → 𝔓₁ ∪ 𝔓₂ = Set.univ →
      (∀ p ∈ 𝔓₁, halfspaceFlip p ∈ 𝔓₁) → (∀ p ∈ 𝔓₂, halfspaceFlip p ∈ 𝔓₂) →
      (∀ p ∈ 𝔓₁, ∀ q ∈ 𝔓₂, AreTransverse V p q) → 𝔓₁ = ∅ ∨ 𝔓₂ = ∅

lemma isIrreducibleCubeSet_def (V : Set (H → Bool)) :
    IsIrreducibleCubeSet V = (CubicalComplex.IsMedianCubeSet V ∧
      ∀ 𝔓₁ 𝔓₂ : Set (HalfspaceIdx V), Disjoint 𝔓₁ 𝔓₂ → 𝔓₁ ∪ 𝔓₂ = Set.univ →
        (∀ p ∈ 𝔓₁, halfspaceFlip p ∈ 𝔓₁) → (∀ p ∈ 𝔓₂, halfspaceFlip p ∈ 𝔓₂) →
        (∀ p ∈ 𝔓₁, ∀ q ∈ 𝔓₂, AreTransverse V p q) → 𝔓₁ = ∅ ∨ 𝔓₂ = ∅) := by rfl

lemma isIrreducibleCubeSet_iff {V : Set (H → Bool)} :
    IsIrreducibleCubeSet V ↔ CubicalComplex.IsMedianCubeSet V ∧
      ∀ 𝔓₁ 𝔓₂ : Set (HalfspaceIdx V), Disjoint 𝔓₁ 𝔓₂ → 𝔓₁ ∪ 𝔓₂ = Set.univ →
        (∀ p ∈ 𝔓₁, halfspaceFlip p ∈ 𝔓₁) → (∀ p ∈ 𝔓₂, halfspaceFlip p ∈ 𝔓₂) →
        (∀ p ∈ 𝔓₁, ∀ q ∈ 𝔓₂, AreTransverse V p q) → 𝔓₁ = ∅ ∨ 𝔓₂ = ∅ := by exact Iff.rfl

/-- Equivalence relation generated by non-transversality on `activeCoords V`. -/
def NonTransverseRel {H : Type*} (V : Set (H → Bool)) :
    CubicalComplex.activeCoords V → CubicalComplex.activeCoords V → Prop :=
  Relation.EqvGen (fun h₁ h₂ ↦ ¬ AreTransverseHyp V h₁ h₂)

lemma nonTransverseRel_def (V : Set (H → Bool)) :
    NonTransverseRel V = Relation.EqvGen (fun h₁ h₂ ↦ ¬ AreTransverseHyp V h₁ h₂) := by rfl

@[simp, grind =] lemma nonTransverseRel_iff {V : Set (H → Bool)}
    {h₁ h₂ : CubicalComplex.activeCoords V} :
    NonTransverseRel V h₁ h₂ ↔
      Relation.EqvGen (fun a b ↦ ¬ AreTransverseHyp V a b) h₁ h₂ := by exact Iff.rfl

theorem equivalence_nonTransverseRel (V : Set (H → Bool)) : Equivalence (NonTransverseRel V) :=
  Relation.EqvGen.is_equivalence _

/-- Setoid on `activeCoords V` induced by `NonTransverseRel V`. -/
def nonTransverseSetoid {H : Type*} (V : Set (H → Bool)) :
    Setoid (CubicalComplex.activeCoords V) := ⟨NonTransverseRel V, equivalence_nonTransverseRel V⟩

/-- Irreducible hyperplane components of `V` (`LeConte.tex:307-309`). -/
abbrev IrredComponent {H : Type*} (V : Set (H → Bool)) : Type _ :=
  Quotient (nonTransverseSetoid V)

/-- Canonical quotient projection `activeCoords V → IrredComponent V`. -/
def irredComponentMk {V : Set (H → Bool)} (h : CubicalComplex.activeCoords V) :
    IrredComponent V := Quotient.mk (nonTransverseSetoid V) h

lemma irredComponentMk_def {V : Set (H → Bool)} (h : CubicalComplex.activeCoords V) :
    irredComponentMk h = Quotient.mk (nonTransverseSetoid V) h := by rfl

@[simp] theorem irredComponentMk_eq_iff {V : Set (H → Bool)}
    {h₁ h₂ : CubicalComplex.activeCoords V} :
    irredComponentMk h₁ = irredComponentMk h₂ ↔ NonTransverseRel V h₁ h₂ := Quotient.eq

theorem irredComponentMk_surjective (V : Set (H → Bool)) :
    Function.Surjective (irredComponentMk (V := V)) := Quotient.mk_surjective

/-- Coordinate subset `K_c ⊆ H` belonging to irreducible component `c : IrredComponent V`. -/
def componentCoords {H : Type*} (V : Set (H → Bool)) (c : IrredComponent V) : Set H :=
  {k : H | ∃ h : CubicalComplex.activeCoords V, h.1 = k ∧ irredComponentMk h = c}

lemma componentCoords_def (V : Set (H → Bool)) (c : IrredComponent V) :
    componentCoords V c =
      {k : H | ∃ h : CubicalComplex.activeCoords V, h.1 = k ∧ irredComponentMk h = c} := by rfl

@[simp, grind =] lemma mem_componentCoords_iff {V : Set (H → Bool)} {c : IrredComponent V}
    {k : H} : k ∈ componentCoords V c ↔
      ∃ h : CubicalComplex.activeCoords V, h.1 = k ∧ irredComponentMk h = c := by exact Iff.rfl

theorem disjoint_componentCoords {V : Set (H → Bool)} {c₁ c₂ : IrredComponent V} (hne : c₁ ≠ c₂) :
    Disjoint (componentCoords V c₁) (componentCoords V c₂) := by
  rw [Set.disjoint_left]; rintro k ⟨h₁, rfl, rfl⟩ ⟨h₂, h21, rfl⟩
  exact hne (congrArg irredComponentMk (Subtype.ext h21.symm))

theorem areTransverseHyp_of_ne_irredComponentMk {V : Set (H → Bool)}
    {h₁ h₂ : CubicalComplex.activeCoords V} (hne : irredComponentMk h₁ ≠ irredComponentMk h₂) :
    AreTransverseHyp V h₁ h₂ := by
  by_contra hnot; exact hne (irredComponentMk_eq_iff.mpr (Relation.EqvGen.rel h₁ h₂ hnot))

/-- The irreducible median cube factor `restrictCubeSet V (componentCoords V c)`. -/
abbrev irredFactor {H : Type*} (V : Set (H → Bool)) (c : IrredComponent V) :
    Set (componentCoords V c → Bool) := restrictCubeSet V (componentCoords V c)

lemma irredFactor_def (V : Set (H → Bool)) (c : IrredComponent V) :
    irredFactor V c = restrictCubeSet V (componentCoords V c) := by rfl

lemma mem_irredFactor_iff {V : Set (H → Bool)} {c : IrredComponent V}
    {w : componentCoords V c → Bool} :
    w ∈ irredFactor V c ↔ ∃ v ∈ V, (fun k : componentCoords V c ↦ v k.1) = w :=
  mem_restrictCubeSet_iff

theorem isMedianCubeSet_irredFactor {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (c : IrredComponent V) : CubicalComplex.IsMedianCubeSet (irredFactor V c) :=
  isMedianCubeSet_restrictCubeSet V (componentCoords V c)

/-- Finiteness and dimension bound on `IrredComponent V` (`LeConte.tex:307-309`). -/
theorem finite_irredComponent_of_hasDimAtMost {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D) :
    Finite (IrredComponent V) ∧ Nat.card (IrredComponent V) ≤ D := by
  classical
  have hcard_le : ∀ T : Finset (IrredComponent V), T.card ≤ D := fun T ↦ by
    choose rep hrep using fun c : IrredComponent V ↦ irredComponentMk_surjective V c
    let S := T.image fun c ↦ (rep c, false)
    have hinj : Set.InjOn (fun c ↦ (rep c, false)) (T : Set (IrredComponent V)) :=
      fun c₁ _ c₂ _ heq ↦ by
        have hre : rep c₁ = rep c₂ := congrArg Prod.fst heq; rw [← hrep c₁, ← hrep c₂, hre]
    have hSpair : (S : Set (HalfspaceIdx V)).Pairwise (AreTransverse V) := by
      intro p hp q hq hpq
      obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hp)
      obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hq)
      exact areTransverseHyp_iff_areTransverse.mp <| areTransverseHyp_of_ne_irredComponentMk <| by
        rw [hrep c₁, hrep c₂]; exact fun heq ↦ hpq (heq ▸ rfl)
    rw [← Finset.card_image_of_injOn hinj]
    exact hasDimAtMost_iff_transverse_le.mp hdim S hSpair
  have hfin : Finite (IrredComponent V) := by
    by_contra hinf; rw [not_finite_iff_infinite] at hinf
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq (IrredComponent V) (D + 1)
    have hle := hcard_le T; omega
  let _ := hfin; let _ : Fintype (IrredComponent V) := Fintype.ofFinite (IrredComponent V)
  exact ⟨hfin, by rw [Nat.card_eq_fintype_card]; exact hcard_le Finset.univ⟩

/-- Every irreducible factor `irredFactor V c` is irreducible (`LeConte.tex:307-309`). -/
theorem isIrreducibleCubeSet_irredFactor {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
    (c : IrredComponent V) : IsIrreducibleCubeSet (irredFactor V c) := by
  let _ := isMedianCubeSet_irredFactor c; rw [isIrreducibleCubeSet_iff]
  refine ⟨inferInstance, fun 𝔓₁ 𝔓₂ hdisj hcov _ hflip₂ htrans ↦ ?_⟩
  by_contra hnot; push Not at hnot
  obtain ⟨p₀, hp₀⟩ := hnot.1; obtain ⟨q₀, hq₀⟩ := hnot.2
  let π : HalfspaceIdx (irredFactor V c) → CubicalComplex.activeCoords V :=
    fun p ↦ ⟨p.1.1.1, (activeCoords_restrictCubeSet V (componentCoords V c) p.1.1).mp p.1.2⟩
  let A₁ := π '' 𝔓₁; let A₂ := π '' 𝔓₂
  have hπ_mk : ∀ p : HalfspaceIdx (irredFactor V c), irredComponentMk (π p) = c := fun p ↦ by
    obtain ⟨h, hh1, hhc⟩ := p.1.1.2; exact (Subtype.ext hh1.symm : π p = h) ▸ hhc
  have hA_disj : Disjoint A₁ A₂ := by
    rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hfst : p.1 = q.1 :=
      Subtype.ext (Subtype.ext (congrArg (fun a : CubicalComplex.activeCoords V ↦ a.1) hqp.symm))
    by_cases hb : p.2 = q.2
    · exact Set.disjoint_left.mp hdisj hp ((Prod.ext hfst hb).symm ▸ hq)
    · have hfl : halfspaceFlip q = p := Prod.ext
        ((halfspaceFlip_fst q).trans hfst.symm)
        (by rw [halfspaceFlip_snd]; cases hp2 : p.2 <;> cases hq2 : q.2 <;> simp [hp2, hq2] at hb ⊢)
      exact Set.disjoint_left.mp hdisj hp (hfl ▸ hflip₂ q hq)
  have hmem_A : ∀ h : CubicalComplex.activeCoords V, irredComponentMk h = c → h ∈ A₁ ∪ A₂ := by
    intro h hc; have hk : h.1 ∈ componentCoords V c := ⟨h, rfl, hc⟩
    let p : HalfspaceIdx (irredFactor V c) :=
      (⟨⟨h.1, hk⟩, (activeCoords_restrictCubeSet V (componentCoords V c) ⟨h.1, hk⟩).mpr h.2⟩, false)
    exact (show p ∈ 𝔓₁ ∪ 𝔓₂ from hcov ▸ trivial).elim
      (fun hp₁ ↦ Or.inl ⟨p, hp₁, Subtype.ext rfl⟩) (fun hp₂ ↦ Or.inr ⟨p, hp₂, Subtype.ext rfl⟩)
  have htrans_A : ∀ h₁ ∈ A₁, ∀ h₂ ∈ A₂, AreTransverseHyp V h₁ h₂ := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩; rw [areTransverseHyp_iff]; intro b₁ b₂
    obtain ⟨w, hw₁, hw₂⟩ := (areTransverseHyp_iff.mp (htrans p hp q hq).areTransverseHyp) b₁ b₂
    rw [mem_cubeHalfspace_iff] at hw₁ hw₂
    obtain ⟨v, hv, rfl⟩ := mem_irredFactor_iff.mp hw₁.1
    exact ⟨v, mem_cubeHalfspace_iff.mpr ⟨hv, hw₁.2⟩, mem_cubeHalfspace_iff.mpr ⟨hv, hw₂.2⟩⟩
  have hwalk : ∀ ⦃x y : CubicalComplex.activeCoords V⦄,
      NonTransverseRel V x y → irredComponentMk x = c → (x ∈ A₁ ↔ y ∈ A₁) := by
    intro x y hxy; induction hxy using Relation.EqvGen.rec with
    | rel x y hnt =>
      intro hxc; have hyc := (irredComponentMk_eq_iff.mpr (.rel x y hnt)).symm.trans hxc
      rcases hmem_A x hxc with hx | hx <;> rcases hmem_A y hyc with hy | hy
      · exact ⟨fun _ ↦ hy, fun _ ↦ hx⟩
      · exact absurd (htrans_A x hx y hy) hnt
      · exact absurd (htrans_A y hy x hx).symm hnt
      · exact ⟨fun h ↦ absurd h (Set.disjoint_left.mp hA_disj · hx),
          fun h ↦ absurd h (Set.disjoint_left.mp hA_disj · hy)⟩
    | refl _ => exact fun _ ↦ Iff.rfl
    | symm _ _ hxy ih => exact fun hyc ↦ (ih ((irredComponentMk_eq_iff.mpr hxy).trans hyc)).symm
    | trans _ _ _ hxy _ ih₁ ih₂ =>
      exact fun hxc ↦ (ih₁ hxc).trans (ih₂ ((irredComponentMk_eq_iff.mpr hxy).symm.trans hxc))
  exact Set.disjoint_left.mp hA_disj ((hwalk (irredComponentMk_eq_iff.mp
    ((hπ_mk p₀).trans (hπ_mk q₀).symm)) (hπ_mk p₀)).mp ⟨p₀, hp₀, rfl⟩) ⟨q₀, hq₀, rfl⟩

private lemma existsUnique_caprace_merge {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    (f : ∀ c : IrredComponent V, irredFactor V c) :
    ∃! v : V, ∀ (c : IrredComponent V) (k : componentCoords V c), v.1 k.1 = (f c).1 k := by
  classical
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let _ : Finite (IrredComponent V) := (finite_irredComponent_of_hasDimAtMost hdim).1
  choose u huV hu_eq using fun c : IrredComponent V ↦ mem_irredFactor_iff.mp (f c).2
  let σ : CubicalComplex.activeCoords V → Bool := fun h ↦ u (irredComponentMk h) h.1
  have hcons : IndexedWallspace.IsConsistentOrientation (cubeWallspace V) σ := by
    rw [Wallspace.IndexedWallspace.isConsistentOrientation_iff]; intro h₁ h₂
    by_cases heq : irredComponentMk h₁ = irredComponentMk h₂
    · let c := irredComponentMk h₁
      refine ⟨⟨u c, huV c⟩,
        mem_cubeWallspace_halfspace_iff.mpr (mem_cubeHalfspace_iff.mpr ⟨huV c, rfl⟩),
        mem_cubeWallspace_halfspace_iff.mpr (mem_cubeHalfspace_iff.mpr ⟨huV c, ?_⟩)⟩
      change u c h₂.1 = u (irredComponentMk h₂) h₂.1; rw [← heq]
    · obtain ⟨w, hw₁, hw₂⟩ := (areTransverseHyp_iff.mp
        (areTransverseHyp_of_ne_irredComponentMk heq)) (σ h₁) (σ h₂)
      exact ⟨⟨w, cubeHalfspace_subset V _ hw₁⟩,
        mem_cubeWallspace_halfspace_iff.mpr hw₁, mem_cubeWallspace_halfspace_iff.mpr hw₂⟩
  have hfin : (CubicalComplex.diffSet σ
      (IndexedWallspace.principalOrientation (cubeWallspace V) v₀)).Finite := by
    refine Set.Finite.of_finite_image ((Set.finite_iUnion fun c ↦
      CubicalComplex.IsMedianCubeSet.finite_diffSet (huV c) v₀.2).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨h, hh, rfl⟩
    rw [CubicalComplex.mem_diffSet_iff, cubeWallspace_principalOrientation_apply] at hh
    exact Set.mem_iUnion.mpr ⟨irredComponentMk h, hh⟩
  obtain ⟨v, hv_eq⟩ := exists_mem_V_of_consistent v₀ σ hcons hfin
  refine ⟨v, fun c k ↦ ?_, fun w hw ↦ subtype_ext_of_eq_active fun k hk ↦ ?_⟩
  · obtain ⟨h, hh1, hhc⟩ := mem_componentCoords_iff.mp k.2
    rw [← hh1, hv_eq h]; change u (irredComponentMk h) h.1 = (f c).1 k
    rw [hhc, ← congrFun (hu_eq c) k, hh1]
  · let h : CubicalComplex.activeCoords V := ⟨k, hk⟩
    have hk_mem : k ∈ componentCoords V (irredComponentMk h) := ⟨h, rfl, rfl⟩
    rw [hw (irredComponentMk h) ⟨k, hk_mem⟩, hv_eq h]
    change (f (irredComponentMk h)).1 ⟨k, hk_mem⟩ = u (irredComponentMk h) h.1
    rw [← congrFun (hu_eq (irredComponentMk h)) ⟨k, hk_mem⟩]

/-- **Caprace–Sageev Proposition 2.6** (vertex level, `LeConte.tex:307-309`). -/
noncomputable def caprace_sageev_vertexEquiv {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D) :
    V ≃ ∀ c : IrredComponent V, irredFactor V c where
  toFun v c := ⟨fun k ↦ v.1 k.1, mem_irredFactor_iff.mpr ⟨v.1, v.2, rfl⟩⟩
  invFun f := (existsUnique_caprace_merge hdim f).choose
  left_inv v := ((existsUnique_caprace_merge hdim
      (fun c ↦ ⟨fun k ↦ v.1 k.1, mem_irredFactor_iff.mpr ⟨v.1, v.2, rfl⟩⟩)).choose_spec.2
      v fun _ _ ↦ rfl).symm
  right_inv f := by ext c k; exact (existsUnique_caprace_merge hdim f).choose_spec.1 c k

@[simp, grind =] lemma caprace_sageev_vertexEquiv_apply {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    (v : V) (c : IrredComponent V) (k : componentCoords V c) :
    (caprace_sageev_vertexEquiv hdim v c).1 k = v.1 k.1 := by rfl

theorem caprace_sageev_vertexEquiv_median {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    (x y z : V) :
    let e := caprace_sageev_vertexEquiv hdim
    e ⟨Subcube.median x.1 y.1 z.1, CubicalComplex.IsMedianCubeSet.isMedianClosed x.2 y.2 z.2⟩ =
      fun c ↦ ⟨Subcube.median (e x c).1 (e y c).1 (e z c).1,
        (isMedianCubeSet_irredFactor c).isMedianClosed (e x c).2 (e y c).2 (e z c).2⟩ := by
  ext c k; rfl

theorem ncard_diffSet_caprace_sageev_vertexEquiv {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    (u v : V) :
    let _ : Finite (IrredComponent V) := (finite_irredComponent_of_hasDimAtMost hdim).1
    let _ : Fintype (IrredComponent V) := Fintype.ofFinite (IrredComponent V)
    (CubicalComplex.diffSet u.1 v.1).ncard =
      ∑ c : IrredComponent V,
        (CubicalComplex.diffSet (caprace_sageev_vertexEquiv hdim u c).1
          (caprace_sageev_vertexEquiv hdim v c).1).ncard := by
  classical
  let _ : Finite (IrredComponent V) := (finite_irredComponent_of_hasDimAtMost hdim).1
  let _ : Fintype (IrredComponent V) := Fintype.ofFinite (IrredComponent V)
  let S (c : IrredComponent V) : Set H := Subtype.val '' CubicalComplex.diffSet
    (caprace_sageev_vertexEquiv hdim u c).1 (caprace_sageev_vertexEquiv hdim v c).1
  have hS_disj : Pairwise fun c₁ c₂ ↦ Disjoint (S c₁) (S c₂) := fun c₁ c₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro _ ⟨k₁, _, rfl⟩ ⟨k₂, _, heq⟩
    exact Set.disjoint_left.mp (disjoint_componentCoords hne) k₁.2 (heq ▸ k₂.2)
  have heq : CubicalComplex.diffSet u.1 v.1 = ⋃ c : IrredComponent V, S c := by
    ext k; simp only [S, Set.mem_iUnion, Set.mem_image, CubicalComplex.mem_diffSet_iff,
      caprace_sageev_vertexEquiv_apply, Subtype.exists]
    exact ⟨fun hne ↦ let h : CubicalComplex.activeCoords V := ⟨k, u.1, u.2, v.1, v.2, hne⟩
        ⟨irredComponentMk h, k, ⟨h, rfl, rfl⟩, hne, rfl⟩, fun ⟨_, _, _, hne, rfl⟩ ↦ hne⟩
  rw [heq, Set.ncard_iUnion_of_finite (fun c ↦ ((isMedianCubeSet_irredFactor c).finite_diffSet
    (caprace_sageev_vertexEquiv hdim u c).2
    (caprace_sageev_vertexEquiv hdim v c).2).image Subtype.val) hS_disj, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun c _ ↦ Set.ncard_image_of_injective _ Subtype.val_injective

private noncomputable def capraceRollerFun {V : Set (H → Bool)} (v₀ : V)
    (F : ∀ c : IrredComponent V, componentCoords V c → Bool) (k : H) : Bool := by
  classical
  exact if hk : k ∈ CubicalComplex.activeCoords V then
    F (irredComponentMk ⟨k, hk⟩) ⟨k, ⟨⟨k, hk⟩, rfl, rfl⟩⟩ else v₀.1 k

private noncomputable def capraceRollerInv {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] {D : ℕ} (hV : Nonempty V) (hdim : HasDimAtMost V D)
    (g : ∀ c : IrredComponent V, Roller (irredFactor V c)) : Roller V := by
  classical
  let v₀ := hV.some
  have hψ_cont : Continuous (capraceRollerFun v₀) := continuous_pi fun k ↦ by
    dsimp only [capraceRollerFun]; split_ifs with hk
    exacts [(continuous_apply _).comp (continuous_apply (irredComponentMk ⟨k, hk⟩)),
      continuous_const]
  have hψ_maps : Set.MapsTo (capraceRollerFun v₀)
      (Set.pi Set.univ (fun c ↦ irredFactor V c)) V := fun F hF ↦ by
    let f : ∀ c : IrredComponent V, irredFactor V c := fun c ↦ ⟨F c, hF c trivial⟩
    let v := (caprace_sageev_vertexEquiv hdim).symm f
    have heq : capraceRollerFun v₀ F = v.1 := by
      ext k; dsimp only [capraceRollerFun]; split_ifs with hk
      · exact (congrFun (congrArg Subtype.val (congrFun
          ((caprace_sageev_vertexEquiv hdim).apply_symm_apply f)
          (irredComponentMk ⟨k, hk⟩))) ⟨k, ⟨⟨k, hk⟩, rfl, rfl⟩⟩).symm
      · exact eq_on_inactive_of_mem_closure hk (subset_closure v₀.2) (subset_closure v.2)
    exact heq ▸ v.2
  exact ⟨capraceRollerFun v₀ (fun c ↦ (g c).1), hψ_maps.closure hψ_cont (by
    rw [closure_pi_set]; exact fun c _ ↦ (g c).mem_closure')⟩

/-- **Caprace–Sageev Proposition 2.6** (Roller compactification level, `LeConte.tex:307-309`). -/
noncomputable def caprace_sageev_rollerEquiv {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D) :
    Roller V ≃ₜ ∀ c : IrredComponent V, Roller (irredFactor V c) where
  toFun u c := rollerRestrict V (componentCoords V c) u
  invFun := capraceRollerInv ‹Nonempty V› hdim
  left_inv u := by
    classical
    ext k
    change capraceRollerFun ‹Nonempty V›.some
      (fun c ↦ (rollerRestrict V (componentCoords V c) u).toFun) k = u.toFun k
    dsimp only [capraceRollerFun]; split_ifs with hk
    · rw [rollerRestrict_apply]
    · exact eq_on_inactive_of_mem_closure hk (subset_closure ‹Nonempty V›.some.2) u.mem_closure'
  right_inv g := by
    classical
    ext c k; rcases k with ⟨k_val, hk_mem⟩
    obtain ⟨h, hh1, hhc⟩ := mem_componentCoords_iff.mp hk_mem
    have hk : k_val ∈ CubicalComplex.activeCoords V := hh1 ▸ h.2
    have hceq : c = irredComponentMk ⟨k_val, hk⟩ :=
      hhc.symm.trans (congrArg irredComponentMk (Subtype.ext hh1))
    rw [rollerRestrict_apply]
    change capraceRollerFun ‹Nonempty V›.some (fun c ↦ (g c).toFun) k_val =
      (g c).toFun ⟨k_val, hk_mem⟩
    dsimp only [capraceRollerFun]; split_ifs
    clear hhc hh1 h; subst hceq; rfl
  continuous_toFun := continuous_pi fun c ↦ continuous_rollerRestrict V (componentCoords V c)
  continuous_invFun := by
    classical
    rw [isInducing_rollerToFun.continuous_iff]; refine continuous_pi fun k ↦ ?_
    change Continuous fun g : ∀ c : IrredComponent V, Roller (irredFactor V c) ↦
      capraceRollerFun ‹Nonempty V›.some (fun c ↦ (g c).toFun) k
    dsimp only [capraceRollerFun]; split_ifs with hk
    · exact (continuous_apply _).comp
        (isInducing_rollerToFun.continuous.comp (continuous_apply (irredComponentMk ⟨k, hk⟩)))
    · exact continuous_const

@[simp, grind =] theorem caprace_sageev_rollerEquiv_apply {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    (u : Roller V) (c : IrredComponent V) :
    caprace_sageev_rollerEquiv hdim u c = rollerRestrict V (componentCoords V c) u := by rfl

theorem caprace_sageev_rollerEquiv_median {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    (x y z : Roller V) :
    let _ := fun c ↦ isMedianCubeSet_irredFactor (V := V) c
    caprace_sageev_rollerEquiv hdim (MedianAlgebra.median x y z) =
      MedianAlgebra.median (caprace_sageev_rollerEquiv hdim x)
        (caprace_sageev_rollerEquiv hdim y) (caprace_sageev_rollerEquiv hdim z) := by
  let _ := fun c ↦ isMedianCubeSet_irredFactor (V := V) c
  ext c k; simp [pi_median_apply, roller_median_apply]

theorem rollerDist_caprace_sageev_rollerEquiv {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    (u v : Roller V) :
    let _ : Finite (IrredComponent V) := (finite_irredComponent_of_hasDimAtMost hdim).1
    let _ : Fintype (IrredComponent V) := Fintype.ofFinite (IrredComponent V)
    rollerDist u v = ∑ c : IrredComponent V,
      rollerDist (caprace_sageev_rollerEquiv hdim u c) (caprace_sageev_rollerEquiv hdim v c) := by
  classical
  let _ : Finite (IrredComponent V) := (finite_irredComponent_of_hasDimAtMost hdim).1
  let _ : Fintype (IrredComponent V) := Fintype.ofFinite (IrredComponent V)
  let f (c : IrredComponent V) :
      CubicalComplex.activeCoords (irredFactor V c) → CubicalComplex.activeCoords V :=
    fun h ↦ ⟨h.1.1, (activeCoords_restrictCubeSet V (componentCoords V c) h.1).mp h.2⟩
  have hf (c : IrredComponent V) : Function.Injective (f c) := fun _ _ hab ↦
    Subtype.ext (Subtype.ext (congrArg (fun x : CubicalComplex.activeCoords V ↦ x.1) hab))
  let T (c : IrredComponent V) : Set (CubicalComplex.activeCoords (irredFactor V c)) :=
    {h | rollerRestrict V (componentCoords V c) u h.1 ≠
      rollerRestrict V (componentCoords V c) v h.1}
  let S (c : IrredComponent V) : Set (CubicalComplex.activeCoords V) := f c '' T c
  have hS_disj : Pairwise fun c₁ c₂ ↦ Disjoint (S c₁) (S c₂) := fun c₁ c₂ hne ↦ by
    dsimp only; rw [Set.disjoint_left]; rintro _ ⟨h₁, _, rfl⟩ ⟨h₂, _, heq⟩
    exact Set.disjoint_left.mp (disjoint_componentCoords hne) h₁.1.2
      ((congrArg Subtype.val heq) ▸ h₂.1.2)
  have heq : {h : CubicalComplex.activeCoords V | u h.1 ≠ v h.1} = ⋃ c, S c := by
    ext h; simp only [S, T, f, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq,
      rollerRestrict_apply]
    exact ⟨fun hne ↦ let c := irredComponentMk h
        have hk : h.1 ∈ componentCoords V c := ⟨h, rfl, rfl⟩
        ⟨c, ⟨⟨h.1, hk⟩, (activeCoords_restrictCubeSet V (componentCoords V c) ⟨h.1, hk⟩).mpr h.2⟩,
          hne, rfl⟩,
      fun ⟨_, _, hne, heq⟩ ↦ (congrArg Subtype.val heq) ▸ hne⟩
  simp only [caprace_sageev_rollerEquiv_apply]
  rw [rollerDist_def, heq, Set.encard_iUnion_of_finite hS_disj, finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [rollerDist_def, (hf c).encard_image]

/-! ### Equivariance and signed-permutation classification -/

section EquivarianceAndSignedPerm

private lemma continuous_pi_xor {α β : Type*} (e : β → α) (s : β → Bool) :
    Continuous (fun (w : α → Bool) (b : β) ↦ xor (w (e b)) (s b)) :=
  continuous_pi fun b ↦
    (continuous_of_discreteTopology (α := Bool) (f := fun t ↦ xor t (s b))).comp
      (continuous_apply (e b))

private lemma choose_active_eq {V : Set (H → Bool)} {c : IrredComponent V}
    {h : CubicalComplex.activeCoords V} (hk : h.1 ∈ componentCoords V c) :
    (mem_componentCoords_iff.mp hk).choose = h :=
  Subtype.ext (mem_componentCoords_iff.mp hk).choose_spec.1

section EquivAction

variable {Γ : Type*} [Group Γ] {V : Set (H → Bool)} [CubicalComplex.IsMedianCubeSet V]
  [MulAction Γ V] (hact : IsHammingAction Γ V)

include hact

private noncomputable def activeSMul (g : Γ) (h : CubicalComplex.activeCoords V) :
    CubicalComplex.activeCoords V := (halfspaceSMul hact g (h, false)).1

private lemma activeSMul_fst (g : Γ) (p : HalfspaceIdx V) :
    (halfspaceSMul hact g p).1 = activeSMul hact g p.1 := by
  rcases p with ⟨h, _ | _⟩
  · rfl
  · have hfl := halfspaceSMul_flip hact g (h, false)
    rw [show halfspaceFlip (h, false) = (h, true) from
      Prod.ext (halfspaceFlip_fst _) (halfspaceFlip_snd _)] at hfl
    rw [hfl, halfspaceFlip_fst]; rfl

private lemma activeSMul_one (h : CubicalComplex.activeCoords V) :
    activeSMul hact (1 : Γ) h = h := by simp [activeSMul, halfspaceSMul_one]

private lemma activeSMul_mul (g₁ g₂ : Γ) (h : CubicalComplex.activeCoords V) :
    activeSMul hact (g₁ * g₂) h = activeSMul hact g₁ (activeSMul hact g₂ h) := by
  have hm := congrArg Prod.fst (halfspaceSMul_mul hact g₁ g₂ (h, false))
  rwa [activeSMul_fst, activeSMul_fst] at hm

private lemma areTransverse_halfspaceSMul (g : Γ) {p q : HalfspaceIdx V} :
    AreTransverse V (halfspaceSMul hact g p) (halfspaceSMul hact g q) ↔ AreTransverse V p q := by
  have hint (a b : HalfspaceIdx V) : (rollerHalfspace V (halfspaceSMul hact g a) ∩
      rollerHalfspace V (halfspaceSMul hact g b)).Nonempty ↔
      (rollerHalfspace V a ∩ rollerHalfspace V b).Nonempty := by
    rw [← smul_rollerHalfspace hact g a, ← smul_rollerHalfspace hact g b]
    refine ⟨?_, fun ⟨u, ha, hb⟩ ↦ ⟨rollerSMul hact g u, ⟨u, ha, rfl⟩, ⟨u, hb, rfl⟩⟩⟩
    rintro ⟨w, ⟨u, hu, hwu⟩, ⟨v, hv, hwv⟩⟩
    have h1 := congrArg (rollerSMul hact g⁻¹) (hwu.trans hwv.symm)
    rw [← rollerSMul_mul, ← rollerSMul_mul, inv_mul_cancel, rollerSMul_one, rollerSMul_one] at h1
    exact ⟨u, hu, h1 ▸ hv⟩
  simp only [areTransverse_iff_roller, ← halfspaceSMul_flip, hint]

private lemma areTransverseHyp_activeSMul (g : Γ) {h₁ h₂ : CubicalComplex.activeCoords V} :
    AreTransverseHyp V (activeSMul hact g h₁) (activeSMul hact g h₂) ↔
      AreTransverseHyp V h₁ h₂ := by
  simp only [areTransverseHyp_iff_areTransverse]
  have hhalf (h) : (activeSMul hact g h, false) = halfspaceSMul hact g (h, false) ∨
      (activeSMul hact g h, false) = halfspaceFlip (halfspaceSMul hact g (h, false)) := by
    cases hb : (halfspaceSMul hact g (h, false)).2
    · exact Or.inl (Prod.ext rfl hb.symm)
    · exact Or.inr (Prod.ext (by simp [activeSMul, halfspaceFlip_fst])
        (by simp [halfspaceFlip_snd, hb]))
  rcases hhalf h₁ with e₁ | e₁ <;> rcases hhalf h₂ with e₂ | e₂ <;> rw [e₁, e₂]
  · exact areTransverse_halfspaceSMul hact g
  · exact ⟨fun h ↦ (areTransverse_halfspaceSMul hact g).mp (by
      simpa [halfspaceFlip_flip] using h.flip_right),
      fun h ↦ ((areTransverse_halfspaceSMul hact g).mpr h).flip_right⟩
  · exact ⟨fun h ↦ (areTransverse_halfspaceSMul hact g).mp (by
      simpa [halfspaceFlip_flip] using h.flip_left),
      fun h ↦ ((areTransverse_halfspaceSMul hact g).mpr h).flip_left⟩
  · exact ⟨fun h ↦ (areTransverse_halfspaceSMul hact g).mp (by
      simpa [halfspaceFlip_flip] using h.flip_left.flip_right),
      fun h ↦ ((areTransverse_halfspaceSMul hact g).mpr h).flip_left.flip_right⟩

private lemma nonTransverseRel_activeSMul (g : Γ) {h₁ h₂ : CubicalComplex.activeCoords V}
    (h : NonTransverseRel V h₁ h₂) :
    NonTransverseRel V (activeSMul hact g h₁) (activeSMul hact g h₂) := by
  induction h using Relation.EqvGen.rec with
  | rel _ _ hab =>
    exact Relation.EqvGen.rel _ _ fun htr ↦ hab ((areTransverseHyp_activeSMul hact g).mp htr)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Action of `Γ` on `IrredComponent V` induced by a Hamming action (`LeConte.tex:307-309`). -/
noncomputable def irredComponentSMul (g : Γ) (c : IrredComponent V) : IrredComponent V :=
  Quotient.liftOn c (fun h ↦ irredComponentMk (activeSMul hact g h))
    fun _ _ hab ↦ irredComponentMk_eq_iff.mpr (nonTransverseRel_activeSMul hact g hab)

private lemma irredComponentSMul_mk_active (g : Γ) (h : CubicalComplex.activeCoords V) :
    irredComponentSMul hact g (irredComponentMk h) =
      irredComponentMk (activeSMul hact g h) := by rfl

@[simp, grind =] theorem irredComponentSMul_mk (g : Γ) (h : CubicalComplex.activeCoords V) :
    irredComponentSMul hact g (irredComponentMk h) =
      irredComponentMk (halfspaceSMul hact g (h, false)).1 := by rfl

theorem irredComponentSMul_one (c : IrredComponent V) : irredComponentSMul hact (1 : Γ) c = c := by
  obtain ⟨h, rfl⟩ := irredComponentMk_surjective V c
  rw [irredComponentSMul_mk_active, activeSMul_one]

theorem irredComponentSMul_mul (g₁ g₂ : Γ) (c : IrredComponent V) :
    irredComponentSMul hact (g₁ * g₂) c =
      irredComponentSMul hact g₁ (irredComponentSMul hact g₂ c) := by
  obtain ⟨h, rfl⟩ := irredComponentMk_surjective V c
  rw [irredComponentSMul_mk_active, activeSMul_mul, ← irredComponentSMul_mk_active,
    ← irredComponentSMul_mk_active]

/-- Canonical `MulAction Γ (IrredComponent V)` induced by a Hamming action on `V`. -/
@[instance_reducible]
noncomputable def irredComponentMulAction : MulAction Γ (IrredComponent V) where
  smul := irredComponentSMul hact
  one_smul := irredComponentSMul_one hact
  mul_smul := irredComponentSMul_mul hact

@[simp, grind =] theorem irredComponentMulAction_smul (g : Γ) (c : IrredComponent V) :
    (let _ := irredComponentMulAction hact; g • c) = irredComponentSMul hact g c := by rfl

/-- Permutation of `IrredComponent V` determined by `g : Γ`. -/
noncomputable def irredComponentPerm (g : Γ) : Equiv.Perm (IrredComponent V) :=
  let _ := irredComponentMulAction hact; MulAction.toPerm g

private lemma rollerSMul_activeSMul_xor (g : Γ) (u : Roller V)
    (h : CubicalComplex.activeCoords V) :
    rollerSMul hact g u (activeSMul hact g h).1 =
      xor (u h.1) (halfspaceSMul hact g (h, false)).2 := by
  have heq := mem_rollerHalfspace_rollerSMul_iff hact g (h, false) u
  simp only [mem_rollerHalfspace_iff] at heq
  change (rollerSMul hact g u (halfspaceSMul hact g (h, false)).1.1 =
      (halfspaceSMul hact g (h, false)).2 ↔ u h.1 = false) at heq
  cases hu : u h.1 <;> cases hs : (halfspaceSMul hact g (h, false)).2 <;>
    simp [activeSMul, hu, hs] at heq ⊢ <;> cases hval : rollerSMul hact g u
      (halfspaceSMul hact g (h, false)).1.1 <;> simp_all

private lemma mem_componentCoords_activeSMul (g : Γ) {c : IrredComponent V}
    {h : CubicalComplex.activeCoords V} (hc : irredComponentMk h = c) :
    (activeSMul hact g h).1 ∈ componentCoords V (irredComponentSMul hact g c) :=
  ⟨activeSMul hact g h, rfl, by rw [← irredComponentSMul_mk_active, hc]⟩

private noncomputable def compCoordEquiv (g : Γ) (c : IrredComponent V) :
    componentCoords V c ≃ componentCoords V (irredComponentSMul hact g c) where
  toFun k := ⟨(activeSMul hact g (mem_componentCoords_iff.mp k.2).choose).1,
    mem_componentCoords_activeSMul hact g (mem_componentCoords_iff.mp k.2).choose_spec.2⟩
  invFun k' := ⟨(activeSMul hact g⁻¹ (mem_componentCoords_iff.mp k'.2).choose).1,
    ⟨activeSMul hact g⁻¹ (mem_componentCoords_iff.mp k'.2).choose, rfl, by
      rw [← irredComponentSMul_mk_active, (mem_componentCoords_iff.mp k'.2).choose_spec.2,
        ← irredComponentSMul_mul, inv_mul_cancel, irredComponentSMul_one]⟩⟩
  left_inv k := by
    ext; dsimp only
    rw [choose_active_eq (mem_componentCoords_activeSMul hact g
        (mem_componentCoords_iff.mp k.2).choose_spec.2), ← activeSMul_mul, inv_mul_cancel,
      activeSMul_one, (mem_componentCoords_iff.mp k.2).choose_spec.1]
  right_inv k' := by
    ext; dsimp only
    rw [choose_active_eq ⟨activeSMul hact g⁻¹ (mem_componentCoords_iff.mp k'.2).choose, rfl, by
        rw [← irredComponentSMul_mk_active, (mem_componentCoords_iff.mp k'.2).choose_spec.2,
          ← irredComponentSMul_mul, inv_mul_cancel, irredComponentSMul_one]⟩,
      ← activeSMul_mul, mul_inv_cancel, activeSMul_one,
      (mem_componentCoords_iff.mp k'.2).choose_spec.1]

private noncomputable def compSign (g : Γ) (c : IrredComponent V) (k : componentCoords V c) :
    Bool := (halfspaceSMul hact g ((mem_componentCoords_iff.mp k.2).choose, false)).2

private lemma compCoord_smul_eq (g : Γ) (c : IrredComponent V) (u : Roller V)
    (k' : componentCoords V (irredComponentSMul hact g c)) :
    rollerSMul hact g u k'.1 =
      xor (u ((compCoordEquiv hact g c).symm k').1)
        (compSign hact g c ((compCoordEquiv hact g c).symm k')) := by
  let k := (compCoordEquiv hact g c).symm k'
  let h := (mem_componentCoords_iff.mp k.2).choose
  have hact_k : (activeSMul hact g h).1 = k'.1 :=
    congrArg Subtype.val ((compCoordEquiv hact g c).apply_symm_apply k')
  rw [← hact_k, rollerSMul_activeSMul_xor hact g u h,
    (mem_componentCoords_iff.mp k.2).choose_spec.1]; rfl

private noncomputable def compMap (g : Γ) (c : IrredComponent V)
    (w : componentCoords V c → Bool) (k' : componentCoords V (irredComponentSMul hact g c)) :
    Bool := xor (w ((compCoordEquiv hact g c).symm k'))
  (compSign hact g c ((compCoordEquiv hact g c).symm k'))

private noncomputable def compInvMap (g : Γ) (c : IrredComponent V)
    (w' : componentCoords V (irredComponentSMul hact g c) → Bool) (k : componentCoords V c) :
    Bool := xor (w' (compCoordEquiv hact g c k)) (compSign hact g c k)

private lemma compMap_maps (g : Γ) (c : IrredComponent V) :
    Set.MapsTo (compMap hact g c) (irredFactor V c)
      (irredFactor V (irredComponentSMul hact g c)) := by
  rintro _ hx; obtain ⟨v, hv, rfl⟩ := mem_irredFactor_iff.mp hx
  refine mem_irredFactor_iff.mpr ⟨(g • (⟨v, hv⟩ : V)).1, (g • (⟨v, hv⟩ : V)).2, ?_⟩
  ext k'; simpa [compMap, rollerSMul_rollerIncl, rollerIncl_apply] using
    compCoord_smul_eq hact g c (rollerIncl ⟨v, hv⟩) k'

private lemma compInvMap_maps (g : Γ) (c : IrredComponent V) :
    Set.MapsTo (compInvMap hact g c) (irredFactor V (irredComponentSMul hact g c))
      (irredFactor V c) := by
  rintro _ hx; obtain ⟨v', hv', rfl⟩ := mem_irredFactor_iff.mp hx
  refine mem_irredFactor_iff.mpr ⟨(g⁻¹ • (⟨v', hv'⟩ : V)).1, (g⁻¹ • (⟨v', hv'⟩ : V)).2, ?_⟩
  ext k; have h := compCoord_smul_eq hact g c (rollerIncl (g⁻¹ • (⟨v', hv'⟩ : V)))
    (compCoordEquiv hact g c k)
  simp only [rollerSMul_rollerIncl, rollerIncl_apply, smul_inv_smul, Equiv.symm_apply_apply] at h
  dsimp only [compInvMap]; rw [h]; simp

/-- Induced bijection `irredFactor V c ≃ irredFactor V (g • c)`. -/
noncomputable def irredFactorEquivOfSMul (g : Γ) (c : IrredComponent V) :
    irredFactor V c ≃ irredFactor V (irredComponentSMul hact g c) where
  toFun w := ⟨compMap hact g c w.1, compMap_maps hact g c w.2⟩
  invFun w' := ⟨compInvMap hact g c w'.1, compInvMap_maps hact g c w'.2⟩
  left_inv w := by ext k; dsimp only [compMap, compInvMap]; simp
  right_inv w' := by ext k'; dsimp only [compMap, compInvMap]; simp

/-- Induced homeomorphism `Roller (irredFactor V c) ≃ₜ Roller (irredFactor V (g • c))`. -/
noncomputable def rollerIrredFactorEquivOfSMul (g : Γ) (c : IrredComponent V) :
    Roller (irredFactor V c) ≃ₜ Roller (irredFactor V (irredComponentSMul hact g c)) where
  toFun r :=
    ⟨compMap hact g c r, (compMap_maps hact g c).closure (continuous_pi_xor _ _) r.mem_closure'⟩
  invFun r' := ⟨compInvMap hact g c r',
    (compInvMap_maps hact g c).closure (continuous_pi_xor _ _) r'.mem_closure'⟩
  left_inv r := by ext k; dsimp only [compMap, compInvMap]; simp
  right_inv r' := by ext k'; dsimp only [compMap, compInvMap]; simp
  continuous_toFun := isInducing_rollerToFun.continuous_iff.mpr
    ((continuous_pi_xor _ _).comp isInducing_rollerToFun.continuous)
  continuous_invFun := isInducing_rollerToFun.continuous_iff.mpr
    ((continuous_pi_xor _ _).comp isInducing_rollerToFun.continuous)

end EquivAction

/-- Equivariance of `caprace_sageev_vertexEquiv` (`LeConte.tex:307-309`). -/
theorem caprace_sageev_equivariant {Γ : Type*} [Group Γ] {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    [MulAction Γ V] (hact : IsHammingAction Γ V) (g : Γ) (v : V) (c : IrredComponent V) :
    caprace_sageev_vertexEquiv hdim (g • v) (irredComponentSMul hact g c) =
      irredFactorEquivOfSMul hact g c (caprace_sageev_vertexEquiv hdim v c) := by
  ext k'; simpa [irredFactorEquivOfSMul, compMap, rollerSMul_rollerIncl, rollerIncl_apply] using
    compCoord_smul_eq hact g c (rollerIncl v) k'

/-- Equivariance of `caprace_sageev_rollerEquiv` (`LeConte.tex:307-309`). -/
theorem caprace_sageev_roller_equivariant {Γ : Type*} [Group Γ] {V : Set (H → Bool)}
    [CubicalComplex.IsMedianCubeSet V] [Nonempty V] {D : ℕ} (hdim : HasDimAtMost V D)
    [MulAction Γ V] (hact : IsHammingAction Γ V) (g : Γ) (u : Roller V)
    (c : IrredComponent V) :
    caprace_sageev_rollerEquiv hdim (rollerSMul hact g u) (irredComponentSMul hact g c) =
      rollerIrredFactorEquivOfSMul hact g c (caprace_sageev_rollerEquiv hdim u c) := by
  ext k'; simp only [caprace_sageev_rollerEquiv_apply]
  change (rollerRestrict V _ (rollerSMul hact g u)) k' =
    compMap hact g c (rollerRestrict V (componentCoords V c) u) k'
  dsimp only [compMap]; rw [rollerRestrict_apply, rollerRestrict_apply]
  exact compCoord_smul_eq hact g c u k'

/-- Signed-permutation rigidity on `{0, 1}^{D'}` (`LeConte.tex:415`). -/
theorem existsUnique_signedPerm_finBool {D' : ℕ} (f : (Fin D' → Bool) ≃ (Fin D' → Bool))
    (hf : ∀ u v : Fin D' → Bool,
      (CubicalComplex.diffSet (f u) (f v)).ncard = (CubicalComplex.diffSet u v).ncard) :
    ∃! fp : (Fin D' → Bool) × Equiv.Perm (Fin D'),
      ∀ (v : Fin D' → Bool) (i : Fin D'), f v i = xor (v (fp.2.symm i)) (fp.1 i) := by
  let V : Set (Fin D' → Bool) := Set.univ
  have _ : CubicalComplex.IsMedianCubeSet V :=
    { isMedianClosed := Subcube.isMedianClosed_univ
      finite_diffSet := fun _ _ _ _ ↦ Set.toFinite _
      exists_flip_mem := fun u v _ _ hne ↦ let ⟨i, hi⟩ := Function.ne_iff.mp hne; ⟨i, hi, trivial⟩ }
  let eV := (Equiv.Set.univ (Fin D' → Bool)).symm
  obtain ⟨σ, ε, hspec⟩ := exists_signedPerm_of_hammingIso
    (eV.symm.trans (f.trans eV)) (fun u v ↦ hf u.1 v.1)
  let eAct : CubicalComplex.activeCoords V ≃ Fin D' :=
    ⟨Subtype.val, fun i ↦ ⟨i, ⟨fun _ ↦ false, trivial, fun _ ↦ true, trivial, by simp⟩⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ rfl⟩
  let perm : Equiv.Perm (Fin D') := eAct.symm.trans (σ.trans eAct)
  let flip : Fin D' → Bool := fun j ↦ ε (eAct.symm (perm.symm j))
  have hspec' (v : Fin D' → Bool) (j : Fin D') : f v j = xor (v (perm.symm j)) (flip j) := by
    have h := hspec v trivial (eAct.symm (perm.symm j))
    have hσ_eq : (σ (eAct.symm (perm.symm j))).1 = j := perm.apply_symm_apply j
    change (f v) (σ (eAct.symm (perm.symm j))).1 = _ at h; rwa [hσ_eq] at h
  refine ⟨(flip, perm), hspec', fun ⟨flip', perm'⟩ hfp ↦ ?_⟩
  have hflip : flip' = flip := by
    ext j; have h1 := hfp (fun _ ↦ false) j; have h2 := hspec' (fun _ ↦ false) j
    simp only [Bool.false_xor] at h1 h2; exact h1.symm.trans h2
  have hperm : perm' = perm := Equiv.ext fun i ↦ by
    by_contra hne
    let v := CubicalComplex.flipCoord (fun _ : Fin D' ↦ false) i
    have hv_ne : v (perm.symm (perm' i)) = false :=
      CubicalComplex.flipCoord_ne _ fun heq ↦ hne ((Equiv.symm_apply_eq perm).mp heq)
    have h1' : f v (perm' i) = !(flip' (perm' i)) := by
      simpa [v, CubicalComplex.flipCoord_self] using hfp v (perm' i)
    have h_zero := hfp (fun _ ↦ false) (perm' i); simp only [Bool.false_xor] at h_zero
    have hne_val : f v (perm' i) ≠ f (fun _ ↦ false) (perm' i) := by
      rw [h1', ← h_zero]; cases flip' (perm' i) <;> simp
    have h2' := hspec' v (perm' i); rw [hv_ne, Bool.false_xor, ← hflip, ← h_zero] at h2'
    exact hne_val h2'
  exact Prod.ext hflip hperm

private def signedPermEquiv {D' : ℕ} (fp : (Fin D' → Bool) × Equiv.Perm (Fin D')) :
    (Fin D' → Bool) ≃ (Fin D' → Bool) where
  toFun v i := xor (v (fp.2.symm i)) (fp.1 i)
  invFun w j := xor (w (fp.2 j)) (fp.1 (fp.2 j))
  left_inv v := by ext j; simp
  right_inv w := by ext i; simp

private lemma signedPermFun_ncard {D' : ℕ} (fp : (Fin D' → Bool) × Equiv.Perm (Fin D'))
    (u v : Fin D' → Bool) :
    (CubicalComplex.diffSet (signedPermEquiv fp u) (signedPermEquiv fp v)).ncard =
      (CubicalComplex.diffSet u v).ncard := by
  have himg : fp.2 '' CubicalComplex.diffSet u v =
      CubicalComplex.diffSet (signedPermEquiv fp u) (signedPermEquiv fp v) := by
    ext i
    simp only [signedPermEquiv, Equiv.coe_fn_mk, Set.mem_image, CubicalComplex.mem_diffSet_iff]
    refine ⟨?_, fun hne ↦ ⟨fp.2.symm i, fun heq ↦ hne (by rw [heq]), fp.2.apply_symm_apply i⟩⟩
    rintro ⟨j, hj, rfl⟩; simp only [Equiv.symm_apply_apply]
    intro h; exact hj (by cases u j <;> cases v j <;> cases fp.1 (fp.2 j) <;> simp_all)
  rw [← himg, Set.ncard_image_of_injective _ fp.2.injective]

/-- Equivalence between Hamming isometries of `Fin D' → Bool` and `(Fin D' → Bool) ×
Equiv.Perm (Fin D')` (`LeConte.tex:415`). -/
noncomputable def signedPermHammingIsoEquiv (D' : ℕ) :
    {f : (Fin D' → Bool) ≃ (Fin D' → Bool) //
      ∀ u v : Fin D' → Bool,
        (CubicalComplex.diffSet (f u) (f v)).ncard = (CubicalComplex.diffSet u v).ncard} ≃
      (Fin D' → Bool) × Equiv.Perm (Fin D') where
  toFun f := (existsUnique_signedPerm_finBool f.1 f.2).choose
  invFun fp := ⟨signedPermEquiv fp, signedPermFun_ncard fp⟩
  left_inv f := by ext v i; exact ((existsUnique_signedPerm_finBool f.1 f.2).choose_spec.1 v i).symm
  right_inv fp :=
    ((existsUnique_signedPerm_finBool (signedPermEquiv fp) (signedPermFun_ncard fp)).choose_spec.2
      fp (fun _ _ ↦ rfl)).symm

end EquivarianceAndSignedPerm

end CapraceSageevDecomposition

end Papers.arxiv_2403_16360
