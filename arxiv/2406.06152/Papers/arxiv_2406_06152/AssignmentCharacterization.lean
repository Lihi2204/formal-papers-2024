module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Lydia Mirabel
   Mendoza-Cadena, "On the Complexity of Inverse Bivariate Multi-unit Assignment Valuation
   Problems", arXiv:2406.06152, https://arxiv.org/abs/2406.06152. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06152.AssignmentConcave

/-!
# Characterization of Bivariate Multi-Unit Assignment Valuations

Formalizes **Proposition 2.3** (`prop:characterization_assig_val`, cited from Otsuka–Shioura
Corollary 3.5) and the type-index uniqueness theorem for $M^\natural$-concave functions on $T_\Phi$:

- **Maximizer-set anchor formulas**: `lowerTriAnchors_maximizerFinset_eq`,
  `upperTriAnchors_maximizerFinset_eq`, `setTypeIndex_eq_zero_of_notMem_activeSlopes`.
- **Uniqueness from type indices**: `eq_on_triangleGrid_of_setTypeIndex_eq`.
- **Proposition 2.3**: `isAssignmentValuation_iff_twoDimMaximizers`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2406_06152

/-! ### Part 4: Proposition 2.3 (Characterization of Assignment Valuations) -/

private lemma isMNaturalConvexSet2D_coe_maximizerFinset {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (q : ℝ × ℝ) :
    IsMNaturalConvexSet2D ((maximizerFinset Φ f q : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) :=
  (coe_maximizerFinset Φ f q).symm ▸ hf.isMNaturalConvexSet2D_maximizerSet q

/-- Lower-triangle anchors of $D_f(q)$ are the grid points in $T_{\Phi-1}$ with lower-triangle
slope equal to $q$. -/
lemma lowerTriAnchors_maximizerFinset_eq {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (q : ℝ × ℝ) :
    lowerTriAnchors (maximizerFinset Φ f q) =
      (triangleGrid (Φ - 1)).filter fun x ↦ lowerTriSlope f x.1 x.2 = q := by
  classical
  ext ⟨a, b⟩
  simp only [mem_lowerTriAnchors_iff, Finset.mem_filter, mem_triangleGrid_iff]
  refine ⟨fun hsub ↦ ?_, fun ⟨⟨ha, hb, hab⟩, hq⟩ ↦
    (lowerTri_subset_maximizerFinset_iff hf ha hb hab q).mpr hq.symm⟩
  have hg := hsub.trans (maximizerFinset_subset_triangleGrid _ _ _)
  rw [lowerTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff, mem_triangleGrid_iff] at hg
  exact ⟨⟨by omega, by omega, by omega⟩,
    ((lowerTri_subset_maximizerFinset_iff hf (by omega) (by omega) (by omega) q).mp hsub).symm⟩

/-- Upper-triangle anchors of $D_f(q)$ are the grid points in $T_{\Phi-2}$ with upper-triangle
slope equal to $q$. -/
lemma upperTriAnchors_maximizerFinset_eq {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (q : ℝ × ℝ) :
    upperTriAnchors (maximizerFinset Φ f q) =
      (triangleGrid (Φ - 2)).filter fun x ↦ upperTriSlope f x.1 x.2 = q := by
  classical
  ext ⟨a, b⟩
  simp only [mem_upperTriAnchors_iff, Finset.mem_filter, mem_triangleGrid_iff]
  refine ⟨fun hsub ↦ ?_, fun ⟨⟨ha, hb, hab⟩, hq⟩ ↦
    (upperTri_subset_maximizerFinset_iff hf ha hb hab q).mpr hq.symm⟩
  have hg := hsub.trans (maximizerFinset_subset_triangleGrid _ _ _)
  rw [upperTri_subset_iff, mem_triangleGrid_iff, mem_triangleGrid_iff, mem_triangleGrid_iff] at hg
  exact ⟨⟨by omega, by omega, by omega⟩,
    ((upperTri_subset_maximizerFinset_iff hf (by omega) (by omega) (by omega) q).mp hsub).symm⟩

private lemma setTypeIndex_eq_zero_of_not_isTwoDimensional {Φ : ℤ} (hΦ : 0 ≤ Φ)
    {f : ℤ × ℤ → ℝ} (hf : IsMNaturalConcave Φ f) {q : ℝ × ℝ}
    (hnot : ¬ IsTwoDimensional (maximizerFinset Φ f q)) :
    setTypeIndex (maximizerFinset Φ f q) = 0 := by
  rw [← card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex
    (maximizerFinset_nonempty hΦ f q) (isMNaturalConvexSet2D_coe_maximizerFinset hf q)]
  have hL : lowerTriAnchors (maximizerFinset Φ f q) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hab ↦
      hnot (by rw [isTwoDimensional_def]; exact ⟨a, b, Or.inl (mem_lowerTriAnchors_iff.mp hab)⟩)
  have hU : upperTriAnchors (maximizerFinset Φ f q) = ∅ :=
    Finset.eq_empty_iff_forall_notMem.mpr fun ⟨a, b⟩ hab ↦
      hnot (by rw [isTwoDimensional_def]; exact ⟨a, b, Or.inr (mem_upperTriAnchors_iff.mp hab)⟩)
  simp [hL, hU]

/-- Any slope outside `activeSlopes Φ f` has zero maximizer type index. -/
lemma setTypeIndex_eq_zero_of_notMem_activeSlopes {Φ : ℤ} (hΦ : 0 ≤ Φ)
    {f : ℤ × ℤ → ℝ} (hf : IsMNaturalConcave Φ f) {q : ℝ × ℝ}
    (hq : q ∉ activeSlopes Φ f) :
    setTypeIndex (maximizerFinset Φ f q) = 0 :=
  setTypeIndex_eq_zero_of_not_isTwoDimensional hΦ hf fun h2d ↦
    hq (mem_activeSlopes_of_isTwoDimensional_maximizerFinset hf h2d)

private lemma sum_fiber_card_eq_filter_card {α β : Type*} [DecidableEq β]
    (S : Finset α) (T : Finset β) (g : α → β) (P : β → Prop) [DecidablePred P]
    (hmaps : ∀ x ∈ S, P (g x) → g x ∈ T) :
    (∑ q ∈ T.filter P, ((S.filter fun x ↦ g x = q).card : ℤ)) =
      ((S.filter fun x ↦ P (g x)).card : ℤ) := by
  classical
  have hmaps' : ∀ x ∈ S.filter (fun x ↦ P (g x)), g x ∈ T.filter P := fun x hx ↦
    Finset.mem_filter.mpr ⟨hmaps x (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2,
      (Finset.mem_filter.mp hx).2⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps' (fun _ ↦ (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  congr 2; ext x; simp only [Finset.mem_filter]
  exact ⟨fun ⟨hx, heq⟩ ↦ ⟨⟨hx, heq.symm ▸ (Finset.mem_filter.mp hq).2⟩, heq⟩,
    fun ⟨⟨hx, _⟩, heq⟩ ↦ ⟨hx, heq⟩⟩

private lemma sum_setTypeIndex_filter_eq_tri_diff {Φ : ℤ} (hΦ : 0 ≤ Φ) {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (P : ℝ × ℝ → Prop) [DecidablePred P] :
    (∑ q ∈ (activeSlopes Φ f).filter P, setTypeIndex (maximizerFinset Φ f q)) =
      (((triangleGrid (Φ - 1)).filter fun x ↦ P (lowerTriSlope f x.1 x.2)).card : ℤ) -
      (((triangleGrid (Φ - 2)).filter fun x ↦ P (upperTriSlope f x.1 x.2)).card : ℤ) := by
  classical
  have hterm : ∀ q ∈ (activeSlopes Φ f).filter P,
      setTypeIndex (maximizerFinset Φ f q) =
        (((triangleGrid (Φ - 1)).filter fun x ↦ lowerTriSlope f x.1 x.2 = q).card : ℤ) -
        (((triangleGrid (Φ - 2)).filter fun x ↦ upperTriSlope f x.1 x.2 = q).card : ℤ) :=
    fun q _ ↦ by
      rw [← card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex
        (maximizerFinset_nonempty hΦ f q) (isMNaturalConvexSet2D_coe_maximizerFinset hf q),
        lowerTriAnchors_maximizerFinset_eq hf q, upperTriAnchors_maximizerFinset_eq hf q]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
  congr 1
  · exact sum_fiber_card_eq_filter_card (triangleGrid (Φ - 1)) (activeSlopes Φ f)
      (fun x : ℤ × ℤ ↦ lowerTriSlope f x.1 x.2) P fun ⟨a, b⟩ hx _ ↦ by
      rw [mem_triangleGrid_iff] at hx
      exact mem_activeSlopes_of_isTwoDimensional_maximizerFinset hf
        (by rw [isTwoDimensional_def]
            exact ⟨a, b, Or.inl ((lowerTri_subset_maximizerFinset_iff hf hx.1 hx.2.1 hx.2.2 _).mpr
              rfl)⟩)
  · exact sum_fiber_card_eq_filter_card (triangleGrid (Φ - 2)) (activeSlopes Φ f)
      (fun x : ℤ × ℤ ↦ upperTriSlope f x.1 x.2) P fun ⟨a, b⟩ hx _ ↦ by
      rw [mem_triangleGrid_iff] at hx
      exact mem_activeSlopes_of_isTwoDimensional_maximizerFinset hf
        (by rw [isTwoDimensional_def]
            exact ⟨a, b, Or.inr ((upperTri_subset_maximizerFinset_iff hf hx.1 hx.2.1 hx.2.2 _).mpr
              rfl)⟩)

private lemma sum_setTypeIndex_activeSlopes_eq {Φ : ℤ} (hΦ : 0 ≤ Φ) {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) :
    (∑ q ∈ activeSlopes Φ f, setTypeIndex (maximizerFinset Φ f q)) = Φ := by
  have h1 := sum_setTypeIndex_filter_eq_tri_diff hΦ hf (fun _ ↦ True)
  simp only [Finset.filter_true] at h1
  have hL : lowerTriAnchors (triangleGrid Φ) = triangleGrid (Φ - 1) := by
    ext ⟨a, b⟩; simp only [mem_lowerTriAnchors_iff, lowerTri_subset_iff, mem_triangleGrid_iff]
    omega
  have hU : upperTriAnchors (triangleGrid Φ) = triangleGrid (Φ - 2) := by
    ext ⟨a, b⟩; simp only [mem_upperTriAnchors_iff, upperTri_subset_iff, mem_triangleGrid_iff]
    omega
  have hmT : IsMNaturalConvexSet2D ((triangleGrid Φ : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    rw [← hexagonFinset_triangleBounds Φ, coe_hexagonFinset]
    exact isMNaturalConvexSet2D_hexagonSet _
  rw [h1, ← hL, ← hU,
    card_lowerTriAnchors_sub_upperTriAnchors_eq_setTypeIndex (triangleGrid_nonempty hΦ) hmT,
    setTypeIndex_triangleGrid hΦ]

private lemma card_filter_triangleGrid_eq_sum_col (Φ m : ℤ) (hm : m ≤ Φ)
    (P : ℤ → ℤ → Prop) [∀ a, DecidablePred (P a)] :
    (((triangleGrid (m - 1)).filter fun x ↦ P x.1 x.2).card : ℤ) =
      ∑ a ∈ Finset.Ico 0 Φ, (((Finset.Ico 0 (m - a)).filter (P a)).card : ℤ) := by
  have hmaps : ∀ x ∈ (triangleGrid (m - 1)).filter fun x ↦ P x.1 x.2, x.1 ∈ Finset.Ico 0 Φ := by
    intro x hx; rw [Finset.mem_filter, mem_triangleGrid_iff] at hx; rw [Finset.mem_Ico]; omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun _ ↦ (1 : ℤ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_Ico] at ha; congr 1
  refine Finset.card_bij (fun x _ ↦ x.2) (fun x hx ↦ ?_)
    (fun x₁ hx₁ x₂ hx₂ heq ↦ Prod.ext
      ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm) heq)
    (fun b hb ↦ ⟨(a, b), ?_, rfl⟩)
  · simp only [Finset.mem_filter, mem_triangleGrid_iff] at hx
    rcases hx with ⟨⟨⟨_, _, _⟩, hp⟩, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hp⟩
  · simp only [Finset.mem_filter, Finset.mem_Ico] at hb
    simp only [Finset.mem_filter, mem_triangleGrid_iff]
    exact ⟨⟨⟨by omega, by omega, by omega⟩, hb.2⟩, trivial⟩

private lemma lam1_maximizerFinset_eq_sum_sector {Φ : ℤ} (hΦ : 0 ≤ Φ) {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (p : ℝ × ℝ) :
    (tightBounds (maximizerFinset Φ f p) (maximizerFinset_nonempty hΦ f p)).lam1 =
      ∑ q ∈ (activeSlopes Φ f).filter (fun q ↦ p.1 < q.1 ∧ p.1 - p.2 < q.1 - q.2),
        setTypeIndex (maximizerFinset Φ f q) := by
  classical
  have hloc : SatisfiesLocalMNaturalIneq Φ f :=
    (isMNaturalConcave_iff_satisfiesLocalMNaturalIneq Φ f).mp hf
  rw [sum_setTypeIndex_filter_eq_tri_diff hΦ hf]
  let L : ℤ → Finset ℤ := fun a ↦
    (Finset.Ico 0 (Φ - a)).filter fun b ↦ p.1 < delta1 f a b ∧ p.1 - p.2 < delta12 f a b
  let U : ℤ → Finset ℤ := fun a ↦
    (Finset.Ico 0 (Φ - 1 - a)).filter fun b ↦ p.1 < delta1 f a (b + 1) ∧ p.1 - p.2 < delta12 f a b
  have hLsub : ∀ a b, (lowerTriSlope f a b).1 = delta1 f a b ∧
      (lowerTriSlope f a b).1 - (lowerTriSlope f a b).2 = delta12 f a b := fun a b ↦
    ⟨by rw [lowerTriSlope_def], by rw [lowerTriSlope_def, delta12_eq_delta1_sub_delta2]⟩
  have hUsub_eq : ∀ a b, (upperTriSlope f a b).1 = delta1 f a (b + 1) ∧
      (upperTriSlope f a b).1 - (upperTriSlope f a b).2 = delta12 f a b := fun a b ↦
    ⟨by rw [upperTriSlope_def],
      by rw [upperTriSlope_def, delta1_def, delta2_def, delta12_def]; ring⟩
  have hLcard : (((triangleGrid (Φ - 1)).filter fun x ↦
      p.1 < (lowerTriSlope f x.1 x.2).1 ∧
      p.1 - p.2 < (lowerTriSlope f x.1 x.2).1 - (lowerTriSlope f x.1 x.2).2).card : ℤ) =
      ∑ a ∈ Finset.Ico 0 Φ, ((L a).card : ℤ) := by
    have h1 := card_filter_triangleGrid_eq_sum_col Φ Φ le_rfl
      (fun a b ↦ p.1 < delta1 f a b ∧ p.1 - p.2 < delta12 f a b)
    rw [← h1]; congr 2; ext ⟨a, b⟩
    simp only [Finset.mem_filter]; rw [(hLsub a b).2, (hLsub a b).1]
  have hUcard : (((triangleGrid (Φ - 2)).filter fun x ↦
      p.1 < (upperTriSlope f x.1 x.2).1 ∧
      p.1 - p.2 < (upperTriSlope f x.1 x.2).1 - (upperTriSlope f x.1 x.2).2).card : ℤ) =
      ∑ a ∈ Finset.Ico 0 Φ, ((U a).card : ℤ) := by
    have h1 := card_filter_triangleGrid_eq_sum_col Φ (Φ - 1) (by omega)
      (fun a b ↦ p.1 < delta1 f a (b + 1) ∧ p.1 - p.2 < delta12 f a b)
    rw [show Φ - 1 - 1 = Φ - 2 by ring] at h1
    rw [← h1]; congr 2; ext ⟨a, b⟩
    simp only [Finset.mem_filter]; rw [(hUsub_eq a b).2, (hUsub_eq a b).1]
  rw [hLcard, hUcard, ← Finset.sum_sub_distrib]
  have hcol : ∀ a ∈ Finset.Ico 0 Φ,
      ((L a).card : ℤ) - ((U a).card : ℤ) = if (L a).Nonempty then 1 else 0 := by
    intro a ha; rw [Finset.mem_Ico] at ha
    have hUsub : U a ⊆ L a := fun b hb ↦ by
      simp only [U, L, Finset.mem_filter, Finset.mem_Ico] at hb ⊢
      have hd1 := delta1_anti_snd hloc ha.1 hb.1.1 (by omega : b ≤ b + 1) (by omega)
      exact ⟨⟨hb.1.1, by omega⟩, hb.2.1.trans_le hd1, hb.2.2⟩
    by_cases hne : (L a).Nonempty
    · let bmax := (L a).max' hne
      have hbmax_mem : bmax ∈ L a := Finset.max'_mem (L a) hne
      have hUeq : U a = (L a).erase bmax := by
        ext b; rw [Finset.mem_erase]
        refine ⟨fun hb ↦ ⟨?_, hUsub hb⟩, fun ⟨hbne, hbL⟩ ↦ ?_⟩
        · simp only [U, Finset.mem_filter, Finset.mem_Ico] at hb
          have hb1 : b + 1 ∈ L a := by
            simp only [L, Finset.mem_filter, Finset.mem_Ico]
            have hd12 := delta12_mono_snd hloc ha.1 hb.1.1 (by omega : b ≤ b + 1) (by omega)
            exact ⟨⟨by omega, by omega⟩, hb.2.1, hb.2.2.trans_le hd12⟩
          have := Finset.le_max' (L a) (b + 1) hb1; omega
        · have := Finset.le_max' (L a) b hbL
          simp only [L, Finset.mem_filter, Finset.mem_Ico] at hbL hbmax_mem
          simp only [U, Finset.mem_filter, Finset.mem_Ico]
          have hd1 := delta1_anti_snd hloc ha.1 (by omega : 0 ≤ b + 1)
            (by omega : b + 1 ≤ bmax) (by omega)
          exact ⟨⟨hbL.1.1, by omega⟩, hbmax_mem.2.1.trans_le hd1, hbL.2.2⟩
      rw [hUeq, Finset.card_erase_of_mem hbmax_mem, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
      have := Finset.one_le_card.mpr hne; omega
    · have hLe : L a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hUe : U a = ∅ := Finset.subset_empty.mp (hLe ▸ hUsub)
      simp [hLe, hUe]
  rw [Finset.sum_congr rfl hcol]
  let hne_p := maximizerFinset_nonempty hΦ f p
  let lam1 := (tightBounds (maximizerFinset Φ f p) hne_p).lam1
  obtain ⟨xstar, hxstar, hxstar1⟩ := exists_lam1_of_tightBounds hne_p
  have hxstar_mem := mem_maximizerFinset_iff.mp hxstar
  have hxstar_grid := mem_triangleGrid_iff.mp hxstar_mem.1
  have hlt_of_fst_lt : ∀ y ∈ triangleGrid Φ, y.1 < lam1 →
      tiltedVal f p y < tiltedVal f p xstar := fun y hy hylt ↦ by
    by_contra hge; push Not at hge
    have hmem : y ∈ maximizerFinset Φ f p :=
      mem_maximizerFinset_iff.mpr ⟨hy, fun z hz ↦ (hxstar_mem.2 z hz).trans hge⟩
    have hb := mem_hexagonFinset_iff.mp (mem_hexagonFinset_tightBounds hne_p hmem)
    dsimp only [lam1] at hylt; omega
  have hne_iff : ∀ a ∈ Finset.Ico 0 Φ, (L a).Nonempty ↔ a < lam1 := by
    intro a ha; rw [Finset.mem_Ico] at ha
    refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun halt ↦ ⟨xstar.2, ?_⟩⟩
    · simp only [L, Finset.mem_filter, Finset.mem_Ico] at hb
      by_contra hge
      by_cases hbx : xstar.2 ≤ b
      · have hgt := hb.2.1.trans_le (delta1_le hloc hxstar_grid.1 hxstar_grid.2.1 hb.1.1
          (by omega) (by omega) (by omega))
        have hmax := hxstar_mem.2 (xstar.1 + 1, xstar.2) (by rw [mem_triangleGrid_iff]; omega)
        rw [tiltedVal_def, tiltedVal_def, slopePair_def, slopePair_def] at hmax
        rw [delta1_def] at hgt; push_cast at hmax; linarith
      · have hgt := hb.2.2.trans_le (delta12_le hloc hxstar_grid.1 hb.1.1 (by omega)
          (by omega : b ≤ xstar.2 - 1) (by omega) (by omega))
        have hmax := hxstar_mem.2 (xstar.1 + 1, xstar.2 - 1) (by rw [mem_triangleGrid_iff]; omega)
        rw [tiltedVal_def, tiltedVal_def, slopePair_def, slopePair_def] at hmax
        rw [delta12_def, show xstar.2 - 1 + 1 = xstar.2 by ring] at hgt; push_cast at hmax; linarith
    · simp only [L, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hxstar_grid.2.1, by omega⟩, ?_, ?_⟩
      · have hlt := hlt_of_fst_lt (xstar.1 - 1, xstar.2)
          (by rw [mem_triangleGrid_iff]; omega) (by omega)
        have hstep : p.1 < delta1 f (xstar.1 - 1) xstar.2 := by
          rw [tiltedVal_def, tiltedVal_def, slopePair_def, slopePair_def] at hlt
          rw [delta1_def, show xstar.1 - 1 + 1 = xstar.1 by ring]; push_cast at hlt; linarith
        exact hstep.trans_le (delta1_anti_fst hloc ha.1 hxstar_grid.2.1 (by omega) (by omega))
      · have hlt := hlt_of_fst_lt (xstar.1 - 1, xstar.2 + 1)
          (by rw [mem_triangleGrid_iff]; omega) (by omega)
        have hstep : p.1 - p.2 < delta12 f (xstar.1 - 1) xstar.2 := by
          rw [tiltedVal_def, tiltedVal_def, slopePair_def, slopePair_def] at hlt
          rw [delta12_def, show xstar.1 - 1 + 1 = xstar.1 by ring]; push_cast at hlt; linarith
        exact hstep.trans_le (delta12_anti_fst hloc ha.1 hxstar_grid.2.1 (by omega) (by omega))
  have hsum : (∑ a ∈ Finset.Ico 0 Φ, if (L a).Nonempty then (1 : ℤ) else 0) =
      ∑ a ∈ Finset.Ico 0 Φ, if a < lam1 then (1 : ℤ) else 0 :=
    Finset.sum_congr rfl fun a ha ↦ by simp [hne_iff a ha]
  rw [hsum, Finset.sum_boole]
  have hfilt : (Finset.Ico 0 Φ).filter (fun a ↦ a < lam1) = Finset.Ico 0 lam1 := by
    ext a; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
  rw [hfilt, Int.card_Ico, sub_zero]
  exact (Int.toNat_of_nonneg (by omega)).symm

private lemma lam1_eq_of_setTypeIndex_eq {Φ : ℤ} (hΦ : 0 ≤ Φ) {f g : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (hg : IsMNaturalConcave Φ g)
    (htype : ∀ q : ℝ × ℝ, setTypeIndex (maximizerFinset Φ f q) =
      setTypeIndex (maximizerFinset Φ g q)) (p : ℝ × ℝ) :
    (tightBounds (maximizerFinset Φ f p) (maximizerFinset_nonempty hΦ f p)).lam1 =
    (tightBounds (maximizerFinset Φ g p) (maximizerFinset_nonempty hΦ g p)).lam1 := by
  classical
  rw [lam1_maximizerFinset_eq_sum_sector hΦ hf p, lam1_maximizerFinset_eq_sum_sector hΦ hg p]
  let P : ℝ × ℝ → Prop := fun q ↦ p.1 < q.1 ∧ p.1 - p.2 < q.1 - q.2
  let A : Finset (ℝ × ℝ) := activeSlopes Φ f ∪ activeSlopes Φ g
  have h1 : ∑ q ∈ (activeSlopes Φ f).filter P, setTypeIndex (maximizerFinset Φ f q) =
      ∑ q ∈ A.filter P, setTypeIndex (maximizerFinset Φ f q) :=
    Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_left) fun q hq hnot ↦
      setTypeIndex_eq_zero_of_notMem_activeSlopes hΦ hf fun h ↦
        hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hq).2⟩)
  have h2 : ∑ q ∈ (activeSlopes Φ g).filter P, setTypeIndex (maximizerFinset Φ g q) =
      ∑ q ∈ A.filter P, setTypeIndex (maximizerFinset Φ g q) :=
    Finset.sum_subset (Finset.filter_subset_filter _ Finset.subset_union_right) fun q hq hnot ↦
      setTypeIndex_eq_zero_of_notMem_activeSlopes hΦ hg fun h ↦
        hnot (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hq).2⟩)
  rw [h1, h2]
  exact Finset.sum_congr rfl fun q _ ↦ htype q

private def swapFn (f : ℤ × ℤ → ℝ) : ℤ × ℤ → ℝ := fun x ↦ f (x.2, x.1)

private lemma isMNaturalConcave_swapFn {Φ : ℤ} {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) : IsMNaturalConcave Φ (swapFn f) := by
  rw [isMNaturalConcave_iff_satisfiesLocalMNaturalIneq, satisfiesLocalMNaturalIneq_def] at hf ⊢
  intro k h hk hh hkh
  obtain ⟨h1, h2, h3⟩ := hf h k hh hk (by omega)
  exact ⟨by simpa [swapFn] using (by linarith : f (h, k) + f (h + 1, k + 1) ≤ _),
    by simpa [swapFn] using (by linarith : f (h + 1, k) + f (h, k + 2) ≤ _),
    by simpa [swapFn] using (by linarith : f (h, k + 1) + f (h + 2, k) ≤ _)⟩

private lemma maximizerFinset_swapFn {Φ : ℤ} (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    maximizerFinset Φ (swapFn f) (p.2, p.1) = (maximizerFinset Φ f p).image Prod.swap := by
  ext ⟨a, b⟩
  simp only [mem_maximizerFinset_iff, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
    Prod.mk.injEq]
  refine ⟨fun ⟨hab, hm⟩ ↦ ⟨b, a, ⟨by rw [mem_triangleGrid_iff] at hab ⊢; omega, fun y hy ↦ ?_⟩,
    rfl, rfl⟩, fun ⟨_, _, ⟨hba, hm⟩, rfl, rfl⟩ ↦
      ⟨by rw [mem_triangleGrid_iff] at hba ⊢; omega, fun y hy ↦ ?_⟩⟩
  · have h := hm (y.2, y.1) (by rw [mem_triangleGrid_iff] at hy ⊢; omega)
    simp only [tiltedVal_def, slopePair_def, swapFn] at h ⊢; linarith
  · have h := hm (y.2, y.1) (by rw [mem_triangleGrid_iff] at hy ⊢; omega)
    simp only [tiltedVal_def, slopePair_def, swapFn] at h ⊢; linarith

private lemma tightBounds_image_swap {S : Finset (ℤ × ℤ)} (hS : S.Nonempty) :
    let b := tightBounds S hS
    let b' := tightBounds (S.image Prod.swap) (hS.image Prod.swap)
    b'.lam1 = b.lam2 ∧ b'.mu1 = b.mu2 ∧ b'.lam2 = b.lam1 ∧ b'.mu2 = b.mu1 ∧
      b'.lam0 = b.lam0 ∧ b'.mu0 = b.mu0 := by
  dsimp only
  have hne' := hS.image Prod.swap
  have hbdS := fun (x : ℤ × ℤ) (hx : x ∈ S) ↦
    mem_hexagonFinset_iff.mp (mem_hexagonFinset_tightBounds hS hx)
  have hbd' := fun (x : ℤ × ℤ) (hx : x ∈ S.image Prod.swap) ↦
    mem_hexagonFinset_iff.mp (mem_hexagonFinset_tightBounds hne' hx)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨x, hx, hx1⟩ := exists_lam1_of_tightBounds hne'
    obtain ⟨y, hy, hy2⟩ := exists_lam2_of_tightBounds hS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have := hbdS u hu; have := hbd' (Prod.swap y) (Finset.mem_image_of_mem _ hy)
    dsimp [Prod.swap] at *; omega
  · obtain ⟨x, hx, hx1⟩ := exists_mu1_of_tightBounds hne'
    obtain ⟨y, hy, hy2⟩ := exists_mu2_of_tightBounds hS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have := hbdS u hu; have := hbd' (Prod.swap y) (Finset.mem_image_of_mem _ hy)
    dsimp [Prod.swap] at *; omega
  · obtain ⟨x, hx, hx2⟩ := exists_lam2_of_tightBounds hne'
    obtain ⟨y, hy, hy1⟩ := exists_lam1_of_tightBounds hS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have := hbdS u hu; have := hbd' (Prod.swap y) (Finset.mem_image_of_mem _ hy)
    dsimp [Prod.swap] at *; omega
  · obtain ⟨x, hx, hx2⟩ := exists_mu2_of_tightBounds hne'
    obtain ⟨y, hy, hy1⟩ := exists_mu1_of_tightBounds hS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have := hbdS u hu; have := hbd' (Prod.swap y) (Finset.mem_image_of_mem _ hy)
    dsimp [Prod.swap] at *; omega
  · obtain ⟨x, hx, hx0⟩ := exists_lam0_of_tightBounds hne'
    obtain ⟨y, hy, hy0⟩ := exists_lam0_of_tightBounds hS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have := hbdS u hu; have := hbd' (Prod.swap y) (Finset.mem_image_of_mem _ hy)
    dsimp [Prod.swap] at *; omega
  · obtain ⟨x, hx, hx0⟩ := exists_mu0_of_tightBounds hne'
    obtain ⟨y, hy, hy0⟩ := exists_mu0_of_tightBounds hS
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    have := hbdS u hu; have := hbd' (Prod.swap y) (Finset.mem_image_of_mem _ hy)
    dsimp [Prod.swap] at *; omega

private lemma setTypeIndex_image_swap_of_mNatural {S : Finset (ℤ × ℤ)} (hS : S.Nonempty)
    (hm : IsMNaturalConvexSet2D (S : Set (ℤ × ℤ)))
    (hm' : IsMNaturalConvexSet2D ((S.image Prod.swap : Finset (ℤ × ℤ)) : Set (ℤ × ℤ))) :
    setTypeIndex (S.image Prod.swap) = setTypeIndex S := by
  have hne' := hS.image Prod.swap
  have h1 := eq_hexagonFinset_tightBounds hne' hm'
  have h2 := eq_hexagonFinset_tightBounds hS hm
  conv_lhs => rw [h1]
  conv_rhs => rw [h2]
  rw [setTypeIndex_hexagonFinset (isTightHexagonBounds_tightBounds hne'),
    setTypeIndex_hexagonFinset (isTightHexagonBounds_tightBounds hS),
    HexagonBounds.typeIndex_def, HexagonBounds.typeIndex_def]
  have := tightBounds_image_swap hS; omega

private noncomputable def conjugate (Φ : ℤ) (hΦ : 0 ≤ Φ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (triangleGrid Φ).sup' (triangleGrid_nonempty hΦ) fun x ↦ tiltedVal f p x

private lemma tiltedVal_le_conjugate {Φ : ℤ} (hΦ : 0 ≤ Φ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ)
    {x : ℤ × ℤ} (hx : x ∈ triangleGrid Φ) :
    tiltedVal f p x ≤ conjugate Φ hΦ f p :=
  Finset.le_sup' (fun x ↦ tiltedVal f p x) hx

private lemma tiltedVal_eq_conjugate_of_mem_maximizerFinset {Φ : ℤ} (hΦ : 0 ≤ Φ)
    {f : ℤ × ℤ → ℝ} {p : ℝ × ℝ} {x : ℤ × ℤ} (hx : x ∈ maximizerFinset Φ f p) :
    tiltedVal f p x = conjugate Φ hΦ f p := by
  have hm := mem_maximizerFinset_iff.mp hx
  exact le_antisymm (tiltedVal_le_conjugate hΦ f p hm.1) (Finset.sup'_le _ _ fun y hy ↦ hm.2 y hy)

private lemma tiltedVal_lt_conjugate_of_notMem_maximizerFinset {Φ : ℤ} (hΦ : 0 ≤ Φ)
    {f : ℤ × ℤ → ℝ} {p : ℝ × ℝ} {x : ℤ × ℤ} (hx : x ∈ triangleGrid Φ)
    (hnot : x ∉ maximizerFinset Φ f p) :
    tiltedVal f p x < conjugate Φ hΦ f p :=
  lt_of_le_of_ne (tiltedVal_le_conjugate hΦ f p hx) fun heq ↦
    hnot (mem_maximizerFinset_iff.mpr ⟨hx, fun _ hy ↦ heq ▸ tiltedVal_le_conjugate hΦ f p hy⟩)

private lemma conjugate_swap (Φ : ℤ) (hΦ : 0 ≤ Φ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    conjugate Φ hΦ (swapFn f) (p.2, p.1) = conjugate Φ hΦ f p := by
  refine le_antisymm (Finset.sup'_le _ _ fun x hx ↦ ?_) (Finset.sup'_le _ _ fun x hx ↦ ?_)
  · have h := tiltedVal_le_conjugate hΦ f p (by rw [mem_triangleGrid_iff] at hx ⊢; omega :
      (x.2, x.1) ∈ triangleGrid Φ)
    simp only [tiltedVal_def, slopePair_def, swapFn] at h ⊢; linarith
  · have h := tiltedVal_le_conjugate hΦ (swapFn f) (p.2, p.1)
      (by rw [mem_triangleGrid_iff] at hx ⊢; omega : (x.2, x.1) ∈ triangleGrid Φ)
    simp only [tiltedVal_def, slopePair_def, swapFn] at h ⊢; linarith

private lemma conjugate_lipschitz_fst {Φ : ℤ} (hΦ : 0 ≤ Φ) (f : ℤ × ℤ → ℝ) (p₂ t₁ t₂ : ℝ) :
    |conjugate Φ hΦ f (t₁, p₂) - conjugate Φ hΦ f (t₂, p₂)| ≤ (Φ : ℝ) * |t₁ - t₂| := by
  have h1 : ∀ a b : ℝ, conjugate Φ hΦ f (a, p₂) - conjugate Φ hΦ f (b, p₂) ≤
      (Φ : ℝ) * |a - b| := fun a b ↦ by
    obtain ⟨x, hx, hxmax⟩ := (triangleGrid Φ).exists_mem_eq_sup' (triangleGrid_nonempty hΦ)
      (fun x ↦ tiltedVal f (a, p₂) x)
    have hle := tiltedVal_le_conjugate hΦ f (b, p₂) hx
    have hxg := mem_triangleGrid_iff.mp hx
    have hdiff : tiltedVal f (a, p₂) x - tiltedVal f (b, p₂) x = (b - a) * (x.1 : ℝ) := by
      simp only [tiltedVal_def, slopePair_def]; ring
    have hx1_nn : (0 : ℝ) ≤ (x.1 : ℝ) := by exact_mod_cast hxg.1
    have hx1_le : (x.1 : ℝ) ≤ (Φ : ℝ) := by exact_mod_cast (show x.1 ≤ Φ by omega)
    have hba : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self (b - a)
    change (triangleGrid Φ).sup' (triangleGrid_nonempty hΦ) (fun x ↦ tiltedVal f (a, p₂) x) -
      conjugate Φ hΦ f (b, p₂) ≤ _
    nlinarith [abs_nonneg (a - b)]
  rw [abs_le]
  exact ⟨by have := h1 t₂ t₁; rw [abs_sub_comm] at this; linarith, h1 t₁ t₂⟩

private lemma conjugate_right_affine_fst {Φ : ℤ} (hΦ : 0 ≤ Φ) (f : ℤ × ℤ → ℝ) (p : ℝ × ℝ) :
    ∃ δ > 0, ∀ s : ℝ, p.1 ≤ s → s ≤ p.1 + δ →
      conjugate Φ hΦ f (s, p.2) =
        conjugate Φ hΦ f p -
          (s - p.1) * ((tightBounds (maximizerFinset Φ f p)
            (maximizerFinset_nonempty hΦ f p)).lam1 : ℝ) := by
  classical
  let hne_p := maximizerFinset_nonempty hΦ f p
  let lam1 := (tightBounds (maximizerFinset Φ f p) hne_p).lam1
  obtain ⟨xstar, hxstar, hxstar1⟩ := exists_lam1_of_tightBounds hne_p
  have hxstar_grid := (mem_maximizerFinset_iff.mp hxstar).1
  have hxstar_val := tiltedVal_eq_conjugate_of_mem_maximizerFinset hΦ hxstar
  have hlam1_le : (lam1 : ℝ) ≤ (Φ : ℝ) := by
    have := mem_triangleGrid_iff.mp hxstar_grid; exact_mod_cast (show lam1 ≤ Φ by omega)
  let Sout := (triangleGrid Φ).filter fun x ↦ x ∉ maximizerFinset Φ f p
  have hdelta_ex : ∃ δ > 0, ∀ y ∈ Sout,
      δ * (Φ : ℝ) ≤ conjugate Φ hΦ f p - tiltedVal f p y := by
    by_cases hout : Sout.Nonempty
    · let m := Sout.inf' hout fun y ↦ conjugate Φ hΦ f p - tiltedVal f p y
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]; intro y hy; rw [Finset.mem_filter] at hy
        linarith [tiltedVal_lt_conjugate_of_notMem_maximizerFinset hΦ hy.1 hy.2]
      have hΦ_nn : (0 : ℝ) ≤ (Φ : ℝ) := by exact_mod_cast hΦ
      have hden : (0 : ℝ) < (Φ : ℝ) + 1 := by linarith
      refine ⟨m / ((Φ : ℝ) + 1), div_pos hm_pos hden, fun y hy ↦ ?_⟩
      have hmy : m ≤ conjugate Φ hΦ f p - tiltedVal f p y := Finset.inf'_le _ hy
      have hmul : m / ((Φ : ℝ) + 1) * (Φ : ℝ) ≤ m := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]; nlinarith
      linarith
    · exact ⟨1, zero_lt_one, fun y hy ↦ absurd ⟨y, hy⟩ hout⟩
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hdelta_ex
  refine ⟨δ, hδ_pos, fun s hs1 hs2 ↦ le_antisymm (Finset.sup'_le _ _ fun y hy ↦ ?_) ?_⟩
  · have hshift : tiltedVal f (s, p.2) y = tiltedVal f p y - (s - p.1) * (y.1 : ℝ) := by
      simp only [tiltedVal_def, slopePair_def]; ring
    rw [hshift]
    by_cases hym : y ∈ maximizerFinset Φ f p
    · have hyval := tiltedVal_eq_conjugate_of_mem_maximizerFinset hΦ hym
      have hylam : (lam1 : ℝ) ≤ (y.1 : ℝ) := by
        exact_mod_cast (mem_hexagonFinset_iff.mp (mem_hexagonFinset_tightBounds hne_p hym)).1
      nlinarith
    · have hgap := hδ_bound y (Finset.mem_filter.mpr ⟨hy, hym⟩)
      have hy1_nn : (0 : ℝ) ≤ (y.1 : ℝ) := by exact_mod_cast (mem_triangleGrid_iff.mp hy).1
      have hΦ_nn : (0 : ℝ) ≤ (Φ : ℝ) := by exact_mod_cast hΦ
      nlinarith
  · have hle := tiltedVal_le_conjugate hΦ f (s, p.2) hxstar_grid
    have hshift : tiltedVal f (s, p.2) xstar = tiltedVal f p xstar - (s - p.1) * (lam1 : ℝ) := by
      simp only [tiltedVal_def, slopePair_def, hxstar1]; ring
    linarith

private lemma is_const_of_lipschitz_of_right_locally_const {h : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ s t : ℝ, |h s - h t| ≤ L * |s - t|)
    (hRight : ∀ t : ℝ, ∃ δ > 0, ∀ s : ℝ, t ≤ s → s ≤ t + δ → h s = h t)
    (a b : ℝ) : h b = h a := by
  suffices hle : ∀ u v : ℝ, u ≤ v → h v = h u by
    rcases le_total a b with hab | hba
    · exact hle a b hab
    · exact (hle b a hba).symm
  intro u v huv
  let S : Set ℝ := {x : ℝ | u ≤ x ∧ x ≤ v ∧ ∀ t : ℝ, u ≤ t → t ≤ x → h t = h u}
  have huS : u ∈ S := ⟨le_rfl, huv, fun t h1 h2 ↦ by rw [le_antisymm h2 h1]⟩
  have hS_ne : S.Nonempty := ⟨u, huS⟩
  have hS_bdd : BddAbove S := ⟨v, fun _ hx ↦ hx.2.1⟩
  let c := sSup S
  have huc : u ≤ c := le_csSup hS_bdd huS
  have hcv : c ≤ v := csSup_le hS_ne fun _ hx ↦ hx.2.1
  have hlt_eq : ∀ t : ℝ, u ≤ t → t < c → h t = h u := fun t hut htc ↦ by
    obtain ⟨x, hxS, htx⟩ := exists_lt_of_lt_csSup hS_ne htc; exact hxS.2.2 t hut htx.le
  have hce : h c = h u := by
    by_cases huc_eq : u = c
    · rw [huc_eq]
    · have huc_lt : u < c := lt_of_le_of_ne huc huc_eq
      by_contra hne
      have hpos : 0 < |h c - h u| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hden : 0 < 2 * (L + 1) := by linarith
      let t := max u (c - |h c - h u| / (2 * (L + 1)))
      have htc : t < c := max_lt huc_lt (by have := div_pos hpos hden; linarith)
      have ht_eq : h t = h u := hlt_eq t (le_max_left _ _) htc
      have hmr : c - |h c - h u| / (2 * (L + 1)) ≤ t := le_max_right _ _
      have hct : c - t ≤ |h c - h u| / (2 * (L + 1)) := by linarith
      have hbound := hLip c t
      rw [ht_eq, abs_of_pos (sub_pos.mpr htc)] at hbound
      have h1 : L * (c - t) ≤ L * (|h c - h u| / (2 * (L + 1))) :=
        mul_le_mul_of_nonneg_left hct hL
      have h2 : L * (|h c - h u| / (2 * (L + 1))) < |h c - h u| := by
        rw [mul_div_assoc', div_lt_iff₀ hden]; nlinarith
      linarith
  have hcv_eq : c = v := by
    by_contra hne
    obtain ⟨δ, hδ_pos, hδ⟩ := hRight c
    let c' := min v (c + δ)
    have hcc' : c < c' := lt_min (lt_of_le_of_ne hcv hne) (by linarith)
    have hc'S : c' ∈ S := ⟨huc.trans hcc'.le, min_le_left _ _, fun t hut htc' ↦ by
      by_cases htc : t < c
      · exact hlt_eq t hut htc
      · push Not at htc; exact (hδ t htc (htc'.trans (min_le_right _ _))).trans hce⟩
    linarith [le_csSup hS_bdd hc'S]
  rw [← hcv_eq, hce]

private lemma conjugate_diff_const_fst {Φ : ℤ} (hΦ : 0 ≤ Φ) {f g : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (hg : IsMNaturalConcave Φ g)
    (htype : ∀ q : ℝ × ℝ, setTypeIndex (maximizerFinset Φ f q) =
      setTypeIndex (maximizerFinset Φ g q)) (p₂ t₁ t₂ : ℝ) :
    conjugate Φ hΦ f (t₂, p₂) - conjugate Φ hΦ g (t₂, p₂) =
    conjugate Φ hΦ f (t₁, p₂) - conjugate Φ hΦ g (t₁, p₂) := by
  refine is_const_of_lipschitz_of_right_locally_const
    (h := fun t ↦ conjugate Φ hΦ f (t, p₂) - conjugate Φ hΦ g (t, p₂))
    (L := 2 * (Φ : ℝ)) (by exact_mod_cast (show 0 ≤ 2 * Φ by omega)) ?_ ?_ t₁ t₂
  · intro s t
    have hfL := conjugate_lipschitz_fst hΦ f p₂ s t
    have hgL := conjugate_lipschitz_fst hΦ g p₂ s t
    have htri : |(conjugate Φ hΦ f (s, p₂) - conjugate Φ hΦ g (s, p₂)) -
        (conjugate Φ hΦ f (t, p₂) - conjugate Φ hΦ g (t, p₂))| ≤
        |conjugate Φ hΦ f (s, p₂) - conjugate Φ hΦ f (t, p₂)| +
        |conjugate Φ hΦ g (s, p₂) - conjugate Φ hΦ g (t, p₂)| := by
      rw [show (conjugate Φ hΦ f (s, p₂) - conjugate Φ hΦ g (s, p₂)) -
          (conjugate Φ hΦ f (t, p₂) - conjugate Φ hΦ g (t, p₂)) =
          (conjugate Φ hΦ f (s, p₂) - conjugate Φ hΦ f (t, p₂)) -
          (conjugate Φ hΦ g (s, p₂) - conjugate Φ hΦ g (t, p₂)) by ring]
      exact abs_sub _ _
    linarith
  · intro t
    obtain ⟨δ₁, hδ₁, hfaff⟩ := conjugate_right_affine_fst hΦ f (t, p₂)
    obtain ⟨δ₂, hδ₂, hgaff⟩ := conjugate_right_affine_fst hΦ g (t, p₂)
    have hlam := lam1_eq_of_setTypeIndex_eq hΦ hf hg htype (t, p₂)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs1 hs2 ↦ ?_⟩
    rw [hfaff s hs1 (by linarith [min_le_left δ₁ δ₂]),
      hgaff s hs1 (by linarith [min_le_right δ₁ δ₂]), hlam]
    ring

private lemma conjugate_eq_of_setTypeIndex_eq {Φ : ℤ} (hΦ : 0 ≤ Φ) {f g : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (hg : IsMNaturalConcave Φ g)
    (hf0 : f (0, 0) = 0) (hg0 : g (0, 0) = 0)
    (htype : ∀ q : ℝ × ℝ, setTypeIndex (maximizerFinset Φ f q) =
      setTypeIndex (maximizerFinset Φ g q)) (p : ℝ × ℝ) :
    conjugate Φ hΦ f p = conjugate Φ hΦ g p := by
  have htype_swap : ∀ q : ℝ × ℝ, setTypeIndex (maximizerFinset Φ (swapFn f) q) =
      setTypeIndex (maximizerFinset Φ (swapFn g) q) := fun q ↦ by
    have hq : q = ((q.2, q.1).2, (q.2, q.1).1) := rfl
    rw [hq, maximizerFinset_swapFn f (q.2, q.1), maximizerFinset_swapFn g (q.2, q.1)]
    have hm1 := isMNaturalConvexSet2D_coe_maximizerFinset hf (q.2, q.1)
    have hm2 := isMNaturalConvexSet2D_coe_maximizerFinset hg (q.2, q.1)
    have hm1' : IsMNaturalConvexSet2D
        (((maximizerFinset Φ f (q.2, q.1)).image Prod.swap : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      rw [← maximizerFinset_swapFn f (q.2, q.1)]
      exact isMNaturalConvexSet2D_coe_maximizerFinset (isMNaturalConcave_swapFn hf) (q.1, q.2)
    have hm2' : IsMNaturalConvexSet2D
        (((maximizerFinset Φ g (q.2, q.1)).image Prod.swap : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
      rw [← maximizerFinset_swapFn g (q.2, q.1)]
      exact isMNaturalConvexSet2D_coe_maximizerFinset (isMNaturalConcave_swapFn hg) (q.1, q.2)
    rw [setTypeIndex_image_swap_of_mNatural (maximizerFinset_nonempty hΦ f _) hm1 hm1',
      setTypeIndex_image_swap_of_mNatural (maximizerFinset_nonempty hΦ g _) hm2 hm2']
    exact htype (q.2, q.1)
  have hconst_snd : ∀ (p₁ t₁ t₂ : ℝ),
      conjugate Φ hΦ f (p₁, t₂) - conjugate Φ hΦ g (p₁, t₂) =
      conjugate Φ hΦ f (p₁, t₁) - conjugate Φ hΦ g (p₁, t₁) := fun p₁ t₁ t₂ ↦ by
    have h := conjugate_diff_const_fst hΦ (isMNaturalConcave_swapFn hf)
      (isMNaturalConcave_swapFn hg) htype_swap p₁ t₁ t₂
    rw [conjugate_swap Φ hΦ f (p₁, t₂), conjugate_swap Φ hΦ g (p₁, t₂),
      conjugate_swap Φ hΦ f (p₁, t₁), conjugate_swap Φ hΦ g (p₁, t₁)] at h
    exact h
  let M : ℝ := (triangleGrid Φ).sup' (triangleGrid_nonempty hΦ) (fun x ↦ max |f x| |g x|) + 1
  have hM_val : ∀ h : ℤ × ℤ → ℝ, h (0, 0) = 0 →
      (∀ x ∈ triangleGrid Φ, |h x| ≤ M - 1) → conjugate Φ hΦ h (M, M) = 0 := by
    intro h hh0 hbd
    have hM_pos : 0 < M := by
      have := hbd (0, 0) (zero_mem_triangleGrid hΦ); linarith [abs_nonneg (h (0, 0))]
    refine le_antisymm (Finset.sup'_le _ _ fun x hx ↦ ?_) ?_
    · rw [tiltedVal_def, slopePair_def]
      by_cases hx0 : x = (0, 0)
      · subst hx0; simp [hh0]
      · have hxg := mem_triangleGrid_iff.mp hx
        have hsum1 : (1 : ℝ) ≤ (x.1 : ℝ) + (x.2 : ℝ) := by
          have : 1 ≤ x.1 + x.2 := by
            by_contra hle; exact hx0 (Prod.ext (by omega) (by omega))
          exact_mod_cast this
        have hhx : h x ≤ M - 1 := (le_abs_self (h x)).trans (hbd x hx)
        nlinarith
    · simpa [tiltedVal_def, slopePair_def, hh0] using
        tiltedVal_le_conjugate hΦ h (M, M) (zero_mem_triangleGrid hΦ)
  have hfM : conjugate Φ hΦ f (M, M) = 0 := hM_val f hf0 fun x hx ↦ by
    linarith [Finset.le_sup' (fun x ↦ max |f x| |g x|) hx, le_max_left |f x| |g x|]
  have hgM : conjugate Φ hΦ g (M, M) = 0 := hM_val g hg0 fun x hx ↦ by
    linarith [Finset.le_sup' (fun x ↦ max |f x| |g x|) hx, le_max_right |f x| |g x|]
  have hdiff : conjugate Φ hΦ f p - conjugate Φ hΦ g p =
      conjugate Φ hΦ f (M, M) - conjugate Φ hΦ g (M, M) := by
    calc conjugate Φ hΦ f p - conjugate Φ hΦ g p
        = conjugate Φ hΦ f (M, p.2) - conjugate Φ hΦ g (M, p.2) :=
          (conjugate_diff_const_fst hΦ hf hg htype p.2 p.1 M).symm
      _ = conjugate Φ hΦ f (M, M) - conjugate Φ hΦ g (M, M) :=
          (hconst_snd M p.2 M).symm
  linarith

/-- Two $M^\natural$-concave functions $f, g : T_\Phi \to \mathbb{R}$ ($\Phi > 0$) with
$f(0, 0) = g(0, 0) = 0$ that have identical maximizer-set type indices at every slope
$q \in \mathbb{R}^2$ coincide on $T_\Phi$. -/
theorem eq_on_triangleGrid_of_setTypeIndex_eq {Φ : ℤ} (hΦ : 0 < Φ) {f g : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (hg : IsMNaturalConcave Φ g)
    (hf0 : f (0, 0) = 0) (hg0 : g (0, 0) = 0)
    (htype : ∀ q : ℝ × ℝ,
      setTypeIndex (maximizerFinset Φ f q) = setTypeIndex (maximizerFinset Φ g q)) :
    ∀ x ∈ triangleGrid Φ, f x = g x := by
  have hconj := conjugate_eq_of_setTypeIndex_eq hΦ.le hf hg hf0 hg0 htype
  intro x hx
  have hxg := mem_triangleGrid_iff.mp hx
  have htri_ex : ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ Φ - 1 ∧ x ∈ lowerTri a b := by
    by_cases hsum : x.1 + x.2 ≤ Φ - 1
    · exact ⟨x.1, x.2, hxg.1, hxg.2.1, hsum,
        (lowerTri_subset_iff.mp (Finset.Subset.rfl : lowerTri x.1 x.2 ⊆ _)).1⟩
    · by_cases hx1 : 1 ≤ x.1
      · exact ⟨x.1 - 1, x.2, by omega, hxg.2.1, by omega, by
          simpa [sub_add_cancel] using
            (lowerTri_subset_iff.mp (Finset.Subset.rfl : lowerTri (x.1 - 1) x.2 ⊆ _)).2.1⟩
      · exact ⟨x.1, x.2 - 1, hxg.1, by omega, by omega, by
          simpa [sub_add_cancel] using
            (lowerTri_subset_iff.mp (Finset.Subset.rfl : lowerTri x.1 (x.2 - 1) ⊆ _)).2.2⟩
  obtain ⟨a, b, ha, hb, hab, hxtri⟩ := htri_ex
  have hge : g x ≤ f x := by
    let p := lowerTriSlope f a b
    have hxm : x ∈ maximizerFinset Φ f p :=
      (lowerTri_subset_maximizerFinset_iff hf ha hb hab p).mpr rfl hxtri
    have heq1 := tiltedVal_eq_conjugate_of_mem_maximizerFinset hΦ.le hxm
    have hle2 := tiltedVal_le_conjugate hΦ.le g p hx
    rw [hconj p, tiltedVal_def] at heq1; rw [tiltedVal_def] at hle2; linarith
  have hle : f x ≤ g x := by
    let p := lowerTriSlope g a b
    have hxm : x ∈ maximizerFinset Φ g p :=
      (lowerTri_subset_maximizerFinset_iff hg ha hb hab p).mpr rfl hxtri
    have heq1 := tiltedVal_eq_conjugate_of_mem_maximizerFinset hΦ.le hxm
    have hle2 := tiltedVal_le_conjugate hΦ.le f p hx
    rw [← hconj p, tiltedVal_def] at heq1; rw [tiltedVal_def] at hle2; linarith
  exact le_antisymm hle hge

/-- **Proposition 2.3**: An $M^\natural$-concave function $f : T_\Phi \to \mathbb{R}$ with
$\Phi > 0$ and $f(0, 0) = 0$ is a bivariate multi-unit assignment valuation if and only if every
two-dimensional maximizer set in $\mathcal{D}_f$ is of nonnegative type and at least one is of
positive type. -/
theorem isAssignmentValuation_iff_twoDimMaximizers {Φ : ℤ} (hΦ : 0 < Φ) {f : ℤ × ℤ → ℝ}
    (hf : IsMNaturalConcave Φ f) (hf0 : f (0, 0) = 0) :
    IsAssignmentValuation Φ f ↔
      (∀ D ∈ twoDimMaximizerFamily Φ f, IsNonnegTypeSet D) ∧
      (∃ D ∈ twoDimMaximizerFamily Φ f, IsPositiveTypeSet D) := by
  classical
  constructor
  · intro hassign
    rw [isAssignmentValuation_def] at hassign
    obtain ⟨R, hΦR, hval⟩ := hassign
    have hmax_eq : ∀ p : ℝ × ℝ,
        maximizerFinset Φ f p = maximizerFinset (R.totalSupply : ℤ) R.valuation p := fun p ↦ by
      rw [hΦR]; exact maximizerFinset_congr hval p
    refine ⟨fun D hD ↦ ?_, ?_⟩
    · obtain ⟨_, p, rfl⟩ := (mem_twoDimMaximizerFamily_iff hf).mp hD
      rw [isNonnegTypeSet_iff, hmax_eq p, R.setTypeIndex_maximizerFinset p]
      exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]
    · have hn_pos : 0 < R.numAgents := by
        by_contra h0; have hz : R.numAgents = 0 := by omega
        have ht : R.totalSupply = 0 := by rw [AssignmentRep.totalSupply_def]; simp [hz]
        omega
      let i₀ : Fin R.numAgents := ⟨0, hn_pos⟩
      refine ⟨maximizerFinset Φ f (R.weights i₀),
        (mem_twoDimMaximizerFamily_iff hf).mpr
          ⟨hmax_eq (R.weights i₀) ▸ R.isTwoDimensional_maximizerFinset_of_weight i₀,
            R.weights i₀, rfl⟩, ?_⟩
      rw [isPositiveTypeSet_iff, hmax_eq (R.weights i₀),
        R.setTypeIndex_maximizerFinset (R.weights i₀)]
      have hle : (R.supply i₀ : ℤ) ≤
          ∑ i : Fin R.numAgents, if R.weights i₀ = R.weights i then (R.supply i : ℤ) else 0 := by
        simpa using Finset.single_le_sum (f := fun i : Fin R.numAgents ↦
          if R.weights i₀ = R.weights i then (R.supply i : ℤ) else 0)
          (fun i _ ↦ by split_ifs <;> [exact Nat.cast_nonneg _; exact le_rfl]) (Finset.mem_univ i₀)
      have hpos : (0 : ℤ) < (R.supply i₀ : ℤ) := by exact_mod_cast R.supply_pos i₀
      linarith
  · rintro ⟨hnonneg, _⟩
    have hidx_nn : ∀ q : ℝ × ℝ, 0 ≤ setTypeIndex (maximizerFinset Φ f q) := fun q ↦ by
      by_cases h2d : IsTwoDimensional (maximizerFinset Φ f q)
      · exact (isNonnegTypeSet_iff _).mp
          (hnonneg _ ((mem_twoDimMaximizerFamily_iff hf).mpr ⟨h2d, q, rfl⟩))
      · rw [setTypeIndex_eq_zero_of_not_isTwoDimensional hΦ.le hf h2d]
    let posSlopes : Finset (ℝ × ℝ) :=
      (activeSlopes Φ f).filter fun q ↦ 0 < setTypeIndex (maximizerFinset Φ f q)
    let e : Fin posSlopes.card ≃ posSlopes := posSlopes.equivFin.symm
    let R : AssignmentRep :=
      { numAgents := posSlopes.card
        weights := fun i ↦ (e i).1
        supply := fun i ↦ (setTypeIndex (maximizerFinset Φ f (e i).1)).toNat
        supply_pos := fun i ↦ by have := (Finset.mem_filter.mp (e i).2).2; omega }
    have hRirr : R.IsIrreducible := by
      rw [AssignmentRep.isIrreducible_def]
      exact fun _ _ hij ↦ e.injective (Subtype.ext hij)
    have hΦR : (R.totalSupply : ℤ) = Φ := by
      rw [AssignmentRep.totalSupply_def, Nat.cast_sum]
      change (∑ i : Fin posSlopes.card,
        ((setTypeIndex (maximizerFinset Φ f (e i).1)).toNat : ℤ)) = Φ
      rw [Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hidx_nn _)]
      have h2 : (∑ i : Fin posSlopes.card, setTypeIndex (maximizerFinset Φ f (e i).1)) =
          ∑ q ∈ posSlopes, setTypeIndex (maximizerFinset Φ f q) := by
        rw [← Finset.sum_coe_sort posSlopes]; exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
      rw [h2]
      have h3 : (∑ q ∈ posSlopes, setTypeIndex (maximizerFinset Φ f q)) =
          ∑ q ∈ activeSlopes Φ f, setTypeIndex (maximizerFinset Φ f q) :=
        Finset.sum_subset (Finset.filter_subset _ _) fun q hq hnot ↦ by
          have := hidx_nn q
          have : ¬ (0 < setTypeIndex (maximizerFinset Φ f q)) := fun hp ↦
            hnot (Finset.mem_filter.mpr ⟨hq, hp⟩)
          omega
      rw [h3, sum_setTypeIndex_activeSlopes_eq hΦ.le hf]
    have hg_mc : IsMNaturalConcave Φ R.valuation := hΦR ▸ R.isMNaturalConcave_valuation
    have htype : ∀ q : ℝ × ℝ, setTypeIndex (maximizerFinset Φ f q) =
        setTypeIndex (maximizerFinset Φ R.valuation q) := fun q ↦ by
      have hRHS : maximizerFinset Φ R.valuation q =
          maximizerFinset (R.totalSupply : ℤ) R.valuation q := by rw [hΦR]
      rw [hRHS]
      by_cases hq : q ∈ posSlopes
      · let i₀ : Fin R.numAgents := e.symm ⟨q, hq⟩
        have hwi₀ : R.weights i₀ = q := by simp [R, i₀]
        rw [← hwi₀, R.setTypeIndex_maximizerFinset_of_isIrreducible hRirr i₀, hwi₀]
        change _ = ((setTypeIndex (maximizerFinset Φ f (e i₀).1)).toNat : ℤ)
        rw [show (e i₀).1 = q by simp [i₀]]
        exact (Int.toNat_of_nonneg (hidx_nn q)).symm
      · rw [R.setTypeIndex_maximizerFinset_eq_zero_of_forall_ne fun i heq ↦ by
          rw [heq] at hq; exact hq (e i).2]
        by_cases ha : q ∈ activeSlopes Φ f
        · have := hidx_nn q
          have : ¬ (0 < setTypeIndex (maximizerFinset Φ f q)) := fun hp ↦
            hq (Finset.mem_filter.mpr ⟨ha, hp⟩)
          omega
        · exact setTypeIndex_eq_zero_of_notMem_activeSlopes hΦ.le hf ha
    rw [isAssignmentValuation_def]
    exact ⟨R, hΦR, eq_on_triangleGrid_of_setTypeIndex_eq hΦ hf hg_mc hf0 R.valuation_zero htype⟩

end Papers.arxiv_2406_06152
