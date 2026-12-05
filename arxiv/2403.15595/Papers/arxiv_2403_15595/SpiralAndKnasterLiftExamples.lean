module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.MappingExamples

/-!
# Spiral Flap and Knaster Lift Examples (`\label{igualpenultimoejemplo}`, `main.tex` L765–767)

Formalizes the remaining two Section 3 and Section 4 mapping counterexamples from
`arXiv:2403.15595v1` under standard Lean axioms:

- **Spiral compactification flap (`SpiralFlap`, `main.tex`
  L638–640)**: attaches a closed flap `spiralArc × [0, 1]` along an arc `spiralArc ⊆ Circle` in
  the remainder of `SpiralCircle`; then `A = {(p, 0)} ∪ (spiralArc × [0, 1])` lies in
  `NBO₁(SpiralFlap)` with singleton connected component `C = {(p, 0)}`, yet `C ∉ NSC₁(SpiralFlap)`.
- **Knaster buckethandle inverse-limit lift (`KnasterLift`, `main.tex` L765–767)**: realizes
  `(KnasterBuckethandle × {0}) ∪ {(α(t), 1 - t) : t ∈ [0, 1)}` where `α` bijects `[0, 1)` onto
  the endpoint composant `composant KnasterBuckethandle knasterEndpoint`; then `knasterLiftProj` is
  a continuous surjection whose point preimage `{(z, 0)}` for `z` outside the endpoint composant
  lies in `NBO₁(KnasterLift)` while `{z} ∉ ⋃ n ≥ 1, NBO_n(KnasterBuckethandle)`.

## Source correspondence

- `arXiv:2403.15595v1`: Example `\label{igualpenultimoejemplo}` (`main.tex` L638–640) and
  Example `main.tex` L765–767.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace Topology

/-! ### Part 1: Spiral Circle Flap -/

section SpiralFlapExample

/-- Closed arc `Circle.exp '' [0, 1]` embedded into the circle remainder of `SpiralCircle`. -/
noncomputable def spiralArc : Set SpiralCircle :=
  spiralCircleRemainder '' (Circle.exp '' Icc (0 : ℝ) 1)

lemma spiralArc_def :
    spiralArc = spiralCircleRemainder '' (Circle.exp '' Icc (0 : ℝ) 1) := by rfl

lemma mem_spiralArc_iff {z : SpiralCircle} :
    z ∈ spiralArc ↔ ∃ θ ∈ Icc (0 : ℝ) 1, spiralCircleRemainder (Circle.exp θ) = z := by
  rw [spiralArc_def]; simp only [mem_image, exists_exists_and_eq_and]

private lemma injOn_circleExp_Icc : Set.InjOn Circle.exp (Icc (0 : ℝ) 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hEq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    have hcoe := congrArg (fun w : Circle ↦ (w : ℂ).im) hEq
    simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using hcoe
  have hpi : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
  exact Real.strictMonoOn_sin.injOn
    ⟨by linarith [hθ₁.1], hθ₁.2.trans hpi⟩ ⟨by linarith [hθ₂.1], hθ₂.2.trans hpi⟩ hsin

/-- Homeomorphism `unitInterval ≃ₜ spiralArc` witnessing that `spiralArc` is a topological arc. -/
noncomputable def spiralArcHomeomorph : unitInterval ≃ₜ spiralArc :=
  let f : unitInterval → spiralArc := fun t ↦
    ⟨spiralCircleRemainder (Circle.exp t.1), mem_spiralArc_iff.mpr ⟨t.1, t.2, rfl⟩⟩
  let e : unitInterval ≃ spiralArc := Equiv.ofBijective f
    ⟨fun t₁ t₂ h ↦ Subtype.ext <| injOn_circleExp_Icc t₁.2 t₂.2 <|
        injective_spiralCircleRemainder (congrArg Subtype.val h),
      fun ⟨_, hz⟩ ↦ let ⟨θ, hθ, hEq⟩ := mem_spiralArc_iff.mp hz
        ⟨⟨θ, hθ⟩, Subtype.ext hEq⟩⟩
  have hcont : Continuous e :=
    (spiralCircleRemainder.continuous.comp
      (Circle.exp.continuous.comp continuous_subtype_val)).subtype_mk _
  hcont.homeoOfEquivCompactToT2

@[simp, grind =] lemma spiralArcHomeomorph_coe (t : unitInterval) :
    (spiralArcHomeomorph t : SpiralCircle) = spiralCircleRemainder (Circle.exp t.1) := by
  rfl

theorem isContinuum_spiralArc : IsContinuum spiralArc := by
  have hEq : spiralArc = range fun t : unitInterval ↦ (spiralArcHomeomorph t : SpiralCircle) := by
    ext z
    simp only [mem_spiralArc_iff, mem_range, spiralArcHomeomorph_coe]
    exact ⟨fun ⟨θ, hθ, h⟩ ↦ ⟨⟨θ, hθ⟩, h⟩, fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩⟩
  rw [hEq]
  have hcont : Continuous fun t : unitInterval ↦ (spiralArcHomeomorph t : SpiralCircle) :=
    continuous_subtype_val.comp spiralArcHomeomorph.continuous
  exact ⟨⟨_, 0, rfl⟩, isCompact_range hcont, isConnected_range hcont⟩

theorem isClosed_spiralArc : IsClosed spiralArc := isContinuum_spiralArc.isClosed

theorem isArcSubset_spiralArc : IsArcSubset spiralArc := ⟨spiralArcHomeomorph.symm⟩

/-- Point `-1` on the circle remainder of `SpiralCircle`, outside `spiralArc`. -/
noncomputable def spiralBasePt : SpiralCircle := spiralCircleRemainder (-1)

lemma spiralBasePt_coe : (spiralBasePt : ℂ) = -1 := by
  rw [spiralBasePt, spiralCircleRemainder_coe]; rfl

theorem spiralBasePt_notMem_spiralArc : spiralBasePt ∉ spiralArc := by
  rw [mem_spiralArc_iff]
  rintro ⟨θ, hθ, hEq⟩
  have hcos : Real.cos θ = -1 := by
    have hre := congrArg (fun z : SpiralCircle ↦ (z : ℂ).re) hEq
    simpa [spiralBasePt_coe, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using hre
  have hsin : Real.sin θ = 0 := by
    have him := congrArg (fun z : SpiralCircle ↦ (z : ℂ).im) hEq
    simpa [spiralBasePt_coe, Circle.coe_exp, Complex.exp_ofReal_mul_I_im] using him
  rcases eq_or_lt_of_le hθ.1 with rfl | hpos
  · norm_num at hcos
  · have hlt : θ < Real.pi := lt_of_le_of_lt hθ.2 (by linarith [Real.two_le_pi])
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' hsin

/-- `SpiralCircle` with a closed flap `spiralArc × [0, 1]` attached along `spiralArc × {0}`. -/
abbrev SpiralFlap : Type := FlapSpace spiralArc

scoped instance instCompactSpaceSpiralFlap : CompactSpace SpiralFlap :=
  compactSpace_flapSpace isClosed_spiralArc

/-- The isolated basepoint `(spiralBasePt, 0)` of `SpiralFlap`. -/
noncomputable def spiralFlapBasePt : SpiralFlap :=
  ⟨(spiralBasePt, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩

@[simp, grind =] lemma spiralFlapBasePt_coe :
    (spiralFlapBasePt : SpiralCircle × unitInterval) = (spiralBasePt, 0) := by rfl

/-- The compact subset `{spiralFlapBasePt} ∪ (spiralArc × [0, 1])` in `SpiralFlap` for
`\label{igualpenultimoejemplo}`. -/
noncomputable def spiralFlapCompactWithBase : NonemptyCompacts SpiralFlap where
  carrier := {spiralFlapBasePt} ∪ {q : SpiralFlap | q.1.1 ∈ spiralArc}
  isCompact' := by
    rw [show {q : SpiralFlap | q.1.1 ∈ spiralArc} = flapProj spiralArc ⁻¹' spiralArc by
      ext q; simp]
    exact (isClosed_singleton.union
      (isClosed_spiralArc.preimage (flapProj spiralArc).continuous)).isCompact
  nonempty' := ⟨spiralFlapBasePt, Or.inl rfl⟩

@[simp] lemma coe_spiralFlapCompactWithBase :
    (spiralFlapCompactWithBase : Set SpiralFlap) =
      {spiralFlapBasePt} ∪ {q : SpiralFlap | q.1.1 ∈ spiralArc} := by
  simp [spiralFlapCompactWithBase]

private lemma isDegQo_compl_base_union_spiralArc :
    IsDegQo ↥(({spiralBasePt} ∪ spiralArc)ᶜ : Set SpiralCircle) 1 := by
  let B : Set SpiralCircle := {spiralBasePt} ∪ spiralArc
  have hBo : IsOpen (Bᶜ : Set SpiralCircle) :=
    (isClosed_singleton.union isClosed_spiralArc).isOpen_compl
  rw [isDegQo_subtype_iff_of_isOpen hBo]
  have hB_norm : ∀ z ∈ B, ‖(z : ℂ)‖ = 1 := fun z hz ↦ by
    rcases hz with rfl | hz
    · simp [spiralBasePt_coe]
    · obtain ⟨θ, -, rfl⟩ := mem_spiralArc_iff.mp hz; simp
  let b : SpiralCircle := spiralRay ⟨1, le_rfl⟩
  have hbB : b ∈ Bᶜ := fun hb ↦ by
    have h1 := hB_norm b hb
    have h2 : ‖(b : ℂ)‖ = 2 := by
      dsimp [b]; rw [spiralRay_coe, norm_spiralRayMap_of_pos zero_lt_one]; norm_num
    linarith
  refine ⟨{b}, singleton_nonempty b, finite_singleton b, singleton_subset_iff.mpr hbB,
    (ncard_singleton b).le, fun U hUo hUne _ ↦ ?_⟩
  obtain ⟨_, huU, t₀, hrt₀⟩ := denseRange_spiralRay.inter_open_nonempty U hUo hUne
  let T : ℝ := max (t₀.1 + 1) 2
  have hT2 : (2 : ℝ) ≤ T := le_max_right _ _
  have hTpos : 0 < T := by linarith
  have ht₀T : t₀.1 < T := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  let g : ℝ → SpiralCircle := fun r ↦ spiralRay ⟨max 1 r, le_max_left _ _⟩
  have hg_cont : Continuous g :=
    spiralRay.continuous.comp (Continuous.subtype_mk (continuous_const.max continuous_id) _)
  let D : Set SpiralCircle := g '' Icc 1 T
  have hD_cont : IsContinuum D :=
    ⟨⟨g 1, 1, ⟨le_rfl, by linarith⟩, rfl⟩, isCompact_Icc.image hg_cont,
      (isConnected_Icc (by linarith)).image g hg_cont.continuousOn⟩
  have hD_sub : D ⊆ Bᶜ := fun _ ⟨r, _, hEq⟩ hzB ↦ by
    have hgt : 1 < ‖(g r : ℂ)‖ := by
      have hm : g r ∈ range spiralRay := mem_range_self _
      rwa [range_spiralRay] at hm
    linarith [hEq ▸ hB_norm _ hzB]
  let W : Set SpiralCircle := {z : SpiralCircle | 1 + 1 / T < ‖(z : ℂ)‖}
  have hWo : IsOpen W := isOpen_lt continuous_const (continuous_norm.comp continuous_subtype_val)
  have hW_sub : W ⊆ D := fun z hzW ↦ by
    have hz1 : 1 < ‖(z : ℂ)‖ := lt_of_le_of_lt (by linarith [show 0 ≤ 1 / T by positivity]) hzW
    obtain ⟨t, rfl⟩ : z ∈ range spiralRay := by rw [range_spiralRay]; exact hz1
    have ht_pos : 0 < t.1 := lt_of_lt_of_le zero_lt_one t.2
    have hnorm : 1 + 1 / T < 1 + 1 / t.1 := by
      change 1 + 1 / T < ‖(spiralRay t : ℂ)‖ at hzW
      rwa [spiralRay_coe, norm_spiralRayMap_of_pos ht_pos] at hzW
    have htT : t.1 < T := (one_div_lt_one_div hTpos ht_pos).mp (by linarith)
    exact ⟨t.1, ⟨t.2, htT.le⟩, congrArg spiralRay (Subtype.ext (max_eq_right t.2))⟩
  have hb_int : b ∈ interior D := interior_maximal hW_sub hWo <| by
    change 1 + 1 / T < ‖(b : ℂ)‖
    rw [show ‖(b : ℂ)‖ = 2 by dsimp [b]; rw [spiralRay_coe,
      norm_spiralRayMap_of_pos zero_lt_one]; norm_num]
    have h1T : 1 / T ≤ 1 / 2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hT2
    linarith
  have hu_int : spiralRay t₀ ∈ interior D := interior_maximal hW_sub hWo <| by
    change 1 + 1 / T < ‖(spiralRay t₀ : ℂ)‖
    rw [spiralRay_coe, norm_spiralRayMap_of_pos (lt_of_lt_of_le zero_lt_one t₀.2)]
    linarith [(one_div_lt_one_div hTpos (lt_of_lt_of_le zero_lt_one t₀.2)).mpr ht₀T]
  exact ⟨D, hD_cont, hD_sub, ⟨b, rfl, hb_int⟩, ⟨spiralRay t₀, hu_int, hrt₀ ▸ huU⟩⟩

/-- In `SpiralFlap`, `spiralFlapBasePt` is a connected component of `spiralFlapCompactWithBase`,
`spiralFlapCompactWithBase ∈ NBO₁(SpiralFlap)`, and `{spiralFlapBasePt} ∉ NSC₁(SpiralFlap)`. -/
theorem spiralFlapCompactWithBase_component_nbo_notMem_nsc :
    connectedComponentIn (spiralFlapCompactWithBase : Set SpiralFlap) spiralFlapBasePt =
        {spiralFlapBasePt} ∧
      spiralFlapCompactWithBase ∈ nboHyperspace SpiralFlap 1 ∧
      ({spiralFlapBasePt} : NonemptyCompacts SpiralFlap) ∉ nscHyperspace SpiralFlap 1 := by
  have hcomp :
      connectedComponentIn (spiralFlapCompactWithBase : Set SpiralFlap) spiralFlapBasePt =
        {spiralFlapBasePt} := by
    rw [coe_spiralFlapCompactWithBase]
    exact isConnectedComponent_singleton_of_flap isClosed_spiralArc spiralBasePt
      spiralBasePt_notMem_spiralArc
  have hmem_base : ∀ q : SpiralFlap,
      q ∈ (spiralFlapCompactWithBase : Set SpiralFlap) ↔
        q = spiralFlapBasePt ∨ q.1.1 ∈ spiralArc := fun q ↦ by
    rw [coe_spiralFlapCompactWithBase]; rfl
  have he_hom : ↥((spiralFlapCompactWithBase : Set SpiralFlap)ᶜ) ≃ₜ
      ↥(({spiralBasePt} ∪ spiralArc)ᶜ : Set SpiralCircle) := {
    toFun q := ⟨q.1.1.1, fun hB ↦ q.2 <| by
      rw [hmem_base]
      rcases hB with hB | hS
      · have hqp : q.1.1.1 = spiralBasePt := mem_singleton_iff.mp hB
        exact Or.inl (Subtype.ext (Prod.ext hqp <|
          (mem_flapSpaceSet_iff.mp q.1.2).resolve_right (hqp.symm ▸ spiralBasePt_notMem_spiralArc)))
      · exact Or.inr hS⟩
    invFun y := ⟨⟨(y.1, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩, fun hA ↦ y.2 <| by
      rw [hmem_base] at hA
      rcases hA with hp0 | hS
      · exact Or.inl (congrArg (fun q : SpiralFlap ↦ q.1.1) hp0)
      · exact Or.inr hS⟩
    left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl <| by
      refine ((mem_flapSpaceSet_iff.mp q.1.2).resolve_right fun hS ↦ ?_).symm
      exact q.2 ((hmem_base q.1).mpr (Or.inr hS))))
    right_inv y := Subtype.ext rfl
    continuous_toFun :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun :=
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _ }
  have hA_nbo : spiralFlapCompactWithBase ∈ nboHyperspace SpiralFlap 1 :=
    mem_nboHyperspace_iff.mpr (Or.inr ((isDegQo_congr he_hom.symm).mp
      isDegQo_compl_base_union_spiralArc))
  refine ⟨hcomp, hA_nbo, fun hC_nsc ↦ ?_⟩
  have hCu : (({spiralFlapBasePt} : NonemptyCompacts SpiralFlap) : Set SpiralFlap) ≠ univ :=
    fun h ↦ by
      have hmem := h ▸ mem_univ (⟨(spiralRay ⟨1, le_rfl⟩, 0),
        mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩ : SpiralFlap)
      have hnorm := congrArg (fun q : SpiralFlap ↦ ‖(q.1.1 : ℂ)‖)
        (mem_singleton_iff.mp (NonemptyCompacts.coe_singleton spiralFlapBasePt ▸ hmem))
      rw [spiralFlapBasePt_coe, spiralBasePt_coe, spiralRay_coe,
        norm_spiralRayMap_of_pos zero_lt_one] at hnorm
      simp at hnorm
  have hQ6 := (isDegQ6_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl).mp
    ((mem_nscHyperspace_iff.mp hC_nsc).resolve_left hCu)
  let U₁ : Set SpiralFlap := {q : SpiralFlap | 1 < ‖(q.1.1 : ℂ)‖}
  let U₂ : Set SpiralFlap := {q : SpiralFlap | (0 : ℝ) < q.1.2.1}
  have hU₁o : IsOpen U₁ := isOpen_lt continuous_const (continuous_norm.comp
    (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
  have hU₂o : IsOpen U₂ := by
    rw [show U₂ = {q : SpiralFlap | q.1.1 ∈ (univ : Set SpiralCircle) ∧ (0 : ℝ) < q.1.2.1} by
      ext q; simp [U₂]]
    exact isOpen_flapInterior isOpen_univ
  have hU₁ne : U₁.Nonempty := ⟨⟨(spiralRay ⟨1, le_rfl⟩, 0),
    mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩, by
    change 1 < ‖(spiralRay ⟨1, le_rfl⟩ : ℂ)‖
    rw [spiralRay_coe, norm_spiralRayMap_of_pos zero_lt_one]; norm_num⟩
  have hU₂ne : U₂.Nonempty := ⟨⟨(spiralCircleRemainder 1, 1),
    mem_flapSpaceSet_iff.mpr (Or.inr (mem_spiralArc_iff.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩))⟩,
    by simp [U₂]⟩
  have hU₁P : U₁ ⊆ ({spiralFlapBasePt} : Set SpiralFlap)ᶜ := fun q hq hEq ↦ by
    have hnorm : 1 < ‖(spiralBasePt : ℂ)‖ := by
      simpa [U₁, mem_singleton_iff.mp hEq] using hq
    rw [spiralBasePt_coe, norm_neg, norm_one] at hnorm; linarith
  have hU₂P : U₂ ⊆ ({spiralFlapBasePt} : Set SpiralFlap)ᶜ := fun q hq hEq ↦ by
    simp [U₂, mem_singleton_iff.mp hEq] at hq
  obtain ⟨D, hDne, hDcpt, hDP, hDcard, hDhit⟩ := hQ6.2 ![U₁, U₂]
    (Fin.forall_fin_two.mpr ⟨⟨hU₁o, hU₁ne, hU₁P⟩, ⟨hU₂o, hU₂ne, hU₂P⟩⟩)
  have hDc : IsContinuum D := ⟨hDne, hDcpt, hDne,
    enatCard_connectedComponents_le_one_iff_isPreconnected.mp (by simpa using hDcard)⟩
  obtain ⟨q₁, hq₁D, hq₁U⟩ := hDhit 0
  obtain ⟨q₂, hq₂D, hq₂U⟩ := hDhit 1
  let πD : Set SpiralCircle := flapProj spiralArc '' D
  have hπDc : IsContinuum πD := hDc.image (flapProj spiralArc).continuous.continuousOn
  have hq₂_arc : q₂.1.1 ∈ spiralArc :=
    (mem_flapSpaceSet_iff.mp q₂.2).resolve_left (Subtype.coe_ne_coe.mp hq₂U.ne')
  obtain ⟨θ₂, -, hθ₂⟩ := mem_spiralArc_iff.mp hq₂_arc
  have hcirc : (πD ∩ {z : SpiralCircle | ‖(z : ℂ)‖ = 1}).Nonempty :=
    ⟨q₂.1.1, ⟨q₂, hq₂D, flapProj_apply _ _⟩, by rw [← hθ₂]; simp⟩
  have hray : (πD ∩ {z : SpiralCircle | 1 < ‖(z : ℂ)‖}).Nonempty :=
    ⟨q₁.1.1, ⟨q₁, hq₁D, flapProj_apply _ _⟩, hq₁U⟩
  have hbase_mem : spiralBasePt ∈ πD :=
    circle_subset_of_isContinuum_spiralCircle hπDc hcirc hray (by simp [spiralBasePt_coe])
  obtain ⟨q, hqD, hq_base⟩ := hbase_mem
  rw [flapProj_apply] at hq_base
  have hq_eq : q = spiralFlapBasePt := Subtype.ext (Prod.ext hq_base <|
    (mem_flapSpaceSet_iff.mp q.2).resolve_right
      (fun hS ↦ spiralBasePt_notMem_spiralArc (hq_base ▸ hS)))
  exact hDP hqD (hq_eq ▸ rfl)

/-- Existential witness for `\label{igualpenultimoejemplo}` in `SpiralFlap`. -/
theorem exists_spiralFlap_component_nbo_notMem_nsc :
    ∃ (A C : NonemptyCompacts SpiralFlap), (∃ x, (C : Set SpiralFlap) =
      connectedComponentIn (A : Set SpiralFlap) x) ∧
      A ∈ nboHyperspace SpiralFlap 1 ∧ C ∉ nscHyperspace SpiralFlap 1 := by
  obtain ⟨hcomp, hAnbo, hCnsc⟩ := spiralFlapCompactWithBase_component_nbo_notMem_nsc
  exact ⟨spiralFlapCompactWithBase, {spiralFlapBasePt},
    ⟨spiralFlapBasePt, by simpa using hcomp.symm⟩, hAnbo, hCnsc⟩

end SpiralFlapExample

/-! ### Part 2: Knaster Buckethandle Inverse-Limit Lift (`main.tex` L765–767) -/

section KnasterLiftExample

/-- Ambient subset `(KnasterBuckethandle × {0}) ∪ {(α(t), 1 - t) : t ∈ [0, 1)}` inside
`KnasterBuckethandle × unitInterval`. -/
def knasterLiftSet : Set (KnasterBuckethandle × unitInterval) :=
  {q | q.2 = 0 ∨ ∃ t : Ico (0 : ℝ) 1,
    q.1 = knasterEndpointComposantMap t ∧ (q.2 : ℝ) = 1 - t.1}

lemma knasterLiftSet_def : knasterLiftSet = {q : KnasterBuckethandle × unitInterval | q.2 = 0 ∨
    ∃ t : Ico (0 : ℝ) 1, q.1 = knasterEndpointComposantMap t ∧ (q.2 : ℝ) = 1 - t.1} := by rfl

@[simp, grind =] lemma mem_knasterLiftSet_iff {q : KnasterBuckethandle × unitInterval} :
    q ∈ knasterLiftSet ↔ q.2 = 0 ∨ ∃ t : Ico (0 : ℝ) 1,
      q.1 = knasterEndpointComposantMap t ∧ (q.2 : ℝ) = 1 - t.1 := by
  rw [knasterLiftSet_def]; rfl

/-- Continuum obtained by lifting the endpoint composant graph over `KnasterBuckethandle`. -/
abbrev KnasterLift : Type := ↥knasterLiftSet

/-- Graph embedding `t ↦ (α(t), 1 - t)` into `KnasterBuckethandle × unitInterval`. -/
noncomputable def knasterLiftGraph (t : Ico (0 : ℝ) 1) : KnasterBuckethandle × unitInterval :=
  (knasterEndpointComposantMap t, ⟨1 - t.1, sub_nonneg.mpr t.2.2.le, sub_le_self 1 t.2.1⟩)

@[simp, grind =] lemma knasterLiftGraph_fst (t : Ico (0 : ℝ) 1) :
    (knasterLiftGraph t).1 = knasterEndpointComposantMap t := by rfl

@[simp, grind =] lemma knasterLiftGraph_snd_coe (t : Ico (0 : ℝ) 1) :
    ((knasterLiftGraph t).2 : ℝ) = 1 - t.1 := by rfl

theorem continuous_knasterLiftGraph : Continuous knasterLiftGraph :=
  continuous_knasterEndpointComposantMap.prodMk
    ((continuous_const.sub continuous_subtype_val).subtype_mk _)

/-- Canonical parameterization `Ico 0 1 → KnasterLift` of the elevated composant ray. -/
noncomputable def knasterLiftRay (t : Ico (0 : ℝ) 1) : KnasterLift :=
  ⟨knasterLiftGraph t, mem_knasterLiftSet_iff.mpr (Or.inr ⟨t, rfl, rfl⟩)⟩

@[simp, grind =] lemma knasterLiftRay_coe (t : Ico (0 : ℝ) 1) :
    (knasterLiftRay t : KnasterBuckethandle × unitInterval) = knasterLiftGraph t := by rfl

theorem continuous_knasterLiftRay : Continuous knasterLiftRay :=
  continuous_knasterLiftGraph.subtype_mk _

theorem isClosed_knasterLiftSet : IsClosed knasterLiftSet := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨y, r⟩ hp
  by_cases hr0 : r = 0
  · exact mem_knasterLiftSet_iff.mpr (Or.inl hr0)
  have hr_pos : (0 : ℝ) < r.1 := lt_of_le_of_ne r.2.1 (Subtype.coe_ne_coe.mpr hr0).symm
  let δ : ℝ := r.1 / 2
  let T : ℝ := 1 - δ
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hT_lt : T < 1 := by dsimp [T]; linarith
  let slice : Icc (0 : ℝ) T → KnasterBuckethandle × unitInterval := fun s ↦
    knasterLiftGraph ⟨s.1, s.2.1, s.2.2.trans_lt hT_lt⟩
  have hslice_cont : Continuous slice := continuous_knasterLiftGraph.comp
    (Continuous.subtype_mk continuous_subtype_val _)
  let Kδ : Set (KnasterBuckethandle × unitInterval) := range slice
  have hKδ_cl : IsClosed Kδ := (isCompact_range hslice_cont).isClosed
  have hKδ_sub : Kδ ⊆ knasterLiftSet := by
    rintro _ ⟨s, rfl⟩
    exact mem_knasterLiftSet_iff.mpr (Or.inr ⟨⟨s.1, s.2.1, s.2.2.trans_lt hT_lt⟩, rfl, rfl⟩)
  have hsub : knasterLiftSet ∩ {q : KnasterBuckethandle × unitInterval | δ < (q.2 : ℝ)} ⊆ Kδ := by
    rintro q ⟨hq, hqδ⟩
    change δ < (q.2 : ℝ) at hqδ
    rcases mem_knasterLiftSet_iff.mp hq with h0 | ⟨t, hqt1, hqt2⟩
    · have : (q.2 : ℝ) = 0 := by rw [h0, Set.Icc.coe_zero]
      linarith
    · have htT : t.1 ≤ T := by dsimp [T]; linarith
      refine ⟨⟨t.1, t.2.1, htT⟩, Prod.ext hqt1.symm (Subtype.ext hqt2.symm)⟩
  have hmem_cl : (y, r) ∈ closure (knasterLiftSet ∩ {q | δ < (q.2 : ℝ)}) := by
    rw [mem_closure_iff]
    intro U hUo hyU
    have hUo' : IsOpen (U ∩ {q : KnasterBuckethandle × unitInterval | δ < (q.2 : ℝ)}) :=
      hUo.inter (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    obtain ⟨w, ⟨hwU, hwδ⟩, hw_mem⟩ := mem_closure_iff.mp hp _ hUo' ⟨hyU, show δ < r.1 by
      dsimp [δ]; linarith⟩
    exact ⟨w, hwU, hw_mem, hwδ⟩
  exact hKδ_sub (hKδ_cl.closure_subset_iff.mpr hsub hmem_cl)

theorem isCompact_knasterLiftSet : IsCompact knasterLiftSet :=
  isClosed_knasterLiftSet.isCompact

instance instCompactSpaceKnasterLift : CompactSpace KnasterLift :=
  isCompact_iff_compactSpace.mp isCompact_knasterLiftSet

private lemma triangleWave_add_two_mul_nat (s : ℝ) (k : ℕ) :
    triangleWave (s + 2 * (k : ℝ)) = triangleWave s := Subtype.ext <| by
  rw [triangleWave_coe, triangleWave_coe,
    show Real.pi * (s + 2 * (k : ℝ)) = Real.pi * s + k * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi]

private lemma eq_of_le_knaster_lift {x y : KnasterBuckethandle} {i N : ℕ} (hiN : i ≤ N)
    (h : x.1 N = y.1 N) : x.1 i = y.1 i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hiN
  induction d with
  | zero => simpa using h
  | succ d ih =>
    exact ih (by omega) <| by
      rw [← mem_knasterBuckethandleSet_iff.mp x.2 (i + d),
        ← mem_knasterBuckethandleSet_iff.mp y.2 (i + d),
        show i + d + 1 = i + (d + 1) by omega, h]

private lemma exists_coord_sub_knaster_lift {V : Set KnasterBuckethandle} (hVo : IsOpen V)
    {z : KnasterBuckethandle} (hz : z ∈ V) :
    ∃ N : ℕ, ∀ L ≥ N, {x : KnasterBuckethandle | x.1 L = z.1 L} ⊆ V := by
  obtain ⟨O, hO_op, rfl⟩ := isOpen_induced_iff.mp hVo
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hO_op z.1 hz
  exact ⟨I.sup id, fun L hL x hx ↦ hpi fun i hi ↦
    eq_of_le_knaster_lift ((Finset.le_sup (f := id) hi).trans hL) hx ▸ (hu i hi).2⟩

theorem knasterLiftSet_subset_closure_range_graph :
    knasterLiftSet ⊆ closure (range knasterLiftGraph) := by
  rintro ⟨y, r⟩ hyr
  rcases mem_knasterLiftSet_iff.mp hyr with rfl | ⟨t, rfl, hr⟩
  · rw [mem_closure_iff]
    intro W hWo hyW
    obtain ⟨V, J, hVo, hJo, hyV, h0J, hVJ_W⟩ := isOpen_prod_iff.mp hWo y 0 hyW
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hJo 0 h0J
    obtain ⟨N, hN⟩ := exists_coord_sub_knaster_lift hVo hyV
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * ε))
    let s : ℝ := (2 : ℝ) ^ N * ((y.1 N : ℝ) + 2 * (k : ℝ))
    have hs_nonneg : 0 ≤ s := mul_nonneg (by positivity) (add_nonneg (y.1 N).2.1 (by positivity))
    have h2N_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
    have h2k_gt : 1 / ε < 2 * (k : ℝ) := by
      have := (div_lt_iff₀ (show (0 : ℝ) < 2 * ε by positivity)).mp hk
      exact (div_lt_iff₀ hε_pos).mpr (by linarith)
    have hs_gt : 1 / ε < s := by
      have h1 : (y.1 N : ℝ) + 2 * (k : ℝ) ≤ s := by
        dsimp [s]; exact le_mul_of_one_le_left (add_nonneg (y.1 N).2.1 (by positivity)) h2N_ge
      linarith [(y.1 N).2.1]
    let t : Ico (0 : ℝ) 1 := ⟨s / (1 + s), div_nonneg hs_nonneg (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩
    have ht_frac : t.1 / (1 - t.1) = s := by
      have hden : 1 + s ≠ 0 := by linarith
      dsimp [t]; field_simp; ring
    have hcomp_eq : knasterEndpointComposantMap t = knasterRay ⟨s, hs_nonneg⟩ := by
      rw [knasterEndpointComposantMap_apply]
      exact congrArg knasterRay (Subtype.ext ht_frac)
    have hxV : knasterEndpointComposantMap t ∈ V := by
      rw [hcomp_eq]
      refine hN N le_rfl (Subtype.ext ?_)
      rw [knasterRay_coe_apply]
      dsimp [s]
      rw [mul_div_cancel_left₀ _ (by positivity), triangleWave_add_two_mul_nat]
      exact triangleWave_of_mem_Icc (y.1 N).2
    have hxJ : (⟨1 - t.1, sub_nonneg.mpr t.2.2.le, sub_le_self 1 t.2.1⟩ : unitInterval) ∈ J := by
      refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      change |1 - t.1 - 0| < ε
      have h1t : 1 - t.1 = 1 / (1 + s) := by
        have hden : 1 + s ≠ 0 := by linarith
        dsimp [t]; field_simp; ring
      rw [sub_zero, h1t, abs_of_pos (by positivity)]
      have h1s : 1 / ε < 1 + s := by linarith
      exact (div_lt_iff₀ (show (0 : ℝ) < 1 + s by linarith)).mpr
        (by have := (div_lt_iff₀ hε_pos).mp h1s; linarith)
    exact ⟨knasterLiftGraph t, hVJ_W ⟨hxV, hxJ⟩, mem_range_self t⟩
  · exact subset_closure ⟨t, Prod.ext rfl (Subtype.ext hr.symm)⟩

theorem isConnected_knasterLiftSet : IsConnected knasterLiftSet := by
  have : ConnectedSpace (Ico (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.mp (isConnected_Ico zero_lt_one)
  exact (isConnected_range continuous_knasterLiftGraph).subset_closure
    (range_subset_iff.mpr fun t ↦ (knasterLiftRay t).2) knasterLiftSet_subset_closure_range_graph

instance instConnectedSpaceKnasterLift : ConnectedSpace KnasterLift :=
  isConnected_iff_connectedSpace.mp isConnected_knasterLiftSet

instance instNontrivialKnasterLift : Nontrivial KnasterLift :=
  ⟨⟨⟨(knasterEndpoint, 0), mem_knasterLiftSet_iff.mpr (Or.inl rfl)⟩,
    knasterLiftRay ⟨0, le_rfl, zero_lt_one⟩, fun h ↦ by
      have h0 := congrArg (fun q : KnasterLift ↦ (q.1.2 : ℝ)) h
      simp only [knasterLiftRay_coe, knasterLiftGraph_snd_coe, Set.Icc.coe_zero, sub_zero] at h0
      norm_num at h0⟩⟩

theorem denseRange_knasterLiftRay : DenseRange knasterLiftRay := by
  intro q
  rw [mem_closure_iff]
  intro U hUo hqU
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  obtain ⟨_, hV, t, rfl⟩ :=
    mem_closure_iff.mp (knasterLiftSet_subset_closure_range_graph q.2) V hVo hqU
  exact ⟨knasterLiftRay t, hV, mem_range_self t⟩

/-- First-coordinate projection `KnasterLift → KnasterBuckethandle`. -/
def knasterLiftProj : C(KnasterLift, KnasterBuckethandle) :=
  ⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtype_val⟩

@[simp, grind =] lemma knasterLiftProj_apply (q : KnasterLift) : knasterLiftProj q = q.1.1 := by rfl

theorem surjective_knasterLiftProj : Function.Surjective knasterLiftProj := fun y ↦
  ⟨⟨(y, 0), mem_knasterLiftSet_iff.mpr (Or.inl rfl)⟩, rfl⟩

/-- For any point `z` outside the endpoint composant of `KnasterBuckethandle`,
`knasterLiftProj ⁻¹' {z} = {(z, 0)} ∈ NBO₁(KnasterLift)` while
`{z} ∉ ⋃ n ≥ 1, NBO_n(KnasterBuckethandle)` (`main.tex` L765–767). -/
theorem knasterLift_preimage_nbo_notMem_iUnion_nbo {z : KnasterBuckethandle}
    (hz : z ∉ composant KnasterBuckethandle knasterEndpoint) :
    let z₀ : KnasterLift := ⟨(z, 0), mem_knasterLiftSet_iff.mpr (Or.inl rfl)⟩
    knasterLiftProj ⁻¹' {z} = {z₀} ∧
      ({z₀} : NonemptyCompacts KnasterLift) ∈ nboHyperspace KnasterLift 1 ∧
      ({z} : NonemptyCompacts KnasterBuckethandle) ∉
        ⋃ (n : ℕ) (_ : 1 ≤ n), nboHyperspace KnasterBuckethandle n := by
  intro z₀
  have hz_not : z ∉ range knasterEndpointComposantMap := by
    rwa [range_knasterEndpointComposantMap]
  have hfib : knasterLiftProj ⁻¹' {z} = {z₀} := by
    ext q
    simp only [mem_preimage, knasterLiftProj_apply, mem_singleton_iff]
    refine ⟨fun hq ↦ Subtype.ext (Prod.ext hq ?_), fun hq ↦ by rw [hq]⟩
    exact (mem_knasterLiftSet_iff.mp q.2).resolve_right
      fun ⟨t, hqt, _⟩ ↦ hz_not ⟨t, (hq ▸ hqt).symm⟩
  let p₀ : KnasterLift := knasterLiftRay ⟨0, le_rfl, zero_lt_one⟩
  have hp₀_ne : p₀ ∈ ({z₀}ᶜ : Set KnasterLift) := fun h ↦ by
    have h0 := congrArg (fun q : KnasterLift ↦ (q.1.2 : ℝ)) (mem_singleton_iff.mp h)
    simp only [p₀, knasterLiftRay_coe, knasterLiftGraph_snd_coe, sub_zero, z₀] at h0
    norm_num at h0
  have hnbo : ({z₀} : NonemptyCompacts KnasterLift) ∈ nboHyperspace KnasterLift 1 := by
    refine mem_nboHyperspace_iff.mpr (Or.inr
      ((isDegQo_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl).mpr
        ⟨{p₀}, singleton_nonempty p₀, finite_singleton p₀,
          singleton_subset_iff.mpr hp₀_ne, (ncard_singleton p₀).le,
          fun U hUo hUne _ ↦ ?_⟩))
    obtain ⟨_, huU, t₀, rfl⟩ := denseRange_knasterLiftRay.inter_open_nonempty U hUo hUne
    let T : ℝ := (t₀.1 + 1) / 2
    have hT0 : 0 ≤ T := by dsimp [T]; linarith [t₀.2.1]
    have hT1 : T < 1 := by dsimp [T]; linarith [t₀.2.2]
    have ht₀T : t₀.1 < T := by dsimp [T]; linarith [t₀.2.2]
    let g : ℝ → KnasterLift := fun s ↦
      knasterLiftRay ⟨min (max 0 s) T, le_min (le_max_left _ _) hT0,
        (min_le_right _ _).trans_lt hT1⟩
    have hg_cont : Continuous g := continuous_knasterLiftRay.comp
      (Continuous.subtype_mk ((continuous_const.max continuous_id).min continuous_const) _)
    let D : Set KnasterLift := g '' Icc 0 T
    have hD_cont : IsContinuum D :=
      ⟨⟨g 0, 0, ⟨le_rfl, hT0⟩, rfl⟩, isCompact_Icc.image hg_cont,
        (isConnected_Icc hT0).image g hg_cont.continuousOn⟩
    have hD_sub : D ⊆ ({z₀}ᶜ : Set KnasterLift) := by
      rintro _ ⟨s, -, rfl⟩ hEq
      have h0 := congrArg (fun q : KnasterLift ↦ (q.1.2 : ℝ)) (mem_singleton_iff.mp hEq)
      simp only [g, knasterLiftRay_coe, knasterLiftGraph_snd_coe, Set.Icc.coe_zero, z₀] at h0
      have hle : min (max 0 s) T ≤ T := min_le_right _ _
      linarith
    let V : Set KnasterLift := {q : KnasterLift | 1 - T < (q.1.2 : ℝ)}
    have hVo : IsOpen V := isOpen_lt continuous_const
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hV_sub : V ⊆ D := fun q hq ↦ by
      change 1 - T < (q.1.2 : ℝ) at hq
      have hq_pos : (0 : ℝ) < (q.1.2 : ℝ) := by linarith
      obtain ⟨t, hqt1, hqt2⟩ := (mem_knasterLiftSet_iff.mp q.2).resolve_left
        (Subtype.coe_ne_coe.mp hq_pos.ne')
      have htT : t.1 < T := by linarith
      have ht_eq : (⟨min (max 0 t.1) T, le_min (le_max_left _ _) hT0,
          (min_le_right _ _).trans_lt hT1⟩ : Ico (0 : ℝ) 1) = t :=
        Subtype.ext (by dsimp only; rw [max_eq_right t.2.1, min_eq_left htT.le])
      refine ⟨t.1, ⟨t.2.1, htT.le⟩, Subtype.ext (Prod.ext ?_ (Subtype.ext ?_))⟩
      · dsimp only [g]
        rw [knasterLiftRay_coe, knasterLiftGraph_fst, ht_eq, hqt1]
      · simp only [g, knasterLiftRay_coe, knasterLiftGraph_snd_coe]
        rw [max_eq_right t.2.1, min_eq_left htT.le, hqt2]
    have hp₀_int : p₀ ∈ interior D := interior_maximal hV_sub hVo <| by
      change 1 - T < (p₀.1.2 : ℝ)
      simp only [p₀, knasterLiftRay_coe, knasterLiftGraph_snd_coe, sub_zero]
      linarith [t₀.2.1, show (0 : ℝ) < T by dsimp [T]; linarith [t₀.2.1]]
    have hu_int : knasterLiftRay t₀ ∈ interior D := interior_maximal hV_sub hVo <| by
      change 1 - T < ((knasterLiftRay t₀).1.2 : ℝ)
      simp only [knasterLiftRay_coe, knasterLiftGraph_snd_coe]
      linarith
    exact ⟨D, hD_cont, hD_sub, ⟨p₀, rfl, hp₀_int⟩, ⟨knasterLiftRay t₀, hu_int, huU⟩⟩
  refine ⟨hfib, hnbo, fun hmem ↦ ?_⟩
  obtain ⟨n, -, hnbo_z⟩ := mem_iUnion₂.mp hmem
  rw [nboHyperspace_eq_singleton_top_of_isIndecomposableSpace
    isIndecomposableSpace_knasterBuckethandle n, mem_singleton_iff] at hnbo_z
  obtain ⟨w, hw⟩ := exists_ne z
  have hmem_univ : w ∈ ({z} : Set KnasterBuckethandle) := by
    rw [← NonemptyCompacts.coe_singleton, hnbo_z, NonemptyCompacts.coe_top]
    exact mem_univ w
  exact hw (mem_singleton_iff.mp hmem_univ)

/-- Existential witness for the Knaster buckethandle inverse-limit lift (`main.tex` L765–767). -/
theorem exists_knasterLift_nbo_counterexample :
    Function.Surjective knasterLiftProj ∧
      ∃ z : KnasterBuckethandle,
        (∀ A : NonemptyCompacts KnasterLift,
          (A : Set KnasterLift) = knasterLiftProj ⁻¹' {z} →
            A ∈ nboHyperspace KnasterLift 1) ∧
        ({z} : NonemptyCompacts KnasterBuckethandle) ∉
          ⋃ (n : ℕ) (_ : 1 ≤ n), nboHyperspace KnasterBuckethandle n := by
  obtain ⟨z, hz⟩ := exists_notMem_composant_of_isIndecomposableSpace
    isIndecomposableSpace_knasterBuckethandle knasterEndpoint
  obtain ⟨hfib, hnbo, hnot⟩ := knasterLift_preimage_nbo_notMem_iUnion_nbo hz
  refine ⟨surjective_knasterLiftProj, z, fun A hA ↦ ?_, hnot⟩
  have hEq : A = ({⟨(z, 0), mem_knasterLiftSet_iff.mpr (Or.inl rfl)⟩} :
      NonemptyCompacts KnasterLift) := SetLike.coe_injective (hA.trans hfib)
  exact hEq ▸ hnbo

end KnasterLiftExample

end Papers.arxiv_2403_15595
