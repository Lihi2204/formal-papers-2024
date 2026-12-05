module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v1),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08456.TetraBasics

/-!
# Max-`V_i` Reduction and Sub-Region Decomposition for the Standard Tetrahedron

This module establishes the probabilistic reduction for Section 4.2 of Marckert and Morin,
*The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor* (`arXiv:2411.08456v1`,
`arkiv_version.tex:1002-1014`):

- The conditioned top-face probability `Q_tetra_cond n` (`Q'_T(1, n - 1)`).
- The identity `Q_stdTetra_eq_cond`: `Q stdTetra stdTetraFloor n = Q_tetra_cond n` for `n ≥ 1`,
  proved by conditioning on the unique index maximizing the relative height
  `V_i = Z_i / h(X_i, Y_i)` and applying vertical scaling `(X, Y, Z) ↦ (X, Y, Z / V_{i*})`.
- The product-measure splitting lemma `measure_pi_split_subregions` for independent uniform
  points in `stdTetra` partitioned across two measurable sub-regions `S₁, S₂ ⊆ stdTetra`.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Max-`V_i` reduction `Q_T(n) = Q'_T(1, n - 1)` (`arkiv_version.tex:1002-1014`) -/

/-- The conditioned probability `Q'_T(1, n - 1)` with one point `π_t(x, y)` on the top face
distributed with density `h(x, y) dx dy` on `Δ_2`, and `n - 1` i.i.d. uniform points in `T`. -/
noncomputable def Q_tetra_cond (n : ℕ) : ℝ :=
  ∫ p in tetraBase2D, tetraTopHeight p.1 p.2 *
    (Measure.pi (fun _ : Fin (n - 1) => uniformMeasureOn stdTetra)).real
      {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj p.1 p.2) u)}

theorem Q_tetra_cond_def (n : ℕ) :
    Q_tetra_cond n =
      ∫ p in tetraBase2D, tetraTopHeight p.1 p.2 *
        (Measure.pi (fun _ : Fin (n - 1) => uniformMeasureOn stdTetra)).real
          {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj p.1 p.2) u)} := by
  rfl

private theorem inConvexPositionWithFloor_comp_affineEquiv {d n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    (F_emb : Set (EuclideanSpace ℝ (Fin d))) (u : Fin n → EuclideanSpace ℝ (Fin d)) :
    InConvexPositionWithFloor (Φ '' F_emb) (fun i => Φ (u i)) ↔
      InConvexPositionWithFloor F_emb u := by
  simp only [inConvexPositionWithFloor_def]
  refine forall_congr' fun i => ?_
  have hrange : Set.range (fun j => Φ (u j)) ∪ Φ '' F_emb = Φ '' (Set.range u ∪ F_emb) := by
    ext y; simp [Set.image_union]
  rw [hrange]
  have hch : convexHull ℝ (Φ '' (Set.range u ∪ F_emb)) =
      Φ '' convexHull ℝ (Set.range u ∪ F_emb) :=
    (Φ.toAffineMap.image_convexHull (Set.range u ∪ F_emb)).symm
  rw [hch]
  have hfr : frontier (Φ '' convexHull ℝ (Set.range u ∪ F_emb)) =
      Φ '' frontier (convexHull ℝ (Set.range u ∪ F_emb)) :=
    (Φ.toContinuousAffineEquiv.toHomeomorph.image_frontier _).symm
  rw [hfr, Φ.injective.mem_set_image]

private theorem inConvexPositionWithFloor_comp_equiv {E : Type*} [TopologicalSpace E]
    [AddCommMonoid E] [Module ℝ E] {n m : ℕ} (F_emb : Set E) (e : Fin n ≃ Fin m)
    (u : Fin m → E) :
    InConvexPositionWithFloor F_emb (u ∘ e) ↔ InConvexPositionWithFloor F_emb u := by
  simp only [inConvexPositionWithFloor_def]
  have hrange : Set.range (u ∘ e) = Set.range u := by
    ext y
    exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩
  rw [hrange]
  exact ⟨fun h j => by simpa using h (e.symm j), fun h i => h (e i)⟩

private noncomputable def vertScaleEquiv {r : ℝ} (hr : r ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearEquiv.ofLinearMap
    { toFun := fun p => WithLp.toLp 2 ![p 0, p 1, r⁻¹ * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [mul_left_comm] }
    { toFun := fun p => WithLp.toLp 2 ![p 0, p 1, r * p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun c p => by ext i; fin_cases i <;> simp [mul_left_comm] }
    (by ext p i; fin_cases i <;> simp [hr])
    (by ext p i; fin_cases i <;> simp [hr])).toAffineEquiv

private theorem vertScaleEquiv_apply {r : ℝ} (hr : r ≠ 0) (p : EuclideanSpace ℝ (Fin 3)) :
    vertScaleEquiv hr p = WithLp.toLp 2 ![p 0, p 1, r⁻¹ * p 2] := by rfl

private theorem vertScaleEquiv_image_stdTetraFloor {r : ℝ} (hr : r ≠ 0) :
    vertScaleEquiv hr '' stdTetraFloor = stdTetraFloor := by
  ext p
  simp only [Set.mem_image, stdTetraFloor_eq_set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, ⟨hq0, hq1, hq01, hq2⟩, rfl⟩
    simp [vertScaleEquiv_apply, hq0, hq1, hq01, hq2]
  · rintro ⟨hp0, hp1, hp01, hp2⟩
    refine ⟨p, ⟨hp0, hp1, hp01, hp2⟩, ?_⟩
    ext i
    fin_cases i <;> simp [vertScaleEquiv_apply, hp2]

private theorem vertScaleEquiv_tetraParam {r : ℝ} (hr : r ≠ 0) (q : ℝ × ℝ) (v : ℝ) :
    vertScaleEquiv hr (tetraParam (q, v)) = tetraParam (q, v / r) := by
  ext i
  fin_cases i
  · simp [vertScaleEquiv_apply, tetraParam_def]
  · simp [vertScaleEquiv_apply, tetraParam_def]
  · simp only [vertScaleEquiv_apply, tetraParam_def]
    change r⁻¹ * (v * tetraTopHeight q.1 q.2) = v / r * tetraTopHeight q.1 q.2
    ring

private theorem map_div_unitInterval_restrict {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    Measure.map (fun v : ℝ => v / r) (unitIntervalMeasure.restrict (Set.Iio r)) =
      ENNReal.ofReal r • unitIntervalMeasure := by
  have h1 : unitIntervalMeasure.restrict (Set.Iio r) = volume.restrict (Set.Ico (0 : ℝ) r) := by
    rw [unitIntervalMeasure_def, Measure.restrict_restrict measurableSet_Iio]
    congr 1
    ext v
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · rintro ⟨hv, hv0, _⟩; exact ⟨hv0, hv⟩
    · rintro ⟨hv0, hv⟩; exact ⟨hv, hv0, le_trans (le_of_lt hv) hr1⟩
  rw [h1]
  ext s hs
  have hm : Measurable fun v : ℝ => v / r := by fun_prop
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs),
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, unitIntervalMeasure_def,
    Measure.restrict_apply hs]
  have hpre : (fun v : ℝ => v / r) ⁻¹' s ∩ Set.Ico (0 : ℝ) r =
      (fun v : ℝ => r⁻¹ • v) ⁻¹' (s ∩ Set.Ico (0 : ℝ) 1) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico, smul_eq_mul, div_eq_inv_mul]
    constructor
    · rintro ⟨hv1, hv0, hvr⟩
      refine ⟨hv1, by positivity, ?_⟩
      calc r⁻¹ * v < r⁻¹ * r := mul_lt_mul_of_pos_left hvr (inv_pos.mpr hr0)
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hr0)
    · rintro ⟨hv1, hv0, hvr⟩
      refine ⟨hv1, ?_, ?_⟩
      · nlinarith [inv_pos.mpr hr0]
      · have h := mul_lt_mul_of_pos_left hvr hr0
        rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr0), one_mul, mul_one] at h
  rw [hpre, Measure.addHaar_preimage_smul volume (inv_ne_zero (ne_of_gt hr0))]
  simp only [Module.finrank_self, pow_one, inv_inv, abs_of_pos hr0]
  congr 1
  have hdiff : volume ((s ∩ Set.Icc (0 : ℝ) 1) \ (s ∩ Set.Ico (0 : ℝ) 1)) = 0 := by
    refine measure_mono_null ?_ (by simp : volume ({1} : Set ℝ) = 0)
    intro x hx
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ico, Set.mem_singleton_iff]
      at hx ⊢
    by_contra hne
    exact hx.2 ⟨hx.1.1, hx.1.2.1, lt_of_le_of_ne hx.1.2.2 hne⟩
  have hae : s ∩ Set.Ico (0 : ℝ) 1 =ᵐ[volume] s ∩ Set.Icc (0 : ℝ) 1 := by
    rw [ae_eq_set]
    exact ⟨by simp [Set.sdiff_eq_empty.mpr
      (Set.inter_subset_inter_right s Set.Ico_subset_Icc_self)], hdiff⟩
  exact measure_congr hae

private theorem measure_pi_smul_const {m : ℕ} {α : Type*} [MeasurableSpace α]
    (ρ : Measure α) [IsProbabilityMeasure ρ] (c : ℝ≥0∞) (hc : c ≠ ∞) :
    Measure.pi (fun _ : Fin m => c • ρ) = c ^ m • Measure.pi (fun _ : Fin m => ρ) := by
  have : ∀ _ : Fin m, IsFiniteMeasure (c • ρ) := fun _ =>
    ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]; exact hc.lt_top⟩
  refine Measure.pi_eq fun s hs => ?_
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Max-`V_i` reduction (`arkiv_version.tex:1002-1014`): for every `n ≥ 1`,
`Q_T(n) = Q'_T(1, n - 1)`. -/
theorem Q_stdTetra_eq_cond {n : ℕ} (hn : 1 ≤ n) :
    Q stdTetra stdTetraFloor n = Q_tetra_cond n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : IsProbabilityMeasure tetraBaseMeasure := isProbabilityMeasure_tetraBaseMeasure
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  have : IsProbabilityMeasure (uniformMeasureOn stdTetra) :=
    isProbabilityMeasure_uniformMeasureOn (by rw [volume_stdTetra]; exact one_ne_zero)
      (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)
  let μ₀ := tetraBaseMeasure
  let ν := unitIntervalMeasure
  let ρ : Measure ((ℝ × ℝ) × ℝ) := μ₀.prod ν
  let μT : Measure (EuclideanSpace ℝ (Fin 3)) := uniformMeasureOn stdTetra
  have hmapT : Measure.map tetraParam ρ = μT := by
    simp only [μT, uniformMeasureOn_of_volume_eq_one volume_stdTetra]
    exact map_tetraParam
  let E_cp : Set (Fin (m + 1) → EuclideanSpace ℝ (Fin 3)) :=
    {u | InConvexPositionWithFloor stdTetraFloor u}
  have hE_meas : MeasurableSet E_cp :=
    (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 3) isCompact_stdTetraFloor).measurableSet
  have hlift_meas : Measurable (fun w : Fin (m + 1) → (ℝ × ℝ) × ℝ =>
      fun i : Fin (m + 1) => tetraParam (w i)) :=
    Measurable.of_eval fun i => continuous_tetraParam.measurable.comp (measurable_pi_apply i)
  let A : Set (Fin (m + 1) → (ℝ × ℝ) × ℝ) :=
    {w | InConvexPositionWithFloor stdTetraFloor (fun i => tetraParam (w i))}
  have hA_meas : MeasurableSet A := hlift_meas hE_meas
  have hQ_eq_A :
      Q stdTetra stdTetraFloor (m + 1) = (Measure.pi (fun _ : Fin (m + 1) => ρ)).real A := by
    rw [Q_def, Measure.real, Measure.real]
    congr 1
    have hpi : Measure.map (fun w : Fin (m + 1) → (ℝ × ℝ) × ℝ => fun i => tetraParam (w i))
        (Measure.pi (fun _ : Fin (m + 1) => ρ)) = Measure.pi (fun _ : Fin (m + 1) => μT) := by
      have : ∀ _ : Fin (m + 1), SigmaFinite (Measure.map tetraParam ρ) := by
        intro _; rw [hmapT]; infer_instance
      rw [Measure.pi_map_pi (fun _ => continuous_tetraParam.measurable.aemeasurable)]
      congr 1; funext _; exact hmapT
    rw [← hpi, Measure.map_apply hlift_meas hE_meas]
    rfl
  let M : Fin (m + 1) → Set (Fin (m + 1) → (ℝ × ℝ) × ℝ) := fun k =>
    {w | ∀ j : Fin (m + 1), j ≠ k → (w j).2 < (w k).2}
  have hM_meas : ∀ k, MeasurableSet (M k) := by
    intro k
    have heq : M k = ⋂ j : Fin (m + 1), ⋂ (_ : j ≠ k),
        {w : Fin (m + 1) → (ℝ × ℝ) × ℝ | (w j).2 < (w k).2} := by
      ext w; simp [M]
    rw [heq]
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_lt (measurable_snd.comp (measurable_pi_apply j))
      (measurable_snd.comp (measurable_pi_apply k))
  have hM_disj : Pairwise (Function.onFun Disjoint fun k => A ∩ M k) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    have h1 := hw1.2 k₂ hne.symm
    have h2 := hw2.2 k₁ hne
    linarith
  have hdiag_null : ∀ i j : Fin (m + 1), i ≠ j →
      (Measure.pi (fun _ : Fin (m + 1) => ρ)) {w | (w i).2 = (w j).2} = 0 := by
    intro i j hij
    have hsing : ∀ x : ℝ, ν {x} = 0 := by
      intro x
      rw [show ν = volume.restrict (Set.Icc (0 : ℝ) 1) from unitIntervalMeasure_def,
        Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left (by simp : volume ({x} : Set ℝ) = 0)
    let proj : (Fin (m + 1) → (ℝ × ℝ) × ℝ) → ℝ × ℝ := fun w => ((w i).2, (w j).2)
    have hproj_meas : Measurable proj :=
      (measurable_snd.comp (measurable_pi_apply i)).prodMk
        (measurable_snd.comp (measurable_pi_apply j))
    have hmap_proj : Measure.map proj (Measure.pi (fun _ : Fin (m + 1) => ρ)) = ν.prod ν := by
      let p_eq : Fin (m + 1) → Prop := fun k => k = i
      have hmp_split := measurePreserving_piEquivPiSubtypeProd
        (fun _ : Fin (m + 1) => ρ) p_eq
      let f1 : ({k : Fin (m + 1) // p_eq k} → (ℝ × ℝ) × ℝ) → ℝ := fun f => (f ⟨i, rfl⟩).2
      let f2 : ({k : Fin (m + 1) // ¬ p_eq k} → (ℝ × ℝ) × ℝ) → ℝ := fun f => (f ⟨j, hij.symm⟩).2
      have hf1_meas : Measurable f1 := by dsimp only [f1]; fun_prop
      have hf2_meas : Measurable f2 := by dsimp only [f2]; fun_prop
      have heq_proj : proj = Prod.map f1 f2 ∘
          (MeasurableEquiv.piEquivPiSubtypeProd (fun _ => (ℝ × ℝ) × ℝ) p_eq) := by
        funext w; rfl
      rw [heq_proj, ← Measure.map_map (hf1_meas.prodMap hf2_meas) (MeasurableEquiv.measurable _),
        hmp_split.map_eq]
      have hf1 : Measure.map f1 (Measure.pi fun _ : {k : Fin (m + 1) // p_eq k} => ρ) = ν := by
        have hm_eval := measurePreserving_eval (fun _ : {k : Fin (m + 1) // p_eq k} => ρ) ⟨i, rfl⟩
        have hcomp : f1 = Prod.snd ∘ Function.eval (⟨i, rfl⟩ : {k : Fin (m + 1) // p_eq k}) := rfl
        rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), hm_eval.map_eq,
          Measure.map_snd_prod, measure_univ, one_smul]
      have hf2 : Measure.map f2 (Measure.pi fun _ : {k : Fin (m + 1) // ¬ p_eq k} => ρ) = ν := by
        have hm_eval := measurePreserving_eval
          (fun _ : {k : Fin (m + 1) // ¬ p_eq k} => ρ) ⟨j, hij.symm⟩
        have hcomp : f2 =
            Prod.snd ∘ Function.eval (⟨j, hij.symm⟩ : {k : Fin (m + 1) // ¬ p_eq k}) := rfl
        rw [hcomp, ← Measure.map_map measurable_snd (by fun_prop), hm_eval.map_eq,
          Measure.map_snd_prod, measure_univ, one_smul]
      rw [← Measure.map_prod_map _ _ hf1_meas hf2_meas]
      convert congrArg₂ Measure.prod hf1 hf2
    have hdiag_meas : MeasurableSet ({p : ℝ × ℝ | p.1 = p.2} : Set (ℝ × ℝ)) :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hpre : {w : Fin (m + 1) → (ℝ × ℝ) × ℝ | (w i).2 = (w j).2} =
        proj ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := by rfl
    rw [hpre, ← Measure.map_apply hproj_meas hdiag_meas, hmap_proj, Measure.prod_apply hdiag_meas]
    have hslice : ∀ x : ℝ, ν (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := by
      intro x
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by
        ext y; simp [eq_comm]
      rw [hset]
      exact hsing x
    simp_rw [hslice]
    simp
  have hcompl_null : (Measure.pi (fun _ : Fin (m + 1) => ρ)) (⋃ k, M k)ᶜ = 0 := by
    have hsub : (⋃ k, M k)ᶜ ⊆ ⋃ i : Fin (m + 1), ⋃ j : Fin (m + 1), ⋃ (_ : i ≠ j),
        {w : Fin (m + 1) → (ℝ × ℝ) × ℝ | (w i).2 = (w j).2} := by
      intro w hw
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hw
      obtain ⟨k, _, hkmax⟩ := Finset.exists_max_image Finset.univ (fun i : Fin (m + 1) => (w i).2)
        Finset.univ_nonempty
      have hnotk := hw k
      simp only [M, Set.mem_ofPred_eq, not_forall, not_lt] at hnotk
      obtain ⟨j, hjk, hjge⟩ := hnotk
      have hjle := hkmax j (Finset.mem_univ j)
      have heq : (w j).2 = (w k).2 := le_antisymm hjle hjge
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hjk, heq⟩⟩⟩
    refine measure_mono_null hsub ?_
    refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using hdiag_null i j hij
  have hA_sum : (Measure.pi (fun _ : Fin (m + 1) => ρ)) A =
      ∑ k : Fin (m + 1), (Measure.pi (fun _ : Fin (m + 1) => ρ)) (A ∩ M k) := by
    have hA_ae : A =ᵐ[Measure.pi (fun _ : Fin (m + 1) => ρ)] ⋃ k, (A ∩ M k) := by
      rw [← Set.inter_iUnion]
      have hdiff : A \ (A ∩ ⋃ k, M k) ⊆ (⋃ k, M k)ᶜ := fun _ ⟨_, h2⟩ h3 => h2 ⟨‹_›, h3⟩
      have hnull := measure_mono_null hdiff hcompl_null
      exact ae_eq_set.mpr ⟨hnull, by simp [Set.sdiff_eq_empty.mpr Set.inter_subset_left]⟩
    rw [measure_congr hA_ae, measure_iUnion hM_disj (fun k => hA_meas.inter (hM_meas k)),
      tsum_fintype]
  have hsymm : ∀ k : Fin (m + 1),
      (Measure.pi (fun _ : Fin (m + 1) => ρ)) (A ∩ M k) =
        (Measure.pi (fun _ : Fin (m + 1) => ρ)) (A ∩ M 0) := by
    intro k
    let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.swap 0 k
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (m + 1) => ρ) σ
    let φσ := MeasurableEquiv.piCongrLeft (fun _ : Fin (m + 1) => (ℝ × ℝ) × ℝ) σ
    have hφσ_apply : ∀ w i, φσ w i = w (σ.symm i) := by
      intro w i
      simp [φσ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    have hpre : φσ ⁻¹' (A ∩ M k) = A ∩ M 0 := by
      ext w
      simp only [Set.mem_preimage, Set.mem_inter_iff, A, M, Set.mem_ofPred_eq]
      simp_rw [hφσ_apply]
      constructor
      · rintro ⟨hA, hM⟩
        refine ⟨?_, ?_⟩
        · have hcomp : (fun i => tetraParam (w i)) =
              (fun i => tetraParam (w (σ.symm i))) ∘ σ := by
            funext i; simp
          rw [hcomp]
          exact (inConvexPositionWithFloor_comp_equiv stdTetraFloor σ _).mpr hA
        · intro j hj
          have hσj : σ j ≠ k := by
            intro h; apply hj; simpa [σ] using congrArg σ.symm h
          have h := hM (σ j) hσj
          simpa [σ] using h
      · rintro ⟨hA, hM⟩
        refine ⟨?_, ?_⟩
        · have hcomp : (fun i => tetraParam (w (σ.symm i))) =
              (fun i => tetraParam (w i)) ∘ σ.symm := by
            funext i; rfl
          rw [hcomp]
          exact (inConvexPositionWithFloor_comp_equiv stdTetraFloor σ.symm _).mpr hA
        · intro j hj
          have hσj : σ.symm j ≠ 0 := by
            intro h; apply hj; simpa [σ] using congrArg σ h
          have h := hM (σ.symm j) hσj
          simpa [σ] using h
    rw [← hpre]
    exact (hmp.measure_preimage (hA_meas.inter (hM_meas k)).nullMeasurableSet).symm
  simp_rw [hsymm] at hA_sum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hA_sum
  have hM0_val : (Measure.pi (fun _ : Fin (m + 1) => ρ)) (A ∩ M 0) =
      (∫⁻ r in Set.Icc (0 : ℝ) 1, (ENNReal.ofReal r) ^ m) *
        ∫⁻ q₀, (Measure.pi (fun _ : Fin m => μT))
          {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj q₀.1 q₀.2) u)}
          ∂μ₀ := by
    have hmp0 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ρ) 0
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => (ℝ × ℝ) × ℝ) 0
    let S : Set (((ℝ × ℝ) × ℝ) × (Fin m → (ℝ × ℝ) × ℝ)) := e0.symm ⁻¹' (A ∩ M 0)
    have hS_meas : MeasurableSet S := e0.symm.measurable (hA_meas.inter (hM_meas 0))
    have hsplit : (Measure.pi (fun _ : Fin (m + 1) => ρ)) (A ∩ M 0) =
        (ρ.prod (Measure.pi (fun _ : Fin m => ρ))) S := by
      have hpre : e0 ⁻¹' S = A ∩ M 0 := by
        ext w; simp [S]
      rw [← hpre]
      exact hmp0.measure_preimage hS_meas.nullMeasurableSet
    rw [hsplit, Measure.prod_apply hS_meas]
    have hslice : ∀ q₀ : ℝ × ℝ, ∀ r : ℝ, 0 < r → r ≤ 1 →
        (Measure.pi (fun _ : Fin m => ρ)) (Prod.mk (q₀, r) ⁻¹' S) =
          (ENNReal.ofReal r) ^ m *
            (Measure.pi (fun _ : Fin m => μT))
              {u | InConvexPositionWithFloor stdTetraFloor
                (Fin.cons (tetraTopProj q₀.1 q₀.2) u)} := by
      intro q₀ r hr0 hr1
      let B_q : Set (Fin m → EuclideanSpace ℝ (Fin 3)) :=
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj q₀.1 q₀.2) u)}
      have hB_meas : MeasurableSet B_q := by
        have hcons_cont : Continuous (fun u : Fin m → EuclideanSpace ℝ (Fin 3) =>
            (Fin.cons (tetraTopProj q₀.1 q₀.2) u : Fin (m + 1) → EuclideanSpace ℝ (Fin 3))) := by
          refine continuous_pi fun i => ?_
          refine Fin.cases ?_ ?_ i
          · simpa using (continuous_const : Continuous
              (fun _ : Fin m → EuclideanSpace ℝ (Fin 3) => tetraTopProj q₀.1 q₀.2))
          · intro j; simpa using continuous_apply j
        exact hcons_cont.measurable hE_meas
      let Ψ : (Fin m → (ℝ × ℝ) × ℝ) → (Fin m → EuclideanSpace ℝ (Fin 3)) :=
        fun w' j => tetraParam ((w' j).1, (w' j).2 / r)
      have hΨ_meas : Measurable Ψ :=
        Measurable.of_eval fun j =>
          continuous_tetraParam.measurable.comp
            ((measurable_fst.comp (measurable_pi_apply j)).prodMk
              ((measurable_snd.comp (measurable_pi_apply j)).div_const r))
      have hset_eq : Prod.mk (q₀, r) ⁻¹' S =
          (Set.univ.pi fun _ : Fin m => Set.univ ×ˢ Set.Iio r) ∩ Ψ ⁻¹' B_q := by
        ext w'
        simp only [S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_prod,
          Set.mem_univ, true_and, Set.mem_Iio, A, M, B_q, Set.mem_ofPred_eq]
        have he0_eq : ∀ j : Fin (m + 1),
            e0.symm ((q₀, r), w') j =
              (Fin.cons (q₀, r) w' : Fin (m + 1) → (ℝ × ℝ) × ℝ) j := by
          intro j
          refine Fin.cases ?_ ?_ j <;> simp [e0]
        have hM0_iff : (∀ j : Fin (m + 1), j ≠ 0 → (e0.symm ((q₀, r), w') j).2 <
            (e0.symm ((q₀, r), w') 0).2) ↔ ∀ j : Fin m, (w' j).2 < r := by
          constructor
          · intro h j
            have hj := h j.succ (Fin.succ_ne_zero j)
            simpa [he0_eq] using hj
          · intro h j hj
            obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
            simpa [he0_eq] using h i
        have hA_iff : InConvexPositionWithFloor stdTetraFloor
              (fun j => tetraParam (e0.symm ((q₀, r), w') j)) ↔
            InConvexPositionWithFloor stdTetraFloor
              (Fin.cons (tetraTopProj q₀.1 q₀.2) (Ψ w')) := by
          have hrne : r ≠ 0 := ne_of_gt hr0
          rw [← inConvexPositionWithFloor_comp_affineEquiv (vertScaleEquiv hrne),
            vertScaleEquiv_image_stdTetraFloor hrne]
          have hfun_eq : (fun j : Fin (m + 1) =>
                vertScaleEquiv hrne (tetraParam (e0.symm ((q₀, r), w') j))) =
              Fin.cons (tetraTopProj q₀.1 q₀.2) (Ψ w') := by
            funext j
            rw [he0_eq j]
            refine Fin.cases ?_ ?_ j
            · simp only [Fin.cons_zero, vertScaleEquiv_tetraParam hrne, div_self hrne]
              ext i; fin_cases i <;> simp [tetraParam_def, tetraTopProj_def]
            · intro i
              simp only [Fin.cons_succ, vertScaleEquiv_tetraParam hrne, Ψ]
          rw [hfun_eq]
        rw [hM0_iff, hA_iff, and_comm]
      rw [hset_eq]
      have hres : (Measure.pi (fun _ : Fin m => ρ))
            ((Set.univ.pi fun _ : Fin m => Set.univ ×ˢ Set.Iio r) ∩ Ψ ⁻¹' B_q) =
          (Measure.pi (fun _ : Fin m => ρ.restrict (Set.univ ×ˢ Set.Iio r))) (Ψ ⁻¹' B_q) := by
        have hpi_res : Measure.pi (fun _ : Fin m => ρ.restrict (Set.univ ×ˢ Set.Iio r)) =
            (Measure.pi (fun _ : Fin m => ρ)).restrict
              (Set.univ.pi fun _ : Fin m => Set.univ ×ˢ Set.Iio r) := by
          refine Measure.pi_eq fun t ht => ?_
          rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), ← Set.pi_inter_distrib,
            Measure.pi_pi]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [Measure.restrict_apply (ht j), Set.inter_comm]
        rw [hpi_res, Measure.restrict_apply (hΨ_meas hB_meas), Set.inter_comm]
      rw [hres]
      have hmap_coord : Measure.map (fun qv : (ℝ × ℝ) × ℝ => tetraParam (qv.1, qv.2 / r))
            (ρ.restrict (Set.univ ×ˢ Set.Iio r)) = ENNReal.ofReal r • μT := by
        have hprod_res : ρ.restrict (Set.univ ×ˢ Set.Iio r) =
            μ₀.prod (ν.restrict (Set.Iio r)) := by
          rw [← Measure.prod_restrict, Measure.restrict_univ]
        rw [hprod_res]
        have hm_div : Measurable fun v : ℝ => v / r := by fun_prop
        have hcomp : (fun qv : (ℝ × ℝ) × ℝ => tetraParam (qv.1, qv.2 / r)) =
            tetraParam ∘ Prod.map id (fun v : ℝ => v / r) := rfl
        rw [hcomp, ← Measure.map_map continuous_tetraParam.measurable
          (measurable_id.prodMap hm_div),
          ← Measure.map_prod_map _ _ measurable_id hm_div,
          Measure.map_id, map_div_unitInterval_restrict hr0 hr1, Measure.prod_smul_right,
          Measure.map_smul, hmapT]
        exact continuous_tetraParam.measurable.aemeasurable
      have hmap_Ψ : Measure.map Ψ
            (Measure.pi (fun _ : Fin m => ρ.restrict (Set.univ ×ˢ Set.Iio r))) =
          (ENNReal.ofReal r) ^ m • Measure.pi (fun _ : Fin m => μT) := by
        have hfin_smul : IsFiniteMeasure (ENNReal.ofReal r • μT) :=
          ⟨by rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]; simp⟩
        have : ∀ _ : Fin m, SigmaFinite
            (Measure.map (fun qv : (ℝ × ℝ) × ℝ => tetraParam (qv.1, qv.2 / r))
              (ρ.restrict (Set.univ ×ˢ Set.Iio r))) := by
          intro _; rw [hmap_coord]; infer_instance
        have hpi := Measure.pi_map_pi
          (μ := fun _ : Fin m => ρ.restrict (Set.univ ×ˢ Set.Iio r))
          (f := fun _ : Fin m => fun qv : (ℝ × ℝ) × ℝ => tetraParam (qv.1, qv.2 / r))
          (fun _ => (continuous_tetraParam.measurable.comp
            (measurable_fst.prodMk (measurable_snd.div_const r))).aemeasurable)
        have heq_f : (fun w' j => tetraParam ((w' j).1, (w' j).2 / r)) = Ψ := rfl
        rw [← heq_f, hpi]
        simp_rw [hmap_coord]
        exact measure_pi_smul_const μT (ENNReal.ofReal r) (by simp)
      rw [← Measure.map_apply hΨ_meas hB_meas, hmap_Ψ, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [lintegral_prod _ (measurable_measure_prodMk_left hS_meas).aemeasurable]
    have hinner_eq : ∀ q₀ : ℝ × ℝ,
        (∫⁻ r, (Measure.pi (fun _ : Fin m => ρ)) (Prod.mk (q₀, r) ⁻¹' S) ∂ν) =
          (∫⁻ r in Set.Icc (0 : ℝ) 1, (ENNReal.ofReal r) ^ m) *
            (Measure.pi (fun _ : Fin m => μT))
              {u | InConvexPositionWithFloor stdTetraFloor
                (Fin.cons (tetraTopProj q₀.1 q₀.2) u)} := by
      intro q₀
      have hae : (fun r : ℝ => (Measure.pi (fun _ : Fin m => ρ)) (Prod.mk (q₀, r) ⁻¹' S)) =ᵐ[ν]
          fun r : ℝ => (ENNReal.ofReal r) ^ m *
            (Measure.pi (fun _ : Fin m => μT))
              {u | InConvexPositionWithFloor stdTetraFloor
                (Fin.cons (tetraTopProj q₀.1 q₀.2) u)} := by
        have hIoc : ∀ᵐ r ∂ν, r ∈ Set.Ioc (0 : ℝ) 1 := by
          rw [ae_iff, show ν = volume.restrict (Set.Icc (0 : ℝ) 1) from unitIntervalMeasure_def,
            Measure.restrict_apply' measurableSet_Icc]
          have hsub : {r : ℝ | r ∉ Set.Ioc (0 : ℝ) 1} ∩ Set.Icc (0 : ℝ) 1 ⊆ {0} := by
            intro r ⟨hr1, hr0, hr2⟩
            simp only [Set.mem_Ioc, not_and] at hr1
            simp only [Set.mem_singleton_iff]
            by_contra hne
            have hpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hne)
            linarith [hr1 hpos]
          exact measure_mono_null hsub (by simp)
        filter_upwards [hIoc] with r hr
        exact hslice q₀ r hr.1 hr.2
      rw [lintegral_congr_ae hae, lintegral_mul_const _ (by fun_prop),
        show ν = volume.restrict (Set.Icc (0 : ℝ) 1) from unitIntervalMeasure_def]
    simp_rw [hinner_eq]
    rw [lintegral_const_mul' _ _ (by
      have hle : ∫⁻ r in Set.Icc (0 : ℝ) 1, (ENNReal.ofReal r) ^ m ≤
          ∫⁻ _ in Set.Icc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
        refine setLIntegral_mono' measurableSet_Icc fun r hr => ?_
        have h1 : ENNReal.ofReal r ≤ 1 := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hr.2
        exact pow_le_one₀ zero_le h1
      exact ne_of_lt (lt_of_le_of_lt hle (by simp)))]
  have hr_int : ∫⁻ r in Set.Icc (0 : ℝ) 1, (ENNReal.ofReal r) ^ m =
      ENNReal.ofReal (1 / ((m + 1 : ℕ) : ℝ)) := by
    have hcongr : ∫⁻ r in Set.Icc (0 : ℝ) 1, (ENNReal.ofReal r) ^ m =
        ∫⁻ r in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (r ^ m) :=
      setLIntegral_congr_fun measurableSet_Icc fun r hr => (ENNReal.ofReal_pow hr.1 m).symm
    rw [hcongr]
    have hint : IntegrableOn (fun r : ℝ => r ^ m) (Set.Icc (0 : ℝ) 1) volume :=
      (continuous_pow m).continuousOn.integrableOn_compact isCompact_Icc
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_iff' measurableSet_Icc).mpr
        (Filter.Eventually.of_forall fun r hr => pow_nonneg hr.1 m))]
    congr 1
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m), sub_zero]
    push_cast
    rfl
  have hcancel : ((m + 1 : ℕ) : ℝ≥0∞) * ∫⁻ r in Set.Icc (0 : ℝ) 1, (ENNReal.ofReal r) ^ m = 1 := by
    rw [hr_int, ← ENNReal.ofReal_natCast (m + 1),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg (m + 1))]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_one_div_cancel hm1, ENNReal.ofReal_one]
  have hA_final : (Measure.pi (fun _ : Fin (m + 1) => ρ)) A =
      ∫⁻ q₀, (Measure.pi (fun _ : Fin m => μT))
        {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj q₀.1 q₀.2) u)}
        ∂μ₀ := by
    rw [hA_sum, hM0_val, ← mul_assoc, hcancel, one_mul]
  let φ : ℝ × ℝ → ℝ≥0∞ := fun q₀ => (Measure.pi (fun _ : Fin m => μT))
    {u | InConvexPositionWithFloor stdTetraFloor (Fin.cons (tetraTopProj q₀.1 q₀.2) u)}
  have hφ_meas : Measurable φ := by
    let F : (ℝ × ℝ) × (Fin m → EuclideanSpace ℝ (Fin 3)) →
        Fin (m + 1) → EuclideanSpace ℝ (Fin 3) :=
      fun p => Fin.cons (tetraTopProj p.1.1 p.1.2) p.2
    have hF_cont : Continuous F := by
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ ?_ i
      · have hproj : Continuous (fun p : ℝ × ℝ => tetraTopProj p.1 p.2) := by
          have h : (fun p : ℝ × ℝ => tetraTopProj p.1 p.2) =
              fun p => coord3Equiv.symm (p, tetraTopHeight p.1 p.2) := by
            funext p; rw [tetraTopProj_def, coord3Equiv_symm_apply]
          rw [h]
          refine coord3Equiv.symm.continuous.comp (continuous_id.prodMk ?_)
          simp_rw [tetraTopHeight_def]; fun_prop
        change Continuous (fun p : (ℝ × ℝ) × (Fin m → EuclideanSpace ℝ (Fin 3)) =>
          tetraTopProj p.1.1 p.1.2)
        exact hproj.comp continuous_fst
      · intro j
        change Continuous (fun p : (ℝ × ℝ) × (Fin m → EuclideanSpace ℝ (Fin 3)) => p.2 j)
        exact (continuous_apply j).comp continuous_snd
    exact measurable_measure_prodMk_left (hF_cont.measurable hE_meas)
  have hφ_le_one : ∀ q₀ : ℝ × ℝ, φ q₀ ≤ 1 := fun q₀ => prob_le_one
  rw [hQ_eq_A, Measure.real, hA_final, Q_tetra_cond_def]
  have hlhs_wd : ∫⁻ q₀, φ q₀ ∂μ₀ =
      ∫⁻ q₀ in tetraBase2D, ENNReal.ofReal (tetraTopHeight q₀.1 q₀.2) * φ q₀ := by
    rw [show μ₀ = (volume.restrict tetraBase2D).withDensity
        (fun p => ENNReal.ofReal (tetraTopHeight p.1 p.2)) from tetraBaseMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀
        (by simp_rw [tetraTopHeight_def]; fun_prop :
          Measurable fun p : ℝ × ℝ => ENNReal.ofReal (tetraTopHeight p.1 p.2)).aemeasurable
        hφ_meas.aemeasurable]
    rfl
  rw [hlhs_wd]
  have hreal_eq : ∀ q₀ ∈ tetraBase2D,
      ENNReal.ofReal (tetraTopHeight q₀.1 q₀.2 * (φ q₀).toReal) =
        ENNReal.ofReal (tetraTopHeight q₀.1 q₀.2) * φ q₀ := by
    intro q₀ hq₀
    rw [mem_tetraBase2D_iff] at hq₀
    have hh : 0 ≤ tetraTopHeight q₀.1 q₀.2 := by
      rw [tetraTopHeight_def]; linarith [hq₀.2.2]
    rw [ENNReal.ofReal_mul hh, ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt (hφ_le_one q₀)
      ENNReal.one_lt_top))]
  have hint_prod : IntegrableOn (fun q₀ : ℝ × ℝ => tetraTopHeight q₀.1 q₀.2 * (φ q₀).toReal)
      tetraBase2D volume := by
    have hdom : IntegrableOn (fun _ : ℝ × ℝ => (6 : ℝ)) tetraBase2D volume :=
      integrableOn_const isCompact_tetraBase2D.measure_lt_top.ne
    refine hdom.mono' ?_ ?_
    · have hm1 : Measurable fun q₀ : ℝ × ℝ => tetraTopHeight q₀.1 q₀.2 := by
        simp_rw [tetraTopHeight_def]; fun_prop
      exact (hm1.mul (ENNReal.measurable_toReal.comp hφ_meas)).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_tetraBase2D).mpr (Filter.Eventually.of_forall ?_)
      intro q₀ hq₀
      rw [mem_tetraBase2D_iff] at hq₀
      have hh0 : 0 ≤ tetraTopHeight q₀.1 q₀.2 := by rw [tetraTopHeight_def]; linarith [hq₀.2.2]
      have hh6 : tetraTopHeight q₀.1 q₀.2 ≤ 6 := by
        rw [tetraTopHeight_def]; linarith [hq₀.1, hq₀.2.1]
      have hφ0 : 0 ≤ (φ q₀).toReal := ENNReal.toReal_nonneg
      have hφ1 : (φ q₀).toReal ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top (hφ_le_one q₀)
        simpa using this
      rw [Real.norm_of_nonneg (mul_nonneg hh0 hφ0)]
      nlinarith
  have hnn_prod : ∀ q₀ ∈ tetraBase2D, 0 ≤ tetraTopHeight q₀.1 q₀.2 * (φ q₀).toReal := by
    intro q₀ hq₀
    rw [mem_tetraBase2D_iff] at hq₀
    exact mul_nonneg (by rw [tetraTopHeight_def]; linarith [hq₀.2.2]) ENNReal.toReal_nonneg
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint_prod
    ((ae_restrict_iff' measurableSet_tetraBase2D).mpr (Filter.Eventually.of_forall hnn_prod))
  have hlcongr : ∫⁻ q₀ in tetraBase2D, ENNReal.ofReal (tetraTopHeight q₀.1 q₀.2 * (φ q₀).toReal) =
      ∫⁻ q₀ in tetraBase2D, ENNReal.ofReal (tetraTopHeight q₀.1 q₀.2) * φ q₀ :=
    setLIntegral_congr_fun measurableSet_tetraBase2D hreal_eq
  rw [← hlcongr, ← hofReal, ENNReal.toReal_ofReal]
  · rfl
  · exact setIntegral_nonneg measurableSet_tetraBase2D hnn_prod

/-! ### Reusable product-measure splitting across two sub-regions -/

private theorem measure_pi_subregion_factor {ι : Type*} [Fintype ι] {k : ℕ}
    (e : ι ≃ Fin k) {S F : Set (EuclideanSpace ℝ (Fin 3))}
    (hS_sub : S ⊆ stdTetra) (hS_meas : MeasurableSet S)
    (hS_pos : volume S ≠ 0) (hS_fin : volume S ≠ ∞) (hF_comp : IsCompact F) :
    let A : Set (ι → EuclideanSpace ℝ (Fin 3)) :=
      {v | (∀ i, v i ∈ S) ∧ ∀ i, v i ∈ frontier (convexHull ℝ (Set.range v ∪ F))}
    MeasurableSet A ∧
      (Measure.pi (fun _ : ι => uniformMeasureOn stdTetra)) A =
        (volume S) ^ k *
          (Measure.pi (fun _ : Fin k => uniformMeasureOn S))
            {w | InConvexPositionWithFloor F w} := by
  intro A
  have : IsProbabilityMeasure (uniformMeasureOn stdTetra) :=
    isProbabilityMeasure_uniformMeasureOn (by rw [volume_stdTetra]; exact one_ne_zero)
      (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)
  have : IsProbabilityMeasure (uniformMeasureOn S) :=
    isProbabilityMeasure_uniformMeasureOn hS_pos hS_fin
  let μT := uniformMeasureOn stdTetra
  have hμT_eq : μT = volume.restrict stdTetra := uniformMeasureOn_of_volume_eq_one volume_stdTetra
  let B : Set (Fin k → EuclideanSpace ℝ (Fin 3)) :=
    {w | (∀ j, w j ∈ S) ∧ InConvexPositionWithFloor F w}
  have hcp_meas : MeasurableSet {w : Fin k → EuclideanSpace ℝ (Fin 3) |
      InConvexPositionWithFloor F w} :=
    (isClosed_inConvexPositionWithFloor (by decide : 1 ≤ 3) hF_comp).measurableSet
  have hB_meas : MeasurableSet B := by
    have hB_eq : B = (Set.univ.pi fun _ : Fin k => S) ∩ {w | InConvexPositionWithFloor F w} := by
      ext w; simp [B]
    rw [hB_eq]
    exact (MeasurableSet.univ_pi fun _ => hS_meas).inter hcp_meas
  let φ := MeasurableEquiv.piCongrLeft (fun _ : Fin k => EuclideanSpace ℝ (Fin 3)) e
  have hφ_apply : ∀ (v : ι → EuclideanSpace ℝ (Fin 3)) (j : Fin k), φ v j = v (e.symm j) := by
    intro v j
    simp [φ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hpre : φ ⁻¹' B = A := by
    ext v
    simp only [Set.mem_preimage, B, A, Set.mem_ofPred_eq, inConvexPositionWithFloor_def]
    have hfun : (fun j : Fin k => φ v j) = fun j => v (e.symm j) := funext (hφ_apply v)
    have hrange : Set.range (φ v) = Set.range v := by
      rw [show (φ v : Fin k → EuclideanSpace ℝ (Fin 3)) = fun j => v (e.symm j) from hfun]
      ext y
      exact ⟨fun ⟨j, hj⟩ => ⟨e.symm j, hj⟩, fun ⟨i, hi⟩ => ⟨e i, by simpa using hi⟩⟩
    rw [hrange]
    simp_rw [hφ_apply]
    constructor
    · rintro ⟨hv, hcp⟩
      exact ⟨fun i => by simpa using hv (e i), fun i => by simpa using hcp (e i)⟩
    · rintro ⟨hv, hcp⟩
      exact ⟨fun j => hv (e.symm j), fun j => hcp (e.symm j)⟩
  refine ⟨by rw [← hpre]; exact φ.measurable hB_meas, ?_⟩
  have hmp := measurePreserving_piCongrLeft (fun _ : Fin k => μT) e
  rw [← hpre, hmp.measure_preimage hB_meas.nullMeasurableSet]
  have hres_eq : μT.restrict S = volume S • uniformMeasureOn S := by
    rw [hμT_eq, Measure.restrict_restrict hS_meas, Set.inter_eq_self_of_subset_left hS_sub,
      uniformMeasureOn_def, smul_smul, ENNReal.mul_inv_cancel hS_pos hS_fin, one_smul]
  have hpi_res : Measure.pi (fun _ : Fin k => μT.restrict S) =
      (Measure.pi (fun _ : Fin k => μT)).restrict (Set.univ.pi fun _ => S) := by
    refine Measure.pi_eq fun t ht => ?_
    rw [Measure.restrict_apply (MeasurableSet.univ_pi ht), ← Set.pi_inter_distrib,
      Measure.pi_pi]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Measure.restrict_apply (ht j), Set.inter_comm]
  have hB_inter : B = {w | InConvexPositionWithFloor F w} ∩ (Set.univ.pi fun _ => S) := by
    ext w; simp [B, and_comm]
  rw [hB_inter, ← Measure.restrict_apply hcp_meas, ← hpi_res]
  simp_rw [hres_eq]
  rw [measure_pi_smul_const (uniformMeasureOn S) (volume S) hS_fin,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]

/-- Product-measure splitting of `m` i.i.d. uniform points in `stdTetra` across two measurable
subsets `S₁, S₂ ⊆ stdTetra` indexed by a subset `J : Finset (Fin m)` and its complement. -/
theorem measure_pi_split_subregions {m : ℕ} (J : Finset (Fin m))
    {S₁ S₂ F₁ F₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hS₁_sub : S₁ ⊆ stdTetra) (hS₂_sub : S₂ ⊆ stdTetra)
    (hS₁_meas : MeasurableSet S₁) (hS₂_meas : MeasurableSet S₂)
    (hS₁_pos : volume S₁ ≠ 0) (hS₁_fin : volume S₁ ≠ ∞)
    (hS₂_pos : volume S₂ ≠ 0) (hS₂_fin : volume S₂ ≠ ∞)
    (hF₁_comp : IsCompact F₁) (hF₂_comp : IsCompact F₂) :
    let Ev : Set (Fin m → EuclideanSpace ℝ (Fin 3)) :=
      {u | (∀ i ∈ J, u i ∈ S₁) ∧ (∀ i ∉ J, u i ∈ S₂) ∧
        (∀ i ∈ J, u i ∈ frontier (convexHull ℝ ((u '' (J : Set (Fin m))) ∪ F₁))) ∧
        (∀ i ∉ J, u i ∈
          frontier (convexHull ℝ ((u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m))) ∪ F₂)))}
    MeasurableSet Ev ∧
      (Measure.pi (fun _ : Fin m => uniformMeasureOn stdTetra)).real Ev =
        (volume.real S₁) ^ J.card * (volume.real S₂) ^ (m - J.card) *
          Q S₁ F₁ J.card * Q S₂ F₂ (m - J.card) := by
  intro Ev
  have : IsProbabilityMeasure (uniformMeasureOn stdTetra) :=
    isProbabilityMeasure_uniformMeasureOn (by rw [volume_stdTetra]; exact one_ne_zero)
      (by rw [volume_stdTetra]; exact ENNReal.one_ne_top)
  let μT := uniformMeasureOn stdTetra
  let p : Fin m → Prop := fun i => i ∈ J
  have hcard_p : Fintype.card {i : Fin m // p i} = J.card := by
    simp [p]
  let e1 : {i : Fin m // p i} ≃ Fin J.card := Fintype.equivFinOfCardEq hcard_p
  have hcard_compl : Fintype.card {i : Fin m // ¬ p i} = m - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, hcard_p]
  let e2 : {i : Fin m // ¬ p i} ≃ Fin (m - J.card) := Fintype.equivFinOfCardEq hcard_compl
  have h1 := measure_pi_subregion_factor e1 hS₁_sub hS₁_meas hS₁_pos hS₁_fin hF₁_comp
  have h2 := measure_pi_subregion_factor e2 hS₂_sub hS₂_meas hS₂_pos hS₂_fin hF₂_comp
  let A₁ : Set ({i : Fin m // p i} → EuclideanSpace ℝ (Fin 3)) :=
    {v | (∀ i, v i ∈ S₁) ∧ ∀ i, v i ∈ frontier (convexHull ℝ (Set.range v ∪ F₁))}
  let A₂ : Set ({i : Fin m // ¬ p i} → EuclideanSpace ℝ (Fin 3)) :=
    {v | (∀ i, v i ∈ S₂) ∧ ∀ i, v i ∈ frontier (convexHull ℝ (Set.range v ∪ F₂))}
  let split := MeasurableEquiv.piEquivPiSubtypeProd
    (fun _ : Fin m => EuclideanSpace ℝ (Fin 3)) p
  have hmp_split := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin m => μT) p
  have hpre : split ⁻¹' (A₁ ×ˢ A₂) = Ev := by
    ext u
    simp only [Set.mem_preimage, Set.mem_prod, A₁, A₂, Ev, Set.mem_ofPred_eq, split,
      MeasurableEquiv.piEquivPiSubtypeProd_apply]
    have hr1 : Set.range (fun i : {i : Fin m // p i} => u i.1) = u '' (J : Set (Fin m)) := by
      ext y; simp [p]
    have hr2 : Set.range (fun i : {i : Fin m // ¬ p i} => u i.1) =
        u '' ((Jᶜ : Finset (Fin m)) : Set (Fin m)) := by
      ext y; simp [p]
    rw [hr1, hr2]
    constructor
    · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
      exact ⟨fun i hi => h1a ⟨i, hi⟩, fun i hi => h2a ⟨i, hi⟩,
        fun i hi => h1b ⟨i, hi⟩, fun i hi => h2b ⟨i, hi⟩⟩
    · rintro ⟨h1a, h2a, h1b, h2b⟩
      exact ⟨⟨fun i => h1a i.1 i.2, fun i => h1b i.1 i.2⟩,
        ⟨fun i => h2a i.1 i.2, fun i => h2b i.1 i.2⟩⟩
  refine ⟨by rw [← hpre]; exact split.measurable (h1.1.prod h2.1), ?_⟩
  rw [Measure.real, ← hpre, hmp_split.measure_preimage (h1.1.prod h2.1).nullMeasurableSet,
    Measure.prod_prod]
  simp only [μT]
  dsimp only at h1 h2
  have hprod_eq :
      ((Measure.pi fun _ : {i : Fin m // p i} => uniformMeasureOn stdTetra) A₁ *
        (Measure.pi fun _ : {i : Fin m // ¬ p i} => uniformMeasureOn stdTetra) A₂).toReal =
      (volume.real S₁) ^ J.card * (volume.real S₂) ^ (m - J.card) *
        Q S₁ F₁ J.card * Q S₂ F₂ (m - J.card) := by
    rw [h1.2, h2.2]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, Q_def, Measure.real]
    ring
  convert hprod_eq

end

end Papers.arxiv_2411_08456
