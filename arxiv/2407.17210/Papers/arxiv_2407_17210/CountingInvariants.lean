module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17210.PlanarAut
public import Papers.arxiv_2407_17210.SmallConfigs

/-!
# Classification of Small Configurations and Subconfiguration Counting Identities

Formalization of Section 2 classification of planar configurations of sizes 1 through 4, relative
extreme point invariants, and the subconfiguration counting identities (`#_Z`) from Carles Cardó,
*Convex hull lattices point generated* (`arXiv:2407.17210v1`).

## Main declarations

* `configEquiv_of_ncard_eq_one`, `configEquiv_of_ncard_eq_two`: uniqueness of 1-point and 2-point
  configurations up to equivalence.
* `configEquiv_of_strictCollinearChain`, `IsLinearConfig.configEquiv_stdLinear`,
  `IsTriangularConfig.configEquiv_stdTriangular`: canonical realizations of $L_n$ and $T_n$.
* `classification_ncard_eq_three`, `configEquiv_classification_ncard_eq_three`,
  `not_configEquiv_stdLinear3_stdTriangular2`: classification of 3-point planar configurations.
* `configEquiv_stdI02_of_isSubdiamondConfig_zero_two`,
  `configEquiv_stdI11_of_isSubdiamondConfig_one_one`,
  `isSubdiamondConfig_one_one_of_inConvexPosition`,
  `classification_ncard_eq_four`, `configEquiv_classification_ncard_eq_four`,
  `pairwise_not_configEquiv_four`: classification of 4-point planar configurations.
* `subconfigCount_sum_partition`, `subconfigCount_three_add`, `subconfigCount_four_add`,
  `subconfigCount_stdT2_stdT3`, `subconfigCount_stdT2_stdI02`: Section 2 counting identities.

## Source correspondence

* Section 2 (L149–157): `configEquiv_of_ncard_eq_one`, `configEquiv_of_ncard_eq_two`,
  `classification_ncard_eq_three`, `classification_ncard_eq_four`,
  `subconfigCount_stdT2_stdT3`, `subconfigCount_stdT2_stdI02`,
  `subconfigCount_three_add`, `subconfigCount_four_add`, `subconfigCount_sum_partition`.
-/

public section

namespace Papers.arxiv_2407_17210

open Set

section Helpers

private def coordLin (i : Fin 2) : EuclideanPlane →ₗ[ℝ] ℝ :=
  { toFun := (· i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp]
private lemma coordLin_apply (i : Fin 2) (v : EuclideanPlane) : coordLin i v = v i :=
  rfl

private def det2C (a b c : EuclideanPlane) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

private lemma collinear_triple_iff_det2C {a b c : EuclideanPlane} :
    Collinear ℝ ({a, b, c} : Set EuclideanPlane) ↔ det2C a b c = 0 := by
  by_cases hab : a = b
  · subst hab
    simp [det2C, collinear_pair]
  · rw [collinear_insert_pair_iff hab]
    simp only [perpLin_apply, PiLp.sub_apply, det2C]

private lemma notMem_convexHull_of_linear_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {S : Set E} {p : E} {c : ℝ} (hS : ∀ q ∈ S, ℓ q ≤ c) (hp : c < ℓ p) :
    p ∉ convexHull ℝ S := fun h ↦
  hp.not_ge (convexHull_min (fun q hq ↦ hS q hq) ((convex_Iic c).linear_preimage ℓ) h)

private lemma mem_relExtremePoints_of_sep {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} {x : E} (hx : x ∈ X) (ℓ : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hS : ∀ q ∈ X \ {x}, ℓ q ≤ c) (hlt : c < ℓ x) : x ∈ relExtremePoints X :=
  mem_relExtremePoints_iff.mpr ⟨hx, isRelConvex_iff.mpr (by
    rw [rch_def]
    exact Subset.antisymm
      (fun _ ⟨hc, hy⟩ ↦ ⟨hy, fun h ↦ notMem_convexHull_of_linear_lt ℓ hS hlt (h ▸ hc)⟩)
      fun _ hy ↦ ⟨subset_convexHull ℝ _ hy, hy.1⟩)⟩

private lemma range_fin3 {E : Type*} (v : Fin 3 → E) : Set.range v = {v 0, v 1, v 2} := by
  ext z
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [← hi],
    by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩

private lemma exists_weights_fin_of_mem_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (v : Fin n → E) {S : Set E} (hS : S ⊆ Set.range v) {x : E}
    (hx : x ∈ convexHull ℝ S) : ∃ w : Fin n → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ i, v i ∉ S → w i = 0) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • v i = x := by
  classical
  obtain ⟨ι, _, w₀, z₀, hw₀, hsum₀, hz₀, hcomb₀⟩ := mem_convexHull_iff_exists_fintype.mp hx
  let idx : ι → Fin n := fun k ↦ Classical.choose (hS (hz₀ k))
  have hidx : ∀ k, v (idx k) = z₀ k := fun k ↦ Classical.choose_spec (hS (hz₀ k))
  refine ⟨fun i ↦ ∑ k with idx k = i, w₀ k, fun _ ↦ Finset.sum_nonneg fun k _ ↦ hw₀ k,
    fun i hi ↦ Finset.sum_eq_zero fun k hk ↦
      absurd ((Finset.mem_filter.mp hk).2 ▸ hidx k ▸ hz₀ k) hi,
    by rw [Finset.sum_fiberwise, hsum₀], ?_⟩
  simp_rw [Finset.sum_smul]
  have hc (i : Fin n) :
      ∑ k with idx k = i, w₀ k • v i = ∑ k with idx k = i, w₀ k • z₀ k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [← (Finset.mem_filter.mp hk).2, hidx k]
  simp_rw [hc]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _), hcomb₀]

private lemma mem_convexHull_fin_of_zero {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {a : Fin n → E} {S : Set E} {w : Fin n → ℝ} {x : E} (hw0 : ∀ i, 0 ≤ w i)
    (hwout : ∀ i, a i ∉ S → w i = 0) (hwsum : ∑ i, w i = 1) (hwcomb : ∑ i, w i • a i = x) :
    x ∈ convexHull ℝ (S ∩ Set.range a) := by
  classical
  let F : Finset (Fin n) := Finset.univ.filter fun i ↦ a i ∈ S
  refine mem_convexHull_of_exists_fintype (fun i : F ↦ w i.1) (fun i : F ↦ a i.1)
    (fun i ↦ hw0 i.1) ?_ (fun i ↦ ⟨(Finset.mem_filter.mp i.2).2, i.1, rfl⟩) ?_
  · rw [Finset.sum_coe_sort F w,
      Finset.sum_filter_of_ne fun i _ hi ↦ by_contra fun h ↦ hi (hwout i h), hwsum]
  · rw [Finset.sum_coe_sort F (fun i ↦ w i • a i),
      Finset.sum_filter_of_ne fun i _ hi ↦ by_contra fun h ↦ hi (by simp [hwout i h]), hwcomb]

private lemma eq_of_affineIndependent_fin3 {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : Fin 3 → E} (hnc : ¬ Collinear ℝ (Set.range v)) {w₁ w₂ : Fin 3 → ℝ}
    (hsum : ∑ i, w₁ i = ∑ i, w₂ i) (heq : ∑ i, w₁ i • v i = ∑ i, w₂ i • v i) : w₁ = w₂ := by
  rw [range_fin3] at hnc
  have hind : AffineIndependent ℝ v :=
    (show v = ![v 0, v 1, v 2] from by ext i; fin_cases i <;> rfl) ▸
      affineIndependent_iff_not_collinear_set.mpr hnc
  exact funext fun i ↦ hind.eq_of_sum_eq_sum hsum heq i (Finset.mem_univ i)

private lemma rchOperator_insert_triangle_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : Fin 3 → E} (hnc : ¬ Collinear ℝ (Set.range v)) {d : E} {w : Fin 3 → ℝ}
    (hwpos : ∀ i, 0 < w i) (hwsum : ∑ i, w i = 1) (hwd : ∑ i, w i • v i = d)
    (X : Set E) (hX : X = insert d (Set.range v)) (A : Set X) (p : X) :
    p ∈ rchOperator X A ↔ p ∈ A ∨ (p.1 = d ∧ ∀ i : Fin 3, v i ∈ Subtype.val '' A) := by
  classical
  refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun ha ↦ (rchOperator X).le_closure A ha)
    fun ⟨hpd, hmem⟩ ↦ mem_rchOperator_iff.mpr (hpd.symm ▸ hwd ▸
      mem_convexHull_of_exists_fintype w v (fun i ↦ (hwpos i).le) hwsum hmem rfl)⟩
  by_cases hpA : p ∈ A
  · exact Or.inl hpA
  right
  rw [mem_rchOperator_iff] at hp
  let v4 : Fin 4 → E := Fin.cases d v
  have hrange : Subtype.val '' A ⊆ Set.range v4 := fun _ ⟨q, _, hq⟩ ↦ hq ▸ by
    rcases (hX ▸ q.2 : q.1 ∈ insert d (Set.range v)) with hqd | ⟨i, hi⟩
    exacts [⟨0, hqd.symm⟩, ⟨i.succ, hi⟩]
  obtain ⟨w', hw'0, hw'_out, hw'sum, hw'p⟩ := exists_weights_fin_of_mem_convexHull v4 hrange hp
  let u : Fin 3 → ℝ := fun i ↦ w' i.succ + w' 0 * w i
  rw [Fin.sum_univ_succ] at hw'sum hw'p
  have hu_sum : ∑ i, u i = 1 := by
    simp only [u, Finset.sum_add_distrib, ← Finset.mul_sum, hwsum, mul_one]; linarith
  have hup : ∑ i, u i • v i = p.1 := by
    simp only [u, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hwd]
    simpa [v4, add_comm] using hw'p
  have hpd : p.1 = d := by
    rcases (hX ▸ p.2 : p.1 ∈ insert d (Set.range v)) with h | ⟨j, hj⟩
    · exact h
    exfalso
    have hwj : w' j.succ = 0 :=
      hw'_out j.succ fun ⟨q, hqA, hqv⟩ ↦ hpA (Subtype.ext (hqv.trans hj) ▸ hqA)
    have heq := eq_of_affineIndependent_fin3 hnc
      (by simp [hu_sum, Finset.sum_ite_eq'] : ∑ i, u i = ∑ i : Fin 3, if i = j then 1 else 0)
      (hup.trans (by rw [← hj]; simp))
    have hj1 : w' 0 * w j = 1 := by simpa [u, hwj] using congrFun heq j
    have hi0 := congrFun heq (j + 1)
    have hne : j + 1 ≠ j := by fin_cases j <;> decide
    simp only [u, hne, ↓reduceIte] at hi0
    have hw0pos : 0 < w' 0 := lt_of_le_of_ne (hw'0 0) fun h0 ↦ by simp [← h0] at hj1
    linarith [hw'0 (j + 1).succ, mul_pos hw0pos (hwpos (j + 1))]
  have hw0' : w' 0 = 0 :=
    hw'_out 0 fun ⟨q, hqA, hqd⟩ ↦ hpA (Subtype.ext (hqd.trans hpd.symm) ▸ hqA)
  have heq := eq_of_affineIndependent_fin3 hnc (hu_sum.trans hwsum.symm)
    (hup.trans (hpd.trans hwd.symm))
  refine ⟨hpd, fun i ↦ by_contra fun hmiss ↦ (hwpos i).ne' ?_⟩
  simpa [u, hw'_out i.succ (by simpa [v4] using hmiss), hw0'] using (congrFun heq i).symm

private noncomputable def optionEquivInsert {H : Type*} {n : ℕ} {Z : Set H} (u : Fin n → H)
    (hu : Function.Injective u) (c : H) (hc : c ∉ Set.range u)
    (hZ : Z = insert c (Set.range u)) : Option (Fin n) ≃ Z :=
  Equiv.ofBijective (Option.elim · ⟨c, hZ ▸ Or.inl rfl⟩ fun i ↦ ⟨u i, hZ ▸ Or.inr ⟨i, rfl⟩⟩)
    ⟨fun a b hab ↦ by
      have hv := congrArg Subtype.val hab
      cases a <;> cases b <;> simp only [Option.elim_none, Option.elim_some] at hv
      exacts [rfl, absurd hv.symm fun h ↦ hc ⟨_, h⟩, absurd hv fun h ↦ hc ⟨_, h⟩,
        congrArg some (hu hv)],
     fun p ↦ by
      rcases (hZ ▸ p.2 : p.1 ∈ insert c (Set.range u)) with hp | ⟨i, hi⟩
      exacts [⟨none, Subtype.ext hp.symm⟩, ⟨some i, Subtype.ext hi⟩]⟩

@[simp]
private lemma optionEquivInsert_none {H : Type*} {n : ℕ} {Z : Set H} (u : Fin n → H)
    (hu : Function.Injective u) (c : H) (hc : c ∉ Set.range u)
    (hZ : Z = insert c (Set.range u)) : (optionEquivInsert u hu c hc hZ none : H) = c :=
  rfl

@[simp]
private lemma optionEquivInsert_some {H : Type*} {n : ℕ} {Z : Set H} (u : Fin n → H)
    (hu : Function.Injective u) (c : H) (hc : c ∉ Set.range u)
    (hZ : Z = insert c (Set.range u)) (i : Fin n) :
    (optionEquivInsert u hu c hc hZ (some i) : H) = u i :=
  rfl

private noncomputable def configIsoOfEquiv {E F ι : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (eX : ι ≃ X) (eY : ι ≃ Y)
    (h : ∀ (A : Set X) (k : ι),
      eX k ∈ rchOperator X A ↔ eY k ∈ rchOperator Y ((eX.symm.trans eY) '' A)) :
    ConfigIso X Y where
  toEquiv := eX.symm.trans eY
  map_rchOperator' A := by
    ext y
    obtain ⟨k, rfl⟩ := eY.surjective y
    have hk : (eX.symm.trans eY) (eX k) = eY k := by simp
    rw [← hk, (eX.symm.trans eY).injective.mem_set_image, h A k, hk]

private lemma mem_val_image_equiv {E F ι : Type*} {X : Set E} {Y : Set F}
    (eX : ι ≃ X) (eY : ι ≃ Y) (i : ι) (A : Set X) :
    (eY i).1 ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ↔ (eX i).1 ∈ Subtype.val '' A := by
  rw [Subtype.val_injective.mem_set_image, Subtype.val_injective.mem_set_image,
    show eY i = (eX.symm.trans eY) (eX i) from by simp,
    (eX.symm.trans eY).injective.mem_set_image]

private lemma eq_line_of_mem_segment_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b m : E} (hm : m ∈ segment ℝ a b) (hma : m ≠ a) (hmb : m ≠ b) :
    ∃ u ∈ Ioo (0 : ℝ) 1, m = (1 - u) • a + u • b := by
  rw [segment_eq_image] at hm
  obtain ⟨u, ⟨hu0, hu1⟩, rfl⟩ := hm
  exact ⟨u, ⟨lt_of_le_of_ne hu0 (fun h ↦ hma (by simp [← h])),
    lt_of_le_of_ne hu1 (fun h ↦ hmb (by simp [h]))⟩, by simp⟩

private lemma strictChain3_mid {E : Type*} [AddCommGroup E] [Module ℝ E]
    {z : Fin 3 → E} (hz : IsStrictCollinearChain z) :
    ∃ r ∈ Ioo (0 : ℝ) 1, z 1 = (1 - r) • z 0 + r • z 2 := by
  rw [isStrictCollinearChain_iff] at hz
  obtain ⟨p₀, v, t, _, ht, hz_eq⟩ := hz
  have h01 := ht (by decide : (0 : Fin 3) < 1)
  have h12 := ht (by decide : (1 : Fin 3) < 2)
  have h02 := sub_pos.mpr (h01.trans h12)
  let r := (t 1 - t 0) / (t 2 - t 0)
  refine ⟨r, ⟨div_pos (sub_pos.mpr h01) h02, (div_lt_one h02).mpr (sub_lt_sub_right h12 _)⟩, ?_⟩
  have hc : (1 - r) * t 0 + r * t 2 = t 1 := by dsimp [r]; field_simp [h02.ne']; ring
  rw [hz_eq 0, hz_eq 1, hz_eq 2, ← hc]; module

private lemma not_collinear_triple_of_insert_strictChain {z : Fin 3 → EuclideanPlane}
    (hz : IsStrictCollinearChain z) {x : EuclideanPlane}
    (hnc : ¬ Collinear ℝ (insert x (Set.range z))) :
    ¬ Collinear ℝ ({z 0, z 2, x} : Set EuclideanPlane) := fun hcol ↦ by
  have hz02 : z 0 ≠ z 2 := hz.injective.ne (by decide)
  have hx : x ∈ affineSpan ℝ ({z 0, z 2} : Set EuclideanPlane) :=
    hcol.mem_affineSpan_of_mem_of_ne (Or.inl rfl) (Or.inr (Or.inl rfl))
      (Or.inr (Or.inr rfl)) hz02
  obtain ⟨r, hr, hzr⟩ := strictChain3_mid hz
  have hz1 : z 1 ∈ affineSpan ℝ ({z 0, z 2} : Set EuclideanPlane) :=
    convexHull_subset_affineSpan _ (by
      rw [convexHull_pair]
      exact ⟨1 - r, r, sub_nonneg.mpr hr.2.le, hr.1.le, by ring, hzr.symm⟩)
  refine hnc ((collinear_affineSpan_pair (z 0) (z 2)).subset ?_)
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact hx
  · fin_cases i
    exacts [subset_affineSpan ℝ _ (by simp), hz1, subset_affineSpan ℝ _ (by simp)]

private lemma strictChain3_of_mem_Ioo {z₀ m z₂ : EuclideanPlane} (hzne : z₀ ≠ z₂)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (hm : m = (1 - t) • z₀ + t • z₂) :
    IsStrictCollinearChain ![z₀, m, z₂] := (isStrictCollinearChain_iff _).mpr
  ⟨z₀, z₂ - z₀, ![0, t, 1], sub_ne_zero.mpr hzne.symm,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢ <;> linarith [ht.1, ht.2],
    fun i ↦ by fin_cases i; exacts [by simp, by simp [hm]; module, by simp]⟩

private lemma strictChain_planeX (n : ℕ) :
    IsStrictCollinearChain (fun i : Fin n ↦ planePt (i : ℝ) 0) :=
  (isStrictCollinearChain_iff _).mpr ⟨0, planePt 1 0, fun i ↦ (i : ℝ),
    fun h ↦ by have h0 := congrArg (fun v : EuclideanPlane ↦ v 0) h; simp at h0,
    fun _ _ h ↦ Nat.cast_lt.mpr h,
    fun i ↦ PiLp.ext fun k ↦ by fin_cases k <;> simp⟩

end Helpers

section SmallSizeClassification

lemma inConvexPosition_of_ncard_le_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    {X : Set E} (hfin : X.Finite) (hle : X.ncard ≤ 2) : InConvexPosition X := by
  rw [inConvexPosition_iff]
  intro x hx hmem
  have h1 : (X \ {x}).ncard ≤ 1 := by rw [Set.ncard_sdiff_singleton_of_mem hx]; omega
  rw [Set.ncard_le_one (hfin.subset sdiff_subset)] at h1
  rcases (X \ {x}).eq_empty_or_nonempty with hemp | ⟨y, hy⟩
  · rw [hemp, convexHull_empty] at hmem; exact hmem
  · have hx' : x ∈ convexHull ℝ ({y} : Set E) := convexHull_mono (fun z hz ↦ h1 z hz y hy) hmem
    rw [convexHull_singleton] at hx'
    exact hy.2 hx'.symm

private lemma configEquiv_of_ncard_eq_le_two {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m : ℕ} (hm : 0 < m) (hm2 : m ≤ 2) {X : Set E} {Y : Set F}
    (hX : X.ncard = m) (hY : Y.ncard = m) : ConfigEquiv X Y :=
  let hfx := Set.finite_of_ncard_pos (hX ▸ hm)
  let hfy := Set.finite_of_ncard_pos (hY ▸ hm)
  configEquiv_of_inConvexPosition (inConvexPosition_of_ncard_le_two hfx (hX ▸ hm2))
    (inConvexPosition_of_ncard_le_two hfy (hY ▸ hm2)) hfx hfy (hX.trans hY.symm)

/-- Any two configurations of size 1 are equivalent (unique class $L_1$). -/
theorem configEquiv_of_ncard_eq_one {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (hX : X.ncard = 1) (hY : Y.ncard = 1) :
    ConfigEquiv X Y :=
  configEquiv_of_ncard_eq_le_two (by omega) (by omega) hX hY

/-- Any two configurations of size 2 are equivalent (unique class $L_2$). -/
theorem configEquiv_of_ncard_eq_two {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {X : Set E} {Y : Set F} (hX : X.ncard = 2) (hY : Y.ncard = 2) :
    ConfigEquiv X Y :=
  configEquiv_of_ncard_eq_le_two (by omega) (by omega) hX hY

private lemma convexHull_strictChain_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {a : Fin n → E} (ha : IsStrictCollinearChain a) {S : Set E} (hS : S ⊆ Set.range a)
    (k : Fin n) : a k ∈ convexHull ℝ S ↔ ∃ i j : Fin n, a i ∈ S ∧ a j ∈ S ∧ i ≤ k ∧ k ≤ j := by
  rw [isStrictCollinearChain_iff] at ha
  obtain ⟨p₀, v, t, hv, ht, ha_eq⟩ := ha
  refine ⟨fun hk ↦ ?_, fun ⟨i, j, hi, hj, hik, hkj⟩ ↦ ?_⟩
  · obtain ⟨w, hw0, hwout, hwsum, hwcomb⟩ := exists_weights_fin_of_mem_convexHull a hS hk
    have hwt : ∑ i, w i * t i = t k := sub_eq_zero.mp ((smul_eq_zero.mp (by
      calc (∑ i, w i * t i - t k) • v = (p₀ + (∑ i, w i * t i) • v) - (p₀ + t k • v) := by
            rw [sub_smul]; abel
        _ = (∑ i, w i • a i) - a k := by
            simp_rw [ha_eq, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul,
              hwsum, one_smul]
        _ = 0 := by rw [hwcomb, sub_self])).resolve_right hv)
    obtain ⟨m, hm⟩ : ∃ m : Fin n, 0 < w m := by
      by_contra h
      push Not at h
      have h0 : ∑ i : Fin n, w i = 0 :=
        Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ le_antisymm (h i) (hw0 i)
      linarith
    have hi_ex : ∃ i ≤ k, a i ∈ S := by_contra fun hno ↦ by
      push Not at hno
      have hlt : ∑ i, w i * t k < ∑ i, w i * t i := Finset.sum_lt_sum
        (fun i _ ↦ if hik : i ≤ k then by simp [hwout i (hno i hik)]
          else mul_le_mul_of_nonneg_left (ht (lt_of_not_ge hik)).le (hw0 i))
        ⟨m, Finset.mem_univ _, mul_lt_mul_of_pos_left
          (ht (lt_of_not_ge fun hmk ↦ hm.ne' (hwout m (hno m hmk)))) hm⟩
      rw [← Finset.sum_mul, hwsum, one_mul] at hlt; linarith
    have hj_ex : ∃ j, k ≤ j ∧ a j ∈ S := by_contra fun hno ↦ by
      push Not at hno
      have hlt : ∑ i, w i * t i < ∑ i, w i * t k := Finset.sum_lt_sum
        (fun i _ ↦ if hki : k ≤ i then by simp [hwout i (hno i hki)]
          else mul_le_mul_of_nonneg_left (ht (lt_of_not_ge hki)).le (hw0 i))
        ⟨m, Finset.mem_univ _, mul_lt_mul_of_pos_left
          (ht (lt_of_not_ge fun hkm ↦ hm.ne' (hwout m (hno m hkm)))) hm⟩
      rw [← Finset.sum_mul, hwsum, one_mul] at hlt; linarith
    obtain ⟨i, hik, hi⟩ := hi_ex
    obtain ⟨j, hkj, hj⟩ := hj_ex
    exact ⟨i, j, hi, hj, hik, hkj⟩
  · by_cases hij : i = j
    · subst hij; rw [le_antisymm hkj hik]; exact subset_convexHull ℝ S hi
    · have htij : 0 < t j - t i := sub_pos.mpr (ht (lt_of_le_of_ne (hik.trans hkj) hij))
      let r := (t k - t i) / (t j - t i)
      refine convexHull_mono (s := {a i, a j}) (by rintro _ (rfl | rfl) <;> assumption) ?_
      rw [convexHull_pair]
      refine ⟨1 - r, r,
        sub_nonneg.mpr ((div_le_one htij).mpr (sub_le_sub_right (ht.monotone hkj) _)),
        div_nonneg (sub_nonneg.mpr (ht.monotone hik)) htij.le, by ring, ?_⟩
      have hc : (1 - r) * t i + r * t j = t k := by dsimp [r]; field_simp [htij.ne']; ring
      rw [ha_eq i, ha_eq j, ha_eq k, ← hc]; module

private lemma rchOperator_strictCollinearChain_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {a : Fin n → E} (ha : IsStrictCollinearChain a) (A : Set (Set.range a)) (k : Fin n) :
    (⟨a k, ⟨k, rfl⟩⟩ : Set.range a) ∈ rchOperator (Set.range a) A ↔
      ∃ i j : Fin n, a i ∈ Subtype.val '' A ∧ a j ∈ Subtype.val '' A ∧ i ≤ k ∧ k ≤ j :=
  Iff.trans mem_rchOperator_iff (convexHull_strictChain_iff ha (Subtype.coe_image_subset _ A) k)

/-- Any two strict collinear chains of the same length `n` in torsion-free real modules are
equivalent as configurations. -/
theorem configEquiv_of_strictCollinearChain {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [NoZeroSMulDivisors ℝ E]
    [AddCommGroup F] [Module ℝ F] [NoZeroSMulDivisors ℝ F] {n : ℕ}
    {a : Fin n → E} {b : Fin n → F} (ha : IsStrictCollinearChain a)
    (hb : IsStrictCollinearChain b) : ConfigEquiv (Set.range a) (Set.range b) := by
  let eX := Equiv.ofInjective a ha.injective
  let eY := Equiv.ofInjective b hb.injective
  have ha_val (j : Fin n) : (eX j).1 = a j := rfl
  have hb_val (j : Fin n) : (eY j).1 = b j := rfl
  rw [configEquiv_def]
  refine ⟨configIsoOfEquiv eX eY fun A k ↦ ?_⟩
  change ⟨a k, ⟨k, rfl⟩⟩ ∈ rchOperator (Set.range a) A ↔
    ⟨b k, ⟨k, rfl⟩⟩ ∈ rchOperator (Set.range b) ((eX.symm.trans eY) '' A)
  rw [rchOperator_strictCollinearChain_iff ha, rchOperator_strictCollinearChain_iff hb]
  simp_rw [← ha_val, ← hb_val, mem_val_image_equiv eX eY _ A]

lemma exists_strictCollinearChain_of_isLinearConfig {n : ℕ} {X : Set EuclideanPlane}
    (h : IsLinearConfig n X) :
    ∃ a : Fin n → EuclideanPlane, IsStrictCollinearChain a ∧ X = Set.range a := by
  classical
  rw [isLinearConfig_iff] at h
  obtain ⟨_, hfin, hcard, hcol⟩ := h
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p₀, v₀, hv₀⟩ := hcol
  let v : EuclideanPlane := if v₀ = 0 then planePt 1 0 else v₀
  have hv : v ≠ 0 := by
    by_cases h0 : v₀ = 0
    · simp only [v, h0, ↓reduceIte]; intro hc
      have h1 := congrArg (fun u : EuclideanPlane ↦ u 0) hc; simp at h1
    · simp [v, h0]
  have hv_mem : ∀ x ∈ X, ∃ r : ℝ, p₀ + r • v = x := fun x hx ↦ by
    obtain ⟨r, hr⟩ := hv₀ x hx
    by_cases h0 : v₀ = 0
    · exact ⟨0, by simp only [zero_smul, add_zero]; simpa [h0] using hr.symm⟩
    · exact ⟨r, by simpa [v, h0, vadd_eq_add, add_comm] using hr.symm⟩
  let φ : EuclideanPlane → ℝ := fun x ↦ inner ℝ (x - p₀) v / ‖v‖ ^ 2
  have hφ_eq : ∀ x ∈ X, p₀ + φ x • v = x := fun x hx ↦ by
    obtain ⟨r, rfl⟩ := hv_mem x hx
    simp only [φ, add_sub_cancel_left, inner_smul_left,
      RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]
  let S : Finset ℝ := hfin.toFinset.image φ
  have hScard : S.card = n := by
    rw [Finset.card_image_of_injOn fun x hx y hy hxy ↦ by
      rw [← hφ_eq x (hfin.mem_toFinset.mp hx), ← hφ_eq y (hfin.mem_toFinset.mp hy), hxy],
      ← Set.ncard_eq_toFinset_card X hfin, hcard]
  let e := S.orderIsoOfFin hScard
  refine ⟨fun i ↦ p₀ + (e i).1 • v, (isStrictCollinearChain_iff _).mpr
    ⟨p₀, v, fun i ↦ (e i).1, hv, (Subtype.strictMono_coe _).comp e.strictMono, fun _ ↦ rfl⟩, ?_⟩
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := e.surjective ⟨φ x, Finset.mem_image.mpr ⟨x, hfin.mem_toFinset.mpr hx, rfl⟩⟩
    exact ⟨i, by dsimp; rw [congrArg Subtype.val hi, hφ_eq x hx]⟩
  · obtain ⟨y, hy, hyφ⟩ := Finset.mem_image.mp (e i).2
    rw [← hi]
    change p₀ + (e i).1 • v ∈ X
    rw [← hyφ, hφ_eq y (hfin.mem_toFinset.mp hy)]
    exact hfin.mem_toFinset.mp hy

/-- Every linear configuration $L_n$ (`n > 0`) is equivalent to `stdLinear n`. -/
theorem IsLinearConfig.configEquiv_stdLinear {n : ℕ} {X : Set EuclideanPlane}
    (h : IsLinearConfig n X) : ConfigEquiv X (stdLinear n) := by
  obtain ⟨a, ha, rfl⟩ := exists_strictCollinearChain_of_isLinearConfig h
  rw [stdLinear_def]
  exact configEquiv_of_strictCollinearChain ha (strictChain_planeX n)

private lemma rchOperator_insert_strictChain_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} {a : Fin n → E} {s : E} (ha : IsStrictCollinearChain a)
    (hnc : ¬ Collinear ℝ (insert s (Set.range a))) (X : Set E) (hX : X = insert s (Set.range a))
    (A : Set X) (p : X) : p ∈ rchOperator X A ↔ p ∈ A ∨ ∃ k : Fin n, p.1 = a k ∧
      ∃ i j : Fin n, a i ∈ Subtype.val '' A ∧ a j ∈ Subtype.val '' A ∧ i ≤ k ∧ k ≤ j := by
  classical
  have ha' := ha
  rw [isStrictCollinearChain_iff] at ha
  obtain ⟨p₀, v, t, hv, _, ha_eq⟩ := ha
  have hs_not : ∀ r : ℝ, s ≠ p₀ + r • v := fun r hr ↦ hnc (by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨p₀, v, ?_⟩
    rintro _ (rfl | ⟨i, rfl⟩)
    exacts [⟨r, by simp [hr, vadd_eq_add, add_comm]⟩,
      ⟨t i, by simp [ha_eq i, vadd_eq_add, add_comm]⟩])
  refine ⟨fun hp ↦ ?_, fun h ↦ h.elim (fun haA ↦ (rchOperator X).le_closure A haA)
    fun ⟨k, hpk, i, j, hi, hj, hik, hkj⟩ ↦ mem_rchOperator_iff.mpr (hpk.symm ▸
      convexHull_mono inter_subset_left ((convexHull_strictChain_iff ha' inter_subset_right k).mpr
        ⟨i, j, ⟨hi, i, rfl⟩, ⟨hj, j, rfl⟩, hik, hkj⟩))⟩
  by_cases hpA : p ∈ A
  · exact Or.inl hpA
  right
  rw [mem_rchOperator_iff] at hp
  let v' : Fin (n + 1) → E := Fin.cases s a
  have hrange : Subtype.val '' A ⊆ Set.range v' := fun _ ⟨q, _, hq⟩ ↦ hq ▸ by
    rcases (hX ▸ q.2 : q.1 ∈ insert s (Set.range a)) with hqs | ⟨i, hi⟩
    exacts [⟨0, hqs.symm⟩, ⟨i.succ, hi⟩]
  obtain ⟨w, hw0, hwout, hwsum, hwcomb⟩ := exists_weights_fin_of_mem_convexHull v' hrange hp
  rw [Fin.sum_univ_succ] at hwsum hwcomb
  have hwcomb' : w 0 • s + ∑ i : Fin n, w i.succ • a i = p.1 := by simpa [v'] using hwcomb
  have hsum_succ : ∑ i : Fin n, w i.succ = 1 - w 0 := by linarith
  have ha_sum : ∑ i : Fin n, w i.succ • a i =
      (1 - w 0) • p₀ + (∑ i : Fin n, w i.succ * t i) • v := by
    simp_rw [ha_eq, smul_add, Finset.sum_add_distrib, smul_smul, ← Finset.sum_smul, hsum_succ]
  rcases (hX ▸ p.2 : p.1 ∈ insert s (Set.range a)) with hps | ⟨k, hpk⟩
  · exfalso
    have heq : (1 - w 0) • s = (1 - w 0) • p₀ + (∑ i, w i.succ * t i) • v := by
      have h1 : w 0 • s + ((1 - w 0) • p₀ + (∑ i, w i.succ * t i) • v) = s := by
        rw [← ha_sum, hwcomb', hps]
      calc (1 - w 0) • s =
            (w 0 • s + ((1 - w 0) • p₀ + (∑ i, w i.succ * t i) • v)) - w 0 • s := by
              rw [h1]; module
        _ = (1 - w 0) • p₀ + (∑ i, w i.succ * t i) • v := by module
    by_cases hw1 : w 0 = 1
    · obtain ⟨q, hqA, hqs⟩ : v' 0 ∈ Subtype.val '' A :=
        by_contra fun hn ↦ (by linarith : w 0 ≠ 0) (hwout 0 hn)
      exact hpA (Subtype.ext (hqs.trans hps.symm) ▸ hqA)
    · have h1w : 1 - w 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hw1)
      refine hs_not ((∑ i, w i.succ * t i) / (1 - w 0)) ?_
      calc s = (1 - w 0)⁻¹ • ((1 - w 0) • s) := by rw [inv_smul_smul₀ h1w]
        _ = p₀ + ((∑ i, w i.succ * t i) / (1 - w 0)) • v := by
          rw [heq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h1w, one_smul, div_eq_inv_mul]
  · have hw00 : w 0 = 0 := by_contra fun hnz ↦ by
      have heq : w 0 • s = w 0 • p₀ + (t k - ∑ i, w i.succ * t i) • v := by
        rw [← hpk, ha_eq k, ha_sum] at hwcomb'
        calc w 0 • s = (p₀ + t k • v) - ((1 - w 0) • p₀ + (∑ i, w i.succ * t i) • v) := by
              rw [← hwcomb']; abel
          _ = w 0 • p₀ + (t k - ∑ i, w i.succ * t i) • v := by module
      refine hs_not ((t k - ∑ i, w i.succ * t i) / w 0) ?_
      calc s = (w 0)⁻¹ • (w 0 • s) := by rw [inv_smul_smul₀ hnz]
        _ = p₀ + ((t k - ∑ i, w i.succ * t i) / w 0) • v := by
          rw [heq, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hnz, one_smul, div_eq_inv_mul]
    have hmem_ch : a k ∈ convexHull ℝ (Subtype.val '' A ∩ Set.range a) :=
      mem_convexHull_fin_of_zero (fun i ↦ hw0 i.succ)
        (fun i hi ↦ hwout i.succ (by simpa [v'] using hi)) (by linarith)
        (by rw [hpk, ← hwcomb', hw00, zero_smul, zero_add])
    obtain ⟨i, j, hi, hj, hik, hkj⟩ :=
      (convexHull_strictChain_iff ha' inter_subset_right k).mp hmem_ch
    exact ⟨k, hpk.symm, i, j, hi.1, hj.1, hik, hkj⟩

/-- Every triangular configuration $T_n$ (`n > 1`) is equivalent to `stdTriangular n`. -/
theorem IsTriangularConfig.configEquiv_stdTriangular {n : ℕ} {X : Set EuclideanPlane}
    (h : IsTriangularConfig n X) : ConfigEquiv X (stdTriangular n) := by
  have hstd :=
    isTriangularConfig_stdTriangular (n := n) (by rw [isTriangularConfig_iff] at h; exact h.1)
  rw [isTriangularConfig_iff] at h
  obtain ⟨hn, a, s, ha, hnc, hX⟩ := h
  have hs_not : s ∉ Set.range a := fun hs ↦
    hnc (by rw [insert_eq_of_mem hs]; exact ha.collinear_range)
  have hs'_not : planePt 0 1 ∉ stdLinear n := by
    rw [mem_stdLinear_iff]
    rintro ⟨j, hj⟩
    have h1 := congrArg (fun u : EuclideanPlane ↦ u 1) hj
    simp at h1
  let b : Fin n → EuclideanPlane := fun i ↦ planePt (i : ℝ) 0
  have hb : IsStrictCollinearChain b := strictChain_planeX n
  have hY : stdTriangular n = insert (planePt 0 1) (Set.range b) := by
    rw [stdTriangular_def, stdLinear_def]
  have hnc' : ¬ Collinear ℝ (insert (planePt 0 1) (Set.range b)) := by
    rw [← hY]
    rw [isTriangularConfig_iff] at hstd
    obtain ⟨_, _, _, _, hnc_std, hY_std⟩ := hstd
    rwa [hY_std]
  let eX := optionEquivInsert a ha.injective s hs_not hX
  let eY := optionEquivInsert b hb.injective (planePt 0 1) (stdLinear_def n ▸ hs'_not) hY
  rw [configEquiv_def]
  refine ⟨configIsoOfEquiv eX eY fun A k ↦ ?_⟩
  rw [rchOperator_insert_strictChain_iff ha hnc X hX,
    rchOperator_insert_strictChain_iff hb hnc' (stdTriangular n) hY]
  have he_mem : eX k ∈ A ↔ eY k ∈ (eX.symm.trans eY) '' A :=
    ((eX.symm.trans eY).injective.mem_set_image.symm.trans (by simp))
  have h_img (j : Fin n) : b j ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ↔
      a j ∈ Subtype.val '' A := mem_val_image_equiv eX eY (some j) A
  cases k with
  | none =>
    refine or_congr he_mem ⟨fun ⟨j, hj, _⟩ ↦ ?_, fun ⟨j, hj, _⟩ ↦ ?_⟩
    · change s = a j at hj
      exact absurd ⟨j, hj.symm⟩ hs_not
    · change planePt 0 1 = b j at hj
      exact absurd (mem_stdLinear_iff.mpr ⟨j, hj⟩) hs'_not
  | some i =>
    refine or_congr he_mem (exists_congr fun k ↦ and_congr ?_ ?_)
    · change a i = a k ↔ b i = b k
      rw [ha.injective.eq_iff, hb.injective.eq_iff]
    · simp_rw [h_img]

/-- Classification of 3-point planar configurations: $L_3$ or $T_2$. -/
theorem classification_ncard_eq_three {X : Set EuclideanPlane} (hX : X.ncard = 3) :
    IsLinearConfig 3 X ∨ IsTriangularConfig 2 X := by
  have hfin : X.Finite := Set.finite_of_ncard_pos (by omega)
  by_cases hcol : Collinear ℝ X
  · exact Or.inl (isLinearConfig_iff.mpr ⟨by norm_num, hfin, hX, hcol⟩)
  · right
    obtain ⟨a, b, c, hab, _, _, rfl⟩ := ncard_eq_three.mp hX
    have hst : IsStrictCollinearChain ![a, b] := (isStrictCollinearChain_iff _).mpr
      ⟨a, b - a, ![0, 1], sub_ne_zero.mpr hab.symm,
        fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
        fun i ↦ by fin_cases i <;> simp⟩
    have hr : insert c (Set.range ![a, b]) = {a, b, c} := by
      ext z
      simp only [mem_insert_iff, mem_singleton_iff, mem_range]
      exact ⟨by rintro (rfl | ⟨i, rfl⟩); exacts [by simp, by fin_cases i <;> simp],
        by rintro (rfl | rfl | rfl); exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨1, rfl⟩, Or.inl rfl]⟩
    exact isTriangularConfig_iff.mpr ⟨by norm_num, ![a, b], c, hst, by rwa [hr], hr.symm⟩

/-- Every 3-point planar configuration is equivalent to `stdLinear 3` or `stdTriangular 2`. -/
theorem configEquiv_classification_ncard_eq_three {X : Set EuclideanPlane} (hX : X.ncard = 3) :
    ConfigEquiv X (stdLinear 3) ∨ ConfigEquiv X (stdTriangular 2) :=
  (classification_ncard_eq_three hX).elim
    (fun h ↦ Or.inl h.configEquiv_stdLinear)
    (fun h ↦ Or.inr h.configEquiv_stdTriangular)

/-- Relative extreme points of `stdLinear n` (`2 ≤ n`): the two endpoints `(0,0)` and `(n-1, 0)`. -/
theorem relExtremePoints_stdLinear {n : ℕ} (hn : 2 ≤ n) :
    relExtremePoints (stdLinear n) = {planePt 0 0, planePt ((n - 1 : ℕ) : ℝ) 0} := by
  ext x
  simp only [mem_relExtremePoints_iff, isRelConvex_iff, rch_def, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨hx, hrel⟩
    obtain ⟨k, rfl⟩ := mem_stdLinear_iff.mp hx
    by_contra hk
    push Not at hk
    have hk0 : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk.1 (by simp [h])
    have hk_lt_n : (k : ℕ) < n := k.2
    have hkn : (k : ℕ) < n - 1 := Nat.lt_of_le_of_ne (by omega) fun h ↦ hk.2 (by simp [h])
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hmem : planePt (k : ℝ) 0 ∈
        convexHull ℝ (stdLinear n \ {planePt (k : ℝ) 0}) ∩ stdLinear n := by
      refine ⟨convexHull_mono (s := {planePt 0 0, planePt ((n - 1 : ℕ) : ℝ) 0}) (by
        rintro _ (rfl | rfl)
        · refine ⟨mem_stdLinear_iff.mpr ⟨⟨0, by omega⟩, by simp⟩, fun h ↦ ?_⟩
          have h0 := (planePt_ext_iff.mp h).1
          have : (k : ℕ) = 0 := by exact_mod_cast h0.symm
          omega
        · refine ⟨mem_stdLinear_iff.mpr ⟨⟨n - 1, by omega⟩, by simp⟩, fun h ↦ ?_⟩
          have h0 := (planePt_ext_iff.mp h).1
          have : (k : ℕ) = n - 1 := by exact_mod_cast h0.symm
          omega) ?_, mem_stdLinear_iff.mpr ⟨k, rfl⟩⟩
      rw [convexHull_pair]
      refine ⟨1 - (k : ℝ) / ((n - 1 : ℕ) : ℝ), (k : ℝ) / ((n - 1 : ℕ) : ℝ),
        sub_nonneg.mpr ((div_le_one hn1_pos).mpr (by exact_mod_cast hkn.le)),
        div_nonneg (Nat.cast_nonneg _) hn1_pos.le, by ring, PiLp.ext fun j ↦ ?_⟩
      fin_cases j
      · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planePt_apply_zero]
        field_simp [hn1_pos.ne']
        ring
      · simp
    exact (hrel.subset hmem).2 rfl
  · rintro (rfl | rfl)
    · have hp0 : planePt 0 0 ∈ stdLinear n := mem_stdLinear_iff.mpr ⟨⟨0, by omega⟩, by simp⟩
      have hsep := mem_relExtremePoints_of_sep hp0 (-coordLin 0) (-1) (fun q ⟨hq, hq0⟩ ↦ by
        obtain ⟨j, rfl⟩ := mem_stdLinear_iff.mp hq
        have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hq0 (by simp [h])
        have hj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
        simp only [LinearMap.neg_apply, coordLin_apply, planePt_apply_zero]
        linarith) (by simp)
      simpa [mem_relExtremePoints_iff, isRelConvex_iff, rch_def] using hsep
    · have hpn : planePt ((n - 1 : ℕ) : ℝ) 0 ∈ stdLinear n :=
        mem_stdLinear_iff.mpr ⟨⟨n - 1, by omega⟩, by simp⟩
      have hsep := mem_relExtremePoints_of_sep hpn (coordLin 0) ((n - 2 : ℕ) : ℝ)
        (fun q ⟨hq, hqn⟩ ↦ by
          obtain ⟨j, rfl⟩ := mem_stdLinear_iff.mp hq
          have hjlt : (j : ℕ) < n := j.2
          have hjne : (j : ℕ) ≠ n - 1 := fun h ↦ hqn (by rw [mem_singleton_iff, h])
          have hj : (j : ℕ) ≤ n - 2 := by omega
          simp only [coordLin_apply, planePt_apply_zero]
          exact_mod_cast hj)
        (by
          simp only [coordLin_apply, planePt_apply_zero]
          exact_mod_cast (by omega : n - 2 < n - 1))
      simpa [mem_relExtremePoints_iff, isRelConvex_iff, rch_def] using hsep

private lemma stdTriangular_two_eq :
    stdTriangular 2 = {planePt 0 1, planePt 0 0, planePt 1 0} := by
  ext p
  rw [mem_stdTriangular_iff]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨k, rfl⟩)
    · exact Or.inl rfl
    · fin_cases k <;> simp
  · rintro (rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by simp⟩
    · exact Or.inr ⟨1, by simp⟩

/-- Relative extreme points of `stdTriangular n` (`2 ≤ n`): `{planePt 0 1, planePt 0 0,
planePt (n - 1) 0}`. -/
theorem relExtremePoints_stdTriangular {n : ℕ} (hn : 2 ≤ n) :
    relExtremePoints (stdTriangular n) =
      {planePt 0 1, planePt 0 0, planePt ((n - 1 : ℕ) : ℝ) 0} := by
  ext x
  simp only [mem_relExtremePoints_iff, isRelConvex_iff, rch_def, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨hx, hrel⟩
    rw [mem_stdTriangular_iff] at hx
    rcases hx with rfl | ⟨k, rfl⟩
    · exact Or.inl rfl
    · right
      by_contra hk
      push Not at hk
      have hk0 : 0 < (k : ℕ) := Nat.pos_of_ne_zero fun h ↦ hk.1 (by simp [h])
      have hk_lt_n : (k : ℕ) < n := k.2
      have hkn : (k : ℕ) < n - 1 := Nat.lt_of_le_of_ne (by omega) fun h ↦ hk.2 (by simp [h])
      have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmem : planePt (k : ℝ) 0 ∈
          convexHull ℝ (stdTriangular n \ {planePt (k : ℝ) 0}) ∩ stdTriangular n := by
        refine ⟨convexHull_mono (s := {planePt 0 0, planePt ((n - 1 : ℕ) : ℝ) 0}) (by
          rintro _ (rfl | rfl)
          · refine ⟨mem_stdTriangular_iff.mpr (Or.inr ⟨⟨0, by omega⟩, by simp⟩), fun h ↦ ?_⟩
            have h0 := (planePt_ext_iff.mp h).1
            have : (k : ℕ) = 0 := by exact_mod_cast h0.symm
            omega
          · refine ⟨mem_stdTriangular_iff.mpr (Or.inr ⟨⟨n - 1, by omega⟩, by simp⟩), fun h ↦ ?_⟩
            have h0 := (planePt_ext_iff.mp h).1
            have : (k : ℕ) = n - 1 := by exact_mod_cast h0.symm
            omega) ?_, mem_stdTriangular_iff.mpr (Or.inr ⟨k, rfl⟩)⟩
        rw [convexHull_pair]
        refine ⟨1 - (k : ℝ) / ((n - 1 : ℕ) : ℝ), (k : ℝ) / ((n - 1 : ℕ) : ℝ),
          sub_nonneg.mpr ((div_le_one hn1_pos).mpr (by exact_mod_cast hkn.le)),
          div_nonneg (Nat.cast_nonneg _) hn1_pos.le, by ring, PiLp.ext fun j ↦ ?_⟩
        fin_cases j
        · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            planePt_apply_zero]
          field_simp [hn1_pos.ne']
          ring
        · simp
      exact (hrel.subset hmem).2 rfl
  · rintro (rfl | rfl | rfl)
    · have hp : planePt 0 1 ∈ stdTriangular n := mem_stdTriangular_iff.mpr (Or.inl rfl)
      have hsep := mem_relExtremePoints_of_sep hp (coordLin 1) 0 (fun q ⟨hq, hq1⟩ ↦ by
        rw [mem_stdTriangular_iff] at hq
        rcases hq with rfl | ⟨j, rfl⟩
        · exact absurd rfl hq1
        · simp) (by simp)
      simpa [mem_relExtremePoints_iff, isRelConvex_iff, rch_def] using hsep
    · have hp : planePt 0 0 ∈ stdTriangular n :=
        mem_stdTriangular_iff.mpr (Or.inr ⟨⟨0, by omega⟩, by simp⟩)
      have hsep := mem_relExtremePoints_of_sep hp (-(coordLin 0 + (2 : ℝ) • coordLin 1)) (-1)
        (fun q ⟨hq, hq0⟩ ↦ by
          rw [mem_stdTriangular_iff] at hq
          rcases hq with rfl | ⟨j, rfl⟩
          · simp
          · have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hq0 (by simp [h])
            have hj : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
            simp only [LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply,
              coordLin_apply, planePt_apply_zero, planePt_apply_one, smul_eq_mul, mul_zero,
              add_zero]
            linarith) (by simp)
      simpa [mem_relExtremePoints_iff, isRelConvex_iff, rch_def] using hsep
    · have hp : planePt ((n - 1 : ℕ) : ℝ) 0 ∈ stdTriangular n :=
        mem_stdTriangular_iff.mpr (Or.inr ⟨⟨n - 1, by omega⟩, by simp⟩)
      have hsep := mem_relExtremePoints_of_sep hp (coordLin 0) ((n - 2 : ℕ) : ℝ)
        (fun q ⟨hq, hqn⟩ ↦ by
          rw [mem_stdTriangular_iff] at hq
          rcases hq with rfl | ⟨j, rfl⟩
          · simp
          · have hjlt : (j : ℕ) < n := j.2
            have hjne : (j : ℕ) ≠ n - 1 := fun h ↦ hqn (by rw [mem_singleton_iff, h])
            have hj : (j : ℕ) ≤ n - 2 := by omega
            simp only [coordLin_apply, planePt_apply_zero]
            exact_mod_cast hj)
        (by
          simp only [coordLin_apply, planePt_apply_zero]
          exact_mod_cast (by omega : n - 2 < n - 1))
      simpa [mem_relExtremePoints_iff, isRelConvex_iff, rch_def] using hsep

/-- Separation of the two size-3 classes: $L_3$ and $T_2$ are not equivalent. -/
theorem not_configEquiv_stdLinear3_stdTriangular2 :
    ¬ ConfigEquiv (stdLinear 3) (stdTriangular 2) := fun h ↦ by
  have hc := h.relExtremePoints.ncard_eq
  rw [relExtremePoints_stdLinear (by norm_num), relExtremePoints_stdTriangular (by norm_num),
    ncard_pair (by simp [planePt_ext_iff]),
    ncard_insert_of_notMem (by simp [planePt_ext_iff]),
    ncard_pair (by simp [planePt_ext_iff])] at hc
  norm_num at hc

/-- Any $I_{0,2}$ configuration is equivalent to `stdI02`. -/
theorem configEquiv_stdI02_of_isSubdiamondConfig_zero_two {X : Set EuclideanPlane}
    (h : IsSubdiamondConfig 0 2 X) : ConfigEquiv X stdI02 := by
  rw [isSubdiamondConfig_iff] at h
  obtain ⟨D, c, hD, hX⟩ := h
  rw [isDiamondConfigWithCenter_iff] at hD
  obtain ⟨_, z, s, s', hz, rfl, hncs, hncs', hinter, rfl⟩ := hD
  obtain ⟨r, hr, hzr⟩ := strictChain3_mid hz
  have hs_not : s ∉ Set.range z := fun hs ↦
    hncs (by rw [insert_eq_of_mem hs]; exact hz.collinear_range)
  have hs'_not : s' ∉ Set.range z := fun hs ↦
    hncs' (by rw [insert_eq_of_mem hs]; exact hz.collinear_range)
  have hz0_mem : z 0 ∈ segment ℝ s s' ∩ segment ℝ (z 0) (z 2) := by
    change z ⟨0, by omega⟩ ∈ segment ℝ s s' ∩ segment ℝ (z ⟨0, by omega⟩) (z ⟨0 + 2, by omega⟩)
    rw [hinter]; exact rfl
  obtain ⟨u, hu, hzu⟩ := eq_line_of_mem_segment_ne hz0_mem.1
    (fun h ↦ hs_not ⟨0, h⟩) (fun h ↦ hs'_not ⟨0, h⟩)
  have hdetz : det2C (z 0) (z 2) s ≠ 0 :=
    mt collinear_triple_iff_det2C.mpr (not_collinear_triple_of_insert_strictChain hz hncs)
  have hnc3 : ¬ Collinear ℝ (Set.range ![s, s', z 2]) := by
    rw [range_fin3, collinear_triple_iff_det2C]
    have heq : det2C (z 0) (z 2) s = u * det2C s s' (z 2) := by simp [det2C, hzu]; ring
    intro h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    rw [h0, mul_zero] at heq
    exact hdetz heq
  have hss' : s ≠ s' := fun h ↦ hnc3 (by
    rw [range_fin3, h]
    exact (collinear_pair ℝ s' (z 2)).subset (by rintro _ (rfl | rfl | rfl) <;> simp))
  have hv3_inj : Function.Injective ![s, s', z 2] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hss'
    · exact absurd hij.symm (fun h ↦ hs_not ⟨2, h⟩)
    · exact absurd hij hss'.symm
    · rfl
    · exact absurd hij.symm (fun h ↦ hs'_not ⟨2, h⟩)
    · exact absurd hij (fun h ↦ hs_not ⟨2, h⟩)
    · exact absurd hij (fun h ↦ hs'_not ⟨2, h⟩)
    · rfl
  have hz1_not : z 1 ∉ Set.range ![s, s', z 2] := by
    rintro ⟨i, hi⟩
    fin_cases i
    exacts [hs_not ⟨1, hi.symm⟩, hs'_not ⟨1, hi.symm⟩,
      (by decide : (2 : Fin 3) ≠ 1) (hz.injective hi)]
  have hXeq : X = insert (z 1) (Set.range ![s, s', z 2]) := by
    rw [hX, show (z ⟨0, by omega⟩) = z 0 from rfl, range_fin3 z, range_fin3 ![s, s', z 2]]
    ext q
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    refine ⟨fun ⟨hq, hqz0⟩ ↦ by rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp_all, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    exacts [⟨by simp, hz.injective.ne (by decide)⟩, ⟨by simp, fun h ↦ hs_not ⟨0, h.symm⟩⟩,
      ⟨by simp, fun h ↦ hs'_not ⟨0, h.symm⟩⟩, ⟨by simp, hz.injective.ne (by decide)⟩]
  let w : Fin 3 → ℝ := ![(1 - r) * (1 - u), (1 - r) * u, r]
  have hwpos : ∀ i, 0 < w i := fun i ↦ by
    fin_cases i <;> dsimp [w] <;> nlinarith [hu.1, hu.2, hr.1, hr.2]
  have hwsum : ∑ i, w i = 1 := by simp [Fin.sum_univ_three, w]; ring
  have hwd : ∑ i, w i • (![s, s', z 2] : Fin 3 → EuclideanPlane) i = z 1 := by
    simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hzr, hzu]; module
  let vstd : Fin 3 → EuclideanPlane := ![planePt 0 0, planePt 1 0, planePt 0 1]
  have hvstd_inj : Function.Injective vstd := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hij (by simp [vstd, planePt_ext_iff])
  have hd_std : planePt (1 / 4) (1 / 4) ∉ Set.range vstd := by
    rw [range_fin3 vstd]; simp [vstd, planePt_ext_iff]
  have hYstd : stdI02 = insert (planePt (1 / 4) (1 / 4)) (Set.range vstd) := by
    rw [stdI02_def, range_fin3 vstd]; ext q; simp [vstd]; tauto
  have hnc_std : ¬ Collinear ℝ (Set.range vstd) := by
    rw [range_fin3 vstd]
    exact mt collinear_triple_iff_det2C.mp (by simp [vstd, det2C])
  let eX := optionEquivInsert _ hv3_inj (z 1) hz1_not hXeq
  let eY := optionEquivInsert vstd hvstd_inj (planePt (1 / 4) (1 / 4)) hd_std hYstd
  rw [configEquiv_def]
  refine ⟨configIsoOfEquiv eX eY fun A k ↦ ?_⟩
  rw [rchOperator_insert_triangle_iff hnc3 hwpos hwsum hwd X hXeq,
    rchOperator_insert_triangle_iff hnc_std (w := ![1 / 2, 1 / 4, 1 / 4])
      (fun i ↦ by fin_cases i <;> norm_num) (by simp [Fin.sum_univ_three]; norm_num)
      (PiLp.ext fun k ↦ by fin_cases k <;> simp [vstd, Fin.sum_univ_three]) stdI02 hYstd]
  have he_mem : eX k ∈ A ↔ eY k ∈ (eX.symm.trans eY) '' A :=
    ((eX.symm.trans eY).injective.mem_set_image.symm.trans (by simp))
  have he_v (i : Fin 3) : vstd i ∈ Subtype.val '' ((eX.symm.trans eY) '' A) ↔
      ![s, s', z 2] i ∈ Subtype.val '' A := mem_val_image_equiv eX eY (some i) A
  cases k with
  | none =>
    refine or_congr he_mem (and_congr (iff_of_true rfl rfl) (forall_congr' fun i ↦ (he_v i).symm))
  | some i =>
    refine or_congr he_mem ⟨fun ⟨h1, _⟩ ↦ ?_, fun ⟨h1, _⟩ ↦ ?_⟩
    · exact absurd ⟨i, h1⟩ hz1_not
    · exact absurd ⟨i, h1⟩ hd_std

/-- Every 4-point configuration in convex position in `EuclideanPlane` is $I_{1,1}$. -/
theorem isSubdiamondConfig_one_one_of_inConvexPosition {X : Set EuclideanPlane}
    (hconv : InConvexPosition X) (hcard : X.ncard = 4) : IsSubdiamondConfig 1 1 X := by
  have hfinX : X.Finite := Set.finite_of_ncard_pos (by omega)
  have hfinI : stdI11.Finite := by rw [stdI11_def]; simp
  have heq : ConfigEquiv stdI11 X :=
    configEquiv_of_inConvexPosition inConvexPosition_stdI11 hconv hfinI hfinX
      (stdI11_ncard.trans hcard.symm)
  exact heq.isSubdiamondConfig isSubdiamondConfig_stdI11

private lemma not_mem_convexHull_of_opp_perp {S : Set EuclideanPlane} {x₀ x y : EuclideanPlane}
    (ℓ : EuclideanPlane →ₗ[ℝ] ℝ) (hxy : ℓ (x - x₀) * ℓ (y - x₀) < 0)
    (hS : ∀ u ∈ S, u = y ∨ ℓ (u - x₀) = 0) : x ∉ convexHull ℝ S := by
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_lt hxy)) with hx | hx
  · refine notMem_convexHull_of_linear_lt (-ℓ) (c := -ℓ (x₀)) (fun u hu ↦ ?_) (by
      simp only [LinearMap.neg_apply, neg_lt_neg_iff]
      have : ℓ (x - x₀) = ℓ x - ℓ x₀ := map_sub ℓ x x₀
      linarith)
    rcases hS u hu with rfl | h0 <;> simp only [LinearMap.neg_apply, neg_le_neg_iff]
    · have : ℓ (u - x₀) = ℓ u - ℓ x₀ := map_sub ℓ u x₀
      nlinarith
    · have : ℓ (u - x₀) = ℓ u - ℓ x₀ := map_sub ℓ u x₀
      linarith
  · refine notMem_convexHull_of_linear_lt ℓ (c := ℓ x₀) (fun u hu ↦ ?_) (by
      have : ℓ (x - x₀) = ℓ x - ℓ x₀ := map_sub ℓ x x₀
      linarith)
    rcases hS u hu with rfl | h0
    · have : ℓ (u - x₀) = ℓ u - ℓ x₀ := map_sub ℓ u x₀
      nlinarith
    · have : ℓ (u - x₀) = ℓ u - ℓ x₀ := map_sub ℓ u x₀
      linarith

/-- Every $I_{1,1}$ configuration is in convex position and has size 4. -/
theorem inConvexPosition_of_isSubdiamondConfig_one_one {X : Set EuclideanPlane}
    (h : IsSubdiamondConfig 1 1 X) : InConvexPosition X ∧ X.ncard = 4 := by
  have hcard : X.ncard = 4 := by simpa using h.ncard_eq
  refine ⟨?_, hcard⟩
  rw [isSubdiamondConfig_iff] at h
  rcases h with ⟨D, c, hD, rfl⟩
  rw [isDiamondConfigWithCenter_iff] at hD
  rcases hD with ⟨_, z, s, s', hz, rfl, hs, hs', hinter, rfl⟩
  have h02 : z 0 ≠ z 2 := fun h ↦ absurd (hz.injective h) (by decide)
  have h01 : z 0 ≠ z 1 := fun h ↦ absurd (hz.injective h) (by decide)
  have h1s : z 1 ≠ s := fun h ↦
    hs (hz.collinear_range.subset (by rintro u (rfl | hu) <;> [exact h ▸ ⟨1, rfl⟩; exact hu]))
  have h1s' : z 1 ≠ s' := fun h ↦
    hs' (hz.collinear_range.subset (by rintro u (rfl | hu) <;> [exact h ▸ ⟨1, rfl⟩; exact hu]))
  have hss' : s ≠ s' := by
    rintro rfl
    have hm := (hinter.symm ▸ mem_singleton (z 1)).1
    rw [segment_same] at hm
    exact h1s hm
  have hseg_s : z 1 ∈ openSegment ℝ s s' := openSegment_eq_image_lineMap ℝ s s' ▸
    Sbtw.mem_image_Ioo ⟨mem_segment_iff_wbtw.mp (hinter.symm ▸ mem_singleton _).1, h1s, h1s'⟩
  have hseg_z : z 1 ∈ openSegment ℝ (z 0) (z 2) := by
    obtain ⟨p₀, v, t, hv, ht, hz_eq⟩ := (isStrictCollinearChain_iff z).mp hz
    rw [openSegment_eq_image_lineMap, hz_eq 0, hz_eq 1, hz_eq 2]
    exact Sbtw.mem_image_Ioo (sbtw_of_strictMono_line hv ht (by decide) (by decide))
  have hax0 (i : Fin 3) : perpLin (z 2 - z 0) (z i - z 0) = 0 :=
    (collinear_insert_pair_iff h02).mp (hz.collinear_range.subset
      (by rintro u (rfl | rfl | rfl) <;> exact mem_range_self _))
  have hopp_ax : perpLin (z 2 - z 0) (s - z 0) * perpLin (z 2 - z 0) (s' - z 0) < 0 := by
    obtain ⟨t, ⟨ht0, ht1⟩, hts⟩ := (openSegment_eq_image ℝ s s').subset hseg_s
    dsimp only at hts
    have h0 := hax0 1
    rw [← hts, show (1 - t) • s + t • s' - z 0 = (1 - t) • (s - z 0) + t • (s' - z 0) by module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    have hnz : perpLin (z 2 - z 0) (s - z 0) ≠ 0 := fun h0' ↦ hs <|
      (collinear_affineSpan_pair (z 0) (z 2)).subset fun u hu ↦ by
        rcases hu with rfl | hu
        · exact (mem_affineSpan_pair_iff_perpLin h02).mpr h0'
        · exact (hz.collinear_range.affineSpan_eq_of_ne ⟨0, rfl⟩ ⟨2, rfl⟩ h02).symm ▸
            subset_affineSpan ℝ _ hu
    have heq : perpLin (z 2 - z 0) (s' - z 0) =
        -((1 - t) / t) * perpLin (z 2 - z 0) (s - z 0) := by
      field_simp [ht0.ne']; linarith
    rw [heq]
    nlinarith [div_pos (sub_pos.mpr ht1) ht0, sq_pos_of_ne_zero hnz]
  have hopp_st : perpLin (s' - s) (z 0 - s) * perpLin (s' - s) (z 2 - s) < 0 := by
    obtain ⟨t, ⟨ht0, ht1⟩, htz⟩ := (openSegment_eq_image ℝ (z 0) (z 2)).subset hseg_z
    dsimp only at htz
    have h0 : perpLin (s' - s) (z 1 - s) = 0 :=
      (collinear_insert_pair_iff hss').mp ((mem_segment_iff_wbtw.mp
        (openSegment_subset_segment ℝ s s' hseg_s)).collinear.subset
          (by rintro u (rfl | rfl | rfl) <;> simp))
    rw [← htz, show (1 - t) • z 0 + t • z 2 - s = (1 - t) • (z 0 - s) + t • (z 2 - s) by module,
      map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
    have hnz : perpLin (s' - s) (z 0 - s) ≠ 0 := fun h0' ↦ hs <|
      (collinear_affineSpan_pair s s').subset fun u hu ↦ by
        have hle : affineSpan ℝ ({z 0, z 1} : Set EuclideanPlane) ≤
            affineSpan ℝ ({s, s'} : Set EuclideanPlane) := affineSpan_le.mpr <| by
          rintro w (rfl | rfl)
          · exact (mem_affineSpan_pair_iff_perpLin hss').mpr h0'
          · exact (affineSpan ℝ ({s, s'} : Set EuclideanPlane)).convex.segment_subset
              (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))
              (openSegment_subset_segment ℝ s s' hseg_s)
        rcases hu with rfl | hu
        · exact subset_affineSpan ℝ _ (by simp)
        · exact hle ((hz.collinear_range.affineSpan_eq_of_ne ⟨0, rfl⟩ ⟨1, rfl⟩ h01).symm ▸
            subset_affineSpan ℝ _ hu)
    have heq : perpLin (s' - s) (z 2 - s) =
        -((1 - t) / t) * perpLin (s' - s) (z 0 - s) := by
      field_simp [ht0.ne']; linarith
    rw [heq]
    nlinarith [div_pos (sub_pos.mpr ht1) ht0, sq_pos_of_ne_zero hnz]
  rw [inConvexPosition_iff]
  rintro x ⟨rfl | rfl | ⟨i, rfl⟩, hx1⟩
  · refine not_mem_convexHull_of_opp_perp (perpLin (z 2 - z 0)) hopp_ax fun u ⟨⟨hu, _⟩, hus⟩ ↦ ?_
    rcases hu with rfl | rfl | ⟨i, rfl⟩
    exacts [absurd rfl hus, Or.inl rfl, Or.inr (hax0 i)]
  · refine not_mem_convexHull_of_opp_perp (perpLin (z 2 - z 0))
      (mul_comm (perpLin (z 2 - z 0) (s - z 0)) _ ▸ hopp_ax) fun u ⟨⟨hu, _⟩, hus'⟩ ↦ ?_
    rcases hu with rfl | rfl | ⟨i, rfl⟩
    exacts [Or.inl rfl, absurd rfl hus', Or.inr (hax0 i)]
  · fin_cases i
    · refine not_mem_convexHull_of_opp_perp (perpLin (s' - s)) hopp_st fun u ⟨⟨hu, hu1⟩, hu0⟩ ↦ ?_
      rcases hu with rfl | rfl | ⟨j, rfl⟩
      · exact Or.inr (by simp)
      · exact Or.inr (perpLin_self _)
      · fin_cases j <;> [exact absurd rfl hu0; exact absurd rfl hu1; exact Or.inl rfl]
    · exact absurd rfl hx1
    · refine not_mem_convexHull_of_opp_perp (perpLin (s' - s))
        (mul_comm (perpLin (s' - s) (z 0 - s)) _ ▸ hopp_st) fun u ⟨⟨hu, hu1⟩, hu2⟩ ↦ ?_
      rcases hu with rfl | rfl | ⟨j, rfl⟩
      · exact Or.inr (by simp)
      · exact Or.inr (perpLin_self _)
      · fin_cases j <;> [exact Or.inl rfl; exact absurd rfl hu1; exact absurd rfl hu2]

/-- Any $I_{1,1}$ configuration is equivalent to `stdI11`. -/
theorem configEquiv_stdI11_of_isSubdiamondConfig_one_one {X : Set EuclideanPlane}
    (h : IsSubdiamondConfig 1 1 X) : ConfigEquiv X stdI11 := by
  obtain ⟨hconv, hcard⟩ := inConvexPosition_of_isSubdiamondConfig_one_one h
  exact configEquiv_of_inConvexPosition hconv inConvexPosition_stdI11
    (Set.finite_of_ncard_pos (by omega)) (by rw [stdI11_def]; simp) (hcard.trans stdI11_ncard.symm)

private lemma isSubdiamond_zero_two_of_weights {a b c d : EuclideanPlane}
    (hnc : ¬ Collinear ℝ ({a, b, c} : Set EuclideanPlane)) {w₀ w₁ w₂ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂) (hwsum : w₀ + w₁ + w₂ = 1)
    (hwd : w₀ • a + w₁ • b + w₂ • c = d) :
    IsSubdiamondConfig 0 2 ({a, b, c, d} : Set EuclideanPlane) := by
  have hdet : det2C a b c ≠ 0 := mt collinear_triple_iff_det2C.mpr hnc
  have hS01 : 0 < w₀ + w₁ := add_pos hw₀ hw₁
  let c₀ : EuclideanPlane := (w₀ / (w₀ + w₁)) • a + (w₁ / (w₀ + w₁)) • b
  have hda : det2C c₀ c a ≠ 0 := mul_ne_zero (div_pos hw₁ hS01).ne' hdet |> fun h ↦ by
    rwa [show det2C c₀ c a = (w₁ / (w₀ + w₁)) * det2C a b c by
      simp [det2C, c₀]; field_simp [hS01.ne']; ring]
  have hdb : det2C c₀ c b ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (div_pos hw₀ hS01).ne') hdet |> fun h ↦ by
      rwa [show det2C c₀ c b = -(w₀ / (w₀ + w₁)) * det2C a b c by
        simp [det2C, c₀]; field_simp [hS01.ne']; ring]
  have hdd : det2C a b d ≠ 0 := mul_ne_zero hw₂.ne' hdet |> fun h ↦ by
    rwa [show det2C a b d = w₂ * det2C a b c by
      rw [← hwd, show w₀ = 1 - w₁ - w₂ by linarith]; simp [det2C]; ring]
  have hdc₀ : det2C a b c₀ = 0 := by simp [det2C, c₀]; field_simp [hS01.ne']; ring
  have hc₀_not : c₀ ∉ ({a, b, c, d} : Set EuclideanPlane) := by
    rintro (h | h | h | h)
    exacts [hda (by rw [← h]; simp [det2C]), hdb (by rw [← h]; simp [det2C]),
      hda (by rw [← h]; simp [det2C]), hdd (by rw [← h]; exact hdc₀)]
  have hnc_a := mt collinear_triple_iff_det2C.mp hda
  have hnc_b := mt collinear_triple_iff_det2C.mp hdb
  have hm1 : d = (1 - w₂) • c₀ + w₂ • c := by
    rw [show 1 - w₂ = w₀ + w₁ by linarith]
    dsimp [c₀]; simp only [smul_add, smul_smul]
    rw [mul_div_cancel₀ _ hS01.ne', mul_div_cancel₀ _ hS01.ne', hwd]
  let z : Fin 3 → EuclideanPlane := ![c₀, d, c]
  have hc₀_seg : c₀ ∈ segment ℝ a b :=
    ⟨w₀ / (w₀ + w₁), w₁ / (w₀ + w₁), div_nonneg hw₀.le hS01.le,
      div_nonneg hw₁.le hS01.le, by field_simp [hS01.ne'], rfl⟩
  have hc₀c_ne : c₀ ≠ c := fun h ↦ hc₀_not (Or.inr (Or.inr (Or.inl h)))
  have hinter : segment ℝ a b ∩ segment ℝ c₀ c = {c₀} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hc₀_seg, left_mem_segment _ _ _⟩)
    rintro q ⟨hqab, hqcc⟩
    have hperp_q : perpLin (c - c₀) (q - c₀) = 0 :=
      (mem_affineSpan_pair_iff_perpLin hc₀c_ne).mp <|
        (affineSpan ℝ ({c₀, c} : Set EuclideanPlane)).convex.segment_subset
          (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp)) hqcc
    obtain ⟨t, _, rfl⟩ := (segment_eq_image ℝ a b).subset hqab
    obtain ⟨t₀, _, ht₀⟩ := (segment_eq_image ℝ a b).subset hc₀_seg
    dsimp only at ht₀
    have hperp_0 : perpLin (c - c₀) ((1 - t₀) • a + t₀ • b - c₀) = 0 := by
      rw [ht₀, sub_self, map_zero]
    have hexp (s : ℝ) : perpLin (c - c₀) ((1 - s) • a + s • b - c₀) =
        (1 - s) * perpLin (c - c₀) (a - c₀) + s * perpLin (c - c₀) (b - c₀) := by
      rw [show (1 - s) • a + s • b - c₀ = (1 - s) • (a - c₀) + s • (b - c₀) by module,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hexp t] at hperp_q
    rw [hexp t₀] at hperp_0
    have hna : perpLin (c - c₀) (a - c₀) ≠ 0 := fun h0 ↦
      hnc_a ((collinear_insert_pair_iff hc₀c_ne).mpr h0)
    have hdiff : perpLin (c - c₀) (b - c₀) - perpLin (c - c₀) (a - c₀) ≠ 0 := fun h0 ↦
      hna (by rw [sub_eq_zero.mp h0] at hperp_0; linarith)
    have ht_eq : t = t₀ := sub_eq_zero.mp ((mul_eq_zero.mp (by linarith)).resolve_right hdiff)
    change (1 - t) • a + t • b ∈ ({c₀} : Set EuclideanPlane)
    rw [ht_eq, ht₀, mem_singleton_iff]
  rw [isSubdiamondConfig_iff]
  refine ⟨insert c₀ {a, b, c, d}, c₀, isDiamondConfigWithCenter_iff.mpr
    ⟨by simp, z, a, b, strictChain3_of_mem_Ioo hc₀c_ne ⟨hw₂, by linarith⟩ hm1, rfl,
      fun h ↦ hnc_a (h.subset (by
        rintro _ (rfl | rfl | rfl)
        exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨2, by simp [z]⟩, Or.inl rfl])),
      fun h ↦ hnc_b (h.subset (by
        rintro _ (rfl | rfl | rfl)
        exacts [Or.inr ⟨0, rfl⟩, Or.inr ⟨2, by simp [z]⟩, Or.inl rfl])),
      by simpa [z] using hinter, by rw [range_fin3 z]; ext q; simp [z]; tauto⟩,
    (insert_sdiff_self_of_notMem hc₀_not).symm⟩

/-- Classification of 4-point planar configurations: $L_4$, $T_3$, $I_{0,2}$, or $I_{1,1}$. -/
theorem classification_ncard_eq_four {X : Set EuclideanPlane} (hX : X.ncard = 4) :
    IsLinearConfig 4 X ∨ IsTriangularConfig 3 X ∨
      IsSubdiamondConfig 0 2 X ∨ IsSubdiamondConfig 1 1 X := by
  have hfin : X.Finite := Set.finite_of_ncard_pos (by omega)
  by_cases hcol : Collinear ℝ X
  · exact Or.inl (isLinearConfig_iff.mpr ⟨by norm_num, hfin, hX, hcol⟩)
  by_cases hgen : InGeneralPosition X
  · by_cases hconv : InConvexPosition X
    · exact Or.inr (Or.inr (Or.inr (isSubdiamondConfig_one_one_of_inConvexPosition hconv hX)))
    · right; right; left
      rw [inConvexPosition_iff] at hconv
      push Not at hconv
      obtain ⟨d, hdX, hd_hull⟩ := hconv
      obtain ⟨a, b, c, hab, hac, hbc, hdiff⟩ := ncard_eq_three.mp
        (by rw [Set.ncard_sdiff_singleton_of_mem hdX, hX] : (X \ {d}).ncard = 3)
      have hXeq : X = {a, b, c, d} := by
        rw [← insert_eq_of_mem hdX, ← Set.insert_sdiff_singleton, hdiff]; ext; simp; tauto
      have hne : a ≠ d ∧ b ≠ d ∧ c ≠ d := ⟨fun h ↦ (hdiff ▸ by simp : a ∈ X \ {d}).2 h,
        fun h ↦ (hdiff ▸ by simp : b ∈ X \ {d}).2 h, fun h ↦ (hdiff ▸ by simp : c ∈ X \ {d}).2 h⟩
      rw [hXeq] at hgen hd_hull ⊢
      rw [inGeneralPosition_iff_forall_triple] at hgen
      have hnc := hgen (by simp) (by simp) (by simp) hab hbc hac
      have hsub : ({a, b, c} : Set EuclideanPlane) = {a, b, c, d} \ {d} := by rw [← hXeq, hdiff]
      obtain ⟨w, hw0, _, hwsum, hwd⟩ := exists_weights_fin_of_mem_convexHull ![a, b, c]
        (fun _ h ↦ by rcases h with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩])
        (hsub ▸ hd_hull)
      have hwpos (i : Fin 3) : 0 < w i := lt_of_le_of_ne (hw0 i) fun h0 ↦ by
        rw [Fin.sum_univ_three] at hwsum hwd
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hwd
        fin_cases i
        · have h0' : w 0 = 0 := h0.symm
          simp only [h0', zero_smul, zero_add] at hwsum hwd
          exact hgen (by simp) (by simp) (by simp) hbc hne.2.2 hne.2.1
            ((mem_segment_iff_wbtw.mp ⟨w 1, w 2, hw0 1, hw0 2, hwsum, hwd⟩).collinear.subset
              (by intro x; simp; tauto))
        · have h0' : w 1 = 0 := h0.symm
          simp only [h0', zero_smul, add_zero] at hwsum hwd
          exact hgen (by simp) (by simp) (by simp) hac hne.2.2 hne.1
            ((mem_segment_iff_wbtw.mp ⟨w 0, w 2, hw0 0, hw0 2, hwsum, hwd⟩).collinear.subset
              (by intro x; simp; tauto))
        · have h0' : w 2 = 0 := h0.symm
          simp only [h0', zero_smul, add_zero] at hwsum hwd
          exact hgen (by simp) (by simp) (by simp) hab hne.2.1 hne.1
            ((mem_segment_iff_wbtw.mp ⟨w 0, w 1, hw0 0, hw0 1, hwsum, hwd⟩).collinear.subset
              (by intro x; simp; tauto))
      rw [Fin.sum_univ_three] at hwsum hwd
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hwd
      exact isSubdiamond_zero_two_of_weights hnc (hwpos 0) (hwpos 1) (hwpos 2) hwsum hwd
  · right; left
    rw [inGeneralPosition_iff_forall_triple] at hgen
    push Not at hgen
    obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hac, hcol3⟩ := hgen
    have hsub : ({a, b, c} : Set EuclideanPlane) ⊆ X := by
      rintro _ (rfl | rfl | rfl) <;> assumption
    have hcard4 : (X \ {a, b, c}).ncard = 1 := by
      rw [Set.ncard_sdiff hsub (Set.toFinite _), hX, ncard_insert_of_notMem (by simp [hab, hac]),
        ncard_pair hbc]
    obtain ⟨s, hsdiff⟩ := ncard_eq_one.mp hcard4
    have hXeq : X = insert s {a, b, c} := by
      rw [← Set.union_sdiff_cancel hsub, hsdiff, Set.union_singleton]
    have mk_chain (u v w : EuclideanPlane) (hset : ({u, v, w} : Set EuclideanPlane) = {a, b, c})
        (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (hw : Wbtw ℝ u v w) :
        IsTriangularConfig 3 X := by
      obtain ⟨t, ht, hvt⟩ := eq_line_of_mem_segment_ne hw.mem_segment huv.symm hvw
      have hrg : Set.range ![u, v, w] = {a, b, c} := by rw [range_fin3]; exact hset
      refine isTriangularConfig_iff.mpr ⟨by norm_num, ![u, v, w], s,
        strictChain3_of_mem_Ioo huw ht hvt, ?_, ?_⟩
      · rwa [hrg, ← hXeq]
      · rw [hrg, ← hXeq]
    rcases hcol3.wbtw_or_wbtw_or_wbtw with h | h | h
    exacts [mk_chain a b c rfl hab hbc hac h,
      mk_chain b c a (by ext; simp; tauto) hbc hac.symm hab.symm h,
      mk_chain c a b (by ext; simp; tauto) hac.symm hab hbc.symm h]

/-- Every 4-point planar configuration is equivalent to `stdLinear 4`, `stdTriangular 3`,
`stdI02`, or `stdI11`. -/
theorem configEquiv_classification_ncard_eq_four {X : Set EuclideanPlane} (hX : X.ncard = 4) :
    ConfigEquiv X (stdLinear 4) ∨ ConfigEquiv X (stdTriangular 3) ∨
      ConfigEquiv X stdI02 ∨ ConfigEquiv X stdI11 := by
  rcases classification_ncard_eq_four hX with h | h | h | h
  exacts [Or.inl h.configEquiv_stdLinear,
    Or.inr (Or.inl h.configEquiv_stdTriangular),
    Or.inr (Or.inr (Or.inl (configEquiv_stdI02_of_isSubdiamondConfig_zero_two h))),
    Or.inr (Or.inr (Or.inr (configEquiv_stdI11_of_isSubdiamondConfig_one_one h)))]

/-- General counting partition identity: $\sum_i \#_{Z_i}(X) = \binom{|X|}{k}$ for a complete
pairwise non-equivalent list of `k`-point configurations `Z`. -/
theorem subconfigCount_sum_partition {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {m k : ℕ} (Z : Fin m → Set E)
    (hZcard : ∀ i, (Z i).ncard = k) (hZne : ∀ i j, i ≠ j → ¬ ConfigEquiv (Z i) (Z j))
    {X : Set F} (hfin : X.Finite) (hcov : ∀ S ⊆ X, S.ncard = k → ∃ i, ConfigEquiv S (Z i)) :
    ∑ i : Fin m, subconfigCount (Z i) X = X.ncard.choose k := by
  classical
  let P : Finset (Finset F) := hfin.toFinset.powersetCard k
  let Pi : Fin m → Finset (Finset F) := fun i ↦ P.filter fun s ↦ ConfigEquiv (s : Set F) (Z i)
  have hdisj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint Pi :=
    fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun s hs1 hs2 ↦ (hZne i j hij)
      ((Finset.mem_filter.mp hs1).2.symm.trans (Finset.mem_filter.mp hs2).2)
  have hunion : Finset.univ.biUnion Pi = P := by
    ext s
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Pi, P]
    exact ⟨fun ⟨_, h1, _⟩ ↦ h1, fun hs ↦ by
      obtain ⟨hsX, hsk⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨i, hi⟩ := hcov (s : Set F) (fun _ hz ↦ hfin.mem_toFinset.mp (hsX hz))
        (by rw [Set.ncard_coe_finset, hsk])
      exact ⟨i, hs, hi⟩⟩
  have hcard_i (i : Fin m) : (Pi i).card = subconfigCount (Z i) X := by
    rw [subconfigCount_def]
    have himg : ((↑) : Finset F → Set F) '' (Pi i : Set (Finset F)) =
        {S : Set F | S ⊆ X ∧ ConfigEquiv S (Z i)} := by
      ext S
      simp only [mem_image, Finset.mem_coe, Finset.mem_filter, Pi, P, Finset.mem_powersetCard]
      constructor
      · rintro ⟨s, ⟨⟨hsX, _⟩, hsZ⟩, rfl⟩
        exact ⟨fun _ hz ↦ hfin.mem_toFinset.mp (hsX hz), hsZ⟩
      · rintro ⟨hSX, hSZ⟩
        have hSfin : S.Finite := hfin.subset hSX
        refine ⟨hSfin.toFinset, ⟨⟨fun _ hz ↦ hfin.mem_toFinset.mpr (hSX (hSfin.mem_toFinset.mp hz)),
          by rw [← Set.ncard_eq_toFinset_card S hSfin, hSZ.ncard_eq, hZcard i]⟩,
          by simpa [hSfin.coe_toFinset] using hSZ⟩, hSfin.coe_toFinset⟩
    rw [← himg, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]
  calc ∑ i : Fin m, subconfigCount (Z i) X = ∑ i : Fin m, (Pi i).card := by simp_rw [hcard_i]
    _ = (Finset.univ.biUnion Pi).card := (Finset.card_biUnion hdisj).symm
    _ = P.card := by rw [hunion]
    _ = X.ncard.choose k := by rw [Finset.card_powersetCard, ← Set.ncard_eq_toFinset_card X hfin]

/-- Counting identity for size 3: $\#_{L_3}(X) + \#_{T_2}(X) = \binom{|X|}{3}$. -/
theorem subconfigCount_three_add {X : Set EuclideanPlane} (hfin : X.Finite) :
    subconfigCount (stdLinear 3) X + subconfigCount (stdTriangular 2) X = X.ncard.choose 3 := by
  have hsum := subconfigCount_sum_partition ![stdLinear 3, stdTriangular 2]
    (fun i ↦ by fin_cases i; exacts [stdLinear_ncard 3, stdTriangular_ncard 2])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, not_configEquiv_stdLinear3_stdTriangular2,
        fun h ↦ not_configEquiv_stdLinear3_stdTriangular2 h.symm, absurd rfl hij])
    hfin (fun S _ hS ↦ (configEquiv_classification_ncard_eq_three hS).elim
      (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩))
  simpa [Fin.sum_univ_two] using hsum

/-- Relative extreme points of `stdI02`: the three outer vertices `{(0,0), (1,0), (0,1)}`. -/
theorem relExtremePoints_stdI02 :
    relExtremePoints stdI02 = {planePt 0 0, planePt 1 0, planePt 0 1} := by
  ext x
  simp only [mem_relExtremePoints_iff, isRelConvex_iff, rch_def, mem_insert_iff,
    mem_singleton_iff]
  refine ⟨fun ⟨hx, hrel⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [stdI02_def] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · have hmem : planePt (1 / 4) (1 / 4) ∈
          convexHull ℝ (stdI02 \ {planePt (1 / 4) (1 / 4)}) ∩ stdI02 :=
        ⟨convexHull_mono (s := {planePt 0 0, planePt 1 0, planePt 0 1}) (by
          rintro _ (rfl | rfl | rfl) <;> rw [stdI02_def] <;> simp [planePt_ext_iff])
          (interior_subset interior_stdTriangle), by rw [stdI02_def]; simp⟩
      exact False.elim ((hrel.subset hmem).2 rfl)
  · have mk (ℓ : EuclideanPlane →ₗ[ℝ] ℝ) (c : ℝ) (hx : x ∈ stdI02)
        (hs : ∀ q ∈ stdI02 \ {x}, ℓ q ≤ c) (hl : c < ℓ x) :=
      mem_relExtremePoints_iff.mp (mem_relExtremePoints_of_sep hx ℓ c hs hl)
    rcases h with rfl | rfl | rfl
    · simpa [isRelConvex_iff, rch_def] using mk (-(coordLin 0 + coordLin 1)) (-1 / 2)
        (by rw [stdI02_def]; simp) (fun q ⟨hq, hq0⟩ ↦ by
          rw [stdI02_def] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact absurd rfl hq0
          · simp; norm_num
          · simp; norm_num
          · simp; norm_num) (by simp; norm_num)
    · simpa [isRelConvex_iff, rch_def] using mk (coordLin 0) (1 / 4)
        (by rw [stdI02_def]; simp) (fun q ⟨hq, hq1⟩ ↦ by
          rw [stdI02_def] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · simp
          · exact absurd rfl hq1
          · simp
          · simp) (by simp; norm_num)
    · simpa [isRelConvex_iff, rch_def] using mk (coordLin 1) (1 / 4)
        (by rw [stdI02_def]; simp) (fun q ⟨hq, hq2⟩ ↦ by
          rw [stdI02_def] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · simp
          · simp
          · exact absurd rfl hq2
          · simp) (by simp; norm_num)

/-- Relative extreme points of `stdI11`: `relExtremePoints stdI11 = stdI11`. -/
theorem relExtremePoints_stdI11 : relExtremePoints stdI11 = stdI11 :=
  relExtremePoints_eq_self_of_inConvexPosition inConvexPosition_stdI11

/-- Number of $T_2$ subconfigurations in $I_{0,2}$: $\#_{T_2}(I_{0,2}) = 4$. -/
theorem subconfigCount_stdT2_stdI02 : subconfigCount (stdTriangular 2) stdI02 = 4 := by
  have hsum := subconfigCount_three_add stdI02_finite
  have hzero : subconfigCount (stdLinear 3) stdI02 = 0 := by
    rw [subconfigCount_def, Set.ncard_eq_zero (s := {S : Set EuclideanPlane |
        S ⊆ stdI02 ∧ ConfigEquiv S (stdLinear 3)})
        (stdI02_finite.finite_subsets.subset fun _ h ↦ h.1)]
    ext S
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hS heq
    have hc : S.encard = 3 := heq.encard_eq.trans
      ((stdLinear_finite 3).encard_eq_coe.trans (by rw [← Set.ncard_def, stdLinear_ncard]; rfl))
    rw [configEquiv_def] at heq
    obtain ⟨f⟩ := heq
    have hgen := inGeneralPosition_stdI02
    rw [inGeneralPosition_def] at hgen
    exact hgen S hS hc
      (f.collinear_iff_univ.mp (stdLinear_def 3 ▸ (strictChain_planeX 3).collinear_range))
  rw [hzero, zero_add, stdI02_ncard] at hsum
  simpa using hsum

/-- Number of $T_2$ subconfigurations in $T_3$: $\#_{T_2}(T_3) = 3$. -/
theorem subconfigCount_stdT2_stdT3 : subconfigCount (stdTriangular 2) (stdTriangular 3) = 3 := by
  have hsum := subconfigCount_three_add (stdTriangular_finite 3)
  have hone : subconfigCount (stdLinear 3) (stdTriangular 3) = 1 := by
    rw [subconfigCount_def, show {S : Set EuclideanPlane |
          S ⊆ stdTriangular 3 ∧ ConfigEquiv S (stdLinear 3)} = {stdLinear 3} by
      ext S
      simp only [mem_ofPred_eq, mem_singleton_iff]
      constructor
      · rintro ⟨hS, heq⟩
        have hcard : S.ncard = 3 := heq.ncard_eq.trans (stdLinear_ncard 3)
        rw [configEquiv_def] at heq
        obtain ⟨f⟩ := heq
        have hcol :=
          f.collinear_iff_univ.mp (stdLinear_def 3 ▸ (strictChain_planeX 3).collinear_range)
        have hnot : planePt 0 1 ∉ S := fun h01 ↦ by
          have hsub : S \ {planePt 0 1} ⊆ stdLinear 3 := fun q ⟨hqS, hqn⟩ ↦
            (stdTriangular_def 3 ▸ hS hqS).resolve_left hqn
          obtain ⟨a, b, hab, hdiff⟩ :=
            ncard_eq_two.mp (by rw [Set.ncard_sdiff_singleton_of_mem h01, hcard])
          have ha_in : a ∈ S \ {planePt 0 1} := by rw [hdiff]; simp
          have hb_in : b ∈ S \ {planePt 0 1} := by rw [hdiff]; simp
          obtain ⟨i, rfl⟩ := mem_stdLinear_iff.mp (hsub ha_in)
          obtain ⟨j, rfl⟩ := mem_stdLinear_iff.mp (hsub hb_in)
          have hd := collinear_triple_iff_det2C.mp (hcol.subset (by
            rintro _ (rfl | rfl | rfl); exacts [ha_in.1, hb_in.1, h01]))
          simp [det2C] at hd
          exact hab (congrArg (planePt · 0) (by linarith : (i : ℝ) = j))
        exact eq_of_subset_of_ncard_le (fun q hqS ↦
          (stdTriangular_def 3 ▸ hS hqS).resolve_left fun h ↦ hnot (h ▸ hqS))
          (by rw [hcard, stdLinear_ncard]) (stdLinear_finite 3)
      · rintro rfl
        exact ⟨stdTriangular_def 3 ▸ subset_insert _ _, ConfigEquiv.refl _⟩]
    simp
  rw [hone, stdTriangular_ncard] at hsum
  norm_num at hsum
  omega

/-- Pairwise non-equivalence of $L_4$, $T_3$, $I_{0,2}$, and $I_{1,1}$. -/
theorem pairwise_not_configEquiv_four :
    ¬ ConfigEquiv (stdLinear 4) (stdTriangular 3) ∧
      ¬ ConfigEquiv (stdLinear 4) stdI02 ∧
      ¬ ConfigEquiv (stdLinear 4) stdI11 ∧
      ¬ ConfigEquiv (stdTriangular 3) stdI02 ∧
      ¬ ConfigEquiv (stdTriangular 3) stdI11 ∧
      ¬ ConfigEquiv stdI02 stdI11 := by
  have hL : (relExtremePoints (stdLinear 4)).ncard = 2 := by
    rw [relExtremePoints_stdLinear (by norm_num), ncard_pair (by simp [planePt_ext_iff])]
  have hT : (relExtremePoints (stdTriangular 3)).ncard = 3 := by
    rw [relExtremePoints_stdTriangular (by norm_num),
      ncard_insert_of_notMem (by simp [planePt_ext_iff]),
      ncard_pair (by simp [planePt_ext_iff])]
  have h0 : (relExtremePoints stdI02).ncard = 3 := by
    rw [relExtremePoints_stdI02, ncard_insert_of_notMem (by simp [planePt_ext_iff]),
      ncard_pair (by simp [planePt_ext_iff])]
  have h1 : (relExtremePoints stdI11).ncard = 4 := by
    rw [relExtremePoints_stdI11, stdI11_ncard]
  have neR {A B : Set EuclideanPlane}
      (hne : (relExtremePoints A).ncard ≠ (relExtremePoints B).ncard)
      (h : ConfigEquiv A B) : False := hne h.relExtremePoints.ncard_eq
  refine ⟨neR (by omega), neR (by omega), neR (by omega), fun h ↦ ?_,
    neR (by omega), neR (by omega)⟩
  have hc := h.subconfigCount_eq (Z := stdTriangular 2)
  rw [subconfigCount_stdT2_stdT3, subconfigCount_stdT2_stdI02] at hc
  omega

/-- Counting identity for size 4:
$\#_{L_4}(X) + \#_{T_3}(X) + \#_{I_{0,2}}(X) + \#_{I_{1,1}}(X) = \binom{|X|}{4}$. -/
theorem subconfigCount_four_add {X : Set EuclideanPlane} (hfin : X.Finite) :
    subconfigCount (stdLinear 4) X + subconfigCount (stdTriangular 3) X +
      subconfigCount stdI02 X + subconfigCount stdI11 X = X.ncard.choose 4 := by
  have hsum := subconfigCount_sum_partition ![stdLinear 4, stdTriangular 3, stdI02, stdI11]
    (fun i ↦ by fin_cases i; exacts [stdLinear_ncard 4, stdTriangular_ncard 3,
      stdI02_ncard, stdI11_ncard])
    (fun i j hij ↦ by
      have hp := pairwise_not_configEquiv_four
      fin_cases i <;> fin_cases j
      exacts [absurd rfl hij, hp.1, hp.2.1, hp.2.2.1,
        fun h ↦ hp.1 h.symm, absurd rfl hij, hp.2.2.2.1, hp.2.2.2.2.1,
        fun h ↦ hp.2.1 h.symm, fun h ↦ hp.2.2.2.1 h.symm, absurd rfl hij, hp.2.2.2.2.2,
        fun h ↦ hp.2.2.1 h.symm, fun h ↦ hp.2.2.2.2.1 h.symm,
        fun h ↦ hp.2.2.2.2.2 h.symm, absurd rfl hij])
    hfin (fun S _ hS ↦ by
      rcases configEquiv_classification_ncard_eq_four hS with h | h | h | h
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩])
  simpa [Fin.sum_univ_four, add_assoc] using hsum

end SmallSizeClassification

end Papers.arxiv_2407_17210
