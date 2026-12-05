module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Weis, "A note on faces of convex
   sets", arXiv:2404.00832 (v1), https://arxiv.org/abs/2404.00832. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00832.Defs
public import Papers.arxiv_2404_00832.FinestLocallyConvex
public import Papers.arxiv_2404_00832.FaceGenerated
public import Mathlib.Tactic.TFAE
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith

/-!
# Face Partitions and Intersection Properties of Convex Sets

This module formalizes Section 5 (`\label{sec:prior-work}`, lines 653–874) of Stephan Weis,
*A note on faces of convex sets* (`arXiv:2404.00832v1`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.«arxiv-2404.00832».subset_isExtreme_of_rai_inter_nonempty`,
  `Papers.«arxiv-2404.00832».faceGen_subset_iff_mem`, and
  `Papers.«arxiv-2404.00832».faceGen_eq_of_mem_rai` (Lemma `\label{lem:relint}`).
- `Papers.«arxiv-2404.00832».isExtreme_sdiff_rai` and
  `Papers.«arxiv-2404.00832».convex_rai` (Lemma `\label{lem:ri-convex}`).
- `Papers.«arxiv-2404.00832».isExtreme_tfae` (Corollary `\label{cor:extreme}`).
- `Papers.«arxiv-2404.00832».raiFaceFamily`, `Papers.«arxiv-2404.00832».nonemptyRaiFaceFamily`,
  `Papers.«arxiv-2404.00832».raiFaceFamily_eq`,
  `Papers.«arxiv-2404.00832».isPartition_nonemptyRaiFaceFamily`, and
  `Papers.«arxiv-2404.00832».raiFaceEquiv` (Corollary `\label{cor:partition}`).
- `Papers.«arxiv-2404.00832».isPartition_rai_faceGen_of_isExtreme` and
  `Papers.«arxiv-2404.00832».not_isExtreme_Ioo_Icc` (Remark on partitions of extreme sets).
- `Papers.«arxiv-2404.00832».mem_rai_face_tfae` (Corollary `\label{cor:char-ri-F}`) and
  `Papers.«arxiv-2404.00832».mem_rai_faceGen_tfae` (Corollary `\label{cor:char-ri-Fx}`).
- `Papers.«arxiv-2404.00832».faceGen_inter`, `Papers.«arxiv-2404.00832».rai_faceGen_inter`, and
  `Papers.«arxiv-2404.00832».affineSpan_faceGen_inter` (Proposition `\label{pro:intersection}`).
- `Papers.«arxiv-2404.00832».face_inter_eq_inter_faces` and
  `Papers.«arxiv-2404.00832».face_inter_eq_inter_faces_of_finiteDimensional`
  (Corollary `\label{cor:face-in-intersection}`).
- `Papers.«arxiv-2404.00832».ExistsFaceOfInterNotInterOfFaces` (Open Problem) and
  `Papers.«arxiv-2404.00832».zero_not_iInter_faces_Ioo` (Example).
-/

public section

open Set AffineSubspace
open scoped Pointwise Convex

namespace Papers.arxiv_2404_00832

section FacePartition

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Relative algebraic interiors, extreme sets, and generated faces -/

/-- **Lemma (`\label{lem:relint}`, part 1)**: if `C ⊆ K` is convex, `E` is an extreme subset
of `K`, and `rai C` meets `E`, then `C ⊆ E`. -/
theorem subset_isExtreme_of_rai_inter_nonempty {K C E : Set V}
    (_hC : Convex ℝ C) (hCK : C ⊆ K) (hE : IsExtreme ℝ K E)
    (hne : (rai C ∩ E).Nonempty) : C ⊆ E := by
  obtain ⟨x, hxrai, hxE⟩ := hne
  intro y hyC
  rcases eq_or_ne y x with rfl | hyx
  · exact hxE
  have hdir : x - y ∈ (affineSpan ℝ C).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ C hxrai.1) (subset_affineSpan ℝ C hyC)
  obtain ⟨ε, hε, hball⟩ := hxrai.2 (x - y) hdir
  set r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hzC : x + r • (x - y) ∈ C := hball r (by rw [abs_of_pos hr]; exact half_lt_self hε)
  have hr1 : 0 < 1 + r := by linarith
  have hxseg : x ∈ openSegment ℝ y (x + r • (x - y)) := by
    refine ⟨r / (1 + r), 1 / (1 + r), div_pos hr hr1, div_pos zero_lt_one hr1, ?_, ?_⟩
    · rw [← add_div, add_comm r 1, div_self hr1.ne']
    · calc
        (r / (1 + r)) • y + (1 / (1 + r)) • (x + r • (x - y))
          = ((1 / (1 + r)) * (1 + r)) • x + ((r / (1 + r)) - (1 / (1 + r)) * r) • y := by
              simp only [smul_add, smul_sub, smul_smul]
              module
        _ = (1 : ℝ) • x + (0 : ℝ) • y := by
              congr 1
              · congr 1
                field [hr1.ne']
              · congr 1
                field [hr1.ne']
        _ = x := by simp
  exact hE.left_mem_of_mem_openSegment (hCK hyC) (hCK hzC) hxE hxseg

/-- **Lemma (`\label{lem:relint}`, part 2)**: for a convex face `F` of `K` and `x : V`,
`faceGen K x ⊆ F` if and only if `x ∈ F`. -/
theorem faceGen_subset_iff_mem {K F : Set V} (hF : Set.IsConvexFace K F) (x : V) :
    faceGen K x ⊆ F ↔ x ∈ F :=
  ⟨fun h ↦ h (mem_faceGen_self K x), faceGen_subset_of_mem hF⟩

/-- **Lemma (`\label{lem:relint}`, part 3)**: if `F` is a convex face of a convex set `K` and
`x ∈ rai F`, then `faceGen K x = F`. -/
theorem faceGen_eq_of_mem_rai {K F : Set V} (hK : Convex ℝ K) (hF : Set.IsConvexFace K F)
    {x : V} (hx : x ∈ rai F) : faceGen K x = F := by
  apply Subset.antisymm (faceGen_subset_of_mem hF hx.1)
  have hxK : x ∈ K := hF.isExtreme.subset hx.1
  exact subset_isExtreme_of_rai_inter_nonempty hF.convex hF.isExtreme.subset
    (isExtreme_faceGen hK hxK) ⟨x, hx, mem_faceGen_self K x⟩

private lemma convex_comb_mem_rai_of_left {K : Set V} (hK : Convex ℝ K) {x y : V}
    (hx : x ∈ rai K) (hy : y ∈ K) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • x + b • y ∈ rai K := by
  refine ⟨hK hx.1 hy ha.le hb hab, fun v hv ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := hx.2 v hv
  refine ⟨a * ε, mul_pos ha hε, fun t ht ↦ ?_⟩
  have hta : |t / a| < ε := by
    rw [abs_div, abs_of_pos ha, div_lt_iff₀' ha]
    exact ht
  have hcomb : (a • x + b • y) + t • v = a • (x + (t / a) • v) + b • y := by
    calc
      (a • x + b • y) + t • v = a • x + (a * (t / a)) • v + b • y := by
          rw [mul_div_cancel₀ _ ha.ne', add_right_comm]
      _ = a • (x + (t / a) • v) + b • y := by
          rw [smul_add, smul_smul]
  rw [hcomb]
  exact hK (hball (t / a) hta) hy ha.le hb hab

/-- **Lemma (`\label{lem:ri-convex}`, part 1)**: for a convex set `K`, the complement
`K \ rai K` is an extreme subset of `K`. -/
theorem isExtreme_sdiff_rai {K : Set V} (hK : Convex ℝ K) : IsExtreme ℝ K (K \ rai K) where
  subset := sdiff_subset
  left_mem_of_mem_openSegment x hx y hy z hz hzseg := by
    refine ⟨hx, fun hxrai ↦ hz.2 ?_⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hzseg
    exact convex_comb_mem_rai_of_left hK hxrai hy ha hb.le hab

/-- **Lemma (`\label{lem:ri-convex}`, part 2)**: the relative algebraic interior `rai K` of a
convex set `K` is convex. -/
theorem convex_rai {K : Set V} (hK : Convex ℝ K) : Convex ℝ (rai K) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | hapos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  · exact convex_comb_mem_rai_of_left hK hx hy.1 hapos hb hab

/-- **Corollary (`\label{cor:extreme}`)**: for a subset `S ⊆ K` of a convex set `K`, being an
extreme set of `K`, containing `faceGen K x` for every `x ∈ S`, and equaling
`⋃ x ∈ S, faceGen K x` are equivalent. -/
theorem isExtreme_tfae {K S : Set V} (hK : Convex ℝ K) (hSK : S ⊆ K) :
    List.TFAE [IsExtreme ℝ K S, ∀ x ∈ S, faceGen K x ⊆ S, S = ⋃ x ∈ S, faceGen K x] := by
  tfae_have 1 → 2 := fun hS x hx ↦
    subset_isExtreme_of_rai_inter_nonempty (convex_faceGen hK (hSK hx))
      (faceGen_subset hK (hSK hx)) hS ⟨x, mem_rai_faceGen hK (hSK hx), hx⟩
  tfae_have 2 → 3 := fun h ↦ Subset.antisymm
    (fun x hx ↦ mem_iUnion₂.mpr ⟨x, hx, mem_faceGen_self K x⟩) (iUnion₂_subset h)
  tfae_have 3 → 1 := fun h ↦
    h ▸ isExtreme_iUnion fun x ↦ isExtreme_iUnion fun hx ↦ isExtreme_faceGen hK (hSK hx)
  tfae_finish

/-- `S ⊆ K` is an extreme subset of convex `K` iff `faceGen K x ⊆ S` for every `x ∈ S`. -/
theorem isExtreme_iff_forall_faceGen_subset {K S : Set V} (hK : Convex ℝ K) (hSK : S ⊆ K) :
    IsExtreme ℝ K S ↔ ∀ x ∈ S, faceGen K x ⊆ S :=
  (isExtreme_tfae hK hSK).out 1 2

/-- `S ⊆ K` is an extreme subset of convex `K` iff `S = ⋃ x ∈ S, faceGen K x`. -/
theorem isExtreme_iff_eq_biUnion_faceGen {K S : Set V} (hK : Convex ℝ K) (hSK : S ⊆ K) :
    IsExtreme ℝ K S ↔ S = ⋃ x ∈ S, faceGen K x :=
  (isExtreme_tfae hK hSK).out 1 3

/-- For `S ⊆ K` with `K` convex, `∀ x ∈ S, faceGen K x ⊆ S` iff `S = ⋃ x ∈ S, faceGen K x`. -/
theorem forall_faceGen_subset_iff_eq_biUnion_faceGen {K S : Set V} (hK : Convex ℝ K)
    (hSK : S ⊆ K) : (∀ x ∈ S, faceGen K x ⊆ S) ↔ S = ⋃ x ∈ S, faceGen K x :=
  (isExtreme_tfae hK hSK).out 2 3

/-! ### Partitions into relative algebraic interiors of faces -/

/-- The family $\mathfrak{U}_1 = \{\mathrm{rai}(F_K(x)) \mid x \in K\}$ of relative algebraic
interiors of point-generated faces of `K`. -/
@[expose] def raiFaceFamily (K : Set V) : Set (Set V) :=
  (fun x ↦ rai (faceGen K x)) '' K

theorem raiFaceFamily_def (K : Set V) :
    raiFaceFamily K = (fun x ↦ rai (faceGen K x)) '' K := rfl

@[simp]
theorem mem_raiFaceFamily {K : Set V} {U : Set V} :
    U ∈ raiFaceFamily K ↔ ∃ x ∈ K, rai (faceGen K x) = U := Iff.rfl

/-- The family $\mathfrak{U}_2 = \{\mathrm{rai}(F) \mid F \text{ a convex face of } K\}
\setminus \{\emptyset\}$ of nonempty relative algebraic interiors of convex faces of `K`. -/
@[expose] def nonemptyRaiFaceFamily (K : Set V) : Set (Set V) :=
  {U : Set V | ∃ F : Set V, Set.IsConvexFace K F ∧ rai F = U} \ {∅}

theorem nonemptyRaiFaceFamily_def (K : Set V) :
    nonemptyRaiFaceFamily K =
      {U : Set V | ∃ F : Set V, Set.IsConvexFace K F ∧ rai F = U} \ {∅} := rfl

@[simp]
theorem mem_nonemptyRaiFaceFamily {K : Set V} {U : Set V} :
    U ∈ nonemptyRaiFaceFamily K ↔
      (∃ F : Set V, Set.IsConvexFace K F ∧ rai F = U) ∧ U.Nonempty := by
  simp [nonemptyRaiFaceFamily_def, Set.nonempty_iff_ne_empty]

/-- **Corollary (`\label{cor:partition}`, part 1)**: $\mathfrak{U}_1 = \mathfrak{U}_2$ for
any convex set `K`. -/
theorem raiFaceFamily_eq {K : Set V} (hK : Convex ℝ K) :
    raiFaceFamily K = nonemptyRaiFaceFamily K := by
  ext U
  simp only [mem_raiFaceFamily, mem_nonemptyRaiFaceFamily]
  constructor
  · rintro ⟨x, hxK, rfl⟩
    exact ⟨⟨faceGen K x, isConvexFace_faceGen hK hxK, rfl⟩, ⟨x, mem_rai_faceGen hK hxK⟩⟩
  · rintro ⟨⟨F, hF, rfl⟩, x, hxF⟩
    exact ⟨x, hF.isExtreme.subset hxF.1, congrArg rai (faceGen_eq_of_mem_rai hK hF hxF)⟩

/-- **Corollary (`\label{cor:partition}`, part 2)**: `nonemptyRaiFaceFamily K` is a partition
of `K` (nonempty, pairwise disjoint members whose union is `K`). -/
theorem isPartition_nonemptyRaiFaceFamily {K : Set V} (hK : Convex ℝ K) :
    (∀ U ∈ nonemptyRaiFaceFamily K, U.Nonempty) ∧
      (nonemptyRaiFaceFamily K).PairwiseDisjoint id ∧
      ⋃₀ nonemptyRaiFaceFamily K = K := by
  refine ⟨fun _ hU ↦ (mem_nonemptyRaiFaceFamily.mp hU).2, ?_, ?_⟩
  · intro U hU W hW hUW
    rw [Function.onFun, id_eq, id_eq, Set.disjoint_left]
    intro x hxU hxW
    obtain ⟨⟨F, hF, rfl⟩, _⟩ := mem_nonemptyRaiFaceFamily.mp hU
    obtain ⟨⟨G, hG, rfl⟩, _⟩ := mem_nonemptyRaiFaceFamily.mp hW
    have hFG : F = G :=
      (faceGen_eq_of_mem_rai hK hF hxU).symm.trans (faceGen_eq_of_mem_rai hK hG hxW)
    exact hUW (congrArg rai hFG)
  · rw [← raiFaceFamily_eq hK]
    apply Subset.antisymm
    · rintro y ⟨_, ⟨x, hxK, rfl⟩, hy⟩
      exact faceGen_subset hK hxK hy.1
    · intro x hxK
      exact ⟨rai (faceGen K x), ⟨x, hxK, rfl⟩, mem_rai_faceGen hK hxK⟩

/-- **Corollary (`\label{cor:partition}`, part 3)**: the map `F ↦ rai F` is a bijection from
convex faces of `K` with nonempty relative algebraic interior onto `nonemptyRaiFaceFamily K`. -/
@[expose] noncomputable def raiFaceEquiv {K : Set V} (hK : Convex ℝ K) :
    {F : Set V // Set.IsConvexFace K F ∧ (rai F).Nonempty} ≃ nonemptyRaiFaceFamily K :=
  Equiv.ofBijective
    (fun F ↦ ⟨rai F.1, mem_nonemptyRaiFaceFamily.mpr ⟨⟨F.1, F.2.1, rfl⟩, F.2.2⟩⟩)
    ⟨by
      rintro ⟨F, hF, x, hxF⟩ ⟨G, hG, _⟩ hEq
      have hraiEq : rai F = rai G := congrArg Subtype.val hEq
      have hxG : x ∈ rai G := hraiEq ▸ hxF
      ext1
      exact (faceGen_eq_of_mem_rai hK hF hxF).symm.trans (faceGen_eq_of_mem_rai hK hG hxG),
     by
      rintro ⟨U, hU⟩
      obtain ⟨⟨F, hF, rfl⟩, hne⟩ := mem_nonemptyRaiFaceFamily.mp hU
      exact ⟨⟨F, hF, hne⟩, rfl⟩⟩

@[simp]
theorem raiFaceEquiv_apply {K : Set V} (hK : Convex ℝ K)
    (F : {F : Set V // Set.IsConvexFace K F ∧ (rai F).Nonempty}) :
    ((raiFaceEquiv hK F : nonemptyRaiFaceFamily K) : Set V) = rai F.1 := rfl

/-- **Remark (part 1)**: every extreme subset `E` of a convex set `K` is partitioned by
`{rai (faceGen K x) | x ∈ E}`. -/
theorem isPartition_rai_faceGen_of_isExtreme {K E : Set V} (hK : Convex ℝ K)
    (hE : IsExtreme ℝ K E) :
    let ℰ : Set (Set V) := (fun x ↦ rai (faceGen K x)) '' E
    (∀ U ∈ ℰ, U.Nonempty) ∧ ℰ.PairwiseDisjoint id ∧ ⋃₀ ℰ = E := by
  dsimp only
  have hsub : ((fun x ↦ rai (faceGen K x)) '' E) ⊆ nonemptyRaiFaceFamily K := by
    rw [← raiFaceFamily_eq hK]
    exact image_mono hE.subset
  refine ⟨?_, (isPartition_nonemptyRaiFaceFamily hK).2.1.subset hsub, ?_⟩
  · rintro _ ⟨x, hxE, rfl⟩
    exact ⟨x, mem_rai_faceGen hK (hE.subset hxE)⟩
  · apply Subset.antisymm
    · rintro y ⟨_, ⟨x, hxE, rfl⟩, (hy : y ∈ rai (faceGen K x))⟩
      exact (isExtreme_iff_forall_faceGen_subset hK hE.subset).mp hE x hxE hy.1
    · intro x hxE
      exact ⟨rai (faceGen K x), ⟨x, hxE, rfl⟩, mem_rai_faceGen hK (hE.subset hxE)⟩

/-- **Remark (part 2)**: `{Ioo (0 : ℝ) 1}` is a subfamily of `raiFaceFamily (Icc (0 : ℝ) 1)`
whose union `Ioo (0 : ℝ) 1` is not an extreme subset of `Icc (0 : ℝ) 1`. -/
theorem not_isExtreme_Ioo_Icc :
    ({Ioo (0 : ℝ) 1} : Set (Set ℝ)) ⊆ raiFaceFamily (Icc (0 : ℝ) 1) ∧
      ⋃₀ ({Ioo (0 : ℝ) 1} : Set (Set ℝ)) = Ioo (0 : ℝ) 1 ∧
      ¬ IsExtreme ℝ (Icc (0 : ℝ) 1) (Ioo (0 : ℝ) 1) := by
  have hface_mid : faceGen (Icc (0 : ℝ) 1) (1 / 2) = Icc (0 : ℝ) 1 := by
    rw [faceGen_eq_radialSet (convex_Icc 0 1) (by norm_num)]
    apply Subset.antisymm (fun _ hy ↦ (mem_radialSet.mp hy).1)
    intro y hy
    refine ⟨hy, 1 / 2, by norm_num, ?_⟩
    simp only [smul_eq_mul, mem_Icc] at hy ⊢
    constructor <;> linarith
  have hrai_Icc : rai (Icc (0 : ℝ) 1) = Ioo (0 : ℝ) 1 := by
    ext x
    simp only [mem_rai, mem_Icc, mem_Ioo]
    constructor
    · rintro ⟨_, hdir⟩
      have h1 : (1 : ℝ) ∈ (affineSpan ℝ (Icc (0 : ℝ) 1)).direction := by
        have h := AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ (Icc (0 : ℝ) 1) (by norm_num : (1 : ℝ) ∈ Icc 0 1))
          (subset_affineSpan ℝ (Icc (0 : ℝ) 1) (by norm_num : (0 : ℝ) ∈ Icc 0 1))
        simpa using h
      obtain ⟨ε, hε, hball⟩ := hdir 1 h1
      have hm := hball (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith)
      have hp := hball (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith)
      simp only [smul_eq_mul, mul_one] at hm hp
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx0, hx1⟩
      refine ⟨⟨hx0.le, hx1.le⟩, fun v _ ↦ ?_⟩
      set m := min x (1 - x)
      have hm : 0 < m := lt_min hx0 (by linarith)
      have hv1 : 0 < |v| + 1 := by linarith [abs_nonneg v]
      refine ⟨m / (|v| + 1), div_pos hm hv1, fun t ht ↦ ?_⟩
      have htv : |t * v| < m := by
        rw [abs_mul]
        have hlt : |t| * |v| < (m / (|v| + 1)) * (|v| + 1) := by
          nlinarith [abs_nonneg v, div_pos hm hv1]
        rwa [div_mul_cancel₀ _ hv1.ne'] at hlt
      obtain ⟨htv1, htv2⟩ := abs_lt.mp htv
      simp only [smul_eq_mul]
      exact ⟨by linarith [min_le_left x (1 - x)], by linarith [min_le_right x (1 - x)]⟩
  refine ⟨singleton_subset_iff.mpr ⟨1 / 2, by norm_num, ?_⟩,
    sUnion_singleton _, fun hE ↦ ?_⟩
  · dsimp only
    rw [hface_mid, hrai_Icc]
  · have hseg : (1 / 2 : ℝ) ∈ openSegment ℝ (0 : ℝ) 1 :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    have h0 := hE.left_mem_of_mem_openSegment (by norm_num) (by norm_num) (by norm_num) hseg
    norm_num at h0

/-! ### Characterizations of relative algebraic interior membership -/

/-- **Corollary (`\label{cor:char-ri-F}`)**: for a convex face `F` of a convex set `K` and
`x ∈ K`, `x ∈ rai F`, `F = faceGen K x`, and `rai F = rai (faceGen K x)` are equivalent. -/
theorem mem_rai_face_tfae {K F : Set V} (hK : Convex ℝ K) (hF : Set.IsConvexFace K F)
    {x : V} (hx : x ∈ K) :
    List.TFAE [x ∈ rai F, F = faceGen K x, rai F = rai (faceGen K x)] := by
  tfae_have 1 → 2 := fun hxF ↦ (faceGen_eq_of_mem_rai hK hF hxF).symm
  tfae_have 2 → 3 := fun hEq ↦ congrArg rai hEq
  tfae_have 3 → 1 := fun hEq ↦ hEq ▸ mem_rai_faceGen hK hx
  tfae_finish

theorem mem_rai_face_iff_eq_faceGen {K F : Set V} (hK : Convex ℝ K)
    (hF : Set.IsConvexFace K F) {x : V} (hx : x ∈ K) : x ∈ rai F ↔ F = faceGen K x :=
  (mem_rai_face_tfae hK hF hx).out 1 2

theorem mem_rai_face_iff_rai_eq {K F : Set V} (hK : Convex ℝ K)
    (hF : Set.IsConvexFace K F) {x : V} (hx : x ∈ K) : x ∈ rai F ↔ rai F = rai (faceGen K x) :=
  (mem_rai_face_tfae hK hF hx).out 1 3

theorem face_eq_faceGen_iff_rai_eq {K F : Set V} (hK : Convex ℝ K)
    (hF : Set.IsConvexFace K F) {x : V} (hx : x ∈ K) :
    F = faceGen K x ↔ rai F = rai (faceGen K x) :=
  (mem_rai_face_tfae hK hF hx).out 2 3

/-- **Corollary (`\label{cor:char-ri-Fx}`)**: for `x, y ∈ K` with `K` convex,
`x ∈ rai (faceGen K y)`, `faceGen K y = faceGen K x`, `rai (faceGen K y) = rai (faceGen K x)`,
and `x ∈ faceGen K y ∧ y ∈ faceGen K x` are equivalent. -/
theorem mem_rai_faceGen_tfae {K : Set V} (hK : Convex ℝ K) {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    List.TFAE [x ∈ rai (faceGen K y), faceGen K y = faceGen K x,
      rai (faceGen K y) = rai (faceGen K x), x ∈ faceGen K y ∧ y ∈ faceGen K x] := by
  have h123 := mem_rai_face_tfae hK (isConvexFace_faceGen hK hy) hx
  tfae_have 1 ↔ 2 := h123.out 1 2
  tfae_have 1 ↔ 3 := h123.out 1 3
  tfae_have 2 → 4 := fun hEq ↦ ⟨hEq ▸ mem_faceGen_self K x, hEq.symm ▸ mem_faceGen_self K y⟩
  tfae_have 4 → 2 := fun ⟨hxFy, hyFx⟩ ↦
    Subset.antisymm (faceGen_subset_of_mem (isConvexFace_faceGen hK hx) hyFx)
      (faceGen_subset_of_mem (isConvexFace_faceGen hK hy) hxFy)
  tfae_finish

theorem mem_rai_faceGen_iff_faceGen_eq {K : Set V} (hK : Convex ℝ K) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) : x ∈ rai (faceGen K y) ↔ faceGen K y = faceGen K x :=
  (mem_rai_faceGen_tfae hK hx hy).out 1 2

theorem mem_rai_faceGen_iff_rai_faceGen_eq {K : Set V} (hK : Convex ℝ K) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) :
    x ∈ rai (faceGen K y) ↔ rai (faceGen K y) = rai (faceGen K x) :=
  (mem_rai_faceGen_tfae hK hx hy).out 1 3

theorem mem_rai_faceGen_iff_mem_and_mem {K : Set V} (hK : Convex ℝ K) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) :
    x ∈ rai (faceGen K y) ↔ x ∈ faceGen K y ∧ y ∈ faceGen K x :=
  (mem_rai_faceGen_tfae hK hx hy).out 1 4

theorem faceGen_eq_iff_rai_faceGen_eq {K : Set V} (hK : Convex ℝ K) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) :
    faceGen K y = faceGen K x ↔ rai (faceGen K y) = rai (faceGen K x) :=
  (mem_rai_faceGen_tfae hK hx hy).out 2 3

theorem faceGen_eq_iff_mem_and_mem {K : Set V} (hK : Convex ℝ K) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) :
    faceGen K y = faceGen K x ↔ x ∈ faceGen K y ∧ y ∈ faceGen K x :=
  (mem_rai_faceGen_tfae hK hx hy).out 2 4

theorem rai_faceGen_eq_iff_mem_and_mem {K : Set V} (hK : Convex ℝ K) {x y : V}
    (hx : x ∈ K) (hy : y ∈ K) :
    rai (faceGen K y) = rai (faceGen K x) ↔ x ∈ faceGen K y ∧ y ∈ faceGen K x :=
  (mem_rai_faceGen_tfae hK hx hy).out 3 4

/-! ### Faces of intersections of convex sets -/

private lemma convex_mem_add_smul_of_le {K : Set V} (hK : Convex ℝ K) {x v : V} {ε ε₁ : ℝ}
    (hx : x ∈ K) (hw : x + ε₁ • v ∈ K) (hε : 0 ≤ ε) (hle : ε ≤ ε₁) (hε₁ : 0 < ε₁) :
    x + ε • v ∈ K := by
  have hcomb : (1 - ε / ε₁) • x + (ε / ε₁) • (x + ε₁ • v) = x + ε • v := by
    calc
      (1 - ε / ε₁) • x + (ε / ε₁) • (x + ε₁ • v)
        = ((1 - ε / ε₁) + ε / ε₁) • x + ((ε / ε₁) * ε₁) • v := by
            simp only [smul_add, smul_smul]
            module
      _ = x + ε • v := by rw [sub_add_cancel, one_smul, div_mul_cancel₀ _ hε₁.ne']
  rw [← hcomb]
  exact hK hx hw (sub_nonneg.mpr ((div_le_one hε₁).mpr hle)) (div_nonneg hε hε₁.le)
    (sub_add_cancel 1 _)

/-- **Proposition (`\label{pro:intersection}`, part 1)**: for convex sets `K, L` and
`x ∈ K ∩ L`, `faceGen (K ∩ L) x = faceGen K x ∩ faceGen L x`. -/
theorem faceGen_inter {K L : Set V} (hK : Convex ℝ K) (hL : Convex ℝ L)
    {x : V} (hx : x ∈ K ∩ L) :
    faceGen (K ∩ L) x = faceGen K x ∩ faceGen L x := by
  rw [faceGen_eq_radialSet (hK.inter hL) hx, faceGen_eq_radialSet hK hx.1,
    faceGen_eq_radialSet hL hx.2]
  ext y
  simp only [mem_radialSet, mem_inter_iff]
  constructor
  · rintro ⟨⟨hyK, hyL⟩, ε, hε, hwK, hwL⟩
    exact ⟨⟨hyK, ε, hε, hwK⟩, ⟨hyL, ε, hε, hwL⟩⟩
  · rintro ⟨⟨hyK, ε₁, hε₁, hwK⟩, ⟨hyL, ε₂, hε₂, hwL⟩⟩
    refine ⟨⟨hyK, hyL⟩, min ε₁ ε₂, lt_min hε₁ hε₂, ?_, ?_⟩
    · exact convex_mem_add_smul_of_le hK hx.1 hwK (lt_min hε₁ hε₂).le
        (min_le_left ε₁ ε₂) hε₁
    · exact convex_mem_add_smul_of_le hL hx.2 hwL (lt_min hε₁ hε₂).le
        (min_le_right ε₁ ε₂) hε₂

/-- **Proposition (`\label{pro:intersection}`, part 2)**: for convex sets `K, L` and
`x ∈ K ∩ L`, `rai (faceGen (K ∩ L) x) = rai (faceGen K x) ∩ rai (faceGen L x)`. -/
theorem rai_faceGen_inter {K L : Set V} (hK : Convex ℝ K) (hL : Convex ℝ L)
    {x : V} (hx : x ∈ K ∩ L) :
    rai (faceGen (K ∩ L) x) = rai (faceGen K x) ∩ rai (faceGen L x) := by
  ext y
  simp only [mem_inter_iff]
  constructor
  · intro hy
    have hyKL : y ∈ K ∩ L := faceGen_subset (hK.inter hL) hx hy.1
    have hEqKL : faceGen (K ∩ L) x = faceGen (K ∩ L) y :=
      (mem_rai_faceGen_iff_faceGen_eq (hK.inter hL) hyKL hx).mp hy
    have hyFx : y ∈ faceGen K x ∧ y ∈ faceGen L x := by
      have h := mem_faceGen_self (K ∩ L) y
      rwa [← hEqKL, faceGen_inter hK hL hx] at h
    have hxFy : x ∈ faceGen K y ∧ x ∈ faceGen L y := by
      have h := mem_faceGen_self (K ∩ L) x
      rwa [hEqKL, faceGen_inter hK hL hyKL] at h
    exact ⟨(mem_rai_faceGen_iff_mem_and_mem hK hyKL.1 hx.1).mpr ⟨hyFx.1, hxFy.1⟩,
      (mem_rai_faceGen_iff_mem_and_mem hL hyKL.2 hx.2).mpr ⟨hyFx.2, hxFy.2⟩⟩
  · rintro ⟨hyK, hyL⟩
    have hyKL : y ∈ K ∩ L := ⟨faceGen_subset hK hx.1 hyK.1, faceGen_subset hL hx.2 hyL.1⟩
    have hEqK : faceGen K x = faceGen K y :=
      (mem_rai_faceGen_iff_faceGen_eq hK hyKL.1 hx.1).mp hyK
    have hEqL : faceGen L x = faceGen L y :=
      (mem_rai_faceGen_iff_faceGen_eq hL hyKL.2 hx.2).mp hyL
    refine (mem_rai_faceGen_iff_faceGen_eq (hK.inter hL) hyKL hx).mpr ?_
    rw [faceGen_inter hK hL hx, faceGen_inter hK hL hyKL, hEqK, hEqL]

/-- **Proposition (`\label{pro:intersection}`, part 3)**: for convex sets `K, L` and
`x ∈ K ∩ L`, `(affineSpan ℝ (faceGen (K ∩ L) x) : Set V)` equals
`(affineSpan ℝ (faceGen K x) : Set V) ∩ (affineSpan ℝ (faceGen L x) : Set V)`. -/
theorem affineSpan_faceGen_inter {K L : Set V} (hK : Convex ℝ K) (hL : Convex ℝ L)
    {x : V} (hx : x ∈ K ∩ L) :
    (affineSpan ℝ (faceGen (K ∩ L) x) : Set V) =
      (affineSpan ℝ (faceGen K x) : Set V) ∩ (affineSpan ℝ (faceGen L x) : Set V) := by
  rw [affineSpan_faceGen_eq_symmetricConeAt (hK.inter hL) hx,
    affineSpan_faceGen_eq_symmetricConeAt hK hx.1,
    affineSpan_faceGen_eq_symmetricConeAt hL hx.2]
  ext y
  simp only [mem_symmetricConeAt, mem_inter_iff]
  constructor
  · rintro ⟨ε, hε, ⟨hpK, hpL⟩, hmK, hmL⟩
    exact ⟨⟨ε, hε, hpK, hmK⟩, ⟨ε, hε, hpL, hmL⟩⟩
  · rintro ⟨⟨ε₁, hε₁, hpK, hmK⟩, ⟨ε₂, hε₂, hpL, hmL⟩⟩
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    have hsub : ∀ {δ : ℝ}, x - δ • (x - y) = x + δ • (-(x - y)) := by
      intro δ
      rw [smul_neg, sub_eq_add_neg]
    refine ⟨ε, hε, ⟨?_, ?_⟩, ?_, ?_⟩
    · exact convex_mem_add_smul_of_le hK hx.1 hpK hε.le (min_le_left ε₁ ε₂) hε₁
    · exact convex_mem_add_smul_of_le hL hx.2 hpL hε.le (min_le_right ε₁ ε₂) hε₂
    · rw [hsub] at hmK ⊢
      exact convex_mem_add_smul_of_le hK hx.1 hmK hε.le (min_le_left ε₁ ε₂) hε₁
    · rw [hsub] at hmL ⊢
      exact convex_mem_add_smul_of_le hL hx.2 hmL hε.le (min_le_right ε₁ ε₂) hε₂

/-- **Corollary (`\label{cor:face-in-intersection}`, part 1)**: every convex face `F` of
`K ∩ L` with nonempty relative algebraic interior is the intersection of a convex face of `K`
and a convex face of `L`. -/
theorem face_inter_eq_inter_faces {K L F : Set V} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hF : Set.IsConvexFace (K ∩ L) F) (hrai : (rai F).Nonempty) :
    ∃ (FK FL : Set V), Set.IsConvexFace K FK ∧ Set.IsConvexFace L FL ∧ F = FK ∩ FL := by
  obtain ⟨x, hx⟩ := hrai
  have hxKL : x ∈ K ∩ L := hF.isExtreme.subset hx.1
  refine ⟨faceGen K x, faceGen L x, isConvexFace_faceGen hK hxKL.1,
    isConvexFace_faceGen hL hxKL.2, ?_⟩
  rw [← faceGen_eq_of_mem_rai (hK.inter hL) hF hx, faceGen_inter hK hL hxKL]

/-- **Corollary (`\label{cor:face-in-intersection}`, part 2)**: if `F` is a nonempty convex face
of `K ∩ L` whose affine hull has finite-dimensional direction, then `F` is the intersection of
a convex face of `K` and a convex face of `L`. -/
theorem face_inter_eq_inter_faces_of_finiteDimensional {K L F : Set V}
    (hK : Convex ℝ K) (hL : Convex ℝ L) (hF : Set.IsConvexFace (K ∩ L) F) (hFne : F.Nonempty)
    [FiniteDimensional ℝ (affineSpan ℝ F).direction] :
    ∃ (FK FL : Set V), Set.IsConvexFace K FK ∧ Set.IsConvexFace L FL ∧ F = FK ∩ FL :=
  face_inter_eq_inter_faces hK hL hF (nonempty_rai_of_finiteDimensional hF.convex hFne)

end FacePartition

/-! ### Open problem and infinite-intersection counterexample -/

/-- **Open Problem** (Section 5, lines 855–858): whether there exist a real vector space `V`,
convex subsets `K, L ⊆ V`, and a convex face `F` of `K ∩ L` that cannot be expressed as
`FK ∩ FL` for any convex faces `FK` of `K` and `FL` of `L`. -/
@[expose] def ExistsFaceOfInterNotInterOfFaces.{u} : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℝ V) (K L F : Set V),
    Convex ℝ K ∧ Convex ℝ L ∧ Set.IsConvexFace (K ∩ L) F ∧
      ∀ (FK FL : Set V), Set.IsConvexFace K FK → Set.IsConvexFace L FL → F ≠ FK ∩ FL

theorem existsFaceOfInterNotInterOfFaces_def.{u} :
    ExistsFaceOfInterNotInterOfFaces.{u} ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module ℝ V) (K L F : Set V),
        Convex ℝ K ∧ Convex ℝ L ∧ Set.IsConvexFace (K ∩ L) F ∧
          ∀ (FK FL : Set V), Set.IsConvexFace K FK → Set.IsConvexFace L FL → F ≠ FK ∩ FL :=
  Iff.rfl

/-- **Example** (Section 5, lines 864–873): the infinite intersection of the open intervals
`(-ε, 1 + ε)` over `ε > 0` is `[0, 1]`, `{0}` is a convex face of `[0, 1]`, yet `{0}` cannot
be expressed as `⋂ ε, F ε` for any family of convex faces `F ε` of `(-ε, 1 + ε)`. -/
theorem zero_not_iInter_faces_Ioo :
    (⋂ ε : {ε : ℝ // 0 < ε}, Ioo (-ε.1) (1 + ε.1)) = Icc (0 : ℝ) 1 ∧
      Set.IsConvexFace (Icc (0 : ℝ) 1) {(0 : ℝ)} ∧
      ¬ ∃ F : {ε : ℝ // 0 < ε} → Set ℝ,
        (∀ ε : {ε : ℝ // 0 < ε}, Set.IsConvexFace (Ioo (-ε.1) (1 + ε.1)) (F ε)) ∧
        (⋂ ε : {ε : ℝ // 0 < ε}, F ε) = {(0 : ℝ)} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    simp only [mem_iInter, mem_Ioo, mem_Icc]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · by_contra hlt
        push Not at hlt
        have hε := (h ⟨-x, neg_pos.mpr hlt⟩).1
        linarith
      · by_contra hgt
        push Not at hgt
        have hε := (h ⟨x - 1, sub_pos.mpr hgt⟩).2
        linarith
    · rintro ⟨hx0, hx1⟩ ε
      exact ⟨by linarith [ε.2], by linarith [ε.2]⟩
  · refine Set.isConvexFace_iff.mpr
      ⟨convex_singleton 0, ⟨singleton_subset_iff.mpr (by norm_num), ?_⟩⟩
    intro a ha b hb z hz hzseg
    rw [mem_singleton_iff] at hz ⊢
    subst hz
    obtain ⟨α, β, hα, hβ, _, hab⟩ := hzseg
    simp only [smul_eq_mul, mem_Icc] at ha hb hab
    have hαa : α * a = 0 := by nlinarith [mul_nonneg hα.le ha.1, mul_nonneg hβ.le hb.1]
    exact (mul_eq_zero.mp hαa).resolve_left hα.ne'
  · rintro ⟨F, hF, hInter⟩
    have h0 : (0 : ℝ) ∈ ⋂ ε : {ε : ℝ // 0 < ε}, F ε := by
      rw [hInter]
      exact mem_singleton 0
    have h1 : (1 : ℝ) ∈ ⋂ ε : {ε : ℝ // 0 < ε}, F ε := by
      rw [mem_iInter]
      intro ε
      have h0ε : (0 : ℝ) ∈ F ε := mem_iInter.mp h0 ε
      have h0mem : (0 : ℝ) ∈ Ioo (-ε.1) (1 + ε.1) :=
        ⟨by linarith [ε.2], by linarith [ε.2]⟩
      have h1rad : (1 : ℝ) ∈ radialSet (Ioo (-ε.1) (1 + ε.1)) 0 := by
        refine ⟨⟨by linarith [ε.2], by linarith [ε.2]⟩, ε.1 / 2, half_pos ε.2, ?_⟩
        simp only [smul_eq_mul, mem_Ioo]
        exact ⟨by linarith [ε.2], by linarith [ε.2]⟩
      have hsub : faceGen (Ioo (-ε.1) (1 + ε.1)) 0 ⊆ F ε :=
        faceGen_subset_of_mem (hF ε) h0ε
      rw [faceGen_eq_radialSet (convex_Ioo (-ε.1) (1 + ε.1)) h0mem] at hsub
      exact hsub h1rad
    rw [hInter, mem_singleton_iff] at h1
    norm_num at h1

end Papers.arxiv_2404_00832
