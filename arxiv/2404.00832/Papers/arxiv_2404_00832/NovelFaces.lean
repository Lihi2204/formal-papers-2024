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
public import Papers.arxiv_2404_00832.FaceGenerated
public import Papers.arxiv_2404_00832.FacePartition
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith

/-!
# Novel Results on Faces and Relative Algebraic Interiors

This module formalizes Section 6 (`\label{sec:novel-results-I}`, lines 881–1085) of Stephan Weis,
*A note on faces of convex sets* (`arXiv:2404.00832v1`), proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `Papers.«arxiv-2404.00832».rai_faceGen_eq_iUnion_openSegment`
  (Proposition `\label{pro:char2-open-segments}`): open-segment union characterization of
  $\mathrm{rai}(F_K(x))$.
- `Papers.«arxiv-2404.00832».rai_eq_iUnion_openSegment_iff` (Corollary `\label{cor:ri-gen}`):
  open-segment union characterization of $\mathrm{rai}(K)$ around $x \in \mathrm{rai}(K)$.
- `Papers.«arxiv-2404.00832».affineSpan_rai_eq` (Corollary `\label{cor:ri}`):
  $\mathrm{aff}(\mathrm{rai}(K)) = \mathrm{aff}(K)$ when $\mathrm{rai}(K) \ne \emptyset$.
- `Papers.«arxiv-2404.00832».rai_inter_eq_of_rai_inter_nonempty`,
  `Papers.«arxiv-2404.00832».affineSpan_inter_eq_of_rai_inter_nonempty`, and
  `Papers.«arxiv-2404.00832».IsRelAlgebraicallyOpen.inter` (Corollary `\label{cor:inter-rel-open}`):
  relative algebraic interiors and affine hulls of intersections of convex sets.
- `Papers.«arxiv-2404.00832».rai_affineMap_image` (Theorem `\label{thm:ri-affine-trafo}`):
  commutation of $\mathrm{rai}$ with affine maps when $\mathrm{rai}(K) \ne \emptyset$.
- `Papers.«arxiv-2404.00832».isRelAlgebraicallyOpen_rai` (Theorem `\label{thm:ri2=ri}`):
  $\mathrm{rai}(K)$ is relative algebraically open.
- `Papers.«arxiv-2404.00832».rai_faceGen_greatest_relOpen_convex`
  (Corollary `\label{cor:convex-subset}`): $\mathrm{rai}(F_K(x))$ is the greatest relative
  algebraically open convex subset of $K$ containing $x$.
- `Papers.«arxiv-2404.00832».maximal_relOpen_convex_subsets` and
  `Papers.«arxiv-2404.00832».existsUnique_mem_nonemptyRaiFaceFamily_superset`
  (Theorem `\label{thm:maximal-elements}`): maximal relative algebraically open convex subsets
  of $K$ coincide with the partition $\mathfrak{U}$.
-/

public section

open Set AffineSubspace
open scoped Pointwise Convex

namespace Papers.arxiv_2404_00832

section NovelFaces

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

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

/-! ### Open-segment characterizations of relative algebraic interiors -/

/-- **Proposition**: for every point `x` in a convex set `K`, `rai (faceGen K x)` equals the
union of all open segments `openSegment ℝ y z` with `y, z ∈ K` such that `x ∈ openSegment ℝ y z`. -/
theorem rai_faceGen_eq_iUnion_openSegment {K : Set V} (hK : Convex ℝ K) {x : V} (hx : x ∈ K) :
    rai (faceGen K x) = ⋃ (y ∈ K) (z ∈ K) (_ : x ∈ openSegment ℝ y z), openSegment ℝ y z := by
  apply Subset.antisymm
  · intro a ha
    have haK : a ∈ K := faceGen_subset hK hx ha.1
    obtain ⟨haFx, hxFa⟩ := (mem_rai_faceGen_iff_mem_and_mem hK haK hx).mp ha
    rw [faceGen_eq_radialSet hK hx, mem_radialSet] at haFx
    rw [faceGen_eq_radialSet hK haK, mem_radialSet] at hxFa
    obtain ⟨_, ε₁, hε₁, hzK⟩ := haFx
    obtain ⟨_, ε₂, hε₂, hyK⟩ := hxFa
    set y := a + ε₂ • (a - x)
    set z := x + ε₁ • (x - a)
    set s := 1 + ε₁ + ε₂
    have hs : 0 < s := by linarith
    have hxseg : x ∈ openSegment ℝ y z := by
      refine ⟨ε₁ / s, (1 + ε₂) / s, div_pos hε₁ hs, div_pos (by linarith) hs, ?_, ?_⟩
      · rw [← add_div]
        have hnum : ε₁ + (1 + ε₂) = s := by dsimp [s]; ring
        rw [hnum, div_self hs.ne']
      · calc
          (ε₁ / s) • (a + ε₂ • (a - x)) + ((1 + ε₂) / s) • (x + ε₁ • (x - a))
            = (((1 + ε₂) / s) * (1 + ε₁) - (ε₁ / s) * ε₂) • x +
                ((ε₁ / s) * (1 + ε₂) - ((1 + ε₂) / s) * ε₁) • a := by
                simp only [smul_add, smul_sub, smul_smul]
                module
          _ = (1 : ℝ) • x + (0 : ℝ) • a := by
                congr 1
                · congr 1
                  have hs0 : s ≠ 0 := hs.ne'
                  dsimp [s]
                  field [hs0]
                · congr 1
                  ring
          _ = x := by simp
    have haseg : a ∈ openSegment ℝ y z := by
      refine ⟨(1 + ε₁) / s, ε₂ / s, div_pos (by linarith) hs, div_pos hε₂ hs, ?_, ?_⟩
      · rw [← add_div]
        have hnum : 1 + ε₁ + ε₂ = s := rfl
        rw [hnum, div_self hs.ne']
      · calc
          ((1 + ε₁) / s) • (a + ε₂ • (a - x)) + (ε₂ / s) • (x + ε₁ • (x - a))
            = ((ε₂ / s) * (1 + ε₁) - ((1 + ε₁) / s) * ε₂) • x +
                (((1 + ε₁) / s) * (1 + ε₂) - (ε₂ / s) * ε₁) • a := by
                simp only [smul_add, smul_sub, smul_smul]
                module
          _ = (0 : ℝ) • x + (1 : ℝ) • a := by
                congr 1
                · congr 1
                  ring
                · congr 1
                  have hs0 : s ≠ 0 := hs.ne'
                  dsimp [s]
                  field [hs0]
          _ = a := by simp
    exact mem_iUnion₂.mpr ⟨y, hyK, mem_iUnion₂.mpr ⟨z, hzK, mem_iUnion.mpr ⟨hxseg, haseg⟩⟩⟩
  · refine iUnion₂_subset fun y hyK ↦ iUnion₂_subset fun z hzK ↦
      iUnion_subset fun hxseg a haseg ↦ ?_
    have hyFx : y ∈ faceGen K x :=
      (isExtreme_faceGen hK hx).left_mem_of_mem_openSegment hyK hzK (mem_faceGen_self K x) hxseg
    have hzFx : z ∈ faceGen K x :=
      (isExtreme_faceGen hK hx).right_mem_of_mem_openSegment hyK hzK (mem_faceGen_self K x) hxseg
    have haFx : a ∈ faceGen K x :=
      (convex_faceGen hK hx).segment_subset hyFx hzFx (openSegment_subset_segment ℝ y z haseg)
    have haK : a ∈ K := faceGen_subset hK hx haFx
    have hyFa : y ∈ faceGen K a :=
      (isExtreme_faceGen hK haK).left_mem_of_mem_openSegment hyK hzK (mem_faceGen_self K a) haseg
    have hzFa : z ∈ faceGen K a :=
      (isExtreme_faceGen hK haK).right_mem_of_mem_openSegment hyK hzK (mem_faceGen_self K a) haseg
    have hxFa : x ∈ faceGen K a :=
      (convex_faceGen hK haK).segment_subset hyFa hzFa (openSegment_subset_segment ℝ y z hxseg)
    exact (mem_rai_faceGen_iff_mem_and_mem hK haK hx).mpr ⟨haFx, hxFa⟩

/-- **Corollary**: for `x` in a convex set `K`, `rai K` equals the union of all open segments in
`K` containing `x` if and only if `x ∈ rai K`. -/
theorem rai_eq_iUnion_openSegment_iff {K : Set V} (hK : Convex ℝ K) {x : V} (hx : x ∈ K) :
    rai K = ⋃ (y ∈ K) (z ∈ K) (_ : x ∈ openSegment ℝ y z), openSegment ℝ y z ↔ x ∈ rai K := by
  rw [← rai_faceGen_eq_iUnion_openSegment hK hx]
  exact (mem_rai_face_iff_rai_eq hK (Set.isConvexFace_self hK) hx).symm

/-! ### Affine spans, intersections, and affine images -/

/-- **Corollary**: if the relative algebraic interior `rai K` of a convex set `K` is nonempty,
then `affineSpan ℝ (rai K) = affineSpan ℝ K`. -/
theorem affineSpan_rai_eq {K : Set V} (hK : Convex ℝ K) (hne : (rai K).Nonempty) :
    affineSpan ℝ (rai K) = affineSpan ℝ K := by
  apply le_antisymm (affineSpan_mono ℝ (rai_subset K))
  rw [affineSpan_le]
  obtain ⟨x, hx⟩ := hne
  intro y hyK
  set m : V := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y
  have hmrai : m ∈ rai K :=
    convex_comb_mem_rai_of_left hK hx hyK (by norm_num) (by norm_num) (by norm_num)
  have hdir : m -ᵥ x ∈ (affineSpan ℝ (rai K)).direction :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ (rai K) hmrai) (subset_affineSpan ℝ (rai K) hx)
  have hmem : (2 : ℝ) • (m -ᵥ x) +ᵥ x ∈ (affineSpan ℝ (rai K) : Set V) :=
    AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.smul_mem _ (2 : ℝ) hdir) (subset_affineSpan ℝ (rai K) hx)
  have heq : (2 : ℝ) • (m -ᵥ x) +ᵥ x = y := by
    dsimp [m]
    module
  rwa [heq] at hmem

/-- **Corollary (part 1)**: if `K` and `L` are convex sets with `(rai K ∩ rai L).Nonempty`, then
`rai (K ∩ L) = rai K ∩ rai L`. -/
theorem rai_inter_eq_of_rai_inter_nonempty {K L : Set V} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hne : (rai K ∩ rai L).Nonempty) : rai (K ∩ L) = rai K ∩ rai L := by
  obtain ⟨x, hxK, hxL⟩ := hne
  have hFK : faceGen K x = K := faceGen_eq_of_mem_rai hK (Set.isConvexFace_self hK) hxK
  have hFL : faceGen L x = L := faceGen_eq_of_mem_rai hL (Set.isConvexFace_self hL) hxL
  have hFKL : faceGen (K ∩ L) x = K ∩ L := by
    rw [faceGen_inter hK hL ⟨hxK.1, hxL.1⟩, hFK, hFL]
  rw [← hFKL, rai_faceGen_inter hK hL ⟨hxK.1, hxL.1⟩, hFK, hFL]

/-- **Corollary (part 2)**: if `K` and `L` are convex sets with `(rai K ∩ rai L).Nonempty`, then
`(affineSpan ℝ (K ∩ L) : Set V) = (affineSpan ℝ K : Set V) ∩ (affineSpan ℝ L : Set V)`. -/
theorem affineSpan_inter_eq_of_rai_inter_nonempty {K L : Set V} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hne : (rai K ∩ rai L).Nonempty) :
    (affineSpan ℝ (K ∩ L) : Set V) = (affineSpan ℝ K : Set V) ∩ (affineSpan ℝ L : Set V) := by
  obtain ⟨x, hxK, hxL⟩ := hne
  have hFK : faceGen K x = K := faceGen_eq_of_mem_rai hK (Set.isConvexFace_self hK) hxK
  have hFL : faceGen L x = L := faceGen_eq_of_mem_rai hL (Set.isConvexFace_self hL) hxL
  have hFKL : faceGen (K ∩ L) x = K ∩ L := by
    rw [faceGen_inter hK hL ⟨hxK.1, hxL.1⟩, hFK, hFL]
  rw [← hFKL, affineSpan_faceGen_inter hK hL ⟨hxK.1, hxL.1⟩, hFK, hFL]

/-- **Corollary (part 3)**: the intersection of two relative algebraically open convex sets is
relative algebraically open. -/
theorem IsRelAlgebraicallyOpen.inter {K L : Set V} (hK : Convex ℝ K) (hL : Convex ℝ L)
    (hKopen : IsRelAlgebraicallyOpen K) (hLopen : IsRelAlgebraicallyOpen L) :
    IsRelAlgebraicallyOpen (K ∩ L) := by
  rcases (K ∩ L).eq_empty_or_nonempty with hemp | hne
  · simp [hemp]
  · have hne' : (rai K ∩ rai L).Nonempty := by rwa [← hKopen, ← hLopen]
    rw [isRelAlgebraicallyOpen_def, rai_inter_eq_of_rai_inter_nonempty hK hL hne',
      ← hKopen, ← hLopen]

private lemma affineMap_apply_combo (α : V →ᵃ[ℝ] W) (y z : V) {a b : ℝ} (hab : a + b = 1) :
    α (a • y + b • z) = a • α y + b • α z := by
  have ha : a = 1 - b := by linarith
  have h1 : a • y + b • z = b • (z -ᵥ y) +ᵥ y := by
    rw [vsub_eq_sub, vadd_eq_add, ha]
    module
  have h2 : a • α y + b • α z = b • (α z -ᵥ α y) +ᵥ α y := by
    rw [vsub_eq_sub, vadd_eq_add, ha]
    module
  rw [h1, h2, α.map_vadd, map_smul, AffineMap.linear_apply_vsub]

private lemma affineMap_mem_openSegment (α : V →ᵃ[ℝ] W) {y z p : V}
    (hp : p ∈ openSegment ℝ y z) : α p ∈ openSegment ℝ (α y) (α z) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hp
  exact ⟨a, b, ha, hb, hab, (affineMap_apply_combo α y z hab).symm⟩

/-- **Theorem**: if `K` is a convex set with `(rai K).Nonempty` and `α : V →ᵃ[ℝ] W` is an affine
map, then `rai (α '' K) = α '' rai K`. -/
theorem rai_affineMap_image {K : Set V} (hK : Convex ℝ K) (hne : (rai K).Nonempty)
    (α : V →ᵃ[ℝ] W) : rai (α '' K) = α '' rai K := by
  obtain ⟨x, hx⟩ := hne
  have hαK : Convex ℝ (α '' K) := hK.affine_image α
  have hαx : α x ∈ rai (α '' K) := by
    refine (isInternalPoint_iff_mem_rai hαK ⟨x, hx.1, rfl⟩).mp ⟨⟨x, hx.1, rfl⟩, ?_⟩
    rintro _ ⟨y', hy'K, rfl⟩ hyx
    obtain ⟨_, hint⟩ := (isInternalPoint_iff_mem_rai hK hx.1).mpr hx
    have hy'x : y' ≠ x := fun h ↦ hyx (congrArg α h)
    obtain ⟨ε, hε, hzK⟩ := hint y' hy'K hy'x
    refine ⟨ε, hε, x + ε • (x - y'), hzK, ?_⟩
    have h1 : x + ε • (x - y') = (-ε) • (y' -ᵥ x) +ᵥ x := by
      rw [vsub_eq_sub, vadd_eq_add]
      module
    have h2 : α x + ε • (α x - α y') = (-ε) • (α y' -ᵥ α x) +ᵥ α x := by
      rw [vsub_eq_sub, vadd_eq_add]
      module
    rw [h1, h2, α.map_vadd, map_smul, AffineMap.linear_apply_vsub]
  apply Subset.antisymm
  · rw [(rai_eq_iUnion_openSegment_iff hαK ⟨x, hx.1, rfl⟩).mpr hαx]
    refine iUnion₂_subset fun y' hy' ↦ iUnion₂_subset fun z' hz' ↦
      iUnion_subset fun hαxseg w hwseg ↦ ?_
    obtain ⟨y, hyK, rfl⟩ := hy'
    obtain ⟨z, hzK, rfl⟩ := hz'
    obtain ⟨a, b, ha, hb, hab, hαx_eq⟩ := hαxseg
    obtain ⟨c, d, hc, hd, hcd, rfl⟩ := hwseg
    rcases lt_trichotomy a c with hac | rfl | hca
    · have hsum : (c - a) / b + d / b = 1 := by
        have hnum : c - a + d = b := by linarith
        rw [← add_div, hnum, div_self hb.ne']
      refine ⟨((c - a) / b) • y + (d / b) • x, ?_, ?_⟩
      · rw [add_comm] at hsum ⊢
        exact convex_comb_mem_rai_of_left hK hx hyK (div_pos hd hb)
          (div_nonneg (sub_nonneg.mpr hac.le) hb.le) hsum
      · rw [affineMap_apply_combo α y x hsum, ← hαx_eq,
          smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
        have hcy : (c - a) / b + (d / b) * a = c := by
          have hb0 : b ≠ 0 := hb.ne'
          have hd1 : d = 1 - c := by linarith
          have hb1 : b = 1 - a := by linarith
          calc
            (c - a) / b + (d / b) * a = (c - a + (1 - c) * a) / b := by rw [hd1]; ring
            _ = (c * (1 - a)) / b := by ring
            _ = (c * b) / b := by rw [← hb1]
            _ = c := mul_div_cancel_right₀ c hb0
        have hdz : (d / b) * b = d := div_mul_cancel₀ d hb.ne'
        rw [hcy, hdz]
    · have hbd : b = d := by linarith
      exact ⟨x, hx, by rw [← hαx_eq, hbd]⟩
    · have hsum : c / a + (a - c) / a = 1 := by
        rw [← add_div, add_sub_cancel, div_self ha.ne']
      refine ⟨(c / a) • x + ((a - c) / a) • z, ?_, ?_⟩
      · exact convex_comb_mem_rai_of_left hK hx hzK (div_pos hc ha)
          (div_nonneg (sub_nonneg.mpr hca.le) ha.le) hsum
      · rw [affineMap_apply_combo α x z hsum, ← hαx_eq,
          smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
        have hcy : (c / a) * a = c := div_mul_cancel₀ c ha.ne'
        have hdz : (c / a) * b + (a - c) / a = d := by
          have ha0 : a ≠ 0 := ha.ne'
          calc
            (c / a) * b + (a - c) / a = (c * (1 - a) + (a - c)) / a := by
                  have hb1 : b = 1 - a := by linarith
                  rw [hb1]
                  ring
            _ = (a * (1 - c)) / a := by ring
            _ = (a * d) / a := by
                  have hd1 : 1 - c = d := by linarith
                  rw [hd1]
            _ = d := mul_div_cancel_left₀ d ha0
        rw [hcy, hdz]
  · rw [(rai_eq_iUnion_openSegment_iff hK hx.1).mpr hx,
      (rai_eq_iUnion_openSegment_iff hαK ⟨x, hx.1, rfl⟩).mpr hαx]
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨y, hyK, z, hzK, hxseg, huseg⟩ := by
      simpa only [mem_iUnion, exists_prop] using hu
    exact mem_iUnion₂.mpr ⟨α y, ⟨y, hyK, rfl⟩, mem_iUnion₂.mpr ⟨α z, ⟨z, hzK, rfl⟩,
      mem_iUnion.mpr ⟨affineMap_mem_openSegment α hxseg, affineMap_mem_openSegment α huseg⟩⟩⟩

/-! ### Relative algebraic openness of `rai K` and maximal open convex subsets -/

private lemma exists_internal_step_of_mem_openSegment {a b x y : V} {t₁ t₂ : ℝ}
    (ht₁0 : 0 < t₁) (ht₂1 : t₂ < 1) (hlt : t₁ < t₂)
    (hx : (1 - t₁) • a + t₁ • b = x) (hy : (1 - t₂) • a + t₂ • b = y) :
    ∃ ε : ℝ, 0 < ε ∧ x + ε • (x - y) ∈ openSegment ℝ a b := by
  have hdiff : 0 < t₂ - t₁ := sub_pos.mpr hlt
  refine ⟨t₁ / (2 * (t₂ - t₁)), div_pos ht₁0 (by linarith), ?_⟩
  refine ⟨1 - t₁ / 2, t₁ / 2, by linarith, half_pos ht₁0, sub_add_cancel 1 _, ?_⟩
  rw [← hx, ← hy]
  have h2diff : 2 * (t₂ - t₁) ≠ 0 := by linarith
  calc
    (1 - t₁ / 2) • a + (t₁ / 2) • b
      = (1 - t₁ + (t₁ / (2 * (t₂ - t₁))) * ((1 - t₁) - (1 - t₂))) • a +
          (t₁ + (t₁ / (2 * (t₂ - t₁))) * (t₁ - t₂)) • b := by
          congr 1
          · congr 1
            field [h2diff]
          · congr 1
            field [h2diff]
    _ = ((1 - t₁) • a + t₁ • b) +
          (t₁ / (2 * (t₂ - t₁))) • (((1 - t₁) • a + t₁ • b) - ((1 - t₂) • a + t₂ • b)) := by
          simp only [add_smul, sub_smul, smul_add, smul_sub, smul_smul]
          module

/-- **Theorem**: for any convex set `K`, the relative algebraic interior `rai K` is relative
algebraically open. -/
theorem isRelAlgebraicallyOpen_rai {K : Set V} (hK : Convex ℝ K) :
    IsRelAlgebraicallyOpen (rai K) := by
  rw [isRelAlgebraicallyOpen_iff]
  intro x hx
  refine (isInternalPoint_iff_mem_rai (convex_rai hK) hx).mp ⟨hx, fun y hy hyx ↦ ?_⟩
  obtain ⟨a, haK, b, hbK, hxseg, hyseg⟩ := by
    have hy' : y ∈ ⋃ (a ∈ K) (b ∈ K) (_ : x ∈ openSegment ℝ a b), openSegment ℝ a b := by
      rwa [← (rai_eq_iUnion_openSegment_iff hK hx.1).mpr hx]
    simpa only [mem_iUnion, exists_prop] using hy'
  have hseg_sub : openSegment ℝ a b ⊆ rai K := by
    rw [(rai_eq_iUnion_openSegment_iff hK hx.1).mpr hx]
    exact subset_iUnion₂_of_subset a haK
      (subset_iUnion₂_of_subset b hbK (subset_iUnion_of_subset hxseg Subset.rfl))
  rw [openSegment_eq_image] at hxseg hyseg
  obtain ⟨t₁, ht₁, hxt₁⟩ := hxseg
  obtain ⟨t₂, ht₂, hyt₂⟩ := hyseg
  have ht₁₂ : t₁ ≠ t₂ := fun h ↦ hyx (by rw [← hyt₂, ← hxt₁, h])
  rcases lt_or_gt_of_ne ht₁₂ with hlt | hgt
  · obtain ⟨ε, hε, hmem⟩ := exists_internal_step_of_mem_openSegment ht₁.1 ht₂.2 hlt hxt₁ hyt₂
    exact ⟨ε, hε, hseg_sub hmem⟩
  · have hxt₁' : (1 - (1 - t₁)) • b + (1 - t₁) • a = x := by
      rw [sub_sub_cancel, add_comm]
      exact hxt₁
    have hyt₂' : (1 - (1 - t₂)) • b + (1 - t₂) • a = y := by
      rw [sub_sub_cancel, add_comm]
      exact hyt₂
    obtain ⟨ε, hε, hmem⟩ := exists_internal_step_of_mem_openSegment
      (sub_pos.mpr ht₁.2) (sub_lt_self 1 ht₂.1) (sub_lt_sub_left hgt 1) hxt₁' hyt₂'
    rw [openSegment_symm] at hmem
    exact ⟨ε, hε, hseg_sub hmem⟩

/-- **Corollary**: for every `x` in a convex set `K`, `rai (faceGen K x)` is the greatest
relative algebraically open convex subset of `K` containing `x`. -/
theorem rai_faceGen_greatest_relOpen_convex {K : Set V} (hK : Convex ℝ K) {x : V} (hx : x ∈ K) :
    (Convex ℝ (rai (faceGen K x)) ∧ IsRelAlgebraicallyOpen (rai (faceGen K x)) ∧
        rai (faceGen K x) ⊆ K ∧ x ∈ rai (faceGen K x)) ∧
      ∀ C ⊆ K, Convex ℝ C → IsRelAlgebraicallyOpen C → x ∈ C → C ⊆ rai (faceGen K x) := by
  refine ⟨⟨convex_rai (convex_faceGen hK hx), isRelAlgebraicallyOpen_rai (convex_faceGen hK hx),
    (rai_subset (faceGen K x)).trans (faceGen_subset hK hx), mem_rai_faceGen hK hx⟩, ?_⟩
  intro C hCK hC hCopen hxC y hyC
  have hxraiC : x ∈ rai C := hCopen ▸ hxC
  have hyraiC : y ∈ rai C := hCopen ▸ hyC
  rw [(rai_eq_iUnion_openSegment_iff hC hxC).mpr hxraiC] at hyraiC
  obtain ⟨a, haC, b, hbC, hxseg, hyseg⟩ := by
    simpa only [mem_iUnion, exists_prop] using hyraiC
  rw [rai_faceGen_eq_iUnion_openSegment hK hx]
  exact mem_iUnion₂.mpr ⟨a, hCK haC, mem_iUnion₂.mpr ⟨b, hCK hbC, mem_iUnion.mpr ⟨hxseg, hyseg⟩⟩⟩

/-- **Theorem (part 1)**: for a nonempty convex set `K`, the family of maximal relative
algebraically open convex subsets of `K` coincides with `nonemptyRaiFaceFamily K`. -/
theorem maximal_relOpen_convex_subsets {K : Set V} (hK : Convex ℝ K) (hne : K.Nonempty) :
    {C : Set V | C ⊆ K ∧ Convex ℝ C ∧ IsRelAlgebraicallyOpen C ∧
      ∀ D ⊆ K, Convex ℝ D → IsRelAlgebraicallyOpen D → C ⊆ D → D = C} =
      nonemptyRaiFaceFamily K := by
  ext C
  rw [← raiFaceFamily_eq hK, mem_raiFaceFamily]
  constructor
  · rintro ⟨hCK, hC, hCopen, hmax⟩
    have hCne : C.Nonempty := by
      rw [nonempty_iff_ne_empty]
      rintro rfl
      obtain ⟨x, hxK⟩ := hne
      obtain ⟨⟨hDconv, hDopen, hDK, hxD⟩, _⟩ := rai_faceGen_greatest_relOpen_convex hK hxK
      have hEq := hmax (rai (faceGen K x)) hDK hDconv hDopen (empty_subset _)
      rw [hEq] at hxD
      exact hxD
    obtain ⟨x, hxC⟩ := hCne
    have hxK : x ∈ K := hCK hxC
    obtain ⟨⟨hDconv, hDopen, hDK, _⟩, hgreatest⟩ := rai_faceGen_greatest_relOpen_convex hK hxK
    exact ⟨x, hxK, hmax (rai (faceGen K x)) hDK hDconv hDopen (hgreatest C hCK hC hCopen hxC)⟩
  · rintro ⟨x, hxK, rfl⟩
    obtain ⟨⟨hUconv, hUopen, hUK, _⟩, hgreatest⟩ := rai_faceGen_greatest_relOpen_convex hK hxK
    refine ⟨hUK, hUconv, hUopen, fun D hDK hDconv hDopen hUD ↦ ?_⟩
    exact Subset.antisymm (hgreatest D hDK hDconv hDopen (hUD (mem_rai_faceGen hK hxK))) hUD

/-- **Theorem (part 2)**: every nonempty relative algebraically open convex subset of a convex
set `K` is included in a unique element of `nonemptyRaiFaceFamily K`. -/
theorem existsUnique_mem_nonemptyRaiFaceFamily_superset {K C : Set V} (hK : Convex ℝ K)
    (hCK : C ⊆ K) (hCne : C.Nonempty) (hC : Convex ℝ C) (hCopen : IsRelAlgebraicallyOpen C) :
    ∃! U ∈ nonemptyRaiFaceFamily K, C ⊆ U := by
  obtain ⟨x, hxC⟩ := hCne
  have hxK : x ∈ K := hCK hxC
  refine ⟨rai (faceGen K x), ⟨?_, ?_⟩, ?_⟩
  · rw [← raiFaceFamily_eq hK]
    exact ⟨x, hxK, rfl⟩
  · exact (rai_faceGen_greatest_relOpen_convex hK hxK).2 C hCK hC hCopen hxC
  · rintro W ⟨hWmem, hCW⟩
    have hdisj := (isPartition_nonemptyRaiFaceFamily hK).2.1
    by_contra hne
    have hUmem : rai (faceGen K x) ∈ nonemptyRaiFaceFamily K := by
      rw [← raiFaceFamily_eq hK]
      exact ⟨x, hxK, rfl⟩
    exact Set.disjoint_left.mp (hdisj hWmem hUmem hne)
      (hCW hxC) (mem_rai_faceGen hK hxK)

end NovelFaces

end Papers.arxiv_2404_00832
