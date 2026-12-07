module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charlene Kalle, Fanni M. Sélley, Jörg M.
   Thuswaldner, "A finiteness condition for complex continued fraction algorithms",
   arXiv:2406.18689v2, https://arxiv.org/abs/2406.18689, DOI: https://doi.org/10.1090/proc/17380.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.AlphaHurwitz.Basic
public import PaperLib.Algebra.ContinuedFractions.AlphaHurwitz.Partition
public import PaperLib.Geometry.Complex.GeneralizedCircle.Basic

import PaperLib.Algebra.ContinuedFractions.Hurwitz.Basic

/-!
# Foundations, Finite Range Condition, and Generalized Circles for $\boldsymbol{\alpha}$-Hurwitz CF

Core definitions and structural equivalences from Sections 2–4 of C. Kalle, F. M. Sélley, and
J. M. Thuswaldner, *A finiteness condition for complex continued fraction algorithms*
(`arXiv:2406.18689v2`):

1. **Hurwitz and $\boldsymbol{\alpha}$-Hurwitz maps (Sections 2–3)**:
   fundamental squares `hurwitzSquare` ($U$) and `alphaSquare` ($U_{\boldsymbol{\alpha}}$), maps
   `hurwitzMap` ($T$) and `alphaGaussMap` ($T_{\boldsymbol{\alpha}}$), one-step cylinders
   `alphaCylinder` ($[b]_{\boldsymbol{\alpha}}$), admissible parameter domain `admissibleDomain`
   ($\mathcal{D}$), and specialization at $\boldsymbol{\alpha} = (1/2, 1/2)$.
2. **Finite partitions and the finite range condition (Sections 2–3)**:
   multi-step cylinder sets `wordCylinder`, recursive cylinder pushforwards `cylinderImage`,
   `SatisfiesFiniteRangeCondition`, and the complete equivalence
   `exists_isFinitePartition_iff_satisfiesFiniteRangeCondition` between the existence of a finite
   partition for $T_{\boldsymbol{\alpha}}$ and the finite range condition.
3. **Generalized circles and Möbius identities (Section 4, Equations (5)–(8))**:
   `genCircleM` ($M(a,b,c)$), line/circle classification, reciprocal image
   $M(a,b,c)^{-1} \setminus \{0\} = M(c, \bar{b}, a) \setminus \{0\}$, and translation
   $M(a,b,c) - z = M(a, b - az, a|z|^2 - \bar{b}z - b\bar{z} + c)$.

## Main declarations

- `Papers.arxiv_2406_18689.hurwitzSquare`, `Papers.arxiv_2406_18689.hurwitzMap`,
  `Papers.arxiv_2406_18689.alphaSquare`, `Papers.arxiv_2406_18689.alphaGaussMap`,
  `Papers.arxiv_2406_18689.alphaCylinder`, `Papers.arxiv_2406_18689.admissibleDomain`.
- `Papers.arxiv_2406_18689.wordCylinder`, `Papers.arxiv_2406_18689.cylinderImage`,
  `Papers.arxiv_2406_18689.SatisfiesFiniteRangeCondition`,
  `Papers.arxiv_2406_18689.exists_isFinitePartition_iff_satisfiesFiniteRangeCondition`.
- `Papers.arxiv_2406_18689.genCircleM`,
  `Papers.arxiv_2406_18689.image_inv_sdiff_zero_genCircleM`,
  `Papers.arxiv_2406_18689.image_sub_genCircleM`.

## Source correspondence

- `alphahurwitz_markov_arxiv_20241210.tex` (`arXiv:2406.18689v2`):
  - Section 2: `hurwitzSquare`, `hurwitzMap`.
  - Section 3: `alphaSquare`, `alphaGaussMap`, `alphaCylinder`, `admissibleDomain`,
    `SatisfiesFiniteRangeCondition`,
    `exists_isFinitePartition_iff_satisfiesFiniteRangeCondition`.
  - Section 4 (Equations (5)–(8)): `genCircleM`, `image_inv_sdiff_zero_genCircleM`,
    `image_sub_genCircleM`.
-/

public section

namespace Papers.arxiv_2406_18689

open AlphaHurwitzContFract Complex MeasureTheory Set

/-! ### Hurwitz and $\boldsymbol{\alpha}$-Hurwitz maps and domains -/

/-- The classical Hurwitz fundamental square $U = [-1/2, 1/2) \times [-1/2, 1/2) \subset
\mathbb{C}$. -/
@[expose] def hurwitzSquare : Set ℂ := HurwitzContFract.square

/-- The classical Hurwitz map $T : \mathbb{C} \to \mathbb{C}$. -/
@[expose] noncomputable def hurwitzMap : ℂ → ℂ := HurwitzContFract.gaussMap

/-- The $\boldsymbol{\alpha}$-fundamental square
$U_{\boldsymbol{\alpha}} = [\alpha_1 - 1, \alpha_1) \times [\alpha_2 - 1, \alpha_2)
\subset \mathbb{C}$. -/
@[expose] def alphaSquare (α : ℝ × ℝ) : Set ℂ := AlphaHurwitzContFract.square α

/-- The $\boldsymbol{\alpha}$-Hurwitz map $T_{\boldsymbol{\alpha}} : \mathbb{C} \to \mathbb{C}$. -/
@[expose] noncomputable def alphaGaussMap (α : ℝ × ℝ) : ℂ → ℂ := AlphaHurwitzContFract.gaussMap α

/-- The one-step cylinder set $[b]_{\boldsymbol{\alpha}} = \{z \in U_{\boldsymbol{\alpha}}^* :
\lfloor z^{-1} \rfloor_{\boldsymbol{\alpha}} = b\}$. -/
@[expose] def alphaCylinder (α : ℝ × ℝ) (b : GaussianInt) : Set ℂ :=
  AlphaHurwitzContFract.cylinder α b

/-- The admissible parameter domain $\mathcal{D} = B_1(0,0) \cap \overline{B_1(1,0)} \cap
\overline{B_1(0,1)} \cap \overline{B_1(1,1)} \subset \mathbb{R}^2$. -/
@[expose] noncomputable def admissibleDomain : Set (ℝ × ℝ) := AlphaHurwitzContFract.admissibleSet

theorem hurwitzSquare_def : hurwitzSquare = HurwitzContFract.square := rfl
theorem hurwitzMap_def : hurwitzMap = HurwitzContFract.gaussMap := rfl
theorem alphaSquare_def (α : ℝ × ℝ) : alphaSquare α = AlphaHurwitzContFract.square α := rfl
theorem alphaGaussMap_def (α : ℝ × ℝ) : alphaGaussMap α = AlphaHurwitzContFract.gaussMap α := rfl
theorem alphaCylinder_def (α : ℝ × ℝ) (b : GaussianInt) :
    alphaCylinder α b = AlphaHurwitzContFract.cylinder α b := rfl
theorem admissibleDomain_def : admissibleDomain = AlphaHurwitzContFract.admissibleSet := rfl

/-- Specialization of `alphaSquare` at $\boldsymbol{\alpha} = (1/2, 1/2)$ to `hurwitzSquare`. -/
theorem alphaSquare_half_half : alphaSquare (1 / 2, 1 / 2) = hurwitzSquare :=
  AlphaHurwitzContFract.square_half_half

/-- Specialization of `alphaGaussMap` at $\boldsymbol{\alpha} = (1/2, 1/2)$ to `hurwitzMap`. -/
theorem alphaGaussMap_half_half : alphaGaussMap (1 / 2, 1 / 2) = hurwitzMap :=
  AlphaHurwitzContFract.gaussMap_half_half

/-- Coordinate inequality characterization of `admissibleDomain`. -/
theorem mem_admissibleDomain_iff {α : ℝ × ℝ} :
    α ∈ admissibleDomain ↔
      α.1 ^ 2 + α.2 ^ 2 < 1 ∧
        (α.1 - 1) ^ 2 + α.2 ^ 2 ≤ 1 ∧
        α.1 ^ 2 + (α.2 - 1) ^ 2 ≤ 1 ∧
        (α.1 - 1) ^ 2 + (α.2 - 1) ^ 2 ≤ 1 :=
  AlphaHurwitzContFract.mem_admissibleSet_iff

/-! ### Multi-step cylinders, finite partitions, and the finite range condition -/

/-- The finite-word cylinder $[b_1, \dots, b_n]_{\boldsymbol{\alpha}} \subseteq
U_{\boldsymbol{\alpha}}$ for a word $w = [b_1, \dots, b_n] \in \mathbb{Z}[i]^*$. -/
@[expose] noncomputable def wordCylinder (α : ℝ × ℝ) : List GaussianInt → Set ℂ
  | [] => alphaSquare α
  | b :: bs => alphaCylinder α b ∩ alphaGaussMap α ⁻¹' wordCylinder α bs

@[simp]
theorem wordCylinder_nil (α : ℝ × ℝ) : wordCylinder α [] = alphaSquare α := rfl

@[simp]
theorem wordCylinder_cons (α : ℝ × ℝ) (b : GaussianInt) (bs : List GaussianInt) :
    wordCylinder α (b :: bs) =
      alphaCylinder α b ∩ alphaGaussMap α ⁻¹' wordCylinder α bs := rfl

/-- Single-letter word cylinder agrees with `alphaCylinder α b`. -/
theorem wordCylinder_singleton (α : ℝ × ℝ) (b : GaussianInt) :
    wordCylinder α [b] = alphaCylinder α b := by
  ext z
  simp only [wordCylinder_cons, wordCylinder_nil, Set.mem_inter_iff, Set.mem_preimage,
    alphaCylinder_def, alphaGaussMap_def, alphaSquare_def, and_iff_left_iff_imp]
  intro hz
  exact gaussMap_mem_square_of_ne_zero (mem_puncturedSquare_iff.mp hz.1).2

/-- Recursive cylinder image $R_{\boldsymbol{\alpha}}(b_n, \dots, b_1) =
T_{\boldsymbol{\alpha}}([b_n]_{\boldsymbol{\alpha}} \cap \dots
T_{\boldsymbol{\alpha}}([b_1]_{\boldsymbol{\alpha}} \cap U_{\boldsymbol{\alpha}})\dots)$. -/
@[expose] noncomputable def cylinderImage (α : ℝ × ℝ) : List GaussianInt → Set ℂ
  | [] => alphaSquare α
  | b :: bs => alphaGaussMap α '' (alphaCylinder α b ∩ cylinderImage α bs)

@[simp]
theorem cylinderImage_nil (α : ℝ × ℝ) : cylinderImage α [] = alphaSquare α := rfl

@[simp]
theorem cylinderImage_cons (α : ℝ × ℝ) (b : GaussianInt) (bs : List GaussianInt) :
    cylinderImage α (b :: bs) =
      alphaGaussMap α '' (alphaCylinder α b ∩ cylinderImage α bs) := rfl

theorem wordCylinder_append_singleton (α : ℝ × ℝ) (w : List GaussianInt) (b : GaussianInt) :
    wordCylinder α (w ++ [b]) =
      wordCylinder α w ∩ (alphaGaussMap α)^[w.length] ⁻¹' alphaCylinder α b := by
  induction w with
  | nil =>
    ext z
    simp only [List.nil_append, wordCylinder_singleton, wordCylinder_nil, List.length_nil,
      Set.mem_inter_iff, Set.mem_preimage, Function.iterate_zero_apply, iff_and_self]
    exact fun hz ↦ cylinder_subset_square α b hz
  | cons a ws ih =>
    simp only [List.cons_append, wordCylinder_cons, ih, List.length_cons,
      Function.iterate_succ, Set.preimage_comp, Set.preimage_inter, Set.inter_assoc]

/-- The $n$-th iterate image $(T_{\boldsymbol{\alpha}})^n([b_1, \dots, b_n]_{\boldsymbol{\alpha}})$
equals `cylinderImage α [b_n, ..., b_1]`. -/
theorem iterate_image_wordCylinder (α : ℝ × ℝ) (w : List GaussianInt) :
    (alphaGaussMap α)^[w.length] '' wordCylinder α w = cylinderImage α w.reverse := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton ws b ih =>
    rw [wordCylinder_append_singleton, List.length_append, List.length_singleton,
      add_comm, Function.iterate_add, Set.image_comp, Set.image_inter_preimage,
      Set.inter_comm, ih, Function.iterate_one, List.reverse_append, List.reverse_singleton,
      List.singleton_append, cylinderImage_cons]

/-- Every `cylinderImage α w` is a subset of `alphaSquare α`. -/
theorem cylinderImage_subset_alphaSquare (α : ℝ × ℝ) (w : List GaussianInt) :
    cylinderImage α w ⊆ alphaSquare α := by
  induction w with
  | nil => exact Set.Subset.rfl
  | cons b bs _ =>
    rintro _ ⟨z, ⟨hz, _⟩, rfl⟩
    exact gaussMap_mem_square_of_ne_zero (mem_puncturedSquare_iff.mp hz.1).2

/-- Every `cylinderImage α w` is Borel measurable. -/
theorem measurableSet_cylinderImage (α : ℝ × ℝ) (w : List GaussianInt) :
    MeasurableSet (cylinderImage α w) := by
  induction w with
  | nil => exact measurableSet_square α
  | cons b bs ih =>
    rw [cylinderImage_cons, alphaGaussMap_def, alphaCylinder_def, image_gaussMap_cylinder_inter]
    have heq : {w ∈ square α |
        w + (b : ℂ) ≠ 0 ∧ (w + (b : ℂ))⁻¹ ∈ cylinderImage α bs ∩ puncturedSquare α} =
        square α ∩ ({w : ℂ | w + (b : ℂ) ≠ 0} ∩
          ((fun w : ℂ ↦ (w + (b : ℂ))⁻¹) ⁻¹' (cylinderImage α bs ∩ puncturedSquare α))) := by
      ext z; simp [Set.mem_preimage]
    rw [heq]
    refine (measurableSet_square α).inter (MeasurableSet.inter ?_ ?_)
    · exact isOpen_ne.measurableSet.preimage (measurable_id.add measurable_const)
    · exact ((ih.inter (measurableSet_puncturedSquare α)).preimage
        (measurable_inv.comp (measurable_id.add measurable_const)))

/-- The **finite range condition**: the family of
cylinder-image sets $\{T_{\boldsymbol{\alpha}}^n([b_1, \dots, b_n]_{\boldsymbol{\alpha}})\}$
contains only finitely many equivalence classes up to planar Lebesgue null sets. -/
@[expose] def SatisfiesFiniteRangeCondition (α : ℝ × ℝ) : Prop :=
  ∃ Rs : Finset (Set ℂ),
    (∀ R ∈ Rs, MeasurableSet R ∧ R ⊆ alphaSquare α) ∧
    ∀ w : List GaussianInt, ∃ R ∈ Rs,
      MeasureTheory.volume
        (symmDiff ((alphaGaussMap α)^[w.length] '' wordCylinder α w) R) = 0

theorem satisfiesFiniteRangeCondition_def (α : ℝ × ℝ) :
    SatisfiesFiniteRangeCondition α =
      ∃ Rs : Finset (Set ℂ),
        (∀ R ∈ Rs, MeasurableSet R ∧ R ⊆ alphaSquare α) ∧
        ∀ w : List GaussianInt, ∃ R ∈ Rs,
          MeasureTheory.volume
            (symmDiff ((alphaGaussMap α)^[w.length] '' wordCylinder α w) R) = 0 := rfl

private lemma symmDiff_image_inter_null {α : ℝ × ℝ} (b : GaussianInt) {A B : Set ℂ}
    (hAB : MeasureTheory.volume (symmDiff A B) = 0) :
    MeasureTheory.volume
      (symmDiff (alphaGaussMap α '' (alphaCylinder α b ∩ A))
        (alphaGaussMap α '' (alphaCylinder α b ∩ B))) = 0 := by
  refine measure_mono_null (fun w hw ↦ ?_) (volume_image_gaussMap_eq_zero α hAB)
  rcases Set.mem_symmDiff.mp hw with ⟨⟨z, ⟨hzb, hzA⟩, rfl⟩, hnot⟩ |
      ⟨⟨z, ⟨hzb, hzB⟩, rfl⟩, hnot⟩
  · exact ⟨z, Set.mem_symmDiff.mpr (Or.inl ⟨hzA, fun hzB ↦ hnot ⟨z, ⟨hzb, hzB⟩, rfl⟩⟩), rfl⟩
  · exact ⟨z, Set.mem_symmDiff.mpr (Or.inr ⟨hzB, fun hzA ↦ hnot ⟨z, ⟨hzb, hzA⟩, rfl⟩⟩), rfl⟩

private lemma symmDiff_biUnion_null {ι : Type*} (s : Finset ι) (f g : ι → Set ℂ)
    (hfg : ∀ i ∈ s, MeasureTheory.volume (symmDiff (f i) (g i)) = 0) :
    MeasureTheory.volume (symmDiff (⋃ i ∈ s, f i) (⋃ i ∈ s, g i)) = 0 := by
  refine measure_mono_null (fun z hz ↦ ?_) ((measure_biUnion_null_iff s.countable_toSet).mpr hfg)
  rcases Set.mem_symmDiff.mp hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hz1
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_symmDiff.mpr
      (Or.inl ⟨hzi, fun hgi ↦ hz2 (Set.mem_iUnion₂.mpr ⟨i, hi, hgi⟩)⟩)⟩
  · obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp hz1
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_symmDiff.mpr
      (Or.inr ⟨hzi, fun hfi ↦ hz2 (Set.mem_iUnion₂.mpr ⟨i, hi, hfi⟩)⟩)⟩

private def rangeAtom (α : ℝ × ℝ) (Rs S : Finset (Set ℂ)) : Set ℂ :=
  {z ∈ alphaSquare α | ∀ R ∈ Rs, z ∈ R ↔ R ∈ S}

private lemma rangeAtom_eq_of_sub {α : ℝ × ℝ} {Rs S : Finset (Set ℂ)} (hsub : S ⊆ Rs) :
    rangeAtom α Rs S = alphaSquare α ∩ ((⋂ R ∈ S, R) \ (⋃ R ∈ Rs \ S, R)) := by
  ext z
  simp only [rangeAtom, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iInter,
    Set.mem_iUnion, Finset.mem_sdiff]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, ⟨fun R hRS ↦ (h R (hsub hRS)).mpr hRS,
      fun ⟨R, ⟨hR, hRS⟩, hzR⟩ ↦ hRS ((h R hR).mp hzR)⟩⟩,
    fun ⟨hz, h1, h2⟩ ↦ ⟨hz, fun R hR ↦
      ⟨fun hzR ↦ by_contra fun hRS ↦ h2 ⟨R, ⟨hR, hRS⟩, hzR⟩, fun hRS ↦ h1 R hRS⟩⟩⟩

private lemma measurableSet_rangeAtom_of_sub {α : ℝ × ℝ} {Rs : Finset (Set ℂ)}
    (hRs : ∀ R ∈ Rs, MeasurableSet R ∧ R ⊆ alphaSquare α) {S : Finset (Set ℂ)} (hsub : S ⊆ Rs) :
    MeasurableSet (rangeAtom α Rs S) := by
  rw [rangeAtom_eq_of_sub hsub]
  exact (measurableSet_square α).inter
    ((MeasurableSet.biInter S.countable_toSet fun R hRS ↦ (hRs R (hsub hRS)).1).diff
      (MeasurableSet.biUnion (Rs \ S).countable_toSet fun R hR ↦
        (hRs R (Finset.mem_sdiff.mp hR).1).1))

private lemma rangeAtom_disjoint {α : ℝ × ℝ} {Rs S₁ S₂ : Finset (Set ℂ)}
    (hsub₁ : S₁ ⊆ Rs) (hsub₂ : S₂ ⊆ Rs) (hne : S₁ ≠ S₂) :
    Disjoint (rangeAtom α Rs S₁) (rangeAtom α Rs S₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  apply hne
  ext R
  refine ⟨fun hR ↦ (hz₂.2 R (hsub₁ hR)).mp ((hz₁.2 R (hsub₁ hR)).mpr hR),
    fun hR ↦ (hz₁.2 R (hsub₂ hR)).mp ((hz₂.2 R (hsub₂ hR)).mpr hR)⟩

private lemma iUnion_rangeAtom_eq {α : ℝ × ℝ} (Rs : Finset (Set ℂ)) :
    ⋃ S ∈ Rs.powerset, rangeAtom α Rs S = alphaSquare α := by
  classical
  ext z
  refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
  · obtain ⟨S, _, hzS⟩ := Set.mem_iUnion₂.mp hz
    exact hzS.1
  · refine Set.mem_iUnion₂.mpr ⟨Rs.filter (fun R ↦ z ∈ R),
      Finset.mem_powerset.mpr (Finset.filter_subset _ _), hz, fun R hR ↦ ?_⟩
    simp [hR]

private lemma image_gaussMap_cylinder_inter_biInter_of_nonempty {α : ℝ × ℝ} (b : GaussianInt)
    {S : Finset (Set ℂ)} (hS : S.Nonempty) :
    alphaGaussMap α '' (alphaCylinder α b ∩ ⋂ R ∈ S, R) =
      ⋂ R ∈ S, alphaGaussMap α '' (alphaCylinder α b ∩ R) := by
  have hinj : Set.InjOn (alphaGaussMap α) (alphaCylinder α b) :=
    (bijOn_gaussMap_cylinder α b).injOn
  ext w
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iInter]
  refine ⟨fun ⟨z, ⟨hzb, hzS⟩, hzw⟩ R hR ↦ ⟨z, ⟨hzb, hzS R hR⟩, hzw⟩, fun h ↦ ?_⟩
  obtain ⟨R₀, hR₀⟩ := hS
  obtain ⟨z, ⟨hzb, hzR₀⟩, hzw⟩ := h R₀ hR₀
  refine ⟨z, ⟨hzb, fun R hR ↦ ?_⟩, hzw⟩
  obtain ⟨z', ⟨hz'b, hz'R⟩, hzw'⟩ := h R hR
  rwa [hinj hz'b hzb (hzw'.trans hzw.symm)] at hz'R

private lemma image_gaussMap_cylinder_inter_sdiff {α : ℝ × ℝ} (b : GaussianInt) (A B : Set ℂ) :
    alphaGaussMap α '' (alphaCylinder α b ∩ (A \ B)) =
      (alphaGaussMap α '' (alphaCylinder α b ∩ A)) \
        (alphaGaussMap α '' (alphaCylinder α b ∩ B)) := by
  have hinj : Set.InjOn (alphaGaussMap α) (alphaCylinder α b) :=
    (bijOn_gaussMap_cylinder α b).injOn
  ext w
  simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_sdiff, not_exists, not_and]
  refine ⟨fun ⟨z, ⟨hzb, hzA, hzB⟩, hzw⟩ ↦ ⟨⟨z, ⟨hzb, hzA⟩, hzw⟩, fun z' ⟨hz'b, hz'B⟩ hzw' ↦ ?_⟩,
    fun ⟨⟨z, ⟨hzb, hzA⟩, hzw⟩, hnot⟩ ↦ ⟨z, ⟨hzb, hzA, fun hzB ↦ hnot z ⟨hzb, hzB⟩ hzw⟩, hzw⟩⟩
  rw [hinj hz'b hzb (hzw'.trans hzw.symm)] at hz'B
  exact hzB hz'B

private lemma symmDiff_inter_subset (A₁ A₂ B₁ B₂ : Set ℂ) :
    symmDiff (A₁ ∩ B₁) (A₂ ∩ B₂) ⊆ symmDiff A₁ A₂ ∪ symmDiff B₁ B₂ := by
  intro z hz
  rcases Set.mem_symmDiff.mp hz with ⟨⟨hA₁, hB₁⟩, hnot⟩ | ⟨⟨hA₂, hB₂⟩, hnot⟩
  · by_cases hA₂ : z ∈ A₂
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨hB₁, fun hB₂ ↦ hnot ⟨hA₂, hB₂⟩⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hA₁, hA₂⟩))
  · by_cases hA₁ : z ∈ A₁
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨hB₂, fun hB₁ ↦ hnot ⟨hA₁, hB₁⟩⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hA₂, hA₁⟩))

private lemma symmDiff_sdiff_subset (A₁ A₂ B₁ B₂ : Set ℂ) :
    symmDiff (A₁ \ B₁) (A₂ \ B₂) ⊆ symmDiff A₁ A₂ ∪ symmDiff B₁ B₂ := by
  intro z hz
  rcases Set.mem_symmDiff.mp hz with ⟨⟨hA₁, hB₁⟩, hnot⟩ | ⟨⟨hA₂, hB₂⟩, hnot⟩
  · by_cases hA₂ : z ∈ A₂
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inr ⟨by_contra fun hB₂ ↦ hnot ⟨hA₂, hB₂⟩, hB₁⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inl ⟨hA₁, hA₂⟩))
  · by_cases hA₁ : z ∈ A₁
    · exact Or.inr (Set.mem_symmDiff.mpr (Or.inl ⟨by_contra fun hB₁ ↦ hnot ⟨hA₁, hB₁⟩, hB₂⟩))
    · exact Or.inl (Set.mem_symmDiff.mpr (Or.inr ⟨hA₂, hA₁⟩))

private lemma symmDiff_biInter_null {ι : Type*} (s : Finset ι) (f g : ι → Set ℂ)
    (hfg : ∀ i ∈ s, MeasureTheory.volume (symmDiff (f i) (g i)) = 0) :
    MeasureTheory.volume (symmDiff (⋂ i ∈ s, f i) (⋂ i ∈ s, g i)) = 0 := by
  refine measure_mono_null (fun z hz ↦ ?_) ((measure_biUnion_null_iff s.countable_toSet).mpr hfg)
  rcases Set.mem_symmDiff.mp hz with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩
  · simp only [Set.mem_iInter, not_forall] at hz1 hz2
    obtain ⟨i, hi, hzi⟩ := hz2
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_symmDiff.mpr (Or.inl ⟨hz1 i hi, hzi⟩)⟩
  · simp only [Set.mem_iInter, not_forall] at hz1 hz2
    obtain ⟨i, hi, hzi⟩ := hz2
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_symmDiff.mpr (Or.inr ⟨hz1 i hi, hzi⟩)⟩

/-- **Equivalence of finite partition and finite range condition (`[LV24, Lemma 3.6]`)**: for
every $\boldsymbol{\alpha} \in \mathbb{R}^2$,
$T_{\boldsymbol{\alpha}}$ admits a finite partition if and only if $T_{\boldsymbol{\alpha}}$
satisfies the finite range condition. -/
theorem exists_isFinitePartition_iff_satisfiesFiniteRangeCondition (α : ℝ × ℝ) :
    (∃ Ps : Finset (Set ℂ), AlphaHurwitzContFract.IsFinitePartition α Ps) ↔
      SatisfiesFiniteRangeCondition α := by
  classical
  constructor
  · rintro ⟨Ps, hpart, hinv⟩
    let Rs : Finset (Set ℂ) := Ps.powerset.image (fun Qs ↦ ⋃ Q ∈ Qs, Q)
    refine ⟨Rs, fun R hR ↦ ?_, fun w ↦ ?_⟩
    · obtain ⟨Qs, hQs, rfl⟩ := Finset.mem_image.mp hR
      have hsub := Finset.mem_powerset.mp hQs
      exact ⟨MeasurableSet.biUnion Qs.countable_toSet fun Q hQ ↦ (hpart.1 Q (hsub hQ)).1,
        Set.iUnion₂_subset fun Q hQ ↦ (hpart.1 Q (hsub hQ)).2⟩
    · have hex : ∀ u : List GaussianInt, ∃ Qs ⊆ Ps,
          MeasureTheory.volume (symmDiff (cylinderImage α u) (⋃ Q ∈ Qs, Q)) = 0 := by
        intro u
        induction u with
        | nil =>
          refine ⟨Ps, Finset.Subset.rfl, ?_⟩
          have hsub_eq : symmDiff (alphaSquare α) (⋃ Q ∈ Ps, Q) =
              alphaSquare α \ ⋃ Q ∈ Ps, Q := by
            ext z
            simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_iUnion]
            refine ⟨?_, fun ⟨hz, hnot⟩ ↦ Or.inl ⟨hz, hnot⟩⟩
            rintro (⟨hz, hnot⟩ | ⟨⟨Q, hQ, hzQ⟩, hnot⟩)
            · exact ⟨hz, hnot⟩
            · exact absurd ((hpart.1 Q hQ).2 hzQ) hnot
          rw [cylinderImage_nil, hsub_eq]
          exact hpart.2.2
        | cons b bs ih =>
          obtain ⟨Qs, hQs, hnull⟩ := ih
          choose Qs_of hQs_sub hQs_null using fun Q (hQ : Q ∈ Ps) ↦ hinv b Q hQ
          let Qs' : Finset (Set ℂ) :=
            Qs.biUnion (fun Q ↦ if hQ : Q ∈ Ps then Qs_of Q hQ else ∅)
          refine ⟨Qs', ?_, ?_⟩
          · intro P hP
            obtain ⟨Q, hQ, hPQ⟩ := Finset.mem_biUnion.mp hP
            split_ifs at hPQ with hQ'
            · exact hQs_sub Q hQ' hPQ
            · simp at hPQ
          · have h1 := symmDiff_image_inter_null (α := α) b hnull
            have h2 : alphaGaussMap α '' (alphaCylinder α b ∩ ⋃ Q ∈ Qs, Q) =
                ⋃ Q ∈ Qs, alphaGaussMap α '' (alphaCylinder α b ∩ Q) := by
              ext z
              simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_iUnion]
              exact ⟨fun ⟨x, ⟨hxb, Q, hQ, hxQ⟩, hxz⟩ ↦ ⟨Q, hQ, x, ⟨hxb, hxQ⟩, hxz⟩,
                fun ⟨Q, hQ, x, ⟨hxb, hxQ⟩, hxz⟩ ↦ ⟨x, ⟨hxb, Q, hQ, hxQ⟩, hxz⟩⟩
            have h3 : (⋃ Q ∈ Qs', Q) =
                ⋃ Q ∈ Qs, ⋃ P ∈ (if hQ : Q ∈ Ps then Qs_of Q hQ else ∅), P := by
              ext z
              simp only [Qs', Set.mem_iUnion, Finset.mem_biUnion]
              exact ⟨fun ⟨P, ⟨Q, hQ, hPQ⟩, hzP⟩ ↦ ⟨Q, hQ, P, hPQ, hzP⟩,
                fun ⟨Q, hQ, P, hPQ, hzP⟩ ↦ ⟨P, ⟨Q, hQ, hPQ⟩, hzP⟩⟩
            have h4 : MeasureTheory.volume
                (symmDiff (⋃ Q ∈ Qs, alphaGaussMap α '' (alphaCylinder α b ∩ Q))
                  (⋃ Q ∈ Qs, ⋃ P ∈ (if hQ : Q ∈ Ps then Qs_of Q hQ else ∅), P)) = 0 := by
              refine symmDiff_biUnion_null Qs _ _ fun Q hQ ↦ ?_
              split_ifs with hQ'
              · exact hQs_null Q hQ'
              · exact absurd (hQs hQ) hQ'
            rw [h2] at h1
            rw [cylinderImage_cons, h3]
            exact measure_mono_null (symmDiff_triangle _ _ _) (measure_union_null h1 h4)
      obtain ⟨Qs, hQs, hnull⟩ := hex w.reverse
      rw [iterate_image_wordCylinder]
      exact ⟨⋃ Q ∈ Qs, Q, Finset.mem_image_of_mem _ (Finset.mem_powerset.mpr hQs), hnull⟩
  · rintro ⟨Rs, hRs, hcov⟩
    let Rs' : Finset (Set ℂ) := Rs.filter (fun R ↦ ∃ u : List GaussianInt,
      MeasureTheory.volume (symmDiff R (cylinderImage α u)) = 0)
    have hRs' : ∀ R ∈ Rs', MeasurableSet R ∧ R ⊆ alphaSquare α := fun R hR ↦
      hRs R (Finset.mem_filter.mp hR).1
    have hcov_img : ∀ u : List GaussianInt, ∃ R ∈ Rs',
        MeasureTheory.volume (symmDiff (cylinderImage α u) R) = 0 := by
      intro u
      obtain ⟨R, hR, hnull⟩ := hcov u.reverse
      rw [iterate_image_wordCylinder, List.reverse_reverse] at hnull
      refine ⟨R, Finset.mem_filter.mpr ⟨hR, u, ?_⟩, hnull⟩
      rwa [symmDiff_comm]
    let Ps : Finset (Set ℂ) := Rs'.powerset.image (rangeAtom α Rs')
    refine ⟨Ps, ⟨fun P hP ↦ ?_, fun P₁ hP₁ P₂ hP₂ hne ↦ ?_, ?_⟩, fun b P hP ↦ ?_⟩
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hP
      have hsub := Finset.mem_powerset.mp hS
      refine ⟨measurableSet_rangeAtom_of_sub hRs' hsub, fun z hz ↦ hz.1⟩
    · obtain ⟨S₁, hS₁, rfl⟩ := Finset.mem_image.mp hP₁
      obtain ⟨S₂, hS₂, rfl⟩ := Finset.mem_image.mp hP₂
      exact rangeAtom_disjoint (Finset.mem_powerset.mp hS₁) (Finset.mem_powerset.mp hS₂)
        (fun heq ↦ hne (by rw [heq]))
    · have hunion : ⋃ P ∈ Ps, P = alphaSquare α := by
        rw [← iUnion_rangeAtom_eq Rs']
        ext z
        simp only [Ps, Set.mem_iUnion, Finset.mem_image]
        exact ⟨fun ⟨P, ⟨S, hS, hP⟩, hzP⟩ ↦ ⟨S, hS, hP ▸ hzP⟩,
          fun ⟨S, hS, hzS⟩ ↦ ⟨rangeAtom α Rs' S, ⟨S, hS, rfl⟩, hzS⟩⟩
      rw [hunion, alphaSquare_def, Set.sdiff_self, measure_empty]
    · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hP
      have hsub := Finset.mem_powerset.mp hS
      choose u_of hu_null using fun (R : Set ℂ) (hR : R ∈ Rs') ↦ (Finset.mem_filter.mp hR).2
      choose f_of hf_mem hf_null using fun (u : List GaussianInt) ↦ hcov_img u
      let R₀ : Set ℂ := f_of [b]
      have hR₀_mem : R₀ ∈ Rs' := hf_mem [b]
      have hR₀_null : MeasureTheory.volume
          (symmDiff (alphaGaussMap α '' alphaCylinder α b) R₀) = 0 := by
        have hcyl_b : alphaGaussMap α '' alphaCylinder α b = cylinderImage α [b] := by
          rw [cylinderImage_cons, cylinderImage_nil, alphaCylinder_def, alphaSquare_def,
            Set.inter_eq_left.mpr (cylinder_subset_square α b)]
        rw [hcyl_b]
        exact hf_null [b]
      let g : Set ℂ → Set ℂ := fun R ↦ if hR : R ∈ Rs' then f_of (b :: u_of R hR) else ∅
      have hg_mem : ∀ R ∈ Rs', g R ∈ Rs' := fun R hR ↦ by
        dsimp [g]; split_ifs; exact hf_mem _
      have hg_null : ∀ R ∈ Rs', MeasureTheory.volume
          (symmDiff (alphaGaussMap α '' (alphaCylinder α b ∩ R)) (g R)) = 0 := by
        intro R hR
        dsimp [g]
        simp only [hR, ↓reduceDIte]
        have h1 := symmDiff_image_inter_null (α := α) b (hu_null R hR)
        rw [← cylinderImage_cons] at h1
        exact measure_mono_null (symmDiff_triangle _ _ _) (measure_union_null h1 (hf_null _))
      have hP_inter : alphaCylinder α b ∩ rangeAtom α Rs' S =
          alphaCylinder α b ∩ ((⋂ R ∈ S, R) \ (⋃ R ∈ Rs' \ S, R)) := by
        rw [rangeAtom_eq_of_sub hsub]
        ext z
        simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨hzb, _, h2⟩ ↦ ⟨hzb, h2⟩,
          fun ⟨hzb, h2⟩ ↦ ⟨hzb, cylinder_subset_square α b hzb, h2⟩⟩
      have himg_eq : alphaGaussMap α '' (alphaCylinder α b ∩ rangeAtom α Rs' S) =
          (alphaGaussMap α '' alphaCylinder α b) ∩
            ((⋂ R ∈ S, alphaGaussMap α '' (alphaCylinder α b ∩ R)) \
              (⋃ R ∈ Rs' \ S, alphaGaussMap α '' (alphaCylinder α b ∩ R))) := by
        have hinj : Set.InjOn (alphaGaussMap α) (alphaCylinder α b) :=
          (bijOn_gaussMap_cylinder α b).injOn
        rw [hP_inter]
        ext w
        simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_iInter,
          Set.mem_iUnion, not_exists, not_and]
        refine ⟨?_, ?_⟩
        · rintro ⟨z, ⟨hzb, hzS, hzNS⟩, hzw⟩
          exact ⟨⟨z, hzb, hzw⟩,
            fun R hRS ↦ ⟨z, ⟨hzb, hzS R hRS⟩, hzw⟩,
            fun R hR z' ⟨hz'b, hz'R⟩ hzw' ↦
              hzNS R hR (hinj hz'b hzb (hzw'.trans hzw.symm) ▸ hz'R)⟩
        · rintro ⟨⟨z, hzb, hzw⟩, hzS, hzNS⟩
          refine ⟨z, ⟨hzb, fun R hRS ↦ ?_, fun R hR hzR ↦ hzNS R hR z ⟨hzb, hzR⟩ hzw⟩, hzw⟩
          obtain ⟨z', ⟨hz'b, hz'R⟩, hzw'⟩ := hzS R hRS
          rwa [hinj hz'b hzb (hzw'.trans hzw.symm)] at hz'R
      let M : Set ℂ := R₀ ∩ ((⋂ R ∈ S, g R) \ (⋃ R ∈ Rs' \ S, g R))
      have hM_null : MeasureTheory.volume
          (symmDiff (alphaGaussMap α '' (alphaCylinder α b ∩ rangeAtom α Rs' S)) M) = 0 := by
        rw [himg_eq]
        refine measure_mono_null (symmDiff_inter_subset _ _ _ _)
          (measure_union_null hR₀_null ?_)
        refine measure_mono_null (symmDiff_sdiff_subset _ _ _ _) (measure_union_null ?_ ?_)
        · exact symmDiff_biInter_null S _ _ fun R hRS ↦ hg_null R (hsub hRS)
        · exact symmDiff_biUnion_null (Rs' \ S) _ _ fun R hR ↦
            hg_null R (Finset.mem_sdiff.mp hR).1
      let Qs : Finset (Set ℂ) := Ps.filter (fun Q ↦ ∃ S' ∈ Rs'.powerset,
        Q = rangeAtom α Rs' S' ∧ R₀ ∈ S' ∧ (∀ R ∈ S, g R ∈ S') ∧ (∀ R ∈ Rs' \ S, g R ∉ S'))
      refine ⟨Qs, Finset.filter_subset _ _, ?_⟩
      have hQ_eq : ⋃ Q ∈ Qs, Q = M := by
        ext z
        simp only [Qs, M, Set.mem_iUnion, Finset.mem_filter, Set.mem_inter_iff, Set.mem_sdiff,
          Set.mem_iInter, not_exists]
        refine ⟨?_, ?_⟩
        · rintro ⟨Q, ⟨_, S', _, rfl, hR₀S', hgS, hgNS⟩, hzS'⟩
          refine ⟨(hzS'.2 R₀ hR₀_mem).mpr hR₀S',
            fun R hRS ↦ (hzS'.2 (g R) (hg_mem R (hsub hRS))).mpr (hgS R hRS),
            fun R hR hzR ↦ hgNS R hR
              ((hzS'.2 (g R) (hg_mem R (Finset.mem_sdiff.mp hR).1)).mp hzR)⟩
        · rintro ⟨hzR₀, hzS, hzNS⟩
          let S' : Finset (Set ℂ) := Rs'.filter (fun R ↦ z ∈ R)
          have hS'_pow : S' ∈ Rs'.powerset := Finset.mem_powerset.mpr (Finset.filter_subset _ _)
          have hz_sq : z ∈ alphaSquare α := (hRs' R₀ hR₀_mem).2 hzR₀
          have hz_atom : z ∈ rangeAtom α Rs' S' :=
            ⟨hz_sq, fun R hR ↦ by simp [S', hR]⟩
          refine ⟨rangeAtom α Rs' S', ⟨Finset.mem_image_of_mem _ hS'_pow, S', hS'_pow, rfl,
            Finset.mem_filter.mpr ⟨hR₀_mem, hzR₀⟩,
            fun R hRS ↦ Finset.mem_filter.mpr ⟨hg_mem R (hsub hRS), hzS R hRS⟩,
            fun R hR hmem ↦ hzNS R hR (Finset.mem_filter.mp hmem).2⟩, hz_atom⟩
      rwa [hQ_eq]

/-! ### Generalized circles and Möbius identities (Equation (5)) -/

/-- The generalized circle $M(a,b,c) = \{z \in \mathbb{C} :
a z\bar{z} - \bar{b}z - b\bar{z} + c = 0\}$ in the complex plane (Equation (5)). -/
@[expose] def genCircleM (a : ℝ) (b : ℂ) (c : ℝ) : Set ℂ := Complex.genCircle a b c

theorem genCircleM_def (a : ℝ) (b : ℂ) (c : ℝ) :
    genCircleM a b c = Complex.genCircle a b c := rfl

/-- Membership characterization for `genCircleM a b c` (Equation (5)). -/
theorem mem_genCircleM_iff {a : ℝ} {b : ℂ} {c : ℝ} {z : ℂ} :
    z ∈ genCircleM a b c ↔
      (a : ℂ) * z * star z - star b * z - b * star z + c = 0 := by
  rw [genCircleM_def, Complex.mem_genCircle_iff, ← Complex.ofReal_eq_zero,
    Complex.ofReal_genCircleQuad]

/-- When $a \neq 0$ and $|b|^2 > a c$, `genCircleM a b c` is the Euclidean circle of center $b/a$
and radius $\sqrt{|b|^2 - ac}/|a|$ (Equation (6)). -/
theorem genCircleM_eq_sphere {a : ℝ} (ha : a ≠ 0) {b : ℂ} {c : ℝ} (h : a * c < ‖b‖ ^ 2) :
    genCircleM a b c =
      Metric.sphere (b / (a : ℂ)) (Real.sqrt (‖b‖ ^ 2 - a * c) / |a|) :=
  Complex.genCircle_eq_sphere ha h

/-- Reciprocal image of a generalized circle (Equation (7)):
$(M(a,b,c) \setminus \{0\})^{-1} = M(c, \bar{b}, a) \setminus \{0\}$. -/
theorem image_inv_sdiff_zero_genCircleM (a : ℝ) (b : ℂ) (c : ℝ) :
    (fun z : ℂ ↦ z⁻¹) '' (genCircleM a b c \ {0}) = genCircleM c (star b) a \ {0} :=
  Complex.image_inv_sdiff_zero_genCircle a b c

/-- Translation of a generalized circle (Equation (8)):
$M(a,b,c) - w = M(a, b - aw, a|w|^2 - \bar{b}w - b\bar{w} + c)$. -/
theorem image_sub_genCircleM (a : ℝ) (b : ℂ) (c : ℝ) (w : ℂ) :
    (fun z : ℂ ↦ z - w) '' genCircleM a b c =
      genCircleM a (b - (a : ℂ) * w) (Complex.genCircleQuad a b c w) :=
  Complex.image_sub_genCircle a b c w

end Papers.arxiv_2406_18689
