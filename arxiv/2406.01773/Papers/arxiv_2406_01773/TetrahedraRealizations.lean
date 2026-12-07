module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/licenses/by/4.0/, provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
   Source: https://arxiv.org/abs/2406.01773.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.TetrahedraLowerBound

/-!
# Tetrahedron Realizations and the 2-Normals Polytope Witness

Formalization of the realization results of Section 3.2 (`ConcNormals.tex`, lines 455–488, 498,
503–504, and 572–590) of Nasonov–Panina–Siersma, *Concurrent normals problem for convex
polytopes and Euclidean distance degree* (`arXiv:2406.01773v2`), under standard Lean axioms:

- Theorem `\label{Thm4normalstetrahedron}`(2): `exists_tetrahedron_normalCount_eq_four`
  (explicit 3-simplex and interior point with `normalCount P y = 4`).
- Remark (lines 503–504): `exists_polytope_normalCount_eq_two` (7-vertex convex polytope `P ⊂ ℝ³`
  and interior point `y` with `normalCount P y = 2`).
- Theorem `\label{Thm10normalstetrahedron}`: `exists_tetrahedron_maxNormalCount_eq_fourteen`,
  `exists_tetrahedron_maxNormalCount_eq_ten`, `exists_tetrahedron_maxNormalCount_eq_twelve`, and
  `thm10normalstetrahedron`.

## Main declarations

- `Papers.arxiv_2406_01773.exists_tetrahedron_normalCount_eq_four`
- `Papers.arxiv_2406_01773.exists_polytope_normalCount_eq_two`
- `Papers.arxiv_2406_01773.exists_tetrahedron_maxNormalCount_eq_fourteen`
- `Papers.arxiv_2406_01773.exists_tetrahedron_maxNormalCount_eq_ten`
- `Papers.arxiv_2406_01773.exists_tetrahedron_maxNormalCount_eq_twelve`
- `Papers.arxiv_2406_01773.thm10normalstetrahedron`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`):
- Lines 498 and 572–590 (`\label{Thm4normalstetrahedron}`(2)):
  `exists_tetrahedron_normalCount_eq_four`.
- Lines 503–504 (Remark): `exists_polytope_normalCount_eq_two`.
- Lines 455–488:
  `exists_tetrahedron_maxNormalCount_eq_fourteen`, `exists_tetrahedron_maxNormalCount_eq_ten`,
  `exists_tetrahedron_maxNormalCount_eq_twelve`, `thm10normalstetrahedron`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Real InnerProductGeometry PaperLib
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

/-! ### 1. Shared finite convex-hull, coordinate, and edge-counting helpers -/

section RealizationHelpers

private lemma vec3_sub (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    vec3 a₁ b₁ c₁ - vec3 a₂ b₂ c₂ = vec3 (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) := by
  ext i; fin_cases i <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two]

private lemma vec3_neg (a b c : ℝ) : -vec3 a b c = vec3 (-a) (-b) (-c) := by
  ext i; fin_cases i <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two]

private lemma vec3_smul (r a b c : ℝ) :
    r • vec3 a b c = vec3 (r * a) (r * b) (r * c) := by
  ext i; fin_cases i <;> simp [vec3_apply_zero, vec3_apply_one, vec3_apply_two]

private lemma inner_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3 a₁ b₁ c₁, vec3 a₂ b₂ c₂⟫ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [inner_fin3]; simp

private lemma norm_sq_vec3 (a b c : ℝ) :
    ⟪vec3 a b c, vec3 a b c⟫ = a * a + b * b + c * c :=
  inner_vec3 a b c a b c

private lemma mem_convexHull_fin_iff {k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (pts : Fin k → E) (z : E) :
    z ∈ convexHull ℝ (Set.range pts) ↔
      ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • pts i = z := by
  constructor
  · intro hz
    let S : Set E :=
      {x | ∃ w : Fin k → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • pts i = x}
    have hconv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      obtain ⟨w₁, hw₁, hs₁, rfl⟩ := hx
      obtain ⟨w₂, hw₂, hs₂, rfl⟩ := hy
      refine ⟨fun i ↦ a * w₁ i + b * w₂ i,
        fun i ↦ add_nonneg (mul_nonneg ha (hw₁ i)) (mul_nonneg hb (hw₂ i)), ?_, ?_⟩
      · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs₁, hs₂, mul_one, hab]
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
    refine convexHull_min ?_ hconv hz
    rintro _ ⟨i, rfl⟩
    classical
    refine ⟨fun j ↦ if j = i then 1 else 0,
      fun j ↦ by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · simp
    · simp
  · rintro ⟨w, hw, hsum, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw i) hsum
      fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

private lemma otherTwo_pair_cases (i j m₁ m₂ : Fin 4) (hij : i < j)
    (hm1i : m₁ ≠ i) (hm1j : m₁ ≠ j) (hm2i : m₂ ≠ i) (hm2j : m₂ ≠ j) (hm12 : m₁ ≠ m₂) :
    ((otherTwo i j).1 = m₁ ∧ (otherTwo i j).2 = m₂) ∨
      ((otherTwo i j).1 = m₂ ∧ (otherTwo i j).2 = m₁) := by
  have h1 := otherTwo_cov i j hij m₁
  have h2 := otherTwo_cov i j hij m₂
  rcases h1 with h | h | h | h <;> rcases h2 with g | g | g | g
  · exact absurd h hm1i
  · exact absurd h hm1i
  · exact absurd h hm1i
  · exact absurd h hm1i
  · exact absurd h hm1j
  · exact absurd h hm1j
  · exact absurd h hm1j
  · exact absurd h hm1j
  · exact absurd g hm2i
  · exact absurd g hm2j
  · exact absurd (h.trans g.symm) hm12
  · exact Or.inl ⟨h.symm, g.symm⟩
  · exact absurd g hm2i
  · exact absurd g hm2j
  · exact Or.inr ⟨g.symm, h.symm⟩
  · exact absurd (h.trans g.symm) hm12

private lemma simplex_edges_subset_six {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {y' : EuclideanSpace ℝ (Fin 3)} :
    {E | Convex.IsEdge (convexHull ℝ (Set.range v)) E ∧
        y' ∈ activeRegion (convexHull ℝ (Set.range v)) E} ⊆
      ({segment ℝ (v 0) (v 1), segment ℝ (v 0) (v 2), segment ℝ (v 0) (v 3),
        segment ℝ (v 1) (v 2), segment ℝ (v 1) (v 3), segment ℝ (v 2) (v 3)} :
        Set (Set (EuclideanSpace ℝ (Fin 3)))) := by
  rintro E ⟨hE, _⟩
  obtain ⟨i, j, hij, rfl⟩ := (isEdge_simplex_iff hv).mp hE
  fin_cases i <;> fin_cases j <;> dsimp only at hij ⊢
  all_goals first
    | exact absurd rfl hij
    | exact Or.inl rfl
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr (Or.inl rfl))
    | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | exact Or.inl (segment_symm ℝ _ _)
    | exact Or.inr (Or.inl (segment_symm ℝ _ _))
    | exact Or.inr (Or.inr (Or.inl (segment_symm ℝ _ _)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (segment_symm ℝ _ _))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (segment_symm ℝ _ _)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (segment_symm ℝ _ _)))))

private lemma ncard_le_four_of_subset_quad {α : Type*} (S : Set α) (a b c d : α)
    (hS : S ⊆ {a, b, c, d}) : S.ncard ≤ 4 := by
  have hfin : ({a, b, c, d} : Set α).Finite :=
    (((Set.finite_singleton d).insert c).insert b).insert a
  refine (Set.ncard_le_ncard hS hfin).trans ?_
  have h1 := Set.ncard_insert_le a {b, c, d}
  have h2 := Set.ncard_insert_le b {c, d}
  have h3 := Set.ncard_insert_le c {d}
  rw [Set.ncard_singleton] at h3
  omega

private lemma ncard_le_five_of_subset_quint {α : Type*} (S : Set α) (a b c d e : α)
    (hS : S ⊆ {a, b, c, d, e}) : S.ncard ≤ 5 := by
  have hfin : ({a, b, c, d, e} : Set α).Finite :=
    ((((Set.finite_singleton e).insert d).insert c).insert b).insert a
  refine (Set.ncard_le_ncard hS hfin).trans ?_
  have h1 := Set.ncard_insert_le a {b, c, d, e}
  have h2 := Set.ncard_insert_le b {c, d, e}
  have h3 := Set.ncard_insert_le c {d, e}
  have h4 := Set.ncard_insert_le d {e}
  rw [Set.ncard_singleton] at h4
  omega

private def tetBase : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 0

private lemma tetBase_ne (i : Fin 4) : tetBase i ≠ i := by
  fin_cases i <;> decide

private lemma hF_all_active {verts normals : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    {y : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i j : Fin 4, j ≠ i →
      ⟪(y - (⟪y - verts (tetBase i), normals i⟫ / ⟪normals i, normals i⟫) • normals i) -
        verts (tetBase j), normals j⟫ < 0)
    (i : Fin 4) :
    if (fun _ : Fin 4 ↦ true) i then ∀ j, j ≠ i →
      ⟪(y - (⟪y - verts (tetBase i), normals i⟫ / ⟪normals i, normals i⟫) • normals i) -
        verts (tetBase j), normals j⟫ < 0
    else ∃ j, j ≠ i ∧
      0 < ⟪(y - (⟪y - verts (tetBase i), normals i⟫ / ⟪normals i, normals i⟫) • normals i) -
        verts (tetBase j), normals j⟫ :=
  h i

private lemma card_filter_simplex_faces (actV actF : Fin 4 → Bool) (actE : Fin 4 → Fin 4 → Bool) :
    (Finset.univ.filter fun I : Finset (Fin 4) ↦ I.Nonempty ∧ I ≠ Finset.univ ∧
      (if I.card = 1 then decide (∃ i, I = {i} ∧ actV i = true)
       else if I.card = 2 then decide (∃ i j, i < j ∧ I = {i, j} ∧ actE i j = true)
       else decide (∃ i, I = ({i} : Finset (Fin 4))ᶜ ∧ actF i = true))).card =
      (Finset.univ.filter fun i : Fin 4 ↦ actV i = true).card +
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ actE p.1 p.2 = true).card +
      (Finset.univ.filter fun i : Fin 4 ↦ actF i = true).card := by
  classical
  let Vset : Finset (Finset (Fin 4)) :=
    (Finset.univ.filter fun i : Fin 4 ↦ actV i = true).image (fun i ↦ ({i} : Finset (Fin 4)))
  let Eset : Finset (Finset (Fin 4)) :=
    (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ actE p.1 p.2 = true).image
      (fun p ↦ ({p.1, p.2} : Finset (Fin 4)))
  let Fset : Finset (Finset (Fin 4)) :=
    (Finset.univ.filter fun i : Fin 4 ↦ actF i = true).image
      (fun i ↦ ({i} : Finset (Fin 4))ᶜ)
  let S : Finset (Finset (Fin 4)) := Finset.univ.filter fun I ↦ I.Nonempty ∧ I ≠ Finset.univ ∧
    (if I.card = 1 then decide (∃ i, I = {i} ∧ actV i = true)
     else if I.card = 2 then decide (∃ i j, i < j ∧ I = {i, j} ∧ actE i j = true)
     else decide (∃ i, I = ({i} : Finset (Fin 4))ᶜ ∧ actF i = true)) = true
  have hS_eq : S = Vset ∪ Eset ∪ Fset := by
    ext I
    simp only [S, Vset, Eset, Fset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Prod.exists]
    constructor
    · rintro ⟨h1, h2, hact⟩
      rcases simplex_properFace_finset_cases h1 h2 with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, rfl⟩
      · simp only [Finset.card_singleton, ↓reduceIte, decide_eq_true_eq] at hact
        obtain ⟨k, hki, hk⟩ := hact
        left; left; exact ⟨k, hk, hki.symm⟩
      · have hc : ({i, j} : Finset (Fin 4)).card = 2 := Finset.card_pair hij.ne
        rw [hc] at hact; norm_num at hact
        obtain ⟨a, b, hab, hpeq, hba⟩ := hact
        left; right; exact ⟨a, b, ⟨hab, hba⟩, hpeq.symm⟩
      · have hc : (({i} : Finset (Fin 4))ᶜ).card = 3 := by
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
        rw [hc] at hact; norm_num at hact
        right; exact ⟨i, hact, rfl⟩
    · rintro ((⟨i, hi, rfl⟩ | ⟨i, j, ⟨hij, hij_act⟩, rfl⟩) | ⟨i, hi, rfl⟩)
      · refine ⟨⟨i, Finset.mem_singleton_self i⟩, ?_, ?_⟩
        · intro hu
          have := congrArg Finset.card hu
          rw [Finset.card_singleton, Finset.card_fin] at this
          omega
        · simp only [Finset.card_singleton, ↓reduceIte, decide_eq_true_eq]
          exact ⟨i, rfl, hi⟩
      · refine ⟨⟨i, Finset.mem_insert_self i _⟩, ?_, ?_⟩
        · intro hu
          have := congrArg Finset.card hu
          rw [Finset.card_pair hij.ne, Finset.card_fin] at this
          omega
        · have hc : ({i, j} : Finset (Fin 4)).card = 2 := Finset.card_pair hij.ne
          rw [hc]; norm_num
          exact ⟨i, j, hij, rfl, hij_act⟩
      · have hc : (({i} : Finset (Fin 4))ᶜ).card = 3 := by
          rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
        refine ⟨Finset.card_pos.mp (by omega), ?_, ?_⟩
        · intro hu
          have := congrArg Finset.card hu
          rw [hc, Finset.card_fin] at this
          omega
        · rw [hc]; norm_num; exact hi
  have hV_card : ∀ I ∈ Vset, I.card = 1 := by
    intro I hI
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hI
    exact Finset.card_singleton i
  have hE_card : ∀ I ∈ Eset, I.card = 2 := by
    intro I hI
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hI
    exact Finset.card_pair (Finset.mem_filter.mp hp).2.1.ne
  have hF_card : ∀ I ∈ Fset, I.card = 3 := by
    intro I hI
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hI
    rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  have hdVE : Disjoint Vset Eset := Finset.disjoint_left.mpr fun I hIV hIE ↦ by
    have := hV_card I hIV; have := hE_card I hIE; omega
  have hdVF : Disjoint (Vset ∪ Eset) Fset := Finset.disjoint_left.mpr fun I hIVE hIF ↦ by
    have := hF_card I hIF
    rcases Finset.mem_union.mp hIVE with hIV | hIE
    · have := hV_card I hIV; omega
    · have := hE_card I hIE; omega
  have hinjV : Set.InjOn (fun i : Fin 4 ↦ ({i} : Finset (Fin 4)))
      (Finset.univ.filter fun i : Fin 4 ↦ actV i = true) :=
    fun a _ b _ hab ↦ Finset.singleton_injective hab
  have hinjF : Set.InjOn (fun i : Fin 4 ↦ ({i} : Finset (Fin 4))ᶜ)
      (Finset.univ.filter fun i : Fin 4 ↦ actF i = true) :=
    fun a _ b _ hab ↦ Finset.singleton_injective (compl_injective hab)
  have hinjE : Set.InjOn (fun p : Fin 4 × Fin 4 ↦ ({p.1, p.2} : Finset (Fin 4)))
      (Finset.univ.filter fun p : Fin 4 × Fin 4 ↦ p.1 < p.2 ∧ actE p.1 p.2 = true) := by
    intro p hp q hq hpq
    have hp_lt := (Finset.mem_filter.mp hp).2.1
    have hq_lt := (Finset.mem_filter.mp hq).2.1
    dsimp only at hpq
    have hp1 : p.1 ∈ ({q.1, q.2} : Finset (Fin 4)) := by rw [← hpq]; simp
    have hp2 : p.2 ∈ ({q.1, q.2} : Finset (Fin 4)) := by rw [← hpq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hp2
    ext <;> rcases hp1 with h1 | h1 <;> rcases hp2 with h2 | h2 <;> omega
  change S.card = _
  rw [hS_eq, Finset.card_union_of_disjoint hdVF, Finset.card_union_of_disjoint hdVE,
    Finset.card_image_of_injOn hinjV, Finset.card_image_of_injOn hinjE,
    Finset.card_image_of_injOn hinjF]

end RealizationHelpers

/-! ### 2. Theorem `\label{Thm4normalstetrahedron}`(2): tetrahedron with `normalCount P y = 4` -/

section TetrahedronFourNormals

private def tet4Verts : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 (-10) 0 0
  | 1 => vec3 4 0 0
  | 2 => vec3 (-3) (-4) 0
  | 3 => vec3 (-8) (-2) 3

private def tet4Normals : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 12 (-21) 34
  | 1 => vec3 (-12) (-21) (-6)
  | 2 => vec3 0 42 28
  | 3 => vec3 0 0 (-56)

private lemma tet4_horth (i j : Fin 4) (hji : j ≠ i) :
    ⟪tet4Verts j - tet4Verts (tetBase i), tet4Normals i⟫ = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hji
    | (dsimp [tet4Verts, tet4Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

private lemma tet4_hneg (i : Fin 4) :
    ⟪tet4Verts i - tet4Verts (tetBase i), tet4Normals i⟫ < 0 := by
  fin_cases i <;>
    (dsimp [tet4Verts, tet4Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

/-- **Theorem `\label{Thm4normalstetrahedron}`(2)** (`ConcNormals.tex`, lines 498 and 572–590):
there exists a nondegenerate 3-simplex `P ⊂ ℝ³` and an interior point `y ∈ interior P` with
`normalCount P y = 4`. -/
theorem exists_tetrahedron_normalCount_eq_four :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)),
      Convex.IsSimplex P ∧ y ∈ interior P ∧ normalCount P y = 4 := by
  have hv : AffineIndependent ℝ tet4Verts :=
    affineIndependent_fin4_of_halfspace_signs tet4_horth tet4_hneg
  let P := convexHull ℝ (Set.range tet4Verts)
  let y : EuclideanSpace ℝ (Fin 3) := vec3 (-3243 / 1000) (-484 / 125) (33 / 500)
  obtain ⟨_, hP_int, -, -, -⟩ :=
    simplex_halfspace_criteria hv tet4Normals tetBase tetBase_ne tet4_horth tet4_hneg
  have hy_int : y ∈ interior P := (hP_int y).mpr fun i ↦ by
    fin_cases i <;>
      (dsimp [y, tet4Verts, tet4Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)
  let actV : Fin 4 → Bool
    | 0 => true
    | 1 => true
    | _ => false
  let actF : Fin 4 → Bool
    | 1 => true
    | _ => false
  let actE : Fin 4 → Fin 4 → Bool
    | 0, 1 => true
    | _, _ => false
  have hV : ∀ i, if actV i then ∀ j, j ≠ i → 0 < ⟪tet4Verts j - tet4Verts i, y - tet4Verts i⟫
      else ∃ j, j ≠ i ∧ ⟪tet4Verts j - tet4Verts i, y - tet4Verts i⟫ < 0 := fun i ↦ by
    fin_cases i <;> dsimp only [actV]
    · intro j hj; fin_cases j <;>
        first
        | exact absurd rfl hj
        | (dsimp [y, tet4Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
    · intro j hj; fin_cases j <;>
        first
        | exact absurd rfl hj
        | (dsimp [y, tet4Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
    · exact ⟨1, by decide, by
        dsimp [y, tet4Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num⟩
    · exact ⟨0, by decide, by
        dsimp [y, tet4Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num⟩
  have hF : ∀ i, if actF i then ∀ j, j ≠ i →
        ⟪(y - (⟪y - tet4Verts (tetBase i), tet4Normals i⟫ /
          ⟪tet4Normals i, tet4Normals i⟫) • tet4Normals i) - tet4Verts (tetBase j),
          tet4Normals j⟫ < 0
      else ∃ j, j ≠ i ∧
        0 < ⟪(y - (⟪y - tet4Verts (tetBase i), tet4Normals i⟫ /
          ⟪tet4Normals i, tet4Normals i⟫) • tet4Normals i) - tet4Verts (tetBase j),
          tet4Normals j⟫ := fun i ↦ by
    fin_cases i <;> dsimp only [actF]
    · refine ⟨1, by decide, ?_⟩
      dsimp [y, tet4Verts, tet4Normals, tetBase]
      rw [vec3_sub, inner_vec3, norm_sq_vec3, vec3_smul, vec3_sub, vec3_sub, inner_vec3]
      norm_num
    · intro j hj; fin_cases j <;>
        first
        | exact absurd rfl hj
        | (dsimp [y, tet4Verts, tet4Normals, tetBase];
            rw [vec3_sub, inner_vec3, norm_sq_vec3, vec3_smul, vec3_sub, vec3_sub, inner_vec3];
            norm_num)
    · refine ⟨0, by decide, ?_⟩
      dsimp [y, tet4Verts, tet4Normals, tetBase]
      rw [vec3_sub, inner_vec3, norm_sq_vec3, vec3_smul, vec3_sub, vec3_sub, inner_vec3]
      norm_num
    · refine ⟨1, by decide, ?_⟩
      dsimp [y, tet4Verts, tet4Normals, tetBase]
      rw [vec3_sub, inner_vec3, norm_sq_vec3, vec3_smul, vec3_sub, vec3_sub, inner_vec3]
      norm_num
  have hE : ∀ i j : Fin 4, i < j →
      let k := (otherTwo i j).1; let l := (otherTwo i j).2
      let d := tet4Verts j - tet4Verts i
      if actE i j then 0 < ⟪y - tet4Verts i, d⟫ ∧ 0 < ⟪y - tet4Verts j, -d⟫ ∧
        0 < ⟪d, d⟫ * ⟪tet4Verts k - tet4Verts i, y - tet4Verts i⟫ -
          ⟪y - tet4Verts i, d⟫ * ⟪tet4Verts k - tet4Verts i, d⟫ ∧
        0 < ⟪d, d⟫ * ⟪tet4Verts l - tet4Verts i, y - tet4Verts i⟫ -
          ⟪y - tet4Verts i, d⟫ * ⟪tet4Verts l - tet4Verts i, d⟫
      else ⟪y - tet4Verts i, d⟫ < 0 ∨ ⟪y - tet4Verts j, -d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪tet4Verts k - tet4Verts i, y - tet4Verts i⟫ -
          ⟪y - tet4Verts i, d⟫ * ⟪tet4Verts k - tet4Verts i, d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪tet4Verts l - tet4Verts i, y - tet4Verts i⟫ -
          ⟪y - tet4Verts i, d⟫ * ⟪tet4Verts l - tet4Verts i, d⟫ < 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | dsimp only [actE]
    · have h23 := otherTwo_pair_cases 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h23 with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet4Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h13 := otherTwo_pair_cases 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h13 with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl]
      · right; right; left
        dsimp [y, tet4Verts]; simp only [vec3_sub, inner_vec3]; norm_num
      · right; right; right
        dsimp [y, tet4Verts]; simp only [vec3_sub, inner_vec3]; norm_num
    · right; left; dsimp [y, tet4Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num
    · right; left; dsimp [y, tet4Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num
    · have h02 := otherTwo_pair_cases 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h02 with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl]
      · right; right; left
        dsimp [y, tet4Verts]; simp only [vec3_sub, inner_vec3]; norm_num
      · right; right; right
        dsimp [y, tet4Verts]; simp only [vec3_sub, inner_vec3]; norm_num
    · have h01 := otherTwo_pair_cases 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h01 with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl]
      · right; right; right
        dsimp [y, tet4Verts]; simp only [vec3_sub, inner_vec3]; norm_num
      · right; right; left
        dsimp [y, tet4Verts]; simp only [vec3_sub, inner_vec3]; norm_num
  have hres := simplex_generic_and_normalCount hv tet4Normals tetBase tetBase_ne tet4_horth
    tet4_hneg hy_int actV actF actE hV hF hE
  have hcount : normalCount P y = 4 := by
    rw [hres.2, card_filter_simplex_faces]; decide
  exact ⟨P, y, isSimplex_of_affineIndependent_fin4 hv, hy_int, hcount⟩

end TetrahedronFourNormals

/-! ### 3. Remark (lines 503–504): 7-vertex polytope in `ℝ³` with `normalCount P y = 2` -/

section PolytopeTwoNormals

private def poly2Verts : Fin 7 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 2 0 0
  | 1 => vec3 (-1) 2 0
  | 2 => vec3 (-1) (-2) 0
  | 3 => vec3 6 0 1
  | 4 => vec3 (-3) 6 1
  | 5 => vec3 (-3) (-6) 1
  | 6 => vec3 0 0 1000

private def poly2BaseSimplex : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 2 0 0
  | 1 => vec3 (-1) 2 0
  | 2 => vec3 (-1) (-2) 0
  | 3 => vec3 0 0 1000

private def poly2BaseNormals : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 (-1000) 0 1
  | 1 => vec3 2000 (-3000) 4
  | 2 => vec3 2000 3000 4
  | 3 => vec3 0 0 (-1)

private lemma poly2Base_horth (i j : Fin 4) (hji : j ≠ i) :
    ⟪poly2BaseSimplex j - poly2BaseSimplex (tetBase i), poly2BaseNormals i⟫ = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hji
    | (dsimp [poly2BaseSimplex, poly2BaseNormals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

private lemma poly2Base_hneg (i : Fin 4) :
    ⟪poly2BaseSimplex i - poly2BaseSimplex (tetBase i), poly2BaseNormals i⟫ < 0 := by
  fin_cases i <;>
    (dsimp [poly2BaseSimplex, poly2BaseNormals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

private lemma poly2_base_mem_interior_of_disk {q : EuclideanSpace ℝ (Fin 3)}
    (hdisk : q 0 ^ 2 + q 1 ^ 2 < 1 / 4) (hz0 : 0 < q 2) (hz1 : q 2 < 1 / 20) :
    q ∈ interior (convexHull ℝ (Set.range poly2BaseSimplex)) := by
  have hv := affineIndependent_fin4_of_halfspace_signs poly2Base_horth poly2Base_hneg
  obtain ⟨_, hT_int, -, -, -⟩ := simplex_halfspace_criteria hv poly2BaseNormals tetBase
    tetBase_ne poly2Base_horth poly2Base_hneg
  rw [hT_int]
  intro i
  fin_cases i <;>
    (dsimp [poly2BaseSimplex, poly2BaseNormals, tetBase]; rw [inner_fin3];
      simp only [PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two])
  · nlinarith [sq_nonneg (2 * q 0 + 1)]
  · have hcauchy : (2000 * q 0 - 3000 * q 1) ^ 2 ≤ 13000000 * (q 0 ^ 2 + q 1 ^ 2) := by
      nlinarith [sq_nonneg (3000 * q 0 + 2000 * q 1)]
    nlinarith [sq_nonneg (2000 * q 0 - 3000 * q 1 - 3999)]
  · have hcauchy : (2000 * q 0 + 3000 * q 1) ^ 2 ≤ 13000000 * (q 0 ^ 2 + q 1 ^ 2) := by
      nlinarith [sq_nonneg (3000 * q 0 - 2000 * q 1)]
    nlinarith [sq_nonneg (2000 * q 0 + 3000 * q 1 - 3999)]
  · linarith

private lemma poly2_twice_mem_base_of_disk {z : EuclideanSpace ℝ (Fin 3)}
    (hdisk : z 0 ^ 2 + z 1 ^ 2 < 1 / 4) (hz2 : z 2 = 0) :
    (2 : ℝ) • z ∈ convexHull ℝ (Set.range poly2BaseSimplex) := by
  have hv := affineIndependent_fin4_of_halfspace_signs poly2Base_horth poly2Base_hneg
  obtain ⟨hT_mem, -, -, -, -⟩ := simplex_halfspace_criteria hv poly2BaseNormals tetBase
    tetBase_ne poly2Base_horth poly2Base_hneg
  rw [hT_mem]
  intro i
  fin_cases i <;>
    (dsimp [poly2BaseSimplex, poly2BaseNormals, tetBase]; rw [inner_fin3];
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hz2, vec3_apply_zero,
        vec3_apply_one, vec3_apply_two])
  · nlinarith [sq_nonneg (2 * z 0 + 1)]
  · have hcauchy : (2000 * z 0 - 3000 * z 1) ^ 2 ≤ 13000000 * (z 0 ^ 2 + z 1 ^ 2) := by
      nlinarith [sq_nonneg (3000 * z 0 + 2000 * z 1)]
    nlinarith [sq_nonneg (2000 * z 0 - 3000 * z 1 - 2000)]
  · have hcauchy : (2000 * z 0 + 3000 * z 1) ^ 2 ≤ 13000000 * (z 0 ^ 2 + z 1 ^ 2) := by
      nlinarith [sq_nonneg (3000 * z 0 - 2000 * z 1)]
    nlinarith [sq_nonneg (2000 * z 0 + 3000 * z 1 - 2000)]
  · norm_num

private lemma poly2_exists_m_inner_ge {x w : ℝ} (hne : x ^ 2 + w ^ 2 ≠ 0) :
    ∃ (mx mw : ℝ), (mx = 6 ∧ mw = 0 ∨ mx = -3 ∧ mw = 6 ∨ mx = -3 ∧ mw = -6) ∧
      0 < mx * x + mw * w ∧ 8 * (x ^ 2 + w ^ 2) ≤ (mx * x + mw * w) ^ 2 := by
  by_cases hcond : 0 ≤ x ∧ 2 * |w| ≤ 3 * x
  · refine ⟨6, 0, Or.inl ⟨rfl, rfl⟩, ?_, ?_⟩
    · have hx_pos : 0 < x := by
        rcases eq_or_lt_of_le hcond.1 with rfl | hx
        · have hw0 : w = 0 := abs_eq_zero.mp (by linarith [abs_nonneg w])
          subst hw0; simp at hne
        · exact hx
      linarith
    · have hle := hcond.2
      nlinarith [sq_abs w, abs_nonneg w]
  · have hor : x < 0 ∨ 3 * x < 2 * |w| := by
      by_contra hnot; push Not at hnot; exact hcond ⟨hnot.1, hnot.2⟩
    rcases le_or_gt 0 w with hw_nn | hw_neg
    · refine ⟨-3, 6, Or.inr (Or.inl ⟨rfl, rfl⟩), ?_, ?_⟩
      · rcases hor with hx_neg | h3
        · linarith
        · rw [abs_of_nonneg hw_nn] at h3; linarith
      · rcases hor with hx_neg | h3
        · nlinarith [mul_nonpos_of_nonpos_of_nonneg hx_neg.le hw_nn]
        · rw [abs_of_nonneg hw_nn] at h3
          rcases le_or_gt 0 x with hx_nn | hx_neg
          · nlinarith [sq_nonneg (2 * w - 3 * x),
              mul_nonneg hx_nn (by linarith : 0 ≤ 2 * w - 3 * x)]
          · nlinarith [mul_nonpos_of_nonpos_of_nonneg hx_neg.le hw_nn]
    · refine ⟨-3, -6, Or.inr (Or.inr ⟨rfl, rfl⟩), ?_, ?_⟩
      · rcases hor with hx_neg | h3
        · linarith
        · rw [abs_of_neg hw_neg] at h3; linarith
      · rcases hor with hx_neg | h3
        · nlinarith [mul_nonneg_of_nonpos_of_nonpos hx_neg.le hw_neg.le]
        · rw [abs_of_neg hw_neg] at h3
          rcases le_or_gt 0 x with hx_nn | hx_neg
          · nlinarith [sq_nonneg (-2 * w - 3 * x),
              mul_nonneg hx_nn (by linarith : 0 ≤ -2 * w - 3 * x)]
          · nlinarith [mul_nonneg_of_nonpos_of_nonpos hx_neg.le hw_neg.le]

private lemma poly2_base_sq_le_five {a0 a1 a2 : ℝ}
    (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hsum : a0 + a1 + a2 ≤ 1) :
    (2 * a0 - a1 - a2) ^ 2 + (2 * a1 - 2 * a2) ^ 2 ≤ 5 := by
  have h1 : (a0 + a1 + a2) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg a0, mul_nonneg ha0 ha1, mul_nonneg ha0 ha2, mul_nonneg ha1 ha2]

private lemma poly2_mid_sq_le_bound {d0 d1 d2 : ℝ}
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hsum : d0 + d1 + d2 ≤ 1 / 20) :
    (6 * d0 - 3 * d1 - 3 * d2) ^ 2 + (6 * d1 - 6 * d2) ^ 2 ≤ 9 / 80 := by
  have h1 : (d0 + d1 + d2) ^ 2 ≤ 1 / 400 := by nlinarith
  nlinarith [sq_nonneg d0, mul_nonneg hd0 hd1, mul_nonneg hd0 hd2, mul_nonneg hd1 hd2]

private lemma poly2_sum_sq_le_seven {ux uw vx vw : ℝ}
    (hu : ux ^ 2 + uw ^ 2 ≤ 5) (hv : vx ^ 2 + vw ^ 2 ≤ 9 / 80) :
    (ux + vx) ^ 2 + (uw + vw) ^ 2 ≤ 7 := by
  nlinarith [sq_nonneg (ux - 10 * vx), sq_nonneg (uw - 10 * vw)]

private lemma poly2_apex_ge_two {x w h c : ℝ}
    (h1c : 0 < 1 - c) (hc_nn : 0 ≤ c) (hh_lt : h < 1000) (hh2 : 2 ≤ h)
    (hgap : 999 * (1 - c) ≤ 1000 - h) (hx1 : -(6 * (1 - c)) ≤ x) (hx2 : x ≤ 6 * (1 - c))
    (hw1 : -(6 * (1 - c)) ≤ w) (hw2 : w ≤ 6 * (1 - c)) :
    0 < -x * x + -w * w + (1000 - h) * (h - 1 / 100) := by
  have hx_abs : x ^ 2 ≤ 36 * (1 - c) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 6 * (1 - c) - x by linarith)
      (show 0 ≤ x + 6 * (1 - c) by linarith)]
  have hw_abs : w ^ 2 ≤ 36 * (1 - c) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ 6 * (1 - c) - w by linarith)
      (show 0 ≤ w + 6 * (1 - c) by linarith)]
  have h1c_sq : (1 - c) ^ 2 ≤ 1 - c := by nlinarith
  nlinarith

private lemma poly2_apex_small_h {x w h : ℝ}
    (hh_lo : 1 / 20 ≤ h) (hh_hi : h < 2)
    (hx1 : -(2 + 4 * h) ≤ x) (hx2 : x ≤ 2 + 4 * h)
    (hw1 : -(2 + 4 * h) ≤ w) (hw2 : w ≤ 2 + 4 * h) :
    0 < -x * x + -w * w + (1000 - h) * (h - 1 / 100) := by
  have hx_b : x ^ 2 ≤ (2 + 4 * h) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (2 + 4 * h) - x by linarith)
      (show 0 ≤ x + (2 + 4 * h) by linarith)]
  have hw_b : w ^ 2 ≤ (2 + 4 * h) ^ 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (2 + 4 * h) - w by linarith)
      (show 0 ≤ w + (2 + 4 * h) by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ h - 1 / 20 by linarith) (show 0 ≤ 2 - h by linarith)]

private lemma poly2_m_inner_pos {x w h mx mw : ℝ}
    (hh0 : 0 ≤ h) (hh_top : h < 1 / 20) (hlo : 1 / 4 ≤ x ^ 2 + w ^ 2)
    (hhi : x ^ 2 + w ^ 2 ≤ 7) (hm_pos : 0 < mx * x + mw * w)
    (hm_sq : 8 * (x ^ 2 + w ^ 2) ≤ (mx * x + mw * w) ^ 2) :
    0 < (mx - x) * x + (mw - w) * w + (1 - h) * (h - 1 / 100) := by
  set s := x ^ 2 + w ^ 2
  have hpoly : (s + 1 / 100) ^ 2 < 8 * s := by
    nlinarith [mul_nonneg (show 0 ≤ s - 1 / 4 by linarith) (show 0 ≤ 7 - s by linarith)]
  have hm_lt : s + 1 / 100 < mx * x + mw * w := by
    nlinarith [sq_nonneg ((mx * x + mw * w) - (s + 1 / 100))]
  have hvert : (1 - h) * (h - 1 / 100) + 1 / 100 ≥ 0 := by nlinarith
  linarith

/-- **Remark (`ConcNormals.tex`, lines 503–504)**: the lower bound `4 ≤ normalCount P y` for
tetrahedra fails for general convex polytopes in `ℝ³`; there exists a convex polytope `P ⊂ ℝ³`
and an interior point `y ∈ interior P` with `normalCount P y = 2`. -/
theorem exists_polytope_normalCount_eq_two :
    ∃ (P : Set (EuclideanSpace ℝ (Fin 3))) (y : EuclideanSpace ℝ (Fin 3)),
      Convex.IsPolytope P ∧ y ∈ interior P ∧ normalCount P y = 2 := by
  let P : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (Set.range poly2Verts)
  let T : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (Set.range poly2BaseSimplex)
  let y : EuclideanSpace ℝ (Fin 3) := vec3 0 0 (1 / 100)
  let apex : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1000
  have hP : Convex.IsPolytope P := ⟨Finset.univ.image poly2Verts, by simp [P]⟩
  have hT_sub : T ⊆ P := convexHull_mono <| by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨6, rfl⟩
  have hy_intT : y ∈ interior T := by
    refine poly2_base_mem_interior_of_disk ?_ ?_ ?_ <;> (dsimp [y]; norm_num)
  have hy_int : y ∈ interior P := interior_mono hT_sub hy_intT
  have hp_coords : ∀ p ∈ P, ∃ a0 a1 a2 d0 d1 d2 c : ℝ,
      0 ≤ a0 ∧ 0 ≤ a1 ∧ 0 ≤ a2 ∧ 0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧ 0 ≤ c ∧
      a0 + a1 + a2 + d0 + d1 + d2 + c = 1 ∧
      p 0 = 2 * a0 - a1 - a2 + 6 * d0 - 3 * d1 - 3 * d2 ∧
      p 1 = 2 * a1 - 2 * a2 + 6 * d1 - 6 * d2 ∧
      p 2 = d0 + d1 + d2 + 1000 * c := fun p hp ↦ by
    obtain ⟨w, hw, hwsum, rfl⟩ := (mem_convexHull_fin_iff poly2Verts p).mp hp
    refine ⟨w 0, w 1, w 2, w 3, w 4, w 5, w 6,
      hw 0, hw 1, hw 2, hw 3, hw 4, hw 5, hw 6, ?_, ?_, ?_, ?_⟩
    · rw [← hwsum]; simp [Fin.sum_univ_succ]; ring
    · simp [Fin.sum_univ_succ, poly2Verts]; ring
    · simp [Fin.sum_univ_succ, poly2Verts]; ring
    · simp [Fin.sum_univ_succ, poly2Verts]; ring
  have hp_z_bounds : ∀ p ∈ P, 0 ≤ p 2 ∧ p 2 ≤ 1000 := fun p hp ↦ by
    obtain ⟨a0, a1, a2, d0, d1, d2, c, ha0, ha1, ha2, hd0, hd1, hd2, hc, hsum, _, _, hp2⟩ :=
      hp_coords p hp
    rw [hp2]; constructor <;> linarith
  have hp_eq_apex : ∀ p ∈ P, p 2 = 1000 → p = apex := fun p hp hp2_eq ↦ by
    obtain ⟨a0, a1, a2, d0, d1, d2, c, ha0, ha1, ha2, hd0, hd1, hd2, hc, hsum, hp0, hp1, hp2⟩ :=
      hp_coords p hp
    have ha0_0 : a0 = 0 := by linarith
    have ha1_0 : a1 = 0 := by linarith
    have ha2_0 : a2 = 0 := by linarith
    have hd0_0 : d0 = 0 := by linarith
    have hd1_0 : d1 = 0 := by linarith
    have hd2_0 : d2 = 0 := by linarith
    ext i; fin_cases i
    · simp [apex, hp0, ha0_0, ha1_0, ha2_0, hd0_0, hd1_0, hd2_0]
    · simp [apex, hp1, ha1_0, ha2_0, hd1_0, hd2_0]
    · simp [apex, hp2_eq]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P := by
    refine (mem_convexHull_fin_iff poly2Verts 0).mpr
      ⟨![1 / 3, 1 / 3, 1 / 3, 0, 0, 0, 0], fun i ↦ by fin_cases i <;> norm_num, ?_, ?_⟩
    · simp [Fin.sum_univ_succ]; norm_num
    · ext k; fin_cases k
      · simp [Fin.sum_univ_succ, poly2Verts]; norm_num
      · simp [Fin.sum_univ_succ, poly2Verts]
      · simp [Fin.sum_univ_succ, poly2Verts]
  have hapex_mem : apex ∈ P := subset_convexHull ℝ _ ⟨6, rfl⟩
  have hm_mem : ∀ mx mw : ℝ, (mx = 6 ∧ mw = 0 ∨ mx = -3 ∧ mw = 6 ∨ mx = -3 ∧ mw = -6) →
      vec3 mx mw 1 ∈ P := by
    rintro mx mw (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact subset_convexHull ℝ _ ⟨3, rfl⟩
    · exact subset_convexHull ℝ _ ⟨4, rfl⟩
    · exact subset_convexHull ℝ _ ⟨5, rfl⟩
  have h0_front : (0 : EuclideanSpace ℝ (Fin 3)) ∈ frontier P := by
    refine ⟨subset_closure h0_mem, fun h0_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0_int
    let q : EuclideanSpace ℝ (Fin 3) := vec3 0 0 (-(r / 2))
    have hq_ball : q ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖q‖ ^ 2 < r ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [q]
        rw [norm_sq_vec3]
        nlinarith
      nlinarith [norm_nonneg q]
    have hqP := interior_subset (hball hq_ball)
    have hge := (hp_z_bounds q hqP).1
    have hq2 : q 2 = -(r / 2) := rfl
    rw [hq2] at hge
    linarith
  have hapex_front : apex ∈ frontier P := by
    refine ⟨subset_closure hapex_mem, fun ha_int ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior apex ha_int
    let q : EuclideanSpace ℝ (Fin 3) := vec3 0 0 (1000 + r / 2)
    have hq_ball : q ∈ Metric.ball apex r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖q - apex‖ ^ 2 < r ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        dsimp [q, apex]
        rw [vec3_sub, norm_sq_vec3]
        nlinarith
      nlinarith [norm_nonneg (q - apex)]
    have hqP := interior_subset (hball hq_ball)
    have hle := (hp_z_bounds q hqP).2
    have hq2 : q 2 = 1000 + r / 2 := rfl
    rw [hq2] at hle
    linarith
  have h0_nb : (0 : EuclideanSpace ℝ (Fin 3)) ∈ normalBases P y := by
    rw [mem_normalBases_iff, isNormalBase_def]
    refine ⟨h0_front, fun h ↦ by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
      simp [y] at h2, ?_⟩
    rw [mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr h0_mem)]
    rintro _ rfl p hp
    rw [sub_zero, sub_zero, inner_fin3]
    simp only [y, vec3_apply_zero, vec3_apply_one, vec3_apply_two, mul_zero, zero_add]
    exact mul_nonneg (hp_z_bounds p hp).1 (by norm_num)
  have hapex_nb : apex ∈ normalBases P y := by
    rw [mem_normalBases_iff, isNormalBase_def]
    refine ⟨hapex_front, fun h ↦ by
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
      simp [apex, y] at h2
      norm_num at h2, ?_⟩
    rw [mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr hapex_mem)]
    rintro _ rfl p hp
    rw [inner_fin3]
    simp only [PiLp.sub_apply, apex, y, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
      sub_zero, mul_zero, zero_add]
    nlinarith [(hp_z_bounds p hp).2]
  have hnb_sub : normalBases P y ⊆ {0, apex} := by
    intro z hz
    obtain ⟨⟨hzcl, hnot_int⟩, _, hzc⟩ := (isNormalBase_def P y z).mp (mem_normalBases_iff.mp hz)
    have hzP : z ∈ P := hP.isCompact.isClosed.closure_eq ▸ hzcl
    have hcone : ∀ p ∈ P, ⟪p - z, z - y⟫ ≤ 0 := fun p hp ↦ by
      have h0 := (mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr hzP)).mp hzc z rfl p hp
      rw [show z - y = -(y - z) by abel, inner_neg_right, neg_nonpos]
      exact h0
    by_contra hnot_mem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hnot_mem
    obtain ⟨hz0, hzapex⟩ := hnot_mem
    let x := z 0; let w := z 1; let h := z 2
    have h_bounds := hp_z_bounds z hzP
    have hh_lt : h < 1000 := lt_of_le_of_ne h_bounds.2 fun heq ↦ hzapex (hp_eq_apex z hzP heq)
    obtain ⟨a0, a1, a2, d0, d1, d2, c, ha0, ha1, ha2, hd0, hd1, hd2, hc, hsum, hx_eq, hw_eq,
      hh_eq⟩ := hp_coords z hzP
    have h_m_contra : 0 ≤ h → h < 1 / 20 → 1 / 4 ≤ x ^ 2 + w ^ 2 → x ^ 2 + w ^ 2 ≤ 7 → False := by
      intro hh0 hh_top hlo hhi
      have hne0 : x ^ 2 + w ^ 2 ≠ 0 := by linarith
      obtain ⟨mx, mw, hm_spec, hm_pos, hm_sq⟩ := poly2_exists_m_inner_ge hne0
      have hpos_inner : 0 < ⟪vec3 mx mw 1 - z, z - y⟫ := by
        rw [inner_fin3]
        simp only [PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two, y, sub_zero]
        exact poly2_m_inner_pos hh0 hh_top hlo hhi hm_pos hm_sq
      exact absurd (hcone (vec3 mx mw 1) (hm_mem mx mw hm_spec)) (not_le.mpr hpos_inner)
    rcases le_or_gt (1 / 20) h with hh_ge | hh_lt20
    · have hpos_apex : 0 < ⟪apex - z, z - y⟫ := by
        rw [inner_fin3]
        simp only [PiLp.sub_apply, apex, y, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
          zero_sub, sub_zero]
        rcases le_or_gt 2 h with hh2 | hh_lt2
        · have hc_lt : 0 < 1 - c := by
            by_contra hc_le
            have hc1 : c = 1 := by linarith
            have : h = 1000 := by linarith
            linarith
          exact poly2_apex_ge_two hc_lt hc hh_lt hh2 (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith)
        · exact poly2_apex_small_h hh_ge hh_lt2 (by linarith) (by linarith)
            (by linarith) (by linarith)
      exact absurd (hcone apex hapex_mem) (not_le.mpr hpos_apex)
    · rcases eq_or_lt_of_le h_bounds.1 with hh0 | hh_pos
      · rcases lt_or_ge (x ^ 2 + w ^ 2) (1 / 4) with hsmall | hbig
        · have h2z_mem : (2 : ℝ) • z ∈ P :=
            hT_sub (poly2_twice_mem_base_of_disk hsmall hh0.symm)
          have hxw_pos : 0 < x ^ 2 + w ^ 2 := by
            by_contra hle
            have hx0 : z 0 = 0 := by dsimp [x] at hle; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
            have hw0 : z 1 = 0 := by dsimp [w] at hle; nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
            have hz2_0 : z 2 = 0 := hh0.symm
            exact hz0 (by ext k; fin_cases k <;> simp [hx0, hw0, hz2_0])
          have hpos_2z : 0 < ⟪(2 : ℝ) • z - z, z - y⟫ := by
            rw [inner_fin3]
            simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, y, vec3_apply_zero,
              vec3_apply_one, vec3_apply_two]
            change 0 < (2 * x - x) * (x - 0) + (2 * w - w) * (w - 0) +
              (2 * h - h) * (h - 1 / 100)
            have hz2_0 : h = 0 := hh0.symm
            rw [hz2_0]
            linarith
          exact absurd (hcone ((2 : ℝ) • z) h2z_mem) (not_le.mpr hpos_2z)
        · have hd0_0 : d0 = 0 := by linarith
          have hd1_0 : d1 = 0 := by linarith
          have hd2_0 : d2 = 0 := by linarith
          have hc_0 : c = 0 := by linarith
          have hx_u : x = 2 * a0 - a1 - a2 := by linarith
          have hw_u : w = 2 * a1 - 2 * a2 := by linarith
          have hsum_a : a0 + a1 + a2 ≤ 1 := by linarith
          have hx2w2 : x ^ 2 + w ^ 2 ≤ 7 := by
            rw [hx_u, hw_u]
            exact (poly2_base_sq_le_five ha0 ha1 ha2 hsum_a).trans (by norm_num)
          exact h_m_contra h_bounds.1 hh_lt20 hbig hx2w2
      · have hbig : 1 / 4 ≤ x ^ 2 + w ^ 2 := by
          by_contra hlt
          push Not at hlt
          exact hnot_int (interior_mono hT_sub (poly2_base_mem_interior_of_disk hlt hh_pos hh_lt20))
        let ux := 2 * a0 - a1 - a2; let uw := 2 * a1 - 2 * a2
        let vx := 6 * d0 - 3 * d1 - 3 * d2; let vw := 6 * d1 - 6 * d2
        have hu2 : ux ^ 2 + uw ^ 2 ≤ 5 := poly2_base_sq_le_five ha0 ha1 ha2 (by linarith)
        have hv2 : vx ^ 2 + vw ^ 2 ≤ 9 / 80 := poly2_mid_sq_le_bound hd0 hd1 hd2 (by linarith)
        have hx2w2 : x ^ 2 + w ^ 2 ≤ 7 := by
          have hx_s : x = ux + vx := by dsimp [ux, vx]; linarith
          have hw_s : w = uw + vw := by dsimp [uw, vw]; linarith
          rw [hx_s, hw_s]
          exact poly2_sum_sq_le_seven hu2 hv2
        exact h_m_contra h_bounds.1 hh_lt20 hbig hx2w2
  have hnb_eq : normalBases P y = {0, apex} := Set.Subset.antisymm hnb_sub <| by
    rintro z (rfl | rfl) <;> assumption
  have h0_ne_apex : (0 : EuclideanSpace ℝ (Fin 3)) ≠ apex := fun h ↦ by
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [apex] at h2
  refine ⟨P, y, hP, hy_int, ?_⟩
  rw [normalCount_def, hnb_eq, Set.ncard_pair h0_ne_apex]

end PolytopeTwoNormals

/-! ### 4. Theorem `\label{Thm10normalstetrahedron}`: realizations with `𝒩(P) = 14, 10, 12` -/

section TetrahedronMaxNormalCount

private def tet14Verts : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 0 0 0
  | 1 => vec3 1 1 0
  | 2 => vec3 1 0 1
  | 3 => vec3 0 1 1

private def tet14Normals : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 1 1 1
  | 1 => vec3 (-1) (-1) 1
  | 2 => vec3 (-1) 1 (-1)
  | 3 => vec3 1 (-1) (-1)

private lemma tet14_horth (i j : Fin 4) (hji : j ≠ i) :
    ⟪tet14Verts j - tet14Verts (tetBase i), tet14Normals i⟫ = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hji
    | (dsimp [tet14Verts, tet14Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

private lemma tet14_hneg (i : Fin 4) :
    ⟪tet14Verts i - tet14Verts (tetBase i), tet14Normals i⟫ < 0 := by
  fin_cases i <;>
    (dsimp [tet14Verts, tet14Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

/-- **Theorem `\label{Thm10normalstetrahedron}`(1)** (`ConcNormals.tex`, line 462): the regular
tetrahedron `P = conv {(0,0,0), (1,1,0), (1,0,1), (0,1,1)} ⊂ ℝ³` attains `maxNormalCount P = 14`.
-/
theorem exists_tetrahedron_maxNormalCount_eq_fourteen :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsSimplex P ∧ maxNormalCount P = 14 := by
  have hv := affineIndependent_fin4_of_halfspace_signs tet14_horth tet14_hneg
  let P := convexHull ℝ (Set.range tet14Verts)
  let y : EuclideanSpace ℝ (Fin 3) := vec3 (1 / 2) (1 / 2) (1 / 2)
  have hS : Convex.IsSimplex P := isSimplex_of_affineIndependent_fin4 hv
  have hP : Convex.IsPolytope P := Convex.IsSimplex.isPolytope hS
  obtain ⟨_, hP_int, -, -, -⟩ :=
    simplex_halfspace_criteria hv tet14Normals tetBase tetBase_ne tet14_horth tet14_hneg
  have hy_int : y ∈ interior P := (hP_int y).mpr fun i ↦ by
    fin_cases i <;>
      (dsimp [y, tet14Verts, tet14Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)
  let actV : Fin 4 → Bool := fun _ ↦ true
  let actF : Fin 4 → Bool := fun _ ↦ true
  let actE : Fin 4 → Fin 4 → Bool := fun _ _ ↦ true
  have hV : ∀ i, if actV i then ∀ j, j ≠ i → 0 < ⟪tet14Verts j - tet14Verts i, y - tet14Verts i⟫
      else ∃ j, j ≠ i ∧ ⟪tet14Verts j - tet14Verts i, y - tet14Verts i⟫ < 0 := fun i ↦ by
    dsimp only [actV]
    fin_cases i <;> intro j hj <;> fin_cases j <;>
      first
      | exact absurd rfl hj
      | (dsimp [y, tet14Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
  have hF := hF_all_active (verts := tet14Verts) (normals := tet14Normals) (y := y) fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj |
      (dsimp [y, tet14Verts, tet14Normals, tetBase]
       rw [vec3_sub, inner_vec3, norm_sq_vec3, vec3_smul, vec3_sub, vec3_sub, inner_vec3]
       norm_num)
  have hE : ∀ i j : Fin 4, i < j →
      let k := (otherTwo i j).1; let l := (otherTwo i j).2
      let d := tet14Verts j - tet14Verts i
      if actE i j then 0 < ⟪y - tet14Verts i, d⟫ ∧ 0 < ⟪y - tet14Verts j, -d⟫ ∧
        0 < ⟪d, d⟫ * ⟪tet14Verts k - tet14Verts i, y - tet14Verts i⟫ -
          ⟪y - tet14Verts i, d⟫ * ⟪tet14Verts k - tet14Verts i, d⟫ ∧
        0 < ⟪d, d⟫ * ⟪tet14Verts l - tet14Verts i, y - tet14Verts i⟫ -
          ⟪y - tet14Verts i, d⟫ * ⟪tet14Verts l - tet14Verts i, d⟫
      else ⟪y - tet14Verts i, d⟫ < 0 ∨ ⟪y - tet14Verts j, -d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪tet14Verts k - tet14Verts i, y - tet14Verts i⟫ -
          ⟪y - tet14Verts i, d⟫ * ⟪tet14Verts k - tet14Verts i, d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪tet14Verts l - tet14Verts i, y - tet14Verts i⟫ -
          ⟪y - tet14Verts i, d⟫ * ⟪tet14Verts l - tet14Verts i, d⟫ < 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | dsimp only [actE]
    · have h := otherTwo_pair_cases 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet14Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet14Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet14Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet14Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet14Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet14Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
  have hres := simplex_generic_and_normalCount hv tet14Normals tetBase tetBase_ne tet14_horth
    tet14_hneg hy_int actV actF actE hV hF hE
  have hcount : normalCount P y = 14 := by
    rw [hres.2, card_filter_simplex_faces]; decide
  have hge : 14 ≤ maxNormalCount P := hcount ▸ le_maxNormalCount hP hy_int
  have hle : maxNormalCount P ≤ 14 :=
    (maxNormalCount_le_numProperFaces hP ⟨y, hy_int⟩).trans (simplex_properFaces_ncard hv).le
  exact ⟨P, hS, le_antisymm hle hge⟩

private def tet10Verts : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 0 0 0
  | 1 => vec3 100 0 0
  | 2 => vec3 80 (-1) 0
  | 3 => vec3 20 (-1) 1

private def tet10Normals : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 1 (-20) 60
  | 1 => vec3 (-1) (-80) (-60)
  | 2 => vec3 0 100 100
  | 3 => vec3 0 0 (-100)

private lemma tet10_horth (i j : Fin 4) (hji : j ≠ i) :
    ⟪tet10Verts j - tet10Verts (tetBase i), tet10Normals i⟫ = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hji
    | (dsimp [tet10Verts, tet10Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

private lemma tet10_hneg (i : Fin 4) :
    ⟪tet10Verts i - tet10Verts (tetBase i), tet10Normals i⟫ < 0 := by
  fin_cases i <;>
    (dsimp [tet10Verts, tet10Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

private lemma tet10_witness_normalCount :
    let P := convexHull ℝ (Set.range tet10Verts)
    let y : EuclideanSpace ℝ (Fin 3) := vec3 50 (-1 / 2) (1 / 4)
    y ∈ interior P \ bifurcationSet P ∧ normalCount P y = 10 := by
  have hv := affineIndependent_fin4_of_halfspace_signs tet10_horth tet10_hneg
  let P := convexHull ℝ (Set.range tet10Verts)
  let y : EuclideanSpace ℝ (Fin 3) := vec3 50 (-1 / 2) (1 / 4)
  obtain ⟨_, hP_int, -, -, -⟩ :=
    simplex_halfspace_criteria hv tet10Normals tetBase tetBase_ne tet10_horth tet10_hneg
  have hy_int : y ∈ interior P := (hP_int y).mpr fun i ↦ by
    fin_cases i <;>
      (dsimp [y, tet10Verts, tet10Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)
  let actV : Fin 4 → Bool
    | 0 => true
    | 1 => true
    | _ => false
  let actF : Fin 4 → Bool := fun _ ↦ true
  let actE : Fin 4 → Fin 4 → Bool
    | 0, 1 => true
    | 0, 2 => true
    | 1, 3 => true
    | 2, 3 => true
    | _, _ => false
  have hV : ∀ i, if actV i then ∀ j, j ≠ i → 0 < ⟪tet10Verts j - tet10Verts i, y - tet10Verts i⟫
      else ∃ j, j ≠ i ∧ ⟪tet10Verts j - tet10Verts i, y - tet10Verts i⟫ < 0 := fun i ↦ by
    fin_cases i <;> dsimp only [actV]
    · intro j hj; fin_cases j <;>
        first
        | exact absurd rfl hj
        | (dsimp [y, tet10Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
    · intro j hj; fin_cases j <;>
        first
        | exact absurd rfl hj
        | (dsimp [y, tet10Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
    · exact ⟨1, by decide, by
        dsimp [y, tet10Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num⟩
    · exact ⟨0, by decide, by
        dsimp [y, tet10Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num⟩
  have hF := hF_all_active (verts := tet10Verts) (normals := tet10Normals) (y := y) fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj |
      (dsimp [y, tet10Verts, tet10Normals, tetBase]
       rw [vec3_sub, inner_vec3, norm_sq_vec3, vec3_smul, vec3_sub, vec3_sub, inner_vec3]
       norm_num)
  have hE : ∀ i j : Fin 4, i < j →
      let k := (otherTwo i j).1; let l := (otherTwo i j).2
      let d := tet10Verts j - tet10Verts i
      if actE i j then 0 < ⟪y - tet10Verts i, d⟫ ∧ 0 < ⟪y - tet10Verts j, -d⟫ ∧
        0 < ⟪d, d⟫ * ⟪tet10Verts k - tet10Verts i, y - tet10Verts i⟫ -
          ⟪y - tet10Verts i, d⟫ * ⟪tet10Verts k - tet10Verts i, d⟫ ∧
        0 < ⟪d, d⟫ * ⟪tet10Verts l - tet10Verts i, y - tet10Verts i⟫ -
          ⟪y - tet10Verts i, d⟫ * ⟪tet10Verts l - tet10Verts i, d⟫
      else ⟪y - tet10Verts i, d⟫ < 0 ∨ ⟪y - tet10Verts j, -d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪tet10Verts k - tet10Verts i, y - tet10Verts i⟫ -
          ⟪y - tet10Verts i, d⟫ * ⟪tet10Verts k - tet10Verts i, d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪tet10Verts l - tet10Verts i, y - tet10Verts i⟫ -
          ⟪y - tet10Verts i, d⟫ * ⟪tet10Verts l - tet10Verts i, d⟫ < 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | dsimp only [actE]
    · have h := otherTwo_pair_cases 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet10Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet10Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · right; left; dsimp [y, tet10Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num
    · right; left; dsimp [y, tet10Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num
    · have h := otherTwo_pair_cases 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet10Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet10Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
  have hres := simplex_generic_and_normalCount hv tet10Normals tetBase tetBase_ne tet10_horth
    tet10_hneg hy_int actV actF actE hV hF hE
  refine ⟨hres.1, ?_⟩
  rw [hres.2, card_filter_simplex_faces]
  decide

/-- **Theorem `\label{Thm10normalstetrahedron}`(2)** (`ConcNormals.tex`, lines 466–475): there
exists a nondegenerate 3-simplex `P ⊂ ℝ³` with `maxNormalCount P = 10`. -/
theorem exists_tetrahedron_maxNormalCount_eq_ten :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsSimplex P ∧ maxNormalCount P = 10 := by
  have hv := affineIndependent_fin4_of_halfspace_signs tet10_horth tet10_hneg
  let P := convexHull ℝ (Set.range tet10Verts)
  let y : EuclideanSpace ℝ (Fin 3) := vec3 50 (-1 / 2) (1 / 4)
  have hS : Convex.IsSimplex P := isSimplex_of_affineIndependent_fin4 hv
  have hP : Convex.IsPolytope P := Convex.IsSimplex.isPolytope hS
  obtain ⟨_, hP_int, -, -, -⟩ :=
    simplex_halfspace_criteria hv tet10Normals tetBase tetBase_ne tet10_horth tet10_hneg
  obtain ⟨hy_gen, hcount⟩ := tet10_witness_normalCount
  have hge : 10 ≤ maxNormalCount P := hcount ▸ le_maxNormalCount hP hy_gen.1
  have hcov03 : ∀ m : Fin 4, m = 0 ∨ m = 3 ∨ m = 1 ∨ m = 2 := fun m ↦ by fin_cases m <;> decide
  have hcov12 : ∀ m : Fin 4, m = 1 ∨ m = 2 ∨ m = 0 ∨ m = 3 := fun m ↦ by fin_cases m <;> decide
  have hcov02 : ∀ m : Fin 4, m = 0 ∨ m = 2 ∨ m = 1 ∨ m = 3 := fun m ↦ by fin_cases m <;> decide
  have hcov13 : ∀ m : Fin 4, m = 1 ∨ m = 3 ∨ m = 0 ∨ m = 2 := fun m ↦ by fin_cases m <;> decide
  have hE03_crit := (edge_activeRegion_criteria hv (by decide : (0 : Fin 4) ≠ 3) hcov03).1
  have hE12_crit := (edge_activeRegion_criteria hv (by decide : (1 : Fin 4) ≠ 2) hcov12).1
  have hE02_crit := (edge_activeRegion_criteria hv (by decide : (0 : Fin 4) ≠ 2) hcov02).1
  have hE13_crit := (edge_activeRegion_criteria hv (by decide : (1 : Fin 4) ≠ 3) hcov13).1
  have hle : maxNormalCount P ≤ 10 := by
    rw [maxNormalCount_eq_sSup_generic hP ⟨y, hy_gen.1⟩]
    refine csSup_le ⟨normalCount P y, y, hy_gen, rfl⟩ ?_
    rintro _ ⟨y', hy', rfl⟩
    rw [normalCount_three_eq_two_add_two_mul_saddles hP hy']
    have hint_y' := (hP_int y').mp hy'.1
    have hn0 : y' 0 - 20 * y' 1 + 60 * y' 2 < 100 := by
      have h := hint_y' 0
      dsimp [tet10Verts, tet10Normals, tetBase] at h
      rw [inner_fin3] at h
      simp only [PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h
      linarith
    have hn1 : -y' 0 - 80 * y' 1 - 60 * y' 2 < 0 := by
      have h := hint_y' 1
      dsimp [tet10Verts, tet10Normals, tetBase] at h
      rw [inner_fin3] at h
      simp only [PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h
      linarith
    have hn2 : y' 1 + y' 2 < 0 := by
      have h := hint_y' 2
      dsimp [tet10Verts, tet10Normals, tetBase] at h
      rw [inner_fin3] at h
      simp only [PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h
      linarith
    have hn3 : 0 < y' 2 := by
      have h := hint_y' 3
      dsimp [tet10Verts, tet10Normals, tetBase] at h
      rw [inner_fin3] at h
      simp only [PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h
      linarith
    have hnot_03_12 : ¬ (y' ∈ activeRegion P (segment ℝ (tet10Verts 0) (tet10Verts 3)) ∧
        y' ∈ activeRegion P (segment ℝ (tet10Verts 1) (tet10Verts 2))) := by
      rintro ⟨h03, h12⟩
      have h03_2 := (hE03_crit y' h03).2.2.1
      have h12_2 := (hE12_crit y' h12).2.2.1
      dsimp [tet10Verts] at h03_2 h12_2
      rw [inner_fin3] at h03_2 h12_2
      simp only [PiLp.sub_apply, PiLp.neg_apply, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two] at h03_2 h12_2
      linarith
    have h02_13 : y' ∈ activeRegion P (segment ℝ (tet10Verts 0) (tet10Verts 2)) ∧
        y' ∈ activeRegion P (segment ℝ (tet10Verts 1) (tet10Verts 3)) →
        y' ∉ activeRegion P (segment ℝ (tet10Verts 0) (tet10Verts 3)) ∧
        y' ∉ activeRegion P (segment ℝ (tet10Verts 1) (tet10Verts 2)) := by
      rintro ⟨h02, h13⟩
      refine ⟨fun h03 ↦ ?_, fun h12 ↦ ?_⟩
      · have ha := (hE02_crit y' h02).2.2.2.1
        have ha2 := (hE02_crit y' h02).2.2.2.2
        have hb := (hE13_crit y' h13).2.2.2.2
        have hc := (hE03_crit y' h03).2.2.1
        dsimp [tet10Verts] at ha ha2 hb hc
        rw [vec3_sub, vec3_neg] at hc
        simp only [inner_fin3, PiLp.sub_apply, vec3_apply_zero, vec3_apply_one,
          vec3_apply_two] at ha ha2 hb hc
        linarith
      · have ha := (hE02_crit y' h02).2.2.2.2
        have hb := (hE13_crit y' h13).2.2.2.1
        have hb2 := (hE13_crit y' h13).2.2.2.2
        have hc := (hE12_crit y' h12).2.2.1
        dsimp [tet10Verts] at ha hb hb2 hc
        rw [vec3_sub, vec3_neg] at hc
        simp only [inner_fin3, PiLp.sub_apply, vec3_apply_zero, vec3_apply_one,
          vec3_apply_two] at ha hb hb2 hc
        linarith
    have hsad : criticalCountOfIndex P y' 1 ≤ 4 := by
      rw [three_criticalCountOfIndex_one_eq hP hy']
      set A := {E | Convex.IsEdge P E ∧ y' ∈ activeRegion P E}
      have hsub := simplex_edges_subset_six hv (y' := y')
      by_cases h02 : y' ∈ activeRegion P (segment ℝ (tet10Verts 0) (tet10Verts 2))
      · by_cases h13 : y' ∈ activeRegion P (segment ℝ (tet10Verts 1) (tet10Verts 3))
        · obtain ⟨hn03, hn12⟩ := h02_13 ⟨h02, h13⟩
          refine ncard_le_four_of_subset_quad A
            (segment ℝ (tet10Verts 0) (tet10Verts 1)) (segment ℝ (tet10Verts 0) (tet10Verts 2))
            (segment ℝ (tet10Verts 1) (tet10Verts 3)) (segment ℝ (tet10Verts 2) (tet10Verts 3))
            fun E hE ↦ ?_
          rcases hsub hE with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact absurd hE.2 hn03
          · exact absurd hE.2 hn12
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · have hor : y' ∉ activeRegion P (segment ℝ (tet10Verts 0) (tet10Verts 3)) ∨
              y' ∉ activeRegion P (segment ℝ (tet10Verts 1) (tet10Verts 2)) := by
            by_contra hnot; push Not at hnot; exact hnot_03_12 hnot
          rcases hor with hn03 | hn12
          · refine ncard_le_four_of_subset_quad A
              (segment ℝ (tet10Verts 0) (tet10Verts 1)) (segment ℝ (tet10Verts 0) (tet10Verts 2))
              (segment ℝ (tet10Verts 1) (tet10Verts 2)) (segment ℝ (tet10Verts 2) (tet10Verts 3))
              fun E hE ↦ ?_
            rcases hsub hE with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hE.2 hn03
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact absurd hE.2 h13
            · exact Or.inr (Or.inr (Or.inr rfl))
          · refine ncard_le_four_of_subset_quad A
              (segment ℝ (tet10Verts 0) (tet10Verts 1)) (segment ℝ (tet10Verts 0) (tet10Verts 2))
              (segment ℝ (tet10Verts 0) (tet10Verts 3)) (segment ℝ (tet10Verts 2) (tet10Verts 3))
              fun E hE ↦ ?_
            rcases hsub hE with rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact absurd hE.2 hn12
            · exact absurd hE.2 h13
            · exact Or.inr (Or.inr (Or.inr rfl))
      · have hor : y' ∉ activeRegion P (segment ℝ (tet10Verts 0) (tet10Verts 3)) ∨
            y' ∉ activeRegion P (segment ℝ (tet10Verts 1) (tet10Verts 2)) := by
          by_contra hnot; push Not at hnot; exact hnot_03_12 hnot
        rcases hor with hn03 | hn12
        · refine ncard_le_four_of_subset_quad A
            (segment ℝ (tet10Verts 0) (tet10Verts 1)) (segment ℝ (tet10Verts 1) (tet10Verts 2))
            (segment ℝ (tet10Verts 1) (tet10Verts 3)) (segment ℝ (tet10Verts 2) (tet10Verts 3))
            fun E hE ↦ ?_
          rcases hsub hE with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hE.2 h02
          · exact absurd hE.2 hn03
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
        · refine ncard_le_four_of_subset_quad A
            (segment ℝ (tet10Verts 0) (tet10Verts 1)) (segment ℝ (tet10Verts 0) (tet10Verts 3))
            (segment ℝ (tet10Verts 1) (tet10Verts 3)) (segment ℝ (tet10Verts 2) (tet10Verts 3))
            fun E hE ↦ ?_
          rcases hsub hE with rfl | rfl | rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hE.2 h02
          · exact Or.inr (Or.inl rfl)
          · exact absurd hE.2 hn12
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
    omega
  exact ⟨P, hS, le_antisymm hle hge⟩

private def tet12Verts : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 0 0 0
  | 1 => vec3 20 0 0
  | 2 => vec3 14 (-6) 0
  | 3 => vec3 4 (-2) 1

private def tet12Normals : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => vec3 6 (-6) 84
  | 1 => vec3 (-6) (-14) (-4)
  | 2 => vec3 0 20 40
  | 3 => vec3 0 0 (-120)

private lemma tet12_horth (i j : Fin 4) (hji : j ≠ i) :
    ⟪tet12Verts j - tet12Verts (tetBase i), tet12Normals i⟫ = 0 := by
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hji
    | (dsimp [tet12Verts, tet12Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

private lemma tet12_hneg (i : Fin 4) :
    ⟪tet12Verts i - tet12Verts (tetBase i), tet12Normals i⟫ < 0 := by
  fin_cases i <;>
    (dsimp [tet12Verts, tet12Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)

private lemma tet12_witness_normalCount :
    let P := convexHull ℝ (Set.range tet12Verts)
    let y : EuclideanSpace ℝ (Fin 3) := vec3 (47 / 5) (-13287 / 10000) (817 / 1250)
    y ∈ interior P \ bifurcationSet P ∧ normalCount P y = 12 := by
  have hv := affineIndependent_fin4_of_halfspace_signs tet12_horth tet12_hneg
  let P := convexHull ℝ (Set.range tet12Verts)
  let y : EuclideanSpace ℝ (Fin 3) := vec3 (47 / 5) (-13287 / 10000) (817 / 1250)
  obtain ⟨_, hP_int, -, -, -⟩ :=
    simplex_halfspace_criteria hv tet12Normals tetBase tetBase_ne tet12_horth tet12_hneg
  have hy_int : y ∈ interior P := (hP_int y).mpr fun i ↦ by
    fin_cases i <;>
      (dsimp [y, tet12Verts, tet12Normals, tetBase]; rw [vec3_sub, inner_vec3]; norm_num)
  let actV : Fin 4 → Bool
    | 3 => false
    | _ => true
  let actF : Fin 4 → Bool := fun _ ↦ true
  let actE : Fin 4 → Fin 4 → Bool
    | 0, 3 => false
    | _, _ => true
  have hV : ∀ i, if actV i then ∀ j, j ≠ i → 0 < ⟪tet12Verts j - tet12Verts i, y - tet12Verts i⟫
      else ∃ j, j ≠ i ∧ ⟪tet12Verts j - tet12Verts i, y - tet12Verts i⟫ < 0 := fun i ↦ by
    fin_cases i <;> dsimp only [actV]
    · intro j hj; fin_cases j <;>
        first
        | exact absurd rfl hj
        | (dsimp [y, tet12Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
    · intro j hj; fin_cases j <;>
        first
        | exact absurd rfl hj
        | (dsimp [y, tet12Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
    · intro j hj; fin_cases j <;>
        first
        | exact absurd rfl hj
        | (dsimp [y, tet12Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num)
    · exact ⟨0, by decide, by
        dsimp [y, tet12Verts]; rw [vec3_sub, vec3_sub, inner_vec3]; norm_num⟩
  have hF := hF_all_active (verts := tet12Verts) (normals := tet12Normals) (y := y) fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hj |
      (dsimp [y, tet12Verts, tet12Normals, tetBase]
       rw [vec3_sub, inner_vec3, norm_sq_vec3, vec3_smul, vec3_sub, vec3_sub, inner_vec3]
       norm_num)
  have hE : ∀ i j : Fin 4, i < j →
      let k := (otherTwo i j).1; let l := (otherTwo i j).2
      let d := tet12Verts j - tet12Verts i
      if actE i j then 0 < ⟪y - tet12Verts i, d⟫ ∧ 0 < ⟪y - tet12Verts j, -d⟫ ∧
        0 < ⟪d, d⟫ * ⟪tet12Verts k - tet12Verts i, y - tet12Verts i⟫ -
          ⟪y - tet12Verts i, d⟫ * ⟪tet12Verts k - tet12Verts i, d⟫ ∧
        0 < ⟪d, d⟫ * ⟪tet12Verts l - tet12Verts i, y - tet12Verts i⟫ -
          ⟪y - tet12Verts i, d⟫ * ⟪tet12Verts l - tet12Verts i, d⟫
      else ⟪y - tet12Verts i, d⟫ < 0 ∨ ⟪y - tet12Verts j, -d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪tet12Verts k - tet12Verts i, y - tet12Verts i⟫ -
          ⟪y - tet12Verts i, d⟫ * ⟪tet12Verts k - tet12Verts i, d⟫ < 0 ∨
        ⟪d, d⟫ * ⟪tet12Verts l - tet12Verts i, y - tet12Verts i⟫ -
          ⟪y - tet12Verts i, d⟫ * ⟪tet12Verts l - tet12Verts i, d⟫ < 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | dsimp only [actE]
    · have h := otherTwo_pair_cases 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet12Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet12Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · right; left; dsimp [y, tet12Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num
    · have h := otherTwo_pair_cases 1 2 0 3 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet12Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 1 3 0 2 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet12Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
    · have h := otherTwo_pair_cases 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)
      rcases h with ⟨hk, hl⟩ | ⟨hk, hl⟩ <;> erw [hk, hl] <;>
        (refine ⟨?_, ?_, ?_, ?_⟩ <;>
          (dsimp [y, tet12Verts]; simp only [vec3_sub, vec3_neg, inner_vec3]; norm_num))
  have hres := simplex_generic_and_normalCount hv tet12Normals tetBase tetBase_ne tet12_horth
    tet12_hneg hy_int actV actF actE hV hF hE
  refine ⟨hres.1, ?_⟩
  rw [hres.2, card_filter_simplex_faces]
  decide

/-- **Theorem `\label{Thm10normalstetrahedron}`(3)** (`ConcNormals.tex`, lines 478–479): there
exists a nondegenerate 3-simplex `P ⊂ ℝ³` with `maxNormalCount P = 12`. -/
theorem exists_tetrahedron_maxNormalCount_eq_twelve :
    ∃ P : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsSimplex P ∧ maxNormalCount P = 12 := by
  have hv := affineIndependent_fin4_of_halfspace_signs tet12_horth tet12_hneg
  let P := convexHull ℝ (Set.range tet12Verts)
  let y : EuclideanSpace ℝ (Fin 3) := vec3 (47 / 5) (-13287 / 10000) (817 / 1250)
  have hS : Convex.IsSimplex P := isSimplex_of_affineIndependent_fin4 hv
  have hP : Convex.IsPolytope P := Convex.IsSimplex.isPolytope hS
  obtain ⟨_, hP_int, -, -, -⟩ :=
    simplex_halfspace_criteria hv tet12Normals tetBase tetBase_ne tet12_horth tet12_hneg
  obtain ⟨hy_gen, hcount⟩ := tet12_witness_normalCount
  have hge : 12 ≤ maxNormalCount P := hcount ▸ le_maxNormalCount hP hy_gen.1
  have hcov03 : ∀ m : Fin 4, m = 0 ∨ m = 3 ∨ m = 1 ∨ m = 2 := fun m ↦ by fin_cases m <;> decide
  have hcov12 : ∀ m : Fin 4, m = 1 ∨ m = 2 ∨ m = 0 ∨ m = 3 := fun m ↦ by fin_cases m <;> decide
  have hE03_crit := (edge_activeRegion_criteria hv (by decide : (0 : Fin 4) ≠ 3) hcov03).1
  have hE12_crit := (edge_activeRegion_criteria hv (by decide : (1 : Fin 4) ≠ 2) hcov12).1
  have hle : maxNormalCount P ≤ 12 := by
    rw [maxNormalCount_eq_sSup_generic hP ⟨y, hy_gen.1⟩]
    refine csSup_le ⟨normalCount P y, y, hy_gen, rfl⟩ ?_
    rintro _ ⟨y', hy', rfl⟩
    rw [normalCount_three_eq_two_add_two_mul_saddles hP hy']
    have hint_y' := (hP_int y').mp hy'.1
    have hn2 : y' 1 + 2 * y' 2 < 0 := by
      have h := hint_y' 2
      dsimp [tet12Verts, tet12Normals, tetBase] at h
      rw [inner_fin3] at h
      simp only [PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h
      linarith
    have hn3 : 0 < y' 2 := by
      have h := hint_y' 3
      dsimp [tet12Verts, tet12Normals, tetBase] at h
      rw [inner_fin3] at h
      simp only [PiLp.sub_apply, vec3_apply_zero, vec3_apply_one, vec3_apply_two] at h
      linarith
    have hnot_03_12 : ¬ (y' ∈ activeRegion P (segment ℝ (tet12Verts 0) (tet12Verts 3)) ∧
        y' ∈ activeRegion P (segment ℝ (tet12Verts 1) (tet12Verts 2))) := by
      rintro ⟨h03, h12⟩
      have h03_2 := (hE03_crit y' h03).2.2.1
      have h12_2 := (hE12_crit y' h12).2.2.1
      dsimp [tet12Verts] at h03_2 h12_2
      rw [inner_fin3] at h03_2 h12_2
      simp only [PiLp.sub_apply, PiLp.neg_apply, vec3_apply_zero, vec3_apply_one,
        vec3_apply_two] at h03_2 h12_2
      linarith
    have hsad : criticalCountOfIndex P y' 1 ≤ 5 := by
      rw [three_criticalCountOfIndex_one_eq hP hy']
      set A := {E | Convex.IsEdge P E ∧ y' ∈ activeRegion P E}
      have hsub := simplex_edges_subset_six hv (y' := y')
      have hor : y' ∉ activeRegion P (segment ℝ (tet12Verts 0) (tet12Verts 3)) ∨
          y' ∉ activeRegion P (segment ℝ (tet12Verts 1) (tet12Verts 2)) := by
        by_contra hnot; push Not at hnot; exact hnot_03_12 hnot
      rcases hor with hn03 | hn12
      · refine ncard_le_five_of_subset_quint A
          (segment ℝ (tet12Verts 0) (tet12Verts 1)) (segment ℝ (tet12Verts 0) (tet12Verts 2))
          (segment ℝ (tet12Verts 1) (tet12Verts 2)) (segment ℝ (tet12Verts 1) (tet12Verts 3))
          (segment ℝ (tet12Verts 2) (tet12Verts 3)) fun E hE ↦ ?_
        rcases hsub hE with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact absurd hE.2 hn03
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · refine ncard_le_five_of_subset_quint A
          (segment ℝ (tet12Verts 0) (tet12Verts 1)) (segment ℝ (tet12Verts 0) (tet12Verts 2))
          (segment ℝ (tet12Verts 0) (tet12Verts 3)) (segment ℝ (tet12Verts 1) (tet12Verts 3))
          (segment ℝ (tet12Verts 2) (tet12Verts 3)) fun E hE ↦ ?_
        rcases hsub hE with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hE.2 hn12
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    omega
  exact ⟨P, hS, le_antisymm hle hge⟩

/-- **Theorem `\label{Thm10normalstetrahedron}`** (`ConcNormals.tex`, line 456): there exist
3-dimensional simplices (tetrahedra) in `ℝ³` with `maxNormalCount P = 10`, `12`, and `14`. -/
theorem thm10normalstetrahedron :
    (∃ P : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsSimplex P ∧ maxNormalCount P = 10) ∧
    (∃ P : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsSimplex P ∧ maxNormalCount P = 12) ∧
    (∃ P : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsSimplex P ∧ maxNormalCount P = 14) :=
  ⟨exists_tetrahedron_maxNormalCount_eq_ten,
    exists_tetrahedron_maxNormalCount_eq_twelve,
    exists_tetrahedron_maxNormalCount_eq_fourteen⟩

end TetrahedronMaxNormalCount

end Papers.arxiv_2406_01773
