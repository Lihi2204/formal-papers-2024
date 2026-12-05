module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v5), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Pi
public import Mathlib.Topology.Order.LiminfLimsup
public import Mathlib.Topology.Separation.Hausdorff
public import Papers.arxiv_2408_15648.ProjectiveHeightCount
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Projective and Affine Height, Box, and Weak Box Densities

Formalizes projective and affine height densities, box densities, and `i`-th weak box densities on
`ℙ^{2d+1}(ℚ)` and `ℤ^{2d+2}`, equivalence of height densities relative to `ℙ^{2d+1}(ℚ, x)` and
`ℛ^{(d)}(x)`, and comparison theorems establishing that existence of box density implies existence
of height density and every weak box density with the same value under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.heightDensity`, `Papers.arxiv_2408_15648.HasHeightDensity`,
  `Papers.arxiv_2408_15648.affineHeightDensity`,
  `Papers.arxiv_2408_15648.HasAffineHeightDensity`: projective and affine height densities.
* `Papers.arxiv_2408_15648.boxFilter`, `Papers.arxiv_2408_15648.boxDensity`,
  `Papers.arxiv_2408_15648.HasBoxDensity`, `Papers.arxiv_2408_15648.affineBoxDensity`,
  `Papers.arxiv_2408_15648.HasAffineBoxDensity`: projective and affine box densities.
* `Papers.arxiv_2408_15648.hatBoxFilter`, `Papers.arxiv_2408_15648.spliceVec`,
  `Papers.arxiv_2408_15648.weakBoxDensity`, `Papers.arxiv_2408_15648.HasWeakBoxDensity`,
  `Papers.arxiv_2408_15648.affineWeakBoxDensity`,
  `Papers.arxiv_2408_15648.HasAffineWeakBoxDensity`: projective and affine `i`-th weak box
  densities.
* `Papers.arxiv_2408_15648.HasBoxDensity.hasHeightDensity`,
  `Papers.arxiv_2408_15648.HasBoxDensity.hasWeakBoxDensity`,
  `Papers.arxiv_2408_15648.HasAffineBoxDensity.hasAffineHeightDensity`,
  `Papers.arxiv_2408_15648.HasAffineBoxDensity.hasAffineWeakBoxDensity`: box density implies
  height density and weak box density with equal value.

## Source correspondence

* `arXiv:2408.15648v5`, Section 2.1 (`v5_Submitted.tex:403-415`):
  projective and affine height densities and `ℛ^{(d)}(x)` denominator equivalence.
* `arXiv:2408.15648v5`, Section 2.2 (`v5_Submitted.tex:431-468`):
  box densities, weak box densities, and box-implies-height/weak-box comparisons.

## Formalization Notes

* None (the typographical `\mathbb{P}^{2d+2}(\mathbb{Q}, \vec{r})` in `v5_Submitted.tex:433` is
  formalized on `\mathbb{P}^{2d+1}(\mathbb{Q}, \vec{r})` matching `v5_Submitted.tex:427, 449`).
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Filter
open scoped Topology

/-! ### 1. Height densities, box densities, and weak box densities -/

/-- Projective height-ball counting ratio `# 𝒮(x) / # ℙ^{2d+1}(ℚ, x)`
(`v5_Submitted.tex:403-405`). -/
noncomputable def projHeightRatio (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (x : ℝ) : ℝ :=
  (projBallCount 𝒮 x : ℝ) / (projSpaceBallCount (2 * d + 1) x : ℝ)

theorem projHeightRatio_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (x : ℝ) :
    projHeightRatio d 𝒮 x = (projBallCount 𝒮 x : ℝ) / (projSpaceBallCount (2 * d + 1) x : ℝ) :=
  rfl

/-- Lower height density `ḏ(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)` (`v5_Submitted.tex:405`). -/
noncomputable def lowerHeightDensity (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  Filter.liminf (projHeightRatio d 𝒮) Filter.atTop

/-- Upper height density `d̄(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)` (`v5_Submitted.tex:405`). -/
noncomputable def upperHeightDensity (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  Filter.limsup (projHeightRatio d 𝒮) Filter.atTop

/-- Predicate asserting that `𝒮 ⊆ ℙ^{2d+1}(ℚ)` has height density `v`
(`v5_Submitted.tex:403-404`). -/
def HasHeightDensity (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (v : ℝ) : Prop :=
  Tendsto (projHeightRatio d 𝒮) Filter.atTop (𝓝 v)

/-- Height density `𝔡(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)` (`v5_Submitted.tex:403-404`). -/
noncomputable def heightDensity (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  limUnder Filter.atTop (projHeightRatio d 𝒮)

theorem lowerHeightDensity_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) :
    lowerHeightDensity d 𝒮 = Filter.liminf (projHeightRatio d 𝒮) Filter.atTop :=
  rfl

theorem upperHeightDensity_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) :
    upperHeightDensity d 𝒮 = Filter.limsup (projHeightRatio d 𝒮) Filter.atTop :=
  rfl

theorem hasHeightDensity_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (v : ℝ) :
    HasHeightDensity d 𝒮 v = Tendsto (projHeightRatio d 𝒮) Filter.atTop (𝓝 v) :=
  rfl

theorem heightDensity_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) :
    heightDensity d 𝒮 = limUnder Filter.atTop (projHeightRatio d 𝒮) :=
  rfl

/-- `HasHeightDensity d 𝒮 v` pins `heightDensity d 𝒮 = v`. -/
theorem HasHeightDensity.heightDensity_eq {d : ℕ} {𝒮 : Set (ProjCoeffSpace d)} {v : ℝ}
    (h : HasHeightDensity d 𝒮 v) : heightDensity d 𝒮 = v :=
  h.limUnder_eq

/-- Affine height-ball counting ratio `# S(x) / (2x)^{2d+2}` (`v5_Submitted.tex:406-409`). -/
noncomputable def affineHeightRatio (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) (x : ℝ) : ℝ :=
  (intBallCount S x : ℝ) / (2 * x) ^ (2 * d + 2)

theorem affineHeightRatio_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) (x : ℝ) :
    affineHeightRatio d S x = (intBallCount S x : ℝ) / (2 * x) ^ (2 * d + 2) :=
  rfl

/-- Lower affine height density `ḏ*(S)` of `S ⊆ ℤ^{2d+2}` (`v5_Submitted.tex:408-409`). -/
noncomputable def lowerAffineHeightDensity (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  Filter.liminf (affineHeightRatio d S) Filter.atTop

/-- Upper affine height density `d̄*(S)` of `S ⊆ ℤ^{2d+2}` (`v5_Submitted.tex:408-409`). -/
noncomputable def upperAffineHeightDensity (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  Filter.limsup (affineHeightRatio d S) Filter.atTop

/-- Predicate asserting that `S ⊆ ℤ^{2d+2}` has affine height density `v`
(`v5_Submitted.tex:406-408`). -/
def HasAffineHeightDensity (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) (v : ℝ) : Prop :=
  Tendsto (affineHeightRatio d S) Filter.atTop (𝓝 v)

/-- Affine height density `𝔡*(S)` of `S ⊆ ℤ^{2d+2}` (`v5_Submitted.tex:406-408`). -/
noncomputable def affineHeightDensity (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  limUnder Filter.atTop (affineHeightRatio d S)

theorem lowerAffineHeightDensity_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) :
    lowerAffineHeightDensity d S = Filter.liminf (affineHeightRatio d S) Filter.atTop :=
  rfl

theorem upperAffineHeightDensity_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) :
    upperAffineHeightDensity d S = Filter.limsup (affineHeightRatio d S) Filter.atTop :=
  rfl

theorem hasAffineHeightDensity_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) (v : ℝ) :
    HasAffineHeightDensity d S v = Tendsto (affineHeightRatio d S) Filter.atTop (𝓝 v) :=
  rfl

theorem affineHeightDensity_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) :
    affineHeightDensity d S = limUnder Filter.atTop (affineHeightRatio d S) :=
  rfl

/-- `HasAffineHeightDensity d S v` pins `affineHeightDensity d S = v`. -/
theorem HasAffineHeightDensity.affineHeightDensity_eq {d : ℕ} {S : Set (Fin (2 * d + 2) → ℤ)}
    {v : ℝ} (h : HasAffineHeightDensity d S v) : affineHeightDensity d S = v :=
  h.limUnder_eq

/-- Product filter `r_1, …, r_N → ∞` on `ℝ^N` (`v5_Submitted.tex:433`). -/
def boxFilter (N : ℕ) : Filter (Fin N → ℝ) :=
  Filter.pi fun _ : Fin N ↦ Filter.atTop

theorem boxFilter_def (N : ℕ) : boxFilter N = Filter.pi fun _ : Fin N ↦ Filter.atTop :=
  rfl

/-- `boxFilter N` is nontrivial (`NeBot`). -/
instance instNeBotBoxFilter (N : ℕ) : (boxFilter N).NeBot := by
  rw [boxFilter_def]
  infer_instance

/-- Characterization of `boxFilter N` for `N > 0` via uniform lower bounds across coordinates. -/
theorem eventually_boxFilter_iff {N : ℕ} (hN : 0 < N) {P : (Fin N → ℝ) → Prop} :
    (∀ᶠ r in boxFilter N, P r) ↔ ∃ B : ℝ, ∀ r : Fin N → ℝ, (∀ j : Fin N, B ≤ r j) → P r := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  rw [boxFilter_def]
  constructor
  · intro h
    obtain ⟨I, _, t, ht, hsub⟩ := Filter.mem_pi.mp h
    choose b hb using fun j : Fin N ↦ Filter.mem_atTop_sets.mp (ht j)
    refine ⟨Finset.univ.sup' Finset.univ_nonempty b, fun r hr ↦ hsub fun j _ ↦ hb j (r j) ?_⟩
    exact (Finset.le_sup' b (Finset.mem_univ j)).trans (hr j)
  · rintro ⟨B, hB⟩
    refine Filter.mem_of_superset
      (Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop B) fun r hr ↦ ?_
    exact hB r fun j ↦ hr j (Set.mem_univ j)

/-- Projective box counting ratio `# 𝒮(r⃗) / # ℙ^{2d+1}(ℚ, r⃗)` (`v5_Submitted.tex:432-434`). -/
noncomputable def projBoxRatio (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (r : Fin (2 * d + 2) → ℝ) :
    ℝ :=
  (projBoxCount 𝒮 r : ℝ) / (projSpaceBoxCount (2 * d + 1) r : ℝ)

theorem projBoxRatio_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (r : Fin (2 * d + 2) → ℝ) :
    projBoxRatio d 𝒮 r = (projBoxCount 𝒮 r : ℝ) / (projSpaceBoxCount (2 * d + 1) r : ℝ) :=
  rfl

/-- Lower box density `μ̲(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)` (`v5_Submitted.tex:434`). -/
noncomputable def lowerBoxDensity (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  Filter.liminf (projBoxRatio d 𝒮) (boxFilter (2 * d + 2))

/-- Upper box density `μ̄(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)` (`v5_Submitted.tex:434`). -/
noncomputable def upperBoxDensity (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  Filter.limsup (projBoxRatio d 𝒮) (boxFilter (2 * d + 2))

/-- Predicate asserting that `𝒮 ⊆ ℙ^{2d+1}(ℚ)` has box density `v` (`v5_Submitted.tex:432-434`). -/
def HasBoxDensity (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (v : ℝ) : Prop :=
  Tendsto (projBoxRatio d 𝒮) (boxFilter (2 * d + 2)) (𝓝 v)

/-- Box density `μ(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)` (`v5_Submitted.tex:432-434`). -/
noncomputable def boxDensity (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  limUnder (boxFilter (2 * d + 2)) (projBoxRatio d 𝒮)

theorem lowerBoxDensity_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) :
    lowerBoxDensity d 𝒮 = Filter.liminf (projBoxRatio d 𝒮) (boxFilter (2 * d + 2)) :=
  rfl

theorem upperBoxDensity_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) :
    upperBoxDensity d 𝒮 = Filter.limsup (projBoxRatio d 𝒮) (boxFilter (2 * d + 2)) :=
  rfl

theorem hasBoxDensity_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (v : ℝ) :
    HasBoxDensity d 𝒮 v = Tendsto (projBoxRatio d 𝒮) (boxFilter (2 * d + 2)) (𝓝 v) :=
  rfl

theorem boxDensity_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) :
    boxDensity d 𝒮 = limUnder (boxFilter (2 * d + 2)) (projBoxRatio d 𝒮) :=
  rfl

/-- `HasBoxDensity d 𝒮 v` pins `boxDensity d 𝒮 = v`. -/
theorem HasBoxDensity.boxDensity_eq {d : ℕ} {𝒮 : Set (ProjCoeffSpace d)} {v : ℝ}
    (h : HasBoxDensity d 𝒮 v) : boxDensity d 𝒮 = v :=
  h.limUnder_eq

/-- Affine box counting ratio `# S(r⃗) / # Box(r⃗)` (`v5_Submitted.tex:436-440`). -/
noncomputable def affineBoxRatio (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ))
    (r : Fin (2 * d + 2) → ℝ) : ℝ :=
  (intBoxCount S r : ℝ) / (boxCount r : ℝ)

theorem affineBoxRatio_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) (r : Fin (2 * d + 2) → ℝ) :
    affineBoxRatio d S r = (intBoxCount S r : ℝ) / (boxCount r : ℝ) :=
  rfl

/-- Lower affine box density `μ̲*(S)` of `S ⊆ ℤ^{2d+2}` (`v5_Submitted.tex:438-440`). -/
noncomputable def lowerAffineBoxDensity (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  Filter.liminf (affineBoxRatio d S) (boxFilter (2 * d + 2))

/-- Upper affine box density `μ̄*(S)` of `S ⊆ ℤ^{2d+2}` (`v5_Submitted.tex:438-440`). -/
noncomputable def upperAffineBoxDensity (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  Filter.limsup (affineBoxRatio d S) (boxFilter (2 * d + 2))

/-- Predicate asserting that `S ⊆ ℤ^{2d+2}` has affine box density `v`
(`v5_Submitted.tex:436-438`). -/
def HasAffineBoxDensity (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) (v : ℝ) : Prop :=
  Tendsto (affineBoxRatio d S) (boxFilter (2 * d + 2)) (𝓝 v)

/-- Affine box density `μ*(S)` of `S ⊆ ℤ^{2d+2}` (`v5_Submitted.tex:436-438`). -/
noncomputable def affineBoxDensity (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  limUnder (boxFilter (2 * d + 2)) (affineBoxRatio d S)

theorem lowerAffineBoxDensity_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) :
    lowerAffineBoxDensity d S = Filter.liminf (affineBoxRatio d S) (boxFilter (2 * d + 2)) :=
  rfl

theorem upperAffineBoxDensity_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) :
    upperAffineBoxDensity d S = Filter.limsup (affineBoxRatio d S) (boxFilter (2 * d + 2)) :=
  rfl

theorem hasAffineBoxDensity_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) (v : ℝ) :
    HasAffineBoxDensity d S v = Tendsto (affineBoxRatio d S) (boxFilter (2 * d + 2)) (𝓝 v) :=
  rfl

theorem affineBoxDensity_def (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) :
    affineBoxDensity d S = limUnder (boxFilter (2 * d + 2)) (affineBoxRatio d S) :=
  rfl

/-- `HasAffineBoxDensity d S v` pins `affineBoxDensity d S = v`. -/
theorem HasAffineBoxDensity.affineBoxDensity_eq {d : ℕ} {S : Set (Fin (2 * d + 2) → ℤ)} {v : ℝ}
    (h : HasAffineBoxDensity d S v) : affineBoxDensity d S = v :=
  h.limUnder_eq

/-- Product filter `r_1, …, r̂_i, …, r_N → ∞` omitting the `i`-th coordinate
(`v5_Submitted.tex:443-445`). -/
def hatBoxFilter (N : ℕ) (i : Fin N) : Filter ({j : Fin N // j ≠ i} → ℝ) :=
  Filter.pi fun _ ↦ Filter.atTop

theorem hatBoxFilter_def (N : ℕ) (i : Fin N) :
    hatBoxFilter N i = Filter.pi fun _ ↦ Filter.atTop :=
  rfl

/-- `hatBoxFilter N i` is nontrivial (`NeBot`). -/
instance instNeBotHatBoxFilter (N : ℕ) (i : Fin N) : (hatBoxFilter N i).NeBot := by
  rw [hatBoxFilter_def]
  infer_instance

/-- Characterization of `hatBoxFilter N i` (`1 < N`) via uniform coordinate lower bounds. -/
theorem eventually_hatBoxFilter_iff {N : ℕ} (hN : 1 < N) (i : Fin N)
    {P : ({j : Fin N // j ≠ i} → ℝ) → Prop} :
    (∀ᶠ rHat in hatBoxFilter N i, P rHat) ↔
      ∃ B : ℝ, ∀ rHat : {j : Fin N // j ≠ i} → ℝ, (∀ j, B ≤ rHat j) → P rHat := by
  have : Nonempty {j : Fin N // j ≠ i} := by
    by_cases hi : i.1 = 0
    · exact ⟨⟨⟨1, hN⟩, fun h ↦ by have : 1 = i.1 := congr_arg Fin.val h; omega⟩⟩
    · exact ⟨⟨⟨0, by omega⟩, fun h ↦ hi (congr_arg Fin.val h).symm⟩⟩
  rw [hatBoxFilter_def]
  constructor
  · intro h
    obtain ⟨I, _, t, ht, hsub⟩ := Filter.mem_pi.mp h
    choose b hb using fun j : {j : Fin N // j ≠ i} ↦ Filter.mem_atTop_sets.mp (ht j)
    refine ⟨Finset.univ.sup' Finset.univ_nonempty b, fun rHat hr ↦
      hsub fun j _ ↦ hb j (rHat j) ?_⟩
    exact (Finset.le_sup' b (Finset.mem_univ j)).trans (hr j)
  · rintro ⟨B, hB⟩
    refine Filter.mem_of_superset
      (Filter.pi_mem_pi Set.finite_univ fun _ _ ↦ Filter.Ici_mem_atTop B) fun rHat hr ↦ ?_
    exact hB rHat fun j ↦ hr j (Set.mem_univ j)

/-- Splices an omitted-coordinate vector `rHat` and `i`-th coordinate `rn` into `Fin N → ℝ`. -/
def spliceVec {N : ℕ} (i : Fin N) (rHat : {j : Fin N // j ≠ i} → ℝ) (rn : ℝ) : Fin N → ℝ :=
  fun j ↦ if h : j = i then rn else rHat ⟨j, h⟩

theorem spliceVec_def {N : ℕ} (i : Fin N) (rHat : {j : Fin N // j ≠ i} → ℝ) (rn : ℝ) :
    spliceVec i rHat rn = fun j ↦ if h : j = i then rn else rHat ⟨j, h⟩ :=
  rfl

@[simp]
theorem spliceVec_same {N : ℕ} (i : Fin N) (rHat : {j : Fin N // j ≠ i} → ℝ) (rn : ℝ) :
    spliceVec i rHat rn i = rn := by
  simp [spliceVec]

@[simp]
theorem spliceVec_ne {N : ℕ} (i : Fin N) (rHat : {j : Fin N // j ≠ i} → ℝ) (rn : ℝ)
    {j : Fin N} (hj : j ≠ i) : spliceVec i rHat rn j = rHat ⟨j, hj⟩ := by
  simp [spliceVec, hj]

/-- Lower `i`-th weak box density `μ̲_i(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)`
(`v5_Submitted.tex:446-451`). -/
noncomputable def lowerWeakBoxDensity (d : ℕ) (i : Fin (2 * d + 2))
    (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  Filter.liminf
    (fun rHat ↦ Filter.liminf (fun rn ↦ projBoxRatio d 𝒮 (spliceVec i rHat rn)) Filter.atTop)
    (hatBoxFilter (2 * d + 2) i)

/-- Upper `i`-th weak box density `μ̄_i(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)`
(`v5_Submitted.tex:446-451`). -/
noncomputable def upperWeakBoxDensity (d : ℕ) (i : Fin (2 * d + 2))
    (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  Filter.limsup
    (fun rHat ↦ Filter.limsup (fun rn ↦ projBoxRatio d 𝒮 (spliceVec i rHat rn)) Filter.atTop)
    (hatBoxFilter (2 * d + 2) i)

/-- Predicate asserting that `𝒮 ⊆ ℙ^{2d+1}(ℚ)` has `i`-th weak box density `v`
(`v5_Submitted.tex:452-453`). -/
def HasWeakBoxDensity (d : ℕ) (i : Fin (2 * d + 2)) (𝒮 : Set (ProjCoeffSpace d)) (v : ℝ) : Prop :=
  lowerWeakBoxDensity d i 𝒮 = v ∧ upperWeakBoxDensity d i 𝒮 = v

/-- `i`-th weak box density `μ_i(𝒮)` of `𝒮 ⊆ ℙ^{2d+1}(ℚ)` (`v5_Submitted.tex:452-453`). -/
noncomputable def weakBoxDensity (d : ℕ) (i : Fin (2 * d + 2)) (𝒮 : Set (ProjCoeffSpace d)) : ℝ :=
  lowerWeakBoxDensity d i 𝒮

theorem lowerWeakBoxDensity_def (d : ℕ) (i : Fin (2 * d + 2)) (𝒮 : Set (ProjCoeffSpace d)) :
    lowerWeakBoxDensity d i 𝒮 = Filter.liminf
      (fun rHat ↦ Filter.liminf (fun rn ↦ projBoxRatio d 𝒮 (spliceVec i rHat rn)) Filter.atTop)
      (hatBoxFilter (2 * d + 2) i) :=
  rfl

theorem upperWeakBoxDensity_def (d : ℕ) (i : Fin (2 * d + 2)) (𝒮 : Set (ProjCoeffSpace d)) :
    upperWeakBoxDensity d i 𝒮 = Filter.limsup
      (fun rHat ↦ Filter.limsup (fun rn ↦ projBoxRatio d 𝒮 (spliceVec i rHat rn)) Filter.atTop)
      (hatBoxFilter (2 * d + 2) i) :=
  rfl

theorem hasWeakBoxDensity_def (d : ℕ) (i : Fin (2 * d + 2)) (𝒮 : Set (ProjCoeffSpace d))
    (v : ℝ) :
    HasWeakBoxDensity d i 𝒮 v =
      (lowerWeakBoxDensity d i 𝒮 = v ∧ upperWeakBoxDensity d i 𝒮 = v) :=
  rfl

theorem weakBoxDensity_def (d : ℕ) (i : Fin (2 * d + 2)) (𝒮 : Set (ProjCoeffSpace d)) :
    weakBoxDensity d i 𝒮 = lowerWeakBoxDensity d i 𝒮 :=
  rfl

/-- `HasWeakBoxDensity d i 𝒮 v` pins `weakBoxDensity d i 𝒮 = v`. -/
theorem HasWeakBoxDensity.weakBoxDensity_eq {d : ℕ} {i : Fin (2 * d + 2)}
    {𝒮 : Set (ProjCoeffSpace d)} {v : ℝ} (h : HasWeakBoxDensity d i 𝒮 v) :
    weakBoxDensity d i 𝒮 = v :=
  h.1

/-- Lower affine `i`-th weak box density `μ̲_i*(S)` of `S ⊆ ℤ^{2d+2}`
(`v5_Submitted.tex:455-457`). -/
noncomputable def lowerAffineWeakBoxDensity (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  Filter.liminf
    (fun rHat ↦ Filter.liminf (fun rn ↦ affineBoxRatio d S (spliceVec i rHat rn)) Filter.atTop)
    (hatBoxFilter (2 * d + 2) i)

/-- Upper affine `i`-th weak box density `μ̄_i*(S)` of `S ⊆ ℤ^{2d+2}`
(`v5_Submitted.tex:455-457`). -/
noncomputable def upperAffineWeakBoxDensity (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  Filter.limsup
    (fun rHat ↦ Filter.limsup (fun rn ↦ affineBoxRatio d S (spliceVec i rHat rn)) Filter.atTop)
    (hatBoxFilter (2 * d + 2) i)

/-- Predicate asserting that `S ⊆ ℤ^{2d+2}` has affine `i`-th weak box density `v`
(`v5_Submitted.tex:455-457`). -/
def HasAffineWeakBoxDensity (d : ℕ) (i : Fin (2 * d + 2)) (S : Set (Fin (2 * d + 2) → ℤ))
    (v : ℝ) : Prop :=
  lowerAffineWeakBoxDensity d i S = v ∧ upperAffineWeakBoxDensity d i S = v

/-- Affine `i`-th weak box density `μ_i*(S)` of `S ⊆ ℤ^{2d+2}` (`v5_Submitted.tex:455-457`). -/
noncomputable def affineWeakBoxDensity (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) : ℝ :=
  lowerAffineWeakBoxDensity d i S

theorem lowerAffineWeakBoxDensity_def (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) :
    lowerAffineWeakBoxDensity d i S = Filter.liminf
      (fun rHat ↦ Filter.liminf (fun rn ↦ affineBoxRatio d S (spliceVec i rHat rn)) Filter.atTop)
      (hatBoxFilter (2 * d + 2) i) :=
  rfl

theorem upperAffineWeakBoxDensity_def (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) :
    upperAffineWeakBoxDensity d i S = Filter.limsup
      (fun rHat ↦ Filter.limsup (fun rn ↦ affineBoxRatio d S (spliceVec i rHat rn)) Filter.atTop)
      (hatBoxFilter (2 * d + 2) i) :=
  rfl

theorem hasAffineWeakBoxDensity_def (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) (v : ℝ) :
    HasAffineWeakBoxDensity d i S v =
      (lowerAffineWeakBoxDensity d i S = v ∧ upperAffineWeakBoxDensity d i S = v) :=
  rfl

theorem affineWeakBoxDensity_def (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) :
    affineWeakBoxDensity d i S = lowerAffineWeakBoxDensity d i S :=
  rfl

/-- `HasAffineWeakBoxDensity d i S v` pins `affineWeakBoxDensity d i S = v`. -/
theorem HasAffineWeakBoxDensity.affineWeakBoxDensity_eq {d : ℕ} {i : Fin (2 * d + 2)}
    {S : Set (Fin (2 * d + 2) → ℤ)} {v : ℝ} (h : HasAffineWeakBoxDensity d i S v) :
    affineWeakBoxDensity d i S = v :=
  h.1

/-! ### 2. Boundedness, `ℛ^{(d)}` denominator equivalence, and box-implies-height/weak-box -/

/-- `projBoxRatio d 𝒮 r` lies in `[0, 1]` for all `r`. -/
theorem projBoxRatio_mem_Icc (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (r : Fin (2 * d + 2) → ℝ) :
    0 ≤ projBoxRatio d 𝒮 r ∧ projBoxRatio d 𝒮 r ≤ 1 := by
  refine ⟨by rw [projBoxRatio_def]; positivity, ?_⟩
  rw [projBoxRatio_def]
  have hle : projBoxCount 𝒮 r ≤ projSpaceBoxCount (2 * d + 1) r := by
    have := projBoxCount_add_compl 𝒮 r
    omega
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- `affineBoxRatio d S r` lies in `[0, 1]` for all `r`. -/
theorem affineBoxRatio_mem_Icc (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ))
    (r : Fin (2 * d + 2) → ℝ) :
    0 ≤ affineBoxRatio d S r ∧ affineBoxRatio d S r ≤ 1 := by
  refine ⟨by rw [affineBoxRatio_def]; positivity, ?_⟩
  rw [affineBoxRatio_def]
  have hle : intBoxCount S r ≤ boxCount r := by
    rw [intBoxCount_def, boxCount_def]
    exact Nat.card_mono (finite_intBox r) fun _ h ↦ h.2
  exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)

/-- `projHeightRatio d 𝒮 x` equals `projBoxRatio d 𝒮 (fun _ ↦ x)` and lies in `[0, 1]`. -/
theorem projHeightRatio_eq_projBoxRatio_const (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (x : ℝ) :
    projHeightRatio d 𝒮 x = projBoxRatio d 𝒮 (fun _ ↦ x) := by
  simp [projHeightRatio_def, projBoxRatio_def]

/-- For `x ≥ 1`, `affineHeightRatio d S x` lies in `[0, (3 / 2) ^ (2 * d + 2)]`. -/
theorem affineHeightRatio_mem_Icc_of_one_le (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ))
    {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ affineHeightRatio d S x ∧ affineHeightRatio d S x ≤ (3 / 2 : ℝ) ^ (2 * d + 2) := by
  refine ⟨by rw [affineHeightRatio_def]; positivity, ?_⟩
  rw [affineHeightRatio_def]
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hle1 : intBallCount S x ≤ boxCount (fun _ : Fin (2 * d + 2) ↦ x) := by
    rw [← intBoxCount_const, intBoxCount_def, boxCount_def]
    exact Nat.card_mono (finite_intBox _) fun _ h ↦ h.2
  have hbox : (boxCount (fun _ : Fin (2 * d + 2) ↦ x) : ℝ) =
      (2 * (⌊x⌋₊ : ℝ) + 1) ^ (2 * d + 2) := by
    rw [boxCount_eq_prod (fun _ ↦ hx0)]
    simp
  have h3x : 2 * (⌊x⌋₊ : ℝ) + 1 ≤ 3 * x := by
    have := Nat.floor_le hx0
    linarith
  calc (intBallCount S x : ℝ) / (2 * x) ^ (2 * d + 2)
      ≤ (2 * (⌊x⌋₊ : ℝ) + 1) ^ (2 * d + 2) / (2 * x) ^ (2 * d + 2) := by
        gcongr
        rw [← hbox]
        exact_mod_cast hle1
    _ ≤ (3 * x) ^ (2 * d + 2) / (2 * x) ^ (2 * d + 2) := by gcongr
    _ = (3 / 2 : ℝ) ^ (2 * d + 2) := by
        rw [← div_pow]
        congr 1
        have hx_ne : x ≠ 0 := by positivity
        field_simp [hx_ne]

/-- Boundedness and coboundedness of eventually interval-bounded real functions along a `NeBot`
filter. -/
theorem isBoundedUnder_of_eventually_Icc {α : Type*} {f : Filter α} [NeBot f] {u : α → ℝ}
    {a b : ℝ} (h : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b) :
    f.IsBoundedUnder (· ≤ ·) u ∧ f.IsBoundedUnder (· ≥ ·) u ∧
      f.IsCoboundedUnder (· ≤ ·) u ∧ f.IsCoboundedUnder (· ≥ ·) u := by
  have hle : f.IsBoundedUnder (· ≤ ·) u := ⟨b, Filter.eventually_map.mpr (h.mono fun _ hx ↦ hx.2)⟩
  have hge : f.IsBoundedUnder (· ≥ ·) u := ⟨a, Filter.eventually_map.mpr (h.mono fun _ hx ↦ hx.1)⟩
  exact ⟨hle, hge, hge.isCobounded_le, hle.isCobounded_ge⟩

/-- Bounded real functions along a `NeBot` filter converge to `v` iff `liminf = v` and
`limsup = v`. -/
theorem tendsto_iff_liminf_eq_and_limsup_eq {α : Type*} {f : Filter α} [NeBot f] {u : α → ℝ}
    {a b v : ℝ} (hbound : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b) :
    Tendsto u f (𝓝 v) ↔ Filter.liminf u f = v ∧ Filter.limsup u f = v := by
  obtain ⟨hle, hge, _, _⟩ := isBoundedUnder_of_eventually_Icc hbound
  exact ⟨fun h ↦ ⟨h.liminf_eq, h.limsup_eq⟩,
    fun ⟨hinf, hsup⟩ ↦ le_nhds_of_limsSup_eq_limsInf hle hge hsup hinf⟩

private lemma liminf_le_liminf_of_tendsto_sub_zero {α : Type*} {f : Filter α} [NeBot f]
    {u w : α → ℝ} {a b : ℝ} (hu : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b)
    (hw : ∀ᶠ x in f, a - 1 ≤ w x ∧ w x ≤ b + 1)
    (hdiff : Tendsto (fun x ↦ w x - u x) f (𝓝 0)) :
    Filter.liminf u f ≤ Filter.liminf w f ∧ Filter.limsup w f ≤ Filter.limsup u f := by
  obtain ⟨hu_le, hu_ge, _, _⟩ := isBoundedUnder_of_eventually_Icc hu
  obtain ⟨_, _, hw_coble, hw_cobge⟩ := isBoundedUnder_of_eventually_Icc hw
  constructor
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine liminf_le_of_le hu_ge fun c hc ↦ ?_
    have hcw : ∀ᶠ x in f, c - ε ≤ w x := by
      filter_upwards [hc, (tendsto_order.mp hdiff).1 (-ε) (neg_lt_zero.mpr hε)] with x hcx hwx
      linarith
    linarith [le_liminf_of_le hw_cobge hcw]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle : Filter.limsup w f - ε ≤ Filter.limsup u f := by
      refine le_limsup_of_le hu_le fun c hc ↦ ?_
      have hcw : ∀ᶠ x in f, w x ≤ c + ε := by
        filter_upwards [hc, (tendsto_order.mp hdiff).2 ε hε] with x hcx hwx
        linarith
      linarith [limsup_le_of_le hw_coble hcw]
    linarith

/-- If `u` is eventually bounded and `w - u → 0` along `f`, then `liminf` and `limsup` of `w`
agree with those of `u`. -/
theorem liminf_and_limsup_eq_of_tendsto_sub_zero {α : Type*} {f : Filter α} [NeBot f]
    {u w : α → ℝ} {a b : ℝ} (hu : ∀ᶠ x in f, a ≤ u x ∧ u x ≤ b)
    (hdiff : Tendsto (fun x ↦ w x - u x) f (𝓝 0)) :
    Filter.liminf w f = Filter.liminf u f ∧ Filter.limsup w f = Filter.limsup u f := by
  have hw : ∀ᶠ x in f, a - 1 ≤ w x ∧ w x ≤ b + 1 := by
    filter_upwards [hu, (tendsto_order.mp hdiff).1 (-1) (by norm_num),
      (tendsto_order.mp hdiff).2 1 zero_lt_one] with x hux h1 h2
    exact ⟨by linarith, by linarith⟩
  have h1 := liminf_le_liminf_of_tendsto_sub_zero hu hw hdiff
  have hdiff' : Tendsto (fun x ↦ u x - w x) f (𝓝 0) := by simpa using hdiff.neg
  have hu' : ∀ᶠ x in f, (a - 1) - 1 ≤ u x ∧ u x ≤ (b + 1) + 1 :=
    hu.mono fun _ h ↦ ⟨by linarith, by linarith⟩
  have h2 := liminf_le_liminf_of_tendsto_sub_zero hw hu' hdiff'
  exact ⟨le_antisymm h2.1 h1.1, le_antisymm h1.2 h2.2⟩

/-- Projective height ratio relative to `ℛ^{(d)}(x)` (`v5_Submitted.tex:413-415`). -/
noncomputable def ratMapHeightRatio (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (x : ℝ) : ℝ :=
  (projBallCount 𝒮 x : ℝ) / (projBallCount (ratMapLocus d) x : ℝ)

theorem ratMapHeightRatio_def (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) (x : ℝ) :
    ratMapHeightRatio d 𝒮 x = (projBallCount 𝒮 x : ℝ) / (projBallCount (ratMapLocus d) x : ℝ) :=
  rfl

/-- Replacing `# ℙ^{2d+1}(ℚ, x)` by `# ℛ^{(d)}(x)` leaves lower, upper, and exact height densities
unchanged (`v5_Submitted.tex:412-415`). -/
theorem ratMapHeightRatio_liminf_limsup_eq {d : ℕ} (hd : 2 ≤ d) (𝒮 : Set (ProjCoeffSpace d)) :
    Filter.liminf (ratMapHeightRatio d 𝒮) Filter.atTop = lowerHeightDensity d 𝒮 ∧
      Filter.limsup (ratMapHeightRatio d 𝒮) Filter.atTop = upperHeightDensity d 𝒮 := by
  have hrat := tendsto_ratMapLocus_div_projSpaceBallCount hd
  have hinv : Tendsto (fun x : ℝ ↦
      (projSpaceBallCount (2 * d + 1) x : ℝ) / (projBallCount (ratMapLocus d) x : ℝ))
      Filter.atTop (𝓝 1) := by
    simpa [one_div] using hrat.inv₀ one_ne_zero
  have h1lt : (1 : ℝ) < ((2 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * d + 2)
  have hre : 0 < (riemannZeta (2 * d + 2 : ℕ)).re := by
    simpa using riemannZeta_re_pos_of_one_lt h1lt
  have hpos_lim : (0 : ℝ) < 1 / (2 * (riemannZeta (2 * d + 2 : ℕ)).re) := by positivity
  have hproj_pos : ∀ᶠ x : ℝ in Filter.atTop, 0 < (projSpaceBallCount (2 * d + 1) x : ℝ) := by
    filter_upwards [(tendsto_order.mp (tendsto_projSpaceBallCount_div hd)).1 0 hpos_lim,
      Filter.eventually_gt_atTop (0 : ℝ)] with x hx _
    by_contra hle
    push Not at hle
    have h0 : (projSpaceBallCount (2 * d + 1) x : ℝ) = 0 :=
      le_antisymm hle (Nat.cast_nonneg _)
    simp [h0] at hx
  have hdiff : Tendsto (fun x ↦ ratMapHeightRatio d 𝒮 x - projHeightRatio d 𝒮 x)
      Filter.atTop (𝓝 0) := by
    have hc0 : Tendsto (fun x : ℝ ↦
        (projSpaceBallCount (2 * d + 1) x : ℝ) / (projBallCount (ratMapLocus d) x : ℝ) - 1)
        Filter.atTop (𝓝 0) := by
      simpa using hinv.sub_const 1
    refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hc0.norm)
    filter_upwards [hproj_pos] with x hx
    have hrew : ratMapHeightRatio d 𝒮 x - projHeightRatio d 𝒮 x =
        projHeightRatio d 𝒮 x *
          ((projSpaceBallCount (2 * d + 1) x : ℝ) / (projBallCount (ratMapLocus d) x : ℝ) - 1) := by
      rw [ratMapHeightRatio_def, projHeightRatio_def]
      have hne : (projSpaceBallCount (2 * d + 1) x : ℝ) ≠ 0 := hx.ne'
      field_simp [hne]
    rw [hrew, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hb := projBoxRatio_mem_Icc d 𝒮 (fun _ ↦ x)
    rw [← projHeightRatio_eq_projBoxRatio_const] at hb
    rw [abs_of_nonneg hb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.2
  exact liminf_and_limsup_eq_of_tendsto_sub_zero
    (Eventually.of_forall fun x ↦ by
      rw [projHeightRatio_eq_projBoxRatio_const]; exact projBoxRatio_mem_Icc d 𝒮 _)
    hdiff

/-- Equivalence of `HasHeightDensity d 𝒮 v` with convergence of `ratMapHeightRatio d 𝒮`
(`v5_Submitted.tex:412-415`). -/
theorem hasHeightDensity_iff_tendsto_ratMapHeightRatio {d : ℕ} (hd : 2 ≤ d)
    {𝒮 : Set (ProjCoeffSpace d)} (h𝒮 : 𝒮 ⊆ ratMapLocus d) (v : ℝ) :
    HasHeightDensity d 𝒮 v ↔ Tendsto (ratMapHeightRatio d 𝒮) Filter.atTop (𝓝 v) := by
  have hbd_proj : ∀ᶠ x in Filter.atTop, 0 ≤ projHeightRatio d 𝒮 x ∧ projHeightRatio d 𝒮 x ≤ 1 :=
    Eventually.of_forall fun x ↦ by
      rw [projHeightRatio_eq_projBoxRatio_const]; exact projBoxRatio_mem_Icc d 𝒮 _
  have hbd_rat : ∀ᶠ x in Filter.atTop, 0 ≤ ratMapHeightRatio d 𝒮 x ∧ ratMapHeightRatio d 𝒮 x ≤ 1 :=
    Eventually.of_forall fun x ↦ by
      refine ⟨by rw [ratMapHeightRatio_def]; positivity, ?_⟩
      rw [ratMapHeightRatio_def]
      have hle : projBallCount 𝒮 x ≤ projBallCount (ratMapLocus d) x := by
        rw [projBallCount_def, projBallCount_def]
        exact Nat.card_mono (finite_projBall _ x) fun _ h ↦ ⟨h𝒮 h.1, h.2⟩
      exact div_le_one_of_le₀ (by exact_mod_cast hle) (Nat.cast_nonneg _)
  rw [hasHeightDensity_def, tendsto_iff_liminf_eq_and_limsup_eq hbd_proj,
    tendsto_iff_liminf_eq_and_limsup_eq hbd_rat,
    (ratMapHeightRatio_liminf_limsup_eq hd 𝒮).1,
    (ratMapHeightRatio_liminf_limsup_eq hd 𝒮).2,
    ← lowerHeightDensity_def, ← upperHeightDensity_def]

/-- Diagonal map `x ↦ (x, …, x)` tends to `boxFilter N` along `Filter.atTop`. -/
theorem tendsto_const_vec_boxFilter (N : ℕ) :
    Tendsto (fun x : ℝ ↦ (fun _ : Fin N ↦ x)) Filter.atTop (boxFilter N) := by
  rw [boxFilter_def, Filter.tendsto_pi]
  exact fun _ ↦ tendsto_id

/-- `lowerBoxDensity` bounds `lowerHeightDensity` below and `upperBoxDensity` bounds
`upperHeightDensity` above. -/
theorem boxDensity_le_heightDensity_bounds (d : ℕ) (𝒮 : Set (ProjCoeffSpace d)) :
    lowerBoxDensity d 𝒮 ≤ lowerHeightDensity d 𝒮 ∧
      lowerHeightDensity d 𝒮 ≤ upperHeightDensity d 𝒮 ∧
      upperHeightDensity d 𝒮 ≤ upperBoxDensity d 𝒮 := by
  have hdiag := tendsto_const_vec_boxFilter (2 * d + 2)
  obtain ⟨hbox_le, hbox_ge, _, _⟩ :=
    isBoundedUnder_of_eventually_Icc (f := boxFilter (2 * d + 2))
      (Eventually.of_forall (projBoxRatio_mem_Icc d 𝒮))
  obtain ⟨hh_le, hh_ge, _, _⟩ :=
    isBoundedUnder_of_eventually_Icc (f := Filter.atTop) (u := projHeightRatio d 𝒮)
      (Eventually.of_forall fun x ↦ by
        rw [projHeightRatio_eq_projBoxRatio_const]; exact projBoxRatio_mem_Icc d 𝒮 _)
  obtain ⟨_, _, hmap_coble, hmap_cobge⟩ :=
    isBoundedUnder_of_eventually_Icc
      (f := Filter.map (fun x : ℝ ↦ fun _ : Fin (2 * d + 2) ↦ x) Filter.atTop)
      (Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ projBoxRatio_mem_Icc d 𝒮 _))
  have hcomp : projHeightRatio d 𝒮 = projBoxRatio d 𝒮 ∘ (fun x : ℝ ↦ (fun _ ↦ x)) := by
    ext x; exact projHeightRatio_eq_projBoxRatio_const d 𝒮 x
  exact ⟨by rw [lowerBoxDensity_def, lowerHeightDensity_def, hcomp]
            exact hdiag.liminf_le_liminf_comp hmap_cobge hbox_ge,
    liminf_le_limsup hh_le hh_ge,
    by rw [upperHeightDensity_def, upperBoxDensity_def, hcomp]
       exact hdiag.limsup_comp_le_limsup hmap_coble hbox_le⟩

/-- `(2 ⌊x⌋₊ + 1)^N / (2x)^N → 1` as `x → ∞`. -/
theorem tendsto_boxCount_const_div_pow (N : ℕ) :
    Tendsto (fun x : ℝ ↦ (boxCount (fun _ : Fin N ↦ x) : ℝ) / (2 * x) ^ N)
      Filter.atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ ((2 * (⌊x⌋₊ : ℝ) + 1) / (2 * x)) ^ N)
      Filter.atTop (𝓝 (1 ^ N)) := by
    refine Filter.Tendsto.pow ?_ N
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Filter.eventually_gt_atTop (max 1 (1 / ε))] with x hxmax
    have hx1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hxmax
    have hx0 : 0 < x := zero_lt_one.trans hx1
    rw [Real.dist_eq]
    have hfl1 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0.le
    have hfl2 : x - 1 < (⌊x⌋₊ : ℝ) := Nat.sub_one_lt_floor x
    have hrew : (2 * (⌊x⌋₊ : ℝ) + 1) / (2 * x) - 1 =
        (2 * ((⌊x⌋₊ : ℝ) - x) + 1) / (2 * x) := by
      field_simp [hx0.ne']; ring
    rw [hrew, abs_div, abs_of_pos (by positivity : 0 < 2 * x)]
    have hnum : |2 * ((⌊x⌋₊ : ℝ) - x) + 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |2 * ((⌊x⌋₊ : ℝ) - x) + 1| / (2 * x)
        ≤ 1 / (2 * x) := by gcongr
      _ ≤ 1 / x := by gcongr; linarith
      _ < ε := by
          have hgt : 1 / ε < x := lt_of_le_of_lt (le_max_right _ _) hxmax
          rwa [one_div_lt hx0 hε]
  rw [one_pow] at h1
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx0
  rw [div_pow, boxCount_eq_prod (fun _ ↦ hx0)]
  simp

/-- `lowerAffineHeightDensity` and `upperAffineHeightDensity` agree with `liminf` and `limsup` of
`affineBoxRatio d S (fun _ ↦ x)` along `Filter.atTop`. -/
theorem affineHeightDensity_eq_diag_affineBoxRatio (d : ℕ) (S : Set (Fin (2 * d + 2) → ℤ)) :
    lowerAffineHeightDensity d S =
        Filter.liminf (fun x ↦ affineBoxRatio d S (fun _ ↦ x)) Filter.atTop ∧
      upperAffineHeightDensity d S =
        Filter.limsup (fun x ↦ affineBoxRatio d S (fun _ ↦ x)) Filter.atTop := by
  let diagRatio : ℝ → ℝ := fun x ↦ affineBoxRatio d S (fun _ ↦ x)
  have hdiff : Tendsto (fun x ↦ affineHeightRatio d S x - diagRatio x) Filter.atTop (𝓝 0) := by
    have hc0 : Tendsto (fun x : ℝ ↦
        (boxCount (fun _ : Fin (2 * d + 2) ↦ x) : ℝ) / (2 * x) ^ (2 * d + 2) - 1)
        Filter.atTop (𝓝 0) := by
      simpa using (tendsto_boxCount_const_div_pow (2 * d + 2)).sub_const 1
    refine squeeze_zero_norm' ?_ (by simpa only [norm_zero] using hc0.norm)
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx1
    have hbox_pos : 0 < (boxCount (fun _ : Fin (2 * d + 2) ↦ x) : ℝ) := by
      rw [boxCount_eq_prod (fun _ ↦ zero_le_one.trans hx1)]
      positivity
    have hrew : affineHeightRatio d S x - diagRatio x =
        diagRatio x *
          ((boxCount (fun _ : Fin (2 * d + 2) ↦ x) : ℝ) / (2 * x) ^ (2 * d + 2) - 1) := by
      dsimp [diagRatio]
      rw [affineHeightRatio_def, affineBoxRatio_def, intBoxCount_const]
      field_simp [hbox_pos.ne']
    rw [hrew, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have hb := affineBoxRatio_mem_Icc d S (fun _ ↦ x)
    rw [show |diagRatio x| = diagRatio x from abs_of_nonneg hb.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hb.2
  exact liminf_and_limsup_eq_of_tendsto_sub_zero
    (Eventually.of_forall fun x ↦ affineBoxRatio_mem_Icc d S (fun _ ↦ x)) hdiff

/-- `lowerAffineBoxDensity` bounds `lowerAffineHeightDensity` below and `upperAffineBoxDensity`
bounds `upperAffineHeightDensity` above. -/
theorem affineBoxDensity_le_affineHeightDensity_bounds (d : ℕ)
    (S : Set (Fin (2 * d + 2) → ℤ)) :
    lowerAffineBoxDensity d S ≤ lowerAffineHeightDensity d S ∧
      lowerAffineHeightDensity d S ≤ upperAffineHeightDensity d S ∧
      upperAffineHeightDensity d S ≤ upperAffineBoxDensity d S := by
  have heq := affineHeightDensity_eq_diag_affineBoxRatio d S
  have hdiag := tendsto_const_vec_boxFilter (2 * d + 2)
  obtain ⟨hbox_le, hbox_ge, _, _⟩ :=
    isBoundedUnder_of_eventually_Icc (f := boxFilter (2 * d + 2))
      (Eventually.of_forall (affineBoxRatio_mem_Icc d S))
  obtain ⟨hd_le, hd_ge, _, _⟩ :=
    isBoundedUnder_of_eventually_Icc (f := Filter.atTop)
      (Eventually.of_forall fun x ↦ affineBoxRatio_mem_Icc d S (fun _ ↦ x))
  obtain ⟨_, _, hmap_coble, hmap_cobge⟩ :=
    isBoundedUnder_of_eventually_Icc
      (f := Filter.map (fun x : ℝ ↦ fun _ : Fin (2 * d + 2) ↦ x) Filter.atTop)
      (Filter.eventually_map.mpr (Eventually.of_forall fun _ ↦ affineBoxRatio_mem_Icc d S _))
  refine ⟨?_, ?_, ?_⟩
  · rw [heq.1, lowerAffineBoxDensity_def]
    exact hdiag.liminf_le_liminf_comp hmap_cobge hbox_ge
  · rw [heq.1, heq.2]
    exact liminf_le_limsup hd_le hd_ge
  · rw [heq.2, upperAffineBoxDensity_def]
    exact hdiag.limsup_comp_le_limsup hmap_coble hbox_le

private lemma weak_bounds_of_bounded {N : ℕ} (hN : 1 < N) (i : Fin N)
    (F : (Fin N → ℝ) → ℝ) (hF : ∀ r, 0 ≤ F r ∧ F r ≤ 1) :
    Filter.liminf F (boxFilter N) ≤
        Filter.liminf (fun rHat ↦ Filter.liminf (fun rn ↦ F (spliceVec i rHat rn)) Filter.atTop)
          (hatBoxFilter N i) ∧
      Filter.liminf (fun rHat ↦ Filter.liminf (fun rn ↦ F (spliceVec i rHat rn)) Filter.atTop)
          (hatBoxFilter N i) ≤
        Filter.limsup (fun rHat ↦ Filter.limsup (fun rn ↦ F (spliceVec i rHat rn)) Filter.atTop)
          (hatBoxFilter N i) ∧
      Filter.limsup (fun rHat ↦ Filter.limsup (fun rn ↦ F (spliceVec i rHat rn)) Filter.atTop)
          (hatBoxFilter N i) ≤
        Filter.limsup F (boxFilter N) := by
  let gInf : ({j : Fin N // j ≠ i} → ℝ) → ℝ :=
    fun rHat ↦ Filter.liminf (fun rn ↦ F (spliceVec i rHat rn)) Filter.atTop
  let gSup : ({j : Fin N // j ≠ i} → ℝ) → ℝ :=
    fun rHat ↦ Filter.limsup (fun rn ↦ F (spliceVec i rHat rn)) Filter.atTop
  have hinner := fun rHat ↦ isBoundedUnder_of_eventually_Icc (f := Filter.atTop)
    (Eventually.of_forall fun rn ↦ hF (spliceVec i rHat rn))
  have hgInf_le_Sup : ∀ rHat, gInf rHat ≤ gSup rHat := fun rHat ↦
    liminf_le_limsup (hinner rHat).1 (hinner rHat).2.1
  have hgInf_bd : ∀ rHat, 0 ≤ gInf rHat ∧ gInf rHat ≤ 1 := fun rHat ↦
    ⟨le_liminf_of_le (hinner rHat).2.2.2 (Eventually.of_forall fun _ ↦ (hF _).1),
      (hgInf_le_Sup rHat).trans
        (limsup_le_of_le (hinner rHat).2.2.1 (Eventually.of_forall fun _ ↦ (hF _).2))⟩
  have hgSup_bd : ∀ rHat, 0 ≤ gSup rHat ∧ gSup rHat ≤ 1 := fun rHat ↦
    ⟨(hgInf_bd rHat).1.trans (hgInf_le_Sup rHat),
      limsup_le_of_le (hinner rHat).2.2.1 (Eventually.of_forall fun _ ↦ (hF _).2)⟩
  obtain ⟨hbox_le, hbox_ge, _, _⟩ :=
    isBoundedUnder_of_eventually_Icc (f := boxFilter N) (Eventually.of_forall hF)
  obtain ⟨hgInf_ube, hgInf_uge, hgInf_coble, hgInf_cobge⟩ :=
    isBoundedUnder_of_eventually_Icc (f := hatBoxFilter N i) (Eventually.of_forall hgInf_bd)
  obtain ⟨hgSup_ube, _, hgSup_coble, _⟩ :=
    isBoundedUnder_of_eventually_Icc (f := hatBoxFilter N i) (Eventually.of_forall hgSup_bd)
  refine ⟨?_, ?_, ?_⟩
  · refine liminf_le_of_le hbox_ge fun c hc ↦ ?_
    obtain ⟨B, hB⟩ := (eventually_boxFilter_iff (by omega)).mp hc
    refine le_liminf_of_le hgInf_cobge ?_
    rw [eventually_hatBoxFilter_iff hN i]
    refine ⟨B, fun rHat hrHat ↦ le_liminf_of_le (hinner rHat).2.2.2 ?_⟩
    filter_upwards [Filter.eventually_ge_atTop B] with rn hrn
    refine hB _ fun j ↦ ?_
    by_cases hj : j = i
    · subst hj; simpa using hrn
    · simpa [hj] using hrHat ⟨j, hj⟩
  · exact (liminf_le_limsup hgInf_ube hgInf_uge).trans
      (limsup_le_limsup (Eventually.of_forall hgInf_le_Sup) hgInf_coble hgSup_ube)
  · refine le_limsup_of_le hbox_le fun c hc ↦ ?_
    obtain ⟨B, hB⟩ := (eventually_boxFilter_iff (by omega)).mp hc
    refine limsup_le_of_le hgSup_coble ?_
    rw [eventually_hatBoxFilter_iff hN i]
    refine ⟨B, fun rHat hrHat ↦ limsup_le_of_le (hinner rHat).2.2.1 ?_⟩
    filter_upwards [Filter.eventually_ge_atTop B] with rn hrn
    refine hB _ fun j ↦ ?_
    by_cases hj : j = i
    · subst hj; simpa using hrn
    · simpa [hj] using hrHat ⟨j, hj⟩

/-- `lowerBoxDensity` bounds `lowerWeakBoxDensity` below and `upperBoxDensity` bounds
`upperWeakBoxDensity` above (`v5_Submitted.tex:462-467`). -/
theorem boxDensity_le_weakBoxDensity_bounds (d : ℕ) (i : Fin (2 * d + 2))
    (𝒮 : Set (ProjCoeffSpace d)) :
    lowerBoxDensity d 𝒮 ≤ lowerWeakBoxDensity d i 𝒮 ∧
      lowerWeakBoxDensity d i 𝒮 ≤ upperWeakBoxDensity d i 𝒮 ∧
      upperWeakBoxDensity d i 𝒮 ≤ upperBoxDensity d 𝒮 :=
  weak_bounds_of_bounded (by omega) i (projBoxRatio d 𝒮) (projBoxRatio_mem_Icc d 𝒮)

/-- `lowerAffineBoxDensity` bounds `lowerAffineWeakBoxDensity` below and `upperAffineBoxDensity`
bounds `upperAffineWeakBoxDensity` above (`v5_Submitted.tex:462-467, 967-968`). -/
theorem affineBoxDensity_le_affineWeakBoxDensity_bounds (d : ℕ) (i : Fin (2 * d + 2))
    (S : Set (Fin (2 * d + 2) → ℤ)) :
    lowerAffineBoxDensity d S ≤ lowerAffineWeakBoxDensity d i S ∧
      lowerAffineWeakBoxDensity d i S ≤ upperAffineWeakBoxDensity d i S ∧
      upperAffineWeakBoxDensity d i S ≤ upperAffineBoxDensity d S :=
  weak_bounds_of_bounded (by omega) i (affineBoxRatio d S) (affineBoxRatio_mem_Icc d S)

/-- Existence of projective box density `μ(𝒮) = v` implies existence of height density
`𝔡(𝒮) = v` (`v5_Submitted.tex:462-467`). -/
theorem HasBoxDensity.hasHeightDensity {d : ℕ} {𝒮 : Set (ProjCoeffSpace d)} {v : ℝ}
    (h : HasBoxDensity d 𝒮 v) : HasHeightDensity d 𝒮 v := by
  have hb := boxDensity_le_heightDensity_bounds d 𝒮
  have hbox := (tendsto_iff_liminf_eq_and_limsup_eq
    (Eventually.of_forall (projBoxRatio_mem_Icc d 𝒮))).mp h
  rw [hasHeightDensity_def, tendsto_iff_liminf_eq_and_limsup_eq
    (Eventually.of_forall fun x ↦ by
      rw [projHeightRatio_eq_projBoxRatio_const]; exact projBoxRatio_mem_Icc d 𝒮 _)]
  rw [← lowerBoxDensity_def, ← upperBoxDensity_def] at hbox
  rw [← lowerHeightDensity_def, ← upperHeightDensity_def]
  exact ⟨by linarith, by linarith⟩

/-- Existence of projective box density `μ(𝒮) = v` implies existence of `i`-th weak box density
`μ_i(𝒮) = v` (`v5_Submitted.tex:462-467`). -/
theorem HasBoxDensity.hasWeakBoxDensity {d : ℕ} (i : Fin (2 * d + 2))
    {𝒮 : Set (ProjCoeffSpace d)} {v : ℝ} (h : HasBoxDensity d 𝒮 v) :
    HasWeakBoxDensity d i 𝒮 v := by
  have hb := boxDensity_le_weakBoxDensity_bounds d i 𝒮
  have hbox := (tendsto_iff_liminf_eq_and_limsup_eq
    (Eventually.of_forall (projBoxRatio_mem_Icc d 𝒮))).mp h
  rw [← lowerBoxDensity_def, ← upperBoxDensity_def] at hbox
  exact ⟨by linarith, by linarith⟩

/-- Existence of affine box density `μ*(S) = v` implies existence of affine height density
`𝔡*(S) = v` (`v5_Submitted.tex:462-467`). -/
theorem HasAffineBoxDensity.hasAffineHeightDensity {d : ℕ} {S : Set (Fin (2 * d + 2) → ℤ)}
    {v : ℝ} (h : HasAffineBoxDensity d S v) : HasAffineHeightDensity d S v := by
  have hb := affineBoxDensity_le_affineHeightDensity_bounds d S
  have hbox := (tendsto_iff_liminf_eq_and_limsup_eq
    (Eventually.of_forall (affineBoxRatio_mem_Icc d S))).mp h
  have hbd : ∀ᶠ x in Filter.atTop,
      0 ≤ affineHeightRatio d S x ∧ affineHeightRatio d S x ≤ (3 / 2 : ℝ) ^ (2 * d + 2) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact affineHeightRatio_mem_Icc_of_one_le d S hx
  rw [hasAffineHeightDensity_def, tendsto_iff_liminf_eq_and_limsup_eq hbd]
  rw [← lowerAffineBoxDensity_def, ← upperAffineBoxDensity_def] at hbox
  rw [← lowerAffineHeightDensity_def, ← upperAffineHeightDensity_def]
  exact ⟨by linarith, by linarith⟩

/-- Existence of affine box density `μ*(S) = v` implies existence of affine `i`-th weak box density
`μ_i*(S) = v` (`v5_Submitted.tex:462-467`). -/
theorem HasAffineBoxDensity.hasAffineWeakBoxDensity {d : ℕ} (i : Fin (2 * d + 2))
    {S : Set (Fin (2 * d + 2) → ℤ)} {v : ℝ} (h : HasAffineBoxDensity d S v) :
    HasAffineWeakBoxDensity d i S v := by
  have hb := affineBoxDensity_le_affineWeakBoxDensity_bounds d i S
  have hbox := (tendsto_iff_liminf_eq_and_limsup_eq
    (Eventually.of_forall (affineBoxRatio_mem_Icc d S))).mp h
  rw [← lowerAffineBoxDensity_def, ← upperAffineBoxDensity_def] at hbox
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2408_15648
