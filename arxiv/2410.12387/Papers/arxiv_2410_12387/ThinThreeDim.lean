module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihail N. Kolountzakis, Nir Lev, Máté
   Matolcsi, "Maximality and completeness of orthogonal exponentials on the cube",
   arXiv:2410.12387v1, https://arxiv.org/abs/2410.12387v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12387.CubeOrthogonality

/-!
# A Thin Maximal Incomplete Orthogonal Set in Three Dimensions

Formalization of Section 4 (`\label{sec:thin}`) of Kolountzakis, Lev, and Matolcsi,
*Maximality and completeness of orthogonal exponentials on the cube* (`arXiv:2410.12387`):
construction of a maximal orthogonal exponential set $\Lambda(\alpha, \beta, \gamma) \subset
\mathbb{R}^3$ for $Q = [-\frac{1}{2}, \frac{1}{2}]^3$ that is contained in a finite union of
affine planes (hence has uniform density $0$ and is incomplete), together with the open finite-line
maximality problem (`\label{prob:lines}`).

## Main declarations

* `MeasureTheory.thinLambda`, `MeasureTheory.thinLambda_def`, `MeasureTheory.mem_thinLambda_iff`:
  the set $\Lambda(\alpha, \beta, \gamma) \subset \mathbb{R}^3$.
* `MeasureTheory.isOrthogonalExpSet_thinLambda`: orthogonality of $\Lambda(\alpha, \beta, \gamma)$
  for `closedCenteredCube 3`.
* `MeasureTheory.thinLambda_subset_origin_union_three_planes`,
  `MeasureTheory.isCoveredByFiniteAffineSubspacesOfDim_two_thinLambda`: covering of
  $\Lambda(\alpha, \beta, \gamma)$ by four affine planes in $\mathbb{R}^3$.
* `MeasureTheory.hasUniformDensity_zero_thinLambda`,
  `MeasureTheory.not_isSpectrumExpSet_thinLambda`: uniform density $0$ and non-spectrality of
  $\Lambda(\alpha, \beta, \gamma)$.
* `MeasureTheory.isMaximalOrthogonalExpSet_thinLambda`: maximality of
  $\Lambda(\alpha, \beta, \gamma)$ when $\alpha, \beta, \gamma \notin \mathbb{Z}$.
* `MeasureTheory.exists_isMaximalOrthogonalExpSet_subset_planes_not_isSpectrumExpSet_finThree`:
  existence of a maximal incomplete orthogonal exponential set for $Q \subset \mathbb{R}^3$
  covered by finitely many planes (`\label{thm:thin}`).
* `MeasureTheory.CubeMaximalOrthogonalFiniteLinesProblem`,
  `MeasureTheory.cubeMaximalOrthogonalFiniteLinesProblem_def`,
  `MeasureTheory.cubeMaximalOrthogonalFiniteLinesProblem_iff`: open problem asking whether a
  maximal orthogonal exponential set for $Q \subset \mathbb{R}^3$ can be covered by finitely many
  lines (`\label{prob:lines}`).

## Source correspondence

* `main.tex` (`arXiv:2410.12387v1`), §4 (`\label{sec:thin}`,
  lines 525–628): `\eqref{eq:thinpoints}`, `\label{thm:thin}`, and `\label{prob:lines}`.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace Papers.arxiv_2410_12387

namespace MeasureTheory

/-! ### 1. Definition and orthogonality of `thinLambda` -/

/-- The thin orthogonal exponential set $\Lambda(\alpha, \beta, \gamma) \subset \mathbb{R}^3$
consisting of $(0, 0, 0)$ together with $(n, \beta - k, \gamma)$, $(\alpha, n, \gamma - k)$, and
$(\alpha - k, \beta, n)$ for nonzero integers $n, k$. -/
def thinLambda (α β γ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x = 0 ∨
    (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![(n : ℝ), β - k, γ]) ∨
    (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![α, (n : ℝ), γ - k]) ∨
    (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![α - k, β, (n : ℝ)])}

lemma thinLambda_def (α β γ : ℝ) :
    thinLambda α β γ =
      {x : EuclideanSpace ℝ (Fin 3) | x = 0 ∨
        (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![(n : ℝ), β - k, γ]) ∨
        (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![α, (n : ℝ), γ - k]) ∨
        (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![α - k, β, (n : ℝ)])} := rfl

@[simp, grind =] lemma mem_thinLambda_iff {α β γ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ thinLambda α β γ ↔
      x = 0 ∨
        (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![(n : ℝ), β - k, γ]) ∨
        (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![α, (n : ℝ), γ - k]) ∨
        (∃ n k : ℤ, n ≠ 0 ∧ k ≠ 0 ∧ x = WithLp.toLp 2 ![α - k, β, (n : ℝ)]) := Iff.rfl

private lemma sub_mem_cubeZeroSet_of_coord_eq_int (j : Fin 3)
    {x y : EuclideanSpace ℝ (Fin 3)} {m : ℤ} (hm : m ≠ 0) (hxy : x j - y j = (m : ℝ)) :
    x - y ∈ cubeZeroSet 3 :=
  mem_cubeZeroSet_iff.mpr ⟨j, m, hm, by rw [PiLp.sub_apply, hxy]⟩

/-- For all $\alpha, \beta, \gamma \in \mathbb{R}$, $\Lambda(\alpha, \beta, \gamma)$ is an
orthogonal exponential set for `closedCenteredCube 3`. -/
theorem isOrthogonalExpSet_thinLambda (α β γ : ℝ) :
    IsOrthogonalExpSet (closedCenteredCube 3) (thinLambda α β γ) := by
  rw [isOrthogonalExpSet_closedCenteredCube_iff]
  intro l₁ hl₁ l₂ hl₂ hne
  rw [mem_thinLambda_iff] at hl₁ hl₂
  rcases hl₁ with rfl | ⟨n₁, k₁, hn₁, hk₁, h1⟩ | ⟨n₁, k₁, hn₁, hk₁, h1⟩ | ⟨n₁, k₁, hn₁, hk₁, h1⟩ <;>
    rcases hl₂ with rfl | ⟨n₂, k₂, hn₂, hk₂, h2⟩ | ⟨n₂, k₂, hn₂, hk₂, h2⟩ | ⟨n₂, k₂, hn₂, hk₂, h2⟩
  · exact absurd rfl hne
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 0 (neg_ne_zero.mpr hn₂) (by rw [h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 1 (neg_ne_zero.mpr hn₂) (by rw [h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 2 (neg_ne_zero.mpr hn₂) (by rw [h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 0 hn₁ (by rw [h1]; simp)
  · by_cases hn : n₁ = n₂
    · have hk : k₁ ≠ k₂ := fun hk' ↦ hne (by rw [h1, h2, hn, hk'])
      exact sub_mem_cubeZeroSet_of_coord_eq_int 1 (sub_ne_zero.mpr (Ne.symm hk))
        (by rw [h1, h2]; simp)
    · exact sub_mem_cubeZeroSet_of_coord_eq_int 0 (sub_ne_zero.mpr hn)
        (by rw [h1, h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 2 hk₂ (by rw [h1, h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 1 (neg_ne_zero.mpr hk₁)
      (by rw [h1, h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 1 hn₁ (by rw [h1]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 2 (neg_ne_zero.mpr hk₁)
      (by rw [h1, h2]; simp)
  · by_cases hn : n₁ = n₂
    · have hk : k₁ ≠ k₂ := fun hk' ↦ hne (by rw [h1, h2, hn, hk'])
      exact sub_mem_cubeZeroSet_of_coord_eq_int 2 (sub_ne_zero.mpr (Ne.symm hk))
        (by rw [h1, h2]; simp)
    · exact sub_mem_cubeZeroSet_of_coord_eq_int 1 (sub_ne_zero.mpr hn)
        (by rw [h1, h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 0 hk₂ (by rw [h1, h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 2 hn₁ (by rw [h1]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 1 hk₂ (by rw [h1, h2]; simp)
  · exact sub_mem_cubeZeroSet_of_coord_eq_int 0 (neg_ne_zero.mpr hk₁)
      (by rw [h1, h2]; simp)
  · by_cases hk : k₁ = k₂
    · have hn : n₁ ≠ n₂ := fun hn' ↦ hne (by rw [h1, h2, hk, hn'])
      exact sub_mem_cubeZeroSet_of_coord_eq_int 2 (sub_ne_zero.mpr hn)
        (by rw [h1, h2]; simp)
    · exact sub_mem_cubeZeroSet_of_coord_eq_int 0 (sub_ne_zero.mpr (Ne.symm hk))
        (by rw [h1, h2]; simp)

/-! ### 2. Plane cover, uniform density zero, and non-spectrality -/

/-- $\Lambda(\alpha, \beta, \gamma)$ is contained in $\{0\}$ union the three planes $x_2 = \gamma$,
$x_0 = \alpha$, and $x_1 = \beta$. -/
theorem thinLambda_subset_origin_union_three_planes (α β γ : ℝ) :
    thinLambda α β γ ⊆
      {(0 : EuclideanSpace ℝ (Fin 3))} ∪ {x | x 2 = γ} ∪ {x | x 0 = α} ∪ {x | x 1 = β} := by
  intro x hx
  rw [mem_thinLambda_iff] at hx
  rcases hx with rfl | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  · exact Or.inl (Or.inl (Or.inl rfl))
  · exact Or.inl (Or.inl (Or.inr rfl))
  · exact Or.inl (Or.inr rfl)
  · exact Or.inr rfl

private def coordProj (j : Fin 3) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordPlane (j : Fin 3) (c : ℝ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
  AffineSubspace.mk' (EuclideanSpace.single j c) (LinearMap.ker (coordProj j))

private lemma mem_coordPlane_iff {j : Fin 3} {c : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ coordPlane j c ↔ x j = c := by
  rw [coordPlane, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker]
  change (x - EuclideanSpace.single j c) j = 0 ↔ x j = c
  rw [PiLp.sub_apply, sub_eq_zero]
  simp [EuclideanSpace.single]

private lemma finrank_coordPlane_direction_le (j : Fin 3) (c : ℝ) :
    Module.finrank ℝ (coordPlane j c).direction ≤ 2 := by
  rw [coordPlane, AffineSubspace.direction_mk']
  have hrange : LinearMap.range (coordProj j) = ⊤ :=
    eq_top_iff.mpr fun r _ ↦ ⟨EuclideanSpace.single j r, by
      change (EuclideanSpace.single j r) j = r
      simp [EuclideanSpace.single]⟩
  have hrank := LinearMap.finrank_range_add_finrank_ker (coordProj j)
  rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrank
  omega

/-- $\Lambda(\alpha, \beta, \gamma)$ is covered by four affine planes in $\mathbb{R}^3$. -/
theorem isCoveredByFiniteAffineSubspacesOfDim_two_thinLambda (α β γ : ℝ) :
    IsCoveredByFiniteAffineSubspacesOfDim 3 2 (thinLambda α β γ) := by
  rw [isCoveredByFiniteAffineSubspacesOfDim_iff]
  let S : Fin 4 → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    ![coordPlane 0 0, coordPlane 2 γ, coordPlane 0 α, coordPlane 1 β]
  refine ⟨Fin 4, inferInstance, S, fun i ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i <;>
      exact ⟨AffineSubspace.mk'_nonempty _ _, finrank_coordPlane_direction_le _ _⟩
  · have hx' := thinLambda_subset_origin_union_three_planes α β γ hx
    rcases hx' with ((h0 | h2) | h0a) | h1
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change x ∈ coordPlane 0 0
      rw [mem_coordPlane_iff, Set.mem_singleton_iff.mp h0, PiLp.zero_apply]
    · refine Set.mem_iUnion.mpr ⟨1, ?_⟩
      change x ∈ coordPlane 2 γ
      exact mem_coordPlane_iff.mpr h2
    · refine Set.mem_iUnion.mpr ⟨2, ?_⟩
      change x ∈ coordPlane 0 α
      exact mem_coordPlane_iff.mpr h0a
    · refine Set.mem_iUnion.mpr ⟨3, ?_⟩
      change x ∈ coordPlane 1 β
      exact mem_coordPlane_iff.mpr h1

/-- $\Lambda(\alpha, \beta, \gamma)$ has uniform density $0$ in $\mathbb{R}^3$. -/
theorem hasUniformDensity_zero_thinLambda (α β γ : ℝ) :
    HasUniformDensity (thinLambda α β γ) 0 :=
  hasUniformDensity_zero_of_isCoveredByFiniteAffineSubspacesOfDim
    (by norm_num : 2 < 3) (isOrthogonalExpSet_thinLambda α β γ)
    (isCoveredByFiniteAffineSubspacesOfDim_two_thinLambda α β γ)

/-- $\Lambda(\alpha, \beta, \gamma)$ is not a spectrum of `closedCenteredCube 3`. -/
theorem not_isSpectrumExpSet_thinLambda (α β γ : ℝ) :
    ¬ IsSpectrumExpSet (closedCenteredCube 3) (thinLambda α β γ) :=
  not_isSpectrumExpSet_of_isCoveredByFiniteAffineSubspacesOfDim (by norm_num : 2 < 3)
    (isCoveredByFiniteAffineSubspacesOfDim_two_thinLambda α β γ)

/-! ### 3. Maximality of `thinLambda` and Theorem `thm:thin` -/

private lemma eq_zero_of_forall_ne_zero_sub_int {x : ℝ}
    (hx : ∀ k : ℤ, k ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ x - (k : ℝ) = (m : ℝ)) : x = 0 := by
  obtain ⟨m, _, hm⟩ := hx 1 one_ne_zero
  let d : ℤ := m + 1
  have hxd : x = (d : ℝ) := by dsimp only [d]; push_cast at hm ⊢; linarith
  by_cases hd : d = 0
  · rw [hxd, hd, Int.cast_zero]
  · obtain ⟨m', hm', hm'_eq⟩ := hx d hd
    have hm0 : m' = 0 := by exact_mod_cast (by linarith : (m' : ℝ) = 0)
    exact (hm' hm0).elim

private lemma eq_zero_of_forall_ne_zero_add_int {x : ℝ}
    (hx : ∀ k : ℤ, k ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ x + (k : ℝ) = (m : ℝ)) : x = 0 :=
  eq_zero_of_forall_ne_zero_sub_int fun k hk ↦ by
    obtain ⟨m, hm, hmk⟩ := hx (-k) (neg_ne_zero.mpr hk)
    exact ⟨m, hm, by push_cast at hmk; linarith⟩

private def rotL (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 1, x 2, x 0]

private def rotR (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 2, x 0, x 1]

private lemma rotL_rotR (x : EuclideanSpace ℝ (Fin 3)) : rotL (rotR x) = x := by
  ext i; fin_cases i <;> rfl

private lemma rotL_sub (x y : EuclideanSpace ℝ (Fin 3)) : rotL (x - y) = rotL x - rotL y := by
  ext i; fin_cases i <;> simp [rotL]

private lemma rotL_mem_cubeZeroSet {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ cubeZeroSet 3) :
    rotL x ∈ cubeZeroSet 3 := by
  obtain ⟨j, m, hm, hjm⟩ := mem_cubeZeroSet_iff.mp hx
  fin_cases j
  · exact mem_cubeZeroSet_iff.mpr ⟨2, m, hm, hjm⟩
  · exact mem_cubeZeroSet_iff.mpr ⟨0, m, hm, hjm⟩
  · exact mem_cubeZeroSet_iff.mpr ⟨1, m, hm, hjm⟩

private lemma rotR_mem_thinLambda {α β γ : ℝ} {l : EuclideanSpace ℝ (Fin 3)}
    (hl : l ∈ thinLambda β γ α) : rotR l ∈ thinLambda α β γ := by
  rw [mem_thinLambda_iff] at hl ⊢
  rcases hl with rfl | ⟨n, k, hn, hk, rfl⟩ | ⟨n, k, hn, hk, rfl⟩ | ⟨n, k, hn, hk, rfl⟩
  · exact Or.inl (by ext i; fin_cases i <;> simp [rotR])
  · exact Or.inr (Or.inr (Or.inl ⟨n, k, hn, hk, by ext i; fin_cases i <;> rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨n, k, hn, hk, by ext i; fin_cases i <;> rfl⟩))
  · exact Or.inr (Or.inl ⟨n, k, hn, hk, by ext i; fin_cases i <;> rfl⟩)

private lemma forall_sub_mem_cubeZeroSet_rotL {α β γ : ℝ} {s : EuclideanSpace ℝ (Fin 3)}
    (hs : ∀ l ∈ thinLambda α β γ, s - l ∈ cubeZeroSet 3) :
    ∀ l ∈ thinLambda β γ α, rotL s - l ∈ cubeZeroSet 3 := fun l hl ↦ by
  rw [← rotL_rotR l, ← rotL_sub]
  exact rotL_mem_cubeZeroSet (hs (rotR l) (rotR_mem_thinLambda hl))

private lemma absurd_of_forall_sub_mem_cubeZeroSet_coord0 {α β γ : ℝ}
    (hα : ∀ k : ℤ, α ≠ k) (hβ : ∀ k : ℤ, β ≠ k) (hγ : ∀ k : ℤ, γ ≠ k)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : ∀ l ∈ thinLambda α β γ, s - l ∈ cubeZeroSet 3)
    {j : ℤ} (hj : j ≠ 0) (hs0 : s 0 = (j : ℝ)) : False := by
  have hstep1 : ∀ k : ℤ, k ≠ 0 →
      (∃ m : ℤ, m ≠ 0 ∧ (s 1 - β) + (k : ℝ) = (m : ℝ)) ∨
        (∃ m : ℤ, m ≠ 0 ∧ s 2 - γ = (m : ℝ)) := fun k hk ↦ by
    have hm := mem_cubeZeroSet_iff.mp
      (hs _ (mem_thinLambda_iff.mpr (Or.inr (Or.inl ⟨j, k, hj, hk, rfl⟩))))
    obtain ⟨i, m, hm0, him⟩ := hm
    rw [PiLp.sub_apply] at him
    fin_cases i
    · have : (m : ℝ) = 0 := by simp [hs0] at him; exact him.symm
      exact absurd (Int.cast_eq_zero.mp this) hm0
    · left; refine ⟨m, hm0, ?_⟩; simp at him; linarith
    · right; refine ⟨m, hm0, ?_⟩; simp at him; linarith
  by_cases hw : ∃ l : ℤ, l ≠ 0 ∧ s 2 - γ = (l : ℝ)
  · obtain ⟨l', hl', hwl'⟩ := hw
    let l : ℤ := -l'
    have hl : l ≠ 0 := neg_ne_zero.mpr hl'
    have hs2 : s 2 = γ - l := by dsimp only [l]; push_cast; linarith
    have hs1_int : ∀ n : ℤ, n ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ s 1 - (n : ℝ) = (m : ℝ) := fun n hn ↦ by
      have hm := mem_cubeZeroSet_iff.mp
        (hs _ (mem_thinLambda_iff.mpr (Or.inr (Or.inr (Or.inl ⟨n, l, hn, hl, rfl⟩)))))
      obtain ⟨i, m, hm0, him⟩ := hm
      rw [PiLp.sub_apply] at him
      fin_cases i
      · simp [hs0] at him
        exact absurd (by push_cast; linarith : α = ((j - m : ℤ) : ℝ)) (hα (j - m))
      · exact ⟨m, hm0, him⟩
      · simp [hs2] at him
        exact absurd (Int.cast_eq_zero.mp him.symm) hm0
    have hs1 : s 1 = 0 := eq_zero_of_forall_ne_zero_sub_int hs1_int
    have hm := mem_cubeZeroSet_iff.mp (hs _ (mem_thinLambda_iff.mpr
      (Or.inr (Or.inr (Or.inr ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩)))))
    obtain ⟨i, m, _, him⟩ := hm
    rw [PiLp.sub_apply] at him
    fin_cases i
    · simp [hs0] at him
      exact absurd (by push_cast; linarith : α = ((j + 1 - m : ℤ) : ℝ)) (hα (j + 1 - m))
    · simp [hs1] at him
      exact absurd (by push_cast; linarith : β = ((-m : ℤ) : ℝ)) (hβ (-m))
    · simp [hs2] at him
      exact absurd (by push_cast; linarith : γ = ((m + l + 1 : ℤ) : ℝ)) (hγ (m + l + 1))
  · have hs1 : s 1 = β := by
      have h1_int : ∀ k : ℤ, k ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ (s 1 - β) + (k : ℝ) = (m : ℝ) :=
        fun k hk ↦ (hstep1 k hk).resolve_right hw
      linarith [eq_zero_of_forall_ne_zero_add_int h1_int]
    have hs2_int : ∀ k : ℤ, k ≠ 0 → ∃ m : ℤ, m ≠ 0 ∧ (s 2 - γ) + (k : ℝ) = (m : ℝ) :=
      fun k hk ↦ by
        have hm := mem_cubeZeroSet_iff.mp (hs _ (mem_thinLambda_iff.mpr
          (Or.inr (Or.inr (Or.inl ⟨1, k, one_ne_zero, hk, rfl⟩)))))
        obtain ⟨i, m, hm0, him⟩ := hm
        rw [PiLp.sub_apply] at him
        fin_cases i
        · simp [hs0] at him
          exact absurd (by push_cast; linarith : α = ((j - m : ℤ) : ℝ)) (hα (j - m))
        · simp [hs1] at him
          exact absurd (by push_cast; linarith : β = ((m + 1 : ℤ) : ℝ)) (hβ (m + 1))
        · refine ⟨m, hm0, ?_⟩; simp at him; linarith
    have hs2 : s 2 = γ := by linarith [eq_zero_of_forall_ne_zero_add_int hs2_int]
    have hm := mem_cubeZeroSet_iff.mp (hs _ (mem_thinLambda_iff.mpr
      (Or.inr (Or.inr (Or.inr ⟨1, 1, one_ne_zero, one_ne_zero, rfl⟩)))))
    obtain ⟨i, m, hm0, him⟩ := hm
    rw [PiLp.sub_apply] at him
    fin_cases i
    · simp [hs0] at him
      exact absurd (by push_cast; linarith : α = ((j + 1 - m : ℤ) : ℝ)) (hα (j + 1 - m))
    · simp [hs1] at him
      exact absurd (Int.cast_eq_zero.mp him.symm) hm0
    · simp [hs2] at him
      exact absurd (by push_cast; linarith : γ = ((m + 1 : ℤ) : ℝ)) (hγ (m + 1))

/-- When $\alpha, \beta, \gamma \notin \mathbb{Z}$, $\Lambda(\alpha, \beta, \gamma)$ is a maximal
orthogonal exponential set for `closedCenteredCube 3`. -/
theorem isMaximalOrthogonalExpSet_thinLambda {α β γ : ℝ}
    (hα : ∀ k : ℤ, α ≠ k) (hβ : ∀ k : ℤ, β ≠ k) (hγ : ∀ k : ℤ, γ ≠ k) :
    IsMaximalOrthogonalExpSet (closedCenteredCube 3) (thinLambda α β γ) := by
  rw [isMaximalOrthogonalExpSet_closedCenteredCube_iff]
  refine ⟨isOrthogonalExpSet_thinLambda α β γ, fun s _ hs ↦ ?_⟩
  have hs_zero : s ∈ cubeZeroSet 3 := by
    simpa [sub_zero] using hs 0 (mem_thinLambda_iff.mpr (Or.inl rfl))
  obtain ⟨i, j, hj, hsi⟩ := mem_cubeZeroSet_iff.mp hs_zero
  fin_cases i
  · exact absurd_of_forall_sub_mem_cubeZeroSet_coord0 hα hβ hγ hs hj hsi
  · exact absurd_of_forall_sub_mem_cubeZeroSet_coord0 hβ hγ hα
      (forall_sub_mem_cubeZeroSet_rotL hs) hj hsi
  · exact absurd_of_forall_sub_mem_cubeZeroSet_coord0 hγ hα hβ
      (forall_sub_mem_cubeZeroSet_rotL (forall_sub_mem_cubeZeroSet_rotL hs)) hj hsi

/-- There exists a maximal orthogonal exponential set $\Lambda \subset \mathbb{R}^3$ for
`closedCenteredCube 3` that is covered by finitely many affine planes and is not a spectrum. -/
theorem exists_isMaximalOrthogonalExpSet_subset_planes_not_isSpectrumExpSet_finThree :
    ∃ Λ : Set (EuclideanSpace ℝ (Fin 3)),
      IsMaximalOrthogonalExpSet (closedCenteredCube 3) Λ ∧
        IsCoveredByFiniteAffineSubspacesOfDim 3 2 Λ ∧
          ¬ IsSpectrumExpSet (closedCenteredCube 3) Λ := by
  have hhalf : ∀ k : ℤ, (1 / 2 : ℝ) ≠ (k : ℝ) := fun k hk ↦ by
    have h2k : (1 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (1 : ℝ) = 2 * (k : ℝ))
    omega
  exact ⟨thinLambda (1 / 2) (1 / 2) (1 / 2),
    isMaximalOrthogonalExpSet_thinLambda hhalf hhalf hhalf,
    isCoveredByFiniteAffineSubspacesOfDim_two_thinLambda (1 / 2) (1 / 2) (1 / 2),
    not_isSpectrumExpSet_thinLambda (1 / 2) (1 / 2) (1 / 2)⟩

/-! ### 4. The finite-line maximality problem (`\label{prob:lines}`) -/

/-- Proposition asserting the existence of a maximal orthogonal exponential set in $\mathbb{R}^3$
for `closedCenteredCube 3` covered by finitely many affine lines. -/
def CubeMaximalOrthogonalFiniteLinesProblem : Prop :=
  ∃ Λ : Set (EuclideanSpace ℝ (Fin 3)),
    IsMaximalOrthogonalExpSet (closedCenteredCube 3) Λ ∧
      IsCoveredByFiniteAffineSubspacesOfDim 3 1 Λ

lemma cubeMaximalOrthogonalFiniteLinesProblem_def :
    CubeMaximalOrthogonalFiniteLinesProblem =
      (∃ Λ : Set (EuclideanSpace ℝ (Fin 3)),
        IsMaximalOrthogonalExpSet (closedCenteredCube 3) Λ ∧
          IsCoveredByFiniteAffineSubspacesOfDim 3 1 Λ) := rfl

@[grind =] lemma cubeMaximalOrthogonalFiniteLinesProblem_iff :
    CubeMaximalOrthogonalFiniteLinesProblem ↔
      ∃ Λ : Set (EuclideanSpace ℝ (Fin 3)),
        IsMaximalOrthogonalExpSet (closedCenteredCube 3) Λ ∧
          IsCoveredByFiniteAffineSubspacesOfDim 3 1 Λ := Iff.rfl

end MeasureTheory

end Papers.arxiv_2410_12387
