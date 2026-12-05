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
# General Properties of Maximal Orthogonal Exponential Sets on the Cube

Necessary coordinate-shift and slab-intersection properties of maximal orthogonal exponential
systems for the closed centered unit cube $Q = [-\frac{1}{2}, \frac{1}{2}]^d$, infiniteness in
positive dimension $d \ge 1$ (with $d = 0$ boundary sharpness), and Zorn-lemma embedding of
orthogonal exponential sets into maximal orthogonal exponential sets.

## Main declarations

* `MeasureTheory.IsMaximalOrthogonalExpSet.nonempty`
* `MeasureTheory.exists_coord_eq_add_int_of_isMaximalOrthogonalExpSet`
* `MeasureTheory.infinite_of_isMaximalOrthogonalExpSet`,
  `MeasureTheory.not_isMaximalOrthogonalExpSet_of_finite`,
  `MeasureTheory.exists_finite_isMaximalOrthogonalExpSet_zero`
* `MeasureTheory.axisAlignedSlab`, `MeasureTheory.axisAlignedSlab_def`,
  `MeasureTheory.mem_axisAlignedSlab_iff`,
  `MeasureTheory.nonempty_inter_axisAlignedSlab_of_isMaximalOrthogonalExpSet`
* `MeasureTheory.IsOrthogonalExpSet.exists_subset_isMaximal`,
  `MeasureTheory.exists_subset_isMaximalOrthogonalExpSet_of_isOrthogonalExpSet`

## Source correspondence

* `main.tex` (`arXiv:2410.12387v1`): §6 (`\label{thm:coordinate}`,
  `\label{cor:infinite}`, `\label{eq:axisslab}`, `\label{cor:slab}`, and Zorn's lemma embedding
  on line 915).
-/

@[expose] public section
noncomputable section

open MeasureTheory

namespace Papers.arxiv_2410_12387

namespace MeasureTheory

/-- Every maximal orthogonal exponential set is nonempty. -/
theorem IsMaximalOrthogonalExpSet.nonempty {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsMaximalOrthogonalExpSet Ω Λ) :
    Λ.Nonempty := by
  rw [isMaximalOrthogonalExpSet_iff] at hΛ
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  refine hΛ.2 0 (Set.notMem_empty 0) ?_
  rw [isOrthogonalExpSet_iff]
  refine ⟨hΛ.1.measurableSet, hΛ.1.volume_pos, hΛ.1.volume_lt_top, ?_⟩
  intro _ l₁ hl₁ l₂ hl₂ hne_l
  simp only [Set.mem_insert_iff, Set.mem_empty_iff_false, or_false] at hl₁ hl₂
  exact absurd (hl₁.trans hl₂.symm) hne_l

/-- If `Λ` is a maximal orthogonal exponential set for `closedCenteredCube d`, then for every
`lam ∈ Λ`, coordinate `j : Fin d`, and integer `n : ℤ`, there exists `mu ∈ Λ` whose `j`-th
coordinate equals `lam j + n`. -/
theorem exists_coord_eq_add_int_of_isMaximalOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : lam ∈ Λ) (j : Fin d) (n : ℤ) :
    ∃ mu ∈ Λ, mu j = lam j + (n : ℝ) := by
  obtain ⟨horth, hmax⟩ := isMaximalOrthogonalExpSet_closedCenteredCube_iff.mp hΛ
  have horth_diff := isOrthogonalExpSet_closedCenteredCube_iff.mp horth
  by_contra hnot
  push Not at hnot
  have hn : n ≠ 0 := by
    intro hn0
    have hlam_ne := hnot lam hlam
    rw [hn0, Int.cast_zero, add_zero] at hlam_ne
    exact hlam_ne rfl
  let ξ : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 (fun i : Fin d ↦ if i = j then lam i + (n : ℝ) else lam i)
  have hξ_j : ξ j = lam j + (n : ℝ) := by simp [ξ]
  have hξ_ne : ∀ i : Fin d, i ≠ j → ξ i = lam i := fun i hij ↦ by simp [ξ, hij]
  have hξ_not : ξ ∉ Λ := fun hξ_mem ↦ hnot ξ hξ_mem hξ_j
  refine hmax ξ hξ_not fun l hl ↦ ?_
  rw [mem_cubeZeroSet_iff]
  by_cases hl_eq : l = lam
  · subst hl_eq
    refine ⟨j, n, hn, ?_⟩
    rw [PiLp.sub_apply, hξ_j, add_sub_cancel_left]
  · obtain ⟨k, m, hm0, hmk⟩ := (mem_cubeZeroSet_iff).mp (horth_diff l hl lam hlam hl_eq)
    rw [PiLp.sub_apply] at hmk
    by_cases hkj : k = j
    · subst hkj
      have hnm : n - m ≠ 0 := by
        intro hzero
        have hm_eq : m = n := (sub_eq_zero.mp hzero).symm
        apply hnot l hl
        rw [← hm_eq, ← hmk]
        ring
      refine ⟨k, n - m, hnm, ?_⟩
      rw [PiLp.sub_apply, hξ_j]
      push_cast
      linarith
    · refine ⟨k, -m, neg_ne_zero.mpr hm0, ?_⟩
      rw [PiLp.sub_apply, hξ_ne k hkj]
      push_cast
      linarith

/-- In positive dimension $d \ge 1$, every maximal orthogonal exponential set for
`closedCenteredCube d` is infinite. -/
theorem infinite_of_isMaximalOrthogonalExpSet {d : ℕ} [NeZero d]
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ) : Λ.Infinite := by
  obtain ⟨lam, hlam⟩ := hΛ.nonempty
  let π : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ x 0
  have hsub : Set.range (fun n : ℤ ↦ lam 0 + (n : ℝ)) ⊆ π '' Λ := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨mu, hmuΛ, hmu0⟩ :=
      exists_coord_eq_add_int_of_isMaximalOrthogonalExpSet hΛ hlam 0 n
    exact ⟨mu, hmuΛ, hmu0⟩
  have hinj : Function.Injective (fun n : ℤ ↦ lam 0 + (n : ℝ)) := fun n₁ n₂ h ↦ by
    exact Int.cast_injective (add_left_cancel h)
  exact ((Set.infinite_range_of_injective hinj).mono hsub).of_image π

/-- In positive dimension $d \ge 1$, no finite subset of $\mathbb{R}^d$ can be a maximal
orthogonal exponential set for `closedCenteredCube d`. -/
theorem not_isMaximalOrthogonalExpSet_of_finite {d : ℕ} [NeZero d]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hfin : Λ.Finite) :
    ¬ IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ :=
  fun hΛ ↦ (infinite_of_isMaximalOrthogonalExpSet hΛ) hfin

/-- In dimension $d = 0$, the finite singleton $\{0\}$ is a maximal orthogonal exponential set for
`closedCenteredCube 0`, showing that `[NeZero d]` in `infinite_of_isMaximalOrthogonalExpSet` is
sharp. -/
theorem exists_finite_isMaximalOrthogonalExpSet_zero :
    ∃ Λ : Set (EuclideanSpace ℝ (Fin 0)),
      Λ.Finite ∧ IsMaximalOrthogonalExpSet (closedCenteredCube 0) Λ := by
  refine ⟨{0}, Set.finite_singleton 0, ?_⟩
  rw [isMaximalOrthogonalExpSet_closedCenteredCube_iff, isOrthogonalExpSet_closedCenteredCube_iff]
  refine ⟨fun l₁ hl₁ l₂ hl₂ hne ↦ ?_, fun s hs _ ↦ ?_⟩
  · simp only [Set.mem_singleton_iff] at hl₁ hl₂
    exact absurd (hl₁.trans hl₂.symm) hne
  · have hs0 : s = 0 := by ext i; exact Fin.elim0 i
    exact hs (Set.mem_singleton_iff.mpr hs0)

/-- The axis-aligned slab of width one $\{x \in \mathbb{R}^d : a \le x_j \le a + 1\}$. -/
def axisAlignedSlab (d : ℕ) (j : Fin d) (a : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | x j ∈ Set.Icc a (a + 1)}

lemma axisAlignedSlab_def (d : ℕ) (j : Fin d) (a : ℝ) :
    axisAlignedSlab d j a = {x : EuclideanSpace ℝ (Fin d) | x j ∈ Set.Icc a (a + 1)} := rfl

@[simp, grind =] lemma mem_axisAlignedSlab_iff {d : ℕ} {j : Fin d} {a : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ axisAlignedSlab d j a ↔ x j ∈ Set.Icc a (a + 1) := Iff.rfl

/-- Every maximal orthogonal exponential set for `closedCenteredCube d` intersects every
axis-aligned slab of width one. -/
theorem nonempty_inter_axisAlignedSlab_of_isMaximalOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsMaximalOrthogonalExpSet (closedCenteredCube d) Λ)
    (j : Fin d) (a : ℝ) : (Λ ∩ axisAlignedSlab d j a).Nonempty := by
  obtain ⟨lam, hlam⟩ := hΛ.nonempty
  let n : ℤ := ⌈a - lam j⌉
  obtain ⟨mu, hmuΛ, hmuj⟩ :=
    exists_coord_eq_add_int_of_isMaximalOrthogonalExpSet hΛ hlam j n
  refine ⟨mu, hmuΛ, mem_axisAlignedSlab_iff.mpr ?_⟩
  have hlo : a - lam j ≤ (n : ℝ) := Int.le_ceil (a - lam j)
  have hhi : (n : ℝ) < a - lam j + 1 := Int.ceil_lt_add_one (a - lam j)
  exact ⟨by linarith, by linarith⟩

/-- Every orthogonal exponential set on a measurable set `Ω ⊆ ℝ^d` of finite positive measure can
be embedded into a maximal orthogonal exponential set for `Ω`. -/
theorem IsOrthogonalExpSet.exists_subset_isMaximal {d : ℕ}
    {Ω Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsOrthogonalExpSet Ω Λ) :
    ∃ Γ : Set (EuclideanSpace ℝ (Fin d)), Λ ⊆ Γ ∧ IsMaximalOrthogonalExpSet Ω Γ := by
  let S : Set (Set (EuclideanSpace ℝ (Fin d))) := {Γ | IsOrthogonalExpSet Ω Γ}
  have hz : ∃ Γ, Λ ⊆ Γ ∧ Maximal (· ∈ S) Γ := by
    refine zorn_subset_nonempty S (fun c hcS hchain ⟨Γ₀, hΓ₀c⟩ ↦ ?_) Λ hΛ
    refine ⟨⋃₀ c, ?_, fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    have hΓ₀ : IsOrthogonalExpSet Ω Γ₀ := hcS hΓ₀c
    change IsOrthogonalExpSet Ω (⋃₀ c)
    rw [isOrthogonalExpSet_iff]
    refine ⟨hΓ₀.measurableSet, hΓ₀.volume_pos, hΓ₀.volume_lt_top, ?_⟩
    rintro hΩ l₁ ⟨Γ₁, hΓ₁c, hl₁⟩ l₂ ⟨Γ₂, hΓ₂c, hl₂⟩ hne
    rcases hchain.total hΓ₁c hΓ₂c with hsub | hsub
    · exact (isOrthogonalExpSet_iff.mp (hcS hΓ₂c)).2.2.2 hΩ l₁ (hsub hl₁) l₂ hl₂ hne
    · exact (isOrthogonalExpSet_iff.mp (hcS hΓ₁c)).2.2.2 hΩ l₁ hl₁ l₂ (hsub hl₂) hne
  obtain ⟨Γ, hΛΓ, hmax⟩ := hz
  refine ⟨Γ, hΛΓ, isMaximalOrthogonalExpSet_iff_forall_subset.mpr ⟨hmax.prop, ?_⟩⟩
  intro Γ' hΓ' hsub
  exact Set.Subset.antisymm (hmax.le_of_ge hΓ' hsub) hsub

/-- Every orthogonal exponential set for `closedCenteredCube d` can be embedded into a maximal
orthogonal exponential set for `closedCenteredCube d`. -/
theorem exists_subset_isMaximalOrthogonalExpSet_of_isOrthogonalExpSet {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsOrthogonalExpSet (closedCenteredCube d) Λ) :
    ∃ Γ : Set (EuclideanSpace ℝ (Fin d)),
      Λ ⊆ Γ ∧ IsMaximalOrthogonalExpSet (closedCenteredCube d) Γ :=
  hΛ.exists_subset_isMaximal

end MeasureTheory

end Papers.arxiv_2410_12387
