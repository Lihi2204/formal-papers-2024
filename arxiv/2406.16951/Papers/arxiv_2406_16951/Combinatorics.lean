module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venkat Murali, Sithembele Nkonkobe,
   "Extended Equivalence of Fuzzy Sets", arXiv:2406.16951 (v1),
   https://arxiv.org/abs/2406.16951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import «Papers».arxiv_2406_16951.Defs

/-!
# Equivalence Hierarchy, Kernel Partitions, and Tight Alpha-Cuts

Formalization of Sections 1, 2, 3 (Cases I–III), and 5 (fuzzy subgroups) of Venkat Murali and
Sithembele Nkonkobe, *Extended Equivalence of Fuzzy Sets* (`arXiv:2406.16951v1`):

1. **Equivalence hierarchy and $k = 0$ specialization** (Section 1, lines 81–116, 140; Section 5,
   lines 466–471): `preferentialEquiv_makambaEquiv`, `makambaEquiv_volfEquiv`,
   `extendedEquiv_zero_iff_preferentialEquiv`, and `extendedEquiv_fuzzySubgroup_equivalence`.
2. **Kernel, core, and support properties** (Section 2, lines 125–127):
   `fuzzyKernel_mem_nonempty`, `fuzzyKernel_pairwiseDisjoint`, `fuzzyKernel_sUnion_eq_univ`,
   `fuzzyCore_subset_fuzzySupport`, `fuzzyCore_eq_empty_iff`, and `fuzzySupport_eq_univ_iff`.
3. **Tight-$\alpha$-cut decomposition** (Section 3, lines 142–152): general cut-block union
   theorem `alphaCut_eq_biUnion_kernelBlock`, `alphaCut_eq_empty_of_gt_top_pin`, and Cases I, II,
   and III (`tightAlphaCut_caseI`, `tightAlphaCut_caseII`, `tightAlphaCut_caseIII`).
-/

public section

namespace Papers.arxiv_2406_16951

open unitInterval

section HierarchyAndSubgroups

/-- Murali's preferential equality (`definition:1`) is stronger than Makamba's equivalence
(`definition:1*`). -/
theorem preferentialEquiv_makambaEquiv {X : Type*} {μ ν : FuzzySet.LFuzzySet unitInterval X}
    (h : preferentialEquiv μ ν) : makambaEquiv μ ν := by
  refine ⟨fun x y ↦ ?_, h.2.2⟩
  rw [gt_iff_lt, gt_iff_lt, ← not_le, ← not_le, not_iff_not]
  exact h.2.1 y x

/-- Makamba's equivalence (`definition:1*`) is stronger than Volf's equivalence
(`definition:1a`). -/
theorem makambaEquiv_volfEquiv {X : Type*} {μ ν : FuzzySet.LFuzzySet unitInterval X}
    (h : makambaEquiv μ ν) : volfEquiv μ ν :=
  h.1

/-- For `k = 0` spikes (`a : SpikeConfig 0`), extended equivalence (`definition:*` /
`definition:2`) coincides with Murali's preferential equality (`definition:1`). -/
theorem extendedEquiv_zero_iff_preferentialEquiv {X : Type*} (a : SpikeConfig 0)
    (μ ν : FuzzySet.LFuzzySet unitInterval X) :
    extendedEquiv a μ ν ↔ preferentialEquiv μ ν := by
  have ha0 : a.point 0 = 0 := a.zero_eq
  have ha1 : a.point 1 = 1 := a.last_eq
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h1' : ∀ x : X, μ x = 1 ↔ ν x = 1 := fun x ↦ by simpa [ha1] using h1 x
    have h3' : ∀ x : X, μ x = 0 ↔ ν x = 0 := fun x ↦ by simpa [ha0] using h3 x
    have hstep : ∀ {α β : FuzzySet.LFuzzySet unitInterval X},
        (∀ x : X, α x = 1 ↔ β x = 1) →
        (∀ x y : X, (1 > α x ∧ α x ≥ α y ∧ α y > 0) →
          (1 > β x ∧ β x ≥ β y ∧ β y > 0)) →
        (∀ x : X, α x = 0 ↔ β x = 0) →
        ∀ x y : X, α x ≥ α y → β x ≥ β y := by
      intro α β g1 g2 g3 x y hxy
      by_cases hy0 : α y = 0
      · rw [(g3 y).mp hy0]; exact unitInterval.nonneg'
      · by_cases hx1 : α x = 1
        · rw [(g1 x).mp hx1]; exact unitInterval.le_one'
        · exact (g2 x y ⟨lt_of_le_of_ne unitInterval.le_one' hx1, hxy,
            lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hy0)⟩).2.1
    refine ⟨h1', fun x y ↦ ⟨fun hxy ↦ hstep h1' (fun u v huv ↦ ?_) h3' x y hxy,
      fun hxy ↦ hstep (fun u ↦ (h1' u).symm) (fun u v huv ↦ ?_) (fun u ↦ (h3' u).symm) x y hxy⟩,
      h3'⟩
    · have h0 := (h2 0 u v).mp (by
        rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, ha0, ha1]; exact huv)
      rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, ha0, ha1] at h0; exact h0
    · have h0 := (h2 0 u v).mpr (by
        rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, ha0, ha1]; exact huv)
      rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, ha0, ha1] at h0; exact h0
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun x ↦ ?_, fun i x y ↦ ?_, fun x ↦ ?_⟩
    · have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
      rw [hlast, ha1]; exact h1 x
    · have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.2)
      subst hi0
      rw [Fin.succ_zero_eq_one, Fin.castSucc_zero, ha0, ha1]
      have hlt1 : ∀ (α β : FuzzySet.LFuzzySet unitInterval X) (z : X),
          (α z = 1 ↔ β z = 1) → ((1 : unitInterval) > α z ↔ (1 : unitInterval) > β z) := by
        intro α β z hz
        simp only [gt_iff_lt, lt_iff_le_and_ne, unitInterval.le_one', true_and, ne_eq]
        exact not_congr hz
      have hgt0 : ∀ (α β : FuzzySet.LFuzzySet unitInterval X) (z : X),
          (α z = 0 ↔ β z = 0) → (α z > (0 : unitInterval) ↔ β z > (0 : unitInterval)) := by
        intro α β z hz
        simp only [gt_iff_lt, lt_iff_le_and_ne, unitInterval.nonneg', true_and, ne_eq]
        exact not_congr ⟨fun h ↦ hz.mp h.symm |>.symm, fun h ↦ hz.mpr h.symm |>.symm⟩
      exact and_congr (hlt1 μ ν x (h1 x)) (and_congr (h2 x y) (hgt0 μ ν y (h3 y)))
    · rw [ha0]; exact h3 x

/-- Extended equivalence `extendedEquiv a` defines an `Equivalence` on spike-avoiding fuzzy
subgroups `{μ : FuzzySubgroup G // ∀ x : G, a.SpikeAvoid (μ x)}` (Sections 1 and 5). -/
theorem extendedEquiv_fuzzySubgroup_equivalence {G : Type*} [Group G] {k : ℕ}
    (a : SpikeConfig k) :
    Equivalence
      (fun μ ν : {μ : FuzzySubgroup G // ∀ x : G, a.SpikeAvoid (μ x)} ↦
        extendedEquiv a ⟨μ.1.memGrade⟩ ⟨ν.1.memGrade⟩) where
  refl μ := (extendedSetoid a G).refl ⟨⟨μ.1.memGrade⟩, μ.2⟩
  symm {μ ν} h :=
    (extendedSetoid a G).symm (a := ⟨⟨μ.1.memGrade⟩, μ.2⟩) (b := ⟨⟨ν.1.memGrade⟩, ν.2⟩) h
  trans {μ ν ξ} h₁ h₂ :=
    (extendedSetoid a G).trans (a := ⟨⟨μ.1.memGrade⟩, μ.2⟩)
      (b := ⟨⟨ν.1.memGrade⟩, ν.2⟩) (c := ⟨⟨ξ.1.memGrade⟩, ξ.2⟩) h₁ h₂

end HierarchyAndSubgroups

section KernelCoreSupport

variable {X : Type*}

/-- Every block in `fuzzyKernel μ` is nonempty (`Section 2`). -/
theorem fuzzyKernel_mem_nonempty {μ : FuzzySet.LFuzzySet unitInterval X} {S : Set X}
    (hS : S ∈ fuzzyKernel μ) : S.Nonempty := by
  rcases hS with ⟨α, ⟨x, rfl⟩, rfl⟩
  exact ⟨x, rfl⟩

/-- Distinct blocks of `fuzzyKernel μ` are pairwise disjoint (`Section 2`). -/
theorem fuzzyKernel_pairwiseDisjoint (μ : FuzzySet.LFuzzySet unitInterval X) :
    (fuzzyKernel μ).PairwiseDisjoint id := by
  rintro S ⟨α, -, rfl⟩ T ⟨β, -, rfl⟩ hne
  rw [Function.onFun, Set.disjoint_left]
  intro x hxS hxT
  exact hne (congrArg (fuzzyKernelBlock μ) (hxS.symm.trans hxT))

/-- The blocks of `fuzzyKernel μ` cover `Set.univ` (`Section 2`). -/
theorem fuzzyKernel_sUnion_eq_univ (μ : FuzzySet.LFuzzySet unitInterval X) :
    ⋃₀ fuzzyKernel μ = Set.univ := by
  ext x
  simp only [Set.mem_sUnion, mem_fuzzyKernel_iff, mem_fuzzyImage_iff, Set.mem_univ, iff_true]
  exact ⟨fuzzyKernelBlock μ (μ x), ⟨μ x, ⟨x, rfl⟩, rfl⟩, rfl⟩

/-- The core of a fuzzy subset is contained in its support (`Section 2`). -/
theorem fuzzyCore_subset_fuzzySupport (μ : FuzzySet.LFuzzySet unitInterval X) :
    fuzzyCore μ ⊆ fuzzySupport μ := by
  intro x hx
  rw [mem_fuzzyCore_iff] at hx
  rw [mem_fuzzySupport_iff, hx]
  exact zero_lt_one

/-- The core of `μ` is empty if and only if `μ x < 1` for all `x : X` (`Section 2`). -/
theorem fuzzyCore_eq_empty_iff (μ : FuzzySet.LFuzzySet unitInterval X) :
    fuzzyCore μ = ∅ ↔ ∀ x : X, μ x < 1 := by
  rw [Set.eq_empty_iff_forall_notMem]
  simp [lt_iff_le_and_ne, unitInterval.le_one']

/-- The support of `μ` equals `Set.univ` if and only if `0 < μ x` for all `x : X`
(`Section 2`). -/
theorem fuzzySupport_eq_univ_iff (μ : FuzzySet.LFuzzySet unitInterval X) :
    fuzzySupport μ = Set.univ ↔ ∀ x : X, (0 : unitInterval) < μ x := by
  rw [Set.eq_univ_iff_forall]
  simp

/-- Kernel supremum representation
`\mu = \bigvee \{\alpha \chi_{X_\alpha} : \alpha \in \mathrm{Im}(\mu)\}` (`Section 2`, line 126). -/
theorem fuzzySet_eq_iSup_kernelBlock (μ : FuzzySet.LFuzzySet unitInterval X) :
    μ = ⨆ α ∈ fuzzyImage μ, FuzzySet.LFuzzySet.levelSet α (fuzzyKernelBlock μ α) := by
  refine le_antisymm (fun x ↦ ?_) (iSup₂_le fun α _ x ↦ ?_)
  · have hle : FuzzySet.LFuzzySet.levelSet (μ x) (fuzzyKernelBlock μ (μ x)) ≤
        ⨆ α ∈ fuzzyImage μ, FuzzySet.LFuzzySet.levelSet α (fuzzyKernelBlock μ α) :=
      le_iSup₂_of_le (μ x) (Set.mem_range_self x) le_rfl
    have hx := hle x
    rwa [FuzzySet.LFuzzySet.levelSet_apply_of_mem _ rfl] at hx
  · by_cases hx : x ∈ fuzzyKernelBlock μ α
    · rw [FuzzySet.LFuzzySet.levelSet_apply_of_mem _ hx, hx]
    · rw [FuzzySet.LFuzzySet.levelSet_apply_of_notMem _ hx]
      exact bot_le

end KernelCoreSupport

section TightAlphaCutDecomposition

variable {X : Type*}

/-- General $\alpha$-cut decomposition in terms of sorted distinct image pins
`α : Fin r → unitInterval` (`StrictAnti α`, `Set.range α = fuzzyImage μ`): whenever
`α (t + 1) < c ≤ α t`, `alphaCut μ c` is the union of the first `t + 1` kernel blocks
`fuzzyKernelBlock μ (α j)` (`j ≤ t`). -/
theorem alphaCut_eq_biUnion_kernelBlock {μ : FuzzySet.LFuzzySet unitInterval X} {r : ℕ}
    {α : Fin r → unitInterval} (hanti : StrictAnti α) (himg : Set.range α = fuzzyImage μ)
    (t : Fin r) {c : unitInterval}
    (hlow : ∀ h : t.1 + 1 < r, α ⟨t.1 + 1, h⟩ < c) (hhigh : c ≤ α t) :
    alphaCut μ c = ⋃ (j : Fin r) (_ : j ≤ t), fuzzyKernelBlock μ (α j) := by
  ext x
  simp only [mem_alphaCut_iff, Set.mem_iUnion, mem_fuzzyKernelBlock_iff]
  obtain ⟨j, hj⟩ : μ x ∈ Set.range α := by rw [himg]; exact ⟨x, rfl⟩
  rw [← hj]
  refine ⟨fun hcj ↦ ⟨j, ?_, rfl⟩, fun ⟨j', hj't, hj'⟩ ↦ ?_⟩
  · by_contra hjt
    have hlt : t < j := lt_of_not_ge hjt
    have hsucc : t.1 + 1 < r := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hlt) j.2
    have hα_le : α j ≤ α ⟨t.1 + 1, hsucc⟩ :=
      hanti.antitone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hlt))
    exact not_lt_of_ge (hcj.trans hα_le) (hlow hsucc)
  · rw [hj']; exact hhigh.trans (hanti.antitone hj't)

/-- When `c` exceeds the largest pin `α 0`, `alphaCut μ c` is empty. -/
theorem alphaCut_eq_empty_of_gt_top_pin {μ : FuzzySet.LFuzzySet unitInterval X} {r : ℕ}
    {α : Fin r → unitInterval} (hanti : StrictAnti α) (himg : Set.range α = fuzzyImage μ)
    (hr : 0 < r) {c : unitInterval} (hc : α ⟨0, hr⟩ < c) :
    alphaCut μ c = ∅ := by
  ext x
  simp only [mem_alphaCut_iff, Set.mem_empty_iff_false, iff_false, not_le]
  obtain ⟨j, hj⟩ : μ x ∈ Set.range α := by rw [himg]; exact ⟨x, rfl⟩
  rw [← hj]
  exact lt_of_le_of_lt (hanti.antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))) hc

/-- **Section 3, Case I** (`1 = α 0 > α 1 > ⋯ > α (r - 1) > a_k`, `r ≥ 1`):
characterization of the top tight $\alpha$-cut `{x | 1 ≥ μ x > a_k}` and decomposition of
`alphaCut μ c` into kernel blocks `fuzzyKernelBlock μ (α j)`. -/
theorem tightAlphaCut_caseI {k r : ℕ} (a : SpikeConfig k)
    {μ : FuzzySet.LFuzzySet unitInterval X} {α : Fin r → unitInterval}
    (hr : 1 ≤ r) (hanti : StrictAnti α) (himg : Set.range α = fuzzyImage μ)
    (htop : α ⟨0, hr⟩ = 1)
    (hbot : a.point (Fin.last k).castSucc < α ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) :
    ({x : X | (1 : unitInterval) ≥ μ x ∧ μ x > a.point (Fin.last k).castSucc} = Set.univ) ∧
    (∀ (hr2 : 2 ≤ r) {c : unitInterval}, α ⟨1, hr2⟩ < c → c ≤ 1 →
      alphaCut μ c = fuzzyKernelBlock μ (α ⟨0, hr⟩)) ∧
    (∀ (t : Fin r) (ht : t.1 + 1 < r) {c : unitInterval},
      α ⟨t.1 + 1, ht⟩ < c → c ≤ α t →
      alphaCut μ c = ⋃ (j : Fin r) (_ : j ≤ t), fuzzyKernelBlock μ (α j)) ∧
    (∀ {c : unitInterval},
      a.point (Fin.last k).castSucc < c → c ≤ α ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ →
      alphaCut μ c =
        ⋃ (j : Fin r) (_ : j ≤ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩), fuzzyKernelBlock μ (α j)) := by
  have hmem : ∀ x : X, a.point (Fin.last k).castSucc < μ x ∧ μ x ≤ 1 := by
    intro x
    obtain ⟨j, hj⟩ : μ x ∈ Set.range α := by rw [himg]; exact ⟨x, rfl⟩
    rw [← hj]
    exact ⟨lt_of_lt_of_le hbot (hanti.antitone (Fin.le_iff_val_le_val.mpr
      (Nat.le_sub_one_of_lt j.2))),
      htop ▸ hanti.antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp [(hmem x).1, (hmem x).2]
  · intro hr2 c hlow hhigh
    rw [alphaCut_eq_biUnion_kernelBlock hanti himg ⟨0, hr⟩ (fun _ ↦ hlow) (htop.symm ▸ hhigh)]
    ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj0, hx⟩ ↦ by
        have hj_eq : j = ⟨0, hr⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
        rwa [hj_eq] at hx,
      fun hx ↦ ⟨⟨0, hr⟩, le_rfl, hx⟩⟩
  · intro t ht c hlow hhigh
    exact alphaCut_eq_biUnion_kernelBlock hanti himg t (fun _ ↦ hlow) hhigh
  · intro c _ hhigh
    refine alphaCut_eq_biUnion_kernelBlock hanti himg ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
      (fun h ↦ ?_) hhigh
    dsimp only at h; omega

/-- **Section 3, Case II** (`a_{i+1} > α 0 > α 1 > ⋯ > α (r - 1) > a_i`, `r ≥ 1`):
`tightAlphaCut μ (a.point i.castSucc) (a.point i.succ) = Set.univ` and decomposition of
`alphaCut μ c` into kernel blocks `fuzzyKernelBlock μ (α j)`. -/
theorem tightAlphaCut_caseII {k r : ℕ} (a : SpikeConfig k) (i : Fin (k + 1))
    {μ : FuzzySet.LFuzzySet unitInterval X} {α : Fin r → unitInterval}
    (hr : 1 ≤ r) (hanti : StrictAnti α) (himg : Set.range α = fuzzyImage μ)
    (htop : α ⟨0, hr⟩ < a.point i.succ)
    (hbot : a.point i.castSucc < α ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩) :
    tightAlphaCut μ (a.point i.castSucc) (a.point i.succ) = Set.univ ∧
    (∀ (hr2 : 2 ≤ r) {c : unitInterval}, α ⟨1, hr2⟩ < c → c ≤ α ⟨0, hr⟩ →
      alphaCut μ c = fuzzyKernelBlock μ (α ⟨0, hr⟩)) ∧
    (∀ (t : Fin r) (ht : t.1 + 1 < r) {c : unitInterval},
      α ⟨t.1 + 1, ht⟩ < c → c ≤ α t →
      alphaCut μ c = ⋃ (j : Fin r) (_ : j ≤ t), fuzzyKernelBlock μ (α j)) ∧
    (∀ {c : unitInterval},
      a.point i.castSucc < c → c ≤ α ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩ →
      alphaCut μ c =
        ⋃ (j : Fin r) (_ : j ≤ ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩), fuzzyKernelBlock μ (α j)) := by
  have hmem : ∀ x : X, a.point i.castSucc < μ x ∧ μ x < a.point i.succ := by
    intro x
    obtain ⟨j, hj⟩ : μ x ∈ Set.range α := by rw [himg]; exact ⟨x, rfl⟩
    rw [← hj]
    exact ⟨lt_of_lt_of_le hbot (hanti.antitone (Fin.le_iff_val_le_val.mpr
      (Nat.le_sub_one_of_lt j.2))),
      lt_of_le_of_lt (hanti.antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))) htop⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext x; simp [(hmem x).1, (hmem x).2]
  · intro hr2 c hlow hhigh
    rw [alphaCut_eq_biUnion_kernelBlock hanti himg ⟨0, hr⟩ (fun _ ↦ hlow) hhigh]
    ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj0, hx⟩ ↦ by
        have hj_eq : j = ⟨0, hr⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
        rwa [hj_eq] at hx,
      fun hx ↦ ⟨⟨0, hr⟩, le_rfl, hx⟩⟩
  · intro t ht c hlow hhigh
    exact alphaCut_eq_biUnion_kernelBlock hanti himg t (fun _ ↦ hlow) hhigh
  · intro c _ hhigh
    refine alphaCut_eq_biUnion_kernelBlock hanti himg ⟨r - 1, Nat.sub_lt hr zero_lt_one⟩
      (fun h ↦ ?_) hhigh
    dsimp only at h; omega

/-- **Section 3, Case III** (`a_1 > α 0 > α 1 > ⋯ > α (r - 1) = 0`, `r ≥ 2`):
characterization of `{x | a_1 > μ x ≥ 0}` and decomposition of `alphaCut μ c` into kernel
blocks `fuzzyKernelBlock μ (α j)`. -/
theorem tightAlphaCut_caseIII {k r : ℕ} (a : SpikeConfig k)
    {μ : FuzzySet.LFuzzySet unitInterval X} {α : Fin r → unitInterval}
    (hr : 2 ≤ r) (hanti : StrictAnti α) (himg : Set.range α = fuzzyImage μ)
    (htop : α ⟨0, by omega⟩ < a.point 1) :
    ({x : X | a.point 1 > μ x ∧ μ x ≥ 0} = Set.univ) ∧
    (∀ {c : unitInterval}, α ⟨1, hr⟩ < c → c ≤ α ⟨0, by omega⟩ →
      alphaCut μ c = fuzzyKernelBlock μ (α ⟨0, by omega⟩)) ∧
    (∀ (t : Fin r) (ht : t.1 + 1 < r) {c : unitInterval},
      α ⟨t.1 + 1, ht⟩ < c → c ≤ α t →
      alphaCut μ c = ⋃ (j : Fin r) (_ : j ≤ t), fuzzyKernelBlock μ (α j)) := by
  have hmem : ∀ x : X, μ x < a.point 1 ∧ (0 : unitInterval) ≤ μ x := by
    intro x
    obtain ⟨j, hj⟩ : μ x ∈ Set.range α := by rw [himg]; exact ⟨x, rfl⟩
    rw [← hj]
    exact ⟨lt_of_le_of_lt (hanti.antitone (Fin.le_iff_val_le_val.mpr (Nat.zero_le _))) htop,
      unitInterval.nonneg'⟩
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp [(hmem x).1]
  · intro c hlow hhigh
    rw [alphaCut_eq_biUnion_kernelBlock hanti himg ⟨0, by omega⟩ (fun _ ↦ hlow) hhigh]
    ext x; simp only [Set.mem_iUnion]
    exact ⟨fun ⟨j, hj0, hx⟩ ↦ by
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext (Nat.eq_zero_of_le_zero hj0)
        rwa [hj_eq] at hx,
      fun hx ↦ ⟨⟨0, by omega⟩, le_rfl, hx⟩⟩
  · intro t ht c hlow hhigh
    exact alphaCut_eq_biUnion_kernelBlock hanti himg t (fun _ ↦ hlow) hhigh

end TightAlphaCutDecomposition

end Papers.arxiv_2406_16951
