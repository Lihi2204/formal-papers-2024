module

/- Source paper attribution (adapted work):
Krishna Menon, "Sum of squares of hook lengths and contents", arXiv:2403.05072,
https://arxiv.org/abs/2403.05072 (published in Australasian Journal of Combinatorics,
Volume 92(1) (2025), pp. 70-79). Original paper copyright (c) 2024 Krishna Menon,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original author or licensor is implied. See
Papers/arxiv_2403_05072/README.md. -/

public import Papers.arxiv_2403_05072.Defs

/-!
# Other Powers of Hook Lengths and Contents (`arXiv:2403.05072`, Section 4)

This module formalizes Section 4 ("Other powers") of Krishna Menon, *Sum of squares of hook
lengths and contents* (`arXiv:2403.05072`, `main.tex`), proving both
the higher-power inequality and hook-shape rigidity for `k ≥ 3` (via the `k`-label configuration
embeddings $\phi_1^k$, $\phi_2^k$, $\phi_3^k$) and the linear (`k = 1`) reverse inequality and
hook-shape rigidity (`\label{1power}`, via the embedding $\psi^1$).

## Main declarations

- **Partition of `H^k(μ)`**: `YoungDiagram.hookConfigs₁`, `YoungDiagram.hookConfigs₂`,
  `YoungDiagram.hookConfigs₃`, coordinate characterizations `YoungDiagram.mem_hookConfigs₁`,
  `YoungDiagram.mem_hookConfigs₁_iff_same_row_col`, `YoungDiagram.mem_hookConfigs₂`,
  `YoungDiagram.mem_hookConfigs₃`, pairwise disjointness, and union decompositions
  `YoungDiagram.hookConfigs_union_eq`, `YoungDiagram.card_hookConfigs_eq`.
- **Higher-power embeddings (`k ≥ 2` / `k ≥ 3`)**: `YoungDiagram.phi1Configs`,
  `YoungDiagram.phi2ConfigsFun`, `YoungDiagram.phi2Configs`, `YoungDiagram.phi3ConfigsEquiv`,
  `YoungDiagram.hookConfigsEmbedding`, `YoungDiagram.sum_hookLength_pow_le`,
  `YoungDiagram.sum_hookLength_pow_eq_iff_isHookDiagram`,
  `Nat.Partition.sum_hookLength_pow_le`, `Nat.Partition.sum_hookLength_pow_eq_iff`,
  `Nat.Partition.sum_hookLength_pow_eq_iff_cells_eq_hook_zero`.
- **Linear (`k = 1`) embedding**: `YoungDiagram.psi1Embedding`,
  `YoungDiagram.mem_range_psi1Embedding`, `YoungDiagram.surjective_psi1Embedding_iff_isHookDiagram`,
  `YoungDiagram.le_sum_hookLength`, `YoungDiagram.sum_hookLength_eq_iff_isHookDiagram`,
  `Nat.Partition.le_sum_hookLength`, `Nat.Partition.sum_hookLength_eq_iff`,
  `Nat.Partition.sum_hookLength_eq_iff_cells_eq_hook_zero`.
- **Concrete strictness and equality witnesses**: `Nat.Partition.example5542_sum_hookLength_pow_lt`,
  `Nat.Partition.example5542_lt_sum_hookLength`,
  `Nat.Partition.singletonSecondRow_two_sum_hookLength_pow_eq`,
  `Nat.Partition.singletonSecondRow_two_sum_hookLength_eq`.

## Source correspondence

All references are to `main.tex`, Section 4 (lines 484–564):
- Higher-power proposition (`k ≥ 3`, lines 488–543): `YoungDiagram.hookConfigs₁`,
  `YoungDiagram.hookConfigs₂`, `YoungDiagram.hookConfigs₃`, `YoungDiagram.phi1Configs`,
  `YoungDiagram.phi2Configs`, `YoungDiagram.phi3ConfigsEquiv`, `YoungDiagram.hookConfigsEmbedding`,
  `YoungDiagram.sum_hookLength_pow_le`, `YoungDiagram.sum_hookLength_pow_eq_iff_isHookDiagram`,
  `Nat.Partition.sum_hookLength_pow_le`, `Nat.Partition.sum_hookLength_pow_eq_iff`,
  `Nat.Partition.sum_hookLength_pow_eq_iff_cells_eq_hook_zero`.
- Lower-power proposition (`\label{1power}`, `k = 1`, lines 547–564): `YoungDiagram.psi1Embedding`,
  `YoungDiagram.mem_range_psi1Embedding`, `YoungDiagram.surjective_psi1Embedding_iff_isHookDiagram`,
  `YoungDiagram.le_sum_hookLength`, `YoungDiagram.sum_hookLength_eq_iff_isHookDiagram`,
  `Nat.Partition.le_sum_hookLength`, `Nat.Partition.sum_hookLength_eq_iff`,
  `Nat.Partition.sum_hookLength_eq_iff_cells_eq_hook_zero`.

## Formalization Notes

None. Note that `Nat.Partition.sum_hookLength_pow_le`, `Nat.Partition.sum_hookLength_pow_eq_iff`,
`Nat.Partition.le_sum_hookLength`, and `Nat.Partition.sum_hookLength_eq_iff` hold for all
`n : ℕ` (including `n = 0`) when the hook condition is stated via `Nat.Partition.IsHookDiagram`,
while the hook-equality characterization `(ofPartition lam).cells = (ofPartition lam).hook (0, 0)`
carries `1 ≤ n`.
-/

@[expose] public section

namespace YoungDiagram

private theorem nat_inf'_eq {k : ℕ} (hne : (Finset.univ : Finset (Fin k)).Nonempty)
    (f : Fin k → ℕ) (a : ℕ) (hle : ∀ i, a ≤ f i) (hex : ∃ i, f i = a) :
    Finset.univ.inf' hne f = a := by
  obtain ⟨i, hi⟩ := hex
  exact le_antisymm ((Finset.inf'_le f (Finset.mem_univ i)).trans_eq hi)
    (Finset.le_inf' hne _ fun j _ ↦ hle j)

private theorem nat_sup'_eq {k : ℕ} (hne : (Finset.univ : Finset (Fin k)).Nonempty)
    (f : Fin k → ℕ) (a : ℕ) (hle : ∀ i, f i ≤ a) (hex : ∃ i, f i = a) :
    Finset.univ.sup' hne f = a := by
  obtain ⟨i, hi⟩ := hex
  exact le_antisymm (Finset.sup'_le hne _ fun j _ ↦ hle j)
    (hi.symm.trans_le (Finset.le_sup' f (Finset.mem_univ i)))

/-! ### Partition of `H^k(μ)` into `H₁^k(μ)`, `H₂^k(μ)`, `H₃^k(μ)` -/

/-- The subset `H₁^k(μ) ⊆ H^k(μ)` of configurations having both an arm label and a leg label, or
having at least one label on the starred cell. -/
def hookConfigs₁ (μ : YoungDiagram) (k : ℕ) : Finset ((ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
  (μ.hookConfigs k).filter fun p ↦
    ((∃ i, p.2 i ∈ μ.arm p.1) ∧ (∃ j, p.2 j ∈ μ.leg p.1)) ∨ (∃ i, p.2 i = p.1)

/-- Explicit filter formula for `YoungDiagram.hookConfigs₁`. -/
theorem hookConfigs₁_def (μ : YoungDiagram) (k : ℕ) :
    μ.hookConfigs₁ k =
      (μ.hookConfigs k).filter fun p ↦
        ((∃ i, p.2 i ∈ μ.arm p.1) ∧ (∃ j, p.2 j ∈ μ.leg p.1)) ∨ (∃ i, p.2 i = p.1) := rfl

/-- Membership characterization for `YoungDiagram.hookConfigs₁`. -/
@[simp, grind =]
theorem mem_hookConfigs₁ {μ : YoungDiagram} {k : ℕ} {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} :
    p ∈ μ.hookConfigs₁ k ↔
      p ∈ μ.hookConfigs k ∧
        (((∃ i, p.2 i ∈ μ.arm p.1) ∧ (∃ j, p.2 j ∈ μ.leg p.1)) ∨ (∃ i, p.2 i = p.1)) := by
  simp [hookConfigs₁_def]

/-- Every configuration in `H₁^k(μ)` belongs to `H^k(μ)`. -/
theorem hookConfigs₁_subset (μ : YoungDiagram) (k : ℕ) :
    μ.hookConfigs₁ k ⊆ μ.hookConfigs k := Finset.filter_subset _ _

/-- Equivalence between `mem_hookConfigs₁` and the row/column wording: either there is a label
strictly to the right of `p.1` and a label strictly below `p.1`, or all labeled cells lie in the
same row or same column as `p.1` with at least one label coinciding with `p.1`. -/
theorem mem_hookConfigs₁_iff_same_row_col {μ : YoungDiagram} {k : ℕ}
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} :
    p ∈ μ.hookConfigs₁ k ↔
      p ∈ μ.hookConfigs k ∧
        (((∃ i, p.2 i ∈ μ.arm p.1) ∧ (∃ j, p.2 j ∈ μ.leg p.1)) ∨
          (((∀ i, (p.2 i).1 = p.1.1) ∨ (∀ i, (p.2 i).2 = p.1.2)) ∧ ∃ i, p.2 i = p.1)) := by
  rw [mem_hookConfigs₁]
  refine and_congr_right fun hp ↦ ?_
  have hhook : ∀ i, p.2 i ∈ μ.hook p.1 := (mem_hookConfigs.mp hp).2
  constructor
  · rintro (hal | hstar)
    · exact Or.inl hal
    · by_cases hboth : (∃ i, p.2 i ∈ μ.arm p.1) ∧ (∃ j, p.2 j ∈ μ.leg p.1)
      · exact Or.inl hboth
      · refine Or.inr ⟨?_, hstar⟩
        rw [not_and_or] at hboth
        rcases hboth with hnoarm | hnoleg
        · refine Or.inr fun i ↦ ?_
          rcases mem_hook.mp (hhook i) with heq | ⟨hm, hr, hc⟩ | ⟨hm, hc, hr⟩
          · rw [heq]
          · exact False.elim (hnoarm ⟨i, mem_arm.mpr ⟨hm, hr, hc⟩⟩)
          · exact hc
        · refine Or.inl fun i ↦ ?_
          rcases mem_hook.mp (hhook i) with heq | ⟨hm, hr, hc⟩ | ⟨hm, hc, hr⟩
          · rw [heq]
          · exact hr
          · exact False.elim (hnoleg ⟨i, mem_leg.mpr ⟨hm, hc, hr⟩⟩)
  · rintro (hal | ⟨_, hstar⟩)
    · exact Or.inl hal
    · exact Or.inr hstar

/-- The subset `H₂^k(μ) ⊆ H^k(μ) \ H₁^k(μ)` of configurations whose labels do not all lie in
a single diagonal hook. -/
def hookConfigs₂ (μ : YoungDiagram) (k : ℕ) : Finset ((ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
  (μ.hookConfigs k \ μ.hookConfigs₁ k).filter fun p ↦
    ¬ (∀ i, diagIdx (p.2 i) = diagIdx p.1)

/-- Explicit filter formula for `YoungDiagram.hookConfigs₂`. -/
theorem hookConfigs₂_def (μ : YoungDiagram) (k : ℕ) :
    μ.hookConfigs₂ k =
      (μ.hookConfigs k \ μ.hookConfigs₁ k).filter fun p ↦
        ¬ (∀ i, diagIdx (p.2 i) = diagIdx p.1) := rfl

/-- Every configuration in `H₂^k(μ)` belongs to `H^k(μ)`. -/
theorem hookConfigs₂_subset (μ : YoungDiagram) (k : ℕ) :
    μ.hookConfigs₂ k ⊆ μ.hookConfigs k := (Finset.filter_subset _ _).trans Finset.sdiff_subset

private theorem mem_hookConfigs_sdiff_one {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} :
    p ∈ μ.hookConfigs k \ μ.hookConfigs₁ k ↔
      p.1 ∈ μ ∧ (∀ i, p.2 i ∈ μ) ∧
        ((∀ i, (p.2 i).1 = p.1.1 ∧ p.1.2 < (p.2 i).2) ∨
         (∀ i, (p.2 i).2 = p.1.2 ∧ p.1.1 < (p.2 i).1)) := by
  rw [Finset.mem_sdiff, mem_hookConfigs₁, mem_hookConfigs]
  constructor
  · rintro ⟨⟨hu, hv⟩, hnot⟩
    have hvm : ∀ i, p.2 i ∈ μ := fun i ↦ hook_subset_cells hu (hv i)
    refine ⟨hu, hvm, ?_⟩
    have hnot' : ¬ (((∃ i, p.2 i ∈ μ.arm p.1) ∧ (∃ j, p.2 j ∈ μ.leg p.1)) ∨
        ∃ i, p.2 i = p.1) := fun h ↦ hnot ⟨⟨hu, hv⟩, h⟩
    push Not at hnot'
    obtain ⟨hnoal, hnostar⟩ := hnot'
    let i0 : Fin k := ⟨0, hk⟩
    rcases mem_hook.mp (hv i0) with h0 | ⟨_, h0r, h0c⟩ | ⟨_, h0c, h0r⟩
    · exact False.elim (hnostar i0 h0)
    · refine Or.inl fun i ↦ ?_
      rcases mem_hook.mp (hv i) with hi | ⟨_, hir, hic⟩ | ⟨_, hic, hir⟩
      · exact False.elim (hnostar i hi)
      · exact ⟨hir, hic⟩
      · exact False.elim (hnoal ⟨i0, mem_arm.mpr ⟨hvm i0, h0r, h0c⟩⟩ i
          (mem_leg.mpr ⟨hvm i, hic, hir⟩))
    · refine Or.inr fun i ↦ ?_
      rcases mem_hook.mp (hv i) with hi | ⟨_, hir, hic⟩ | ⟨_, hic, hir⟩
      · exact False.elim (hnostar i hi)
      · exact False.elim (hnoal ⟨i, mem_arm.mpr ⟨hvm i, hir, hic⟩⟩ i0
          (mem_leg.mpr ⟨hvm i0, h0c, h0r⟩))
      · exact ⟨hic, hir⟩
  · rintro ⟨hu, hvm, hrc⟩
    have hv : ∀ i, p.2 i ∈ μ.hook p.1 := fun i ↦ by
      rcases hrc with hr | hc
      · exact mem_hook.mpr (Or.inr (Or.inl ⟨hvm i, (hr i).1, (hr i).2⟩))
      · exact mem_hook.mpr (Or.inr (Or.inr ⟨hvm i, (hc i).1, (hc i).2⟩))
    refine ⟨⟨hu, hv⟩, ?_⟩
    rintro ⟨_, ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨i, hi⟩⟩
    · rcases hrc with hr | hc
      · have h1 := (hr j).1; have h2 := (mem_leg.mp hj).2.2; omega
      · have h1 := (hc i).1; have h2 := (mem_arm.mp hi).2.2; omega
    · rcases hrc with hr | hc
      · have hlt := (hr i).2; rw [hi] at hlt; exact Nat.lt_irrefl _ hlt
      · have hlt := (hc i).2; rw [hi] at hlt; exact Nat.lt_irrefl _ hlt

/-- Coordinate characterization of `H₂^k(μ)` for `1 ≤ k`: all labels lie strictly right of `p.1`
in its row with `p.1` below the main diagonal (`p.1.2 < p.1.1`), or all labels lie strictly below
`p.1` in its column with `p.1` above the main diagonal (`p.1.1 < p.1.2`). -/
theorem mem_hookConfigs₂ {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} :
    p ∈ μ.hookConfigs₂ k ↔
      p.1 ∈ μ ∧ (∀ i, p.2 i ∈ μ) ∧
        (((∀ i, (p.2 i).1 = p.1.1 ∧ p.1.2 < (p.2 i).2) ∧ p.1.2 < p.1.1) ∨
         ((∀ i, (p.2 i).2 = p.1.2 ∧ p.1.1 < (p.2 i).1) ∧ p.1.1 < p.1.2)) := by
  rw [hookConfigs₂_def, Finset.mem_filter, mem_hookConfigs_sdiff_one hk]
  let i0 : Fin k := ⟨0, hk⟩
  constructor
  · rintro ⟨⟨hu, hvm, hrc⟩, hnotdiag⟩
    refine ⟨hu, hvm, ?_⟩
    rcases hrc with hr | hc
    · refine Or.inl ⟨hr, ?_⟩
      by_contra hle; apply hnotdiag; intro i
      simp only [diagIdx_def, (hr i).1]; have := (hr i).2; omega
    · refine Or.inr ⟨hc, ?_⟩
      by_contra hle; apply hnotdiag; intro i
      simp only [diagIdx_def, (hc i).1]; have := (hc i).2; omega
  · rintro ⟨hu, hvm, ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩⟩
    · refine ⟨⟨hu, hvm, Or.inl hr⟩, ?_⟩
      intro hforall; have hd0 := hforall i0
      simp only [diagIdx_def, (hr i0).1] at hd0; have := (hr i0).2; omega
    · refine ⟨⟨hu, hvm, Or.inr hc⟩, ?_⟩
      intro hforall; have hd0 := hforall i0
      simp only [diagIdx_def, (hc i0).1] at hd0; have := (hc i0).2; omega

/-- The subset `H₃^k(μ) = H^k(μ) \ (H₁^k(μ) ∪ H₂^k(μ))`. -/
def hookConfigs₃ (μ : YoungDiagram) (k : ℕ) : Finset ((ℕ × ℕ) × (Fin k → ℕ × ℕ)) :=
  μ.hookConfigs k \ (μ.hookConfigs₁ k ∪ μ.hookConfigs₂ k)

/-- Explicit difference formula for `YoungDiagram.hookConfigs₃`. -/
theorem hookConfigs₃_def (μ : YoungDiagram) (k : ℕ) :
    μ.hookConfigs₃ k = μ.hookConfigs k \ (μ.hookConfigs₁ k ∪ μ.hookConfigs₂ k) := rfl

/-- Every configuration in `H₃^k(μ)` belongs to `H^k(μ)`. -/
theorem hookConfigs₃_subset (μ : YoungDiagram) (k : ℕ) :
    μ.hookConfigs₃ k ⊆ μ.hookConfigs k := Finset.sdiff_subset

/-- Coordinate characterization of `H₃^k(μ)` for `1 ≤ k`: all labels lie strictly right of `p.1`
in its row with `p.1.1 ≤ p.1.2`, or all labels lie strictly below `p.1` in its column with
`p.1.2 ≤ p.1.1`. -/
theorem mem_hookConfigs₃ {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} :
    p ∈ μ.hookConfigs₃ k ↔
      p.1 ∈ μ ∧ (∀ i, p.2 i ∈ μ) ∧
        (((∀ i, (p.2 i).1 = p.1.1 ∧ p.1.2 < (p.2 i).2) ∧ p.1.1 ≤ p.1.2) ∨
         ((∀ i, (p.2 i).2 = p.1.2 ∧ p.1.1 < (p.2 i).1) ∧ p.1.2 ≤ p.1.1)) := by
  rw [hookConfigs₃_def, Finset.mem_sdiff, Finset.mem_union, not_or, ← and_assoc,
    ← Finset.mem_sdiff, mem_hookConfigs_sdiff_one hk, mem_hookConfigs₂ hk]
  let i0 : Fin k := ⟨0, hk⟩
  constructor
  · rintro ⟨⟨hu, hvm, hr | hc⟩, hnot2⟩
    · refine ⟨hu, hvm, Or.inl ⟨hr, ?_⟩⟩
      by_contra hlt; exact hnot2 ⟨hu, hvm, Or.inl ⟨hr, Nat.lt_of_not_ge hlt⟩⟩
    · refine ⟨hu, hvm, Or.inr ⟨hc, ?_⟩⟩
      by_contra hlt; exact hnot2 ⟨hu, hvm, Or.inr ⟨hc, Nat.lt_of_not_ge hlt⟩⟩
  · rintro ⟨hu, hvm, ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩⟩
    · refine ⟨⟨hu, hvm, Or.inl hr⟩, ?_⟩
      rintro ⟨_, _, ⟨_, hlt⟩ | ⟨hc', _⟩⟩
      · omega
      · have h1 := (hr i0).1; have h2 := (hr i0).2
        have h3 := (hc' i0).1; have h4 := (hc' i0).2; omega
    · refine ⟨⟨hu, hvm, Or.inr hc⟩, ?_⟩
      rintro ⟨_, _, ⟨hr', _⟩ | ⟨_, hlt⟩⟩
      · have h1 := (hc i0).1; have h2 := (hc i0).2
        have h3 := (hr' i0).1; have h4 := (hr' i0).2; omega
      · omega

/-- `H₁^k(μ)` and `H₂^k(μ)` are disjoint. -/
theorem disjoint_hookConfigs₁_hookConfigs₂ (μ : YoungDiagram) (k : ℕ) :
    Disjoint (μ.hookConfigs₁ k) (μ.hookConfigs₂ k) :=
  Finset.disjoint_left.mpr fun _ hp1 hp2 ↦
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hp2).1).2 hp1

/-- `H₁^k(μ)` and `H₃^k(μ)` are disjoint. -/
theorem disjoint_hookConfigs₁_hookConfigs₃ (μ : YoungDiagram) (k : ℕ) :
    Disjoint (μ.hookConfigs₁ k) (μ.hookConfigs₃ k) :=
  Finset.disjoint_left.mpr fun _ hp1 hp3 ↦
    (Finset.mem_sdiff.mp hp3).2 (Finset.mem_union_left _ hp1)

/-- `H₂^k(μ)` and `H₃^k(μ)` are disjoint. -/
theorem disjoint_hookConfigs₂_hookConfigs₃ (μ : YoungDiagram) (k : ℕ) :
    Disjoint (μ.hookConfigs₂ k) (μ.hookConfigs₃ k) :=
  Finset.disjoint_left.mpr fun _ hp2 hp3 ↦
    (Finset.mem_sdiff.mp hp3).2 (Finset.mem_union_right _ hp2)

/-- `H₁^k(μ)`, `H₂^k(μ)`, and `H₃^k(μ)` cover `H^k(μ)`. -/
theorem hookConfigs_union_eq (μ : YoungDiagram) (k : ℕ) :
    μ.hookConfigs₁ k ∪ μ.hookConfigs₂ k ∪ μ.hookConfigs₃ k = μ.hookConfigs k := by
  rw [hookConfigs₃_def, Finset.union_sdiff_of_subset]
  exact Finset.union_subset (hookConfigs₁_subset μ k) (hookConfigs₂_subset μ k)

/-- Cardinality decomposition `|H^k(μ)| = |H₁^k(μ)| + |H₂^k(μ)| + |H₃^k(μ)|`. -/
theorem card_hookConfigs_eq (μ : YoungDiagram) (k : ℕ) :
    (μ.hookConfigs k).card =
      (μ.hookConfigs₁ k).card + (μ.hookConfigs₂ k).card + (μ.hookConfigs₃ k).card := by
  have h12 : Disjoint (μ.hookConfigs₁ k) (μ.hookConfigs₂ k) :=
    disjoint_hookConfigs₁_hookConfigs₂ μ k
  have h123 : Disjoint (μ.hookConfigs₁ k ∪ μ.hookConfigs₂ k) (μ.hookConfigs₃ k) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_hookConfigs₁_hookConfigs₃ μ k, disjoint_hookConfigs₂_hookConfigs₃ μ k⟩
  rw [← hookConfigs_union_eq μ k, Finset.card_union_of_disjoint h123,
    Finset.card_union_of_disjoint h12]

/-! ### Map `φ₁^k : H₁^k(μ) ↪ N^k(μ)` -/

/-- Recovering the starred cell of a configuration in `H₁^k(μ)` as the coordinatewise minimum of
its labels. -/
theorem fst_eq_inf'_of_mem_hookConfigs₁ {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hp : p ∈ μ.hookConfigs₁ k) :
    p.1 =
      (Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ (p.2 i).1,
       Finset.univ.inf' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i ↦ (p.2 i).2) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨hpH, hcond⟩ := mem_hookConfigs₁.mp hp
  have hhook : ∀ i, p.2 i ∈ μ.hook p.1 := (mem_hookConfigs.mp hpH).2
  have hle1 : ∀ i, p.1.1 ≤ (p.2 i).1 := fun i ↦ by
    rcases mem_hook.mp (hhook i) with heq | ⟨_, hr, _⟩ | ⟨_, _, hr⟩
    · rw [heq]
    · exact hr.ge
    · exact hr.le
  have hle2 : ∀ i, p.1.2 ≤ (p.2 i).2 := fun i ↦ by
    rcases mem_hook.mp (hhook i) with heq | ⟨_, _, hc⟩ | ⟨_, hc, _⟩
    · rw [heq]
    · exact hc.le
    · exact hc.ge
  obtain ⟨i1, hi1⟩ : ∃ i, (p.2 i).1 = p.1.1 := by
    rcases hcond with ⟨⟨i, hi⟩, _⟩ | ⟨i, hi⟩
    · exact ⟨i, (mem_arm.mp hi).2.1⟩
    · exact ⟨i, congrArg Prod.fst hi⟩
  obtain ⟨i2, hi2⟩ : ∃ i, (p.2 i).2 = p.1.2 := by
    rcases hcond with ⟨_, ⟨j, hj⟩⟩ | ⟨i, hi⟩
    · exact ⟨j, (mem_leg.mp hj).2.1⟩
    · exact ⟨i, congrArg Prod.snd hi⟩
  ext
  · exact (nat_inf'_eq hne _ p.1.1 hle1 ⟨i1, hi1⟩).symm
  · exact (nat_inf'_eq hne _ p.1.2 hle2 ⟨i2, hi2⟩).symm

/-- Star-deletion embedding `φ₁^k : H₁^k(μ) ↪ N^k(μ)` for `1 ≤ k`, recovering the starred cell
as `(min_i (v i).1, min_i (v i).2)`. -/
def phi1Configs (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    ↥(μ.hookConfigs₁ k) ↪ ↥(μ.cellConfigs k) where
  toFun p :=
    ⟨p.1.2, mem_cellConfigs.mpr fun i ↦
      hook_subset_cells (mem_hookConfigs.mp (hookConfigs₁_subset μ k p.2)).1
        ((mem_hookConfigs.mp (hookConfigs₁_subset μ k p.2)).2 i)⟩
  inj' p q hpq := by
    have hv : p.1.2 = q.1.2 := congrArg Subtype.val hpq
    have hu : p.1.1 = q.1.1 := by
      rw [fst_eq_inf'_of_mem_hookConfigs₁ hk p.2, fst_eq_inf'_of_mem_hookConfigs₁ hk q.2, hv]
    exact Subtype.ext (Prod.ext hu hv)

/-- Underlying tuple of `phi1Configs μ hk p`. -/
@[simp]
theorem phi1Configs_apply (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k)
    (p : ↥(μ.hookConfigs₁ k)) : (phi1Configs μ hk p : Fin k → ℕ × ℕ) = p.1.2 := rfl

/-- For a hook diagram `μ` and `1 ≤ k`, the subset `H₂^k(μ)` is empty. -/
theorem hookConfigs₂_eq_empty_of_isHookDiagram {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    (hμ : μ.IsHookDiagram) :
    μ.hookConfigs₂ k = ∅ := by
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro hp
  obtain ⟨_, hvm, hcases⟩ := (mem_hookConfigs₂ hk).mp hp
  let i0 : Fin k := ⟨0, hk⟩
  have h11 : (1, 1) ∈ μ := by
    rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · have h1 : 1 ≤ (p.2 i0).1 := by have := (hr i0).1; omega
      have h2 : 1 ≤ (p.2 i0).2 := by have := (hr i0).2; omega
      exact μ.up_left_mem h1 h2 (hvm i0)
    · have h1 : 1 ≤ (p.2 i0).1 := by have := (hc i0).2; omega
      have h2 : 1 ≤ (p.2 i0).2 := by have := (hc i0).1; omega
      exact μ.up_left_mem h1 h2 (hvm i0)
  exact (isHookDiagram_def μ).mp hμ h11

/-- For a hook diagram `μ` and `1 ≤ k`, `φ₁^k : H₁^k(μ) ↪ N^k(μ)` is surjective. -/
theorem surjective_phi1Configs_of_isHookDiagram {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    (hμ : μ.IsHookDiagram) :
    Function.Surjective (phi1Configs μ hk) := by
  intro ⟨v, hv⟩
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hvm : ∀ i, v i ∈ μ := mem_cellConfigs.mp hv
  let u1 := Finset.univ.inf' hne fun i ↦ (v i).1
  let u2 := Finset.univ.inf' hne fun i ↦ (v i).2
  let u : ℕ × ℕ := (u1, u2)
  have hu : u ∈ μ :=
    μ.up_left_mem (Finset.inf'_le (fun i ↦ (v i).1) (Finset.mem_univ ⟨0, hk⟩))
      (Finset.inf'_le (fun i ↦ (v i).2) (Finset.mem_univ ⟨0, hk⟩)) (hvm ⟨0, hk⟩)
  have hhook : ∀ i, v i ∈ μ.hook u := fun i ↦ by
    have hle1 : u.1 ≤ (v i).1 := Finset.inf'_le (fun j ↦ (v j).1) (Finset.mem_univ i)
    have hle2 : u.2 ≤ (v i).2 := Finset.inf'_le (fun j ↦ (v j).2) (Finset.mem_univ i)
    rcases isHookDiagram_iff_forall.mp hμ (v i) (hvm i) with hr0 | hc0
    · have hu1 : u.1 = 0 := Nat.eq_zero_of_le_zero (hle1.trans_eq hr0)
      rcases eq_or_lt_of_le hle2 with heq2 | hlt2
      · exact mem_hook.mpr (Or.inl (Prod.ext (hr0.trans hu1.symm) heq2.symm))
      · exact mem_hook.mpr (Or.inr (Or.inl ⟨hvm i, hr0.trans hu1.symm, hlt2⟩))
    · have hu2 : u.2 = 0 := Nat.eq_zero_of_le_zero (hle2.trans_eq hc0)
      rcases eq_or_lt_of_le hle1 with heq1 | hlt1
      · exact mem_hook.mpr (Or.inl (Prod.ext heq1.symm (hc0.trans hu2.symm)))
      · exact mem_hook.mpr (Or.inr (Or.inr ⟨hvm i, hc0.trans hu2.symm, hlt1⟩))
  have hp1 : (u, v) ∈ μ.hookConfigs₁ k := by
    refine mem_hookConfigs₁.mpr ⟨mem_hookConfigs.mpr ⟨hu, hhook⟩, ?_⟩
    by_cases hstar : ∃ i, v i = u
    · exact Or.inr hstar
    · refine Or.inl ⟨?_, ?_⟩
      · obtain ⟨i1, _, hi1⟩ := Finset.exists_mem_eq_inf' hne fun i ↦ (v i).1
        refine ⟨i1, mem_arm.mpr ⟨hvm i1, hi1.symm, ?_⟩⟩
        have hle2 : u.2 ≤ (v i1).2 := Finset.inf'_le (fun j ↦ (v j).2) (Finset.mem_univ i1)
        rcases eq_or_lt_of_le hle2 with heq2 | hlt2
        · exact False.elim (hstar ⟨i1, Prod.ext hi1.symm heq2.symm⟩)
        · exact hlt2
      · obtain ⟨i2, _, hi2⟩ := Finset.exists_mem_eq_inf' hne fun i ↦ (v i).2
        refine ⟨i2, mem_leg.mpr ⟨hvm i2, hi2.symm, ?_⟩⟩
        have hle1 : u.1 ≤ (v i2).1 := Finset.inf'_le (fun j ↦ (v j).1) (Finset.mem_univ i2)
        rcases eq_or_lt_of_le hle1 with heq1 | hlt1
        · exact False.elim (hstar ⟨i2, Prod.ext heq1.symm hi2.symm⟩)
        · exact hlt1
  exact ⟨⟨(u, v), hp1⟩, Subtype.ext rfl⟩

/-! ### Map `φ₂^k : H₂^k(μ) ↪ N^k(μ)` -/

/-- Underlying tuple transformation of `φ₂^k` for `2 ≤ k`:
when all `k` labels occupy a single cell `(i, j)`, moves label `k - 1` (row case) or label `0`
(column case) to the diagonal cell of the star `u`; otherwise keeps labels in the extremal
rightmost/lowest cell fixed and projects all other labels onto the off-diagonal row or column
determined by `u`. -/
def phi2ConfigsFun {k : ℕ} (hk : 2 ≤ k) (u : ℕ × ℕ) (v : Fin k → ℕ × ℕ) : Fin k → ℕ × ℕ :=
  if _ : ∀ i j : Fin k, v i = v j then
    if (v ⟨0, by omega⟩).1 = u.1 then
      fun i ↦ if i = ⟨k - 1, by omega⟩ then (u.2, u.2) else v i
    else
      fun i ↦ if i = ⟨0, by omega⟩ then (u.1, u.1) else v i
  else
    let hne : (Finset.univ : Finset (Fin k)).Nonempty :=
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    if (v ⟨0, by omega⟩).1 = u.1 then
      let m := Finset.univ.sup' hne fun i ↦ (v i).2
      fun i ↦ if (v i).2 = m then v i else (u.2, (v i).2)
    else
      let m := Finset.univ.sup' hne fun i ↦ (v i).1
      fun i ↦ if (v i).1 = m then v i else ((v i).1, u.1)

/-- Definitional equation for `YoungDiagram.phi2ConfigsFun`. -/
theorem phi2ConfigsFun_def {k : ℕ} (hk : 2 ≤ k) (u : ℕ × ℕ) (v : Fin k → ℕ × ℕ) :
    phi2ConfigsFun hk u v =
      if _ : ∀ i j : Fin k, v i = v j then
        if (v ⟨0, by omega⟩).1 = u.1 then
          fun i ↦ if i = ⟨k - 1, by omega⟩ then (u.2, u.2) else v i
        else
          fun i ↦ if i = ⟨0, by omega⟩ then (u.1, u.1) else v i
      else
        let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        if (v ⟨0, by omega⟩).1 = u.1 then
          let m := Finset.univ.sup' hne fun i ↦ (v i).2
          fun i ↦ if (v i).2 = m then v i else (u.2, (v i).2)
        else
          let m := Finset.univ.sup' hne fun i ↦ (v i).1
          fun i ↦ if (v i).1 = m then v i else ((v i).1, u.1) := rfl

private theorem phi2ConfigsFun_const_row {k : ℕ} (hk : 2 ≤ k) {u : ℕ × ℕ} {v : Fin k → ℕ × ℕ}
    (hconst : ∀ i j : Fin k, v i = v j) (hr : ∀ i, (v i).1 = u.1) :
    phi2ConfigsFun hk u v = fun i ↦ if i = ⟨k - 1, by omega⟩ then (u.2, u.2) else v i := by
  have h0 := hr ⟨0, by omega⟩
  rw [phi2ConfigsFun_def]; split_ifs; rfl

private theorem phi2ConfigsFun_const_col {k : ℕ} (hk : 2 ≤ k) {u : ℕ × ℕ} {v : Fin k → ℕ × ℕ}
    (hconst : ∀ i j : Fin k, v i = v j) (hc : ∀ i, u.1 < (v i).1) :
    phi2ConfigsFun hk u v = fun i ↦ if i = ⟨0, by omega⟩ then (u.1, u.1) else v i := by
  have h0 : (v ⟨0, by omega⟩).1 ≠ u.1 := (hc ⟨0, by omega⟩).ne'
  rw [phi2ConfigsFun_def]; split_ifs; rfl

private theorem phi2ConfigsFun_nonconst_row {k : ℕ} (hk : 2 ≤ k)
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) {u : ℕ × ℕ} {v : Fin k → ℕ × ℕ}
    (hconst : ¬ ∀ i j : Fin k, v i = v j) (hr : ∀ i, (v i).1 = u.1) :
    phi2ConfigsFun hk u v =
      fun i ↦ if (v i).2 = Finset.univ.sup' hne (fun j ↦ (v j).2)
        then v i else (u.2, (v i).2) := by
  have h0 := hr ⟨0, by omega⟩
  rw [phi2ConfigsFun_def]; split_ifs; rfl

private theorem phi2ConfigsFun_nonconst_col {k : ℕ} (hk : 2 ≤ k)
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) {u : ℕ × ℕ} {v : Fin k → ℕ × ℕ}
    (hconst : ¬ ∀ i j : Fin k, v i = v j) (hc : ∀ i, u.1 < (v i).1) :
    phi2ConfigsFun hk u v =
      fun i ↦ if (v i).1 = Finset.univ.sup' hne (fun j ↦ (v j).1)
        then v i else ((v i).1, u.1) := by
  have h0 : (v ⟨0, by omega⟩).1 ≠ u.1 := (hc ⟨0, by omega⟩).ne'
  rw [phi2ConfigsFun_def]; split_ifs; rfl

/-- For every `p ∈ H₂^k(μ)` (`2 ≤ k`), `φ₂^k(p)` lies in `N^k(μ)`. -/
theorem phi2ConfigsFun_mem_cellConfigs {μ : YoungDiagram} {k : ℕ} (hk : 2 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hp : p ∈ μ.hookConfigs₂ k) :
    phi2ConfigsFun hk p.1 p.2 ∈ μ.cellConfigs k := by
  rcases p with ⟨u, v⟩
  obtain ⟨hu, hvm, hcases⟩ := (mem_hookConfigs₂ (by omega : 1 ≤ k)).mp hp
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [mem_cellConfigs]
  intro i
  dsimp only
  by_cases hconst : ∀ i j : Fin k, v i = v j
  · rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · rw [phi2ConfigsFun_const_row hk hconst fun j ↦ (hr j).1]; dsimp only; split_ifs
      · exact μ.up_left_mem hdiag.le le_rfl hu
      · exact hvm i
    · rw [phi2ConfigsFun_const_col hk hconst fun j ↦ (hc j).2]; dsimp only; split_ifs
      · exact μ.up_left_mem le_rfl hdiag.le hu
      · exact hvm i
  · rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · rw [phi2ConfigsFun_nonconst_row hk hne hconst fun j ↦ (hr j).1]; dsimp only; split_ifs
      · exact hvm i
      · exact μ.up_left_mem ((hr i).1 ▸ hdiag.le) le_rfl (hvm i)
    · rw [phi2ConfigsFun_nonconst_col hk hne hconst fun j ↦ (hc j).2]; dsimp only; split_ifs
      · exact hvm i
      · exact μ.up_left_mem le_rfl ((hc i).1 ▸ hdiag.le) (hvm i)

private def phi2Recover {k : ℕ} (hk : 2 ≤ k)
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) (w : Fin k → ℕ × ℕ) :
    (ℕ × ℕ) × (Fin k → ℕ × ℕ) :=
  let rMin := Finset.univ.inf' hne fun i ↦ (w i).1
  let cMin := Finset.univ.inf' hne fun i ↦ (w i).2
  let rMax := Finset.univ.sup' hne fun i ↦ (w i).1
  let cMax := Finset.univ.sup' hne fun i ↦ (w i).2
  if ∃ i, w i ≠ (rMax, cMax) ∧ (w i).1 < (w i).2 then
    ((rMax, rMin), fun i ↦ (rMax, (w i).2))
  else if ∃ i, w i ≠ (rMax, cMax) ∧ (w i).2 < (w i).1 then
    ((cMin, cMax), fun i ↦ ((w i).1, cMax))
  else if w ⟨0, by omega⟩ = (rMax, cMax) then
    ((rMax, rMin), fun _ ↦ (rMax, cMax))
  else
    ((cMin, cMax), fun _ ↦ (rMax, cMax))

private theorem exists_lt_sup'_of_nonconst {k : ℕ}
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) (v : Fin k → ℕ × ℕ)
    (hconst : ¬ ∀ i j : Fin k, v i = v j) (hsame : ∀ i j : Fin k, (v i).1 = (v j).1) :
    ∃ i0, (v i0).2 < Finset.univ.sup' hne (fun i ↦ (v i).2) := by
  set m := Finset.univ.sup' hne fun i ↦ (v i).2
  by_contra hall; push Not at hall; apply hconst; intro i j
  have hi : (v i).2 = m := le_antisymm (Finset.le_sup' (fun l ↦ (v l).2) (Finset.mem_univ i))
    (hall i)
  have hj : (v j).2 = m := le_antisymm (Finset.le_sup' (fun l ↦ (v l).2) (Finset.mem_univ j))
    (hall j)
  exact Prod.ext (hsame i j) (hi.trans hj.symm)

private theorem exists_lt_sup'_fst_of_nonconst {k : ℕ}
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) (v : Fin k → ℕ × ℕ)
    (hconst : ¬ ∀ i j : Fin k, v i = v j) (hsame : ∀ i j : Fin k, (v i).2 = (v j).2) :
    ∃ i0, (v i0).1 < Finset.univ.sup' hne (fun i ↦ (v i).1) := by
  set m := Finset.univ.sup' hne fun i ↦ (v i).1
  by_contra hall; push Not at hall; apply hconst; intro i j
  have hi : (v i).1 = m := le_antisymm (Finset.le_sup' (fun l ↦ (v l).1) (Finset.mem_univ i))
    (hall i)
  have hj : (v j).1 = m := le_antisymm (Finset.le_sup' (fun l ↦ (v l).1) (Finset.mem_univ j))
    (hall j)
  exact Prod.ext (hi.trans hj.symm) (hsame i j)

private theorem phi2Recover_phi2ConfigsFun {μ : YoungDiagram} {k : ℕ} (hk : 2 ≤ k)
    (hne : (Finset.univ : Finset (Fin k)).Nonempty)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hp : p ∈ μ.hookConfigs₂ k) :
    phi2Recover hk hne (phi2ConfigsFun hk p.1 p.2) = p := by
  rcases p with ⟨u, v⟩
  obtain ⟨_, _, hcases⟩ := (mem_hookConfigs₂ (by omega : 1 ≤ k)).mp hp
  dsimp only at hcases
  let idx0 : Fin k := ⟨0, by omega⟩
  let idxLast : Fin k := ⟨k - 1, by omega⟩
  have hidxne : idx0 ≠ idxLast := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
  set w := phi2ConfigsFun hk u v
  let rMin := Finset.univ.inf' hne fun i ↦ (w i).1
  let cMin := Finset.univ.inf' hne fun i ↦ (w i).2
  let rMax := Finset.univ.sup' hne fun i ↦ (w i).1
  let cMax := Finset.univ.sup' hne fun i ↦ (w i).2
  have hdef : phi2Recover hk hne w =
      if ∃ i, w i ≠ (rMax, cMax) ∧ (w i).1 < (w i).2 then
        ((rMax, rMin), fun i ↦ (rMax, (w i).2))
      else if ∃ i, w i ≠ (rMax, cMax) ∧ (w i).2 < (w i).1 then
        ((cMin, cMax), fun i ↦ ((w i).1, cMax))
      else if w idx0 = (rMax, cMax) then ((rMax, rMin), fun _ ↦ (rMax, cMax))
      else ((cMin, cMax), fun _ ↦ (rMax, cMax)) := rfl
  rw [hdef]
  by_cases hconst : ∀ i j : Fin k, v i = v j
  · rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · have hw : ∀ i, w i = if i = idxLast then (u.2, u.2) else v i := fun i ↦
        congrFun (phi2ConfigsFun_const_row hk hconst fun j ↦ (hr j).1) i
      have hvc : ∀ i, v i = v idx0 := fun i ↦ hconst i idx0
      have hrMin : rMin = u.2 := nat_inf'_eq hne _ u.2
        (fun i ↦ by rw [hw]; split_ifs; exacts [le_rfl, (hr i).1 ▸ hdiag.le])
        ⟨idxLast, by simp [hw]⟩
      have hrMax : rMax = u.1 := nat_sup'_eq hne _ u.1
        (fun i ↦ by rw [hw]; split_ifs; exacts [hdiag.le, (hr i).1.le])
        ⟨idx0, by simp [hw, hidxne, (hr idx0).1]⟩
      have hcMax : cMax = (v idx0).2 := nat_sup'_eq hne _ (v idx0).2
        (fun i ↦ by rw [hw]; split_ifs; exacts [(hr idx0).2.le, (congrArg Prod.snd (hvc i)).le])
        ⟨idx0, by simp [hw, hidxne]⟩
      have hno1 : ¬ ∃ i, w i ≠ (rMax, cMax) ∧ (w i).1 < (w i).2 := by
        rintro ⟨i, hne', hlt⟩; rw [hw] at hne' hlt; split_ifs at hne' hlt
        · exact Nat.lt_irrefl _ hlt
        · exact hne' (Prod.ext ((hr i).1.trans hrMax.symm)
            ((congrArg Prod.snd (hvc i)).trans hcMax.symm))
      have hno2 : ¬ ∃ i, w i ≠ (rMax, cMax) ∧ (w i).2 < (w i).1 := by
        rintro ⟨i, hne', hlt⟩; rw [hw] at hne' hlt; split_ifs at hne' hlt
        · exact Nat.lt_irrefl _ hlt
        · exact hne' (Prod.ext ((hr i).1.trans hrMax.symm)
            ((congrArg Prod.snd (hvc i)).trans hcMax.symm))
      have hw0 : w idx0 = (rMax, cMax) := by
        rw [hw]; simp only [hidxne, ↓reduceIte]
        exact Prod.ext ((hr idx0).1.trans hrMax.symm) hcMax.symm
      simp only [hno1, hno2, hw0, ↓reduceIte]
      refine Prod.ext (Prod.ext hrMax hrMin) (funext fun i ↦ Prod.ext ?_ ?_)
      · rw [hrMax]; exact (hr i).1.symm
      · rw [hcMax]; exact (congrArg Prod.snd (hvc i)).symm
    · have hw : ∀ i, w i = if i = idx0 then (u.1, u.1) else v i := fun i ↦
        congrFun (phi2ConfigsFun_const_col hk hconst fun j ↦ (hc j).2) i
      have hvc : ∀ i, v i = v idxLast := fun i ↦ hconst i idxLast
      have hcMin : cMin = u.1 := nat_inf'_eq hne _ u.1
        (fun i ↦ by rw [hw]; split_ifs; exacts [le_rfl, (hc i).1 ▸ hdiag.le])
        ⟨idx0, by simp [hw]⟩
      have hrMax : rMax = (v idxLast).1 := nat_sup'_eq hne _ (v idxLast).1
        (fun i ↦ by rw [hw]; split_ifs; exacts [(hc idxLast).2.le, (congrArg Prod.fst (hvc i)).le])
        ⟨idxLast, by simp [hw, hidxne.symm]⟩
      have hcMax : cMax = u.2 := nat_sup'_eq hne _ u.2
        (fun i ↦ by rw [hw]; split_ifs; exacts [hdiag.le, (hc i).1.le])
        ⟨idxLast, by rw [hw]; simp only [hidxne.symm, ↓reduceIte]; exact (hc idxLast).1⟩
      have hno1 : ¬ ∃ i, w i ≠ (rMax, cMax) ∧ (w i).1 < (w i).2 := by
        rintro ⟨i, hne', hlt⟩; rw [hw] at hne' hlt; split_ifs at hne' hlt
        · exact Nat.lt_irrefl _ hlt
        · exact hne' (Prod.ext ((congrArg Prod.fst (hvc i)).trans hrMax.symm)
            ((hc i).1.trans hcMax.symm))
      have hno2 : ¬ ∃ i, w i ≠ (rMax, cMax) ∧ (w i).2 < (w i).1 := by
        rintro ⟨i, hne', hlt⟩; rw [hw] at hne' hlt; split_ifs at hne' hlt
        · exact Nat.lt_irrefl _ hlt
        · exact hne' (Prod.ext ((congrArg Prod.fst (hvc i)).trans hrMax.symm)
            ((hc i).1.trans hcMax.symm))
      have hw0 : ¬ w idx0 = (rMax, cMax) := by
        rw [hw]; simp only [↓reduceIte]; intro heq
        have hfst := congrArg Prod.fst heq; dsimp only at hfst
        rw [hrMax] at hfst; have hlt := (hc idxLast).2; omega
      simp only [hno1, hno2, hw0, ↓reduceIte]
      refine Prod.ext (Prod.ext hcMin hcMax) (funext fun i ↦ Prod.ext ?_ ?_)
      · rw [hrMax]; exact (congrArg Prod.fst (hvc i)).symm
      · rw [hcMax]; exact (hc i).1.symm
  · rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · set m := Finset.univ.sup' hne fun i ↦ (v i).2
      have hw : ∀ i, w i = if (v i).2 = m then v i else (u.2, (v i).2) := fun i ↦
        congrFun (phi2ConfigsFun_nonconst_row hk hne hconst fun j ↦ (hr j).1) i
      obtain ⟨i1, _, hi1⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (v i).2
      have hi1_eq : (v i1).2 = m := hi1.symm
      obtain ⟨i0, hi0⟩ := exists_lt_sup'_of_nonconst hne v hconst
        fun i j ↦ (hr i).1.trans (hr j).1.symm
      have hne_i0 : (v i0).2 ≠ m := hi0.ne
      have hrMin : rMin = u.2 := nat_inf'_eq hne _ u.2
        (fun i ↦ by rw [hw]; split_ifs; exacts [(hr i).1 ▸ hdiag.le, le_rfl])
        ⟨i0, by rw [hw]; simp only [hne_i0, ↓reduceIte]⟩
      have hrMax : rMax = u.1 := nat_sup'_eq hne _ u.1
        (fun i ↦ by rw [hw]; split_ifs; exacts [(hr i).1.le, hdiag.le])
        ⟨i1, by rw [hw]; simp only [hi1_eq, ↓reduceIte]; exact (hr i1).1⟩
      have hcMax : cMax = m := nat_sup'_eq hne _ m
        (fun i ↦ by
          rw [hw]; split_ifs <;> exact Finset.le_sup' (fun l ↦ (v l).2) (Finset.mem_univ i))
        ⟨i1, by rw [hw]; simp only [hi1_eq, ↓reduceIte]⟩
      have hyes1 : ∃ i, w i ≠ (rMax, cMax) ∧ (w i).1 < (w i).2 := by
        refine ⟨i0, ?_, ?_⟩
        · rw [hw]; simp only [hne_i0, ↓reduceIte]; intro heq
          have hsnd := congrArg Prod.snd heq; dsimp only at hsnd
          have hlt : (v i0).2 < m := hi0; rw [← hcMax] at hlt; omega
        · rw [hw]; simp only [hne_i0, ↓reduceIte]; exact (hr i0).2
      simp only [hyes1, ↓reduceIte]
      refine Prod.ext (Prod.ext hrMax hrMin) (funext fun i ↦ Prod.ext ?_ ?_)
      · rw [hrMax]; exact (hr i).1.symm
      · have hwi : (w i).2 = (v i).2 := by rw [hw]; split_ifs <;> rfl
        exact hwi
    · set m := Finset.univ.sup' hne fun i ↦ (v i).1
      have hw : ∀ i, w i = if (v i).1 = m then v i else ((v i).1, u.1) := fun i ↦
        congrFun (phi2ConfigsFun_nonconst_col hk hne hconst fun j ↦ (hc j).2) i
      obtain ⟨i1, _, hi1⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (v i).1
      have hi1_eq : (v i1).1 = m := hi1.symm
      obtain ⟨i0, hi0⟩ := exists_lt_sup'_fst_of_nonconst hne v hconst
        fun i j ↦ (hc i).1.trans (hc j).1.symm
      have hne_i0 : (v i0).1 ≠ m := hi0.ne
      have hcMin : cMin = u.1 := nat_inf'_eq hne _ u.1
        (fun i ↦ by rw [hw]; split_ifs; exacts [(hc i).1 ▸ hdiag.le, le_rfl])
        ⟨i0, by rw [hw]; simp only [hne_i0, ↓reduceIte]⟩
      have hrMax : rMax = m := nat_sup'_eq hne _ m
        (fun i ↦ by
          rw [hw]; split_ifs <;> exact Finset.le_sup' (fun l ↦ (v l).1) (Finset.mem_univ i))
        ⟨i1, by rw [hw]; simp only [hi1_eq, ↓reduceIte]⟩
      have hcMax : cMax = u.2 := nat_sup'_eq hne _ u.2
        (fun i ↦ by rw [hw]; split_ifs; exacts [(hc i).1.le, hdiag.le])
        ⟨i1, by rw [hw]; simp only [hi1_eq, ↓reduceIte]; exact (hc i1).1⟩
      have hno1 : ¬ ∃ i, w i ≠ (rMax, cMax) ∧ (w i).1 < (w i).2 := by
        rintro ⟨i, hne', hlt⟩; rw [hw] at hne' hlt; split_ifs at hne' hlt with hm
        · exact hne' (Prod.ext (hm.trans hrMax.symm) ((hc i).1.trans hcMax.symm))
        · have hlt' : (v i).1 < u.1 := hlt; have h2 := (hc i).2; omega
      have hyes2 : ∃ i, w i ≠ (rMax, cMax) ∧ (w i).2 < (w i).1 := by
        refine ⟨i0, ?_, ?_⟩
        · rw [hw]; simp only [hne_i0, ↓reduceIte]; intro heq
          have hfst := congrArg Prod.fst heq; dsimp only at hfst
          have hlt : (v i0).1 < m := hi0; rw [← hrMax] at hlt; omega
        · rw [hw]; simp only [hne_i0, ↓reduceIte]; exact (hc i0).2
      simp only [hno1, hyes2, ↓reduceIte]
      refine Prod.ext (Prod.ext hcMin hcMax) (funext fun i ↦ Prod.ext ?_ ?_)
      · have hwi : (w i).1 = (v i).1 := by rw [hw]; split_ifs <;> rfl
        exact hwi
      · rw [hcMax]; exact (hc i).1.symm

/-- Injectivity of `phi2ConfigsFun hk` on `μ.hookConfigs₂ k` for `2 ≤ k`. -/
theorem phi2ConfigsFun_injOn {μ : YoungDiagram} {k : ℕ} (hk : 2 ≤ k) :
    Set.InjOn (fun p : (ℕ × ℕ) × (Fin k → ℕ × ℕ) ↦ phi2ConfigsFun hk p.1 p.2)
      (μ.hookConfigs₂ k) := by
  intro p hp q hq hpq
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hrec := congrArg (phi2Recover hk hne) hpq
  rwa [phi2Recover_phi2ConfigsFun hk hne hp, phi2Recover_phi2ConfigsFun hk hne hq] at hrec

/-- Embedding `φ₂^k : H₂^k(μ) ↪ N^k(μ)` for `2 ≤ k`. -/
def phi2Configs (μ : YoungDiagram) {k : ℕ} (hk : 2 ≤ k) :
    ↥(μ.hookConfigs₂ k) ↪ ↥(μ.cellConfigs k) where
  toFun p := ⟨phi2ConfigsFun hk p.1.1 p.1.2, phi2ConfigsFun_mem_cellConfigs hk p.2⟩
  inj' p q hpq :=
    Subtype.ext (phi2ConfigsFun_injOn hk p.2 q.2 (congrArg Subtype.val hpq))

/-- Underlying tuple of `phi2Configs μ hk p`. -/
@[simp]
theorem phi2Configs_apply (μ : YoungDiagram) {k : ℕ} (hk : 2 ≤ k)
    (p : ↥(μ.hookConfigs₂ k)) :
    (phi2Configs μ hk p : Fin k → ℕ × ℕ) = phi2ConfigsFun hk p.1.1 p.1.2 := rfl

private theorem exists_lt_lt_phi2ConfigsFun {μ : YoungDiagram} {k : ℕ} (hk : 2 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hp : p ∈ μ.hookConfigs₂ k) :
    ∃ i0 i1 : Fin k,
      (phi2ConfigsFun hk p.1 p.2 i0).1 < (phi2ConfigsFun hk p.1 p.2 i1).1 ∧
      (phi2ConfigsFun hk p.1 p.2 i0).2 < (phi2ConfigsFun hk p.1 p.2 i1).2 := by
  rcases p with ⟨u, v⟩
  obtain ⟨_, _, hcases⟩ := (mem_hookConfigs₂ (by omega : 1 ≤ k)).mp hp
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let idx0 : Fin k := ⟨0, by omega⟩
  let idxLast : Fin k := ⟨k - 1, by omega⟩
  have hidxne : idx0 ≠ idxLast := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx0, idxLast] at this; omega
  by_cases hconst : ∀ i j : Fin k, v i = v j
  · rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · refine ⟨idxLast, idx0, ?_⟩
      rw [phi2ConfigsFun_const_row hk hconst fun j ↦ (hr j).1]
      simp only [idxLast, hidxne, ↓reduceIte]
      exact ⟨(hr idx0).1.symm ▸ hdiag, (hr idx0).2⟩
    · refine ⟨idx0, idxLast, ?_⟩
      rw [phi2ConfigsFun_const_col hk hconst fun j ↦ (hc j).2]
      simp only [idx0, hidxne.symm, ↓reduceIte]
      exact ⟨(hc idxLast).2, (hc idxLast).1.symm ▸ hdiag⟩
  · rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · obtain ⟨i1, _, hi1⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (v i).2
      obtain ⟨i0, hi0⟩ := exists_lt_sup'_of_nonconst hne v hconst
        fun i j ↦ (hr i).1.trans (hr j).1.symm
      refine ⟨i0, i1, ?_⟩
      rw [phi2ConfigsFun_nonconst_row hk hne hconst fun j ↦ (hr j).1]
      dsimp only; simp only [hi0.ne, hi1.symm, ↓reduceIte]
      exact ⟨(hr i1).1.symm ▸ hdiag, hi0⟩
    · obtain ⟨i1, _, hi1⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (v i).1
      obtain ⟨i0, hi0⟩ := exists_lt_sup'_fst_of_nonconst hne v hconst
        fun i j ↦ (hc i).1.trans (hc j).1.symm
      refine ⟨i0, i1, ?_⟩
      rw [phi2ConfigsFun_nonconst_col hk hne hconst fun j ↦ (hc j).2]
      dsimp only; simp only [hi0.ne, hi1.symm, ↓reduceIte]
      exact ⟨hi0, (hc i1).1.symm ▸ hdiag⟩

/-- The images of `φ₁^k` and `φ₂^k` in `N^k(μ)` are disjoint for `2 ≤ k`. -/
theorem disjoint_range_phi1Configs_phi2Configs (μ : YoungDiagram) {k : ℕ} (hk : 2 ≤ k) :
    Disjoint (Set.range (phi1Configs μ (by omega : 1 ≤ k)))
      (Set.range (phi2Configs μ hk)) := by
  rw [Set.disjoint_left]
  rintro w ⟨p, hp⟩ ⟨q, hq⟩
  have heq : p.1.2 = phi2ConfigsFun hk q.1.1 q.1.2 := by
    have := congrArg Subtype.val (hp.trans hq.symm)
    simpa [phi1Configs_apply, phi2Configs_apply] using this
  obtain ⟨i0, i1, hlt1, hlt2⟩ := exists_lt_lt_phi2ConfigsFun hk q.2
  rw [← heq] at hlt1 hlt2
  have hhook := (mem_hookConfigs.mp (hookConfigs₁_subset μ k p.2)).2
  rcases mem_hook.mp (hhook i0) with h0 | ⟨_, h0r, h0c⟩ | ⟨_, h0c, h0r⟩ <;>
    rcases mem_hook.mp (hhook i1) with h1 | ⟨_, h1r, h1c⟩ | ⟨_, h1c, h1r⟩
  all_goals
    try rw [h0] at hlt1 hlt2
    try rw [h1] at hlt1 hlt2
    omega

/-! ### Equivalence `φ₃^k : H₃^k(μ) ≃ C^k(μ)` -/

/-- Forward map of `φ₃^k` for `1 ≤ k`, swapping the star with the rightmost (row case) or lowest
(column case) labeled cell. -/
def phi3ConfigsFun {k : ℕ} (hk : 1 ≤ k) (u : ℕ × ℕ) (v : Fin k → ℕ × ℕ) :
    (ℕ × ℕ) × (Fin k → ℕ × ℕ) :=
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  if (v ⟨0, hk⟩).1 = u.1 then
    let m := Finset.univ.sup' hne fun i ↦ (v i).2
    ((u.1, m), fun i ↦ if (v i).2 = m then u else v i)
  else
    let m := Finset.univ.sup' hne fun i ↦ (v i).1
    ((m, u.2), fun i ↦ if (v i).1 = m then u else v i)

/-- Explicit formula for `YoungDiagram.phi3ConfigsFun`. -/
theorem phi3ConfigsFun_def {k : ℕ} (hk : 1 ≤ k) (u : ℕ × ℕ) (v : Fin k → ℕ × ℕ) :
    phi3ConfigsFun hk u v =
      let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      if (v ⟨0, hk⟩).1 = u.1 then
        let m := Finset.univ.sup' hne fun i ↦ (v i).2
        ((u.1, m), fun i ↦ if (v i).2 = m then u else v i)
      else
        let m := Finset.univ.sup' hne fun i ↦ (v i).1
        ((m, u.2), fun i ↦ if (v i).1 = m then u else v i) :=
  rfl

/-- Inverse map of `φ₃^k` for `1 ≤ k`, swapping the star with the leftmost (row case) or highest
(column case) labeled cell. -/
def phi3ConfigsInvFun {k : ℕ} (hk : 1 ≤ k) (u : ℕ × ℕ) (v : Fin k → ℕ × ℕ) :
    (ℕ × ℕ) × (Fin k → ℕ × ℕ) :=
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  if u.1 < u.2 then
    let l := Finset.univ.inf' hne fun i ↦ (v i).2
    ((u.1, l), fun i ↦ if (v i).2 = l then u else v i)
  else
    let l := Finset.univ.inf' hne fun i ↦ (v i).1
    ((l, u.2), fun i ↦ if (v i).1 = l then u else v i)

/-- Explicit formula for `YoungDiagram.phi3ConfigsInvFun`. -/
theorem phi3ConfigsInvFun_def {k : ℕ} (hk : 1 ≤ k) (u : ℕ × ℕ) (v : Fin k → ℕ × ℕ) :
    phi3ConfigsInvFun hk u v =
      let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      if u.1 < u.2 then
        let l := Finset.univ.inf' hne fun i ↦ (v i).2
        ((u.1, l), fun i ↦ if (v i).2 = l then u else v i)
      else
        let l := Finset.univ.inf' hne fun i ↦ (v i).1
        ((l, u.2), fun i ↦ if (v i).1 = l then u else v i) :=
  rfl

private theorem phi3ConfigsFun_row {k : ℕ} (hk : 1 ≤ k)
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) {u : ℕ × ℕ} {v : Fin k → ℕ × ℕ}
    (hrow : (v ⟨0, hk⟩).1 = u.1) :
    phi3ConfigsFun hk u v =
      ((u.1, Finset.univ.sup' hne fun i ↦ (v i).2),
        fun i ↦ if (v i).2 = Finset.univ.sup' hne fun j ↦ (v j).2 then u else v i) := by
  dsimp only [phi3ConfigsFun]; simp only [hrow, ↓reduceIte]

private theorem phi3ConfigsFun_col {k : ℕ} (hk : 1 ≤ k)
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) {u : ℕ × ℕ} {v : Fin k → ℕ × ℕ}
    (hcol : (v ⟨0, hk⟩).1 ≠ u.1) :
    phi3ConfigsFun hk u v =
      ((Finset.univ.sup' hne fun i ↦ (v i).1, u.2),
        fun i ↦ if (v i).1 = Finset.univ.sup' hne fun j ↦ (v j).1 then u else v i) := by
  dsimp only [phi3ConfigsFun]; simp only [hcol, ↓reduceIte]

private theorem phi3ConfigsInvFun_lt {k : ℕ} (hk : 1 ≤ k)
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) {u : ℕ × ℕ} {v : Fin k → ℕ × ℕ}
    (hlt : u.1 < u.2) :
    phi3ConfigsInvFun hk u v =
      ((u.1, Finset.univ.inf' hne fun i ↦ (v i).2),
        fun i ↦ if (v i).2 = Finset.univ.inf' hne fun j ↦ (v j).2 then u else v i) := by
  dsimp only [phi3ConfigsInvFun]; simp only [hlt, ↓reduceIte]

private theorem phi3ConfigsInvFun_gt {k : ℕ} (hk : 1 ≤ k)
    (hne : (Finset.univ : Finset (Fin k)).Nonempty) {u : ℕ × ℕ} {v : Fin k → ℕ × ℕ}
    (hgt : ¬ u.1 < u.2) :
    phi3ConfigsInvFun hk u v =
      ((Finset.univ.inf' hne fun i ↦ (v i).1, u.2),
        fun i ↦ if (v i).1 = Finset.univ.inf' hne fun j ↦ (v j).1 then u else v i) := by
  dsimp only [phi3ConfigsInvFun]; simp only [hgt, ↓reduceIte]

/-- `phi3ConfigsFun` maps `H₃^k(μ)` into `C^k(μ)` for `1 ≤ k`. -/
theorem phi3ConfigsFun_mem_contentConfigs {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hp : p ∈ μ.hookConfigs₃ k) :
    phi3ConfigsFun hk p.1 p.2 ∈ μ.contentConfigs k := by
  rcases p with ⟨u, v⟩
  obtain ⟨_, hvm, hcases⟩ := (mem_hookConfigs₃ hk).mp hp
  dsimp only at hvm hcases
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let i0 : Fin k := ⟨0, hk⟩
  rw [mem_contentConfigs]
  rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
  · set m := Finset.univ.sup' hne fun i ↦ (v i).2
    obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (v i).2
    have hm_eq : (u.1, m) = v imax := Prod.ext (hr imax).1.symm himax
    have hu' : (u.1, m) ∈ μ := hm_eq ▸ hvm imax
    have hlt_m : u.2 < m := (hr imax).2.trans_eq himax.symm
    have hlt_diag : u.1 < m := hdiag.trans_lt hlt_m
    dsimp only; rw [phi3ConfigsFun_row hk hne (hr i0).1]
    refine ⟨hu', fun i ↦ ?_⟩
    dsimp only; rw [mem_contentArmLeg_of_lt hu' hlt_diag]; split_ifs with heq
    · exact ⟨rfl, hdiag, hlt_m⟩
    · have hle : (v i).2 ≤ m := Finset.le_sup' (fun j ↦ (v j).2) (Finset.mem_univ i)
      exact ⟨(hr i).1, hdiag.trans (hr i).2.le, lt_of_le_of_ne hle heq⟩
  · set m := Finset.univ.sup' hne fun i ↦ (v i).1
    obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (v i).1
    have hm_eq : (m, u.2) = v imax := Prod.ext himax (hc imax).1.symm
    have hu' : (m, u.2) ∈ μ := hm_eq ▸ hvm imax
    have hlt_m : u.1 < m := (hc imax).2.trans_eq himax.symm
    have hlt_diag : u.2 < m := hdiag.trans_lt hlt_m
    dsimp only; rw [phi3ConfigsFun_col hk hne (hc i0).2.ne']
    refine ⟨hu', fun i ↦ ?_⟩
    dsimp only; rw [mem_contentArmLeg_of_gt hu' hlt_diag]; split_ifs with heq
    · exact ⟨rfl, hdiag, hlt_m⟩
    · have hle : (v i).1 ≤ m := Finset.le_sup' (fun j ↦ (v j).1) (Finset.mem_univ i)
      exact ⟨(hc i).1, hdiag.trans (hc i).2.le, lt_of_le_of_ne hle heq⟩

/-- `phi3ConfigsInvFun` maps `C^k(μ)` into `H₃^k(μ)` for `1 ≤ k`. -/
theorem phi3ConfigsInvFun_mem_hookConfigs₃ {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    {q : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hq : q ∈ μ.contentConfigs k) :
    phi3ConfigsInvFun hk q.1 q.2 ∈ μ.hookConfigs₃ k := by
  rcases q with ⟨u', v'⟩
  obtain ⟨hu', hcal⟩ := mem_contentConfigs.mp hq
  dsimp only at hu' hcal
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let i0 : Fin k := ⟨0, hk⟩
  have hne_diag : u'.1 ≠ u'.2 := fun heq ↦
    Finset.notMem_empty _ ((contentArmLeg_of_diag_eq heq) ▸ hcal i0)
  rw [mem_hookConfigs₃ hk]
  rcases lt_or_gt_of_ne hne_diag with hlt | hgt
  · have hcoord : ∀ i, (v' i).1 = u'.1 ∧ u'.1 ≤ (v' i).2 ∧ (v' i).2 < u'.2 :=
      fun i ↦ (mem_contentArmLeg_of_lt hu' hlt).mp (hcal i)
    set l := Finset.univ.inf' hne fun i ↦ (v' i).2
    obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne fun i ↦ (v' i).2
    have hl_eq : (u'.1, l) = v' imin := Prod.ext (hcoord imin).1.symm himin
    have hu : (u'.1, l) ∈ μ := hl_eq ▸ contentArmLeg_subset_cells μ u' (hcal imin)
    have hl_lt : l < u'.2 := by dsimp only [l]; rw [himin]; exact (hcoord imin).2.2
    have hdiag : u'.1 ≤ l := Finset.le_inf' hne _ fun i _ ↦ (hcoord i).2.1
    dsimp only; rw [phi3ConfigsInvFun_lt hk hne hlt]
    refine ⟨hu, fun i ↦ ?_, Or.inl ⟨fun i ↦ ?_, hdiag⟩⟩
    · dsimp only; split_ifs; exacts [hu', contentArmLeg_subset_cells μ u' (hcal i)]
    · dsimp only; split_ifs with heq
      · exact ⟨rfl, hl_lt⟩
      · have hle : l ≤ (v' i).2 := Finset.inf'_le (fun j ↦ (v' j).2) (Finset.mem_univ i)
        exact ⟨(hcoord i).1, lt_of_le_of_ne hle (Ne.symm heq)⟩
  · have hcoord : ∀ i, (v' i).2 = u'.2 ∧ u'.2 ≤ (v' i).1 ∧ (v' i).1 < u'.1 :=
      fun i ↦ (mem_contentArmLeg_of_gt hu' hgt).mp (hcal i)
    set l := Finset.univ.inf' hne fun i ↦ (v' i).1
    obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne fun i ↦ (v' i).1
    have hl_eq : (l, u'.2) = v' imin := Prod.ext himin (hcoord imin).1.symm
    have hu : (l, u'.2) ∈ μ := hl_eq ▸ contentArmLeg_subset_cells μ u' (hcal imin)
    have hl_lt : l < u'.1 := by dsimp only [l]; rw [himin]; exact (hcoord imin).2.2
    have hdiag : u'.2 ≤ l := Finset.le_inf' hne _ fun i _ ↦ (hcoord i).2.1
    dsimp only; rw [phi3ConfigsInvFun_gt hk hne (not_lt_of_gt hgt)]
    refine ⟨hu, fun i ↦ ?_, Or.inr ⟨fun i ↦ ?_, hdiag⟩⟩
    · dsimp only; split_ifs; exacts [hu', contentArmLeg_subset_cells μ u' (hcal i)]
    · dsimp only; split_ifs with heq
      · exact ⟨rfl, hl_lt⟩
      · have hle : l ≤ (v' i).1 := Finset.inf'_le (fun j ↦ (v' j).1) (Finset.mem_univ i)
        exact ⟨(hcoord i).1, lt_of_le_of_ne hle (Ne.symm heq)⟩

/-- Left inverse identity for `φ₃^k` on `H₃^k(μ)`. -/
theorem phi3ConfigsInvFun_phi3ConfigsFun {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hp : p ∈ μ.hookConfigs₃ k) :
    phi3ConfigsInvFun hk (phi3ConfigsFun hk p.1 p.2).1 (phi3ConfigsFun hk p.1 p.2).2 = p := by
  rcases p with ⟨u, v⟩
  obtain ⟨_, _, hcases⟩ := (mem_hookConfigs₃ hk).mp hp
  dsimp only at hcases
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let i0 : Fin k := ⟨0, hk⟩
  rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
  · set m := Finset.univ.sup' hne fun i ↦ (v i).2
    obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (v i).2
    have hlt : u.1 < m := hdiag.trans_lt ((hr imax).2.trans_eq himax.symm)
    have hinf : (Finset.univ.inf' hne fun i ↦ (if (v i).2 = m then u else v i).2) = u.2 :=
      nat_inf'_eq hne _ u.2
        (fun i ↦ by split_ifs; exacts [le_rfl, (hr i).2.le])
        ⟨imax, by simp only [m, himax, ↓reduceIte]⟩
    rw [phi3ConfigsFun_row hk hne (hr i0).1, phi3ConfigsInvFun_lt hk hne hlt]
    dsimp only; rw [hinf]; refine Prod.ext rfl (funext fun i ↦ ?_)
    by_cases h1 : (v i).2 = m
    · simp only [m, h1, ↓reduceIte]; exact Prod.ext (hr i).1.symm h1.symm
    · simp only [m, h1, (hr i).2.ne', ↓reduceIte]
  · set m := Finset.univ.sup' hne fun i ↦ (v i).1
    obtain ⟨imax, _, himax⟩ := Finset.exists_mem_eq_sup' hne fun i ↦ (v i).1
    have hlt : u.2 < m := hdiag.trans_lt ((hc imax).2.trans_eq himax.symm)
    have hinf : (Finset.univ.inf' hne fun i ↦ (if (v i).1 = m then u else v i).1) = u.1 :=
      nat_inf'_eq hne _ u.1
        (fun i ↦ by split_ifs; exacts [le_rfl, (hc i).2.le])
        ⟨imax, by simp only [m, himax, ↓reduceIte]⟩
    rw [phi3ConfigsFun_col hk hne (hc i0).2.ne', phi3ConfigsInvFun_gt hk hne (not_lt_of_gt hlt)]
    dsimp only; rw [hinf]; refine Prod.ext rfl (funext fun i ↦ ?_)
    by_cases h1 : (v i).1 = m
    · simp only [m, h1, ↓reduceIte]; exact Prod.ext h1.symm (hc i).1.symm
    · simp only [m, h1, (hc i).2.ne', ↓reduceIte]

/-- Right inverse identity for `φ₃^k` on `C^k(μ)`. -/
theorem phi3ConfigsFun_phi3ConfigsInvFun {μ : YoungDiagram} {k : ℕ} (hk : 1 ≤ k)
    {q : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hq : q ∈ μ.contentConfigs k) :
    phi3ConfigsFun hk (phi3ConfigsInvFun hk q.1 q.2).1
      (phi3ConfigsInvFun hk q.1 q.2).2 = q := by
  rcases q with ⟨u', v'⟩
  obtain ⟨hu', hcal⟩ := mem_contentConfigs.mp hq
  dsimp only at hu' hcal
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let i0 : Fin k := ⟨0, hk⟩
  have hne_diag : u'.1 ≠ u'.2 := fun heq ↦
    Finset.notMem_empty _ ((contentArmLeg_of_diag_eq heq) ▸ hcal i0)
  rcases lt_or_gt_of_ne hne_diag with hlt | hgt
  · have hcoord : ∀ i, (v' i).1 = u'.1 ∧ u'.1 ≤ (v' i).2 ∧ (v' i).2 < u'.2 :=
      fun i ↦ (mem_contentArmLeg_of_lt hu' hlt).mp (hcal i)
    set l := Finset.univ.inf' hne fun i ↦ (v' i).2
    obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne fun i ↦ (v' i).2
    have hrow : (if (v' i0).2 = l then u' else v' i0).1 = u'.1 := by
      split_ifs <;> simp [(hcoord i0).1]
    have hsup : (Finset.univ.sup' hne fun i ↦ (if (v' i).2 = l then u' else v' i).2) = u'.2 :=
      nat_sup'_eq hne _ u'.2
        (fun i ↦ by split_ifs; exacts [le_rfl, (hcoord i).2.2.le])
        ⟨imin, by simp only [l, himin, ↓reduceIte]⟩
    rw [phi3ConfigsInvFun_lt hk hne hlt, phi3ConfigsFun_row hk hne hrow]
    dsimp only; rw [hsup]; refine Prod.ext rfl (funext fun i ↦ ?_)
    by_cases h1 : (v' i).2 = l
    · simp only [l, h1, ↓reduceIte]; exact Prod.ext (hcoord i).1.symm h1.symm
    · simp only [l, h1, (hcoord i).2.2.ne, ↓reduceIte]
  · have hcoord : ∀ i, (v' i).2 = u'.2 ∧ u'.2 ≤ (v' i).1 ∧ (v' i).1 < u'.1 :=
      fun i ↦ (mem_contentArmLeg_of_gt hu' hgt).mp (hcal i)
    set l := Finset.univ.inf' hne fun i ↦ (v' i).1
    obtain ⟨imin, _, himin⟩ := Finset.exists_mem_eq_inf' hne fun i ↦ (v' i).1
    have hrow_false : (if (v' i0).1 = l then u' else v' i0).1 ≠ l := by
      split_ifs with h0
      · have := (hcoord imin).2.2; omega
      · exact h0
    have hsup : (Finset.univ.sup' hne fun i ↦ (if (v' i).1 = l then u' else v' i).1) = u'.1 :=
      nat_sup'_eq hne _ u'.1
        (fun i ↦ by split_ifs; exacts [le_rfl, (hcoord i).2.2.le])
        ⟨imin, by simp only [l, himin, ↓reduceIte]⟩
    rw [phi3ConfigsInvFun_gt hk hne (not_lt_of_gt hgt), phi3ConfigsFun_col hk hne hrow_false]
    dsimp only; rw [hsup]; refine Prod.ext rfl (funext fun i ↦ ?_)
    by_cases h1 : (v' i).1 = l
    · simp only [l, h1, ↓reduceIte]; exact Prod.ext h1.symm (hcoord i).1.symm
    · simp only [l, h1, (hcoord i).2.2.ne, ↓reduceIte]

/-- Bijection `φ₃^k : H₃^k(μ) ≃ C^k(μ)` for `1 ≤ k`, swapping the leftmost/highest labeled
cell (including the star) with the rightmost/lowest labeled cell. -/
def phi3ConfigsEquiv (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k) :
    ↥(μ.hookConfigs₃ k) ≃ ↥(μ.contentConfigs k) where
  toFun p := ⟨phi3ConfigsFun hk p.1.1 p.1.2, phi3ConfigsFun_mem_contentConfigs hk p.2⟩
  invFun q := ⟨phi3ConfigsInvFun hk q.1.1 q.1.2, phi3ConfigsInvFun_mem_hookConfigs₃ hk q.2⟩
  left_inv p := Subtype.ext (phi3ConfigsInvFun_phi3ConfigsFun hk p.2)
  right_inv q := Subtype.ext (phi3ConfigsFun_phi3ConfigsInvFun hk q.2)

/-- Underlying configuration of `phi3ConfigsEquiv μ hk p`. -/
@[simp]
theorem phi3ConfigsEquiv_apply (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k)
    (p : ↥(μ.hookConfigs₃ k)) :
    (phi3ConfigsEquiv μ hk p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)) = phi3ConfigsFun hk p.1.1 p.1.2 := rfl

/-- Underlying configuration of `(phi3ConfigsEquiv μ hk).symm q`. -/
@[simp]
theorem phi3ConfigsEquiv_symm_apply (μ : YoungDiagram) {k : ℕ} (hk : 1 ≤ k)
    (q : ↥(μ.contentConfigs k)) :
    ((phi3ConfigsEquiv μ hk).symm q : (ℕ × ℕ) × (Fin k → ℕ × ℕ)) =
      phi3ConfigsInvFun hk q.1.1 q.1.2 := rfl

/-! ### Combined embedding `H^k(μ) ↪ N^k(μ) ⊕ C^k(μ)` and higher-power proposition (`k ≥ 3`) -/

/-- Combined injection `H^k(μ) ↪ N^k(μ) ⊕ C^k(μ)` for `2 ≤ k`, assembling `φ₁^k`, `φ₂^k`,
and `φ₃^k` over the partition `H^k(μ) = H₁^k(μ) ⊔ H₂^k(μ) ⊔ H₃^k(μ)`. -/
def hookConfigsEmbedding (μ : YoungDiagram) {k : ℕ} (hk : 2 ≤ k) :
    ↥(μ.hookConfigs k) ↪ ↥(μ.cellConfigs k) ⊕ ↥(μ.contentConfigs k) where
  toFun p :=
    if hp1 : p.1 ∈ μ.hookConfigs₁ k then
      Sum.inl (phi1Configs μ (by omega) ⟨p.1, hp1⟩)
    else if hp2 : p.1 ∈ μ.hookConfigs₂ k then
      Sum.inl (phi2Configs μ hk ⟨p.1, hp2⟩)
    else
      have hp3 : p.1 ∈ μ.hookConfigs₃ k := by
        rw [hookConfigs₃_def, Finset.mem_sdiff, Finset.mem_union]
        exact ⟨p.2, not_or.mpr ⟨hp1, hp2⟩⟩
      Sum.inr (phi3ConfigsEquiv μ (by omega) ⟨p.1, hp3⟩)
  inj' p q hpq := by
    dsimp only at hpq
    by_cases hp1 : p.1 ∈ μ.hookConfigs₁ k <;> by_cases hq1 : q.1 ∈ μ.hookConfigs₁ k
    · simp only [hp1, hq1, ↓reduceDIte] at hpq
      have h : (⟨p.1, hp1⟩ : ↥(μ.hookConfigs₁ k)) = ⟨q.1, hq1⟩ :=
        (phi1Configs μ (by omega)).injective (Sum.inl.inj hpq)
      exact Subtype.ext (congrArg (fun x : ↥(μ.hookConfigs₁ k) ↦ x.1) h)
    · by_cases hq2 : q.1 ∈ μ.hookConfigs₂ k
      · simp only [hp1, hq1, hq2, ↓reduceDIte] at hpq
        exact False.elim (Set.disjoint_left.mp (disjoint_range_phi1Configs_phi2Configs μ hk)
          ⟨⟨p.1, hp1⟩, rfl⟩ ⟨⟨q.1, hq2⟩, (Sum.inl.inj hpq).symm⟩)
      · simp only [hp1, hq1, hq2, ↓reduceDIte] at hpq; cases hpq
    · by_cases hp2 : p.1 ∈ μ.hookConfigs₂ k
      · simp only [hp1, hp2, hq1, ↓reduceDIte] at hpq
        exact False.elim (Set.disjoint_left.mp (disjoint_range_phi1Configs_phi2Configs μ hk)
          ⟨⟨q.1, hq1⟩, rfl⟩ ⟨⟨p.1, hp2⟩, Sum.inl.inj hpq⟩)
      · simp only [hp1, hp2, hq1, ↓reduceDIte] at hpq; cases hpq
    · by_cases hp2 : p.1 ∈ μ.hookConfigs₂ k <;> by_cases hq2 : q.1 ∈ μ.hookConfigs₂ k
      · simp only [hp1, hp2, hq1, hq2, ↓reduceDIte] at hpq
        have h : (⟨p.1, hp2⟩ : ↥(μ.hookConfigs₂ k)) = ⟨q.1, hq2⟩ :=
          (phi2Configs μ hk).injective (Sum.inl.inj hpq)
        exact Subtype.ext (congrArg (fun x : ↥(μ.hookConfigs₂ k) ↦ x.1) h)
      · simp only [hp1, hp2, hq1, hq2, ↓reduceDIte] at hpq; cases hpq
      · simp only [hp1, hp2, hq1, hq2, ↓reduceDIte] at hpq; cases hpq
      · simp only [hp1, hp2, hq1, hq2, ↓reduceDIte] at hpq
        have h : (⟨p.1, _⟩ : ↥(μ.hookConfigs₃ k)) = ⟨q.1, _⟩ :=
          (phi3ConfigsEquiv μ (by omega)).injective (Sum.inr.inj hpq)
        exact Subtype.ext (congrArg (fun x : ↥(μ.hookConfigs₃ k) ↦ x.1) h)

/-- Piecewise formula for `YoungDiagram.hookConfigsEmbedding`. -/
@[simp]
theorem hookConfigsEmbedding_apply (μ : YoungDiagram) {k : ℕ} (hk : 2 ≤ k)
    (p : ↥(μ.hookConfigs k)) :
    hookConfigsEmbedding μ hk p =
      if hp1 : p.1 ∈ μ.hookConfigs₁ k then
        Sum.inl (phi1Configs μ (by omega) ⟨p.1, hp1⟩)
      else if hp2 : p.1 ∈ μ.hookConfigs₂ k then
        Sum.inl (phi2Configs μ hk ⟨p.1, hp2⟩)
      else
        Sum.inr (phi3ConfigsEquiv μ (by omega) ⟨p.1, by
          rw [hookConfigs₃_def, Finset.mem_sdiff, Finset.mem_union]
          exact ⟨p.2, not_or.mpr ⟨hp1, hp2⟩⟩⟩) := rfl

/-- When `μ` is a hook diagram and `2 ≤ k`, `hookConfigsEmbedding μ hk` is surjective. -/
theorem surjective_hookConfigsEmbedding_of_isHookDiagram {μ : YoungDiagram} {k : ℕ} (hk : 2 ≤ k)
    (hμ : μ.IsHookDiagram) :
    Function.Surjective (hookConfigsEmbedding μ hk) := by
  rintro (v | w)
  · obtain ⟨⟨p, hp1⟩, hpv⟩ := surjective_phi1Configs_of_isHookDiagram (by omega : 1 ≤ k) hμ v
    refine ⟨⟨p, hookConfigs₁_subset μ k hp1⟩, ?_⟩
    rw [hookConfigsEmbedding_apply]; simp only [hp1, ↓reduceDIte, hpv]
  · obtain ⟨⟨p, hp3⟩, hpw⟩ := (phi3ConfigsEquiv μ (by omega : 1 ≤ k)).surjective w
    have hnot1 : p ∉ μ.hookConfigs₁ k :=
      Finset.disjoint_right.mp (disjoint_hookConfigs₁_hookConfigs₃ μ k) hp3
    have hnot2 : p ∉ μ.hookConfigs₂ k := by
      rw [hookConfigs₂_eq_empty_of_isHookDiagram (by omega : 1 ≤ k) hμ]
      exact Finset.notMem_empty p
    refine ⟨⟨p, hookConfigs₃_subset μ k hp3⟩, ?_⟩
    rw [hookConfigsEmbedding_apply]; simp only [hnot1, hnot2, ↓reduceDIte, hpw]

private theorem phi2ConfigsFun_at_one_ne_zero_zero {μ : YoungDiagram} {k : ℕ} (hk : 3 ≤ k)
    {p : (ℕ × ℕ) × (Fin k → ℕ × ℕ)} (hp : p ∈ μ.hookConfigs₂ k) :
    phi2ConfigsFun (by omega : 2 ≤ k) p.1 p.2 ⟨1, by omega⟩ ≠ (0, 0) := by
  rcases p with ⟨u, v⟩
  obtain ⟨_, _, hcases⟩ := (mem_hookConfigs₂ (by omega : 1 ≤ k)).mp hp
  dsimp only at hcases
  let hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let idx1 : Fin k := ⟨1, by omega⟩
  change phi2ConfigsFun (by omega : 2 ≤ k) u v idx1 ≠ (0, 0)
  have h1ne0 : idx1 ≠ ⟨0, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx1] at this; omega
  have h1neLast : idx1 ≠ ⟨k - 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp [idx1] at this; omega
  by_cases hconst : ∀ i j : Fin k, v i = v j
  · rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · rw [phi2ConfigsFun_const_row (by omega) hconst fun j ↦ (hr j).1]
      dsimp only; simp only [h1neLast, ↓reduceIte]
      intro heq; have h1 := congrArg Prod.fst heq; have h2 := (hr idx1).1; dsimp only at h1; omega
    · rw [phi2ConfigsFun_const_col (by omega) hconst fun j ↦ (hc j).2]
      dsimp only; simp only [h1ne0, ↓reduceIte]
      intro heq; have h1 := congrArg Prod.snd heq; have h2 := (hc idx1).1; dsimp only at h1; omega
  · rcases hcases with ⟨hr, hdiag⟩ | ⟨hc, hdiag⟩
    · rw [phi2ConfigsFun_nonconst_row (by omega) hne hconst fun j ↦ (hr j).1]
      dsimp only; split_ifs <;> intro heq
      · have h1 := congrArg Prod.fst heq; have h2 := (hr idx1).1; dsimp only at h1; omega
      · have h1 := congrArg Prod.snd heq; have h2 := (hr idx1).2; dsimp only at h1; omega
    · rw [phi2ConfigsFun_nonconst_col (by omega) hne hconst fun j ↦ (hc j).2]
      dsimp only; split_ifs <;> intro heq
      · have h1 := congrArg Prod.snd heq; have h2 := (hc idx1).1; dsimp only at h1; omega
      · have h1 := congrArg Prod.fst heq; have h2 := (hc idx1).2; dsimp only at h1; omega

/-- When `μ` is not a hook diagram and `3 ≤ k`, the configuration having label `1` (index `1`) at
`(0, 0)` and all other labels at `(1, 1)` lies in `N^k(μ)` outside the image of
`hookConfigsEmbedding μ (by omega)`. -/
theorem not_mem_range_hookConfigsEmbedding_of_not_isHookDiagram {μ : YoungDiagram} {k : ℕ}
    (hk : 3 ≤ k) (hnot : ¬ μ.IsHookDiagram) :
    ∃ x : ↥(μ.cellConfigs k) ⊕ ↥(μ.contentConfigs k),
      x ∉ Set.range (hookConfigsEmbedding μ (by omega : 2 ≤ k)) := by
  have h11 : (1, 1) ∈ μ := not_not.mp ((not_congr (isHookDiagram_def μ)).mp hnot)
  have h00 : (0, 0) ∈ μ := μ.up_left_mem (Nat.zero_le 1) (Nat.zero_le 1) h11
  let idx0 : Fin k := ⟨0, by omega⟩
  let idx1 : Fin k := ⟨1, by omega⟩
  let v : Fin k → ℕ × ℕ := fun i ↦ if i = idx1 then (0, 0) else (1, 1)
  have hv : v ∈ μ.cellConfigs k := mem_cellConfigs.mpr fun i ↦ by
    dsimp only [v]; split_ifs <;> assumption
  refine ⟨Sum.inl ⟨v, hv⟩, ?_⟩
  rintro ⟨⟨p, hp⟩, heq⟩
  rw [hookConfigsEmbedding_apply] at heq
  split_ifs at heq with hp1 hp2
  · have hveq : p.2 = v := by
      simpa [phi1Configs_apply] using congrArg Subtype.val (Sum.inl.inj heq)
    have hhook := (mem_hookConfigs.mp hp).2
    have h00h : (0, 0) ∈ μ.hook p.1 := by
      have hv1 : v idx1 = (0, 0) := by simp only [v, ↓reduceIte]
      rw [← hv1, ← hveq]; exact hhook idx1
    have hp1_eq : p.1 = (0, 0) := by
      rcases mem_hook.mp h00h with heq0 | ⟨_, _, hc⟩ | ⟨_, _, hr⟩
      · exact heq0.symm
      · have hlt : p.1.2 < 0 := hc; omega
      · have hlt : p.1.1 < 0 := hr; omega
    have h11h : (1, 1) ∈ μ.hook (0, 0) := by
      have hne01 : idx0 ≠ idx1 := fun h ↦ by
        have := congrArg Fin.val h; dsimp [idx0, idx1] at this; omega
      have hv0 : v idx0 = (1, 1) := by simp only [v, hne01, ↓reduceIte]
      rw [← hp1_eq, ← hv0, ← hveq]; exact hhook idx0
    rcases mem_hook.mp h11h with heq1 | ⟨_, hr, _⟩ | ⟨_, hc, _⟩
    · cases heq1
    · exact absurd hr (by decide)
    · exact absurd hc (by decide)
  · have hveq : phi2ConfigsFun (by omega : 2 ≤ k) p.1 p.2 = v := by
      simpa [phi2Configs_apply] using congrArg Subtype.val (Sum.inl.inj heq)
    exact phi2ConfigsFun_at_one_ne_zero_zero hk hp2 (by rw [hveq]; simp [v, idx1])

/-- For every Young diagram `μ` and every `k ≥ 2`,
`∑ u ∈ μ.cells, μ.hookLength u ^ k ≤ μ.card ^ k + ∑ u ∈ μ.cells, |cellContent u| ^ k`. -/
theorem sum_hookLength_pow_le {μ : YoungDiagram} {k : ℕ} (hk : 2 ≤ k) :
    ∑ u ∈ μ.cells, μ.hookLength u ^ k ≤
      μ.card ^ k + ∑ u ∈ μ.cells, (cellContent u).natAbs ^ k := by
  have hcard := Fintype.card_le_of_embedding (hookConfigsEmbedding μ hk)
  simpa only [Fintype.card_coe, Fintype.card_sum, card_hookConfigs, card_cellConfigs,
    card_contentConfigs] using hcard

/-- For every Young diagram `μ` and every `k ≥ 3`, equality
`∑ u ∈ μ.cells, μ.hookLength u ^ k = μ.card ^ k + ∑ u ∈ μ.cells, |cellContent u| ^ k`
holds if and only if `μ` is a hook diagram. -/
theorem sum_hookLength_pow_eq_iff_isHookDiagram {μ : YoungDiagram} {k : ℕ} (hk : 3 ≤ k) :
    (∑ u ∈ μ.cells, μ.hookLength u ^ k =
      μ.card ^ k + ∑ u ∈ μ.cells, (cellContent u).natAbs ^ k) ↔ μ.IsHookDiagram := by
  constructor
  · intro heq
    by_contra hnot
    obtain ⟨x, hx⟩ := not_mem_range_hookConfigsEmbedding_of_not_isHookDiagram hk hnot
    have hlt : Fintype.card ↥(μ.hookConfigs k) <
        Fintype.card (↥(μ.cellConfigs k) ⊕ ↥(μ.contentConfigs k)) :=
      Fintype.card_lt_of_injective_of_notMem (hookConfigsEmbedding μ (by omega))
        (hookConfigsEmbedding μ (by omega)).injective hx
    simp only [Fintype.card_coe, Fintype.card_sum, card_hookConfigs, card_cellConfigs,
      card_contentConfigs] at hlt
    omega
  · intro hμ
    have hbij : Function.Bijective (hookConfigsEmbedding μ (by omega : 2 ≤ k)) :=
      ⟨(hookConfigsEmbedding μ (by omega)).injective,
        surjective_hookConfigsEmbedding_of_isHookDiagram (by omega) hμ⟩
    have hcard := Fintype.card_of_bijective hbij
    simpa only [Fintype.card_coe, Fintype.card_sum, card_hookConfigs, card_cellConfigs,
      card_contentConfigs] using hcard

/-! ### Map `ψ¹ : N¹(μ) ⊕ C¹(μ) ↪ H¹(μ)` and lower-power proposition (`k = 1`) -/

/-- Injection `ψ¹ : N¹(μ) ⊕ C¹(μ) ↪ H¹(μ)` mapping `v ∈ N¹(μ)` to `(v 0, fun _ ↦ v 0)` and
`(u, v) ∈ C¹(μ)` to `(v 0, fun _ ↦ u)`. -/
def psi1Embedding (μ : YoungDiagram) :
    ↥(μ.cellConfigs 1) ⊕ ↥(μ.contentConfigs 1) ↪ ↥(μ.hookConfigs 1) where
  toFun
    | Sum.inl ⟨v, hv⟩ =>
      ⟨(v 0, fun _ ↦ v 0),
        mem_hookConfigs.mpr ⟨mem_cellConfigs.mp hv 0, fun _ ↦ mem_hook_self⟩⟩
    | Sum.inr ⟨⟨u, v⟩, huv⟩ =>
      ⟨(v 0, fun _ ↦ u), by
        obtain ⟨hu, hcal⟩ := mem_contentConfigs.mp huv
        have h0 := hcal 0
        rw [mem_contentArmLeg] at h0
        refine mem_hookConfigs.mpr ⟨h0.1, fun _ ↦ mem_hook.mpr ?_⟩
        rcases h0.2.2 with ⟨hr, hc⟩ | ⟨hc, hr⟩
        · exact Or.inr (Or.inl ⟨hu, hr.symm, hc⟩)
        · exact Or.inr (Or.inr ⟨hu, hc.symm, hr⟩)⟩
  inj' a b hab := by
    rcases a with ⟨v1, hv1⟩ | ⟨⟨u1, v1⟩, huv1⟩ <;>
      rcases b with ⟨v2, hv2⟩ | ⟨⟨u2, v2⟩, huv2⟩
    · have h0 : v1 0 = v2 0 := congrArg (fun p ↦ p.1.1) hab
      exact congrArg Sum.inl (Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact h0))
    · exfalso
      have h1 : v1 0 = v2 0 := congrArg (fun p ↦ p.1.1) hab
      have h2 : v1 0 = u2 := congrArg (fun p ↦ p.1.2 0) hab
      have hvu : v2 0 = u2 := h1.symm.trans h2
      have h0 := (mem_contentConfigs.mp huv2).2 0
      dsimp only at h0
      rw [mem_contentArmLeg, hvu] at h0
      rcases h0.2.2 with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
    · exfalso
      have h1 : v1 0 = v2 0 := congrArg (fun p ↦ p.1.1) hab
      have h2 : u1 = v2 0 := congrArg (fun p ↦ p.1.2 0) hab
      have hvu : v1 0 = u1 := h1.trans h2.symm
      have h0 := (mem_contentConfigs.mp huv1).2 0
      dsimp only at h0
      rw [mem_contentArmLeg, ← hvu] at h0
      rcases h0.2.2 with ⟨_, hlt⟩ | ⟨_, hlt⟩ <;> omega
    · have h0 : v1 0 = v2 0 := congrArg (fun p ↦ p.1.1) hab
      have hu : u1 = u2 := congrArg (fun p ↦ p.1.2 0) hab
      refine congrArg Sum.inr (Subtype.ext (Prod.ext hu (funext fun i ↦ ?_)))
      rw [Fin.eq_zero i]; exact h0

/-- Image of a cell configuration under `psi1Embedding μ`. -/
@[simp]
theorem psi1Embedding_inl (μ : YoungDiagram) (v : ↥(μ.cellConfigs 1)) :
    (psi1Embedding μ (Sum.inl v) : (ℕ × ℕ) × (Fin 1 → ℕ × ℕ)) = (v.1 0, fun _ ↦ v.1 0) := rfl

/-- Image of a content configuration under `psi1Embedding μ`. -/
@[simp]
theorem psi1Embedding_inr (μ : YoungDiagram) (p : ↥(μ.contentConfigs 1)) :
    (psi1Embedding μ (Sum.inr p) : (ℕ × ℕ) × (Fin 1 → ℕ × ℕ)) = (p.1.2 0, fun _ ↦ p.1.1) := rfl

/-- Characterization of the image of `ψ¹`: a configuration `p ∈ H¹(μ)` lies in the range of `ψ¹`
if and only if the starred cell and the labeled cell lie in the same diagonal hook. -/
theorem mem_range_psi1Embedding {μ : YoungDiagram} {p : ↥(μ.hookConfigs 1)} :
    p ∈ Set.range (psi1Embedding μ) ↔ diagIdx p.1.1 = diagIdx (p.1.2 0) := by
  constructor
  · rintro ⟨a, rfl⟩
    rcases a with ⟨v, hv⟩ | ⟨⟨u, v⟩, huv⟩
    · rfl
    · have h0 := (mem_contentConfigs.mp huv).2 0
      exact (mem_contentArmLeg.mp h0).2.1
  · intro hdiag
    rcases p with ⟨⟨u, v⟩, hp⟩
    obtain ⟨hu, hhook⟩ := mem_hookConfigs.mp hp
    rcases mem_hook.mp (hhook 0) with heq | ⟨_, hr, hc⟩ | ⟨_, hc, hr⟩
    · have hv : v ∈ μ.cellConfigs 1 := mem_cellConfigs.mpr fun i ↦ by
        rw [Fin.eq_zero i]; exact hook_subset_cells hu (hhook 0)
      exact ⟨Sum.inl ⟨v, hv⟩,
        Subtype.ext (Prod.ext heq (funext fun i ↦ by rw [Fin.eq_zero i]; rfl))⟩
    · have hcal : u ∈ μ.contentArmLeg (v 0) :=
        mem_contentArmLeg.mpr ⟨hu, hdiag, Or.inl ⟨hr.symm, hc⟩⟩
      have huv : (v 0, fun _ : Fin 1 ↦ u) ∈ μ.contentConfigs 1 :=
        mem_contentConfigs.mpr ⟨hook_subset_cells hu (hhook 0), fun _ ↦ hcal⟩
      exact ⟨Sum.inr ⟨(v 0, fun _ ↦ u), huv⟩,
        Subtype.ext (Prod.ext rfl (funext fun i ↦ by rw [Fin.eq_zero i]; rfl))⟩
    · have hcal : u ∈ μ.contentArmLeg (v 0) :=
        mem_contentArmLeg.mpr ⟨hu, hdiag, Or.inr ⟨hc.symm, hr⟩⟩
      have huv : (v 0, fun _ : Fin 1 ↦ u) ∈ μ.contentConfigs 1 :=
        mem_contentConfigs.mpr ⟨hook_subset_cells hu (hhook 0), fun _ ↦ hcal⟩
      exact ⟨Sum.inr ⟨(v 0, fun _ ↦ u), huv⟩,
        Subtype.ext (Prod.ext rfl (funext fun i ↦ by rw [Fin.eq_zero i]; rfl))⟩

/-- `ψ¹ : N¹(μ) ⊕ C¹(μ) ↪ H¹(μ)` is surjective if and only if `μ` is a hook diagram. -/
theorem surjective_psi1Embedding_iff_isHookDiagram (μ : YoungDiagram) :
    Function.Surjective (psi1Embedding μ) ↔ μ.IsHookDiagram := by
  constructor
  · intro hsurj
    by_contra hnot
    have h11 : (1, 1) ∈ μ := not_not.mp ((not_congr (isHookDiagram_def μ)).mp hnot)
    have h01 : (0, 1) ∈ μ := μ.up_left_mem (Nat.zero_le 1) le_rfl h11
    have hp : ((0, 1), fun _ : Fin 1 ↦ (1, 1)) ∈ μ.hookConfigs 1 :=
      mem_hookConfigs.mpr ⟨h01, fun _ ↦ mem_hook.mpr (Or.inr (Or.inr ⟨h11, rfl, Nat.zero_lt_one⟩))⟩
    obtain ⟨a, ha⟩ := hsurj ⟨((0, 1), fun _ ↦ (1, 1)), hp⟩
    have hdiag := mem_range_psi1Embedding.mp ⟨a, ha⟩
    simp only [diagIdx_mk] at hdiag
    omega
  · intro hμ p
    apply mem_range_psi1Embedding.mpr
    obtain ⟨hu, hhook⟩ := mem_hookConfigs.mp p.2
    have h00u : diagIdx p.1.1 = 0 := by
      rcases isHookDiagram_iff_forall.mp hμ p.1.1 hu with h0 | h0 <;> simp [diagIdx_def, h0]
    have h00v : diagIdx (p.1.2 0) = 0 := by
      rcases isHookDiagram_iff_forall.mp hμ (p.1.2 0) (hook_subset_cells hu (hhook 0)) with
        h0 | h0 <;> simp [diagIdx_def, h0]
    exact h00u.trans h00v.symm

/-- For every Young diagram `μ`,
`μ.card + ∑ u ∈ μ.cells, |cellContent u| ≤ ∑ u ∈ μ.cells, μ.hookLength u`. -/
theorem le_sum_hookLength (μ : YoungDiagram) :
    μ.card + ∑ u ∈ μ.cells, (cellContent u).natAbs ≤ ∑ u ∈ μ.cells, μ.hookLength u := by
  have hcard := Fintype.card_le_of_embedding (psi1Embedding μ)
  simpa only [Fintype.card_coe, Fintype.card_sum, card_cellConfigs, card_contentConfigs,
    card_hookConfigs, pow_one] using hcard

/-- For every Young diagram `μ`, equality
`∑ u ∈ μ.cells, μ.hookLength u = μ.card + ∑ u ∈ μ.cells, |cellContent u|`
holds if and only if `μ` is a hook diagram. -/
theorem sum_hookLength_eq_iff_isHookDiagram (μ : YoungDiagram) :
    (∑ u ∈ μ.cells, μ.hookLength u = μ.card + ∑ u ∈ μ.cells, (cellContent u).natAbs) ↔
      μ.IsHookDiagram := by
  constructor
  · intro heq
    by_contra hnot
    have hnsurj : ¬ Function.Surjective (psi1Embedding μ) :=
      (surjective_psi1Embedding_iff_isHookDiagram μ).not.mpr hnot
    obtain ⟨x, hx⟩ : ∃ x, x ∉ Set.range (psi1Embedding μ) := by
      by_contra hall; push Not at hall; exact hnsurj (fun y ↦ hall y)
    have hlt : Fintype.card (↥(μ.cellConfigs 1) ⊕ ↥(μ.contentConfigs 1)) <
        Fintype.card ↥(μ.hookConfigs 1) :=
      Fintype.card_lt_of_injective_of_notMem (psi1Embedding μ) (psi1Embedding μ).injective hx
    simp only [Fintype.card_coe, Fintype.card_sum, card_cellConfigs, card_contentConfigs,
      card_hookConfigs, pow_one] at hlt
    omega
  · intro hμ
    have hbij : Function.Bijective (psi1Embedding μ) :=
      ⟨(psi1Embedding μ).injective, (surjective_psi1Embedding_iff_isHookDiagram μ).mpr hμ⟩
    have hcard := (Fintype.card_of_bijective hbij).symm
    simpa only [Fintype.card_coe, Fintype.card_sum, card_cellConfigs, card_contentConfigs,
      card_hookConfigs, pow_one] using hcard

end YoungDiagram

namespace Nat.Partition

/-! ### Partition forms of the higher- and lower-power results -/

/-- For any partition `lam : n.Partition` and `k ≥ 2`, the sum of `k`-th powers of hook lengths
is at most `n ^ k` plus the sum of `k`-th powers of absolute contents. -/
theorem sum_hookLength_pow_le {n k : ℕ} (hk : 2 ≤ k) (lam : n.Partition) :
    ∑ u ∈ (YoungDiagram.ofPartition lam).cells,
        (YoungDiagram.ofPartition lam).hookLength u ^ k ≤
      n ^ k +
        ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.cellContent u).natAbs ^ k := by
  simpa only [YoungDiagram.card_ofPartition] using
    YoungDiagram.sum_hookLength_pow_le (μ := YoungDiagram.ofPartition lam) hk

/-- For any partition `lam : n.Partition` and `k ≥ 3`, equality in the `k`-th power inequality
holds if and only if `lam` is a hook partition (`lam.IsHookDiagram`). -/
theorem sum_hookLength_pow_eq_iff {n k : ℕ} (hk : 3 ≤ k) (lam : n.Partition) :
    (∑ u ∈ (YoungDiagram.ofPartition lam).cells,
        (YoungDiagram.ofPartition lam).hookLength u ^ k =
      n ^ k +
        ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.cellContent u).natAbs ^ k) ↔
      lam.IsHookDiagram := by
  simpa only [YoungDiagram.card_ofPartition, isHookDiagram_iff] using
    YoungDiagram.sum_hookLength_pow_eq_iff_isHookDiagram (μ := YoungDiagram.ofPartition lam) hk

/-- For `1 ≤ n`, `lam : n.Partition`, and `k ≥ 3`, equality in the `k`-th power identity holds if
and only if `(ofPartition lam).cells = (ofPartition lam).hook (0, 0)`. -/
theorem sum_hookLength_pow_eq_iff_cells_eq_hook_zero {n k : ℕ} (hn : 1 ≤ n) (hk : 3 ≤ k)
    (lam : n.Partition) :
    (∑ u ∈ (YoungDiagram.ofPartition lam).cells,
        (YoungDiagram.ofPartition lam).hookLength u ^ k =
      n ^ k +
        ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.cellContent u).natAbs ^ k) ↔
      (YoungDiagram.ofPartition lam).cells = (YoungDiagram.ofPartition lam).hook (0, 0) :=
  (sum_hookLength_pow_eq_iff hk lam).trans (isHookDiagram_iff_cells_eq_hook_zero hn lam)

/-- For any partition `lam : n.Partition`, the sum of hook lengths is at least `n` plus the sum of
absolute contents. -/
theorem le_sum_hookLength {n : ℕ} (lam : n.Partition) :
    n + ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.cellContent u).natAbs ≤
      ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.ofPartition lam).hookLength u := by
  simpa only [YoungDiagram.card_ofPartition] using
    YoungDiagram.le_sum_hookLength (YoungDiagram.ofPartition lam)

/-- For any partition `lam : n.Partition`, equality in the `k = 1` inequality holds if and only
if `lam` is a hook partition (`lam.IsHookDiagram`). -/
theorem sum_hookLength_eq_iff {n : ℕ} (lam : n.Partition) :
    (∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.ofPartition lam).hookLength u =
      n + ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.cellContent u).natAbs) ↔
      lam.IsHookDiagram := by
  simpa only [YoungDiagram.card_ofPartition, isHookDiagram_iff] using
    YoungDiagram.sum_hookLength_eq_iff_isHookDiagram (YoungDiagram.ofPartition lam)

/-- For `1 ≤ n` and `lam : n.Partition`, equality in the `k = 1` identity holds if and only if
`(ofPartition lam).cells = (ofPartition lam).hook (0, 0)`. -/
theorem sum_hookLength_eq_iff_cells_eq_hook_zero {n : ℕ} (hn : 1 ≤ n) (lam : n.Partition) :
    (∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.ofPartition lam).hookLength u =
      n + ∑ u ∈ (YoungDiagram.ofPartition lam).cells, (YoungDiagram.cellContent u).natAbs) ↔
      (YoungDiagram.ofPartition lam).cells = (YoungDiagram.ofPartition lam).hook (0, 0) :=
  (sum_hookLength_eq_iff lam).trans (isHookDiagram_iff_cells_eq_hook_zero hn lam)

/-! ### Concrete strictness and equality witnesses -/

/-- Strict `k = 3` inequality witness on the non-hook partition `(5, 5, 4, 2) ⊢ 16`. -/
theorem example5542_sum_hookLength_pow_lt :
    ∑ u ∈ (YoungDiagram.ofPartition example5542).cells,
        (YoungDiagram.ofPartition example5542).hookLength u ^ 3 <
      16 ^ 3 +
        ∑ u ∈ (YoungDiagram.ofPartition example5542).cells,
          (YoungDiagram.cellContent u).natAbs ^ 3 :=
  lt_of_le_of_ne (sum_hookLength_pow_le (by omega) example5542)
    (fun heq ↦ not_isHookDiagram_example5542
      ((sum_hookLength_pow_eq_iff (by omega) example5542).mp heq))

/-- Strict `k = 1` inequality witness on the non-hook partition `(5, 5, 4, 2) ⊢ 16`. -/
theorem example5542_lt_sum_hookLength :
    16 + ∑ u ∈ (YoungDiagram.ofPartition example5542).cells, (YoungDiagram.cellContent u).natAbs <
      ∑ u ∈ (YoungDiagram.ofPartition example5542).cells,
        (YoungDiagram.ofPartition example5542).hookLength u :=
  lt_of_le_of_ne (le_sum_hookLength example5542)
    (fun heq ↦ not_isHookDiagram_example5542 ((sum_hookLength_eq_iff example5542).mp heq.symm))

/-- Concrete `k = 3` equality witness on the hook partition `(3, 1) ⊢ 4`. -/
theorem singletonSecondRow_two_sum_hookLength_pow_eq :
    ∑ u ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).cells,
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).hookLength u ^ 3 =
      4 ^ 3 +
        ∑ u ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).cells,
          (YoungDiagram.cellContent u).natAbs ^ 3 :=
  (sum_hookLength_pow_eq_iff (by omega) (TauCeti.Nat.Partition.singletonSecondRow 2)).mpr
    (isHookDiagram_singletonSecondRow 2)

/-- Concrete `k = 1` equality witness on the hook partition `(3, 1) ⊢ 4`. -/
theorem singletonSecondRow_two_sum_hookLength_eq :
    ∑ u ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).cells,
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).hookLength u =
      4 +
        ∑ u ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.singletonSecondRow 2)).cells,
          (YoungDiagram.cellContent u).natAbs :=
  (sum_hookLength_eq_iff (TauCeti.Nat.Partition.singletonSecondRow 2)).mpr
    (isHookDiagram_singletonSecondRow 2)

end Nat.Partition
