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
# Bijective Proof of the Hook-Content Sum of Squares Identity (`arXiv:2403.05072`)

This module formalizes Krishna Menon's bijective proof of the hook-length and content sum-of-squares
identity (Sections 1–2 of `main.tex`), establishing
$\sum_{u \in \lambda} h(u)^2 = n^2 + \sum_{u \in \lambda} c(u)^2$ for every Young diagram and
partition, together with the subdiagram / outside-cell restriction of the bijection.

## Main declarations

- **Component bijections $\phi_1, \phi_2, \phi_3$**:
  - `YoungDiagram.phi1Fun`, `YoungDiagram.phi1InvFun`, `YoungDiagram.phi1Equiv`:
    bijection $H_1(\mu) \simeq N_1(\mu)$.
  - `YoungDiagram.phi2Fun`, `YoungDiagram.phi2InvFun`, `YoungDiagram.phi2Equiv`:
    bijection $H_2(\mu) \simeq N_2(\mu)$.
  - `YoungDiagram.phi3Fun`, `YoungDiagram.phi3InvFun`, `YoungDiagram.phi3Equiv`:
    bijection $H_3(\mu) \simeq C(\mu)$.
- **Combined bijection and sum-of-squares theorem**:
  - `YoungDiagram.hookEquivCellPairSumContent`: combined equivalence
    $H(\mu) \simeq N(\mu) \oplus C(\mu)$.
  - `YoungDiagram.sum_hookLength_sq`, `YoungDiagram.sum_hookLength_sq_int`:
    sum-of-squares identities for an arbitrary `YoungDiagram`.
  - `Nat.Partition.sum_hookLength_sq`, `Nat.Partition.sum_hookLength_sq_int`:
    sum-of-squares identities for `n.Partition` (unrestricted `n : ℕ`).
- **Outside-cell / subdiagram restriction and concrete witnesses**:
  - `YoungDiagram.hookTriples_mono`, `YoungDiagram.cellPairs_mono`,
    `YoungDiagram.contentTriples_mono`, `YoungDiagram.hookEquivCellPairSumContent_mem_iff_all`,
    `YoungDiagram.hookEquivCellPairSumContent_mem_iff`, `YoungDiagram.hookSdiffEquiv`,
    `YoungDiagram.hookSdiffEquivErase`, `YoungDiagram.IsCorner.card_hookTriples_sdiff_erase`.
  - Concrete witnesses for `phi1Equiv`, `phi3Equiv`, and `Nat.Partition.sum_hookLength_sq` on
    `Nat.Partition.example5542` and the partitions from Figures `hn` and `hc`.

## Source correspondence

All references are to `main.tex`:
- Section 1 (`\label{thm}`, lines 109–114): `YoungDiagram.sum_hookLength_sq`,
  `YoungDiagram.sum_hookLength_sq_int`, `Nat.Partition.sum_hookLength_sq`,
  `Nat.Partition.sum_hookLength_sq_int`.
- Section 2, bijection $\phi_1$ and Figure `hn` (lines 212–262): `YoungDiagram.phi1Fun`,
  `YoungDiagram.phi1InvFun`, `YoungDiagram.phi1Equiv`.
- Section 2, bijection $\phi_2$ (`\label{phi2}`, lines 276–379): `YoungDiagram.phi2Fun`,
  `YoungDiagram.phi2InvFun`, `YoungDiagram.phi2Equiv`.
- Section 2, bijection $\phi_3$ and Figure `hc` (lines 390–431): `YoungDiagram.phi3Fun`,
  `YoungDiagram.phi3InvFun`, `YoungDiagram.phi3Equiv`.
- Section 2, combined bijection & outside-cell remark (lines 433–444):
  `YoungDiagram.hookEquivCellPairSumContent`, `YoungDiagram.hookTriples_mono`,
  `YoungDiagram.cellPairs_mono`, `YoungDiagram.contentTriples_mono`,
  `YoungDiagram.hookEquivCellPairSumContent_mem_iff`, `YoungDiagram.hookSdiffEquiv`,
  `YoungDiagram.hookSdiffEquivErase`, `YoungDiagram.IsCorner.card_hookTriples_sdiff_erase`.

## Formalization Notes

None.
-/

@[expose] public section

namespace YoungDiagram

/-! ### Bijection $\phi_1 : H_1(\mu) \simeq N_1(\mu)$ -/

/-- Forward map of $\phi_1$: deletes the starred cell `u` and returns `(v₁, v₂)`. -/
def phi1Fun (_u v₁ v₂ : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  (v₁, v₂)

/-- Definitional formula for `YoungDiagram.phi1Fun`. -/
theorem phi1Fun_def (u v₁ v₂ : ℕ × ℕ) : phi1Fun u v₁ v₂ = (v₁, v₂) :=
  rfl

/-- Inverse map of $\phi_1$: restores the starred cell as `(min v₁.1 v₂.1, min v₁.2 v₂.2)`. -/
def phi1InvFun (v₁ v₂ : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  ((min v₁.1 v₂.1, min v₁.2 v₂.2), v₁, v₂)

/-- Definitional formula for `YoungDiagram.phi1InvFun`. -/
theorem phi1InvFun_def (v₁ v₂ : ℕ × ℕ) :
    phi1InvFun v₁ v₂ = ((min v₁.1 v₂.1, min v₁.2 v₂.2), v₁, v₂) :=
  rfl

/-- `phi1Fun` sends every triple in `H₁(μ)` into `N₁(μ)`. -/
theorem phi1Fun_mem_cellPairs₁ {μ : YoungDiagram} {u v₁ v₂ : ℕ × ℕ}
    (h : (u, v₁, v₂) ∈ μ.hookTriples₁) : phi1Fun u v₁ v₂ ∈ μ.cellPairs₁ := by
  rw [mem_hookTriples₁, mem_hookTriples] at h
  dsimp only at h
  rcases h with ⟨⟨hu, hv1, hv2⟩, hcond⟩
  rw [phi1Fun_def, mem_cellPairs₁, mem_cellPairs]
  dsimp only
  refine ⟨⟨hook_subset_cells hu hv1, hook_subset_cells hu hv2⟩, ?_⟩
  rw [mem_hook] at hv1 hv2
  rcases hcond with ⟨hrne, hcne⟩ | rfl | rfl
  · rcases hv1 with rfl | ⟨_, h1r, h1c⟩ | ⟨_, h1c, h1r⟩
    · rcases hv2 with rfl | ⟨_, h2r, _⟩ | ⟨_, h2c, _⟩ <;> omega
    · rcases hv2 with rfl | ⟨_, h2r, _⟩ | ⟨_, h2c, h2r⟩
      · omega
      · exact absurd (h1r.trans h2r.symm) hrne
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · rcases hv2 with rfl | ⟨_, h2r, h2c⟩ | ⟨_, h2c, _⟩
      · omega
      · exact Or.inl ⟨by omega, by omega⟩
      · exact absurd (h1c.trans h2c.symm) hcne
  · rcases hv2 with rfl | ⟨_, h2r, _⟩ | ⟨_, h2c, _⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl h2r.symm))
    · exact Or.inr (Or.inr (Or.inr h2c.symm))
  · rcases hv1 with rfl | ⟨_, h1r, _⟩ | ⟨_, h1c, _⟩
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl h1r))
    · exact Or.inr (Or.inr (Or.inr h1c))

/-- `phi1InvFun` sends every pair in `N₁(μ)` into `H₁(μ)`. -/
theorem phi1InvFun_mem_hookTriples₁ {μ : YoungDiagram} {v₁ v₂ : ℕ × ℕ}
    (h : (v₁, v₂) ∈ μ.cellPairs₁) : phi1InvFun v₁ v₂ ∈ μ.hookTriples₁ := by
  rw [mem_cellPairs₁, mem_cellPairs] at h
  dsimp only at h
  rcases h with ⟨⟨hv1, hv2⟩, hcond⟩
  rw [phi1InvFun_def, mem_hookTriples₁, mem_hookTriples]
  dsimp only
  rcases hcond with ⟨hr, hc⟩ | ⟨hr, hc⟩ | hrow | hcol
  · have hu : (min v₁.1 v₂.1, min v₁.2 v₂.2) ∈ μ :=
      μ.up_left_mem (min_le_left _ _) (by omega) hv1
    refine ⟨⟨hu, ?_, ?_⟩, Or.inl ⟨by omega, by omega⟩⟩
    · exact mem_hook.mpr (Or.inr (Or.inr ⟨hv1, by omega, by omega⟩))
    · exact mem_hook.mpr (Or.inr (Or.inl ⟨hv2, by omega, by omega⟩))
  · have hu : (min v₁.1 v₂.1, min v₁.2 v₂.2) ∈ μ :=
      μ.up_left_mem (by omega) (min_le_right _ _) hv2
    refine ⟨⟨hu, ?_, ?_⟩, Or.inl ⟨by omega, by omega⟩⟩
    · exact mem_hook.mpr (Or.inr (Or.inl ⟨hv1, by omega, by omega⟩))
    · exact mem_hook.mpr (Or.inr (Or.inr ⟨hv2, by omega, by omega⟩))
  · rcases le_total v₁.2 v₂.2 with hle | hle
    · have hu_eq : (min v₁.1 v₂.1, min v₁.2 v₂.2) = v₁ :=
        Prod.ext (by omega) (min_eq_left hle)
      rw [hu_eq]
      refine ⟨⟨hv1, mem_hook_self, ?_⟩, Or.inr (Or.inl rfl)⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (Prod.ext hrow.symm heq.symm) ▸ mem_hook_self
      · exact mem_hook.mpr (Or.inr (Or.inl ⟨hv2, hrow.symm, hlt⟩))
    · have hu_eq : (min v₁.1 v₂.1, min v₁.2 v₂.2) = v₂ :=
        Prod.ext (by omega) (min_eq_right hle)
      rw [hu_eq]
      refine ⟨⟨hv2, ?_, mem_hook_self⟩, Or.inr (Or.inr rfl)⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (Prod.ext hrow heq.symm) ▸ mem_hook_self
      · exact mem_hook.mpr (Or.inr (Or.inl ⟨hv1, hrow, hlt⟩))
  · rcases le_total v₁.1 v₂.1 with hle | hle
    · have hu_eq : (min v₁.1 v₂.1, min v₁.2 v₂.2) = v₁ :=
        Prod.ext (min_eq_left hle) (by omega)
      rw [hu_eq]
      refine ⟨⟨hv1, mem_hook_self, ?_⟩, Or.inr (Or.inl rfl)⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (Prod.ext heq.symm hcol.symm) ▸ mem_hook_self
      · exact mem_hook.mpr (Or.inr (Or.inr ⟨hv2, hcol.symm, hlt⟩))
    · have hu_eq : (min v₁.1 v₂.1, min v₁.2 v₂.2) = v₂ :=
        Prod.ext (min_eq_right hle) (by omega)
      rw [hu_eq]
      refine ⟨⟨hv2, ?_, mem_hook_self⟩, Or.inr (Or.inr rfl)⟩
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact (Prod.ext heq.symm hcol) ▸ mem_hook_self
      · exact mem_hook.mpr (Or.inr (Or.inr ⟨hv1, hcol, hlt⟩))

/-- `phi1InvFun` is a left inverse to `phi1Fun` on `H₁(μ)`. -/
theorem phi1InvFun_phi1Fun {μ : YoungDiagram} {u v₁ v₂ : ℕ × ℕ}
    (h : (u, v₁, v₂) ∈ μ.hookTriples₁) :
    phi1InvFun (phi1Fun u v₁ v₂).1 (phi1Fun u v₁ v₂).2 = (u, v₁, v₂) := by
  rw [mem_hookTriples₁, mem_hookTriples] at h
  dsimp only at h
  rcases h with ⟨⟨_, hv1, hv2⟩, hcond⟩
  rw [phi1Fun_def, phi1InvFun_def]
  rw [mem_hook] at hv1 hv2
  have hmin : (min v₁.1 v₂.1, min v₁.2 v₂.2) = u := by
    rcases hcond with ⟨hrne, hcne⟩ | rfl | rfl
    · rcases hv1 with rfl | ⟨_, h1r, h1c⟩ | ⟨_, h1c, h1r⟩
      · rcases hv2 with rfl | ⟨_, h2r, _⟩ | ⟨_, h2c, _⟩ <;> omega
      · rcases hv2 with rfl | ⟨_, h2r, _⟩ | ⟨_, h2c, h2r⟩
        · omega
        · exact absurd (h1r.trans h2r.symm) hrne
        · exact Prod.ext (by omega) (by omega)
      · rcases hv2 with rfl | ⟨_, h2r, h2c⟩ | ⟨_, h2c, _⟩
        · omega
        · exact Prod.ext (by omega) (by omega)
        · exact absurd (h1c.trans h2c.symm) hcne
    · rcases hv2 with rfl | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> exact Prod.ext (by omega) (by omega)
    · rcases hv1 with rfl | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> exact Prod.ext (by omega) (by omega)
  exact Prod.ext hmin rfl

/-- Bijection $\phi_1 : H_1(\mu) \simeq N_1(\mu)$ deleting the starred cell and restoring it via
coordinatewise minima (`arXiv:2403.05072`, Section 2). -/
def phi1Equiv (μ : YoungDiagram) : ↥μ.hookTriples₁ ≃ ↥μ.cellPairs₁ where
  toFun x := ⟨phi1Fun x.1.1 x.1.2.1 x.1.2.2, phi1Fun_mem_cellPairs₁ x.2⟩
  invFun y := ⟨phi1InvFun y.1.1 y.1.2, phi1InvFun_mem_hookTriples₁ y.2⟩
  left_inv x := Subtype.ext (phi1InvFun_phi1Fun x.2)
  right_inv _ := Subtype.ext rfl

/-- Forward action of `YoungDiagram.phi1Equiv` on underlying triples. -/
@[simp]
theorem phi1Equiv_apply (μ : YoungDiagram) (x : ↥μ.hookTriples₁) :
    (μ.phi1Equiv x : (ℕ × ℕ) × (ℕ × ℕ)) = phi1Fun x.1.1 x.1.2.1 x.1.2.2 :=
  rfl

/-- Inverse action of `YoungDiagram.phi1Equiv` on underlying cell pairs. -/
@[simp]
theorem phi1Equiv_symm_apply (μ : YoungDiagram) (y : ↥μ.cellPairs₁) :
    (μ.phi1Equiv.symm y : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) = phi1InvFun y.1.1 y.1.2 :=
  rfl

/-! ### Bijection $\phi_2 : H_2(\mu) \simeq N_2(\mu)$ -/

/-- Forward map of $\phi_2$: moves the non-extreme label (or diagonal-mapped duplicate label) into
the north-west corner of the unique rectangle determined by `(u, v₁, v₂)`. -/
def phi2Fun (u v₁ v₂ : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  if v₁.1 = u.1 ∧ v₂.1 = u.1 then
    if v₁.2 < v₂.2 then ((u.2, v₁.2), v₂)
    else if v₂.2 < v₁.2 then (v₁, (u.2, v₂.2))
    else (v₁, (u.2, u.2))
  else
    if v₁.1 < v₂.1 then ((v₁.1, u.1), v₂)
    else if v₂.1 < v₁.1 then (v₁, (v₂.1, u.1))
    else ((u.1, u.1), v₂)

/-- Definitional formula for `YoungDiagram.phi2Fun`. -/
theorem phi2Fun_def (u v₁ v₂ : ℕ × ℕ) :
    phi2Fun u v₁ v₂ =
      if v₁.1 = u.1 ∧ v₂.1 = u.1 then
        if v₁.2 < v₂.2 then ((u.2, v₁.2), v₂)
        else if v₂.2 < v₁.2 then (v₁, (u.2, v₂.2))
        else (v₁, (u.2, u.2))
      else
        if v₁.1 < v₂.1 then ((v₁.1, u.1), v₂)
        else if v₂.1 < v₁.1 then (v₁, (v₂.1, u.1))
        else ((u.1, u.1), v₂) :=
  rfl

/-- Inverse map of $\phi_2$: recovers `(u, v₁, v₂)` from a strictly NW–SE pair `(v₁, v₂)` by
splitting on whether the NW cell is above, below, or on the main diagonal (with label `1` or
`2`). -/
def phi2InvFun (v₁ v₂ : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  if v₁.1 < v₂.1 then
    if v₁.1 < v₁.2 then ((v₂.1, v₁.1), (v₂.1, v₁.2), v₂)
    else if v₁.2 < v₁.1 then ((v₁.2, v₂.2), (v₁.1, v₂.2), v₂)
    else ((v₁.1, v₂.2), v₂, v₂)
  else
    if v₂.1 < v₂.2 then ((v₁.1, v₂.1), v₁, (v₁.1, v₂.2))
    else if v₂.2 < v₂.1 then ((v₂.2, v₁.2), v₁, (v₂.1, v₁.2))
    else ((v₁.1, v₂.2), v₁, v₁)

/-- Definitional formula for `YoungDiagram.phi2InvFun`. -/
theorem phi2InvFun_def (v₁ v₂ : ℕ × ℕ) :
    phi2InvFun v₁ v₂ =
      if v₁.1 < v₂.1 then
        if v₁.1 < v₁.2 then ((v₂.1, v₁.1), (v₂.1, v₁.2), v₂)
        else if v₁.2 < v₁.1 then ((v₁.2, v₂.2), (v₁.1, v₂.2), v₂)
        else ((v₁.1, v₂.2), v₂, v₂)
      else
        if v₂.1 < v₂.2 then ((v₁.1, v₂.1), v₁, (v₁.1, v₂.2))
        else if v₂.2 < v₂.1 then ((v₂.2, v₁.2), v₁, (v₂.1, v₁.2))
        else ((v₁.1, v₂.2), v₁, v₁) :=
  rfl

/-- `phi2Fun` sends every triple in `H₂(μ)` into `N₂(μ)`. -/
theorem phi2Fun_mem_cellPairs₂ {μ : YoungDiagram} {u v₁ v₂ : ℕ × ℕ}
    (h : (u, v₁, v₂) ∈ μ.hookTriples₂) : phi2Fun u v₁ v₂ ∈ μ.cellPairs₂ := by
  rw [mem_hookTriples₂] at h
  dsimp only at h
  rcases h with ⟨hu, hv1, hv2, hcases⟩
  rw [phi2Fun_def, mem_cellPairs₂, mem_cellPairs]
  rcases hcases with ⟨h1r, h2r, h1c, h2c, hdiag⟩ | ⟨h1c, h2c, h1r, h2r, hdiag⟩
  · rw [ite_eq_left ⟨h1r, h2r⟩]
    rcases lt_trichotomy v₁.2 v₂.2 with hlt | heq | hgt
    · rw [ite_eq_left hlt]; dsimp only
      exact ⟨⟨μ.up_left_mem (by omega) le_rfl hv1, hv2⟩, Or.inl ⟨by omega, hlt⟩⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      exact ⟨⟨hv1, μ.up_left_mem (by omega) le_rfl hu⟩, Or.inr ⟨by omega, by omega⟩⟩
    · rw [ite_eq_right hgt.asymm, ite_eq_left hgt]; dsimp only
      exact ⟨⟨hv1, μ.up_left_mem (by omega) le_rfl hv2⟩, Or.inr ⟨by omega, hgt⟩⟩
  · have hnot : ¬ (v₁.1 = u.1 ∧ v₂.1 = u.1) := fun hrow ↦ by omega
    rw [ite_eq_right hnot]
    rcases lt_trichotomy v₁.1 v₂.1 with hlt | heq | hgt
    · rw [ite_eq_left hlt]; dsimp only
      exact ⟨⟨μ.up_left_mem le_rfl (by omega) hv1, hv2⟩, Or.inl ⟨hlt, by omega⟩⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      exact ⟨⟨μ.up_left_mem le_rfl (by omega) hu, hv2⟩, Or.inl ⟨by omega, by omega⟩⟩
    · rw [ite_eq_right hgt.asymm, ite_eq_left hgt]; dsimp only
      exact ⟨⟨hv1, μ.up_left_mem le_rfl (by omega) hv2⟩, Or.inr ⟨hgt, by omega⟩⟩

/-- `phi2InvFun` sends every pair in `N₂(μ)` into `H₂(μ)`. -/
theorem phi2InvFun_mem_hookTriples₂ {μ : YoungDiagram} {v₁ v₂ : ℕ × ℕ}
    (h : (v₁, v₂) ∈ μ.cellPairs₂) : phi2InvFun v₁ v₂ ∈ μ.hookTriples₂ := by
  rw [mem_cellPairs₂, mem_cellPairs] at h
  dsimp only at h
  rcases h with ⟨⟨hv1, hv2⟩, hcases⟩
  rw [phi2InvFun_def, mem_hookTriples₂]
  rcases hcases with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · rw [ite_eq_left hr]
    rcases lt_trichotomy v₁.1 v₁.2 with hlt | heq | hgt
    · rw [ite_eq_left hlt]; dsimp only
      exact ⟨μ.up_left_mem le_rfl (by omega) hv2, μ.up_left_mem le_rfl hc.le hv2, hv2,
        Or.inl ⟨rfl, rfl, hlt, by omega, hr⟩⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      exact ⟨μ.up_left_mem hr.le le_rfl hv2, hv2, hv2,
        Or.inr ⟨rfl, rfl, hr, hr, by omega⟩⟩
    · rw [ite_eq_right hgt.asymm, ite_eq_left hgt]; dsimp only
      exact ⟨μ.up_left_mem (by omega) le_rfl hv2, μ.up_left_mem hr.le le_rfl hv2, hv2,
        Or.inr ⟨rfl, rfl, hgt, by omega, hc⟩⟩
  · rw [ite_eq_right hr.asymm]
    rcases lt_trichotomy v₂.1 v₂.2 with hlt | heq | hgt
    · rw [ite_eq_left hlt]; dsimp only
      exact ⟨μ.up_left_mem le_rfl (by omega) hv1, hv1, μ.up_left_mem le_rfl hc.le hv1,
        Or.inl ⟨rfl, rfl, by omega, hlt, hr⟩⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      exact ⟨μ.up_left_mem le_rfl hc.le hv1, hv1, hv1,
        Or.inl ⟨rfl, rfl, hc, hc, by omega⟩⟩
    · rw [ite_eq_right hgt.asymm, ite_eq_left hgt]; dsimp only
      exact ⟨μ.up_left_mem (by omega) le_rfl hv1, hv1, μ.up_left_mem hr.le le_rfl hv1,
        Or.inr ⟨rfl, rfl, by omega, hgt, hc⟩⟩

/-- `phi2InvFun` is a left inverse to `phi2Fun` on `H₂(μ)`. -/
theorem phi2InvFun_phi2Fun {μ : YoungDiagram} {u v₁ v₂ : ℕ × ℕ}
    (h : (u, v₁, v₂) ∈ μ.hookTriples₂) :
    phi2InvFun (phi2Fun u v₁ v₂).1 (phi2Fun u v₁ v₂).2 = (u, v₁, v₂) := by
  rw [mem_hookTriples₂] at h
  dsimp only at h
  rcases h with ⟨_, _, _, hcases⟩
  rcases hcases with ⟨h1r, h2r, h1c, h2c, hdiag⟩ | ⟨h1c, h2c, h1r, h2r, hdiag⟩
  · rcases lt_trichotomy v₁.2 v₂.2 with hlt | heq | hgt
    · have hphi : phi2Fun u v₁ v₂ = ((u.2, v₁.2), v₂) := by
        rw [phi2Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_left hlt]
      rw [hphi, phi2InvFun_def]; dsimp only
      rw [ite_eq_left (by omega), ite_eq_left h1c]
      exact Prod.ext (Prod.ext h2r rfl) (Prod.ext (Prod.ext (h2r.trans h1r.symm) rfl) rfl)
    · have hphi : phi2Fun u v₁ v₂ = (v₁, (u.2, u.2)) := by
        rw [phi2Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hphi, phi2InvFun_def]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      exact Prod.ext (Prod.ext h1r rfl) (Prod.ext rfl (Prod.ext (h1r.trans h2r.symm) heq))
    · have hphi : phi2Fun u v₁ v₂ = (v₁, (u.2, v₂.2)) := by
        rw [phi2Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_right hgt.asymm, ite_eq_left hgt]
      rw [hphi, phi2InvFun_def]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left h2c]
      exact Prod.ext (Prod.ext h1r rfl) (Prod.ext rfl (Prod.ext (h1r.trans h2r.symm) rfl))
  · have hnot : ¬ (v₁.1 = u.1 ∧ v₂.1 = u.1) := fun hrow ↦ by omega
    rcases lt_trichotomy v₁.1 v₂.1 with hlt | heq | hgt
    · have hphi : phi2Fun u v₁ v₂ = ((v₁.1, u.1), v₂) := by
        rw [phi2Fun_def, ite_eq_right hnot, ite_eq_left hlt]
      rw [hphi, phi2InvFun_def]; dsimp only
      rw [ite_eq_left hlt, ite_eq_right (by omega), ite_eq_left h1r]
      exact Prod.ext (Prod.ext rfl h2c) (Prod.ext (Prod.ext rfl (h2c.trans h1c.symm)) rfl)
    · have hphi : phi2Fun u v₁ v₂ = ((u.1, u.1), v₂) := by
        rw [phi2Fun_def, ite_eq_right hnot, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hphi, phi2InvFun_def]; dsimp only
      rw [ite_eq_left h2r, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      exact Prod.ext (Prod.ext rfl h2c) (Prod.ext (Prod.ext heq.symm (h2c.trans h1c.symm)) rfl)
    · have hphi : phi2Fun u v₁ v₂ = (v₁, (v₂.1, u.1)) := by
        rw [phi2Fun_def, ite_eq_right hnot, ite_eq_right hgt.asymm, ite_eq_left hgt]
      rw [hphi, phi2InvFun_def]; dsimp only
      rw [ite_eq_right hgt.asymm, ite_eq_right (by omega), ite_eq_left h2r]
      exact Prod.ext (Prod.ext rfl h1c) (Prod.ext rfl (Prod.ext rfl (h1c.trans h2c.symm)))

/-- `phi2Fun` is a left inverse to `phi2InvFun` on `N₂(μ)`. -/
theorem phi2Fun_phi2InvFun {μ : YoungDiagram} {v₁ v₂ : ℕ × ℕ}
    (h : (v₁, v₂) ∈ μ.cellPairs₂) :
    phi2Fun (phi2InvFun v₁ v₂).1 (phi2InvFun v₁ v₂).2.1 (phi2InvFun v₁ v₂).2.2 = (v₁, v₂) := by
  rw [mem_cellPairs₂] at h
  dsimp only at h
  rcases h with ⟨_, hcases⟩
  rcases hcases with ⟨hr, hc⟩ | ⟨hr, hc⟩
  · rcases lt_trichotomy v₁.1 v₁.2 with hlt | heq | hgt
    · have hinv : phi2InvFun v₁ v₂ = ((v₂.1, v₁.1), (v₂.1, v₁.2), v₂) := by
        rw [phi2InvFun_def, ite_eq_left hr, ite_eq_left hlt]
      rw [hinv, phi2Fun_def]; dsimp only
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left hc]
    · have hinv : phi2InvFun v₁ v₂ = ((v₁.1, v₂.2), v₂, v₂) := by
        rw [phi2InvFun_def, ite_eq_left hr, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hinv, phi2Fun_def]; dsimp only
      rw [ite_eq_right (fun hrow ↦ by omega), ite_eq_right (lt_irrefl _),
        ite_eq_right (lt_irrefl _)]
      exact Prod.ext (Prod.ext rfl heq) rfl
    · have hinv : phi2InvFun v₁ v₂ = ((v₁.2, v₂.2), (v₁.1, v₂.2), v₂) := by
        rw [phi2InvFun_def, ite_eq_left hr, ite_eq_right hgt.asymm, ite_eq_left hgt]
      rw [hinv, phi2Fun_def]; dsimp only
      rw [ite_eq_right (fun hrow ↦ by omega), ite_eq_left hr]
  · rcases lt_trichotomy v₂.1 v₂.2 with hlt | heq | hgt
    · have hinv : phi2InvFun v₁ v₂ = ((v₁.1, v₂.1), v₁, (v₁.1, v₂.2)) := by
        rw [phi2InvFun_def, ite_eq_right hr.asymm, ite_eq_left hlt]
      rw [hinv, phi2Fun_def]; dsimp only
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hc.asymm, ite_eq_left hc]
    · have hinv : phi2InvFun v₁ v₂ = ((v₁.1, v₂.2), v₁, v₁) := by
        rw [phi2InvFun_def, ite_eq_right hr.asymm, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hinv, phi2Fun_def]; dsimp only
      rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      exact Prod.ext rfl (Prod.ext heq.symm rfl)
    · have hinv : phi2InvFun v₁ v₂ = ((v₂.2, v₁.2), v₁, (v₂.1, v₁.2)) := by
        rw [phi2InvFun_def, ite_eq_right hr.asymm, ite_eq_right hgt.asymm, ite_eq_left hgt]
      rw [hinv, phi2Fun_def]; dsimp only
      rw [ite_eq_right (fun hrow ↦ by omega), ite_eq_right hr.asymm, ite_eq_left hr]

/-- Bijection $\phi_2 : H_2(\mu) \simeq N_2(\mu)$ pairing collinear non-diagonal-hook triples with
strictly NW–SE cell pairs (`arXiv:2403.05072`, Section 2). -/
def phi2Equiv (μ : YoungDiagram) : ↥μ.hookTriples₂ ≃ ↥μ.cellPairs₂ where
  toFun x := ⟨phi2Fun x.1.1 x.1.2.1 x.1.2.2, phi2Fun_mem_cellPairs₂ x.2⟩
  invFun y := ⟨phi2InvFun y.1.1 y.1.2, phi2InvFun_mem_hookTriples₂ y.2⟩
  left_inv x := Subtype.ext (phi2InvFun_phi2Fun x.2)
  right_inv y := Subtype.ext (phi2Fun_phi2InvFun y.2)

/-- Forward action of `YoungDiagram.phi2Equiv` on underlying triples. -/
@[simp]
theorem phi2Equiv_apply (μ : YoungDiagram) (x : ↥μ.hookTriples₂) :
    (μ.phi2Equiv x : (ℕ × ℕ) × (ℕ × ℕ)) = phi2Fun x.1.1 x.1.2.1 x.1.2.2 :=
  rfl

/-- Inverse action of `YoungDiagram.phi2Equiv` on underlying cell pairs. -/
@[simp]
theorem phi2Equiv_symm_apply (μ : YoungDiagram) (y : ↥μ.cellPairs₂) :
    (μ.phi2Equiv.symm y : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) = phi2InvFun y.1.1 y.1.2 :=
  rfl

/-! ### Bijection $\phi_3 : H_3(\mu) \simeq C(\mu)$ -/

/-- Forward map of $\phi_3$: swaps the leftmost/highest cell (`u`) with the rightmost/lowest
labeled cell in the same row or column. -/
def phi3Fun (u v₁ v₂ : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  if v₁.1 = u.1 ∧ v₂.1 = u.1 then
    if v₁.2 < v₂.2 then (v₂, v₁, u)
    else if v₂.2 < v₁.2 then (v₁, u, v₂)
    else (v₁, u, u)
  else
    if v₁.1 < v₂.1 then (v₂, v₁, u)
    else if v₂.1 < v₁.1 then (v₁, u, v₂)
    else (v₁, u, u)

/-- Definitional formula for `YoungDiagram.phi3Fun`. -/
theorem phi3Fun_def (u v₁ v₂ : ℕ × ℕ) :
    phi3Fun u v₁ v₂ =
      if v₁.1 = u.1 ∧ v₂.1 = u.1 then
        if v₁.2 < v₂.2 then (v₂, v₁, u)
        else if v₂.2 < v₁.2 then (v₁, u, v₂)
        else (v₁, u, u)
      else
        if v₁.1 < v₂.1 then (v₂, v₁, u)
        else if v₂.1 < v₁.1 then (v₁, u, v₂)
        else (v₁, u, u) :=
  rfl

/-- Inverse map of $\phi_3$: swaps the rightmost/lowest cell (`u`) with the leftmost/highest
labeled cell in the same diagonal hook. -/
def phi3InvFun (u v₁ v₂ : ℕ × ℕ) : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) :=
  if u.1 < u.2 then
    if v₁.2 < v₂.2 then (v₁, u, v₂)
    else if v₂.2 < v₁.2 then (v₂, v₁, u)
    else (v₁, u, u)
  else
    if v₁.1 < v₂.1 then (v₁, u, v₂)
    else if v₂.1 < v₁.1 then (v₂, v₁, u)
    else (v₁, u, u)

/-- Definitional formula for `YoungDiagram.phi3InvFun`. -/
theorem phi3InvFun_def (u v₁ v₂ : ℕ × ℕ) :
    phi3InvFun u v₁ v₂ =
      if u.1 < u.2 then
        if v₁.2 < v₂.2 then (v₁, u, v₂)
        else if v₂.2 < v₁.2 then (v₂, v₁, u)
        else (v₁, u, u)
      else
        if v₁.1 < v₂.1 then (v₁, u, v₂)
        else if v₂.1 < v₁.1 then (v₂, v₁, u)
        else (v₁, u, u) :=
  rfl

/-- `phi3Fun` sends every triple in `H₃(μ)` into `C(μ)`. -/
theorem phi3Fun_mem_contentTriples {μ : YoungDiagram} {u v₁ v₂ : ℕ × ℕ}
    (h : (u, v₁, v₂) ∈ μ.hookTriples₃) : phi3Fun u v₁ v₂ ∈ μ.contentTriples := by
  rw [mem_hookTriples₃] at h
  dsimp only at h
  rcases h with ⟨hu, hv1, hv2, hcases⟩
  rw [phi3Fun_def, mem_contentTriples]
  rcases hcases with ⟨h1r, h2r, h1c, h2c, hdiag⟩ | ⟨h1c, h2c, h1r, h2r, hdiag⟩
  · rw [ite_eq_left ⟨h1r, h2r⟩]
    rcases lt_trichotomy v₁.2 v₂.2 with hlt | heq | hgt
    · rw [ite_eq_left hlt]; dsimp only
      refine ⟨hv2, ?_, ?_⟩
      · exact (mem_contentArmLeg_of_lt hv2 (by omega)).mpr ⟨h1r.trans h2r.symm, by omega, hlt⟩
      · exact (mem_contentArmLeg_of_lt hv2 (by omega)).mpr ⟨h2r.symm, by omega, h2c⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      refine ⟨hv1, ?_, ?_⟩ <;>
        exact (mem_contentArmLeg_of_lt hv1 (by omega)).mpr ⟨h1r.symm, by omega, h1c⟩
    · rw [ite_eq_right hgt.asymm, ite_eq_left hgt]; dsimp only
      refine ⟨hv1, ?_, ?_⟩
      · exact (mem_contentArmLeg_of_lt hv1 (by omega)).mpr ⟨h1r.symm, by omega, h1c⟩
      · exact (mem_contentArmLeg_of_lt hv1 (by omega)).mpr ⟨h2r.trans h1r.symm, by omega, hgt⟩
  · have hnot : ¬ (v₁.1 = u.1 ∧ v₂.1 = u.1) := fun hrow ↦ by omega
    rw [ite_eq_right hnot]
    rcases lt_trichotomy v₁.1 v₂.1 with hlt | heq | hgt
    · rw [ite_eq_left hlt]; dsimp only
      refine ⟨hv2, ?_, ?_⟩
      · exact (mem_contentArmLeg_of_gt hv2 (by omega)).mpr ⟨h1c.trans h2c.symm, by omega, hlt⟩
      · exact (mem_contentArmLeg_of_gt hv2 (by omega)).mpr ⟨h2c.symm, by omega, h2r⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      refine ⟨hv1, ?_, ?_⟩ <;>
        exact (mem_contentArmLeg_of_gt hv1 (by omega)).mpr ⟨h1c.symm, by omega, h1r⟩
    · rw [ite_eq_right hgt.asymm, ite_eq_left hgt]; dsimp only
      refine ⟨hv1, ?_, ?_⟩
      · exact (mem_contentArmLeg_of_gt hv1 (by omega)).mpr ⟨h1c.symm, by omega, h1r⟩
      · exact (mem_contentArmLeg_of_gt hv1 (by omega)).mpr ⟨h2c.trans h1c.symm, by omega, hgt⟩

/-- `phi3InvFun` sends every triple in `C(μ)` into `H₃(μ)`. -/
theorem phi3InvFun_mem_hookTriples₃ {μ : YoungDiagram} {u v₁ v₂ : ℕ × ℕ}
    (h : (u, v₁, v₂) ∈ μ.contentTriples) : phi3InvFun u v₁ v₂ ∈ μ.hookTriples₃ := by
  rw [mem_contentTriples] at h
  dsimp only at h
  rcases h with ⟨hu, hv1, hv2⟩
  have hv1m : v₁ ∈ μ := contentArmLeg_subset_cells μ u hv1
  have hv2m : v₂ ∈ μ := contentArmLeg_subset_cells μ u hv2
  rw [phi3InvFun_def, mem_hookTriples₃]
  rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    rw [mem_contentArmLeg_of_lt hu hlt] at hv1 hv2
    rcases hv1 with ⟨h1r, h1lo, h1hi⟩
    rcases hv2 with ⟨h2r, h2lo, h2hi⟩
    rcases lt_trichotomy v₁.2 v₂.2 with h12 | h12 | h12
    · rw [ite_eq_left h12]; dsimp only
      exact ⟨hv1m, hu, hv2m, Or.inl ⟨h1r.symm, h2r.trans h1r.symm, h1hi, h12, by omega⟩⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      exact ⟨hv1m, hu, hu, Or.inl ⟨h1r.symm, h1r.symm, h1hi, h1hi, by omega⟩⟩
    · rw [ite_eq_right h12.asymm, ite_eq_left h12]; dsimp only
      exact ⟨hv2m, hv1m, hu, Or.inl ⟨h1r.trans h2r.symm, h2r.symm, h12, h2hi, by omega⟩⟩
  · rw [contentArmLeg_of_diag_eq heq] at hv1
    exact absurd hv1 (Finset.notMem_empty _)
  · rw [ite_eq_right hgt.asymm]
    rw [mem_contentArmLeg_of_gt hu hgt] at hv1 hv2
    rcases hv1 with ⟨h1c, h1lo, h1hi⟩
    rcases hv2 with ⟨h2c, h2lo, h2hi⟩
    rcases lt_trichotomy v₁.1 v₂.1 with h12 | h12 | h12
    · rw [ite_eq_left h12]; dsimp only
      exact ⟨hv1m, hu, hv2m, Or.inr ⟨h1c.symm, h2c.trans h1c.symm, h1hi, h12, by omega⟩⟩
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; dsimp only
      exact ⟨hv1m, hu, hu, Or.inr ⟨h1c.symm, h1c.symm, h1hi, h1hi, by omega⟩⟩
    · rw [ite_eq_right h12.asymm, ite_eq_left h12]; dsimp only
      exact ⟨hv2m, hv1m, hu, Or.inr ⟨h1c.trans h2c.symm, h2c.symm, h12, h2hi, by omega⟩⟩

/-- `phi3InvFun` is a left inverse to `phi3Fun` on `H₃(μ)`. -/
theorem phi3InvFun_phi3Fun {μ : YoungDiagram} {u v₁ v₂ : ℕ × ℕ}
    (h : (u, v₁, v₂) ∈ μ.hookTriples₃) :
    phi3InvFun (phi3Fun u v₁ v₂).1 (phi3Fun u v₁ v₂).2.1 (phi3Fun u v₁ v₂).2.2 = (u, v₁, v₂) := by
  rw [mem_hookTriples₃] at h
  dsimp only at h
  rcases h with ⟨_, _, _, hcases⟩
  rcases hcases with ⟨h1r, h2r, h1c, h2c, hdiag⟩ | ⟨h1c, h2c, h1r, h2r, hdiag⟩
  · rcases lt_trichotomy v₁.2 v₂.2 with hlt | heq | hgt
    · have hphi : phi3Fun u v₁ v₂ = (v₂, v₁, u) := by
        rw [phi3Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_left hlt]
      rw [hphi, phi3InvFun_def]; dsimp only
      rw [ite_eq_left (by omega), ite_eq_right h1c.asymm, ite_eq_left h1c]
    · have hphi : phi3Fun u v₁ v₂ = (v₁, u, u) := by
        rw [phi3Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hphi, phi3InvFun_def]; dsimp only
      rw [ite_eq_left (by omega), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (h1r.trans h2r.symm) heq))
    · have hphi : phi3Fun u v₁ v₂ = (v₁, u, v₂) := by
        rw [phi3Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_right hgt.asymm, ite_eq_left hgt]
      rw [hphi, phi3InvFun_def]; dsimp only
      rw [ite_eq_left (by omega), ite_eq_left h2c]
  · have hnot : ¬ (v₁.1 = u.1 ∧ v₂.1 = u.1) := fun hrow ↦ by omega
    rcases lt_trichotomy v₁.1 v₂.1 with hlt | heq | hgt
    · have hphi : phi3Fun u v₁ v₂ = (v₂, v₁, u) := by
        rw [phi3Fun_def, ite_eq_right hnot, ite_eq_left hlt]
      rw [hphi, phi3InvFun_def]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right h1r.asymm, ite_eq_left h1r]
    · have hphi : phi3Fun u v₁ v₂ = (v₁, u, u) := by
        rw [phi3Fun_def, ite_eq_right hnot, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hphi, phi3InvFun_def]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext heq (h1c.trans h2c.symm)))
    · have hphi : phi3Fun u v₁ v₂ = (v₁, u, v₂) := by
        rw [phi3Fun_def, ite_eq_right hnot, ite_eq_right hgt.asymm, ite_eq_left hgt]
      rw [hphi, phi3InvFun_def]; dsimp only
      rw [ite_eq_right (by omega), ite_eq_left h2r]

/-- `phi3Fun` is a left inverse to `phi3InvFun` on `C(μ)`. -/
theorem phi3Fun_phi3InvFun {μ : YoungDiagram} {u v₁ v₂ : ℕ × ℕ}
    (h : (u, v₁, v₂) ∈ μ.contentTriples) :
    phi3Fun (phi3InvFun u v₁ v₂).1 (phi3InvFun u v₁ v₂).2.1 (phi3InvFun u v₁ v₂).2.2 =
      (u, v₁, v₂) := by
  rw [mem_contentTriples] at h
  dsimp only at h
  rcases h with ⟨hu, hv1, hv2⟩
  rcases lt_trichotomy u.1 u.2 with hlt | heq | hgt
  · rw [mem_contentArmLeg_of_lt hu hlt] at hv1 hv2
    rcases hv1 with ⟨h1r, _, h1hi⟩
    rcases hv2 with ⟨h2r, _, h2hi⟩
    rcases lt_trichotomy v₁.2 v₂.2 with h12 | h12 | h12
    · have hinv : phi3InvFun u v₁ v₂ = (v₁, u, v₂) := by
        rw [phi3InvFun_def, ite_eq_left hlt, ite_eq_left h12]
      rw [hinv, phi3Fun_def]; dsimp only
      rw [ite_eq_left ⟨h1r.symm, h2r.trans h1r.symm⟩, ite_eq_right h2hi.asymm, ite_eq_left h2hi]
    · have hinv : phi3InvFun u v₁ v₂ = (v₁, u, u) := by
        rw [phi3InvFun_def, ite_eq_left hlt, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hinv, phi3Fun_def]; dsimp only
      rw [ite_eq_left ⟨h1r.symm, h1r.symm⟩, ite_eq_right (lt_irrefl _),
        ite_eq_right (lt_irrefl _)]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext (h1r.trans h2r.symm) h12))
    · have hinv : phi3InvFun u v₁ v₂ = (v₂, v₁, u) := by
        rw [phi3InvFun_def, ite_eq_left hlt, ite_eq_right h12.asymm, ite_eq_left h12]
      rw [hinv, phi3Fun_def]; dsimp only
      rw [ite_eq_left ⟨h1r.trans h2r.symm, h2r.symm⟩, ite_eq_left h1hi]
  · rw [contentArmLeg_of_diag_eq heq] at hv1
    exact absurd hv1 (Finset.notMem_empty _)
  · rw [mem_contentArmLeg_of_gt hu hgt] at hv1 hv2
    rcases hv1 with ⟨h1c, _, h1hi⟩
    rcases hv2 with ⟨h2c, _, h2hi⟩
    rcases lt_trichotomy v₁.1 v₂.1 with h12 | h12 | h12
    · have hinv : phi3InvFun u v₁ v₂ = (v₁, u, v₂) := by
        rw [phi3InvFun_def, ite_eq_right hgt.asymm, ite_eq_left h12]
      rw [hinv, phi3Fun_def]; dsimp only
      rw [ite_eq_right (fun hrow ↦ by omega), ite_eq_right h2hi.asymm, ite_eq_left h2hi]
    · have hinv : phi3InvFun u v₁ v₂ = (v₁, u, u) := by
        rw [phi3InvFun_def, ite_eq_right hgt.asymm, ite_eq_right (by omega),
          ite_eq_right (by omega)]
      rw [hinv, phi3Fun_def]; dsimp only
      rw [ite_eq_right (fun hrow ↦ by omega), ite_eq_right (lt_irrefl _),
        ite_eq_right (lt_irrefl _)]
      exact Prod.ext rfl (Prod.ext rfl (Prod.ext h12 (h1c.trans h2c.symm)))
    · have hinv : phi3InvFun u v₁ v₂ = (v₂, v₁, u) := by
        rw [phi3InvFun_def, ite_eq_right hgt.asymm, ite_eq_right h12.asymm, ite_eq_left h12]
      rw [hinv, phi3Fun_def]; dsimp only
      rw [ite_eq_right (fun hrow ↦ by omega), ite_eq_left h1hi]

/-- Bijection $\phi_3 : H_3(\mu) \simeq C(\mu)$ swapping the leftmost/highest cell with the
rightmost/lowest cell in a single diagonal hook (`arXiv:2403.05072`, Section 2). -/
def phi3Equiv (μ : YoungDiagram) : ↥μ.hookTriples₃ ≃ ↥μ.contentTriples where
  toFun x := ⟨phi3Fun x.1.1 x.1.2.1 x.1.2.2, phi3Fun_mem_contentTriples x.2⟩
  invFun y := ⟨phi3InvFun y.1.1 y.1.2.1 y.1.2.2, phi3InvFun_mem_hookTriples₃ y.2⟩
  left_inv x := Subtype.ext (phi3InvFun_phi3Fun x.2)
  right_inv y := Subtype.ext (phi3Fun_phi3InvFun y.2)

/-- Forward action of `YoungDiagram.phi3Equiv` on underlying triples. -/
@[simp]
theorem phi3Equiv_apply (μ : YoungDiagram) (x : ↥μ.hookTriples₃) :
    (μ.phi3Equiv x : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) = phi3Fun x.1.1 x.1.2.1 x.1.2.2 :=
  rfl

/-- Inverse action of `YoungDiagram.phi3Equiv` on underlying content triples. -/
@[simp]
theorem phi3Equiv_symm_apply (μ : YoungDiagram) (y : ↥μ.contentTriples) :
    (μ.phi3Equiv.symm y : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) = phi3InvFun y.1.1 y.1.2.1 y.1.2.2 :=
  rfl

/-! ### Combined bijection $H(\mu) \simeq N(\mu) \oplus C(\mu)$ and sum-of-squares identity -/

/-- Membership in `H₃(μ)` for elements of `H(μ)` lying outside `H₁(μ) ∪ H₂(μ)`. -/
theorem mem_hookTriples₃_of_not_mem {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)}
    (hp : p ∈ μ.hookTriples) (h1 : p ∉ μ.hookTriples₁) (h2 : p ∉ μ.hookTriples₂) :
    p ∈ μ.hookTriples₃ := by
  have hx : p ∈ μ.hookTriples₁ ∪ μ.hookTriples₂ ∪ μ.hookTriples₃ := by
    rw [hookTriples_union_eq]
    exact hp
  simpa [Finset.mem_union, h1, h2] using hx

/-- Membership in `N₂(μ)` for elements of `N(μ)` lying outside `N₁(μ)`. -/
theorem mem_cellPairs₂_of_not_mem {μ : YoungDiagram} {p : (ℕ × ℕ) × (ℕ × ℕ)}
    (hp : p ∈ μ.cellPairs) (h1 : p ∉ μ.cellPairs₁) : p ∈ μ.cellPairs₂ := by
  have hy : p ∈ μ.cellPairs₁ ∪ μ.cellPairs₂ := by
    rw [cellPairs₁_union_cellPairs₂]
    exact hp
  simpa [Finset.mem_union, h1] using hy

/-- Forward map of `hookEquivCellPairSumContent`: sends `H(μ)` into `N(μ) ⊕ C(μ)`. -/
def hookToSumFun (μ : YoungDiagram) (x : ↥μ.hookTriples) :
    ↥μ.cellPairs ⊕ ↥μ.contentTriples :=
  if h1 : x.1 ∈ μ.hookTriples₁ then
    let y := μ.phi1Equiv ⟨x.1, h1⟩
    Sum.inl ⟨y.1, cellPairs₁_subset μ y.2⟩
  else if h2 : x.1 ∈ μ.hookTriples₂ then
    let y := μ.phi2Equiv ⟨x.1, h2⟩
    Sum.inl ⟨y.1, cellPairs₂_subset μ y.2⟩
  else
    Sum.inr (μ.phi3Equiv ⟨x.1, mem_hookTriples₃_of_not_mem x.2 h1 h2⟩)

/-- Inverse map of `hookEquivCellPairSumContent`: sends `N(μ) ⊕ C(μ)` into `H(μ)`. -/
def hookInvSumFun (μ : YoungDiagram) :
    ↥μ.cellPairs ⊕ ↥μ.contentTriples → ↥μ.hookTriples
  | Sum.inl y =>
    if h1 : y.1 ∈ μ.cellPairs₁ then
      let x := μ.phi1Equiv.symm ⟨y.1, h1⟩
      ⟨x.1, hookTriples₁_subset μ x.2⟩
    else
      let x := μ.phi2Equiv.symm ⟨y.1, mem_cellPairs₂_of_not_mem y.2 h1⟩
      ⟨x.1, hookTriples₂_subset μ x.2⟩
  | Sum.inr z =>
    let x := μ.phi3Equiv.symm z
    ⟨x.1, hookTriples₃_subset μ x.2⟩

/-- `hookInvSumFun` is a left inverse to `hookToSumFun`. -/
theorem hookInvSumFun_hookToSumFun (μ : YoungDiagram) (x : ↥μ.hookTriples) :
    μ.hookInvSumFun (μ.hookToSumFun x) = x := by
  by_cases h1 : x.1 ∈ μ.hookTriples₁
  · have hto : μ.hookToSumFun x =
        Sum.inl ⟨(μ.phi1Equiv ⟨x.1, h1⟩).1, cellPairs₁_subset μ (μ.phi1Equiv ⟨x.1, h1⟩).2⟩ := by
      dsimp only [hookToSumFun]
      rw [dite_eq_left h1]
    rw [hto]; dsimp only [hookInvSumFun]
    have hy1 : (μ.phi1Equiv ⟨x.1, h1⟩).1 ∈ μ.cellPairs₁ := (μ.phi1Equiv ⟨x.1, h1⟩).2
    rw [dite_eq_left hy1]
    apply Subtype.ext; dsimp only
    rw [phi1Equiv_symm_apply, phi1Equiv_apply]
    exact phi1InvFun_phi1Fun h1
  · by_cases h2 : x.1 ∈ μ.hookTriples₂
    · have hto : μ.hookToSumFun x =
          Sum.inl ⟨(μ.phi2Equiv ⟨x.1, h2⟩).1, cellPairs₂_subset μ (μ.phi2Equiv ⟨x.1, h2⟩).2⟩ := by
        dsimp only [hookToSumFun]
        rw [dite_eq_right h1, dite_eq_left h2]
      rw [hto]; dsimp only [hookInvSumFun]
      have hy2 : (μ.phi2Equiv ⟨x.1, h2⟩).1 ∈ μ.cellPairs₂ := (μ.phi2Equiv ⟨x.1, h2⟩).2
      have hny1 : (μ.phi2Equiv ⟨x.1, h2⟩).1 ∉ μ.cellPairs₁ :=
        Finset.disjoint_right.mp (disjoint_cellPairs₁_cellPairs₂ μ) hy2
      rw [dite_eq_right hny1]
      apply Subtype.ext; dsimp only
      rw [phi2Equiv_symm_apply, phi2Equiv_apply]
      exact phi2InvFun_phi2Fun h2
    · have h3 : x.1 ∈ μ.hookTriples₃ := mem_hookTriples₃_of_not_mem x.2 h1 h2
      have hto : μ.hookToSumFun x = Sum.inr (μ.phi3Equiv ⟨x.1, h3⟩) := by
        dsimp only [hookToSumFun]
        rw [dite_eq_right h1, dite_eq_right h2]
      rw [hto]; dsimp only [hookInvSumFun]
      apply Subtype.ext; dsimp only
      rw [phi3Equiv_symm_apply, phi3Equiv_apply]
      exact phi3InvFun_phi3Fun h3

/-- `hookToSumFun` is a left inverse to `hookInvSumFun`. -/
theorem hookToSumFun_hookInvSumFun (μ : YoungDiagram)
    (y : ↥μ.cellPairs ⊕ ↥μ.contentTriples) :
    μ.hookToSumFun (μ.hookInvSumFun y) = y := by
  rcases y with y | z
  · by_cases h1 : y.1 ∈ μ.cellPairs₁
    · have hinv : μ.hookInvSumFun (Sum.inl y) =
          ⟨(μ.phi1Equiv.symm ⟨y.1, h1⟩).1,
            hookTriples₁_subset μ (μ.phi1Equiv.symm ⟨y.1, h1⟩).2⟩ := by
        dsimp only [hookInvSumFun]
        rw [dite_eq_left h1]
      rw [hinv]; dsimp only [hookToSumFun]
      have hx1 : (μ.phi1Equiv.symm ⟨y.1, h1⟩).1 ∈ μ.hookTriples₁ :=
        (μ.phi1Equiv.symm ⟨y.1, h1⟩).2
      rw [dite_eq_left hx1]
      refine congrArg Sum.inl (Subtype.ext ?_)
      dsimp only
      rw [phi1Equiv_apply, phi1Equiv_symm_apply]
      rfl
    · have h2 : y.1 ∈ μ.cellPairs₂ := mem_cellPairs₂_of_not_mem y.2 h1
      have hinv : μ.hookInvSumFun (Sum.inl y) =
          ⟨(μ.phi2Equiv.symm ⟨y.1, h2⟩).1,
            hookTriples₂_subset μ (μ.phi2Equiv.symm ⟨y.1, h2⟩).2⟩ := by
        dsimp only [hookInvSumFun]
        rw [dite_eq_right h1]
      rw [hinv]; dsimp only [hookToSumFun]
      have hx2 : (μ.phi2Equiv.symm ⟨y.1, h2⟩).1 ∈ μ.hookTriples₂ :=
        (μ.phi2Equiv.symm ⟨y.1, h2⟩).2
      have hnx1 : (μ.phi2Equiv.symm ⟨y.1, h2⟩).1 ∉ μ.hookTriples₁ :=
        Finset.disjoint_right.mp (disjoint_hookTriples₁_hookTriples₂ μ) hx2
      rw [dite_eq_right hnx1, dite_eq_left hx2]
      refine congrArg Sum.inl (Subtype.ext ?_)
      dsimp only
      rw [phi2Equiv_apply, phi2Equiv_symm_apply]
      exact phi2Fun_phi2InvFun h2
  · dsimp only [hookInvSumFun, hookToSumFun]
    have hx3 : (μ.phi3Equiv.symm z).1 ∈ μ.hookTriples₃ := (μ.phi3Equiv.symm z).2
    have hnx1 : (μ.phi3Equiv.symm z).1 ∉ μ.hookTriples₁ :=
      Finset.disjoint_right.mp (disjoint_hookTriples₁_hookTriples₃ μ) hx3
    have hnx2 : (μ.phi3Equiv.symm z).1 ∉ μ.hookTriples₂ :=
      Finset.disjoint_right.mp (disjoint_hookTriples₂_hookTriples₃ μ) hx3
    rw [dite_eq_right hnx1, dite_eq_right hnx2]
    refine congrArg Sum.inr (Subtype.ext ?_)
    rw [phi3Equiv_apply, phi3Equiv_symm_apply]
    exact phi3Fun_phi3InvFun z.2

/-- Combined bijection $H(\mu) \simeq N(\mu) \oplus C(\mu)$ assembling $\phi_1$, $\phi_2$, and
$\phi_3$ on the partition $H(\mu) = H_1(\mu) \sqcup H_2(\mu) \sqcup H_3(\mu)$ and
$N(\mu) = N_1(\mu) \sqcup N_2(\mu)$. -/
def hookEquivCellPairSumContent (μ : YoungDiagram) :
    ↥μ.hookTriples ≃ ↥μ.cellPairs ⊕ ↥μ.contentTriples where
  toFun := μ.hookToSumFun
  invFun := μ.hookInvSumFun
  left_inv := μ.hookInvSumFun_hookToSumFun
  right_inv := μ.hookToSumFun_hookInvSumFun

/-- Value of `YoungDiagram.hookEquivCellPairSumContent` on `H₁(μ)`. -/
theorem hookEquivCellPairSumContent_of_mem_hookTriples₁ {μ : YoungDiagram} {x : ↥μ.hookTriples}
    (h1 : x.1 ∈ μ.hookTriples₁) :
    μ.hookEquivCellPairSumContent x =
      Sum.inl ⟨(μ.phi1Equiv ⟨x.1, h1⟩).1, cellPairs₁_subset μ (μ.phi1Equiv ⟨x.1, h1⟩).2⟩ := by
  change μ.hookToSumFun x = _
  dsimp only [hookToSumFun]
  rw [dite_eq_left h1]

/-- Value of `YoungDiagram.hookEquivCellPairSumContent` on `H₂(μ)`. -/
theorem hookEquivCellPairSumContent_of_mem_hookTriples₂ {μ : YoungDiagram} {x : ↥μ.hookTriples}
    (h2 : x.1 ∈ μ.hookTriples₂) :
    μ.hookEquivCellPairSumContent x =
      Sum.inl ⟨(μ.phi2Equiv ⟨x.1, h2⟩).1, cellPairs₂_subset μ (μ.phi2Equiv ⟨x.1, h2⟩).2⟩ := by
  have h1 : x.1 ∉ μ.hookTriples₁ :=
    Finset.disjoint_right.mp (disjoint_hookTriples₁_hookTriples₂ μ) h2
  change μ.hookToSumFun x = _
  dsimp only [hookToSumFun]
  rw [dite_eq_right h1, dite_eq_left h2]

/-- Value of `YoungDiagram.hookEquivCellPairSumContent` on `H₃(μ)`. -/
theorem hookEquivCellPairSumContent_of_mem_hookTriples₃ {μ : YoungDiagram} {x : ↥μ.hookTriples}
    (h3 : x.1 ∈ μ.hookTriples₃) :
    μ.hookEquivCellPairSumContent x = Sum.inr (μ.phi3Equiv ⟨x.1, h3⟩) := by
  have h1 : x.1 ∉ μ.hookTriples₁ :=
    Finset.disjoint_right.mp (disjoint_hookTriples₁_hookTriples₃ μ) h3
  have h2 : x.1 ∉ μ.hookTriples₂ :=
    Finset.disjoint_right.mp (disjoint_hookTriples₂_hookTriples₃ μ) h3
  change μ.hookToSumFun x = _
  dsimp only [hookToSumFun]
  rw [dite_eq_right h1, dite_eq_right h2]

/-- Sum-of-squares identity for hook lengths and contents on any Young diagram (in `ℕ`). -/
theorem sum_hookLength_sq (μ : YoungDiagram) :
    ∑ u ∈ μ.cells, μ.hookLength u ^ 2 =
      μ.card ^ 2 + ∑ u ∈ μ.cells, (cellContent u).natAbs ^ 2 := by
  have hcard := Fintype.card_congr μ.hookEquivCellPairSumContent
  simp only [Fintype.card_coe, Fintype.card_sum] at hcard
  rwa [card_hookTriples, card_cellPairs, card_contentTriples] at hcard

/-- Sum-of-squares identity for hook lengths and contents on any Young diagram (in `ℤ`). -/
theorem sum_hookLength_sq_int (μ : YoungDiagram) :
    ∑ u ∈ μ.cells, (μ.hookLength u : ℤ) ^ 2 =
      (μ.card : ℤ) ^ 2 + ∑ u ∈ μ.cells, cellContent u ^ 2 := by
  have hnat := congrArg ((↑) : ℕ → ℤ) μ.sum_hookLength_sq
  push_cast at hnat
  simpa only [sq_abs] using hnat

end YoungDiagram

namespace Nat.Partition

/-- Sum-of-squares identity for hook lengths and contents on any partition `lam : n.Partition`
(in `ℕ`, generalizing `1 ≤ n` in `arXiv:2403.05072`). -/
theorem sum_hookLength_sq {n : ℕ} (lam : n.Partition) :
    ∑ u ∈ (YoungDiagram.ofPartition lam).cells,
        (YoungDiagram.ofPartition lam).hookLength u ^ 2 =
      n ^ 2 + ∑ u ∈ (YoungDiagram.ofPartition lam).cells,
        (YoungDiagram.cellContent u).natAbs ^ 2 := by
  simpa [YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition lam).sum_hookLength_sq

/-- Sum-of-squares identity for hook lengths and contents on any partition `lam : n.Partition`
(in `ℤ`, generalizing `1 ≤ n` in `arXiv:2403.05072`). -/
theorem sum_hookLength_sq_int {n : ℕ} (lam : n.Partition) :
    ∑ u ∈ (YoungDiagram.ofPartition lam).cells,
        ((YoungDiagram.ofPartition lam).hookLength u : ℤ) ^ 2 =
      (n : ℤ) ^ 2 + ∑ u ∈ (YoungDiagram.ofPartition lam).cells, YoungDiagram.cellContent u ^ 2 := by
  simpa [YoungDiagram.card_ofPartition] using
    (YoungDiagram.ofPartition lam).sum_hookLength_sq_int

end Nat.Partition

namespace YoungDiagram

/-! ### Outside-cell / subdiagram restriction (`ν ≤ μ`) -/

private theorem hook_mono {ν μ : YoungDiagram} (h : ν ≤ μ) (u : ℕ × ℕ) :
    ν.hook u ⊆ μ.hook u := by
  intro d hd
  rw [mem_hook] at hd ⊢
  rcases hd with rfl | ⟨hdν, h1, h2⟩ | ⟨hdν, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨h hdν, h1, h2⟩)
  · exact Or.inr (Or.inr ⟨h hdν, h1, h2⟩)

private theorem contentArmLeg_mono {ν μ : YoungDiagram} (h : ν ≤ μ) (u : ℕ × ℕ) :
    ν.contentArmLeg u ⊆ μ.contentArmLeg u := by
  intro v hv
  rw [mem_contentArmLeg] at hv ⊢
  exact ⟨h hv.1, hv.2⟩

/-- Monotonicity of `hookTriples` under diagram inclusion `ν ≤ μ`. -/
theorem hookTriples_mono {ν μ : YoungDiagram} (h : ν ≤ μ) :
    ν.hookTriples ⊆ μ.hookTriples := by
  intro p hp
  rw [mem_hookTriples] at hp ⊢
  exact ⟨h hp.1, hook_mono h p.1 hp.2.1, hook_mono h p.1 hp.2.2⟩

/-- Monotonicity of `cellPairs` under diagram inclusion `ν ≤ μ`. -/
theorem cellPairs_mono {ν μ : YoungDiagram} (h : ν ≤ μ) :
    ν.cellPairs ⊆ μ.cellPairs := by
  intro p hp
  rw [mem_cellPairs] at hp ⊢
  exact ⟨h hp.1, h hp.2⟩

/-- Monotonicity of `contentTriples` under diagram inclusion `ν ≤ μ`. -/
theorem contentTriples_mono {ν μ : YoungDiagram} (h : ν ≤ μ) :
    ν.contentTriples ⊆ μ.contentTriples := by
  intro p hp
  rw [mem_contentTriples] at hp ⊢
  exact ⟨h hp.1, contentArmLeg_mono h p.1 hp.2.1, contentArmLeg_mono h p.1 hp.2.2⟩

private theorem mem_hookTriples_iff_mem_cells_of_mem {ν μ : YoungDiagram}
    {p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ μ.hookTriples) :
    p ∈ ν.hookTriples ↔ p.1 ∈ ν ∧ p.2.1 ∈ ν ∧ p.2.2 ∈ ν := by
  rw [mem_hookTriples] at hp ⊢
  rcases hp with ⟨_, hp1, hp2⟩
  constructor
  · rintro ⟨hu, hv1, hv2⟩
    exact ⟨hu, hook_subset_cells hu hv1, hook_subset_cells hu hv2⟩
  · rintro ⟨hu, hv1, hv2⟩
    refine ⟨hu, ?_, ?_⟩
    · rw [mem_hook] at hp1 ⊢
      rcases hp1 with h1 | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨hv1, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hv1, h1, h2⟩)
    · rw [mem_hook] at hp2 ⊢
      rcases hp2 with h1 | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl ⟨hv2, h1, h2⟩)
      · exact Or.inr (Or.inr ⟨hv2, h1, h2⟩)

private theorem mem_contentTriples_iff_fst_mem_of_mem {ν μ : YoungDiagram}
    {p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ μ.contentTriples) :
    p ∈ ν.contentTriples ↔ p.1 ∈ ν := by
  rw [mem_contentTriples] at hp ⊢
  constructor
  · exact fun h ↦ h.1
  · intro hu
    have hmem : ∀ v, v ∈ μ.contentArmLeg p.1 → v ∈ ν.contentArmLeg p.1 := by
      intro v hv
      rw [mem_contentArmLeg] at hv ⊢
      have hle : v.1 ≤ p.1.1 ∧ v.2 ≤ p.1.2 := by
        rcases hv.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      exact ⟨ν.up_left_mem hle.1 hle.2 hu, hv.2⟩
    exact ⟨hu, hmem p.2.1 hp.2.1, hmem p.2.2 hp.2.2⟩

/-- Auxiliary characterization of `x.1 ∈ ν.hookTriples` in terms of
`μ.hookEquivCellPairSumContent x` for arbitrary `ν, μ : YoungDiagram`. -/
theorem hookEquivCellPairSumContent_mem_iff_all {ν μ : YoungDiagram} (x : ↥μ.hookTriples) :
    x.1 ∈ ν.hookTriples ↔
      Sum.elim (fun y ↦ y.1 ∈ ν.cellPairs) (fun y ↦ y.1 ∈ ν.contentTriples)
        (μ.hookEquivCellPairSumContent x) := by
  have hx : x.1 ∈ μ.hookTriples₁ ∪ μ.hookTriples₂ ∪ μ.hookTriples₃ := by
    rw [hookTriples_union_eq]
    exact x.2
  rcases Finset.mem_union.mp hx with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rw [hookEquivCellPairSumContent_of_mem_hookTriples₁ h1, Sum.elim_inl]
      dsimp only
      rw [phi1Equiv_apply, phi1Fun_def, mem_hookTriples_iff_mem_cells_of_mem x.2, mem_cellPairs]
      have hinv := phi1InvFun_phi1Fun h1
      rw [phi1Fun_def, phi1InvFun_def] at hinv
      have hfst : x.1.1 = (min x.1.2.1.1 x.1.2.2.1, min x.1.2.1.2 x.1.2.2.2) :=
        (congrArg Prod.fst hinv).symm
      constructor
      · exact fun ⟨_, hv1, hv2⟩ ↦ ⟨hv1, hv2⟩
      · rintro ⟨hv1, hv2⟩
        refine ⟨?_, hv1, hv2⟩
        rw [hfst]
        exact ν.up_left_mem (min_le_left _ _) (min_le_left _ _) hv1
    · rw [hookEquivCellPairSumContent_of_mem_hookTriples₂ h2, Sum.elim_inl]
      dsimp only
      rw [phi2Equiv_apply, mem_hookTriples_iff_mem_cells_of_mem x.2, mem_cellPairs]
      rcases x with ⟨⟨u, v₁, v₂⟩, hxmem⟩
      dsimp only
      rw [mem_hookTriples₂] at h2
      dsimp only at h2
      rcases h2 with ⟨_, _, _, hcases⟩
      rcases hcases with ⟨h1r, h2r, h1c, h2c, hdiag⟩ | ⟨h1c, h2c, h1r, h2r, hdiag⟩
      · rcases lt_trichotomy v₁.2 v₂.2 with hlt | heq | hgt
        · have hphi : phi2Fun u v₁ v₂ = ((u.2, v₁.2), v₂) := by
            rw [phi2Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_left hlt]
          rw [hphi]; dsimp only
          constructor
          · rintro ⟨_, hv1, hv2⟩
            exact ⟨ν.up_left_mem (by omega) le_rfl hv1, hv2⟩
          · rintro ⟨_, hv2⟩
            have hv1 : v₁ ∈ ν := ν.up_left_mem (by omega) hlt.le hv2
            exact ⟨ν.up_left_mem h1r.symm.le h1c.le hv1, hv1, hv2⟩
        · have hphi : phi2Fun u v₁ v₂ = (v₁, (u.2, u.2)) := by
            rw [phi2Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_right (by omega),
              ite_eq_right (by omega)]
          rw [hphi]; dsimp only
          constructor
          · rintro ⟨hu, hv1, _⟩
            exact ⟨hv1, ν.up_left_mem (by omega) le_rfl hu⟩
          · rintro ⟨hv1, _⟩
            have hv2 : v₂ ∈ ν := ν.up_left_mem (by omega) (by omega) hv1
            exact ⟨ν.up_left_mem h1r.symm.le h1c.le hv1, hv1, hv2⟩
        · have hphi : phi2Fun u v₁ v₂ = (v₁, (u.2, v₂.2)) := by
            rw [phi2Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_right hgt.asymm, ite_eq_left hgt]
          rw [hphi]; dsimp only
          constructor
          · rintro ⟨_, hv1, hv2⟩
            exact ⟨hv1, ν.up_left_mem (by omega) le_rfl hv2⟩
          · rintro ⟨hv1, _⟩
            have hv2 : v₂ ∈ ν := ν.up_left_mem (by omega) hgt.le hv1
            exact ⟨ν.up_left_mem h1r.symm.le h1c.le hv1, hv1, hv2⟩
      · have hnot : ¬ (v₁.1 = u.1 ∧ v₂.1 = u.1) := fun hrow ↦ by omega
        rcases lt_trichotomy v₁.1 v₂.1 with hlt | heq | hgt
        · have hphi : phi2Fun u v₁ v₂ = ((v₁.1, u.1), v₂) := by
            rw [phi2Fun_def, ite_eq_right hnot, ite_eq_left hlt]
          rw [hphi]; dsimp only
          constructor
          · rintro ⟨_, hv1, hv2⟩
            exact ⟨ν.up_left_mem le_rfl (by omega) hv1, hv2⟩
          · rintro ⟨_, hv2⟩
            have hv1 : v₁ ∈ ν := ν.up_left_mem hlt.le (by omega) hv2
            exact ⟨ν.up_left_mem h1r.le h1c.symm.le hv1, hv1, hv2⟩
        · have hphi : phi2Fun u v₁ v₂ = ((u.1, u.1), v₂) := by
            rw [phi2Fun_def, ite_eq_right hnot, ite_eq_right (by omega),
              ite_eq_right (by omega)]
          rw [hphi]; dsimp only
          constructor
          · rintro ⟨hu, _, hv2⟩
            exact ⟨ν.up_left_mem le_rfl (by omega) hu, hv2⟩
          · rintro ⟨_, hv2⟩
            have hv1 : v₁ ∈ ν := ν.up_left_mem (by omega) (by omega) hv2
            exact ⟨ν.up_left_mem h2r.le h2c.symm.le hv2, hv1, hv2⟩
        · have hphi : phi2Fun u v₁ v₂ = (v₁, (v₂.1, u.1)) := by
            rw [phi2Fun_def, ite_eq_right hnot, ite_eq_right hgt.asymm, ite_eq_left hgt]
          rw [hphi]; dsimp only
          constructor
          · rintro ⟨_, hv1, hv2⟩
            exact ⟨hv1, ν.up_left_mem le_rfl (by omega) hv2⟩
          · rintro ⟨hv1, _⟩
            have hv2 : v₂ ∈ ν := ν.up_left_mem hgt.le (by omega) hv1
            exact ⟨ν.up_left_mem h1r.le h1c.symm.le hv1, hv1, hv2⟩
  · rw [hookEquivCellPairSumContent_of_mem_hookTriples₃ h3, Sum.elim_inr]
    have himg := (μ.phi3Equiv ⟨x.1, h3⟩).2
    rw [phi3Equiv_apply] at himg
    rw [phi3Equiv_apply, mem_hookTriples_iff_mem_cells_of_mem x.2,
      mem_contentTriples_iff_fst_mem_of_mem himg]
    rcases x with ⟨⟨u, v₁, v₂⟩, hxmem⟩
    dsimp only
    rw [mem_hookTriples₃] at h3
    dsimp only at h3
    rcases h3 with ⟨_, _, _, hcases⟩
    rcases hcases with ⟨h1r, h2r, h1c, h2c, _⟩ | ⟨h1c, h2c, h1r, h2r, _⟩
    · rcases lt_trichotomy v₁.2 v₂.2 with hlt | heq | hgt
      · have hphi : phi3Fun u v₁ v₂ = (v₂, v₁, u) := by
          rw [phi3Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_left hlt]
        rw [hphi]; dsimp only
        exact ⟨fun ⟨_, _, hv2⟩ ↦ hv2, fun hv2 ↦
          ⟨ν.up_left_mem h2r.symm.le h2c.le hv2, ν.up_left_mem (by omega) hlt.le hv2, hv2⟩⟩
      · have hphi : phi3Fun u v₁ v₂ = (v₁, u, u) := by
          rw [phi3Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_right (by omega),
            ite_eq_right (by omega)]
        rw [hphi]; dsimp only
        exact ⟨fun ⟨_, hv1, _⟩ ↦ hv1, fun hv1 ↦
          ⟨ν.up_left_mem h1r.symm.le h1c.le hv1, hv1, ν.up_left_mem (by omega) (by omega) hv1⟩⟩
      · have hphi : phi3Fun u v₁ v₂ = (v₁, u, v₂) := by
          rw [phi3Fun_def, ite_eq_left ⟨h1r, h2r⟩, ite_eq_right hgt.asymm, ite_eq_left hgt]
        rw [hphi]; dsimp only
        exact ⟨fun ⟨_, hv1, _⟩ ↦ hv1, fun hv1 ↦
          ⟨ν.up_left_mem h1r.symm.le h1c.le hv1, hv1, ν.up_left_mem (by omega) hgt.le hv1⟩⟩
    · have hnot : ¬ (v₁.1 = u.1 ∧ v₂.1 = u.1) := fun hrow ↦ by omega
      rcases lt_trichotomy v₁.1 v₂.1 with hlt | heq | hgt
      · have hphi : phi3Fun u v₁ v₂ = (v₂, v₁, u) := by
          rw [phi3Fun_def, ite_eq_right hnot, ite_eq_left hlt]
        rw [hphi]; dsimp only
        exact ⟨fun ⟨_, _, hv2⟩ ↦ hv2, fun hv2 ↦
          ⟨ν.up_left_mem h2r.le h2c.symm.le hv2, ν.up_left_mem hlt.le (by omega) hv2, hv2⟩⟩
      · have hphi : phi3Fun u v₁ v₂ = (v₁, u, u) := by
          rw [phi3Fun_def, ite_eq_right hnot, ite_eq_right (by omega),
            ite_eq_right (by omega)]
        rw [hphi]; dsimp only
        exact ⟨fun ⟨_, hv1, _⟩ ↦ hv1, fun hv1 ↦
          ⟨ν.up_left_mem h1r.le h1c.symm.le hv1, hv1, ν.up_left_mem (by omega) (by omega) hv1⟩⟩
      · have hphi : phi3Fun u v₁ v₂ = (v₁, u, v₂) := by
          rw [phi3Fun_def, ite_eq_right hnot, ite_eq_right hgt.asymm, ite_eq_left hgt]
        rw [hphi]; dsimp only
        exact ⟨fun ⟨_, hv1, _⟩ ↦ hv1, fun hv1 ↦
          ⟨ν.up_left_mem h1r.le h1c.symm.le hv1, hv1, ν.up_left_mem hgt.le (by omega) hv1⟩⟩

/-- The combined bijection `hookEquivCellPairSumContent` restricts cleanly to every subdiagram
`ν ≤ μ`: a triple in `H(μ)` lies in `H(ν)` iff its image lies in `N(ν)` or `C(ν)` (Section 2,
Outside-Cell Remark, lines 437–444 of `arXiv:2403.05072`). -/
theorem hookEquivCellPairSumContent_mem_iff {ν μ : YoungDiagram} (h : ν ≤ μ)
    (x : ↥μ.hookTriples) :
    x.1 ∈ ν.hookTriples ↔
      Sum.elim (fun y ↦ y.1 ∈ ν.cellPairs) (fun y ↦ y.1 ∈ ν.contentTriples)
        (μ.hookEquivCellPairSumContent x) := by
  constructor
  · intro hxν
    exact (hookEquivCellPairSumContent_mem_iff_all ⟨x.1, hookTriples_mono h hxν⟩).mp hxν
  · intro himg
    rcases hmatch : μ.hookEquivCellPairSumContent x with y | y
    · rw [hmatch, Sum.elim_inl] at himg
      have hsymm :
          μ.hookEquivCellPairSumContent.symm (Sum.inl ⟨y.1, cellPairs_mono h himg⟩) = x := by
        have heq : (⟨y.1, cellPairs_mono h himg⟩ : ↥μ.cellPairs) = y := Subtype.ext rfl
        rw [heq, ← hmatch, Equiv.symm_apply_apply]
      rw [← hsymm, hookEquivCellPairSumContent_mem_iff_all, Equiv.apply_symm_apply, Sum.elim_inl]
      exact himg
    · rw [hmatch, Sum.elim_inr] at himg
      have hsymm :
          μ.hookEquivCellPairSumContent.symm (Sum.inr ⟨y.1, contentTriples_mono h himg⟩) = x := by
        have heq : (⟨y.1, contentTriples_mono h himg⟩ : ↥μ.contentTriples) = y := Subtype.ext rfl
        rw [heq, ← hmatch, Equiv.symm_apply_apply]
      rw [← hsymm, hookEquivCellPairSumContent_mem_iff_all, Equiv.apply_symm_apply, Sum.elim_inr]
      exact himg

/-- Forward map of `hookSdiffEquiv`: sends `H(μ) \ H(ν)` into
`(N(μ) \ N(ν)) ⊕ (C(μ) \ C(ν))`. -/
def hookSdiffToFun {ν μ : YoungDiagram} (h : ν ≤ μ)
    (x : ↥(μ.hookTriples \ ν.hookTriples)) :
    ↥(μ.cellPairs \ ν.cellPairs) ⊕ ↥(μ.contentTriples \ ν.contentTriples) :=
  let hxμ : x.1 ∈ μ.hookTriples := (Finset.mem_sdiff.mp x.2).1
  let hxν : x.1 ∉ ν.hookTriples := (Finset.mem_sdiff.mp x.2).2
  match hmatch : μ.hookEquivCellPairSumContent ⟨x.1, hxμ⟩ with
  | Sum.inl y =>
    have hy : y.1 ∉ ν.cellPairs := fun hyν ↦
      hxν ((hookEquivCellPairSumContent_mem_iff h ⟨x.1, hxμ⟩).mpr
        (by rw [hmatch, Sum.elim_inl]; exact hyν))
    Sum.inl ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩
  | Sum.inr y =>
    have hy : y.1 ∉ ν.contentTriples := fun hyν ↦
      hxν ((hookEquivCellPairSumContent_mem_iff h ⟨x.1, hxμ⟩).mpr
        (by rw [hmatch, Sum.elim_inr]; exact hyν))
    Sum.inr ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, hy⟩⟩

/-- Inverse map of `hookSdiffEquiv`: sends `(N(μ) \ N(ν)) ⊕ (C(μ) \ C(ν))` into
`H(μ) \ H(ν)`. -/
def hookSdiffInvFun {ν μ : YoungDiagram} (h : ν ≤ μ) :
    ↥(μ.cellPairs \ ν.cellPairs) ⊕ ↥(μ.contentTriples \ ν.contentTriples) →
      ↥(μ.hookTriples \ ν.hookTriples)
  | Sum.inl y =>
    let hyμ : y.1 ∈ μ.cellPairs := (Finset.mem_sdiff.mp y.2).1
    let hyν : y.1 ∉ ν.cellPairs := (Finset.mem_sdiff.mp y.2).2
    let x := μ.hookEquivCellPairSumContent.symm (Sum.inl ⟨y.1, hyμ⟩)
    have hxν : x.1 ∉ ν.hookTriples := fun hxmem ↦ by
      have hiff := (hookEquivCellPairSumContent_mem_iff h x).mp hxmem
      rw [Equiv.apply_symm_apply, Sum.elim_inl] at hiff
      exact hyν hiff
    ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxν⟩⟩
  | Sum.inr y =>
    let hyμ : y.1 ∈ μ.contentTriples := (Finset.mem_sdiff.mp y.2).1
    let hyν : y.1 ∉ ν.contentTriples := (Finset.mem_sdiff.mp y.2).2
    let x := μ.hookEquivCellPairSumContent.symm (Sum.inr ⟨y.1, hyμ⟩)
    have hxν : x.1 ∉ ν.hookTriples := fun hxmem ↦ by
      have hiff := (hookEquivCellPairSumContent_mem_iff h x).mp hxmem
      rw [Equiv.apply_symm_apply, Sum.elim_inr] at hiff
      exact hyν hiff
    ⟨x.1, Finset.mem_sdiff.mpr ⟨x.2, hxν⟩⟩

/-- `hookSdiffInvFun` is a left inverse to `hookSdiffToFun`. -/
theorem hookSdiffInvFun_hookSdiffToFun {ν μ : YoungDiagram} (h : ν ≤ μ)
    (x : ↥(μ.hookTriples \ ν.hookTriples)) :
    hookSdiffInvFun h (hookSdiffToFun h x) = x := by
  apply Subtype.ext
  dsimp only [hookSdiffToFun]
  split
  · next y hmatch =>
    dsimp only [hookSdiffInvFun]
    have heq : (⟨y.1, y.2⟩ : ↥μ.cellPairs) = y := Subtype.ext rfl
    rw [heq, ← hmatch, Equiv.symm_apply_apply]
  · next y hmatch =>
    dsimp only [hookSdiffInvFun]
    have heq : (⟨y.1, y.2⟩ : ↥μ.contentTriples) = y := Subtype.ext rfl
    rw [heq, ← hmatch, Equiv.symm_apply_apply]

/-- `hookSdiffToFun` is a left inverse to `hookSdiffInvFun`. -/
theorem hookSdiffToFun_hookSdiffInvFun {ν μ : YoungDiagram} (h : ν ≤ μ)
    (y : ↥(μ.cellPairs \ ν.cellPairs) ⊕ ↥(μ.contentTriples \ ν.contentTriples)) :
    hookSdiffToFun h (hookSdiffInvFun h y) = y := by
  rcases y with y | y
  · dsimp only [hookSdiffInvFun, hookSdiffToFun]
    have happly : μ.hookEquivCellPairSumContent
        (μ.hookEquivCellPairSumContent.symm (Sum.inl ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)) =
        Sum.inl ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ :=
      Equiv.apply_symm_apply _ _
    split
    · next z hmatch =>
      have hz : z.1 = y.1 :=
        congrArg Subtype.val (Sum.inl.inj (hmatch.symm.trans happly))
      exact congrArg Sum.inl (Subtype.ext hz)
    · next z hmatch =>
      exact absurd (hmatch.symm.trans happly) (by simp)
  · dsimp only [hookSdiffInvFun, hookSdiffToFun]
    have happly : μ.hookEquivCellPairSumContent
        (μ.hookEquivCellPairSumContent.symm (Sum.inr ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩)) =
        Sum.inr ⟨y.1, (Finset.mem_sdiff.mp y.2).1⟩ :=
      Equiv.apply_symm_apply _ _
    split
    · next z hmatch =>
      exact absurd (hmatch.symm.trans happly) (by simp)
    · next z hmatch =>
      have hz : z.1 = y.1 :=
        congrArg Subtype.val (Sum.inr.inj (hmatch.symm.trans happly))
      exact congrArg Sum.inr (Subtype.ext hz)

/-- Restriction of `hookEquivCellPairSumContent` to the complement of any subdiagram `ν ≤ μ`:
$H(\mu) \setminus H(\nu) \simeq (N(\mu) \setminus N(\nu)) \oplus (C(\mu) \setminus C(\nu))$. -/
def hookSdiffEquiv {ν μ : YoungDiagram} (h : ν ≤ μ) :
    ↥(μ.hookTriples \ ν.hookTriples) ≃
      ↥(μ.cellPairs \ ν.cellPairs) ⊕ ↥(μ.contentTriples \ ν.contentTriples) where
  toFun := hookSdiffToFun h
  invFun := hookSdiffInvFun h
  left_inv := hookSdiffInvFun_hookSdiffToFun h
  right_inv := hookSdiffToFun_hookSdiffInvFun h

/-- Forward action of `YoungDiagram.hookSdiffEquiv` via `hookSdiffToFun`. -/
@[simp]
theorem hookSdiffEquiv_apply {ν μ : YoungDiagram} (h : ν ≤ μ)
    (x : ↥(μ.hookTriples \ ν.hookTriples)) :
    hookSdiffEquiv h x = hookSdiffToFun h x :=
  rfl

/-- Inverse action of `YoungDiagram.hookSdiffEquiv` via `hookSdiffInvFun`. -/
@[simp]
theorem hookSdiffEquiv_symm_apply {ν μ : YoungDiagram} (h : ν ≤ μ)
    (y : ↥(μ.cellPairs \ ν.cellPairs) ⊕ ↥(μ.contentTriples \ ν.contentTriples)) :
    (hookSdiffEquiv h).symm y = hookSdiffInvFun h y :=
  rfl

/-- Subtracting a subdiagram `ν ≤ μ` preserves the cardinality identity between `H(μ) \ H(ν)`
and `(N(μ) \ N(ν)) ⊕ (C(μ) \ C(ν))` (Section 2, Outside-Cell Remark, lines 437–444 of
`arXiv:2403.05072`). -/
theorem card_hookTriples_sdiff {ν μ : YoungDiagram} (h : ν ≤ μ) :
    μ.hookTriples.card - ν.hookTriples.card =
      (μ.cellPairs.card - ν.cellPairs.card) +
        (μ.contentTriples.card - ν.contentTriples.card) := by
  have hcard := Fintype.card_congr (hookSdiffEquiv h)
  simp only [Fintype.card_coe, Fintype.card_sum] at hcard
  rw [Finset.card_sdiff_of_subset (hookTriples_mono h),
    Finset.card_sdiff_of_subset (cellPairs_mono h),
    Finset.card_sdiff_of_subset (contentTriples_mono h)] at hcard
  exact hcard

/-- Outside-cell restriction of `hookEquivCellPairSumContent`: deleting a cell `c` (in particular
an outside corner `c` with `μ.IsCorner c`, for which `(μ.erase c).cells = μ.cells.erase c`)
restricts the bijection to $H(\mu) \setminus H(\mu \setminus \{c\}) \simeq
(N(\mu) \setminus N(\mu \setminus \{c\})) \oplus (C(\mu) \setminus C(\mu \setminus \{c\}))$
(Section 2, Remark, lines 437–444 of `arXiv:2403.05072`). -/
def hookSdiffEquivErase (μ : YoungDiagram) (c : ℕ × ℕ) :
    ↥(μ.hookTriples \ (μ.erase c).hookTriples) ≃
      ↥(μ.cellPairs \ (μ.erase c).cellPairs) ⊕
        ↥(μ.contentTriples \ (μ.erase c).contentTriples) :=
  hookSdiffEquiv (erase_le μ c)

/-- `hookSdiffEquivErase` agrees with `hookSdiffEquiv (erase_le μ c)`. -/
@[simp]
theorem hookSdiffEquivErase_eq (μ : YoungDiagram) (c : ℕ × ℕ) :
    hookSdiffEquivErase μ c = hookSdiffEquiv (erase_le μ c) :=
  rfl

/-- For an outside cell (corner) `c` of `μ`, deleting `c` drops `μ.card` by `1` and equates the
difference of `hookTriples` sizes with the sum of differences of `cellPairs` and `contentTriples`
sizes (`(μ.erase c).cells = μ.cells.erase c`). -/
theorem IsCorner.card_hookTriples_sdiff_erase {μ : YoungDiagram} {c : ℕ × ℕ} (hc : μ.IsCorner c) :
    (μ.erase c).cells = μ.cells.erase c ∧
      μ.hookTriples.card - (μ.erase c).hookTriples.card =
        (μ.cellPairs.card - (μ.erase c).cellPairs.card) +
          (μ.contentTriples.card - (μ.erase c).contentTriples.card) :=
  ⟨hc.cells_erase, card_hookTriples_sdiff (erase_le μ c)⟩

end YoungDiagram

/-! ### Concrete witnesses from Example `objex` and Figures `hn` and `hc` -/

namespace Nat.Partition

private theorem mem_ofPartition_of_sorted {n : ℕ} {lam : n.Partition} {xs : List ℕ}
    (hsort : lam.parts.sort (· ≥ ·) = xs) (i j : ℕ) :
    (i, j) ∈ YoungDiagram.ofPartition lam ↔ j < xs.getD i 0 := by
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_ofPartition, hsort]

private theorem sort_ofSums_eq {n : ℕ} {xs : List ℕ}
    (hsum : (xs : Multiset ℕ).sum = n)
    (hpos : ∀ a ∈ xs, a ≠ 0)
    (hsort : xs.SortedGE) :
    (Nat.Partition.ofSums n xs hsum).parts.sort (· ≥ ·) = xs := by
  have hparts : (Nat.Partition.ofSums n xs hsum).parts = xs := by
    simp only [Nat.Partition.ofSums, Multiset.filter_coe, Multiset.coe_eq_coe]
    rw [List.filter_eq_self.mpr]
    intro a ha
    simpa using hpos a ha
  rw [hparts, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ hsort.pairwise

/-- Concrete verification of `phi1Equiv` on the Example `objex` triple in `(5, 5, 4, 2)` and
all three examples in Figure `hn` (`(4, 4, 3, 2)`, `(4, 3, 2)`, `(3, 3, 2)`). -/
theorem phi1Equiv_example5542_and_hn_witnesses :
    (∃ h : ((0, 2), (0, 3), (2, 2)) ∈ (YoungDiagram.ofPartition example5542).hookTriples₁,
      ((YoungDiagram.ofPartition example5542).phi1Equiv
        ⟨((0, 2), (0, 3), (2, 2)), h⟩ : (ℕ × ℕ) × (ℕ × ℕ)) = ((0, 3), (2, 2))) ∧
    (∃ h : ((0, 2), (0, 3), (2, 2)) ∈
        (YoungDiagram.ofPartition (Nat.Partition.ofSums 13 {4, 4, 3, 2} (by decide))).hookTriples₁,
      ((YoungDiagram.ofPartition (Nat.Partition.ofSums 13 {4, 4, 3, 2} (by decide))).phi1Equiv
        ⟨((0, 2), (0, 3), (2, 2)), h⟩ : (ℕ × ℕ) × (ℕ × ℕ)) = ((0, 3), (2, 2))) ∧
    (∃ h : ((0, 1), (0, 1), (2, 1)) ∈
        (YoungDiagram.ofPartition (Nat.Partition.ofSums 9 {4, 3, 2} (by decide))).hookTriples₁,
      ((YoungDiagram.ofPartition (Nat.Partition.ofSums 9 {4, 3, 2} (by decide))).phi1Equiv
        ⟨((0, 1), (0, 1), (2, 1)), h⟩ : (ℕ × ℕ) × (ℕ × ℕ)) = ((0, 1), (2, 1))) ∧
    (∃ h : ((0, 1), (0, 1), (0, 1)) ∈
        (YoungDiagram.ofPartition (Nat.Partition.ofSums 8 {3, 3, 2} (by decide))).hookTriples₁,
      ((YoungDiagram.ofPartition (Nat.Partition.ofSums 8 {3, 3, 2} (by decide))).phi1Equiv
        ⟨((0, 1), (0, 1), (0, 1)), h⟩ : (ℕ × ℕ) × (ℕ × ℕ)) = ((0, 1), (0, 1))) := by
  have hs5542 : example5542.parts.sort (· ≥ ·) = [5, 5, 4, 2] := by
    rw [example5542_parts]
    change (([5, 5, 4, 2] : List ℕ) : Multiset ℕ).sort (· ≥ ·) = [5, 5, 4, 2]
    rw [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ (by decide)
  have hs4432 : (Nat.Partition.ofSums 13 ([4, 4, 3, 2] : List ℕ) (by decide)).parts.sort (· ≥ ·) =
      [4, 4, 3, 2] :=
    sort_ofSums_eq (by decide) (by decide) (by decide)
  have hs432 : (Nat.Partition.ofSums 9 ([4, 3, 2] : List ℕ) (by decide)).parts.sort (· ≥ ·) =
      [4, 3, 2] :=
    sort_ofSums_eq (by decide) (by decide) (by decide)
  have hs332 : (Nat.Partition.ofSums 8 ([3, 3, 2] : List ℕ) (by decide)).parts.sort (· ≥ ·) =
      [3, 3, 2] :=
    sort_ofSums_eq (by decide) (by decide) (by decide)
  refine ⟨⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, rfl⟩, ⟨?_, rfl⟩⟩
  · rw [YoungDiagram.mem_hookTriples₁, YoungDiagram.mem_hookTriples]
    refine ⟨⟨(mem_ofPartition_of_sorted hs5542 0 2).mpr (by decide),
        YoungDiagram.mem_hook.mpr (Or.inr (Or.inl
          ⟨(mem_ofPartition_of_sorted hs5542 0 3).mpr (by decide), rfl, by dsimp; omega⟩)),
        YoungDiagram.mem_hook.mpr (Or.inr (Or.inr
          ⟨(mem_ofPartition_of_sorted hs5542 2 2).mpr (by decide), rfl, by dsimp; omega⟩))⟩,
      Or.inl ⟨by decide, by decide⟩⟩
  · rw [YoungDiagram.mem_hookTriples₁, YoungDiagram.mem_hookTriples]
    refine ⟨⟨(mem_ofPartition_of_sorted hs4432 0 2).mpr (by decide),
        YoungDiagram.mem_hook.mpr (Or.inr (Or.inl
          ⟨(mem_ofPartition_of_sorted hs4432 0 3).mpr (by decide), rfl, by dsimp; omega⟩)),
        YoungDiagram.mem_hook.mpr (Or.inr (Or.inr
          ⟨(mem_ofPartition_of_sorted hs4432 2 2).mpr (by decide), rfl, by dsimp; omega⟩))⟩,
      Or.inl ⟨by decide, by decide⟩⟩
  · rw [YoungDiagram.mem_hookTriples₁, YoungDiagram.mem_hookTriples]
    refine ⟨⟨(mem_ofPartition_of_sorted hs432 0 1).mpr (by decide),
        YoungDiagram.mem_hook_self,
        YoungDiagram.mem_hook.mpr (Or.inr (Or.inr
          ⟨(mem_ofPartition_of_sorted hs432 2 1).mpr (by decide), rfl, by dsimp; omega⟩))⟩,
      Or.inr (Or.inl rfl)⟩
  · rw [YoungDiagram.mem_hookTriples₁, YoungDiagram.mem_hookTriples]
    refine ⟨⟨(mem_ofPartition_of_sorted hs332 0 1).mpr (by decide),
        YoungDiagram.mem_hook_self, YoungDiagram.mem_hook_self⟩,
      Or.inr (Or.inl rfl)⟩

/-- Concrete verification of `phi3Equiv` on both examples in Figure `hc`:
`(3, 3, 2, 1, 1)` and `(5, 5, 2)`. -/
theorem phi3Equiv_hc_witnesses :
    (∃ h : ((1, 0), (4, 0), (3, 0)) ∈
        (YoungDiagram.ofPartition
          (Nat.Partition.ofSums 10 {3, 3, 2, 1, 1} (by decide))).hookTriples₃,
      ((YoungDiagram.ofPartition (Nat.Partition.ofSums 10 {3, 3, 2, 1, 1} (by decide))).phi3Equiv
        ⟨((1, 0), (4, 0), (3, 0)), h⟩ : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) =
          ((4, 0), (1, 0), (3, 0))) ∧
    (∃ h : ((1, 1), (1, 3), (1, 3)) ∈
        (YoungDiagram.ofPartition (Nat.Partition.ofSums 12 {5, 5, 2} (by decide))).hookTriples₃,
      ((YoungDiagram.ofPartition (Nat.Partition.ofSums 12 {5, 5, 2} (by decide))).phi3Equiv
        ⟨((1, 1), (1, 3), (1, 3)), h⟩ : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)) =
          ((1, 3), (1, 1), (1, 1))) := by
  have hs33211 :
      (Nat.Partition.ofSums 10 ([3, 3, 2, 1, 1] : List ℕ) (by decide)).parts.sort (· ≥ ·) =
        [3, 3, 2, 1, 1] :=
    sort_ofSums_eq (by decide) (by decide) (by decide)
  have hs552 :
      (Nat.Partition.ofSums 12 ([5, 5, 2] : List ℕ) (by decide)).parts.sort (· ≥ ·) =
        [5, 5, 2] :=
    sort_ofSums_eq (by decide) (by decide) (by decide)
  refine ⟨⟨?_, by simp [YoungDiagram.phi3Fun_def]⟩, ⟨?_, by simp [YoungDiagram.phi3Fun_def]⟩⟩
  · rw [YoungDiagram.mem_hookTriples₃]
    refine ⟨(mem_ofPartition_of_sorted hs33211 1 0).mpr (by decide),
      (mem_ofPartition_of_sorted hs33211 4 0).mpr (by decide),
      (mem_ofPartition_of_sorted hs33211 3 0).mpr (by decide),
      Or.inr ⟨rfl, rfl, by decide, by decide, by decide⟩⟩
  · rw [YoungDiagram.mem_hookTriples₃]
    refine ⟨(mem_ofPartition_of_sorted hs552 1 1).mpr (by decide),
      (mem_ofPartition_of_sorted hs552 1 3).mpr (by decide),
      (mem_ofPartition_of_sorted hs552 1 3).mpr (by decide),
      Or.inl ⟨rfl, rfl, by decide, by decide, by decide⟩⟩

/-- Concrete verification of `Nat.Partition.sum_hookLength_sq` on `example5542` and the
partitions `(4, 4, 3, 2)`, `(3, 3, 2)`, `(5, 5, 2)` from Figures `hn` and `hc`. -/
theorem sum_hookLength_sq_concrete_witnesses :
    (∑ u ∈ (YoungDiagram.ofPartition example5542).cells,
        (YoungDiagram.ofPartition example5542).hookLength u ^ 2 =
      16 ^ 2 + ∑ u ∈ (YoungDiagram.ofPartition example5542).cells,
        (YoungDiagram.cellContent u).natAbs ^ 2) ∧
    (let p4432 := Nat.Partition.ofSums 13 {4, 4, 3, 2} (by decide)
      ∑ u ∈ (YoungDiagram.ofPartition p4432).cells,
        (YoungDiagram.ofPartition p4432).hookLength u ^ 2 =
      13 ^ 2 + ∑ u ∈ (YoungDiagram.ofPartition p4432).cells,
        (YoungDiagram.cellContent u).natAbs ^ 2) ∧
    (let p332 := Nat.Partition.ofSums 8 {3, 3, 2} (by decide)
      ∑ u ∈ (YoungDiagram.ofPartition p332).cells,
        (YoungDiagram.ofPartition p332).hookLength u ^ 2 =
      8 ^ 2 + ∑ u ∈ (YoungDiagram.ofPartition p332).cells,
        (YoungDiagram.cellContent u).natAbs ^ 2) ∧
    (let p552 := Nat.Partition.ofSums 12 {5, 5, 2} (by decide)
      ∑ u ∈ (YoungDiagram.ofPartition p552).cells,
        (YoungDiagram.ofPartition p552).hookLength u ^ 2 =
      12 ^ 2 + ∑ u ∈ (YoungDiagram.ofPartition p552).cells,
        (YoungDiagram.cellContent u).natAbs ^ 2) :=
  ⟨sum_hookLength_sq example5542,
   sum_hookLength_sq _,
   sum_hookLength_sq _,
   sum_hookLength_sq _⟩

end Nat.Partition
