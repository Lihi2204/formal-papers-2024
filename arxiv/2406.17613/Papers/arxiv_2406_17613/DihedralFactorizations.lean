module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Ben Geloun, Sanjaye Ramgoolam,
   "Counting of surfaces and computational complexity in column sums of symmetric group
   character tables", arXiv:2406.17613 (v1), https://arxiv.org/abs/2406.17613v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17613.CycleFactorizations
public import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Dihedral Cycle-Orbit Decomposition and Two-Cycle Connected Factorizations

This module formalizes Section 6.2 (`\label{2cyclefacto}`, Figures 8–9, and lines 2125–2138) of
`arXiv:2406.17613v1` under standard Lean axioms on canonical shared carriers (`Equiv.Perm`,
`Equiv.Perm.finSumPerm`, and `Quotient (Equiv.Perm.SameCycle.setoid σ)`):

1. **Dihedral action on cycle orbits**: `cycleLength`, `dihedralCyclePerm`, `dihedralEvenSignSet`,
   exact fixed-point formulas `fixedPointCount_of_isDihedralFactor` for
   $(\sigma_1, \sigma_1 \sigma)$, orbit-count decomposition `card_fixed_add_two_mul_paired_cycles`,
   exact fiber cardinality `card_isDihedralFactor_fiber` for a prescribed $(\pi, S)$, and fiberwise
   product equivalence `lengthPreservingInvolutionsEquiv` across cycle-length sectors.
2. **Disconnected vs. pairwise connected two-cycle factorizations (Theorem 9)**: `twoBlockCycle`
   ($(1, \dots, n)(n + 1, \dots, n + n')$), impossibility of cross-cycle $[2^*, 1^*]$ splittings
   when $n \ne n'$ (`not_exists_twoBlockCycle_splitting_of_ne`), explicit cross-block involutive
   factor `twoBlockCrossFactor1`, exact count $n$ of cross-block $[2^n]$ splittings when $n = n'$
   (`card_twoBlockCycle_splittings_trans`, `card_twoBlockCycle_splittings_mul`), and the concrete
   $n = n' = 4$ benchmark from Figures 8–9 (`twoBlockCycle_four_benchmark`).

## Main declarations

- `Papers.arxiv_2406_17613.cycleLength`,
  `Papers.arxiv_2406_17613.dihedralCyclePerm`,
  `Papers.arxiv_2406_17613.dihedralEvenSignSet`,
  `Papers.arxiv_2406_17613.fixedPointCount_of_isDihedralFactor`,
  `Papers.arxiv_2406_17613.card_fixed_add_two_mul_paired_cycles`,
  `Papers.arxiv_2406_17613.card_isDihedralFactor_fiber`,
  `Papers.arxiv_2406_17613.lengthPreservingInvolutionsEquiv`.
- `Papers.arxiv_2406_17613.twoBlockCycle`,
  `Papers.arxiv_2406_17613.not_exists_twoBlockCycle_splitting_of_ne`,
  `Papers.arxiv_2406_17613.twoBlockCrossFactor1`,
  `Papers.arxiv_2406_17613.card_twoBlockCycle_splittings_trans`,
  `Papers.arxiv_2406_17613.card_twoBlockCycle_splittings_mul`,
  `Papers.arxiv_2406_17613.twoBlockCycle_four_benchmark`.

## Source correspondence

- `Column_Sum_CC_V18.tex` (`arXiv:2406.17613v1`):
  - Section 6.2, Theorem 9 (`\label{2cyclefacto}`, Figures 8–9) and lines 2125–2138:
    `cycleLength`, `dihedralCyclePerm`, `dihedralEvenSignSet`,
    `fixedPointCount_of_isDihedralFactor`, `card_fixed_add_two_mul_paired_cycles`,
    `card_isDihedralFactor_fiber`, `lengthPreservingInvolutionsEquiv`, `twoBlockCycle`,
    `not_exists_twoBlockCycle_splitting_of_ne`, `twoBlockCrossFactor1`,
    `card_twoBlockCycle_splittings_trans`, `card_twoBlockCycle_splittings_mul`,
    `twoBlockCycle_four_benchmark`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_17613

open Equiv
open scoped BigOperators Nat

/-! ### 1. Dihedral Orbit Decomposition of $[2^*, 1^*]$ Factorizations -/

/-- Length of a cycle orbit of $\sigma \in S_n$, defined via `Function.minimalPeriod`. -/
noncomputable def cycleLength {n : ℕ} (σ : Perm (Fin n)) :
    Quotient (Perm.SameCycle.setoid σ) → ℕ :=
  Quotient.lift (Function.minimalPeriod σ) fun x y h ↦ by
    rw [← Perm.ncard_setOf_sameCycle, ← Perm.ncard_setOf_sameCycle]
    exact congrArg Set.ncard (Set.ext fun z ↦ ⟨h.symm.trans, h.trans⟩)

@[simp, grind =] theorem cycleLength_mk {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    cycleLength σ (Quotient.mk _ x) = Function.minimalPeriod σ x := rfl

/-- Every cycle orbit of $\sigma \in S_n$ has positive length. -/
theorem cycleLength_pos {n : ℕ} (σ : Perm (Fin n)) (c : Quotient (Perm.SameCycle.setoid σ)) :
    0 < cycleLength σ c :=
  Quotient.inductionOn c fun x ↦ Function.IsPeriodicPt.minimalPeriod_pos (orderOf_pos σ)
    (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one,
      Perm.one_apply])

/-- Number of cycle orbits of $\sigma$ of length $m$ equals the part multiplicity of $m$ in
`σ.partition.parts`. -/
theorem card_cycleLength_eq {n : ℕ} (σ : Perm (Fin n)) (m : ℕ) :
    Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // cycleLength σ c = m} =
      σ.partition.parts.count m := by
  classical
  have : Fintype (Quotient (Perm.SameCycle.setoid σ)) := Fintype.ofFinite _
  have hmap : (Finset.univ : Finset (Quotient (Perm.SameCycle.setoid σ))).val.map (cycleLength σ) =
      σ.partition.parts :=
    (Perm.fullCycleType_eq_map_univ σ (Equiv.refl _) (fun _ ↦ rfl)).symm.trans
      (Perm.fullCycleType_def σ)
  rw [← hmap, Multiset.count_map]
  simp_rw [eq_comm (a := m)]
  rw [← Finset.filter_val, ← Finset.card_def,
    ← Fintype.card_of_subtype _ (fun _ ↦ Finset.mem_filter_univ _), Fintype.card_eq_nat_card]

/-- Every `cycleLength σ c` belongs to `σ.partition.parts.toFinset`. -/
theorem cycleLength_mem_toFinset {n : ℕ} (σ : Perm (Fin n))
    (c : Quotient (Perm.SameCycle.setoid σ)) : cycleLength σ c ∈ σ.partition.parts.toFinset := by
  rw [Multiset.mem_toFinset, ← Multiset.count_pos, ← card_cycleLength_eq]
  exact @Nat.card_pos _ ⟨⟨c, rfl⟩⟩ _

/-- Involutive permutation induced on the cycle orbits of $\sigma$ by a dihedral factor
$\sigma_1$. -/
def dihedralCyclePerm {n : ℕ} {σ σ₁ : Perm (Fin n)} (h : IsDihedralFactor σ σ₁) :
    Perm (Quotient (Perm.SameCycle.setoid σ)) :=
  have h1 : ∀ z, σ₁ (σ₁ z) = z := Perm.ext_iff.mp h.1
  Quotient.congr σ₁ fun x y ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨-k, by rw [← hk, h.apply_zpow_apply]⟩,
     fun ⟨k, hk⟩ ↦ ⟨-k, by
       calc (σ ^ (-k)) x = (σ ^ (-k)) (σ₁ (σ₁ x)) := by rw [h1 x]
         _ = σ₁ ((σ ^ k) (σ₁ x)) := (h.apply_zpow_apply k (σ₁ x)).symm
         _ = y := by rw [hk, h1 y]⟩⟩

@[simp, grind =] theorem dihedralCyclePerm_mk {n : ℕ} {σ σ₁ : Perm (Fin n)}
    (h : IsDihedralFactor σ σ₁) (x : Fin n) :
    dihedralCyclePerm h (Quotient.mk _ x) = Quotient.mk _ (σ₁ x) := rfl

@[simp] theorem dihedralCyclePerm_mul_self {n : ℕ} {σ σ₁ : Perm (Fin n)}
    (h : IsDihedralFactor σ σ₁) : dihedralCyclePerm h * dihedralCyclePerm h = 1 :=
  Perm.ext fun c ↦ Quotient.inductionOn c fun x ↦ congrArg (Quotient.mk _) (Perm.ext_iff.mp h.1 x)

/-- Left multiplication by $\sigma$ leaves the induced cycle-orbit permutation unchanged. -/
theorem dihedralCyclePerm_mul_left {n : ℕ} {σ σ₁ : Perm (Fin n)}
    (h : IsDihedralFactor σ σ₁) : dihedralCyclePerm h.mul_left = dihedralCyclePerm h :=
  Perm.ext fun c ↦ Quotient.inductionOn c fun x ↦
    Quotient.sound (Perm.sameCycle_apply_left.mpr (Perm.SameCycle.refl σ (σ₁ x)))

@[simp] theorem cycleLength_dihedralCyclePerm {n : ℕ} {σ σ₁ : Perm (Fin n)}
    (h : IsDihedralFactor σ σ₁) (c : Quotient (Perm.SameCycle.setoid σ)) :
    cycleLength σ (dihedralCyclePerm h c) = cycleLength σ c := by
  have h1a : ∀ z, σ₁ (σ₁ z) = z := Perm.ext_iff.mp h.1
  induction c using Quotient.inductionOn with | _ x =>
    rw [dihedralCyclePerm_mk, cycleLength_mk, cycleLength_mk]
    have hper : ∀ k : ℕ,
        Function.IsPeriodicPt σ k (σ₁ x) ↔ Function.IsPeriodicPt σ k x := fun k ↦ by
      simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]
      have hk := h.apply_zpow_apply (k : ℤ) (σ₁ x)
      rw [zpow_natCast, h1a x, zpow_neg, zpow_natCast, ← inv_pow] at hk
      exact ⟨fun h1 ↦ by rw [h1, h1a x] at hk; simpa using congrArg (σ ^ k) hk,
        fun h2 ↦ σ₁.injective (by rw [hk, h1a x, inv_pow, Perm.inv_eq_iff_eq]; exact h2.symm)⟩
    exact Nat.dvd_antisymm
      ((hper _).mpr (Function.isPeriodicPt_minimalPeriod σ x)).minimalPeriod_dvd
      ((hper _).mp (Function.isPeriodicPt_minimalPeriod σ (σ₁ x))).minimalPeriod_dvd

/-- Subset of $\sigma_1$-fixed even-length cycles of $\sigma$ on which $\sigma_1$ has fixed
points. -/
def dihedralEvenSignSet {n : ℕ} {σ σ₁ : Perm (Fin n)} (h : IsDihedralFactor σ σ₁) :
    Set (Quotient (Perm.SameCycle.setoid σ)) :=
  {c | dihedralCyclePerm h c = c ∧ Even (cycleLength σ c) ∧
    ∃ x : Fin n, Quotient.mk _ x = c ∧ σ₁ x = x}

/-- `dihedralEvenSignSet h` consists of $\sigma_1$-fixed even-length cycle orbits of $\sigma$. -/
theorem dihedralEvenSignSet_subset {n : ℕ} {σ σ₁ : Perm (Fin n)} (h : IsDihedralFactor σ σ₁) :
    dihedralEvenSignSet h ⊆ {c | dihedralCyclePerm h c = c ∧ Even (cycleLength σ c)} :=
  fun _ hc ↦ ⟨hc.1, hc.2.1⟩

private lemma zpow_eq_zpow_iff_dvd {n : ℕ} {σ : Perm (Fin n)} {x : Fin n} {a b : ℤ} :
    (σ ^ a) x = (σ ^ b) x ↔ (Function.minimalPeriod σ x : ℤ) ∣ a - b := by
  have hz : ∀ k : ℤ, (σ ^ k) x = x ↔ (Function.minimalPeriod σ x : ℤ) ∣ k := fun k ↦ by
    rcases Int.eq_nat_or_neg k with ⟨d, rfl | rfl⟩
    · rw [zpow_natCast, Perm.coe_pow, ← Function.IsFixedPt, ← Function.IsPeriodicPt,
        Function.isPeriodicPt_iff_minimalPeriod_dvd, Int.natCast_dvd_natCast]
    · rw [zpow_neg, zpow_natCast, Perm.inv_eq_iff_eq, eq_comm, Perm.coe_pow,
        ← Function.IsFixedPt, ← Function.IsPeriodicPt,
        Function.isPeriodicPt_iff_minimalPeriod_dvd, dvd_neg, Int.natCast_dvd_natCast]
  rw [← hz, show (σ ^ (a - b)) x = (σ ^ b)⁻¹ ((σ ^ a) x) by
    rw [sub_eq_neg_add, zpow_add, zpow_neg, Perm.mul_apply], Perm.inv_eq_iff_eq]

private noncomputable def orbitCoord {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) : ℕ :=
  let c := Quotient.mk (Perm.SameCycle.setoid σ) x
  (Quotient.exact (Quotient.out_eq c)).exists_nat_pow_eq.choose % cycleLength σ c

private lemma orbitCoord_spec {n : ℕ} (σ : Perm (Fin n)) (x : Fin n) :
    orbitCoord σ x < cycleLength σ (Quotient.mk _ x) ∧
      (σ ^ (orbitCoord σ x : ℤ)) (Quotient.mk (Perm.SameCycle.setoid σ) x).out = x := by
  let c := Quotient.mk (Perm.SameCycle.setoid σ) x
  refine ⟨Nat.mod_lt _ (cycleLength_pos σ c), ?_⟩
  let k := (Quotient.exact (Quotient.out_eq c)).exists_nat_pow_eq.choose
  have hk : (σ ^ (k : ℤ)) c.out = x :=
    (Quotient.exact (Quotient.out_eq c)).exists_nat_pow_eq.choose_spec
  refine (zpow_eq_zpow_iff_dvd.mpr ?_).trans hk
  have hm : Function.minimalPeriod σ c.out = cycleLength σ c := by
    rw [← cycleLength_mk, Quotient.out_eq]
  rw [hm]; refine ⟨-((k / cycleLength σ c : ℕ) : ℤ), ?_⟩
  have hd := congrArg (Nat.cast : ℕ → ℤ) (Nat.div_add_mod k (cycleLength σ c))
  dsimp only [orbitCoord]; push_cast at hd ⊢; linarith

private lemma orbitCoord_unique {n : ℕ} (σ : Perm (Fin n))
    (c : Quotient (Perm.SameCycle.setoid σ)) {r : ℕ} (hr : r < cycleLength σ c) :
    orbitCoord σ ((σ ^ (r : ℤ)) c.out) = r := by
  let x := (σ ^ (r : ℤ)) c.out
  have hc : Quotient.mk (Perm.SameCycle.setoid σ) x = c :=
    (Quotient.sound (s := Perm.SameCycle.setoid σ) ⟨(r : ℤ), rfl⟩).symm.trans (Quotient.out_eq c)
  obtain ⟨hlt, hpow⟩ := orbitCoord_spec σ x; rw [hc] at hlt hpow
  obtain ⟨q, hq⟩ := zpow_eq_zpow_iff_dvd.mp hpow
  have hm : Function.minimalPeriod σ c.out = cycleLength σ c := by
    rw [← cycleLength_mk, Quotient.out_eq]
  rw [hm] at hq; have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq; change orbitCoord σ x = r; omega

private noncomputable def rawDihedral {n : ℕ} (σ : Perm (Fin n))
    (π : Perm (Quotient (Perm.SameCycle.setoid σ)))
    (R : Quotient (Perm.SameCycle.setoid σ) → ℕ) (x : Fin n) : Fin n :=
  let c := Quotient.mk (Perm.SameCycle.setoid σ) x
  (σ ^ ((R c : ℤ) - (orbitCoord σ x : ℤ))) (π c).out

private lemma rawDihedral_zpow_out {n : ℕ} (σ : Perm (Fin n))
    (π : Perm (Quotient (Perm.SameCycle.setoid σ)))
    (hπ_len : ∀ c, cycleLength σ (π c) = cycleLength σ c)
    (R : Quotient (Perm.SameCycle.setoid σ) → ℕ)
    (c : Quotient (Perm.SameCycle.setoid σ)) (k : ℤ) :
    rawDihedral σ π R ((σ ^ k) c.out) = (σ ^ ((R c : ℤ) - k)) (π c).out := by
  let x := (σ ^ k) c.out
  have hc : Quotient.mk (Perm.SameCycle.setoid σ) x = c :=
    (Quotient.sound (s := Perm.SameCycle.setoid σ) ⟨k, rfl⟩).symm.trans (Quotient.out_eq c)
  dsimp [rawDihedral]; rw [hc]; apply zpow_eq_zpow_iff_dvd.mpr
  have hop : (σ ^ (orbitCoord σ x : ℤ)) c.out = (σ ^ k) c.out := by
    have h2 := (orbitCoord_spec σ x).2; rwa [hc] at h2
  have hd := zpow_eq_zpow_iff_dvd.mp hop
  have hm : Function.minimalPeriod σ (π c).out = Function.minimalPeriod σ c.out := by
    calc Function.minimalPeriod σ (π c).out = cycleLength σ (π c) := by
          rw [← cycleLength_mk, Quotient.out_eq]
      _ = cycleLength σ c := hπ_len c
      _ = Function.minimalPeriod σ c.out := by rw [← cycleLength_mk, Quotient.out_eq]
  rw [hm, show ((R c : ℤ) - (orbitCoord σ x : ℤ)) - ((R c : ℤ) - k) =
    -((orbitCoord σ x : ℤ) - k) by omega]; exact dvd_neg.mpr hd

private noncomputable def buildDihedral {n : ℕ} (σ : Perm (Fin n))
    (π : Perm (Quotient (Perm.SameCycle.setoid σ))) (hπ_inv : π * π = 1)
    (hπ_len : ∀ c, cycleLength σ (π c) = cycleLength σ c)
    (R : Quotient (Perm.SameCycle.setoid σ) → ℕ) (hR : ∀ c, R (π c) = R c) : Perm (Fin n) :=
  have hinv : ∀ x, rawDihedral σ π R (rawDihedral σ π R x) = x := fun x ↦ by
    let c := Quotient.mk (Perm.SameCycle.setoid σ) x
    conv_lhs => rw [← (orbitCoord_spec σ x).2, rawDihedral_zpow_out σ π hπ_len R,
      rawDihedral_zpow_out σ π hπ_len R]
    rw [hR c, show π (π c) = c from Perm.ext_iff.mp hπ_inv c, sub_sub_cancel,
      (orbitCoord_spec σ x).2]
  { toFun := rawDihedral σ π R, invFun := rawDihedral σ π R, left_inv := hinv, right_inv := hinv }

private lemma buildDihedral_zpow_out {n : ℕ} (σ : Perm (Fin n))
    (π : Perm (Quotient (Perm.SameCycle.setoid σ))) (hπ_inv : π * π = 1)
    (hπ_len : ∀ c, cycleLength σ (π c) = cycleLength σ c)
    (R : Quotient (Perm.SameCycle.setoid σ) → ℕ) (hR : ∀ c, R (π c) = R c)
    (c : Quotient (Perm.SameCycle.setoid σ)) (k : ℤ) :
    buildDihedral σ π hπ_inv hπ_len R hR ((σ ^ k) c.out) = (σ ^ ((R c : ℤ) - k)) (π c).out :=
  rawDihedral_zpow_out σ π hπ_len R c k

private lemma isDihedralFactor_buildDihedral {n : ℕ} (σ : Perm (Fin n))
    (π : Perm (Quotient (Perm.SameCycle.setoid σ))) (hπ_inv : π * π = 1)
    (hπ_len : ∀ c, cycleLength σ (π c) = cycleLength σ c)
    (R : Quotient (Perm.SameCycle.setoid σ) → ℕ) (hR : ∀ c, R (π c) = R c) :
    ∃ h : IsDihedralFactor σ (buildDihedral σ π hπ_inv hπ_len R hR), dihedralCyclePerm h = π := by
  let σ₁ := buildDihedral σ π hπ_inv hπ_len R hR
  have hπa : ∀ c, π (π c) = c := Perm.ext_iff.mp hπ_inv
  have hhd : IsDihedralFactor σ σ₁ := ⟨Perm.ext σ₁.left_inv, Perm.ext fun x ↦ by
    let c := Quotient.mk (Perm.SameCycle.setoid σ) x; let k : ℤ := orbitCoord σ x
    have hx : x = (σ ^ k) c.out := ((orbitCoord_spec σ x).2).symm
    conv_lhs => rw [hx]
    rw [Perm.mul_apply, Perm.mul_apply, buildDihedral_zpow_out,
      show σ ((σ ^ ((R c : ℤ) - k)) (π c).out) = (σ ^ (1 + ((R c : ℤ) - k))) (π c).out by
        rw [zpow_add, zpow_one, Perm.mul_apply],
      buildDihedral_zpow_out, hR c, hπa c, show (R c : ℤ) - (1 + ((R c : ℤ) - k)) = -1 + k by omega,
      zpow_add, zpow_neg_one, Perm.mul_apply, ← hx]⟩
  refine ⟨hhd, Perm.ext fun c ↦ ?_⟩
  have h0 := buildDihedral_zpow_out σ π hπ_inv hπ_len R hR c 0
  rw [zpow_zero, Perm.one_apply, sub_zero] at h0
  rw [← Quotient.out_eq c, dihedralCyclePerm_mk, Quotient.out_eq, h0]
  exact (Quotient.sound (s := Perm.SameCycle.setoid σ) ⟨(R c : ℤ), rfl⟩).symm.trans
    (Quotient.out_eq (π c))

private noncomputable def shiftOf {n : ℕ} {σ σ₁ : Perm (Fin n)} (_h : IsDihedralFactor σ σ₁)
    (c : Quotient (Perm.SameCycle.setoid σ)) : ℕ := orbitCoord σ (σ₁ c.out)

private lemma shiftOf_spec {n : ℕ} {σ σ₁ : Perm (Fin n)} (h : IsDihedralFactor σ σ₁)
    (c : Quotient (Perm.SameCycle.setoid σ)) :
    shiftOf h c < cycleLength σ c ∧
      (σ ^ (shiftOf h c : ℤ)) (dihedralCyclePerm h c).out = σ₁ c.out := by
  have hp := orbitCoord_spec σ (σ₁ c.out)
  have hmk : Quotient.mk (Perm.SameCycle.setoid σ) (σ₁ c.out) = dihedralCyclePerm h c := by
    rw [← dihedralCyclePerm_mk, Quotient.out_eq]
  rwa [hmk, cycleLength_dihedralCyclePerm] at hp

private lemma shiftOf_symm {n : ℕ} {σ σ₁ : Perm (Fin n)} (h : IsDihedralFactor σ σ₁)
    (c : Quotient (Perm.SameCycle.setoid σ)) :
    shiftOf h (dihedralCyclePerm h c) = shiftOf h c := by
  let π := dihedralCyclePerm h
  have hπa : ∀ q, π (π q) = q := Perm.ext_iff.mp (dihedralCyclePerm_mul_self h)
  have h1a : ∀ x, σ₁ (σ₁ x) = x := Perm.ext_iff.mp h.1
  have hp := congrArg σ₁ (shiftOf_spec h c).2
  rw [h.apply_zpow_apply, h1a c.out] at hp
  have hp2 : σ₁ (π c).out = (σ ^ (shiftOf h c : ℤ)) (π (π c)).out := by
    rw [hπa c, ← hp, ← Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Perm.one_apply]
  have hlt : shiftOf h c < cycleLength σ (π (π c)) := by
    rw [cycleLength_dihedralCyclePerm, cycleLength_dihedralCyclePerm]; exact (shiftOf_spec h c).1
  change orbitCoord σ (σ₁ (π c).out) = _; rw [hp2]; exact orbitCoord_unique σ (π (π c)) hlt

private lemma eq_buildDihedral_shiftOf {n : ℕ} {σ σ₁ : Perm (Fin n)} (h : IsDihedralFactor σ σ₁) :
    σ₁ = buildDihedral σ (dihedralCyclePerm h) (dihedralCyclePerm_mul_self h)
      (cycleLength_dihedralCyclePerm h) (shiftOf h) (shiftOf_symm h) := by
  ext x; let c := Quotient.mk (Perm.SameCycle.setoid σ) x; let k : ℤ := orbitCoord σ x
  have hx : x = (σ ^ k) c.out := ((orbitCoord_spec σ x).2).symm
  rw [hx, h.apply_zpow_apply, ← (shiftOf_spec h c).2, ← Perm.mul_apply, ← zpow_add,
    buildDihedral_zpow_out, neg_add_eq_sub]

private noncomputable def fixed_on_cycle_equiv_spiral {n : ℕ} {σ σ₁ : Perm (Fin n)}
    (h : IsDihedralFactor σ σ₁) {c : Quotient (Perm.SameCycle.setoid σ)}
    (hc : dihedralCyclePerm h c = c) :
    {x : Fin n // Quotient.mk (Perm.SameCycle.setoid σ) x = c ∧ σ₁ x = x} ≃
      {i : Fin (cycleLength σ c) //
        cycleSpiralFactor1 ⟨shiftOf h c, (shiftOf_spec h c).1⟩ i = i} := by
  have hfix_iff : ∀ i : Fin (cycleLength σ c),
      σ₁ ((σ ^ (i.val : ℤ)) c.out) = (σ ^ (i.val : ℤ)) c.out ↔
        cycleSpiralFactor1 ⟨shiftOf h c, (shiftOf_spec h c).1⟩ i = i := fun i ↦ by
    conv_lhs => rw [eq_buildDihedral_shiftOf h, buildDihedral_zpow_out, hc, zpow_eq_zpow_iff_dvd]
    have hm : Function.minimalPeriod σ c.out = cycleLength σ c := by
      rw [← cycleLength_mk, Quotient.out_eq]
    rw [hm, Fin.ext_iff, val_cycleSpiralFactor1_apply]; dsimp
    have := i.isLt; have := (shiftOf_spec h c).1
    refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun hs ↦ ?_⟩
    · have hq01 : q = 0 ∨ q = -1 := by
        rcases lt_trichotomy q 0 with hq0 | rfl | hq0
        · right; nlinarith
        · left; rfl
        · exfalso; nlinarith
      rcases hq01 with rfl | rfl <;> split_ifs <;> omega
    · split_ifs at hs
      · exact ⟨0, by omega⟩
      · exact ⟨-1, by omega⟩
  exact
    { toFun := fun ⟨x, hxc, hfx⟩ ↦
        let hi : orbitCoord σ x < cycleLength σ c := by rw [← hxc]; exact (orbitCoord_spec σ x).1
        ⟨⟨orbitCoord σ x, hi⟩, (hfix_iff ⟨orbitCoord σ x, hi⟩).mp
          (by dsimp; rw [show c.out = (Quotient.mk (Perm.SameCycle.setoid σ) x).out by rw [hxc],
            (orbitCoord_spec σ x).2, hfx])⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨(σ ^ (i.val : ℤ)) c.out,
        (Quotient.sound (s := Perm.SameCycle.setoid σ) ⟨(i.val : ℤ), rfl⟩).symm.trans
          (Quotient.out_eq c), (hfix_iff i).mpr hi⟩
      left_inv := fun ⟨x, hxc, _⟩ ↦ Subtype.ext (by
        dsimp; rw [show c.out = (Quotient.mk (Perm.SameCycle.setoid σ) x).out by rw [hxc]]
        exact (orbitCoord_spec σ x).2)
      right_inv := fun ⟨i, _⟩ ↦ Subtype.ext (Fin.ext (orbitCoord_unique σ c i.isLt)) }

private lemma mem_dihedralEvenSignSet_iff_even_shiftOf {n : ℕ} {σ σ₁ : Perm (Fin n)}
    (h : IsDihedralFactor σ σ₁) (c : Quotient (Perm.SameCycle.setoid σ)) :
    c ∈ dihedralEvenSignSet h ↔
      dihedralCyclePerm h c = c ∧ Even (cycleLength σ c) ∧ Even (shiftOf h c) := by
  refine ⟨fun ⟨hc1, hc2, x, hxc, hfx⟩ ↦ ⟨hc1, hc2, ?_⟩, fun ⟨hc1, hc2, hev⟩ ↦ ⟨hc1, hc2, ?_⟩⟩
  · have hpos : 0 < fixedPointCount (cycleSpiralFactor1 ⟨shiftOf h c, (shiftOf_spec h c).1⟩) :=
      @Nat.card_pos _ ⟨fixed_on_cycle_equiv_spiral h hc1 ⟨x, hxc, hfx⟩⟩ _
    rw [fixedPointCount_cycleSpiralFactor1, ite_eq_right (Nat.not_odd_iff_even.mpr hc2)] at hpos
    by_contra hno; rw [ite_eq_right hno] at hpos; omega
  · have := (shiftOf_spec h c).1
    let i0 : {i : Fin (cycleLength σ c) //
        cycleSpiralFactor1 ⟨shiftOf h c, (shiftOf_spec h c).1⟩ i = i} :=
      ⟨⟨shiftOf h c / 2, by omega⟩, by
        ext; rw [val_cycleSpiralFactor1_apply]; dsimp; rcases hev with ⟨k, hk⟩; split_ifs <;> omega⟩
    exact ⟨((fixed_on_cycle_equiv_spiral h hc1).symm i0).1,
      ((fixed_on_cycle_equiv_spiral h hc1).symm i0).2⟩

/-- Exact fixed-point formulas for $(\sigma_1, \sigma_1 \sigma)$ of any dihedral factorization of
$\sigma$ in terms of `dihedralCyclePerm h` and `dihedralEvenSignSet h`. -/
theorem fixedPointCount_of_isDihedralFactor {n : ℕ} {σ σ₁ : Perm (Fin n)}
    (h : IsDihedralFactor σ σ₁) :
    let π := dihedralCyclePerm h; let S := dihedralEvenSignSet h
    fixedPointCount σ₁ =
      Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // π c = c ∧ Odd (cycleLength σ c)} +
        2 * Nat.card S ∧
    fixedPointCount (σ₁ * σ) =
      Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // π c = c ∧ Odd (cycleLength σ c)} +
        2 * Nat.card {c : Quotient (Perm.SameCycle.setoid σ) //
          (π c = c ∧ Even (cycleLength σ c)) ∧ c ∉ S} := by
  classical
  intro π S
  have hsingle : ∀ {τ₁ : Perm (Fin n)} (hh : IsDihedralFactor σ τ₁), fixedPointCount τ₁ =
      Nat.card {c // dihedralCyclePerm hh c = c ∧ Odd (cycleLength σ c)} +
        2 * Nat.card (dihedralEvenSignSet hh) := fun {τ₁} hh ↦ by
    let C := Quotient (Perm.SameCycle.setoid σ); have : Fintype C := Fintype.ofFinite _
    let tf := Finset.univ.filter fun c : C ↦ dihedralCyclePerm hh c = c
    have hsum : fixedPointCount τ₁ = ∑ c ∈ tf,
        fixedPointCount (cycleSpiralFactor1 ⟨shiftOf hh c, (shiftOf_spec hh c).1⟩) := by
      rw [fixedPointCount_eq_card_filter, Finset.card_eq_sum_card_fiberwise
        (f := Quotient.mk (Perm.SameCycle.setoid σ)) (t := tf) (fun x hx ↦ by
          dsimp only [tf]
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [dihedralCyclePerm_mk, hx])]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hc_eq := (Finset.mem_filter.mp hc).2
      rw [fixedPointCount_def, ← Fintype.card_eq_nat_card,
        ← Fintype.card_congr (fixed_on_cycle_equiv_spiral hh hc_eq)]
      exact (Fintype.card_of_subtype _ fun x ↦ by simp [and_comm]).symm
    rw [hsum]; dsimp only [tf]
    simp_rw [fixedPointCount_cycleSpiralFactor1, Finset.sum_ite, Finset.sum_const, smul_eq_mul,
      mul_one, mul_zero, add_zero, mul_comm _ 2]
    congr 1
    · rw [Finset.filter_filter, ← Fintype.card_of_subtype
        (p := fun c : C ↦ dihedralCyclePerm hh c = c ∧ Odd (cycleLength σ c)) _ (by simp),
        Fintype.card_eq_nat_card]
    · congr 1; simp_rw [Nat.not_odd_iff_even, Finset.filter_filter]
      have hset : (Finset.univ.filter fun c : C ↦ (dihedralCyclePerm hh c = c ∧
          Even (cycleLength σ c)) ∧ Even (shiftOf hh c)) =
          Finset.univ.filter (fun c : C ↦ c ∈ dihedralEvenSignSet hh) := by
        ext c; rw [Finset.mem_filter, Finset.mem_filter, mem_dihedralEvenSignSet_iff_even_shiftOf]
        tauto
      rw [hset, ← Fintype.card_of_subtype (p := fun c : C ↦ c ∈ dihedralEvenSignSet hh) _
        (fun _ ↦ Finset.mem_filter_univ _), Fintype.card_eq_nat_card]
  refine ⟨hsingle h, ?_⟩
  have hconj : σ₁ * σ = σ₁ * (σ * σ₁) * σ₁⁻¹ := by
    calc σ₁ * σ = σ₁ * σ * (σ₁ * σ₁) := by rw [h.1, mul_one]
      _ = σ₁ * (σ * σ₁) * σ₁⁻¹ := by rw [inv_eq_iff_mul_eq_one.mpr h.1]; simp [mul_assoc]
  have hS2 : dihedralEvenSignSet h.mul_left = {c | (π c = c ∧ Even (cycleLength σ c)) ∧ c ∉ S} := by
    apply Set.ext; intro c
    change c ∈ dihedralEvenSignSet h.mul_left ↔ (π c = c ∧ Even (cycleLength σ c)) ∧
      c ∉ dihedralEvenSignSet h
    rw [mem_dihedralEvenSignSet_iff_even_shiftOf h.mul_left c, dihedralCyclePerm_mul_left h,
      mem_dihedralEvenSignSet_iff_even_shiftOf h c]
    by_cases hc : π c = c ∧ Even (cycleLength σ c)
    · have hsh : shiftOf h.mul_left c = (shiftOf h c + 1) % cycleLength σ c := by
        have hp : (σ * σ₁) c.out = (σ ^ (((shiftOf h c + 1) % cycleLength σ c : ℕ) : ℤ)) c.out := by
          rw [Perm.mul_apply, ← (shiftOf_spec h c).2, hc.1, ← Perm.mul_apply, ← zpow_one_add]
          apply zpow_eq_zpow_iff_dvd.mpr
          have hm : Function.minimalPeriod σ c.out = cycleLength σ c := by
            rw [← cycleLength_mk, Quotient.out_eq]
          rw [hm]; exact ⟨(((shiftOf h c + 1) / cycleLength σ c : ℕ) : ℤ), by
            have := Nat.div_add_mod (shiftOf h c + 1) (cycleLength σ c); omega⟩
        change orbitCoord σ ((σ * σ₁) c.out) = _; rw [hp]
        exact orbitCoord_unique σ c (Nat.mod_lt _ (cycleLength_pos σ c))
      have hev_mod : Even (shiftOf h.mul_left c) ↔ ¬ Even (shiftOf h c) := by
        rw [hsh]; have := (shiftOf_spec h c).1; rcases hc.2 with ⟨k, hk⟩
        by_cases htop : shiftOf h c + 1 = cycleLength σ c
        · rw [htop, Nat.mod_self]; simp only [Even.zero, true_iff, Nat.not_even_iff_odd]
          exact ⟨k - 1, by omega⟩
        · rw [Nat.mod_eq_of_lt (by omega), Nat.even_add_one]
      rw [hev_mod]; tauto
    · tauto
  rw [hconj, fixedPointCount_conj (α := Fin n), hsingle h.mul_left, dihedralCyclePerm_mul_left h,
    hS2]
  rfl

/-- Decomposition of the multiplicity of length-$m$ cycles of $\sigma$ into $\pi$-fixed cycles and
$2$ times $\pi$-paired cycles for any length-preserving involution $\pi$. -/
theorem card_fixed_add_two_mul_paired_cycles {n : ℕ} (σ : Perm (Fin n))
    (π : Perm (Quotient (Perm.SameCycle.setoid σ))) (hπ_inv : π * π = 1)
    (hπ_len : ∀ c, cycleLength σ (π c) = cycleLength σ c) (m : ℕ) :
    Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // π c = c ∧ cycleLength σ c = m} +
      2 * Nat.card {c : Quotient (Perm.SameCycle.setoid σ) //
        c.out < (π c).out ∧ cycleLength σ c = m} = σ.partition.parts.count m := by
  classical
  let F := {c : Quotient (Perm.SameCycle.setoid σ) // π c = c ∧ cycleLength σ c = m}
  let P := {c : Quotient (Perm.SameCycle.setoid σ) // c.out < (π c).out ∧ cycleLength σ c = m}
  have hπa : ∀ c, π (π c) = c := Perm.ext_iff.mp hπ_inv
  have he : F ⊕ (P ⊕ P) ≃ {c : Quotient (Perm.SameCycle.setoid σ) // cycleLength σ c = m} :=
    { toFun := Sum.elim (fun c ↦ ⟨c.1, c.2.2⟩)
        (Sum.elim (fun c ↦ ⟨c.1, c.2.2⟩) (fun c ↦ ⟨π c.1, (hπ_len c.1).trans c.2.2⟩))
      invFun := fun ⟨c, hc⟩ ↦
        if h1 : π c = c then Sum.inl ⟨c, h1, hc⟩
        else if h2 : c.out < (π c).out then Sum.inr (Sum.inl ⟨c, h2, hc⟩)
        else Sum.inr (Sum.inr ⟨π c, by
          have hne : c.out ≠ (π c).out := fun ho ↦ h1 (Quotient.out_injective ho).symm
          rw [hπa]; exact lt_of_le_of_ne (not_lt.mp h2) hne.symm, (hπ_len c).trans hc⟩)
      left_inv := by
        rintro (⟨c, h1, hc⟩ | ⟨c, h2, hc⟩ | ⟨c, h2, hc⟩)
        · simp [h1]
        · have h1 : π c ≠ c := fun heq ↦ (ne_of_lt h2) (congrArg Quotient.out heq).symm
          simp [h1, h2]
        · have h1 : ¬ π (π c) = π c := fun heq ↦
            (ne_of_lt h2) (congrArg Quotient.out (π.injective heq)).symm
          have hn2 : ¬ (π c).out < (π (π c)).out := by rw [hπa]; exact not_lt.mpr (le_of_lt h2)
          dsimp; rw [dite_eq_right h1, dite_eq_right hn2]
          exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext (hπa c)))
      right_inv := fun ⟨c, hc⟩ ↦ by
        dsimp; split_ifs
        · rfl
        · rfl
        · exact Subtype.ext (hπa c) }
  rw [← card_cycleLength_eq σ m, ← Nat.card_congr he, Nat.card_sum, Nat.card_sum, two_mul]

/-- Exact fiber cardinality of dihedral factors $\sigma_1$ realizing $(\pi, S)$. -/
theorem card_isDihedralFactor_fiber {n : ℕ} (σ : Perm (Fin n))
    (π : Perm (Quotient (Perm.SameCycle.setoid σ))) (hπ_inv : π * π = 1)
    (hπ_len : ∀ c, cycleLength σ (π c) = cycleLength σ c)
    (S : Set (Quotient (Perm.SameCycle.setoid σ)))
    (hS : S ⊆ {c | π c = c ∧ Even (cycleLength σ c)}) :
    Nat.card {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
      dihedralCyclePerm h = π ∧ dihedralEvenSignSet h = S} =
    ∏ m ∈ σ.partition.parts.toFinset,
      (if Even m then m / 2 else m) ^
        Nat.card {c : Quotient (Perm.SameCycle.setoid σ) // π c = c ∧ cycleLength σ c = m} *
      m ^ Nat.card {c : Quotient (Perm.SameCycle.setoid σ) //
        c.out < (π c).out ∧ cycleLength σ c = m} := by
  classical
  let C := Quotient (Perm.SameCycle.setoid σ); have : Fintype C := Fintype.ofFinite _
  have hπa : ∀ c, π (π c) = c := Perm.ext_iff.mp hπ_inv; let T := {c : C // c.out ≤ (π c).out}
  let Choice (t : T) := {i : Fin (cycleLength σ t.1) //
    (π t.1 = t.1 ∧ Even (cycleLength σ t.1)) → (Even i.val ↔ t.1 ∈ S)}
  have hlt_neg : ∀ {c : C}, ¬ c.out ≤ (π c).out → (π c).out ≤ (π (π c)).out := fun hle ↦ by
    rw [hπa]; exact le_of_lt (not_le.mp hle)
  let extendR (f : ∀ t : T, Choice t) (c : C) : ℕ :=
    if hle : c.out ≤ (π c).out then (f ⟨c, hle⟩).1.val else (f ⟨π c, hlt_neg hle⟩).1.val
  have hext_sym : ∀ (f : ∀ t : T, Choice t) (c : C), extendR f (π c) = extendR f c := fun f c ↦ by
    by_cases h1 : c.out ≤ (π c).out
    · by_cases h2 : (π c).out ≤ (π (π c)).out
      · have h2' : (π c).out ≤ c.out := by rwa [hπa] at h2
        rw [Quotient.out_injective (le_antisymm h2' h1)]
      · dsimp [extendR]; rw [dite_eq_left h1, dite_eq_right h2]
        have hv : ∀ {t₁ t₂ : T}, t₁ = t₂ → (f t₁).1.val = (f t₂).1.val := by rintro _ _ rfl; rfl
        exact hv (Subtype.ext (hπa c))
    · dsimp [extendR]; rw [dite_eq_right h1, dite_eq_left (hlt_neg h1)]
  have hext_lt : ∀ (f : ∀ t : T, Choice t) (c : C), extendR f c < cycleLength σ c := fun f c ↦ by
    dsimp [extendR]; split_ifs with hle
    · exact (f ⟨c, hle⟩).1.isLt
    · rw [← hπ_len c]; exact (f ⟨π c, hlt_neg hle⟩).1.isLt
  have hsh_build : ∀ (f : ∀ t : T, Choice t) (hhd : IsDihedralFactor σ
      (buildDihedral σ π hπ_inv hπ_len (extendR f) (hext_sym f))) (c : C),
      shiftOf hhd c = extendR f c := fun f hhd c ↦ by
    have h0 := buildDihedral_zpow_out σ π hπ_inv hπ_len (extendR f) (hext_sym f) c 0
    rw [zpow_zero, Perm.one_apply, sub_zero] at h0
    have hlt : extendR f c < cycleLength σ (π c) := (hπ_len c).symm ▸ hext_lt f c
    change orbitCoord σ (buildDihedral _ _ _ _ _ _ _) = _; rw [h0]
    exact orbitCoord_unique σ (π c) hlt
  let toF (s : {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
      dihedralCyclePerm h = π ∧ dihedralEvenSignSet h = S}) : ∀ t : T, Choice t := fun t ↦
    ⟨⟨shiftOf s.2.choose t.1, (shiftOf_spec s.2.choose t.1).1⟩, fun ⟨ht1, ht2⟩ ↦ by
      have hm := mem_dihedralEvenSignSet_iff_even_shiftOf s.2.choose t.1
      rw [s.2.choose_spec.1, s.2.choose_spec.2] at hm
      exact ⟨fun hev ↦ hm.mpr ⟨ht1, ht2, hev⟩, fun hs ↦ (hm.mp hs).2.2⟩⟩
  have hbij : {σ₁ : Perm (Fin n) // ∃ h : IsDihedralFactor σ σ₁,
      dihedralCyclePerm h = π ∧ dihedralEvenSignSet h = S} ≃ ∀ t : T, Choice t :=
    { toFun := toF
      invFun := fun f ↦
        let hp := isDihedralFactor_buildDihedral σ π hπ_inv hπ_len (extendR f) (hext_sym f)
        ⟨buildDihedral σ π hπ_inv hπ_len (extendR f) (hext_sym f), hp.choose, hp.choose_spec, by
          ext c; rw [mem_dihedralEvenSignSet_iff_even_shiftOf, hp.choose_spec, hsh_build]
          refine ⟨fun ⟨hc1, hc2, hev⟩ ↦ ?_, fun hs ↦ ?_⟩
          · have hle : c.out ≤ (π c).out := by rw [hc1]
            dsimp [extendR] at hev; rw [dite_eq_left hle] at hev
            exact ((f ⟨c, hle⟩).2 ⟨hc1, hc2⟩).mp hev
          · obtain ⟨hc1, hc2⟩ := hS hs; have hle : c.out ≤ (π c).out := by rw [hc1]
            refine ⟨hc1, hc2, ?_⟩; dsimp [extendR]; rw [dite_eq_left hle]
            exact ((f ⟨c, hle⟩).2 ⟨hc1, hc2⟩).mpr hs⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; dsimp only
        let h := s.2.choose; have hπ_eq := s.2.choose_spec.1
        have hR_eq : extendR (toF s) = shiftOf h := by
          funext c; dsimp [extendR, toF]; split_ifs with hle
          · rfl
          · have hπc : π c = dihedralCyclePerm h c := congrFun (congrArg DFunLike.coe hπ_eq.symm) c
            rw [hπc, shiftOf_symm h c]
        refine Perm.ext fun x ↦ ?_
        let c := Quotient.mk (Perm.SameCycle.setoid σ) x; let k : ℤ := orbitCoord σ x
        have hx : x = (σ ^ k) c.out := ((orbitCoord_spec σ x).2).symm
        rw [hx, buildDihedral_zpow_out, hR_eq,
          show π c = dihedralCyclePerm h c from congrFun (congrArg DFunLike.coe hπ_eq.symm) c]
        conv_rhs => rw [eq_buildDihedral_shiftOf h, buildDihedral_zpow_out]
      right_inv := fun f ↦ by
        funext t; ext; dsimp [toF]; rw [hsh_build]; dsimp [extendR]; rw [dite_eq_left t.2] }
  rw [Nat.card_congr hbij, ← Fintype.card_eq_nat_card, Fintype.card_pi]
  have hcard : ∀ t : T, Fintype.card (Choice t) =
      if π t.1 = t.1 ∧ Even (cycleLength σ t.1) then cycleLength σ t.1 / 2
      else cycleLength σ t.1 := fun t ↦ by
    split_ifs with ht
    · rcases ht.2 with ⟨r, hr⟩; let b : ℕ := if t.1 ∈ S then 0 else 1
      refine (Fintype.card_congr ({
        toFun := fun x ↦ ⟨x.1.val / 2, by
          have := x.1.isLt
          by_cases hs : t.1 ∈ S
          · rcases (x.2 ⟨ht.1, ⟨r, hr⟩⟩).mpr hs with ⟨k, hk⟩; omega
          · omega⟩
        invFun := fun k ↦ ⟨⟨2 * k.val + b, by have := k.isLt; dsimp [b]; split_ifs <;> omega⟩,
          fun _ ↦ by by_cases hs : t.1 ∈ S <;> simp [b, hs]⟩
        left_inv := fun x ↦ by
          by_cases hs : t.1 ∈ S
          · rcases (x.2 ⟨ht.1, ⟨r, hr⟩⟩).mpr hs with ⟨k, hk⟩; ext; dsimp [b]; rw [ite_eq_left hs]
            omega
          · rcases Nat.not_even_iff_odd.mp (mt (x.2 ⟨ht.1, ⟨r, hr⟩⟩).mp hs) with ⟨k, hk⟩
            ext; dsimp [b]; rw [ite_eq_right hs]; omega
        right_inv := fun k ↦ by ext; dsimp [b]; split_ifs <;> omega } :
        Choice t ≃ Fin ((r + r) / 2))).trans (by rw [← hr, Fintype.card_fin])
    · exact (Fintype.card_congr
        ({ toFun := fun x ↦ x.1, invFun := fun i ↦ ⟨i, fun h ↦ absurd h ht⟩,
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
          Choice t ≃ Fin (cycleLength σ t.1))).trans (Fintype.card_fin _)
  simp_rw [hcard]
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun t : T ↦ cycleLength σ t.1)
    (t := σ.partition.parts.toFinset) (fun t _ ↦ cycleLength_mem_toFinset σ t.1)]
  refine Finset.prod_congr rfl fun m _ ↦ ?_
  have hrew : ∏ t ∈ Finset.univ.filter (fun t : T ↦ cycleLength σ t.1 = m),
      (if π t.1 = t.1 ∧ Even (cycleLength σ t.1) then cycleLength σ t.1 / 2
       else cycleLength σ t.1) =
      ∏ t ∈ Finset.univ.filter (fun t : T ↦ cycleLength σ t.1 = m),
        if π t.1 = t.1 then (if Even m then m / 2 else m) else m :=
    Finset.prod_congr rfl fun t ht ↦ by
      rw [(Finset.mem_filter.mp ht).2]
      by_cases h1 : π t.1 = t.1 <;> by_cases h2 : Even m <;> simp [h1, h2]
  rw [hrew, Finset.prod_ite, Finset.prod_const, Finset.prod_const]; congr 2
  · rw [Finset.filter_filter, ← Fintype.card_of_subtype
      (p := fun t : T ↦ cycleLength σ t.1 = m ∧ π t.1 = t.1) _ (by simp),
      ← Fintype.card_eq_nat_card]
    exact Fintype.card_congr
      ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, ht.2, ht.1⟩, fun ⟨c, hc⟩ ↦ ⟨⟨c, by rw [hc.1]⟩, hc.2, hc.1⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  · rw [Finset.filter_filter, ← Fintype.card_of_subtype
      (p := fun t : T ↦ cycleLength σ t.1 = m ∧ ¬ π t.1 = t.1) _ (by simp),
      ← Fintype.card_eq_nat_card]
    exact Fintype.card_congr
      ⟨fun ⟨t, ht⟩ ↦ ⟨t.1, lt_of_le_of_ne t.2 (fun ho ↦ ht.2 (Quotient.out_injective ho).symm),
         ht.1⟩,
       fun ⟨c, hc⟩ ↦ ⟨⟨c, le_of_lt hc.1⟩, hc.2,
         fun heq ↦ (ne_of_lt hc.1) (congrArg Quotient.out heq).symm⟩,
       fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Decomposition of length-preserving involutions on `Quotient (Perm.SameCycle.setoid σ)` into
independent involutions on each cycle-length fiber across `m ∈ σ.partition.parts.toFinset`. -/
noncomputable def lengthPreservingInvolutionsEquiv {n : ℕ} (σ : Perm (Fin n)) :
    {π : Perm (Quotient (Perm.SameCycle.setoid σ)) //
      π * π = 1 ∧ ∀ c, cycleLength σ (π c) = cycleLength σ c} ≃
    ∀ m : σ.partition.parts.toFinset,
      {τ : Perm {c : Quotient (Perm.SameCycle.setoid σ) // cycleLength σ c = m.1} //
        τ * τ = 1} :=
  have hcast : ∀ (f : ∀ m : σ.partition.parts.toFinset,
        {τ : Perm {c : Quotient (Perm.SameCycle.setoid σ) // cycleLength σ c = m.1} // τ * τ = 1})
      {m₁ m₀ : σ.partition.parts.toFinset} (hm : m₁ = m₀)
      (z : {q : Quotient (Perm.SameCycle.setoid σ) // cycleLength σ q = m₁.1}),
      ((f m₁).1 z).1 = ((f m₀).1 ⟨z.1, z.2.trans (congrArg Subtype.val hm)⟩).1 := by
    rintro f m₁ _ rfl z; rfl
  { toFun := fun s m ↦
      ⟨s.1.subtypePerm fun c ↦ by rw [s.2.2 c],
       Perm.ext fun ⟨c, _⟩ ↦ Subtype.ext (Perm.ext_iff.mp s.2.1 c)⟩
    invFun := fun f ↦
      let fn (c : Quotient (Perm.SameCycle.setoid σ)) :=
        ((f ⟨cycleLength σ c, cycleLength_mem_toFinset σ c⟩).1 ⟨c, rfl⟩).1
      have hinv : ∀ c, fn (fn c) = c := fun c ↦ by
        let m₀ : σ.partition.parts.toFinset := ⟨cycleLength σ c, cycleLength_mem_toFinset σ c⟩
        let y := (f m₀).1 ⟨c, rfl⟩
        exact (hcast f (Subtype.ext y.2) ⟨y.1, rfl⟩).trans
          (congrArg Subtype.val (Perm.ext_iff.mp (f m₀).2 ⟨c, rfl⟩))
      ⟨{ toFun := fn, invFun := fn, left_inv := hinv, right_inv := hinv }, Perm.ext hinv,
       fun c ↦ ((f ⟨cycleLength σ c, cycleLength_mem_toFinset σ c⟩).1 ⟨c, rfl⟩).2⟩
    left_inv := fun _ ↦ by ext; rfl
    right_inv := fun f ↦ by
      funext m; apply Subtype.ext; ext ⟨c, hc⟩
      exact hcast f (m₁ := ⟨cycleLength σ c, cycleLength_mem_toFinset σ c⟩) (m₀ := m)
        (Subtype.ext hc) ⟨c, rfl⟩ }

/-! ### 2. Two-Cycle Connected Factorizations (Theorem 9) -/

/-- Standard two-block cycle permutation $(1, \dots, n)(n + 1, \dots, n + n')$ on `Fin (n + n')`. -/
def twoBlockCycle (n n' : ℕ) : Perm (Fin (n + n')) := Perm.finSumPerm (finRotate n) (finRotate n')

@[simp, grind =] theorem twoBlockCycle_apply_castAdd (n n' : ℕ) (i : Fin n) :
    twoBlockCycle n n' (Fin.castAdd n' i) = Fin.castAdd n' (finRotate n i) :=
  Perm.finSumPerm_apply_castAdd (finRotate n) (finRotate n') i

@[simp, grind =] theorem twoBlockCycle_apply_natAdd (n n' : ℕ) (j : Fin n') :
    twoBlockCycle n n' (Fin.natAdd n j) = Fin.natAdd n (finRotate n' j) :=
  Perm.finSumPerm_apply_natAdd (finRotate n) (finRotate n') j

/-- For $n, n' > 0$, `twoBlockCycle n n'` has cycle-partition parts $\{n, n'\}$. -/
theorem parts_partition_twoBlockCycle {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n') :
    (twoBlockCycle n n').partition.parts = {n, n'} := by
  rw [twoBlockCycle, Perm.parts_partition_finSumPerm,
    TauCeti.parts_partition_finRotate hn.ne', TauCeti.parts_partition_finRotate hn'.ne']; rfl

private lemma cycleLength_twoBlockCycle {n n' : ℕ} (i : Fin n) (j : Fin n') :
    cycleLength (twoBlockCycle n n') (Quotient.mk _ (Fin.castAdd n' i)) = n ∧
      cycleLength (twoBlockCycle n n') (Quotient.mk _ (Fin.natAdd n j)) = n' := by
  have hm : ∀ {m : ℕ} (x : Fin m), Function.minimalPeriod (finRotate m) x = m := fun {m} x ↦ by
    have hs : {y | (finRotate m).SameCycle x y} = Set.univ := Set.eq_univ_of_forall fun y ↦ by
      obtain ⟨k, hk⟩ := forall_exists_pow_finRotate x y; exact ⟨k, hk⟩
    rw [← Perm.ncard_setOf_sameCycle, hs, Set.ncard_univ, Nat.card_fin]
  have hp1 : ∀ k : ℕ, Function.IsPeriodicPt (twoBlockCycle n n') k (Fin.castAdd n' i) ↔
      Function.IsPeriodicPt (finRotate n) k i := fun k ↦ by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, twoBlockCycle,
      Perm.finSumPerm_pow, Perm.finSumPerm_apply_castAdd, (Fin.castAdd_injective _ _).eq_iff]
  have hp2 : ∀ k : ℕ, Function.IsPeriodicPt (twoBlockCycle n n') k (Fin.natAdd n j) ↔
      Function.IsPeriodicPt (finRotate n') k j := fun k ↦ by
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, twoBlockCycle,
      Perm.finSumPerm_pow, Perm.finSumPerm_apply_natAdd, (Fin.natAdd_injective _ _).eq_iff]
  exact ⟨(Nat.dvd_antisymm
      ((hp1 _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
      ((hp1 _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd).trans (hm i),
    (Nat.dvd_antisymm
      ((hp2 _).mpr (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd
      ((hp2 _).mp (Function.isPeriodicPt_minimalPeriod _ _)).minimalPeriod_dvd).trans (hm j)⟩

/-- When $n \ne n'$, there is no involutive factorization of `twoBlockCycle n n'` sending $0$ into
the second block. -/
theorem not_exists_twoBlockCycle_splitting_of_ne {n n' : ℕ} (hn : 0 < n) (hne : n ≠ n') :
    ¬ ∃ pair : Perm (Fin (n + n')) × Perm (Fin (n + n')),
      pair.1 * pair.1 = 1 ∧ pair.2 * pair.2 = 1 ∧
        (pair.1.trans pair.2 = twoBlockCycle n n' ∨ pair.1 * pair.2 = twoBlockCycle n n') ∧
        pair.1 (Fin.castAdd n' ⟨0, hn⟩) ∈ Set.range (Fin.natAdd n) := by
  rintro ⟨⟨σ₁, σ₂⟩, h1, h2, hp, j₀, hj₀⟩
  have hhd : IsDihedralFactor (twoBlockCycle n n') σ₁ :=
    hp.elim (fun htr ↦ (trans_eq_and_involutive_iff_isDihedralFactor.mp ⟨h1, h2, htr⟩).1)
      (fun hm ↦ (mul_eq_and_involutive_iff_isDihedralFactor.mp ⟨h1, h2, hm⟩).1)
  have hlen := cycleLength_dihedralCyclePerm hhd (Quotient.mk _ (Fin.castAdd n' ⟨0, hn⟩))
  rw [dihedralCyclePerm_mk, ← hj₀, (cycleLength_twoBlockCycle ⟨0, hn⟩ j₀).2,
    (cycleLength_twoBlockCycle ⟨0, hn⟩ j₀).1] at hlen
  exact hne hlen.symm

/-- Explicit cross-block involutive factor of `twoBlockCycle n n`. -/
def twoBlockCrossFactor1 {n : ℕ} (j : Fin n) : Perm (Fin (n + n)) :=
  finSumFinEquiv.permCongr
    ((Equiv.sumComm (Fin n) (Fin n)).trans (Perm.sumCongr (cycleSpiralFactor1 j)
      (cycleSpiralFactor1 j)))

@[simp, grind =] theorem twoBlockCrossFactor1_castAdd {n : ℕ} (j x : Fin n) :
    twoBlockCrossFactor1 j (Fin.castAdd n x) = Fin.natAdd n (cycleSpiralFactor1 j x) := by
  rw [twoBlockCrossFactor1, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd]
  exact finSumFinEquiv_apply_right (cycleSpiralFactor1 j x)

/-- Action of `twoBlockCrossFactor1 j` on the second block `Fin.natAdd n y`. -/
theorem twoBlockCrossFactor1_natAdd {n : ℕ} (j y : Fin n) :
    twoBlockCrossFactor1 j (Fin.natAdd n y) = Fin.castAdd n (cycleSpiralFactor1 j y) := by
  rw [twoBlockCrossFactor1, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_natAdd]
  exact finSumFinEquiv_apply_left (cycleSpiralFactor1 j y)

@[simp] theorem twoBlockCrossFactor1_mul_self {n : ℕ} (j : Fin n) :
    twoBlockCrossFactor1 j * twoBlockCrossFactor1 j = 1 := by
  have hj : ∀ x, cycleSpiralFactor1 j (cycleSpiralFactor1 j x) = x :=
    Perm.ext_iff.mp (cycleSpiralFactor1_mul_self j)
  refine Perm.ext fun x ↦ ?_; induction x using Fin.addCases with
  | left a =>
    rw [Perm.mul_apply, twoBlockCrossFactor1_castAdd, twoBlockCrossFactor1_natAdd, hj]; rfl
  | right b =>
    rw [Perm.mul_apply, twoBlockCrossFactor1_natAdd, twoBlockCrossFactor1_castAdd, hj]; rfl

/-- `twoBlockCrossFactor1 j` followed by `twoBlockCrossFactor1 (finRotate n j)` equals
`twoBlockCycle n n`. -/
theorem twoBlockCrossFactor1_trans {n : ℕ} (j : Fin n) :
    (twoBlockCrossFactor1 j).trans (twoBlockCrossFactor1 (finRotate n j)) = twoBlockCycle n n := by
  have htr : ∀ x, cycleSpiralFactor1 (finRotate n j) (cycleSpiralFactor1 j x) = finRotate n x :=
    Perm.ext_iff.mp (cycleSpiralFactor1_trans_cycleSpiralFactor2 j)
  refine Perm.ext fun x ↦ ?_; induction x using Fin.addCases with
  | left a =>
    change twoBlockCrossFactor1 (finRotate n j) (twoBlockCrossFactor1 j _) = _
    rw [twoBlockCrossFactor1_castAdd, twoBlockCrossFactor1_natAdd, twoBlockCycle_apply_castAdd, htr]
  | right b =>
    change twoBlockCrossFactor1 (finRotate n j) (twoBlockCrossFactor1 j _) = _
    rw [twoBlockCrossFactor1_natAdd, twoBlockCrossFactor1_castAdd, twoBlockCycle_apply_natAdd, htr]

/-- `twoBlockCrossFactor1 j` is a dihedral factor of `twoBlockCycle n n`. -/
theorem isDihedralFactor_twoBlockCrossFactor1 {n : ℕ} (j : Fin n) :
    IsDihedralFactor (twoBlockCycle n n) (twoBlockCrossFactor1 j) :=
  (trans_eq_and_involutive_iff_isDihedralFactor.mp
    ⟨twoBlockCrossFactor1_mul_self j, twoBlockCrossFactor1_mul_self (finRotate n j),
      twoBlockCrossFactor1_trans j⟩).1

private lemma cross_dihedral_card_and_mem {n : ℕ} (hn : 0 < n) :
    (∀ σ₁, IsDihedralFactor (twoBlockCycle n n) σ₁ →
      σ₁ (Fin.castAdd n ⟨0, hn⟩) ∈ Set.range (Fin.natAdd n) →
      σ₁ ∈ (conjClassOfPartition (twoOnePartition (n + n) n (by omega))).carrier ∧
        (twoBlockCycle n n * σ₁) ∈
          (conjClassOfPartition (twoOnePartition (n + n) n (by omega))).carrier) ∧
    Nat.card {σ₁ : Perm (Fin (n + n)) // IsDihedralFactor (twoBlockCycle n n) σ₁ ∧
      σ₁ (Fin.castAdd n ⟨0, hn⟩) ∈ Set.range (Fin.natAdd n)} = n := by
  have heq : ∀ {σ₁} (hhd : IsDihedralFactor (twoBlockCycle n n) σ₁) (j : Fin n),
      σ₁ (Fin.castAdd n ⟨0, hn⟩) = Fin.natAdd n j → σ₁ = twoBlockCrossFactor1 j :=
    fun {σ₁} hhd j hj ↦ by
      have hhd_j := isDihedralFactor_twoBlockCrossFactor1 j
      have h0 : twoBlockCrossFactor1 j (Fin.castAdd n ⟨0, hn⟩) = Fin.natAdd n j := by
        rw [twoBlockCrossFactor1_castAdd, cycleSpiralFactor1_zero]
      refine Perm.ext fun x ↦ ?_; induction x using Fin.addCases with
      | left i =>
        have hc : Fin.castAdd n i = (twoBlockCycle n n ^ (i.val : ℤ)) (Fin.castAdd n ⟨0, hn⟩) := by
          rw [zpow_natCast, twoBlockCycle, Perm.finSumPerm_pow, Perm.finSumPerm_apply_castAdd,
            finRotate_pow_zero hn i.val i.isLt]
        rw [hc, hhd.apply_zpow_apply, hhd_j.apply_zpow_apply, hj, h0]
      | right y =>
        obtain ⟨k, hk⟩ := forall_exists_pow_finRotate j y
        have hy : Fin.natAdd n y = (twoBlockCycle n n ^ (k : ℤ)) (Fin.natAdd n j) := by
          rw [zpow_natCast, twoBlockCycle, Perm.finSumPerm_pow, Perm.finSumPerm_apply_natAdd, hk]
        rw [hy, hhd.apply_zpow_apply, hhd_j.apply_zpow_apply,
          show σ₁ (Fin.natAdd n j) = Fin.castAdd n ⟨0, hn⟩ by
            rw [← hj]; exact Perm.ext_iff.mp hhd.1 _,
          show twoBlockCrossFactor1 j (Fin.natAdd n j) = Fin.castAdd n ⟨0, hn⟩ by
            rw [← h0]; exact Perm.ext_iff.mp hhd_j.1 _]
  have hmem_j : ∀ j : Fin n,
      twoBlockCrossFactor1 j ∈
        (conjClassOfPartition (twoOnePartition (n + n) n (by omega))).carrier := fun j ↦ by
    refine mem_carrier_twoOnePartition_iff.mpr ⟨twoBlockCrossFactor1_mul_self j, ?_⟩
    rw [fixedPointCount_eq_card_filter, show n + n - 2 * n = 0 by omega, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro x _ hx; induction x using Fin.addCases with
    | left a =>
      rw [twoBlockCrossFactor1_castAdd] at hx
      have hval := congrArg Fin.val hx
      rw [Fin.val_natAdd, Fin.val_castAdd] at hval; have := a.isLt; omega
    | right b =>
      rw [twoBlockCrossFactor1_natAdd] at hx
      have hval := congrArg Fin.val hx
      rw [Fin.val_castAdd, Fin.val_natAdd] at hval; have := (cycleSpiralFactor1 j b).isLt; omega
  refine ⟨fun σ₁ hhd ⟨j, hj⟩ ↦ ?_, ?_⟩
  · rw [heq hhd j hj.symm, ← (trans_eq_and_involutive_iff_isDihedralFactor.mp
      ⟨twoBlockCrossFactor1_mul_self j, twoBlockCrossFactor1_mul_self (finRotate n j),
        twoBlockCrossFactor1_trans j⟩).2]
    exact ⟨hmem_j j, hmem_j (finRotate n j)⟩
  · have hlt : ∀ s : {σ₁ : Perm (Fin (n + n)) // IsDihedralFactor (twoBlockCycle n n) σ₁ ∧
        σ₁ (Fin.castAdd n ⟨0, hn⟩) ∈ Set.range (Fin.natAdd n)},
        (s.1 (Fin.castAdd n ⟨0, hn⟩)).val - n < n := fun s ↦ by
      obtain ⟨j, hj⟩ := s.2.2; rw [← hj]; simp
    exact (Nat.card_congr ({
      toFun := fun s ↦ ⟨(s.1 (Fin.castAdd n ⟨0, hn⟩)).val - n, hlt s⟩
      invFun := fun j ↦ ⟨twoBlockCrossFactor1 j, isDihedralFactor_twoBlockCrossFactor1 j,
        ⟨j, by rw [twoBlockCrossFactor1_castAdd, cycleSpiralFactor1_zero]⟩⟩
      left_inv := fun s ↦ by
        obtain ⟨j, hj⟩ := s.2.2
        have hjeq : (⟨(s.1 (Fin.castAdd n ⟨0, hn⟩)).val - n, hlt s⟩ : Fin n) = j := by
          ext; dsimp only; rw [← hj]; simp
        apply Subtype.ext; dsimp only; rw [hjeq, heq s.2.1 j hj.symm]
      right_inv := fun j ↦ by
        ext; dsimp only; rw [twoBlockCrossFactor1_castAdd, cycleSpiralFactor1_zero]; simp } :
      _ ≃ Fin n)).trans (Nat.card_fin n)

/-- For $n = n' > 0$, `twoBlockCycle n n` has exactly $n$ cross-block involutive splittings under
`Equiv.trans`, all of identical cycle structure $[2^n]$. -/
theorem card_twoBlockCycle_splittings_trans {n : ℕ} (hn : 0 < n) :
    Nat.card {q : Perm (Fin (n + n)) × Perm (Fin (n + n)) //
      q.1 ∈ (conjClassOfPartition (twoOnePartition (n + n) n (by omega))).carrier ∧
        q.2 ∈ (conjClassOfPartition (twoOnePartition (n + n) n (by omega))).carrier ∧
          q.1.trans q.2 = twoBlockCycle n n ∧
            q.1 (Fin.castAdd n ⟨0, hn⟩) ∈ Set.range (Fin.natAdd n)} = n ∧
    Nat.card {q : Perm (Fin (n + n)) × Perm (Fin (n + n)) //
      isTwoOnePartition q.1.partition ∧ isTwoOnePartition q.2.partition ∧
        q.1.trans q.2 = twoBlockCycle n n ∧
          q.1 (Fin.castAdd n ⟨0, hn⟩) ∈ Set.range (Fin.natAdd n)} = n := by
  obtain ⟨hmem, hcard⟩ := cross_dihedral_card_and_mem hn
  let D := {σ₁ : Perm (Fin (n + n)) // IsDihedralFactor (twoBlockCycle n n) σ₁ ∧
    σ₁ (Fin.castAdd n ⟨0, hn⟩) ∈ Set.range (Fin.natAdd n)}
  refine ⟨(Nat.card_congr ({
      toFun := fun q ↦ ⟨q.1.1, (trans_eq_and_involutive_iff_isDihedralFactor.mp
        ⟨(mem_carrier_twoOnePartition_iff.mp q.2.1).1,
          (mem_carrier_twoOnePartition_iff.mp q.2.2.1).1, q.2.2.2.1⟩).1, q.2.2.2.2⟩
      invFun := fun s ↦ ⟨(s.1, twoBlockCycle n n * s.1), (hmem s.1 s.2.1 s.2.2).1,
        (hmem s.1 s.2.1 s.2.2).2,
        (trans_eq_and_involutive_iff_isDihedralFactor.mpr ⟨s.2.1, rfl⟩).2.2, s.2.2⟩
      left_inv := fun ⟨⟨σ₁, σ₂⟩, h1, h2, htr, _⟩ ↦ Subtype.ext (Prod.ext rfl
        (trans_eq_and_involutive_iff_isDihedralFactor.mp
          ⟨(mem_carrier_twoOnePartition_iff.mp h1).1,
            (mem_carrier_twoOnePartition_iff.mp h2).1, htr⟩).2.symm)
      right_inv := fun _ ↦ rfl } : _ ≃ D)).trans hcard,
    (Nat.card_congr ({
      toFun := fun q ↦ ⟨q.1.1, (trans_eq_and_involutive_iff_isDihedralFactor.mp
        ⟨mul_self_eq_one_iff_isTwoOnePartition_partition.mpr q.2.1,
          mul_self_eq_one_iff_isTwoOnePartition_partition.mpr q.2.2.1, q.2.2.2.1⟩).1, q.2.2.2.2⟩
      invFun := fun s ↦
        let htr := trans_eq_and_involutive_iff_isDihedralFactor.mpr ⟨s.2.1, rfl⟩
        ⟨(s.1, twoBlockCycle n n * s.1),
          mul_self_eq_one_iff_isTwoOnePartition_partition.mp htr.1,
          mul_self_eq_one_iff_isTwoOnePartition_partition.mp htr.2.1, htr.2.2, s.2.2⟩
      left_inv := fun ⟨⟨σ₁, σ₂⟩, h1, h2, htr, _⟩ ↦ Subtype.ext (Prod.ext rfl
        (trans_eq_and_involutive_iff_isDihedralFactor.mp
          ⟨mul_self_eq_one_iff_isTwoOnePartition_partition.mpr h1,
            mul_self_eq_one_iff_isTwoOnePartition_partition.mpr h2, htr⟩).2.symm)
      right_inv := fun _ ↦ rfl } : _ ≃ D)).trans hcard⟩

/-- Group-multiplication (`*`) form of cross-block involutive splittings for `twoBlockCycle n n`. -/
theorem card_twoBlockCycle_splittings_mul {n : ℕ} (hn : 0 < n) :
    Nat.card {q : Perm (Fin (n + n)) × Perm (Fin (n + n)) //
      q.1 ∈ (conjClassOfPartition (twoOnePartition (n + n) n (by omega))).carrier ∧
        q.2 ∈ (conjClassOfPartition (twoOnePartition (n + n) n (by omega))).carrier ∧
          q.1 * q.2 = twoBlockCycle n n ∧
            q.1 (Fin.castAdd n ⟨0, hn⟩) ∈ Set.range (Fin.natAdd n)} = n := by
  have hconj : ∀ {σ₁ σ₂ : Perm (Fin (n + n))} {μ : (n + n).Partition},
      σ₁ * σ₁ = 1 → (σ₁ * σ₂ * σ₁⁻¹ ∈ (conjClassOfPartition μ).carrier ↔
        σ₂ ∈ (conjClassOfPartition μ).carrier) ∧
      (σ₁ * (σ₁ * σ₂ * σ₁⁻¹) = σ₂ * σ₁) ∧ σ₁ * (σ₁ * σ₂ * σ₁⁻¹) * σ₁⁻¹ = σ₂ := fun {σ₁ σ₂ _} h1 ↦
    ⟨by simp [mem_carrier_conjClassOfPartition_iff],
     by rw [inv_eq_iff_mul_eq_one.mpr h1, ← mul_assoc, ← mul_assoc, h1, one_mul],
     by
       have hi : σ₁⁻¹ = σ₁ := inv_eq_iff_mul_eq_one.mpr h1
       calc σ₁ * (σ₁ * σ₂ * σ₁⁻¹) * σ₁⁻¹ = (σ₁ * σ₁) * σ₂ * (σ₁ * σ₁) := by
             rw [hi]; simp [mul_assoc]
         _ = σ₂ := by rw [h1, one_mul, mul_one]⟩
  exact (Nat.card_congr ({
    toFun := fun ⟨⟨σ₁, σ₂⟩, h1, h2, hm, hr⟩ ↦
      have hc := hconj (μ := twoOnePartition (n + n) n (by omega))
        (mem_carrier_twoOnePartition_iff.mp h1).1
      ⟨(σ₁, σ₁ * σ₂ * σ₁⁻¹), h1, hc.1.mpr h2, by
        change (σ₁ * σ₂ * σ₁⁻¹) * σ₁ = _; rw [← hm]; simp [mul_assoc], hr⟩
    invFun := fun ⟨⟨σ₁, σ₂⟩, h1, h2, ht, hr⟩ ↦
      have hc := hconj (μ := twoOnePartition (n + n) n (by omega))
        (mem_carrier_twoOnePartition_iff.mp h1).1
      ⟨(σ₁, σ₁ * σ₂ * σ₁⁻¹), h1, hc.1.mpr h2, hc.2.1.trans ht, hr⟩
    left_inv := fun ⟨⟨σ₁, σ₂⟩, h1, _, _, _⟩ ↦ Subtype.ext (Prod.ext rfl
      (hconj (μ := twoOnePartition (n + n) n (by omega))
        (mem_carrier_twoOnePartition_iff.mp h1).1).2.2)
    right_inv := fun ⟨⟨σ₁, σ₂⟩, h1, _, _, _⟩ ↦ Subtype.ext (Prod.ext rfl
      (hconj (μ := twoOnePartition (n + n) n (by omega))
        (mem_carrier_twoOnePartition_iff.mp h1).1).2.2) } : _ ≃ _)).trans
    (card_twoBlockCycle_splittings_trans hn).1

/-- Concrete Figures 8–9 benchmark at $n = n' = 4$: $4$ cross-block $[2^4]$ splittings, with
$\sigma_1 = (0,7)(1,6)(2,5)(3,4)$ and $\sigma_2 = (1,7)(2,6)(3,5)(4,0)$. -/
theorem twoBlockCycle_four_benchmark :
    Nat.card {q : Perm (Fin (4 + 4)) × Perm (Fin (4 + 4)) //
      q.1 ∈ (conjClassOfPartition (twoOnePartition (4 + 4) 4 (by decide))).carrier ∧
        q.2 ∈ (conjClassOfPartition (twoOnePartition (4 + 4) 4 (by decide))).carrier ∧
          q.1.trans q.2 = twoBlockCycle 4 4 ∧
            q.1 (Fin.castAdd 4 ⟨0, by decide⟩) ∈ Set.range (Fin.natAdd 4)} = 4 ∧
    (List.ofFn (twoBlockCrossFactor1 (⟨3, by decide⟩ : Fin 4))).map Fin.val =
      [7, 6, 5, 4, 3, 2, 1, 0] ∧
    (List.ofFn (twoBlockCycle 4 4 * twoBlockCrossFactor1 (⟨3, by decide⟩ : Fin 4))).map Fin.val =
      [4, 7, 6, 5, 0, 3, 2, 1] := by
  refine ⟨(card_twoBlockCycle_splittings_trans (n := 4) (by decide)).1, by decide, ?_⟩
  rw [← (trans_eq_and_involutive_iff_isDihedralFactor.mp
    ⟨twoBlockCrossFactor1_mul_self _, twoBlockCrossFactor1_mul_self _,
      twoBlockCrossFactor1_trans (⟨3, by decide⟩ : Fin 4)⟩).2]
  decide

end Papers.arxiv_2406_17613
