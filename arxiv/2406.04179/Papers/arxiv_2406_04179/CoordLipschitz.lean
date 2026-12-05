module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Finset.Update
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2406_04179.RadialTrunc

/-!
# Coordinate Dependence and Discrete/Continuous `1`-Lipschitz Oscillation Bounds

Formalization of finite coordinate dependence (`DependsOnCoords`), discrete Hamming `1`-Lipschitz
potentials (`IsHammingOneLipschitz`) with equivalence to `LipschitzWith 1` on `Hamming X`,
continuous `ℓ¹` `1`-Lipschitz potentials (`IsOneLipschitzL1`) with equivalence to `LipschitzWith 1`
on `PiLp 1`, and the discrete and continuous oscillation estimates.

## Main declarations

* `Papers.arxiv_2406_04179.DependsOnCoords` and closure/update lemmas.
* `Papers.arxiv_2406_04179.IsHammingOneLipschitz`,
  `Papers.arxiv_2406_04179.isHammingOneLipschitz_iff_lipschitzWith`, and oscillation bounds.
* `Papers.arxiv_2406_04179.IsOneLipschitzL1`,
  `Papers.arxiv_2406_04179.isOneLipschitzL1_iff_lipschitzWith_piLp`, continuity, measurability,
  and oscillation bounds.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Section 1 Hamming distance, `1`-Lipschitz, and coordinate-support hypotheses (lines 35–51,
  72–76): `DependsOnCoords`, `IsHammingOneLipschitz`, `IsOneLipschitzL1`, and their metric bridges.
* Section (3.1) `(3.1.2)` (lines 347–353): `IsOneLipschitzL1.norm_le_sum_abs_of_zero`,
  `IsOneLipschitzL1.norm_le_sum_abs_of_zero_of_dependsOnCoords`.
* Section (5.3) `(5.3.1)` (lines 456–464): `IsHammingOneLipschitz.norm_sum_sub_le`,
  `IsHammingOneLipschitz.norm_sum_sub_le_of_dependsOnCoords`, `IsOneLipschitzL1.norm_sum_sub_le`,
  `IsOneLipschitzL1.norm_sum_sub_le_of_dependsOnCoords`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

/-! ### 1. Coordinate Dependence (`DependsOnCoords`) -/

section DependsOnCoords

variable {ι α β : Type*} {X : ι → Type*}

/-- Predicate expressing that `φ : (∀ j, X j) → α` depends only on the coordinates in `J`. -/
def DependsOnCoords (J : Finset ι) (φ : (∀ j, X j) → α) : Prop :=
  ∀ ⦃x y : ∀ j, X j⦄, (∀ j ∈ J, x j = y j) → φ x = φ y

/-- Definitional characterization of `DependsOnCoords`. -/
theorem dependsOnCoords_def (J : Finset ι) (φ : (∀ j, X j) → α) :
    DependsOnCoords J φ ↔ ∀ ⦃x y : ∀ j, X j⦄, (∀ j ∈ J, x j = y j) → φ x = φ y :=
  Iff.rfl

/-- Characterization of `DependsOnCoords` for simplification and `grind`. -/
@[simp, grind =]
theorem dependsOnCoords_iff (J : Finset ι) (φ : (∀ j, X j) → α) :
    DependsOnCoords J φ ↔ ∀ ⦃x y : ∀ j, X j⦄, (∀ j ∈ J, x j = y j) → φ x = φ y :=
  Iff.rfl

/-- Any constant function depends on any finite coordinate subset `J`. -/
theorem dependsOnCoords_const (J : Finset ι) (c : α) :
    DependsOnCoords J (fun _ : ∀ j, X j ↦ c) :=
  fun _ _ _ ↦ rfl

/-- A function that is globally constant depends on the empty coordinate set. -/
theorem dependsOnCoords_empty_of_const {φ : (∀ j, X j) → α}
    (h : ∀ x y : ∀ j, X j, φ x = φ y) : DependsOnCoords ∅ φ :=
  fun x y _ ↦ h x y

/-- A function depending on the empty coordinate set is globally constant. -/
theorem DependsOnCoords.eq_of_empty {φ : (∀ j, X j) → α}
    (h : DependsOnCoords ∅ φ) (x y : ∀ j, X j) : φ x = φ y :=
  h fun _ hj ↦ (Finset.notMem_empty _ hj).elim

/-- A function depends on `∅` if and only if it is globally constant. -/
theorem dependsOnCoords_empty_iff (φ : (∀ j, X j) → α) :
    DependsOnCoords ∅ φ ↔ ∀ x y : ∀ j, X j, φ x = φ y :=
  ⟨fun h ↦ h.eq_of_empty, dependsOnCoords_empty_of_const⟩

/-- Every function on a finite product depends on `Finset.univ`. -/
theorem dependsOnCoords_univ [Fintype ι] (φ : (∀ j, X j) → α) :
    DependsOnCoords Finset.univ φ :=
  fun _ _ h ↦ congrArg φ (funext fun j ↦ h j (Finset.mem_univ j))

/-- Monotonicity of coordinate dependence under set inclusion. -/
theorem DependsOnCoords.mono {J₁ J₂ : Finset ι} {φ : (∀ j, X j) → α}
    (h : DependsOnCoords J₁ φ) (hsub : J₁ ⊆ J₂) : DependsOnCoords J₂ φ :=
  fun _ _ hxy ↦ h fun j hj ↦ hxy j (hsub hj)

/-- Sum of two functions depending on `J` depends on `J`. -/
theorem DependsOnCoords.add [Add α] {J : Finset ι} {φ ψ : (∀ j, X j) → α}
    (hφ : DependsOnCoords J φ) (hψ : DependsOnCoords J ψ) :
    DependsOnCoords J (fun x ↦ φ x + ψ x) :=
  fun _ _ hxy ↦ congrArg₂ (· + ·) (hφ hxy) (hψ hxy)

/-- Difference of two functions depending on `J` depends on `J`. -/
theorem DependsOnCoords.sub [Sub α] {J : Finset ι} {φ ψ : (∀ j, X j) → α}
    (hφ : DependsOnCoords J φ) (hψ : DependsOnCoords J ψ) :
    DependsOnCoords J (fun x ↦ φ x - ψ x) :=
  fun _ _ hxy ↦ congrArg₂ (· - ·) (hφ hxy) (hψ hxy)

/-- Negation of a function depending on `J` depends on `J`. -/
theorem DependsOnCoords.neg [Neg α] {J : Finset ι} {φ : (∀ j, X j) → α}
    (hφ : DependsOnCoords J φ) : DependsOnCoords J (fun x ↦ -φ x) :=
  fun _ _ hxy ↦ congrArg Neg.neg (hφ hxy)

/-- Left scalar multiple of a function depending on `J` depends on `J`. -/
theorem DependsOnCoords.const_mul [Mul α] {J : Finset ι} {φ : (∀ j, X j) → α}
    (hφ : DependsOnCoords J φ) (c : α) : DependsOnCoords J (fun x ↦ c * φ x) :=
  fun _ _ hxy ↦ congrArg (c * ·) (hφ hxy)

/-- Product of two functions depending on `J` depends on `J`. -/
theorem DependsOnCoords.mul [Mul α] {J : Finset ι} {φ ψ : (∀ j, X j) → α}
    (hφ : DependsOnCoords J φ) (hψ : DependsOnCoords J ψ) :
    DependsOnCoords J (fun x ↦ φ x * ψ x) :=
  fun _ _ hxy ↦ congrArg₂ (· * ·) (hφ hxy) (hψ hxy)

/-- Constant `SMul` of a function depending on `J` depends on `J`. -/
theorem DependsOnCoords.const_smul {R : Type*} [SMul R α] {J : Finset ι} {φ : (∀ j, X j) → α}
    (hφ : DependsOnCoords J φ) (c : R) : DependsOnCoords J (fun x ↦ c • φ x) :=
  fun _ _ hxy ↦ congrArg (c • ·) (hφ hxy)

/-- Pointwise `SMul` of two functions depending on `J` depends on `J`. -/
theorem DependsOnCoords.smul {R : Type*} [SMul R α] {J : Finset ι}
    {c : (∀ j, X j) → R} {φ : (∀ j, X j) → α}
    (hc : DependsOnCoords J c) (hφ : DependsOnCoords J φ) :
    DependsOnCoords J (fun x ↦ c x • φ x) :=
  fun _ _ hxy ↦ congrArg₂ (· • ·) (hc hxy) (hφ hxy)

/-- A finite sum of functions `φ i` depending on `J i` depends on `s.biUnion J`. -/
theorem DependsOnCoords.sum {κ : Type*} [DecidableEq ι] [AddCommMonoid α]
    {s : Finset κ} {J : κ → Finset ι} {φ : κ → (∀ j, X j) → α}
    (hφ : ∀ i ∈ s, DependsOnCoords (J i) (φ i)) :
    DependsOnCoords (s.biUnion J) (fun x ↦ ∑ i ∈ s, φ i x) := fun _ _ hxy ↦
  Finset.sum_congr rfl fun i hi ↦ hφ i hi fun j hj ↦ hxy j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)

/-- A finite product of functions `φ i` depending on `J i` depends on `s.biUnion J`. -/
theorem DependsOnCoords.prod {κ : Type*} [DecidableEq ι] [CommMonoid α]
    {s : Finset κ} {J : κ → Finset ι} {φ : κ → (∀ j, X j) → α}
    (hφ : ∀ i ∈ s, DependsOnCoords (J i) (φ i)) :
    DependsOnCoords (s.biUnion J) (fun x ↦ ∏ i ∈ s, φ i x) := fun _ _ hxy ↦
  Finset.prod_congr rfl fun i hi ↦ hφ i hi fun j hj ↦ hxy j (Finset.mem_biUnion.mpr ⟨i, hi, hj⟩)

/-- Post-composition preserves coordinate dependence. -/
theorem DependsOnCoords.comp {J : Finset ι} {φ : (∀ j, X j) → α}
    (hφ : DependsOnCoords J φ) (g : α → β) : DependsOnCoords J (g ∘ φ) :=
  fun _ _ hxy ↦ congrArg g (hφ hxy)

/-- Updating a coordinate outside `J` does not change `φ` when `DependsOnCoords J φ`. -/
theorem DependsOnCoords.apply_update_of_notMem [DecidableEq ι]
    {J : Finset ι} {φ : (∀ j, X j) → α} (hφ : DependsOnCoords J φ)
    {k : ι} (hk : k ∉ J) (x : ∀ j, X j) (v : X k) :
    φ (Function.update x k v) = φ x :=
  hφ fun _ hj ↦ Function.update_of_ne (by rintro rfl; exact hk hj) v x

/-- Updating coordinates disjoint from `J` does not change `φ` when `DependsOnCoords J φ`. -/
theorem DependsOnCoords.apply_updateFinset_of_disjoint [DecidableEq ι]
    {J S : Finset ι} {φ : (∀ j, X j) → α} (hφ : DependsOnCoords J φ)
    (hJS : Disjoint J S) (x : ∀ j, X j) (y : ∀ j : S, X j) :
    φ (Function.updateFinset x S y) = φ x :=
  hφ fun j hj ↦ by simp [Function.updateFinset_def, Finset.disjoint_left.mp hJS hj]

/-- Fixing coordinate `k` to `v` reduces coordinate dependence from `J` to `J.erase k`. -/
theorem DependsOnCoords.fix_coord [DecidableEq ι]
    {J : Finset ι} {φ : (∀ j, X j) → α} (hφ : DependsOnCoords J φ) (k : ι) (v : X k) :
    DependsOnCoords (J.erase k) (fun x ↦ φ (Function.update x k v)) := fun _ _ hxy ↦ hφ fun j hj ↦
  if hjk : j = k then by subst hjk; simp
  else by simp only [Function.update_of_ne hjk]; exact hxy j (Finset.mem_erase.mpr ⟨hjk, hj⟩)

end DependsOnCoords

/-! ### 2. Hamming Metric and `1`-Lipschitz Functions (`IsHammingOneLipschitz`) -/

section IsHammingOneLipschitz

variable {ι : Type*} {X : ι → Type*}

/-- Predicate expressing that `φ : (∀ j, X j) → ℂ` is `1`-Lipschitz with respect to single
coordinate changes (equivalently, `1`-Lipschitz for the Hamming metric on finite products). -/
def IsHammingOneLipschitz (φ : (∀ j, X j) → ℂ) : Prop :=
  ∀ ⦃x y : ∀ j, X j⦄ ⦃j₀ : ι⦄, (∀ j, j ≠ j₀ → x j = y j) → ‖φ x - φ y‖ ≤ 1

/-- Definitional characterization of `IsHammingOneLipschitz`. -/
theorem isHammingOneLipschitz_def (φ : (∀ j, X j) → ℂ) :
    IsHammingOneLipschitz φ ↔
      ∀ ⦃x y : ∀ j, X j⦄ ⦃j₀ : ι⦄, (∀ j, j ≠ j₀ → x j = y j) → ‖φ x - φ y‖ ≤ 1 :=
  Iff.rfl

/-- Characterization of `IsHammingOneLipschitz` for simplification and `grind`. -/
@[simp, grind =]
theorem isHammingOneLipschitz_iff (φ : (∀ j, X j) → ℂ) :
    IsHammingOneLipschitz φ ↔
      ∀ ⦃x y : ∀ j, X j⦄ ⦃j₀ : ι⦄, (∀ j, j ≠ j₀ → x j = y j) → ‖φ x - φ y‖ ≤ 1 :=
  Iff.rfl

/-- Helper to establish `IsHammingOneLipschitz` by checking only pairs that differ at `j₀`. -/
theorem isHammingOneLipschitz_of_ne {φ : (∀ j, X j) → ℂ}
    (h : ∀ ⦃x y : ∀ j, X j⦄ ⦃j₀ : ι⦄,
      x j₀ ≠ y j₀ → (∀ j, j ≠ j₀ → x j = y j) → ‖φ x - φ y‖ ≤ 1) :
    IsHammingOneLipschitz φ := by
  classical
  intro x y j₀ hxy
  by_cases h0 : x j₀ = y j₀
  · have heq : x = y := funext fun j ↦ if hj : j = j₀ then hj ▸ h0 else hxy j hj
    simp [heq]
  · exact h h0 hxy

/-- Constant functions satisfy `IsHammingOneLipschitz`. -/
theorem IsHammingOneLipschitz.const (c : ℂ) :
    IsHammingOneLipschitz (fun _ : ∀ j, X j ↦ c) := by
  intro _ _ _ _
  simp

/-- Negation preserves `IsHammingOneLipschitz`. -/
theorem IsHammingOneLipschitz.neg {φ : (∀ j, X j) → ℂ} (hφ : IsHammingOneLipschitz φ) :
    IsHammingOneLipschitz (fun x ↦ -φ x) := by
  intro x y j₀ hxy
  rw [neg_sub_neg, norm_sub_rev]
  exact hφ hxy

/-- Subtracting a constant preserves `IsHammingOneLipschitz`. -/
theorem IsHammingOneLipschitz.sub_const {φ : (∀ j, X j) → ℂ} (hφ : IsHammingOneLipschitz φ)
    (c : ℂ) : IsHammingOneLipschitz (fun x ↦ φ x - c) := by
  intro x y j₀ hxy
  simpa [sub_sub_sub_cancel_right] using hφ hxy

/-- Fixing coordinate `k` preserves `IsHammingOneLipschitz`. -/
theorem IsHammingOneLipschitz.fix_coord [DecidableEq ι] {φ : (∀ j, X j) → ℂ}
    (hφ : IsHammingOneLipschitz φ) (k : ι) (v : X k) :
    IsHammingOneLipschitz (fun x ↦ φ (Function.update x k v)) := by
  intro x y j₀ hxy
  by_cases hjk : j₀ = k
  · subst hjk
    have heq : Function.update x j₀ v = Function.update y j₀ v := by
      ext j
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [Function.update_of_ne hj, hxy j hj]
    simp [heq]
  · refine hφ (j₀ := j₀) fun j hj ↦ ?_
    by_cases hjk' : j = k
    · subst hjk'; simp
    · simp [Function.update_of_ne hjk', hxy j hj]

/-- Post-composing with `radialProjBall L` (`0 ≤ L`) preserves `IsHammingOneLipschitz`. -/
theorem IsHammingOneLipschitz.radialProjBall {φ : (∀ j, X j) → ℂ} (hφ : IsHammingOneLipschitz φ)
    {L : ℝ} (hL : 0 ≤ L) :
    IsHammingOneLipschitz (fun x ↦ radialProjBall L (φ x)) :=
  fun x y _ hxy ↦ (radialProjBall_lip hL (φ x) (φ y)).trans (hφ hxy)

/-- Oscillation bound along an arbitrary finite coordinate subset `s` where `x` and `y` may
differ: if `x` and `y` agree outside `s`, then `‖φ x - φ y‖ ≤ s.card`. -/
theorem IsHammingOneLipschitz.norm_sub_le_card_of_agree_outside {φ : (∀ j, X j) → ℂ}
    (hφ : IsHammingOneLipschitz φ) (s : Finset ι) :
    ∀ x y : ∀ j, X j, (∀ j ∉ s, x j = y j) → ‖φ x - φ y‖ ≤ (s.card : ℝ) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro x y hxy
    have heq : x = y := funext fun j ↦ hxy j (Finset.notMem_empty j)
    simp [heq]
  · intro a s ha ih x y hxy
    let z : ∀ j, X j := Function.update x a (y a)
    have hxz : ‖φ x - φ z‖ ≤ 1 := by
      refine hφ (j₀ := a) fun j hj ↦ ?_
      simp [z, Function.update_of_ne hj]
    have hzy : ‖φ z - φ y‖ ≤ (s.card : ℝ) := by
      refine ih z y fun j hj ↦ ?_
      by_cases hja : j = a
      · subst hja; simp [z]
      · simp [z, Function.update_of_ne hja, hxy j (by simp [Finset.mem_insert, hja, hj])]
    calc
      ‖φ x - φ y‖ ≤ ‖φ x - φ z‖ + ‖φ z - φ y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 1 + (s.card : ℝ) := add_le_add hxz hzy
      _ = ((insert a s).card : ℝ) := by
        rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, add_comm]

/-- Any `IsHammingOneLipschitz` function satisfies `‖φ x - φ y‖ ≤ hammingDist x y`. -/
theorem IsHammingOneLipschitz.norm_sub_le_hammingDist [Fintype ι] [∀ j, DecidableEq (X j)]
    {φ : (∀ j, X j) → ℂ} (hφ : IsHammingOneLipschitz φ) (x y : ∀ j, X j) :
    ‖φ x - φ y‖ ≤ (hammingDist x y : ℝ) := by
  let s : Finset ι := Finset.univ.filter (fun j ↦ x j ≠ y j)
  have hs : s.card = hammingDist x y := rfl
  rw [← hs]
  refine hφ.norm_sub_le_card_of_agree_outside s x y fun j hj ↦ ?_
  simpa [s] using hj

/-- Equivalence between `IsHammingOneLipschitz` and `LipschitzWith 1` on `Hamming X`. -/
theorem isHammingOneLipschitz_iff_lipschitzWith [Fintype ι] [∀ j, DecidableEq (X j)]
    (φ : (∀ j, X j) → ℂ) :
    IsHammingOneLipschitz φ ↔ LipschitzWith 1 (φ ∘ Hamming.ofHamming) := by
  constructor
  · intro hφ
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [dist_eq_norm, Hamming.dist_eq_hammingDist] using
      hφ.norm_sub_le_hammingDist (Hamming.ofHamming x) (Hamming.ofHamming y)
  · intro hlip x y j₀ hxy
    classical
    have hdist := hlip.dist_le_mul (Hamming.toHamming x) (Hamming.toHamming y)
    have hcard : hammingDist x y ≤ 1 := by
      refine (Finset.card_le_card (t := {j₀}) ?_).trans (by simp)
      intro j hj
      rw [Finset.mem_filter] at hj
      by_contra hne
      exact hj.2 (hxy j (by simpa using hne))
    have hle : (hammingDist x y : ℝ) ≤ 1 := by exact_mod_cast hcard
    simpa [dist_eq_norm, Hamming.dist_eq_hammingDist] using hdist.trans (by simpa using hle)

/-- Sharp oscillation bound for `IsHammingOneLipschitz` functions depending on `J`. -/
theorem IsHammingOneLipschitz.norm_sub_le_card_of_dependsOnCoords {J : Finset ι}
    {φ : (∀ j, X j) → ℂ} (hφ : IsHammingOneLipschitz φ) (hdep : DependsOnCoords J φ)
    (x y : ∀ j, X j) :
    ‖φ x - φ y‖ ≤ (J.card : ℝ) := by
  classical
  let z : ∀ j, X j := fun j ↦ if j ∈ J then x j else y j
  have hxz : φ z = φ x := hdep fun j hj ↦ by simp [z, hj]
  rw [← hxz]
  refine hφ.norm_sub_le_card_of_agree_outside J z y fun j hj ↦ ?_
  simp [z, hj]

/-- Global oscillation bound for an `IsHammingOneLipschitz` function:
`‖φ x - φ y‖ ≤ Fintype.card ι`. -/
theorem IsHammingOneLipschitz.norm_sub_le_card [Fintype ι] {φ : (∀ j, X j) → ℂ}
    (hφ : IsHammingOneLipschitz φ) (x y : ∀ j, X j) :
    ‖φ x - φ y‖ ≤ (Fintype.card ι : ℝ) := by
  simpa using hφ.norm_sub_le_card_of_dependsOnCoords (dependsOnCoords_univ φ) x y

/-- Discrete oscillation bound for a finite sum of `IsHammingOneLipschitz` functions:
`‖(∑ i ∈ s, φ i x) - (∑ i ∈ s, φ i x₀)‖ ≤ s.card * Fintype.card ι`. -/
theorem IsHammingOneLipschitz.norm_sum_sub_le {κ : Type*} [Fintype ι]
    {s : Finset κ} {φ : κ → (∀ j, X j) → ℂ}
    (hφ : ∀ i ∈ s, IsHammingOneLipschitz (φ i)) (x x₀ : ∀ j, X j) :
    ‖(∑ i ∈ s, φ i x) - (∑ i ∈ s, φ i x₀)‖ ≤ (s.card : ℝ) * (Fintype.card ι : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ s, (φ i x - φ i x₀)‖ ≤ ∑ i ∈ s, ‖φ i x - φ i x₀‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, (Fintype.card ι : ℝ) :=
      Finset.sum_le_sum fun i hi ↦ (hφ i hi).norm_sub_le_card x x₀
    _ = (s.card : ℝ) * (Fintype.card ι : ℝ) := by simp [nsmul_eq_mul]

/-- Sharp discrete oscillation bound for a sum of `IsHammingOneLipschitz` functions with
coordinate supports `J i`:
`‖(∑ i ∈ s, φ i x) - (∑ i ∈ s, φ i x₀)‖ ≤ ∑ i ∈ s, (J i).card`. -/
theorem IsHammingOneLipschitz.norm_sum_sub_le_of_dependsOnCoords {κ : Type*}
    {s : Finset κ} {J : κ → Finset ι} {φ : κ → (∀ j, X j) → ℂ}
    (hφ : ∀ i ∈ s, IsHammingOneLipschitz (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i)) (x x₀ : ∀ j, X j) :
    ‖(∑ i ∈ s, φ i x) - (∑ i ∈ s, φ i x₀)‖ ≤ ∑ i ∈ s, ((J i).card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans <|
    Finset.sum_le_sum fun i hi ↦ (hφ i hi).norm_sub_le_card_of_dependsOnCoords (hdep i hi) x x₀

end IsHammingOneLipschitz

/-! ### 3. Continuous `ℓ¹` `1`-Lipschitz Functions and Oscillation Bounds (`IsOneLipschitzL1`) -/

section IsOneLipschitzL1

variable {ι : Type*} [Fintype ι]

/-- Predicate expressing that `φ : (ι → ℝ) → ℂ` is `1`-Lipschitz with respect to the `ℓ¹`
metric `∑ j, |x j - y j|`. -/
def IsOneLipschitzL1 (φ : (ι → ℝ) → ℂ) : Prop :=
  ∀ x y : ι → ℝ, ‖φ x - φ y‖ ≤ ∑ j, |x j - y j|

/-- Definitional characterization of `IsOneLipschitzL1`. -/
theorem isOneLipschitzL1_def (φ : (ι → ℝ) → ℂ) :
    IsOneLipschitzL1 φ ↔ ∀ x y : ι → ℝ, ‖φ x - φ y‖ ≤ ∑ j, |x j - y j| :=
  Iff.rfl

/-- Characterization of `IsOneLipschitzL1` for simplification and `grind`. -/
@[simp, grind =]
theorem isOneLipschitzL1_iff (φ : (ι → ℝ) → ℂ) :
    IsOneLipschitzL1 φ ↔ ∀ x y : ι → ℝ, ‖φ x - φ y‖ ≤ ∑ j, |x j - y j| :=
  Iff.rfl

/-- Equivalence between `IsOneLipschitzL1` and `LipschitzWith 1` on `PiLp 1 (fun _ : ι ↦ ℝ)`. -/
theorem isOneLipschitzL1_iff_lipschitzWith_piLp (φ : (ι → ℝ) → ℂ) :
    IsOneLipschitzL1 φ ↔
      LipschitzWith 1 (φ ∘ (WithLp.ofLp : PiLp 1 (fun _ : ι ↦ ℝ) → (ι → ℝ))) := by
  constructor
  · intro hφ
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa [Complex.dist_eq, PiLp.dist_eq_of_L1, Real.dist_eq] using hφ x.ofLp y.ofLp
  · intro hlip x y
    have hdist := hlip.dist_le_mul (WithLp.toLp 1 x) (WithLp.toLp 1 y)
    simpa [Complex.dist_eq, PiLp.dist_eq_of_L1, Real.dist_eq] using hdist

/-- Constant functions satisfy `IsOneLipschitzL1`. -/
theorem IsOneLipschitzL1.const (c : ℂ) :
    IsOneLipschitzL1 (fun _ : ι → ℝ ↦ c) := by
  intro x y
  simpa using Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ abs_nonneg (x j - y j)

/-- Negation preserves `IsOneLipschitzL1`. -/
theorem IsOneLipschitzL1.neg {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) :
    IsOneLipschitzL1 (fun x ↦ -φ x) := by
  intro x y
  rw [neg_sub_neg, norm_sub_rev]
  exact hφ x y

/-- Subtracting a constant preserves `IsOneLipschitzL1`. -/
theorem IsOneLipschitzL1.sub_const {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) (c : ℂ) :
    IsOneLipschitzL1 (fun x ↦ φ x - c) := by
  intro x y
  simpa [sub_sub_sub_cancel_right] using hφ x y

/-- Subtracting `φ x₀` preserves `IsOneLipschitzL1`. -/
theorem IsOneLipschitzL1.sub_apply {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) (x₀ : ι → ℝ) :
    IsOneLipschitzL1 (fun x ↦ φ x - φ x₀) :=
  hφ.sub_const (φ x₀)

/-- Fixing coordinate `k` preserves `IsOneLipschitzL1`. -/
theorem IsOneLipschitzL1.fix_coord [DecidableEq ι] {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ)
    (k : ι) (v : ℝ) :
    IsOneLipschitzL1 (fun x ↦ φ (Function.update x k v)) := by
  intro x y
  refine (hφ (Function.update x k v) (Function.update y k v)).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : j = k
  · subst hj; simp
  · simp [Function.update_of_ne hj]

/-- Post-composing with `radialProjBall L` (`0 ≤ L`) preserves `IsOneLipschitzL1`. -/
theorem IsOneLipschitzL1.radialProjBall {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ)
    {L : ℝ} (hL : 0 ≤ L) :
    IsOneLipschitzL1 (fun x ↦ radialProjBall L (φ x)) :=
  fun x y ↦ (radialProjBall_lip hL (φ x) (φ y)).trans (hφ x y)

/-- Every `IsOneLipschitzL1` function is continuous. -/
theorem IsOneLipschitzL1.continuous {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) :
    Continuous φ := by
  have hlip : LipschitzWith 1 (φ ∘ (WithLp.ofLp : PiLp 1 (fun _ : ι ↦ ℝ) → (ι → ℝ))) :=
    (isOneLipschitzL1_iff_lipschitzWith_piLp φ).mp hφ
  exact hlip.continuous.comp (PiLp.continuous_toLp 1 (fun _ : ι ↦ ℝ))

/-- Every `IsOneLipschitzL1` function is Borel measurable. -/
theorem IsOneLipschitzL1.measurable {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) :
    Measurable φ :=
  hφ.continuous.measurable

/-- Sharp `ℓ¹` Lipschitz bound when `φ` depends only on coordinates `J`. -/
theorem IsOneLipschitzL1.norm_sub_le_of_dependsOnCoords {J : Finset ι} {φ : (ι → ℝ) → ℂ}
    (hφ : IsOneLipschitzL1 φ) (hdep : DependsOnCoords J φ) (x y : ι → ℝ) :
    ‖φ x - φ y‖ ≤ ∑ j ∈ J, |x j - y j| := by
  classical
  let z : ι → ℝ := fun j ↦ if j ∈ J then x j else y j
  have hxz : φ z = φ x := hdep fun j hj ↦ by simp [z, hj]
  rw [← hxz]
  calc
    ‖φ z - φ y‖ ≤ ∑ j, |z j - y j| := hφ z y
    _ = ∑ j ∈ J, |x j - y j| := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J)]
      have h1 : Finset.univ.filter (· ∈ J) = J := by ext j; simp
      have h2 : ∑ j ∈ Finset.univ.filter (· ∉ J), |z j - y j| = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hnot : j ∉ J := (Finset.mem_filter.mp hj).2
          simp [z, hnot]
      rw [h1, h2, add_zero]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [z, hj]

/-- If `φ` satisfies `IsOneLipschitzL1` and `φ 0 = 0`, then `‖φ x‖ ≤ ∑ j, |x j|`. -/
theorem IsOneLipschitzL1.norm_le_sum_abs_of_zero {φ : (ι → ℝ) → ℂ}
    (hφ : IsOneLipschitzL1 φ) (h0 : φ 0 = 0) (x : ι → ℝ) :
    ‖φ x‖ ≤ ∑ j, |x j| := by
  simpa [h0] using hφ x 0

/-- Sharp coordinate-restricted linear growth bound: if `φ` satisfies `IsOneLipschitzL1`,
`DependsOnCoords J φ`, and `φ 0 = 0`, then `‖φ x‖ ≤ ∑ j ∈ J, |x j|`. -/
theorem IsOneLipschitzL1.norm_le_sum_abs_of_zero_of_dependsOnCoords {J : Finset ι}
    {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) (hdep : DependsOnCoords J φ)
    (h0 : φ 0 = 0) (x : ι → ℝ) :
    ‖φ x‖ ≤ ∑ j ∈ J, |x j| := by
  simpa [h0] using hφ.norm_sub_le_of_dependsOnCoords hdep x 0

/-- Continuous oscillation bound for a finite sum of `IsOneLipschitzL1` functions:
`‖(∑ i ∈ s, φ i x) - (∑ i ∈ s, φ i 0)‖ ≤ s.card * ∑ j, |x j|`. -/
theorem IsOneLipschitzL1.norm_sum_sub_le {κ : Type*} {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ}
    (hφ : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) (x : ι → ℝ) :
    ‖(∑ i ∈ s, φ i x) - (∑ i ∈ s, φ i 0)‖ ≤ (s.card : ℝ) * ∑ j, |x j| := by
  rw [← Finset.sum_sub_distrib]
  calc
    ‖∑ i ∈ s, (φ i x - φ i 0)‖ ≤ ∑ i ∈ s, ‖φ i x - φ i 0‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, ∑ j, |x j| :=
      Finset.sum_le_sum fun i hi ↦ by simpa using hφ i hi x 0
    _ = (s.card : ℝ) * ∑ j, |x j| := by simp [nsmul_eq_mul]

/-- Sharp continuous oscillation bound for a finite sum of `IsOneLipschitzL1` functions with
coordinate supports `J i`. -/
theorem IsOneLipschitzL1.norm_sum_sub_le_of_dependsOnCoords {κ : Type*} {s : Finset κ}
    {J : κ → Finset ι} {φ : κ → (ι → ℝ) → ℂ} (hφ : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    (hdep : ∀ i ∈ s, DependsOnCoords (J i) (φ i)) (x x₀ : ι → ℝ) :
    ‖(∑ i ∈ s, φ i x) - (∑ i ∈ s, φ i x₀)‖ ≤ ∑ i ∈ s, ∑ j ∈ J i, |x j - x₀ j| := by
  rw [← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans <|
    Finset.sum_le_sum fun i hi ↦ (hφ i hi).norm_sub_le_of_dependsOnCoords (hdep i hi) x x₀

end IsOneLipschitzL1

end Papers.arxiv_2406_04179
