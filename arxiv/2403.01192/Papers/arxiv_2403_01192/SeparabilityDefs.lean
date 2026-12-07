module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maojiang Tian, Minyang Chen, Wei Du, Yang
   Tang, Yaochu Jin, Gary G. Yen, "A Composite Decomposition Method for Large-Scale Global
   Optimization", arXiv:2403.01192 (v2), https://arxiv.org/abs/2403.01192v2. Original paper
   copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import PaperLib.Optimization.GlobalOptimization.Separability.DifferentialGrouping

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separability Taxonomy and Hierarchical Examples (`arXiv:2403.01192v2`, Section II.A)

Formalization of Section II.A (*Basic Definitions*) of Tian, Chen, Du, Tang, Jin, and Yen,
*"A Composite Decomposition Method for Large-Scale Global Optimization"* (`arXiv:2403.01192v2`),
on finite-dimensional vector spaces `Fin n → ℝ` and rectangular box domains `boxDomain lb ub`:
1. **Box domain and midpoint context**: `boxDomain`, `midpointContext`, membership, nonemptiness,
   and closure under coordinate splicing and single-coordinate replacement.
2. **Group partitions and general/additive separability**: `IsGroupPartition` (`k ≤ n`, singleton
   characterization at `k = n`, and full-versus-partial dichotomy), `singletonPartition`,
   `IsLSGOSeparableOn`, `IsFullySeparableOn`, `IsPartiallySeparableOn`,
   `IsLSGOAdditivelySeparableOn`, and `IsFullyAdditivelySeparableOn`.
3. **Multiplicative separability and Example 1**: `IsLiteralMultSeparableOn`,
   `IsPointwiseMultSeparableOn`, `IsStrictSignMultSeparableOn`, `IsFullyMultSeparableOn`,
   zero-absorption and sign-changing counterexamples, and the three-variable hierarchical
   objective `example1Fun` (`x₀ + (x₁² + 1)(x₂² + 1)`).
4. **Composite separability and Example 2**: `IsLiteralCompositeSeparableOn`,
   `IsStrictCompositeSeparableOn`, monotone minimizer preservation, strict-monotone separability
   equivalence, non-strict plateau counterexample, and `example2Fun` (`√(x₀² + x₁²)`).

## Main declarations

- `Papers.arxiv_2403_01192.boxDomain`, `midpointContext`, `IsGroupPartition`,
  `singletonPartition`, `IsLSGOSeparableOn`, `IsFullySeparableOn`, `IsPartiallySeparableOn`,
  `IsLSGOAdditivelySeparableOn`, `IsFullyAdditivelySeparableOn`,
  `IsLSGOAdditivelySeparableOn.isLSGOSeparableOn`.
- `Papers.arxiv_2403_01192.IsLiteralMultSeparableOn`, `IsPointwiseMultSeparableOn`,
  `IsStrictSignMultSeparableOn`, `IsFullyMultSeparableOn`,
  `IsStrictSignMultSeparableOn.isLSGOSeparableOn`,
  `not_isLSGOSeparableOn_zero_absorption`, `not_isLSGOSeparableOn_pointwise_sign_changing`.
- `Papers.arxiv_2403_01192.example1Fun`, `example1Sub2`, `example1Stage1Groups`,
  `isLSGOAdditivelySeparableOn_example1Fun`, `isArgminSeparableOn_example1Sub2`,
  `isFullySeparableOn_example1Fun`.
- `Papers.arxiv_2403_01192.IsLiteralCompositeSeparableOn`, `IsStrictCompositeSeparableOn`,
  `isMinOn_boxDomain_comp_of_monotoneOn`, `isLSGOSeparableOn_comp_iff_of_strictMonoOn`,
  `not_isFullySeparableOn_comp_monotone_max`, `example2Fun`, `isFullySeparableOn_example2Fun`,
  `isMinOn_example2Fun_zero`.

## Source correspondence

Anchored to `TAI_template.tex` (`arXiv:2403.01192v2`, Section II.A, lines 275–356):
- `\label{defn:Separability}` and Remarks 1–2 (lines 279–300): `IsGroupPartition`,
  `IsGroupPartition.le_dim`, `IsGroupPartition.exists_eq_singleton_of_eq`,
  `IsGroupPartition.eq_or_lt_dim`, `singletonPartition`, `IsLSGOSeparableOn`,
  `IsFullySeparableOn`, `IsPartiallySeparableOn`.
- `\label{Additive Separability}` (lines 302–313): `IsLSGOAdditivelySeparableOn`,
  `IsFullyAdditivelySeparableOn`, `IsLSGOAdditivelySeparableOn.isLSGOSeparableOn`,
  `IsFullyAdditivelySeparableOn.isFullySeparableOn`.
- `\label{Multiplicative Separability}` and `\label{MSV}` (lines 318–340):
  `IsLiteralMultSeparableOn`, `IsPointwiseMultSeparableOn`, `IsStrictSignMultSeparableOn`,
  `IsFullyMultSeparableOn`, `IsStrictSignMultSeparableOn.isLSGOSeparableOn`,
  `not_isLSGOSeparableOn_zero_absorption`, `not_isLSGOSeparableOn_pointwise_sign_changing`,
  `example1Fun`, `example1Sub2`, `isLSGOAdditivelySeparableOn_example1Fun`,
  `isStrictSignMultSeparableOn_example1Sub2_subspace`, `isArgminSeparableOn_example1Sub2`,
  `isFullySeparableOn_example1Fun`.
- `\label{Composite Separability}` and Example 2 (lines 342–356):
  `IsLiteralCompositeSeparableOn`, `IsStrictCompositeSeparableOn`,
  `isMinOn_boxDomain_comp_of_monotoneOn`, `isLSGOSeparableOn_comp_iff_of_strictMonoOn`,
  `IsStrictCompositeSeparableOn.isLSGOSeparableOn`, `not_isFullySeparableOn_comp_monotone_max`,
  `example2Fun`, `isFullySeparableOn_example2Fun`, `isMinOn_example2Fun_zero`.

## Formalization Notes

1. **Multiplicative separability (`\label{Multiplicative Separability}`, line 323)**: allowing
   `0 ≤ f_i(X_i)` permits zero absorption (`not_isLSGOSeparableOn_zero_absorption`), and reading
   Condition 2 pointwise makes it automatic on `ℝ`
   (`not_isLSGOSeparableOn_pointwise_sign_changing`);
   uniform strict sign (`IsStrictSignMultSeparableOn`, matching line 331) restores separability.
2. **Composite separability (`\label{Composite Separability}`, line 347)**: non-strict monotonicity
   allows constant plateaus to introduce spurious slice minimizers
   (`not_isFullySeparableOn_comp_monotone_max`), while `StrictMonoOn H (g '' boxDomain lb ub)`
   (`IsStrictCompositeSeparableOn`) yields exact separability equivalence.
-/

public section

namespace Optimization

export PaperLib.Optimization (
  coordReplace coordReplace_def coordReplace_same coordReplace_ne coordReplace_self
  coordReplace_idem coordReplace_comm
  coordShift coordShift_def coordShift_eq_coordReplace coordShift_same coordShift_ne
  coordShift_coordReplace_same coordShift_coordReplace_ne coordShift_zero
  coordForwardDiff coordForwardDiff_def coordForwardDiff_add coordForwardDiff_sum
  coordForwardDiff_zero
  dgCrossResidual dgCrossResidual_def dgCrossResidual_self_right dgCrossResidual_skew
  dgCrossResidual_add dgCrossResidual_sum
  rdgMixedDiff rdgMixedDiff_def rdgMixedDiff_comm rdgMixedDiff_zero_left rdgMixedDiff_zero_right
  rdgMixedDiff_const rdgMixedDiff_add rdgMixedDiff_neg rdgMixedDiff_sub rdgMixedDiff_smul
  rdgMixedDiff_sum rdgMixedDiff_add_right rdgMixedDiff_add_left rdgMixedDiff_ne_zero_left_or_right
  dgCrossResidual_eq_rdgMixedDiff rdgMixedDiff_eq_zero_of_eq_on_left
  rdgMixedDiff_eq_zero_of_eq_on_right rdgMixedDiff_eq_zero_of_forall_not_inter_nonempty
  exists_block_inter_of_rdgMixedDiff_ne_zero
  rdgMixedDiff_smul_eq_zero_of_forall_not_inter_nonempty
  exists_block_inter_nonempty_of_rdgMixedDiff_ne_zero rdgMixedDiff_eq_zero_of_pairwiseDisjoint
  exists_binary_split_rdgMixedDiff_ne_zero
  exists_block_inter_left_or_right_of_rdgMixedDiff_ne_zero
  exists_additive_split_iff_rdgMixedDiff_eq_zero exists_block_mem_of_dgCrossResidual_ne_zero
  dgCrossResidual_eq_zero_of_pairwiseDisjoint
  logForwardDiff logForwardDiff_def logForwardDiff_eq_coordForwardDiff_log
  ddgCrossResidual ddgCrossResidual_def ddgCrossResidual_eq_dgCrossResidual_log
  ddgCrossResidual_self_right exists_block_mem_of_ddgCrossResidual_ne_zero
  ddgCrossResidual_eq_zero_of_forall_not_mem_both ddgCrossResidual_eq_zero_of_pairwiseDisjoint
)

section SeparabilityCompat

/-- Splice coordinates of `y` on `S` over context vector `c`. -/
noncomputable def coordSplice {ι : Type*} {α : ι → Type*} (S : Set ι) (c y : ∀ i, α i) :
    ∀ i, α i := by
  classical exact fun i ↦ if i ∈ S then y i else c i

@[simp, grind =] theorem coordSplice_of_mem {ι : Type*} {α : ι → Type*} {S : Set ι}
    (c y : ∀ i, α i) {i : ι} (hi : i ∈ S) : coordSplice S c y i = y i := by
  classical simp [coordSplice, hi]

@[simp, grind =] theorem coordSplice_of_notMem {ι : Type*} {α : ι → Type*} {S : Set ι}
    (c y : ∀ i, α i) {i : ι} (hi : i ∉ S) : coordSplice S c y i = c i := by
  classical simp [coordSplice, hi]

@[simp, grind =] theorem coordSplice_self {ι : Type*} {α : ι → Type*} (S : Set ι)
    (x : ∀ i, α i) : coordSplice S x x = x := by
  classical ext i; simp [coordSplice]

@[simp, grind =] theorem coordSplice_univ {ι : Type*} {α : ι → Type*} (c y : ∀ i, α i) :
    coordSplice Set.univ c y = y := by
  classical ext i; simp [coordSplice]

theorem coordSplice_mem_pi {ι : Type*} {α : ι → Type*} {Ω : ∀ i, Set (α i)} {S : Set ι}
    {c y : ∀ i, α i} (hc : c ∈ Set.pi Set.univ Ω) (hy : y ∈ Set.pi Set.univ Ω) :
    coordSplice S c y ∈ Set.pi Set.univ Ω := by
  intro i _
  by_cases hi : i ∈ S
  · rw [coordSplice_of_mem c y hi]; exact hy i (Set.mem_univ i)
  · rw [coordSplice_of_notMem c y hi]; exact hc i (Set.mem_univ i)

/-- A function `f` depends only on coordinates in `S`. -/
def DependsOnlyOn {ι : Type*} {α : ι → Type*} {β : Type*} (S : Set ι) (f : (∀ i, α i) → β) :
    Prop :=
  ∀ ⦃x y : ∀ i, α i⦄, (∀ i ∈ S, x i = y i) → f x = f y

theorem dependsOnlyOn_iff {ι : Type*} {α : ι → Type*} {β : Type*} {S : Set ι}
    {f : (∀ i, α i) → β} :
    DependsOnlyOn S f ↔ ∀ ⦃x y : ∀ i, α i⦄, (∀ i ∈ S, x i = y i) → f x = f y := Iff.rfl

theorem dependsOnlyOn_eval {ι : Type*} {α : ι → Type*} {S : Set ι} {i : ι} (hi : i ∈ S) :
    DependsOnlyOn S (fun x : ∀ j, α j ↦ x i) := fun _ _ hxy ↦ hxy i hi

theorem DependsOnlyOn.mono {ι : Type*} {α : ι → Type*} {β : Type*} {S T : Set ι}
    {f : (∀ i, α i) → β} (hf : DependsOnlyOn S f) (hST : S ⊆ T) : DependsOnlyOn T f :=
  fun _ _ hxy ↦ hf fun i hi ↦ hxy i (hST hi)

theorem DependsOnlyOn.comp {ι : Type*} {α : ι → Type*} {β γ : Type*} {S : Set ι}
    {f : (∀ i, α i) → β} (hf : DependsOnlyOn S f) (h : β → γ) : DependsOnlyOn S (h ∘ f) :=
  fun _ _ hxy ↦ congrArg h (hf hxy)

theorem DependsOnlyOn.add {ι : Type*} {α : ι → Type*} {β : Type*} [Add β] {S : Set ι}
    {f g : (∀ i, α i) → β} (hf : DependsOnlyOn S f) (hg : DependsOnlyOn S g) :
    DependsOnlyOn S (fun x ↦ f x + g x) :=
  fun _ _ hxy ↦ congrArg₂ (· + ·) (hf hxy) (hg hxy)

theorem DependsOnlyOn.sum {ι κ : Type*} {α : ι → Type*} {β : Type*} [AddCommMonoid β]
    {S : Set ι} {s : Finset κ} {g : κ → (∀ i, α i) → β}
    (hg : ∀ k ∈ s, DependsOnlyOn S (g k)) : DependsOnlyOn S (fun x ↦ ∑ k ∈ s, g k x) :=
  fun _ _ hxy ↦ Finset.sum_congr rfl fun k hk ↦ hg k hk hxy

theorem DependsOnlyOn.coordSplice_right {ι : Type*} {α : ι → Type*} {β : Type*} {S : Set ι}
    {f : (∀ i, α i) → β} (hf : DependsOnlyOn S f) (c x : ∀ i, α i) :
    f (coordSplice S c x) = f x :=
  hf fun _ hi ↦ coordSplice_of_mem c x hi

theorem DependsOnlyOn.coordSplice_of_disjoint {ι : Type*} {α : ι → Type*} {β : Type*}
    {S T : Set ι} {f : (∀ i, α i) → β} (hf : DependsOnlyOn S f) (hST : Disjoint S T)
    (c y : ∀ i, α i) : f (coordSplice T c y) = f c :=
  hf fun _ hi ↦ coordSplice_of_notMem c y (Set.disjoint_left.mp hST hi)

theorem coordSplice_sub_eq_of_sum_dependsOnlyOn {ι κ : Type*} {α : ι → Type*} {β : Type*}
    [AddCommGroup β] {Ω : ∀ i, Set (α i)} {s : Finset κ} {S : κ → Set ι}
    {f : (∀ i, α i) → β} {g : κ → (∀ i, α i) → β} {c x : ∀ i, α i} {b : κ}
    (hdisj : (s : Set κ).PairwiseDisjoint S) (hdep : ∀ j ∈ s, DependsOnlyOn (S j) (g j))
    (hf : ∀ z ∈ Set.pi Set.univ Ω, f z = ∑ j ∈ s, g j z)
    (hc : c ∈ Set.pi Set.univ Ω) (hx : x ∈ Set.pi Set.univ Ω) (hb : b ∈ s) :
    f (coordSplice (S b) c x) - f c = g b x - g b c := by
  classical
  rw [hf _ (coordSplice_mem_pi hc hx), hf _ hc, ← Finset.sum_sub_distrib]
  have hterm : ∀ j ∈ s, g j (coordSplice (S b) c x) - g j c =
      if j = b then g b x - g b c else 0 := by
    intro j hj; split_ifs with hjb
    · subst hjb; rw [(hdep j hj).coordSplice_right c x]
    · rw [(hdep j hj).coordSplice_of_disjoint (hdisj hj hb hjb) c x, sub_self]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' s b]; simp [hb]

/-- Argmin separability of `f` on `Ω` across coordinate groups `G` relative to context `c`. -/
def IsArgminSeparableOn {ι κ : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    (Ω : Set (∀ i, α i)) (G : κ → Set ι) (c : ∀ i, α i) (f : (∀ i, α i) → β) : Prop :=
  ∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
    (IsMinOn f Ω x ↔ ∀ j : κ, IsMinOn (fun y ↦ f (coordSplice (G j) c y)) Ω x)

theorem isArgminSeparableOn_iff {ι κ : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    {Ω : Set (∀ i, α i)} {G : κ → Set ι} {c : ∀ i, α i} {f : (∀ i, α i) → β} :
    IsArgminSeparableOn Ω G c f ↔ ∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
      (IsMinOn f Ω x ↔ ∀ j : κ, IsMinOn (fun y ↦ f (coordSplice (G j) c y)) Ω x) := Iff.rfl

/-- Single-coordinate separability of `f` on `Ω` relative to context `c`. -/
def IsCoordSeparableOn {ι : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    (Ω : Set (∀ i, α i)) (c : ∀ i, α i) (f : (∀ i, α i) → β) : Prop :=
  IsArgminSeparableOn Ω (fun i ↦ {i}) c f

theorem isCoordSeparableOn_iff {ι : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    {Ω : Set (∀ i, α i)} {c : ∀ i, α i} {f : (∀ i, α i) → β} :
    IsCoordSeparableOn Ω c f ↔ ∀ ⦃x : ∀ i, α i⦄, x ∈ Ω →
      (IsMinOn f Ω x ↔ ∀ i : ι, IsMinOn (fun y ↦ f (coordSplice {i} c y)) Ω x) := Iff.rfl

theorem isCoordSeparableOn_iff_isArgminSeparableOn {ι : Type*} {α : ι → Type*} {β : Type*}
    [Preorder β] {Ω : Set (∀ i, α i)} {c : ∀ i, α i} {f : (∀ i, α i) → β} :
    IsCoordSeparableOn Ω c f ↔ IsArgminSeparableOn Ω (fun i ↦ {i}) c f := Iff.rfl

/-- Additive separability of `f` on `Ω` across pairwise-disjoint groups `G` indexed by `s`. -/
def IsAdditivelySeparableOn {ι κ : Type*} {α : ι → Type*} {β : Type*} [AddCommMonoid β]
    (Ω : Set (∀ i, α i)) (s : Finset κ) (G : κ → Set ι) (f : (∀ i, α i) → β) : Prop :=
  (s : Set κ).PairwiseDisjoint G ∧ ∃ g : κ → (∀ i, α i) → β,
    (∀ j ∈ s, DependsOnlyOn (G j) (g j)) ∧ ∀ x ∈ Ω, f x = ∑ j ∈ s, g j x

theorem isAdditivelySeparableOn_iff {ι κ : Type*} {α : ι → Type*} {β : Type*} [AddCommMonoid β]
    {Ω : Set (∀ i, α i)} {s : Finset κ} {G : κ → Set ι} {f : (∀ i, α i) → β} :
    IsAdditivelySeparableOn Ω s G f ↔ (s : Set κ).PairwiseDisjoint G ∧
      ∃ g : κ → (∀ i, α i) → β, (∀ j ∈ s, DependsOnlyOn (G j) (g j)) ∧
        ∀ x ∈ Ω, f x = ∑ j ∈ s, g j x := Iff.rfl

theorem IsAdditivelySeparableOn.of_sum {ι κ : Type*} {α : ι → Type*} {β : Type*} [AddCommMonoid β]
    (Ω : Set (∀ i, α i)) {s : Finset κ} {G : κ → Set ι} {g : κ → (∀ i, α i) → β}
    (hdisj : (s : Set κ).PairwiseDisjoint G) (hdep : ∀ j ∈ s, DependsOnlyOn (G j) (g j)) :
    IsAdditivelySeparableOn Ω s G (fun x ↦ ∑ j ∈ s, g j x) :=
  ⟨hdisj, g, hdep, fun _ _ ↦ rfl⟩

theorem IsAdditivelySeparableOn.isArgminSeparableOn {ι κ : Type*} {α : ι → Type*}
    {Ω : ∀ i, Set (α i)} {s : Finset κ} {G : κ → Set ι} {c : ∀ i, α i} {f : (∀ i, α i) → ℝ}
    (hf : IsAdditivelySeparableOn (Set.pi Set.univ Ω) s G f) (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) (fun j : s ↦ G j.1) c f := by
  rcases hf with ⟨hdisj, g, hdep, hsum⟩
  intro x hx
  have hslice : ∀ j ∈ s, ∀ y ∈ Set.pi Set.univ Ω,
      f (coordSplice (G j) c x) ≤ f (coordSplice (G j) c y) ↔ g j x ≤ g j y := by
    intro j hj y hy
    have h1 := coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj hdep hsum hc hx hj
    have h2 := coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj hdep hsum hc hy hj
    constructor <;> intro <;> linarith
  refine ⟨fun hmin j y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
  · change f (coordSplice (G j.1) c x) ≤ f (coordSplice (G j.1) c y)
    rw [hslice j.1 j.2 y hy]
    have hxy := hmin (coordSplice_mem_pi hx hy (S := G j.1))
    change f x ≤ f (coordSplice (G j.1) x y) at hxy
    have hd := coordSplice_sub_eq_of_sum_dependsOnlyOn hdisj hdep hsum hx hy j.2
    linarith
  · change f x ≤ f y; rw [hsum x hx, hsum y hy]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hmj := hmin ⟨j, hj⟩ hy
    change f (coordSplice (G j) c x) ≤ f (coordSplice (G j) c y) at hmj
    exact (hslice j hj y hy).mp hmj

theorem IsAdditivelySeparableOn.isArgminSeparableOn_fintype {ι κ : Type*} [Fintype κ]
    {α : ι → Type*} {Ω : ∀ i, Set (α i)} {G : κ → Set ι} {c : ∀ i, α i} {f : (∀ i, α i) → ℝ}
    (hf : IsAdditivelySeparableOn (Set.pi Set.univ Ω) Finset.univ G f)
    (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) G c f := by
  have h := hf.isArgminSeparableOn hc
  intro x hx; rw [h hx]
  exact ⟨fun h' j ↦ h' ⟨j, Finset.mem_univ j⟩, fun h' j ↦ h' j.1⟩

theorem IsAdditivelySeparableOn.isCoordSeparableOn {ι : Type*} [Fintype ι] {α : ι → Type*}
    {Ω : ∀ i, Set (α i)} {c : ∀ i, α i} {f : (∀ i, α i) → ℝ}
    (hf : IsAdditivelySeparableOn (Set.pi Set.univ Ω) Finset.univ (fun i ↦ {i}) f)
    (hc : c ∈ Set.pi Set.univ Ω) :
    IsCoordSeparableOn (Set.pi Set.univ Ω) c f :=
  hf.isArgminSeparableOn_fintype hc

/-- Multiplicative separability of `f` on `Ω` across pairwise-disjoint groups `G` indexed by `s`.
-/
def IsMultiplicativelySeparableOn {ι κ : Type*} {α : ι → Type*} {β : Type*} [CommMonoid β]
    (Ω : Set (∀ i, α i)) (s : Finset κ) (G : κ → Set ι) (f : (∀ i, α i) → β) : Prop :=
  (s : Set κ).PairwiseDisjoint G ∧ ∃ g : κ → (∀ i, α i) → β,
    (∀ j ∈ s, DependsOnlyOn (G j) (g j)) ∧ ∀ x ∈ Ω, f x = ∏ j ∈ s, g j x

theorem isMultiplicativelySeparableOn_iff {ι κ : Type*} {α : ι → Type*} {β : Type*} [CommMonoid β]
    {Ω : Set (∀ i, α i)} {s : Finset κ} {G : κ → Set ι} {f : (∀ i, α i) → β} :
    IsMultiplicativelySeparableOn Ω s G f ↔ (s : Set κ).PairwiseDisjoint G ∧
      ∃ g : κ → (∀ i, α i) → β, (∀ j ∈ s, DependsOnlyOn (G j) (g j)) ∧
        ∀ x ∈ Ω, f x = ∏ j ∈ s, g j x := Iff.rfl

theorem IsMultiplicativelySeparableOn.of_prod {ι κ : Type*} {α : ι → Type*} {β : Type*}
    [CommMonoid β] (Ω : Set (∀ i, α i)) {s : Finset κ} {G : κ → Set ι}
    {g : κ → (∀ i, α i) → β} (hdisj : (s : Set κ).PairwiseDisjoint G)
    (hdep : ∀ j ∈ s, DependsOnlyOn (G j) (g j)) :
    IsMultiplicativelySeparableOn Ω s G (fun x ↦ ∏ j ∈ s, g j x) :=
  ⟨hdisj, g, hdep, fun _ _ ↦ rfl⟩

theorem isArgminSeparableOn_prod_fintype_of_const_strict_sign {ι κ : Type*} [Fintype κ]
    {α : ι → Type*} {Ω : ∀ i, Set (α i)} {G : κ → Set ι} {f : (∀ i, α i) → ℝ}
    {g : κ → (∀ i, α i) → ℝ} {c : ∀ i, α i}
    (hdisj : (Set.univ : Set κ).PairwiseDisjoint G) (hdep : ∀ j, DependsOnlyOn (G j) (g j))
    (hsign : ∀ j, (∀ x ∈ Set.pi Set.univ Ω, 0 < g j x) ∨ (∀ x ∈ Set.pi Set.univ Ω, g j x < 0))
    (hprod : ∀ x ∈ Set.pi Set.univ Ω, f x = ∏ j, g j x) (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) G c f := by
  classical
  let σ : κ → ℝ := fun j ↦ if ∀ x ∈ Set.pi Set.univ Ω, 0 < g j x then 1 else -1
  let S : ℝ := ∏ j : κ, σ j
  have hσ_sq : ∀ j, σ j * σ j = 1 := fun j ↦ by dsimp [σ]; split_ifs <;> norm_num
  have hσ_abs : ∀ j, ∀ x ∈ Set.pi Set.univ Ω, g j x = σ j * |g j x| := by
    intro j x hx; dsimp [σ]; split_ifs with hp
    · rw [one_mul, abs_of_pos (hp x hx)]
    · have hn : g j x < 0 := (hsign j).resolve_left hp x hx
      rw [abs_of_neg hn]; ring
  have habs_pos : ∀ j, ∀ x ∈ Set.pi Set.univ Ω, 0 < |g j x| := fun j x hx ↦
    abs_pos.mpr ((hsign j).elim (fun hp ↦ (hp x hx).ne') (fun hn ↦ (hn x hx).ne))
  have hf_eq : ∀ x ∈ Set.pi Set.univ Ω, f x = S * ∏ j : κ, |g j x| := by
    intro x hx; rw [hprod x hx]
    calc ∏ j, g j x = ∏ j, (σ j * |g j x|) := Finset.prod_congr rfl fun j _ ↦ hσ_abs j x hx
      _ = S * ∏ j, |g j x| := Finset.prod_mul_distrib
  have hS_pm : S = 1 ∨ S = -1 := by
    have : ∀ t : Finset κ, (∏ j ∈ t, σ j) = 1 ∨ (∏ j ∈ t, σ j) = -1 := by
      intro t; induction t using Finset.induction with
      | empty => left; simp
      | @insert a t ha ih =>
        rw [Finset.prod_insert ha]
        have ha1 : σ a = 1 ∨ σ a = -1 := by dsimp [σ]; split_ifs <;> simp
        rcases ha1 with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    exact this Finset.univ
  have hsplice_eq : ∀ j (u y : ∀ i, α i), u ∈ Set.pi Set.univ Ω → y ∈ Set.pi Set.univ Ω →
      f (coordSplice (G j) u y) = S * (∏ k ∈ Finset.univ.erase j, |g k u|) * |g j y| := by
    intro j u y hu hy
    rw [hf_eq _ (coordSplice_mem_pi hu hy),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have h1 : g j (coordSplice (G j) u y) = g j y := (hdep j).coordSplice_right u y
    have h2 : ∏ k ∈ Finset.univ.erase j, |g k (coordSplice (G j) u y)| =
        ∏ k ∈ Finset.univ.erase j, |g k u| := by
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      rw [(hdep k).coordSplice_of_disjoint (hdisj (Set.mem_univ k) (Set.mem_univ j) hkj) u y]
    rw [h1, h2]; ring
  have hrest_pos : ∀ j (u : ∀ i, α i), u ∈ Set.pi Set.univ Ω →
      0 < ∏ k ∈ Finset.univ.erase j, |g k u| :=
    fun j u hu ↦ Finset.prod_pos fun k _ ↦ habs_pos k u hu
  have hprod_le : ∀ {a b : κ → ℝ}, (∀ j, 0 ≤ a j) → (∀ j, a j ≤ b j) →
      ∏ j : κ, a j ≤ ∏ j : κ, b j := by
    intro a b ha hab
    have : ∀ t : Finset κ, ∏ j ∈ t, a j ≤ ∏ j ∈ t, b j := by
      intro t; induction t using Finset.induction with
      | empty => simp
      | @insert k t hk ih =>
        rw [Finset.prod_insert hk, Finset.prod_insert hk]
        exact mul_le_mul (hab k) ih (Finset.prod_nonneg fun j _ ↦ ha j)
          ((ha k).trans (hab k))
    exact this Finset.univ
  intro x hx
  have hfx_eq : ∀ j, f x = S * (∏ k ∈ Finset.univ.erase j, |g k x|) * |g j x| := fun j ↦ by
    conv_lhs => rw [← coordSplice_self (G j) x]
    exact hsplice_eq j x x hx hx
  rcases hS_pm with hS | hS
  · refine ⟨fun hmin j y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
    · change f (coordSplice (G j) c x) ≤ f (coordSplice (G j) c y)
      rw [hsplice_eq j c x hc hx, hsplice_eq j c y hc hy, hS, one_mul]
      have hxy := hmin (coordSplice_mem_pi hx hy (S := G j))
      change f x ≤ f (coordSplice (G j) x y) at hxy
      rw [hfx_eq j, hsplice_eq j x y hx hy, hS, one_mul] at hxy
      have hle : |g j x| ≤ |g j y| := le_of_mul_le_mul_left hxy (hrest_pos j x hx)
      exact mul_le_mul_of_nonneg_left hle (hrest_pos j c hc).le
    · change f x ≤ f y; rw [hf_eq x hx, hf_eq y hy, hS, one_mul, one_mul]
      refine hprod_le (fun j ↦ abs_nonneg _) fun j ↦ ?_
      have hmj := hmin j hy
      change f (coordSplice (G j) c x) ≤ f (coordSplice (G j) c y) at hmj
      rw [hsplice_eq j c x hc hx, hsplice_eq j c y hc hy, hS, one_mul] at hmj
      exact le_of_mul_le_mul_left hmj (hrest_pos j c hc)
  · refine ⟨fun hmin j y hy ↦ ?_, fun hmin y hy ↦ ?_⟩
    · change f (coordSplice (G j) c x) ≤ f (coordSplice (G j) c y)
      rw [hsplice_eq j c x hc hx, hsplice_eq j c y hc hy, hS]
      have hxy := hmin (coordSplice_mem_pi hx hy (S := G j))
      change f x ≤ f (coordSplice (G j) x y) at hxy
      rw [hfx_eq j, hsplice_eq j x y hx hy, hS] at hxy
      have hge : |g j y| ≤ |g j x| :=
        le_of_mul_le_mul_left (by linarith : (∏ k ∈ Finset.univ.erase j, |g k x|) * |g j y| ≤
          (∏ k ∈ Finset.univ.erase j, |g k x|) * |g j x|) (hrest_pos j x hx)
      have hmul := mul_le_mul_of_nonneg_left hge (hrest_pos j c hc).le
      linarith
    · change f x ≤ f y; rw [hf_eq x hx, hf_eq y hy, hS]
      have hple : ∏ j : κ, |g j y| ≤ ∏ j : κ, |g j x| := by
        refine hprod_le (fun j ↦ abs_nonneg _) fun j ↦ ?_
        have hmj := hmin j hy
        change f (coordSplice (G j) c x) ≤ f (coordSplice (G j) c y) at hmj
        rw [hsplice_eq j c x hc hx, hsplice_eq j c y hc hy, hS] at hmj
        exact le_of_mul_le_mul_left (by linarith : (∏ k ∈ Finset.univ.erase j, |g k c|) * |g j y| ≤
          (∏ k ∈ Finset.univ.erase j, |g k c|) * |g j x|) (hrest_pos j c hc)
      linarith

theorem isMinOn_comp_of_monotoneOn {α β γ : Type*} [Preorder β] [Preorder γ]
    {Ω : Set α} {g : α → β} {H : β → γ} {x : α} (hH : MonotoneOn H (g '' Ω)) (hx : x ∈ Ω)
    (hmin : IsMinOn g Ω x) : IsMinOn (H ∘ g) Ω x :=
  fun y hy ↦ hH ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ (hmin hy)

theorem isMinOn_coordSplice_comp_of_monotoneOn {ι : Type*} {α : ι → Type*} {β γ : Type*}
    [Preorder β] [Preorder γ] {Ω : ∀ i, Set (α i)} {S : Set ι} {c x : ∀ i, α i}
    {g : (∀ i, α i) → β} {H : β → γ} (hc : c ∈ Set.pi Set.univ Ω) (hx : x ∈ Set.pi Set.univ Ω)
    (hH : MonotoneOn H (g '' Set.pi Set.univ Ω))
    (hmin : IsMinOn (fun y ↦ g (coordSplice S c y)) (Set.pi Set.univ Ω) x) :
    IsMinOn (fun y ↦ (H ∘ g) (coordSplice S c y)) (Set.pi Set.univ Ω) x :=
  fun _ hy ↦ hH ⟨_, coordSplice_mem_pi hc hx, rfl⟩ ⟨_, coordSplice_mem_pi hc hy, rfl⟩ (hmin hy)

theorem isMinOn_coordSplice_singleton_pi_iff {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {β : Type*} [Preorder β] {Ω : ∀ i, Set (α i)} {c x : ∀ i, α i} {i : ι}
    {f : (∀ j, α j) → β} (hc : c ∈ Set.pi Set.univ Ω) :
    IsMinOn (fun y ↦ f (coordSplice {i} c y)) (Set.pi Set.univ Ω) x ↔
      IsMinOn (fun a ↦ f (Function.update c i a)) (Ω i) (x i) := by
  have hEq : ∀ y : ∀ j, α j, coordSplice ({i} : Set ι) c y = Function.update c i (y i) := by
    intro y; ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  simp only [isMinOn_iff, hEq]
  refine ⟨fun h a ha ↦ ?_, fun h y hy ↦ h (y i) (hy i (Set.mem_univ i))⟩
  have hmem : Function.update c i a ∈ Set.pi Set.univ Ω := by
    intro j _; by_cases hji : j = i
    · subst hji; simpa using ha
    · simpa [hji] using hc j (Set.mem_univ j)
  simpa using h (Function.update c i a) hmem

theorem isArgminSeparableOn_pi_comp_iff_of_strictMonoOn {ι κ : Type*} {α : ι → Type*}
    {β γ : Type*} [LinearOrder β] [Preorder γ] {Ω : ∀ i, Set (α i)} {G : κ → Set ι}
    {c : ∀ i, α i} {g : (∀ i, α i) → β} {H : β → γ} (hc : c ∈ Set.pi Set.univ Ω)
    (hH : StrictMonoOn H (g '' Set.pi Set.univ Ω)) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) G c (H ∘ g) ↔
      IsArgminSeparableOn (Set.pi Set.univ Ω) G c g := by
  have hle_iff : ∀ u ∈ Set.pi Set.univ Ω, ∀ v ∈ Set.pi Set.univ Ω, H (g u) ≤ H (g v) ↔ g u ≤ g v :=
    fun u hu v hv ↦ hH.le_iff_le ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
  simp only [isArgminSeparableOn_iff, isMinOn_iff, Function.comp_apply]
  refine forall₂_congr fun x hx ↦ iff_congr ?_ ?_
  · exact forall₂_congr fun y hy ↦ hle_iff x hx y hy
  · exact forall_congr' fun j ↦ forall₂_congr fun y hy ↦
      hle_iff _ (coordSplice_mem_pi hc hx) _ (coordSplice_mem_pi hc hy)

/-- Composite separability of `f` on `Ω`: `f = H ∘ g` on `Ω` with `g` argmin-separable and `H`
strictly monotone on `g '' Ω`. -/
def IsCompositelySeparableOn {ι κ : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    (Ω : Set (∀ i, α i)) (G : κ → Set ι) (c : ∀ i, α i) (f : (∀ i, α i) → β) : Prop :=
  ∃ (g : (∀ i, α i) → β) (H : β → β),
    IsArgminSeparableOn Ω G c g ∧ StrictMonoOn H (g '' Ω) ∧ ∀ x ∈ Ω, f x = H (g x)

theorem isCompositelySeparableOn_iff {ι κ : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    {Ω : Set (∀ i, α i)} {G : κ → Set ι} {c : ∀ i, α i} {f : (∀ i, α i) → β} :
    IsCompositelySeparableOn Ω G c f ↔ ∃ (g : (∀ i, α i) → β) (H : β → β),
      IsArgminSeparableOn Ω G c g ∧ StrictMonoOn H (g '' Ω) ∧ ∀ x ∈ Ω, f x = H (g x) := Iff.rfl

theorem IsCompositelySeparableOn.isArgminSeparableOn {ι κ : Type*} {α : ι → Type*} {β : Type*}
    [LinearOrder β] {Ω : ∀ i, Set (α i)} {G : κ → Set ι} {c : ∀ i, α i} {f : (∀ i, α i) → β}
    (hf : IsCompositelySeparableOn (Set.pi Set.univ Ω) G c f) (hc : c ∈ Set.pi Set.univ Ω) :
    IsArgminSeparableOn (Set.pi Set.univ Ω) G c f := by
  rcases hf with ⟨g, H, hg, hH, hfg⟩
  have hcomp : IsArgminSeparableOn (Set.pi Set.univ Ω) G c (H ∘ g) :=
    (isArgminSeparableOn_pi_comp_iff_of_strictMonoOn hc hH).mpr hg
  intro x hx
  have h1 : IsMinOn f (Set.pi Set.univ Ω) x ↔ IsMinOn (H ∘ g) (Set.pi Set.univ Ω) x := by
    simp only [isMinOn_iff, Function.comp_apply]
    exact forall₂_congr fun y hy ↦ by rw [hfg x hx, hfg y hy]
  have h2 : (∀ j, IsMinOn (fun y ↦ f (coordSplice (G j) c y)) (Set.pi Set.univ Ω) x) ↔
      ∀ j, IsMinOn (fun y ↦ (H ∘ g) (coordSplice (G j) c y)) (Set.pi Set.univ Ω) x := by
    refine forall_congr' fun j ↦ ?_; simp only [isMinOn_iff, Function.comp_apply]
    exact forall₂_congr fun y hy ↦ by
      rw [hfg _ (coordSplice_mem_pi hc hx), hfg _ (coordSplice_mem_pi hc hy)]
  rw [h1, h2]; exact hcomp hx

/-- Coordinatewise minimum-points-shift invariance along coordinate `i` on `Ω`. -/
def HasCoordMinShiftInvarianceOn {ι : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    (Ω : Set (∀ i, α i)) (i : ι) (f : (∀ i, α i) → β) : Prop :=
  ∀ ⦃c₁ c₂ x : ∀ i, α i⦄, c₁ ∈ Ω → c₂ ∈ Ω → x ∈ Ω →
    (IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) Ω x ↔
      IsMinOn (fun y ↦ f (coordSplice {i} c₂ y)) Ω x)

theorem hasCoordMinShiftInvarianceOn_iff {ι : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    {Ω : Set (∀ i, α i)} {i : ι} {f : (∀ i, α i) → β} :
    HasCoordMinShiftInvarianceOn Ω i f ↔
      ∀ ⦃c₁ c₂ x : ∀ i, α i⦄, c₁ ∈ Ω → c₂ ∈ Ω → x ∈ Ω →
        (IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) Ω x ↔
          IsMinOn (fun y ↦ f (coordSplice {i} c₂ y)) Ω x) := Iff.rfl

theorem hasCoordMinShiftInvarianceOn_iff_imp {ι : Type*} {α : ι → Type*} {β : Type*} [Preorder β]
    {Ω : Set (∀ i, α i)} {i : ι} {f : (∀ i, α i) → β} :
    HasCoordMinShiftInvarianceOn Ω i f ↔
      ∀ ⦃c₁ c₂ x : ∀ i, α i⦄, c₁ ∈ Ω → c₂ ∈ Ω → x ∈ Ω →
        IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) Ω x →
          IsMinOn (fun y ↦ f (coordSplice {i} c₂ y)) Ω x :=
  ⟨fun h _ _ _ hc₁ hc₂ hx hmin ↦ (h hc₁ hc₂ hx).mp hmin,
   fun h _ _ _ hc₁ hc₂ hx ↦ ⟨h hc₁ hc₂ hx, h hc₂ hc₁ hx⟩⟩

theorem not_hasCoordMinShiftInvarianceOn_of_lt_update {ι : Type*} [DecidableEq ι]
    {α : ι → Type*} {β : Type*} [Preorder β] {Ω : ∀ i, Set (α i)} {f : (∀ i, α i) → β} {i : ι}
    {c₁ c₂ x : ∀ i, α i} {a : α i} (hc₁ : c₁ ∈ Set.pi Set.univ Ω) (hc₂ : c₂ ∈ Set.pi Set.univ Ω)
    (hx : x ∈ Set.pi Set.univ Ω) (ha : a ∈ Ω i)
    (hmin : IsMinOn (fun y ↦ f (coordSplice {i} c₁ y)) (Set.pi Set.univ Ω) x)
    (hlt : f (Function.update c₂ i a) < f (Function.update c₂ i (x i))) :
    ¬ HasCoordMinShiftInvarianceOn (Set.pi Set.univ Ω) i f := by
  intro hinv
  have hmin₂ := (hinv hc₁ hc₂ hx).mp hmin
  rw [isMinOn_coordSplice_singleton_pi_iff hc₂] at hmin₂
  exact hlt.not_ge (hmin₂ ha)

theorem not_isArgminSeparableOn_zero_absorption_fin_two :
    let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - 1) ^ 2 * (x 1 - 1) ^ 2
    c ∈ Ω ∧ True ∧ True ∧ True ∧ True ∧
      ¬ IsArgminSeparableOn Ω (fun i : Fin 2 ↦ ({i} : Set (Fin 2))) c f := by
  intro Ω c f
  have hc : c ∈ Ω := fun _ _ ↦ by norm_num [c]
  refine ⟨hc, trivial, trivial, trivial, trivial, fun hsep ↦ ?_⟩
  have h0 : (0 : Fin 2 → ℝ) ∈ Ω := fun _ _ ↦ by norm_num
  have hslice : ∀ i : Fin 2, IsMinOn (fun y ↦ f (coordSplice {i} c y)) Ω 0 := by
    intro i; rw [isMinOn_coordSplice_singleton_pi_iff hc]; intro a _
    fin_cases i <;> simp [f, c]
  have hmin0 : IsMinOn f Ω 0 := (hsep h0).mpr hslice
  have hle : f 0 ≤ f c := hmin0 hc
  simp [f, c] at hle; norm_num at hle

theorem not_isArgminSeparableOn_sign_changing_fin_two :
    let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)
    let c : Fin 2 → ℝ := fun _ ↦ 1
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    c ∈ Ω ∧ True ∧ True ∧
      IsMultiplicativelySeparableOn Ω Finset.univ (fun i : Fin 2 ↦ ({i} : Set (Fin 2))) f ∧
      True ∧ True ∧
      ¬ IsArgminSeparableOn Ω (fun i : Fin 2 ↦ ({i} : Set (Fin 2))) c f ∧ True := by
  intro Ω c f
  have hc : c ∈ Ω := fun _ _ ↦ by norm_num [c]
  have hmul : IsMultiplicativelySeparableOn Ω Finset.univ
      (fun i : Fin 2 ↦ ({i} : Set (Fin 2))) f :=
    ⟨fun _ _ _ _ hij ↦ Set.disjoint_singleton.mpr hij, fun j x ↦ x j,
      fun j _ ↦ dependsOnlyOn_eval (Set.mem_singleton j),
      fun x _ ↦ by simp [f, Fin.prod_univ_two]⟩
  refine ⟨hc, trivial, trivial, hmul, trivial, trivial, fun hsep ↦ ?_, trivial⟩
  let x : Fin 2 → ℝ := fun _ ↦ -1
  have hx : x ∈ Ω := fun _ _ ↦ by norm_num [x]
  have hslice : ∀ i : Fin 2, IsMinOn (fun y ↦ f (coordSplice {i} c y)) Ω x := by
    intro i; rw [isMinOn_coordSplice_singleton_pi_iff hc]; intro a ha
    fin_cases i <;> simp [f, c, x] <;> linarith [ha.1]
  have hminx : IsMinOn f Ω x := (hsep hx).mpr hslice
  have hw : (![1, -1] : Fin 2 → ℝ) ∈ Ω := fun i _ ↦ by fin_cases i <;> norm_num
  have hle : f x ≤ f ![1, -1] := hminx hw
  simp [f, x] at hle; norm_num at hle

theorem not_isArgminSeparableOn_comp_monotone_max_fin_two :
    let Ω : Set (Fin 2 → ℝ) := Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1)
    let c : Fin 2 → ℝ := fun _ ↦ -1
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1
    let H : ℝ → ℝ := fun t ↦ max t 0
    Monotone H ∧ True ∧ True ∧ c ∈ Ω ∧ True ∧ True ∧ True ∧
      ¬ IsArgminSeparableOn Ω (fun i : Fin 2 ↦ ({i} : Set (Fin 2))) c (H ∘ g) := by
  intro Ω c g H
  have hc : c ∈ Ω := fun _ _ ↦ by norm_num [c]
  refine ⟨fun _ _ hab ↦ max_le_max_right 0 hab, trivial, trivial, hc, trivial, trivial, trivial,
    fun hsep ↦ ?_⟩
  let x : Fin 2 → ℝ := fun _ ↦ 1
  have hx : x ∈ Ω := fun _ _ ↦ by norm_num [x]
  have hslice : ∀ i : Fin 2, IsMinOn (fun y ↦ (H ∘ g) (coordSplice {i} c y)) Ω x := by
    intro i; rw [isMinOn_coordSplice_singleton_pi_iff hc]; intro a _
    fin_cases i <;> simp [H, g, c, x]
  have hminx : IsMinOn (H ∘ g) Ω x := (hsep hx).mpr hslice
  have hle : (H ∘ g) x ≤ (H ∘ g) c := hminx hc
  simp [H, g, c, x] at hle; norm_num at hle

theorem pos_and_log_eq_sum_of_pos_prod {α κ : Type*} {Ω : Set α} {s : Finset κ}
    {g : κ → α → ℝ} {f : α → ℝ} (hpos : ∀ j ∈ s, ∀ x ∈ Ω, 0 < g j x)
    (hf : ∀ x ∈ Ω, f x = ∏ j ∈ s, g j x) :
    (∀ x ∈ Ω, 0 < f x) ∧ (∀ x ∈ Ω, Real.log (f x) = ∑ j ∈ s, Real.log (g j x)) :=
  ⟨fun x hx ↦ hf x hx ▸ Finset.prod_pos fun j hj ↦ hpos j hj x hx,
   fun x hx ↦ by
     rw [hf x hx, Real.log_prod fun j hj ↦ (hpos j hj x hx).ne']⟩

end SeparabilityCompat

end Optimization

namespace Papers.arxiv_2403_01192

open Optimization

/-! ### 1. Decision Space and Rectangular Box Domain -/

section BoxDomain

variable {n : ℕ}

/-- Rectangular box decision domain `∏ i : Fin n, [lb i, ub i]` in `Fin n → ℝ`. -/
def boxDomain (lb ub : Fin n → ℝ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (lb i) (ub i)

theorem boxDomain_def (lb ub : Fin n → ℝ) :
    boxDomain lb ub = Set.pi Set.univ fun i ↦ Set.Icc (lb i) (ub i) := by rfl

@[simp, grind =] theorem mem_boxDomain_iff {lb ub x : Fin n → ℝ} :
    x ∈ boxDomain lb ub ↔ ∀ i, lb i ≤ x i ∧ x i ≤ ub i := by
  simp only [boxDomain_def, Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]

/-- `boxDomain lb ub` is nonempty whenever `lb i ≤ ub i` for every coordinate `i`. -/
theorem boxDomain_nonempty {lb ub : Fin n → ℝ} (hlu : ∀ i, lb i ≤ ub i) :
    (boxDomain lb ub).Nonempty := ⟨lb, mem_boxDomain_iff.mpr fun i ↦ ⟨le_rfl, hlu i⟩⟩

/-- Canonical midpoint context vector `i ↦ (lb i + ub i) / 2` of `boxDomain lb ub`. -/
noncomputable def midpointContext (lb ub : Fin n → ℝ) : Fin n → ℝ := fun i ↦ (lb i + ub i) / 2

theorem midpointContext_def (lb ub : Fin n → ℝ) :
    midpointContext lb ub = fun i ↦ (lb i + ub i) / 2 := by rfl

@[simp, grind =] theorem midpointContext_apply (lb ub : Fin n → ℝ) (i : Fin n) :
    midpointContext lb ub i = (lb i + ub i) / 2 := by rfl

/-- `midpointContext lb ub` belongs to `boxDomain lb ub` whenever `lb i ≤ ub i` for all `i`. -/
theorem midpointContext_mem_boxDomain {lb ub : Fin n → ℝ} (hlu : ∀ i, lb i ≤ ub i) :
    midpointContext lb ub ∈ boxDomain lb ub := by
  rw [mem_boxDomain_iff]; intro i; have hi := hlu i
  constructor <;> simp only [midpointContext_apply] <;> linarith

/-- `boxDomain lb ub` is closed under `coordSplice` for every coordinate subset `S`. -/
theorem coordSplice_mem_boxDomain {lb ub x y : Fin n → ℝ} (S : Set (Fin n))
    (hx : x ∈ boxDomain lb ub) (hy : y ∈ boxDomain lb ub) :
    coordSplice S x y ∈ boxDomain lb ub := by
  rw [boxDomain_def] at hx hy ⊢
  exact coordSplice_mem_pi hx hy

/-- `boxDomain lb ub` is closed under `coordReplace` whenever `v ∈ Set.Icc (lb i) (ub i)`. -/
theorem coordReplace_mem_boxDomain {lb ub x : Fin n → ℝ} (hx : x ∈ boxDomain lb ub)
    (i : Fin n) {v : ℝ} (hv : v ∈ Set.Icc (lb i) (ub i)) :
    coordReplace x i v ∈ boxDomain lb ub := by
  rw [mem_boxDomain_iff] at hx ⊢; intro j; by_cases hji : j = i
  · subst hji; simpa using hv
  · simpa [coordReplace_ne x v hji] using hx j

private lemma pair_const (a : ℝ) : (![a, a] : Fin 2 → ℝ) = fun _ ↦ a := by
  ext i; fin_cases i <;> rfl

end BoxDomain

/-! ### 2. Basic Definitions and Hierarchical Examples (Section II.A) -/

section GroupPartitionsAndSeparability

variable {n k : ℕ}

/-- A family `G : Fin k → Set (Fin n)` is a group partition of `Fin n` if every group is
nonempty, distinct groups are disjoint, and their union covers `Fin n`. -/
def IsGroupPartition (G : Fin k → Set (Fin n)) : Prop :=
  (∀ j, (G j).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (G i) (G j)) ∧ (⋃ j, G j) = Set.univ

theorem isGroupPartition_def (G : Fin k → Set (Fin n)) :
    IsGroupPartition G = ((∀ j, (G j).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (G i) (G j)) ∧
      (⋃ j, G j) = Set.univ) := by rfl

@[simp, grind =] theorem isGroupPartition_iff {G : Fin k → Set (Fin n)} :
    IsGroupPartition G ↔ (∀ j, (G j).Nonempty) ∧ Pairwise (fun i j ↦ Disjoint (G i) (G j)) ∧
      (⋃ j, G j) = Set.univ := Iff.rfl

/-- Pairwise disjointness of `G` across `Set.univ` extracted from `IsGroupPartition G`. -/
theorem IsGroupPartition.pairwiseDisjoint_univ {G : Fin k → Set (Fin n)}
    (hG : IsGroupPartition G) : (Set.univ : Set (Fin k)).PairwiseDisjoint G :=
  fun _ _ _ _ hij ↦ hG.2.1 hij

/-- The number of groups `k` in any group partition of `Fin n` satisfies `k ≤ n`. -/
theorem IsGroupPartition.le_dim {G : Fin k → Set (Fin n)} (hG : IsGroupPartition G) : k ≤ n := by
  classical
  let pick : Fin k → Fin n := fun j ↦ (hG.1 j).some
  have hmem : ∀ j, pick j ∈ G j := fun j ↦ (hG.1 j).some_mem
  have hinj : Function.Injective pick := fun i j hij ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hG.2.1 hne) (hmem i) (hij ▸ hmem j)
  simpa using Fintype.card_le_of_injective pick hinj

/-- Every group partition of `Fin n` into `k` groups satisfies either `k = n` or `k < n`. -/
theorem IsGroupPartition.eq_or_lt_dim {G : Fin k → Set (Fin n)} (hG : IsGroupPartition G) :
    k = n ∨ k < n := eq_or_lt_of_le hG.le_dim

/-- When `k = n`, every block of a group partition `G : Fin k → Set (Fin n)` is a singleton. -/
theorem IsGroupPartition.exists_eq_singleton_of_eq {G : Fin k → Set (Fin n)}
    (hG : IsGroupPartition G) (hkn : k = n) (j : Fin k) : ∃ i : Fin n, G j = {i} := by
  subst hkn; classical
  let pick : Fin k → Fin k := fun r ↦ (hG.1 r).some
  have hmem : ∀ r, pick r ∈ G r := fun r ↦ (hG.1 r).some_mem
  have hinj : Function.Injective pick := fun r₁ r₂ hr ↦ by
    by_contra hne; exact Set.disjoint_left.mp (hG.2.1 hne) (hmem r₁) (hr ▸ hmem r₂)
  refine ⟨pick j, Set.Subset.antisymm (fun x hx ↦ ?_) (Set.singleton_subset_iff.mpr (hmem j))⟩
  obtain ⟨r, rfl⟩ := Finite.surjective_of_injective hinj x
  have hrj : r = j := by by_contra hne; exact Set.disjoint_left.mp (hG.2.1 hne) (hmem r) hx
  simp [hrj]

/-- Full singleton variable partition `i ↦ {i}` of `Fin n`. -/
def singletonPartition (n : ℕ) : Fin n → Set (Fin n) := fun i ↦ {i}

theorem singletonPartition_def (n : ℕ) :
    singletonPartition n = fun i : Fin n ↦ ({i} : Set (Fin n)) := by rfl

@[simp, grind =] theorem singletonPartition_apply (n : ℕ) (i : Fin n) :
    singletonPartition n i = {i} := by rfl

/-- `singletonPartition n` is a valid group partition of `Fin n`. -/
theorem isGroupPartition_singletonPartition (n : ℕ) : IsGroupPartition (singletonPartition n) :=
  ⟨fun j ↦ Set.singleton_nonempty j, fun _ _ hij ↦ Set.disjoint_singleton.mpr hij, by ext x; simp⟩

/-- Separability of `f` on `boxDomain lb ub` across variable groups `G : Fin k → Set (Fin n)`
relative to context vector `cv`, decoupling global minimizers into groupwise slice minimizers. -/
def IsLSGOSeparableOn (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop := IsArgminSeparableOn (boxDomain lb ub) G cv f

theorem isLSGOSeparableOn_def (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsLSGOSeparableOn lb ub G cv f = IsArgminSeparableOn (boxDomain lb ub) G cv f := by rfl

@[simp, grind =] theorem isLSGOSeparableOn_iff {lb ub : Fin n → ℝ} {G : Fin k → Set (Fin n)}
    {cv : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} :
    IsLSGOSeparableOn lb ub G cv f ↔ ∀ ⦃x : Fin n → ℝ⦄, x ∈ boxDomain lb ub →
      (IsMinOn f (boxDomain lb ub) x ↔
        ∀ j : Fin k, IsMinOn (fun y ↦ f (coordSplice (G j) cv y)) (boxDomain lb ub) x) := by
  rw [isLSGOSeparableOn_def, isArgminSeparableOn_iff]

/-- Full coordinate-wise separability (`G = singletonPartition n`) on `boxDomain lb ub`. -/
def IsFullySeparableOn (lb ub cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsLSGOSeparableOn lb ub (singletonPartition n) cv f

theorem isFullySeparableOn_def (lb ub cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsFullySeparableOn lb ub cv f = IsLSGOSeparableOn lb ub (singletonPartition n) cv f := by rfl

/-- `IsFullySeparableOn` coincides with `Optimization.IsCoordSeparableOn` on `boxDomain lb ub`. -/
theorem isFullySeparableOn_iff_isCoordSeparableOn {lb ub cv : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} :
    IsFullySeparableOn lb ub cv f ↔ IsCoordSeparableOn (boxDomain lb ub) cv f := by
  rw [isFullySeparableOn_def, isLSGOSeparableOn_def, singletonPartition_def,
    isCoordSeparableOn_iff_isArgminSeparableOn]

/-- Partial separability on `boxDomain lb ub` across a group partition `G : Fin k → Set (Fin n)`
with `2 ≤ k` and strictly fewer than `n` subcomponents (`k < n`). -/
def IsPartiallySeparableOn (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  2 ≤ k ∧ k < n ∧ IsGroupPartition G ∧ IsLSGOSeparableOn lb ub G cv f

theorem isPartiallySeparableOn_def (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsPartiallySeparableOn lb ub G cv f =
      (2 ≤ k ∧ k < n ∧ IsGroupPartition G ∧ IsLSGOSeparableOn lb ub G cv f) := by rfl

@[simp, grind =] theorem isPartiallySeparableOn_iff {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {cv : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} :
    IsPartiallySeparableOn lb ub G cv f ↔
      2 ≤ k ∧ k < n ∧ IsGroupPartition G ∧ IsLSGOSeparableOn lb ub G cv f := Iff.rfl

/-- Additive separability of `f` on `boxDomain lb ub` across a nontrivial group partition
`G : Fin k → Set (Fin n)` (`2 ≤ k`). -/
def IsLSGOAdditivelySeparableOn (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  2 ≤ k ∧ IsGroupPartition G ∧ ∃ f_sub : Fin k → (Fin n → ℝ) → ℝ,
    (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧ ∀ x ∈ boxDomain lb ub, f x = ∑ j : Fin k, f_sub j x

theorem isLSGOAdditivelySeparableOn_def (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    IsLSGOAdditivelySeparableOn lb ub G f = (2 ≤ k ∧ IsGroupPartition G ∧
      ∃ f_sub : Fin k → (Fin n → ℝ) → ℝ, (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
        ∀ x ∈ boxDomain lb ub, f x = ∑ j : Fin k, f_sub j x) := by rfl

@[simp, grind =] theorem isLSGOAdditivelySeparableOn_iff {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} :
    IsLSGOAdditivelySeparableOn lb ub G f ↔ 2 ≤ k ∧ IsGroupPartition G ∧
      ∃ f_sub : Fin k → (Fin n → ℝ) → ℝ, (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
        ∀ x ∈ boxDomain lb ub, f x = ∑ j : Fin k, f_sub j x := Iff.rfl

/-- Bridge from `IsLSGOAdditivelySeparableOn` to `Optimization.IsAdditivelySeparableOn`. -/
theorem IsLSGOAdditivelySeparableOn.isAdditivelySeparableOn {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} (hf : IsLSGOAdditivelySeparableOn lb ub G f) :
    IsAdditivelySeparableOn (boxDomain lb ub) Finset.univ G f := by
  rcases hf with ⟨_, hG, f_sub, hdep, hsum⟩; rw [isAdditivelySeparableOn_iff]
  exact ⟨by simpa using hG.pairwiseDisjoint_univ, f_sub, fun j _ ↦ hdep j, hsum⟩

/-- Full additive separability (`G = singletonPartition n`) on `boxDomain lb ub`. -/
def IsFullyAdditivelySeparableOn (lb ub : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsLSGOAdditivelySeparableOn lb ub (singletonPartition n) f

theorem isFullyAdditivelySeparableOn_def (lb ub : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsFullyAdditivelySeparableOn lb ub f =
      IsLSGOAdditivelySeparableOn lb ub (singletonPartition n) f := by rfl

/-- Every additively separable problem on `boxDomain lb ub` satisfies `IsLSGOSeparableOn` for
every context vector `cv ∈ boxDomain lb ub`. -/
theorem IsLSGOAdditivelySeparableOn.isLSGOSeparableOn {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} (hf : IsLSGOAdditivelySeparableOn lb ub G f)
    {cv : Fin n → ℝ} (hcv : cv ∈ boxDomain lb ub) : IsLSGOSeparableOn lb ub G cv f := by
  have hAdd := hf.isAdditivelySeparableOn
  rw [isLSGOSeparableOn_def, boxDomain_def]
  rw [boxDomain_def] at hAdd hcv
  exact hAdd.isArgminSeparableOn_fintype hcv

/-- Every fully additively separable problem on `boxDomain lb ub` is fully separable at every
context vector `cv ∈ boxDomain lb ub`. -/
theorem IsFullyAdditivelySeparableOn.isFullySeparableOn {lb ub : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsFullyAdditivelySeparableOn lb ub f) {cv : Fin n → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv f := hf.isLSGOSeparableOn hcv

end GroupPartitionsAndSeparability

section MultiplicativeSeparability

variable {n m : ℕ}

/-- Literal nonnegativity-or-negativity multiplicative factorization on `boxDomain lb ub`: each
factor `f_sub j` satisfies `0 ≤ f_sub j x` on the box or `f_sub j x < 0` on the box. -/
def IsLiteralMultSeparableOn (lb ub : Fin n → ℝ) (G : Fin m → Set (Fin n))
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsGroupPartition G ∧ ∃ f_sub : Fin m → (Fin n → ℝ) → ℝ, (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
    (∀ j, (∀ x ∈ boxDomain lb ub, 0 ≤ f_sub j x) ∨ (∀ x ∈ boxDomain lb ub, f_sub j x < 0)) ∧
    ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin m, f_sub j x

theorem isLiteralMultSeparableOn_def (lb ub : Fin n → ℝ) (G : Fin m → Set (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    IsLiteralMultSeparableOn lb ub G f = (IsGroupPartition G ∧ ∃ f_sub : Fin m → (Fin n → ℝ) → ℝ,
      (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
      (∀ j, (∀ x ∈ boxDomain lb ub, 0 ≤ f_sub j x) ∨ (∀ x ∈ boxDomain lb ub, f_sub j x < 0)) ∧
      ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin m, f_sub j x) := by rfl

@[simp, grind =] theorem isLiteralMultSeparableOn_iff {lb ub : Fin n → ℝ}
    {G : Fin m → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} :
    IsLiteralMultSeparableOn lb ub G f ↔ IsGroupPartition G ∧ ∃ f_sub : Fin m → (Fin n → ℝ) → ℝ,
      (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
      (∀ j, (∀ x ∈ boxDomain lb ub, 0 ≤ f_sub j x) ∨ (∀ x ∈ boxDomain lb ub, f_sub j x < 0)) ∧
      ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin m, f_sub j x := Iff.rfl

/-- Pointwise-sign multiplicative factorization (`∀ x ∈ boxDomain lb ub, 0 ≤ f_sub j x ∨
f_sub j x < 0`), which holds automatically for every real-valued factor by `le_or_gt`. -/
def IsPointwiseMultSeparableOn (lb ub : Fin n → ℝ) (G : Fin m → Set (Fin n))
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsGroupPartition G ∧ ∃ f_sub : Fin m → (Fin n → ℝ) → ℝ, (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
    (∀ j, ∀ x ∈ boxDomain lb ub, 0 ≤ f_sub j x ∨ f_sub j x < 0) ∧
    ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin m, f_sub j x

theorem isPointwiseMultSeparableOn_def (lb ub : Fin n → ℝ) (G : Fin m → Set (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    IsPointwiseMultSeparableOn lb ub G f = (IsGroupPartition G ∧ ∃ f_sub : Fin m → (Fin n → ℝ) → ℝ,
      (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
      (∀ j, ∀ x ∈ boxDomain lb ub, 0 ≤ f_sub j x ∨ f_sub j x < 0) ∧
      ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin m, f_sub j x) := by rfl

/-- Because `0 ≤ r ∨ r < 0` holds for every `r : ℝ`, `IsPointwiseMultSeparableOn` reduces to an
unconstrained product decomposition across `G`. -/
theorem isPointwiseMultSeparableOn_iff_prod {lb ub : Fin n → ℝ} {G : Fin m → Set (Fin n)}
    {f : (Fin n → ℝ) → ℝ} : IsPointwiseMultSeparableOn lb ub G f ↔
      IsGroupPartition G ∧ IsMultiplicativelySeparableOn (boxDomain lb ub) Finset.univ G f := by
  rw [isPointwiseMultSeparableOn_def, isMultiplicativelySeparableOn_iff]
  refine and_congr_right fun hG ↦ ⟨fun ⟨f_sub, hdep, _, hprod⟩ ↦
    ⟨by simpa using hG.pairwiseDisjoint_univ, f_sub, fun j _ ↦ hdep j, hprod⟩,
    fun ⟨_, f_sub, hdep, hprod⟩ ↦
      ⟨f_sub, fun j ↦ hdep j (Finset.mem_univ j), fun _ _ _ ↦ le_or_gt 0 _, hprod⟩⟩

/-- Strict-sign multiplicative separability on `boxDomain lb ub`: every factor `f_sub j` is
uniformly strictly positive or uniformly strictly negative on `boxDomain lb ub`. -/
def IsStrictSignMultSeparableOn (lb ub : Fin n → ℝ) (G : Fin m → Set (Fin n))
    (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsGroupPartition G ∧ ∃ f_sub : Fin m → (Fin n → ℝ) → ℝ, (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
    (∀ j, (∀ x ∈ boxDomain lb ub, 0 < f_sub j x) ∨ (∀ x ∈ boxDomain lb ub, f_sub j x < 0)) ∧
    ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin m, f_sub j x

theorem isStrictSignMultSeparableOn_def (lb ub : Fin n → ℝ) (G : Fin m → Set (Fin n))
    (f : (Fin n → ℝ) → ℝ) :
    IsStrictSignMultSeparableOn lb ub G f = (IsGroupPartition G ∧ ∃ f_sub : Fin m → (Fin n → ℝ) → ℝ,
      (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
      (∀ j, (∀ x ∈ boxDomain lb ub, 0 < f_sub j x) ∨ (∀ x ∈ boxDomain lb ub, f_sub j x < 0)) ∧
      ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin m, f_sub j x) := by rfl

@[simp, grind =] theorem isStrictSignMultSeparableOn_iff {lb ub : Fin n → ℝ}
    {G : Fin m → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} :
    IsStrictSignMultSeparableOn lb ub G f ↔ IsGroupPartition G ∧ ∃ f_sub : Fin m → (Fin n → ℝ) → ℝ,
      (∀ j, DependsOnlyOn (G j) (f_sub j)) ∧
      (∀ j, (∀ x ∈ boxDomain lb ub, 0 < f_sub j x) ∨ (∀ x ∈ boxDomain lb ub, f_sub j x < 0)) ∧
      ∀ x ∈ boxDomain lb ub, f x = ∏ j : Fin m, f_sub j x := Iff.rfl

/-- Full strict-sign multiplicative separability (`G = singletonPartition n`) on
`boxDomain lb ub`. -/
def IsFullyMultSeparableOn (lb ub : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsStrictSignMultSeparableOn lb ub (singletonPartition n) f

theorem isFullyMultSeparableOn_def (lb ub : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsFullyMultSeparableOn lb ub f =
      IsStrictSignMultSeparableOn lb ub (singletonPartition n) f := by rfl

/-- Every `IsStrictSignMultSeparableOn` function satisfies `IsLiteralMultSeparableOn`. -/
theorem IsStrictSignMultSeparableOn.isLiteralMultSeparableOn {lb ub : Fin n → ℝ}
    {G : Fin m → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} (hf : IsStrictSignMultSeparableOn lb ub G f) :
    IsLiteralMultSeparableOn lb ub G f := by
  rcases hf with ⟨hG, f_sub, hdep, hsign, hprod⟩
  exact ⟨hG, f_sub, hdep, fun j ↦ (hsign j).imp (fun hp x hx ↦ (hp x hx).le) id, hprod⟩

/-- Under `IsStrictSignMultSeparableOn`, `f` satisfies `IsLSGOSeparableOn` for every context
vector `cv ∈ boxDomain lb ub`. -/
theorem IsStrictSignMultSeparableOn.isLSGOSeparableOn {lb ub : Fin n → ℝ}
    {G : Fin m → Set (Fin n)} {f : (Fin n → ℝ) → ℝ} (hf : IsStrictSignMultSeparableOn lb ub G f)
    {cv : Fin n → ℝ} (hcv : cv ∈ boxDomain lb ub) : IsLSGOSeparableOn lb ub G cv f := by
  rcases hf with ⟨hG, f_sub, hdep, hsign, hprod⟩
  rw [isLSGOSeparableOn_def, boxDomain_def]
  rw [boxDomain_def] at hsign hprod hcv
  exact isArgminSeparableOn_prod_fintype_of_const_strict_sign
    hG.pairwiseDisjoint_univ hdep hsign hprod hcv

/-- Every `IsFullyMultSeparableOn` function is `IsFullySeparableOn` at every context vector
`cv ∈ boxDomain lb ub`. -/
theorem IsFullyMultSeparableOn.isFullySeparableOn {lb ub : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsFullyMultSeparableOn lb ub f) {cv : Fin n → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv f := hf.isLSGOSeparableOn hcv

/-- Zero-absorption counterexample: on `boxDomain ![0, 0] ![1, 1]`,
`f x = (x 0 - 1)^2 * (x 1 - 1)^2` satisfies `IsLiteralMultSeparableOn` across
`singletonPartition 2`, yet fails `IsLSGOSeparableOn` at `cv = ![1, 1]`. -/
theorem not_isLSGOSeparableOn_zero_absorption :
    let lb : Fin 2 → ℝ := ![0, 0]; let ub : Fin 2 → ℝ := ![1, 1]; let cv : Fin 2 → ℝ := ![1, 1]
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0 - 1) ^ 2 * (x 1 - 1) ^ 2
    cv ∈ boxDomain lb ub ∧ IsLiteralMultSeparableOn lb ub (singletonPartition 2) f ∧
      ¬ IsLSGOSeparableOn lb ub (singletonPartition 2) cv f := by
  intro lb ub cv f
  have hΩ : boxDomain lb ub = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1) := by
    dsimp only [lb, ub]; rw [boxDomain_def, pair_const 0, pair_const 1]
  have hcv_eq : cv = (fun _ : Fin 2 ↦ (1 : ℝ)) := pair_const 1
  obtain ⟨hcΩ, _, _, _, _, hnotSep⟩ := not_isArgminSeparableOn_zero_absorption_fin_two
  refine ⟨by rw [hΩ, hcv_eq]; exact hcΩ, ⟨isGroupPartition_singletonPartition 2,
    fun j x ↦ (x j - 1) ^ 2, ?_, fun _ ↦ Or.inl fun _ _ ↦ sq_nonneg _,
    fun x _ ↦ by simp [f, Fin.prod_univ_two]⟩, ?_⟩
  · intro j; rw [dependsOnlyOn_iff]; intro x y hxy; dsimp only; rw [hxy j (by simp)]
  · rw [isLSGOSeparableOn_def, singletonPartition_def, hΩ, hcv_eq]; exact hnotSep

/-- Pointwise-sign counterexample: every `r : ℝ` satisfies `0 ≤ r ∨ r < 0`, so `f x = x 0 * x 1`
on `boxDomain ![-1, -1] ![1, 1]` satisfies `IsPointwiseMultSeparableOn`, yet fails
`IsLSGOSeparableOn` at `cv = ![1, 1]`. -/
theorem not_isLSGOSeparableOn_pointwise_sign_changing :
    let lb : Fin 2 → ℝ := ![-1, -1]; let ub : Fin 2 → ℝ := ![1, 1]; let cv : Fin 2 → ℝ := ![1, 1]
    let f : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 * x 1
    (∀ r : ℝ, 0 ≤ r ∨ r < 0) ∧ cv ∈ boxDomain lb ub ∧
      IsPointwiseMultSeparableOn lb ub (singletonPartition 2) f ∧
      ¬ IsLSGOSeparableOn lb ub (singletonPartition 2) cv f := by
  intro lb ub cv f
  have hΩ : boxDomain lb ub = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    dsimp only [lb, ub]; rw [boxDomain_def, pair_const (-1), pair_const 1]
  have hcv_eq : cv = (fun _ : Fin 2 ↦ (1 : ℝ)) := pair_const 1
  obtain ⟨hcΩ, _, _, hmul, _, _, hnotSep, _⟩ := not_isArgminSeparableOn_sign_changing_fin_two
  refine ⟨le_or_gt 0, by rw [hΩ, hcv_eq]; exact hcΩ, ?_, ?_⟩
  · rw [isPointwiseMultSeparableOn_iff_prod, hΩ, singletonPartition_def]
    exact ⟨isGroupPartition_singletonPartition 2, hmul⟩
  · rw [isLSGOSeparableOn_def, singletonPartition_def, hΩ, hcv_eq]; exact hnotSep

end MultiplicativeSeparability

/-- Hierarchical three-variable objective `f(x) = x₀ + (x₁² + 1)(x₂² + 1)` on `Fin 3 → ℝ`. -/
def example1Fun (x : Fin 3 → ℝ) : ℝ := x 0 + ((x 1) ^ 2 + 1) * ((x 2) ^ 2 + 1)

theorem example1Fun_def (x : Fin 3 → ℝ) :
    example1Fun x = x 0 + ((x 1) ^ 2 + 1) * ((x 2) ^ 2 + 1) := by rfl

@[simp, grind =] theorem example1Fun_apply (x : Fin 3 → ℝ) :
    example1Fun x = x 0 + ((x 1) ^ 2 + 1) * ((x 2) ^ 2 + 1) := by rfl

/-- Multiplicative `{1, 2}` subfunction `f₂(x) = (x₁² + 1)(x₂² + 1)` of `example1Fun`. -/
def example1Sub2 (x : Fin 3 → ℝ) : ℝ := ((x 1) ^ 2 + 1) * ((x 2) ^ 2 + 1)

theorem example1Sub2_def (x : Fin 3 → ℝ) :
    example1Sub2 x = ((x 1) ^ 2 + 1) * ((x 2) ^ 2 + 1) := by rfl

@[simp, grind =] theorem example1Sub2_apply (x : Fin 3 → ℝ) :
    example1Sub2 x = ((x 1) ^ 2 + 1) * ((x 2) ^ 2 + 1) := by rfl

/-- Coarse two-block additive partition `![{0}, {1, 2}]` of `Fin 3` for `example1Fun`. -/
def example1Stage1Groups : Fin 2 → Set (Fin 3) := ![{0}, {1, 2}]

/-- `example1Stage1Groups` is a valid group partition of `Fin 3`. -/
theorem isGroupPartition_example1Stage1Groups : IsGroupPartition example1Stage1Groups := by
  refine ⟨fun j ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · fin_cases j <;> [exact ⟨0, by simp [example1Stage1Groups]⟩;
      exact ⟨1, by simp [example1Stage1Groups]⟩]
  · fin_cases i <;> fin_cases j <;> simp_all [example1Stage1Groups]
  · ext x; fin_cases x <;> simp [example1Stage1Groups]

/-- Coarse additive decomposition of `example1Fun` into `{0}` and `{1, 2}`. -/
theorem isLSGOAdditivelySeparableOn_example1Fun (lb ub : Fin 3 → ℝ) :
    IsLSGOAdditivelySeparableOn lb ub example1Stage1Groups example1Fun := by
  refine ⟨by decide, isGroupPartition_example1Stage1Groups, ![fun x ↦ x 0, example1Sub2], ?_,
    fun _ _ ↦ by simp [Fin.sum_univ_two]⟩
  intro j; rw [dependsOnlyOn_iff]; intro x y hxy; fin_cases j
  · exact hxy 0 (by simp [example1Stage1Groups])
  · dsimp [example1Sub2]
    rw [hxy 1 (by simp [example1Stage1Groups]), hxy 2 (by simp [example1Stage1Groups])]

/-- On `Fin 2 → ℝ`, `(y₀² + 1)(y₁² + 1)` satisfies `IsStrictSignMultSeparableOn` across
`singletonPartition 2`. -/
theorem isStrictSignMultSeparableOn_example1Sub2_subspace (lb ub : Fin 2 → ℝ) :
    IsStrictSignMultSeparableOn lb ub (singletonPartition 2)
      (fun y : Fin 2 → ℝ ↦ ((y 0) ^ 2 + 1) * ((y 1) ^ 2 + 1)) := by
  refine ⟨isGroupPartition_singletonPartition 2, fun j y ↦ (y j) ^ 2 + 1, ?_,
    fun _ ↦ Or.inl fun _ _ ↦ by positivity, fun _ _ ↦ by simp [Fin.prod_univ_two]⟩
  intro j; rw [dependsOnlyOn_iff]; intro x y hxy; dsimp only; rw [hxy j (by simp)]

/-- On `Fin 3 → ℝ`, `example1Sub2` is multiplicatively and argmin-separable across `![{1}, {2}]`. -/
theorem isArgminSeparableOn_example1Sub2 {lb ub cv : Fin 3 → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsMultiplicativelySeparableOn (boxDomain lb ub) Finset.univ
      ![({1} : Set (Fin 3)), {2}] example1Sub2 ∧
    IsArgminSeparableOn (boxDomain lb ub) ![({1} : Set (Fin 3)), {2}] cv example1Sub2 := by
  let B : Fin 2 → Set (Fin 3) := ![{1}, {2}]
  let fk : Fin 2 → (Fin 3 → ℝ) → ℝ := ![fun x ↦ (x 1) ^ 2 + 1, fun x ↦ (x 2) ^ 2 + 1]
  have hdisj : (Set.univ : Set (Fin 2)).PairwiseDisjoint B := by
    intro i _ j _ hij; fin_cases i <;> fin_cases j <;> simp_all [B, Function.onFun]
  have hdep : ∀ j : Fin 2, DependsOnlyOn (B j) (fk j) := by
    intro j; rw [dependsOnlyOn_iff]; intro x y hxy; fin_cases j <;> dsimp [fk]
    · rw [hxy 1 (by simp [B])]
    · rw [hxy 2 (by simp [B])]
  have hprod : ∀ x ∈ boxDomain lb ub, example1Sub2 x = ∏ j : Fin 2, fk j x :=
    fun _ _ ↦ by simp [fk, Fin.prod_univ_two]
  refine ⟨isMultiplicativelySeparableOn_iff.mpr
    ⟨by simpa using hdisj, fk, fun j _ ↦ hdep j, hprod⟩, ?_⟩
  rw [boxDomain_def] at hprod hcv ⊢
  exact isArgminSeparableOn_prod_fintype_of_const_strict_sign hdisj hdep
    (fun j ↦ Or.inl fun _ _ ↦ by fin_cases j <;> dsimp [fk] <;> positivity) hprod hcv

/-- Two-step hierarchical decomposition implies `example1Fun` is `IsFullySeparableOn` on every
box `boxDomain lb ub`. -/
theorem isFullySeparableOn_example1Fun {lb ub cv : Fin 3 → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    IsFullySeparableOn lb ub cv example1Fun := by
  have hStage1 := (isLSGOAdditivelySeparableOn_example1Fun lb ub).isLSGOSeparableOn hcv
  have hStage2 := (isArgminSeparableOn_example1Sub2 hcv).2
  rw [isFullySeparableOn_def, isLSGOSeparableOn_iff]; intro x hx
  rw [isLSGOSeparableOn_iff] at hStage1; rw [isArgminSeparableOn_iff] at hStage2; rw [hStage1 hx]
  have hSubEq : IsMinOn (fun y ↦ example1Fun (coordSplice (example1Stage1Groups 1) cv y))
      (boxDomain lb ub) x ↔ IsMinOn example1Sub2 (boxDomain lb ub) x := by
    have hval : ∀ y : Fin 3 → ℝ,
        example1Fun (coordSplice (example1Stage1Groups 1) cv y) = cv 0 + example1Sub2 y := by
      intro y; change example1Fun (coordSplice ({1, 2} : Set (Fin 3)) cv y) = cv 0 + example1Sub2 y
      rw [example1Fun_apply, example1Sub2_apply,
        coordSplice_of_notMem cv y (by decide : (0 : Fin 3) ∉ ({1, 2} : Set (Fin 3))),
        coordSplice_of_mem cv y (by decide : (1 : Fin 3) ∈ ({1, 2} : Set (Fin 3))),
        coordSplice_of_mem cv y (by decide : (2 : Fin 3) ∈ ({1, 2} : Set (Fin 3)))]
    simp only [isMinOn_iff, hval, add_le_add_iff_left]
  have hSliceEq (i : Fin 3) (hi0 : (0 : Fin 3) ∉ ({i} : Set (Fin 3))) :
      IsMinOn (fun y ↦ example1Sub2 (coordSplice {i} cv y)) (boxDomain lb ub) x ↔
        IsMinOn (fun y ↦ example1Fun (coordSplice {i} cv y)) (boxDomain lb ub) x := by
    have hval : ∀ y : Fin 3 → ℝ,
        example1Fun (coordSplice {i} cv y) = cv 0 + example1Sub2 (coordSplice {i} cv y) := by
      intro y; rw [example1Fun_apply, coordSplice_of_notMem cv y hi0, example1Sub2_apply]
    simp only [isMinOn_iff, hval, add_le_add_iff_left]
  refine ⟨fun hMin i ↦ ?_, fun hMin j ↦ ?_⟩
  · fin_cases i
    · simpa [example1Stage1Groups] using hMin 0
    · exact (hSliceEq 1 (by decide)).mp (((hStage2 hx).mp (hSubEq.mp (hMin 1))) 0)
    · exact (hSliceEq 2 (by decide)).mp (((hStage2 hx).mp (hSubEq.mp (hMin 1))) 1)
  · fin_cases j
    · simpa [example1Stage1Groups] using hMin 0
    · refine hSubEq.mpr ((hStage2 hx).mpr fun r ↦ ?_); fin_cases r
      · exact (hSliceEq 1 (by decide)).mpr (hMin 1)
      · exact (hSliceEq 2 (by decide)).mpr (hMin 2)

section CompositeSeparability

variable {n k : ℕ}

/-- Literal composite separability on `boxDomain lb ub` with non-strict `MonotoneOn H`. -/
def IsLiteralCompositeSeparableOn (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ (g : (Fin n → ℝ) → ℝ) (H : ℝ → ℝ),
    IsLSGOSeparableOn lb ub G cv g ∧ MonotoneOn H (g '' boxDomain lb ub) ∧
    ∀ x ∈ boxDomain lb ub, f x = H (g x)

theorem isLiteralCompositeSeparableOn_def (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsLiteralCompositeSeparableOn lb ub G cv f = (∃ (g : (Fin n → ℝ) → ℝ) (H : ℝ → ℝ),
      IsLSGOSeparableOn lb ub G cv g ∧ MonotoneOn H (g '' boxDomain lb ub) ∧
      ∀ x ∈ boxDomain lb ub, f x = H (g x)) := by rfl

@[simp, grind =] theorem isLiteralCompositeSeparableOn_iff {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {cv : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} :
    IsLiteralCompositeSeparableOn lb ub G cv f ↔ ∃ (g : (Fin n → ℝ) → ℝ) (H : ℝ → ℝ),
      IsLSGOSeparableOn lb ub G cv g ∧ MonotoneOn H (g '' boxDomain lb ub) ∧
      ∀ x ∈ boxDomain lb ub, f x = H (g x) := Iff.rfl

/-- Strict composite separability on `boxDomain lb ub` (`StrictMonoOn H (g '' boxDomain lb ub)`). -/
def IsStrictCompositeSeparableOn (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  IsCompositelySeparableOn (boxDomain lb ub) G cv f

theorem isStrictCompositeSeparableOn_def (lb ub : Fin n → ℝ) (G : Fin k → Set (Fin n))
    (cv : Fin n → ℝ) (f : (Fin n → ℝ) → ℝ) :
    IsStrictCompositeSeparableOn lb ub G cv f =
      IsCompositelySeparableOn (boxDomain lb ub) G cv f := by rfl

@[simp, grind =] theorem isStrictCompositeSeparableOn_iff {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {cv : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ} :
    IsStrictCompositeSeparableOn lb ub G cv f ↔ ∃ (g : (Fin n → ℝ) → ℝ) (H : ℝ → ℝ),
      IsLSGOSeparableOn lb ub G cv g ∧ StrictMonoOn H (g '' boxDomain lb ub) ∧
      ∀ x ∈ boxDomain lb ub, f x = H (g x) := by
  rw [isStrictCompositeSeparableOn_def, isCompositelySeparableOn_iff]
  simp_rw [isLSGOSeparableOn_def]

/-- Every `IsStrictCompositeSeparableOn` function satisfies `IsLiteralCompositeSeparableOn`. -/
theorem IsStrictCompositeSeparableOn.isLiteralCompositeSeparableOn {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {cv : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsStrictCompositeSeparableOn lb ub G cv f) : IsLiteralCompositeSeparableOn lb ub G cv f :=
  let ⟨g, H, hg, hH, hfg⟩ := isStrictCompositeSeparableOn_iff.mp hf; ⟨g, H, hg, hH.monotoneOn, hfg⟩

/-- Forward global and slice minimizer preservation on `boxDomain lb ub` under `MonotoneOn H`. -/
theorem isMinOn_boxDomain_comp_of_monotoneOn {lb ub cv x : Fin n → ℝ} {S : Set (Fin n)}
    {g : (Fin n → ℝ) → ℝ} {H : ℝ → ℝ} (hH : MonotoneOn H (g '' boxDomain lb ub))
    (hcv : cv ∈ boxDomain lb ub) (hx : x ∈ boxDomain lb ub) :
    (IsMinOn g (boxDomain lb ub) x → IsMinOn (H ∘ g) (boxDomain lb ub) x) ∧
      (IsMinOn (fun y ↦ g (coordSplice S cv y)) (boxDomain lb ub) x →
        IsMinOn (fun y ↦ (H ∘ g) (coordSplice S cv y)) (boxDomain lb ub) x) := by
  refine ⟨isMinOn_comp_of_monotoneOn hH hx, ?_⟩
  rw [boxDomain_def] at hH hcv hx ⊢
  exact isMinOn_coordSplice_comp_of_monotoneOn hcv hx hH

/-- Exact composite separability equivalence under `StrictMonoOn H (g '' boxDomain lb ub)`. -/
theorem isLSGOSeparableOn_comp_iff_of_strictMonoOn {lb ub : Fin n → ℝ} {G : Fin k → Set (Fin n)}
    {cv : Fin n → ℝ} (hcv : cv ∈ boxDomain lb ub) {g : (Fin n → ℝ) → ℝ} {H : ℝ → ℝ}
    (hH : StrictMonoOn H (g '' boxDomain lb ub)) :
    IsLSGOSeparableOn lb ub G cv (H ∘ g) ↔ IsLSGOSeparableOn lb ub G cv g := by
  rw [isLSGOSeparableOn_def, isLSGOSeparableOn_def, boxDomain_def]
  rw [boxDomain_def] at hcv hH
  exact isArgminSeparableOn_pi_comp_iff_of_strictMonoOn hcv hH

/-- Every `IsStrictCompositeSeparableOn` function is `IsLSGOSeparableOn` when `cv` is in the box. -/
theorem IsStrictCompositeSeparableOn.isLSGOSeparableOn {lb ub : Fin n → ℝ}
    {G : Fin k → Set (Fin n)} {cv : Fin n → ℝ} (hcv : cv ∈ boxDomain lb ub)
    {f : (Fin n → ℝ) → ℝ} (hf : IsStrictCompositeSeparableOn lb ub G cv f) :
    IsLSGOSeparableOn lb ub G cv f := by
  rw [isLSGOSeparableOn_def, boxDomain_def]
  rw [isStrictCompositeSeparableOn_def, boxDomain_def] at hf
  rw [boxDomain_def] at hcv
  exact hf.isArgminSeparableOn hcv

/-- Plateau counterexample for non-strict `MonotoneOn H`: for `g x = x 0 + x 1` and
`H t = max t 0` on `[-1, 1]²`, `H ∘ g` satisfies `IsLiteralCompositeSeparableOn` yet fails
`IsFullySeparableOn` at `cv = ![-1, -1]`. -/
theorem not_isFullySeparableOn_comp_monotone_max :
    let lb : Fin 2 → ℝ := ![-1, -1]; let ub : Fin 2 → ℝ := ![1, 1]; let cv : Fin 2 → ℝ := ![-1, -1]
    let g : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + x 1; let H : ℝ → ℝ := fun t ↦ max t 0
    Monotone H ∧ IsFullyAdditivelySeparableOn lb ub g ∧
      (∀ u ∈ boxDomain lb ub, IsFullySeparableOn lb ub u g) ∧ cv ∈ boxDomain lb ub ∧
      IsLiteralCompositeSeparableOn lb ub (singletonPartition 2) cv (H ∘ g) ∧
      ¬ IsFullySeparableOn lb ub cv (H ∘ g) := by
  intro lb ub cv g H
  have hΩ : boxDomain lb ub = Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1) := by
    dsimp only [lb, ub]; rw [boxDomain_def, pair_const (-1), pair_const 1]
  have hcv_eq : cv = (fun _ : Fin 2 ↦ (-1 : ℝ)) := pair_const (-1)
  obtain ⟨hMono, _, _, hcΩ, _, _, _, hnotSep⟩ := not_isArgminSeparableOn_comp_monotone_max_fin_two
  have hgAdd : IsFullyAdditivelySeparableOn lb ub g :=
    ⟨by decide, isGroupPartition_singletonPartition 2, fun j x ↦ x j,
      fun j ↦ dependsOnlyOn_eval (by simp), fun x _ ↦ by simp [g, Fin.sum_univ_two]⟩
  have hcvMem : cv ∈ boxDomain lb ub := by rw [hΩ, hcv_eq]; exact hcΩ
  refine ⟨hMono, hgAdd, fun u hu ↦ hgAdd.isFullySeparableOn hu, hcvMem,
    ⟨g, H, hgAdd.isFullySeparableOn hcvMem, hMono.monotoneOn _, fun _ _ ↦ rfl⟩, ?_⟩
  rw [isFullySeparableOn_def, isLSGOSeparableOn_def, singletonPartition_def, hΩ, hcv_eq]
  exact hnotSep

/-- Composite two-variable objective `f(x) = √(x₀² + x₁²)` on `Fin 2 → ℝ`. -/
noncomputable def example2Fun (x : Fin 2 → ℝ) : ℝ := Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2)

theorem example2Fun_def (x : Fin 2 → ℝ) :
    example2Fun x = Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by rfl

@[simp, grind =] theorem example2Fun_apply (x : Fin 2 → ℝ) :
    example2Fun x = Real.sqrt ((x 0) ^ 2 + (x 1) ^ 2) := by rfl

private lemma strictMonoOn_sqrt_nonneg : StrictMonoOn Real.sqrt (Set.Ici (0 : ℝ)) :=
  fun _ ha _ _ hab ↦ Real.sqrt_lt_sqrt ha hab

/-- `Real.sqrt` is strictly monotone on `Set.Ici 0`, making `example2Fun` both
`IsStrictCompositeSeparableOn` and `IsFullySeparableOn` on every `boxDomain lb ub`. -/
theorem isFullySeparableOn_example2Fun {lb ub cv : Fin 2 → ℝ} (hcv : cv ∈ boxDomain lb ub) :
    StrictMonoOn Real.sqrt (Set.Ici (0 : ℝ)) ∧
      ((fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 + (x 1) ^ 2) '' boxDomain lb ub ⊆ Set.Ici 0) ∧
      IsStrictCompositeSeparableOn lb ub (singletonPartition 2) cv example2Fun ∧
      IsFullySeparableOn lb ub cv example2Fun := by
  let g : (Fin 2 → ℝ) → ℝ := fun x ↦ (x 0) ^ 2 + (x 1) ^ 2
  have hImg : g '' boxDomain lb ub ⊆ Set.Ici 0 := fun _ ⟨x, _, hx⟩ ↦
    hx ▸ add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))
  have hgAdd : IsFullyAdditivelySeparableOn lb ub g :=
    ⟨by decide, isGroupPartition_singletonPartition 2, fun j x ↦ (x j) ^ 2,
      fun j ↦ dependsOnlyOn_iff.mpr fun _ _ hxy ↦ by dsimp only; rw [hxy j (by simp)],
      fun _ _ ↦ by simp [g, Fin.sum_univ_two]⟩
  have hComp : IsStrictCompositeSeparableOn lb ub (singletonPartition 2) cv example2Fun :=
    isStrictCompositeSeparableOn_iff.mpr ⟨g, Real.sqrt, hgAdd.isFullySeparableOn hcv,
      strictMonoOn_sqrt_nonneg.mono hImg, fun _ _ ↦ rfl⟩
  exact ⟨strictMonoOn_sqrt_nonneg, hImg, hComp, hComp.isLSGOSeparableOn hcv⟩

/-- When `![0, 0] ∈ boxDomain lb ub`, `![0, 0]` uniquely minimizes `example2Fun` on the box and
minimizes the inner sum of squares. -/
theorem isMinOn_example2Fun_zero {lb ub : Fin 2 → ℝ} (h0 : ![0, 0] ∈ boxDomain lb ub) :
    example2Fun ![0, 0] = 0 ∧
      IsMinOn (fun x : Fin 2 → ℝ ↦ (x 0) ^ 2 + (x 1) ^ 2) (boxDomain lb ub) ![0, 0] ∧
      (∀ x, (x ∈ boxDomain lb ub ∧ IsMinOn example2Fun (boxDomain lb ub) x) ↔ x = ![0, 0]) := by
  have hVal0 : example2Fun ![0, 0] = 0 := by simp
  have hMin0 : IsMinOn example2Fun (boxDomain lb ub) ![0, 0] := fun x _ ↦ by
    change example2Fun ![0, 0] ≤ example2Fun x; simp
  refine ⟨hVal0, fun x _ ↦ by simpa using add_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1)),
    fun x ↦ ⟨fun ⟨_, hxMin⟩ ↦ ?_, fun hxEq ↦ hxEq ▸ ⟨h0, hMin0⟩⟩⟩
  by_contra hne
  have hpos : 0 < (x 0) ^ 2 + (x 1) ^ 2 := by
    by_contra hle; push Not at hle
    have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)])
    apply hne; ext i; fin_cases i <;> simp [hx0, hx1]
  exact (hVal0.symm ▸ Real.sqrt_pos.mpr hpos : example2Fun ![0, 0] < example2Fun x).not_ge
    (hxMin h0)

end CompositeSeparability

end Papers.arxiv_2403_01192
