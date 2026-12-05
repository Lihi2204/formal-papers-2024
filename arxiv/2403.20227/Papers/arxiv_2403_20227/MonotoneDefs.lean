module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Duy Khanh, Vu Vinh Huy Khoa, Juan
   Enrique Martínez-Legaz, Boris S. Mordukhovich, "Relationships between Global and Local
   Monotonicity of Operators", arXiv:2403.20227, https://arxiv.org/abs/2403.20227. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_20227/README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.BanachFitzpatrick
public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# Global and Local Monotonicity of Multifunctions

Foundational definitions, structural characterizations, Fréchet–Riesz dual-primal bridges, and
maximal-monotonicity equivalences under standard Lean axioms for `arXiv:2403.20227`:

1. **Properness and partial single-valued operators**: properness `IsProper` of `T : α → Set β` via
   `MonotoneOperator.effectiveDomain` and `MonotoneOperator.graph`, and the set-valued lift
   `partialOp D T : α → Set β` of a partial single-valued mapping `T : D → β` on `D : Set α`.
2. **Dual monotonicity on topological vector spaces**: relative monotonicity `IsMonotoneRel` on
   `W ⊆ X × StrongDual ℝ X`, global monotonicity `IsGlobalMonotone`, global maximal monotonicity
   `IsGlobalMaximalMonotone` (including Zorn extension and properness), local monotonicity
   `IsLocallyMonotoneAt` with open/product neighborhood characterizations and robustness, local
   maximal monotonicity of type (A) `IsLocallyMaximalMonotoneTypeA` and type (B)
   `IsLocallyMaximalMonotoneTypeB`, the general implication from type (A) to type (B) on arbitrary
   real topological vector spaces, and seminormed bridges to `MonotoneOperator.IsDualMonotone` and
   `MonotoneOperator.IsMaximalDualMonotone`.
3. **Hilbert-space primal monotonicity, local hypomonotonicity, and Pennanen's equivalence**:
   inner-product relative monotonicity `IsHilbertMonotoneRel`, local monotonicity
   `IsHilbertLocallyMonotoneAt`, local maximal monotonicity of type (A)
   `IsHilbertLocallyMaximalMonotoneTypeA` and type (B) `IsHilbertLocallyMaximalMonotoneAt`, local
   hypomonotonicity `IsLocallyHypomonotoneAt`, Fréchet–Riesz equivalences along
   `MonotoneOperator.toDualOp`, Pennanen's Hilbert-space equivalence between type (A) and type (B)
   local maximal monotonicity, and univariate real specializations.

## Main declarations

- **Properness & partial single-valued lift**: `IsProper`, `isProper_iff_graph_nonempty`,
  `partialOp`, `effectiveDomain_partialOp`, `isProper_partialOp_iff`,
  `isAtMostSingleValued_partialOp`.
- **Topological vector space dual monotonicity**: `IsMonotoneRel`, `IsGlobalMonotone`,
  `isGlobalMonotone_iff_isDualMonotone`, `IsGlobalMaximalMonotone`,
  `isGlobalMaximalMonotone_iff_forall_mem`, `IsGlobalMaximalMonotone.isProper`,
  `IsGlobalMonotone.exists_isGlobalMaximalMonotone_extension`,
  `isGlobalMaximalMonotone_iff_isMaximalDualMonotone`, `IsLocallyMonotoneAt`,
  `isLocallyMonotoneAt_iff_exists_open`, `isLocallyMonotoneAt_iff_exists_prod`,
  `IsMonotoneRel.isLocallyMonotoneAt_of_isOpen`,
  `IsMonotoneRel.isLocallyMonotoneAt_of_mem_interior`, `IsLocallyMaximalMonotoneTypeA`,
  `IsLocallyMaximalMonotoneTypeB`, `IsLocallyMaximalMonotoneTypeA.isLocallyMaximalMonotoneTypeB`.
- **Hilbert-space primal monotonicity, local hypomonotonicity & Pennanen equivalence**:
  `IsHilbertMonotoneRel`, `IsHilbertLocallyMonotoneAt`, `IsHilbertLocallyMaximalMonotoneTypeA`,
  `IsHilbertLocallyMaximalMonotoneAt`, `IsLocallyHypomonotoneAt`,
  `isHilbertLocallyMonotoneAt_iff_toDualOp`,
  `isHilbertLocallyMaximalMonotoneTypeA_iff_toDualOp`,
  `isHilbertLocallyMaximalMonotoneAt_iff_toDualOp`,
  `isHilbertLocallyMaximalMonotoneTypeA_iff`, `isSetMonotone_real_iff`,
  `isHilbertLocallyMonotoneAt_real_iff`, `isHilbertLocallyMaximalMonotoneAt_real_iff`.

## Source correspondence

Anchored to `draft-monotone.tex`:
- Section 1 (lines 120–125): `IsProper`, `isProper_def`, `isProper_iff`,
  `isProper_iff_graph_nonempty`, `partialOp`, `partialOp_def`, `mem_partialOp_iff`,
  `effectiveDomain_partialOp`, `isProper_partialOp_iff`, `isAtMostSingleValued_partialOp`.
- Section 2, global monotonicity (lines 126–136): `IsGlobalMonotone`,
  `IsGlobalMaximalMonotone`, `isGlobalMaximalMonotone_iff_forall_mem`,
  `IsGlobalMaximalMonotone.isProper`, `IsGlobalMonotone.exists_isGlobalMaximalMonotone_extension`,
  `isGlobalMonotone_iff_isDualMonotone`, `isGlobalMaximalMonotone_iff_isMaximalDualMonotone`.
- Section 2, local monotonicity (lines 139–144): `IsMonotoneRel`,
  `IsLocallyMonotoneAt`, `isLocallyMonotoneAt_iff_exists_open`,
  `isLocallyMonotoneAt_iff_exists_prod`, `IsGlobalMonotone.isLocallyMonotoneAt`,
  `IsMonotoneRel.isLocallyMonotoneAt_of_isOpen`,
  `IsMonotoneRel.isLocallyMonotoneAt_of_mem_interior`, `IsHilbertMonotoneRel`,
  `IsHilbertLocallyMonotoneAt`, `isSetMonotone_real_iff`, `isHilbertLocallyMonotoneAt_real_iff`.
- Section 2, local maximal monotonicity (lines 147–157): `IsLocallyMaximalMonotoneTypeA`,
  `IsLocallyMaximalMonotoneTypeB`, `IsLocallyMaximalMonotoneTypeA.isLocallyMaximalMonotoneTypeB`,
  `IsHilbertLocallyMaximalMonotoneTypeA`, `IsHilbertLocallyMaximalMonotoneAt`,
  `isHilbertLocallyMonotoneAt_iff_toDualOp`,
  `isHilbertLocallyMaximalMonotoneTypeA_iff_toDualOp`,
  `isHilbertLocallyMaximalMonotoneAt_iff_toDualOp`, `isHilbertLocallyMaximalMonotoneTypeA_iff`,
  `isHilbertLocallyMaximalMonotoneAt_real_iff`.
- Section 6, hypomonotonicity (lines 516–522): `IsLocallyHypomonotoneAt`,
  `MonotoneOperator.IsSetHypomonotone.isLocallyHypomonotoneAt`,
  `IsHilbertLocallyMonotoneAt.isLocallyHypomonotoneAt`.
-/

@[expose] public section

open ContinuousLinearMap Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2403_20227

/-! ### Properness and Partial Single-Valued Operators -/

section ProperAndPartialOp

variable {α β : Type*}

/-- A set-valued mapping $T : \alpha \to \mathcal{P}(\beta)$ is *proper* if its effective domain
$\mathrm{dom}(T) = \{x \mid T(x) \neq \varnothing\}$ is nonempty. -/
def IsProper (T : α → Set β) : Prop :=
  (MonotoneOperator.effectiveDomain T).Nonempty

theorem isProper_def (T : α → Set β) :
    IsProper T ↔ (MonotoneOperator.effectiveDomain T).Nonempty := Iff.rfl
@[grind =] theorem isProper_iff {T : α → Set β} :
    IsProper T ↔ (MonotoneOperator.effectiveDomain T).Nonempty := Iff.rfl

/-- A set-valued mapping $T : \alpha \to \mathcal{P}(\beta)$ is proper if and only if its graph
$\mathrm{gph}(T)$ is nonempty. -/
theorem isProper_iff_graph_nonempty {T : α → Set β} :
    IsProper T ↔ (MonotoneOperator.graph T).Nonempty := by
  rw [isProper_def]
  exact ⟨fun ⟨x, hx⟩ ↦ let ⟨y, hy⟩ := MonotoneOperator.mem_effectiveDomain_iff.mp hx
      ⟨(x, y), MonotoneOperator.mem_graph_iff.mpr hy⟩,
    fun ⟨⟨x, y⟩, hxy⟩ ↦ ⟨x, MonotoneOperator.mem_effectiveDomain_iff.mpr
      ⟨y, MonotoneOperator.mem_graph_iff.mp hxy⟩⟩⟩

/-- Set-valued lift of a partial single-valued operator $T : D \to \beta$ defined on a subset
$D \subseteq \alpha$, mapping $x \in D$ to $\{T(x)\}$ and $x \notin D$ to $\varnothing$. -/
def partialOp (D : Set α) (T : D → β) (x : α) : Set β := {y | ∃ hx : x ∈ D, T ⟨x, hx⟩ = y}
theorem partialOp_def (D : Set α) (T : D → β) (x : α) :
    partialOp D T x = {y | ∃ hx : x ∈ D, T ⟨x, hx⟩ = y} := rfl
@[simp, grind =] theorem mem_partialOp_iff {D : Set α} {T : D → β} {x : α} {y : β} :
    y ∈ partialOp D T x ↔ ∃ hx : x ∈ D, T ⟨x, hx⟩ = y := Iff.rfl

/-- For every $x \in D$, $T(x)$ belongs to `partialOp D T x`. -/
theorem mem_partialOp_of_mem {D : Set α} (T : D → β) {x : α} (hx : x ∈ D) :
    T ⟨x, hx⟩ ∈ partialOp D T x := ⟨hx, rfl⟩

/-- At any $x \in D$, `partialOp D T x` is the singleton `{T ⟨x, hx⟩}`. -/
theorem partialOp_of_mem {D : Set α} (T : D → β) {x : α} (hx : x ∈ D) :
    partialOp D T x = {T ⟨x, hx⟩} :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hy⟩ ↦ Set.mem_singleton_iff.mpr hy.symm, fun hy ↦ ⟨hx, hy.symm⟩⟩

/-- Outside $D$, `partialOp D T x` is empty. -/
theorem partialOp_of_notMem {D : Set α} (T : D → β) {x : α} (hx : x ∉ D) :
    partialOp D T x = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨h, _⟩ ↦ hx h

/-- The effective domain of `partialOp D T` is `D`. -/
@[simp] theorem effectiveDomain_partialOp (D : Set α) (T : D → β) :
    MonotoneOperator.effectiveDomain (partialOp D T) = D := by
  ext x; simp only [MonotoneOperator.mem_effectiveDomain_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨T ⟨x, hx⟩, hx, rfl⟩⟩

/-- `partialOp D T` is proper if and only if $D$ is nonempty. -/
@[simp] theorem isProper_partialOp_iff {D : Set α} {T : D → β} :
    IsProper (partialOp D T) ↔ D.Nonempty := by
  rw [isProper_iff, effectiveDomain_partialOp]

/-- Graph membership characterization for `partialOp`. -/
theorem mem_graph_partialOp_iff {D : Set α} {T : D → β} {p : α × β} :
    p ∈ MonotoneOperator.graph (partialOp D T) ↔ ∃ hx : p.1 ∈ D, T ⟨p.1, hx⟩ = p.2 := Iff.rfl

/-- Every partial single-valued lift `partialOp D T` is at most single-valued. -/
theorem isAtMostSingleValued_partialOp (D : Set α) (T : D → β) :
    MonotoneOperator.IsAtMostSingleValued (partialOp D T) := by
  rw [MonotoneOperator.isAtMostSingleValued_iff]; rintro _ _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl

end ProperAndPartialOp

/-! ### Dual Monotonicity on Real Topological Vector Spaces -/

section TVSDualMonotonicity

variable {X : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]

private lemma dual_pairing_sub_comm_tvs (x : X) (xStar : StrongDual ℝ X)
    (y : X) (yStar : StrongDual ℝ X) :
    (yStar - xStar) (y - x) = (xStar - yStar) (x - y) := by
  simp only [sub_apply, map_sub]; ring

/-- Monotonicity of $T : X \rightrightarrows X^*$ relative to a subset $W \subseteq X \times X^*$:
$\langle x^* - y^*, x - y \rangle \ge 0$ for all $(x, x^*), (y, y^*) \in \mathrm{gph}(T) \cap W$.
-/
def IsMonotoneRel (T : X → Set (StrongDual ℝ X)) (W : Set (X × StrongDual ℝ X)) : Prop :=
  ∀ ⦃x : X⦄ ⦃xStar : StrongDual ℝ X⦄, (x, xStar) ∈ MonotoneOperator.graph T ∩ W →
    ∀ ⦃y : X⦄ ⦃yStar : StrongDual ℝ X⦄, (y, yStar) ∈ MonotoneOperator.graph T ∩ W →
      0 ≤ (xStar - yStar) (x - y)
theorem isMonotoneRel_def (T : X → Set (StrongDual ℝ X)) (W : Set (X × StrongDual ℝ X)) :
    IsMonotoneRel T W ↔
      ∀ ⦃x : X⦄ ⦃xStar : StrongDual ℝ X⦄, (x, xStar) ∈ MonotoneOperator.graph T ∩ W →
        ∀ ⦃y : X⦄ ⦃yStar : StrongDual ℝ X⦄, (y, yStar) ∈ MonotoneOperator.graph T ∩ W →
          0 ≤ (xStar - yStar) (x - y) := Iff.rfl
@[simp, grind =] theorem isMonotoneRel_iff {T : X → Set (StrongDual ℝ X)}
    {W : Set (X × StrongDual ℝ X)} :
    IsMonotoneRel T W ↔
      ∀ ⦃x : X⦄ ⦃xStar : StrongDual ℝ X⦄, (x, xStar) ∈ MonotoneOperator.graph T ∩ W →
        ∀ ⦃y : X⦄ ⦃yStar : StrongDual ℝ X⦄, (y, yStar) ∈ MonotoneOperator.graph T ∩ W →
          0 ≤ (xStar - yStar) (x - y) := Iff.rfl

/-- Relative monotonicity is anti-monotone with respect to the restricting set $W$. -/
theorem IsMonotoneRel.mono {T : X → Set (StrongDual ℝ X)} {W₁ W₂ : Set (X × StrongDual ℝ X)}
    (h : IsMonotoneRel T W₂) (hW : W₁ ⊆ W₂) : IsMonotoneRel T W₁ :=
  fun _ _ hx _ _ hy ↦ h ⟨hx.1, hW hx.2⟩ ⟨hy.1, hW hy.2⟩

/-- Global monotonicity of a set-valued dual operator $T : X \rightrightarrows X^*$ on a real
topological vector space: $\langle x^* - y^*, x - y \rangle \ge 0$ for all
$(x, x^*), (y, y^*) \in \mathrm{gph}(T)$. -/
def IsGlobalMonotone (T : X → Set (StrongDual ℝ X)) : Prop :=
  ∀ ⦃x : X⦄ ⦃xStar : StrongDual ℝ X⦄, xStar ∈ T x →
    ∀ ⦃y : X⦄ ⦃yStar : StrongDual ℝ X⦄, yStar ∈ T y → 0 ≤ (xStar - yStar) (x - y)
theorem isGlobalMonotone_def (T : X → Set (StrongDual ℝ X)) :
    IsGlobalMonotone T ↔
      ∀ ⦃x : X⦄ ⦃xStar : StrongDual ℝ X⦄, xStar ∈ T x →
        ∀ ⦃y : X⦄ ⦃yStar : StrongDual ℝ X⦄, yStar ∈ T y → 0 ≤ (xStar - yStar) (x - y) := Iff.rfl
@[grind =] theorem isGlobalMonotone_iff {T : X → Set (StrongDual ℝ X)} :
    IsGlobalMonotone T ↔
      ∀ ⦃x : X⦄ ⦃xStar : StrongDual ℝ X⦄, xStar ∈ T x →
        ∀ ⦃y : X⦄ ⦃yStar : StrongDual ℝ X⦄, yStar ∈ T y → 0 ≤ (xStar - yStar) (x - y) := Iff.rfl

/-- Global monotonicity coincides with monotonicity relative to `Set.univ`. -/
theorem isGlobalMonotone_iff_isMonotoneRel_univ {T : X → Set (StrongDual ℝ X)} :
    IsGlobalMonotone T ↔ IsMonotoneRel T Set.univ := by
  simp only [isGlobalMonotone_iff, isMonotoneRel_iff, Set.inter_univ,
    MonotoneOperator.mem_graph_iff]

/-- Every globally monotone dual operator is monotone relative to every subset
$W \subseteq X \times X^*$. -/
theorem IsGlobalMonotone.isMonotoneRel {T : X → Set (StrongDual ℝ X)} (hT : IsGlobalMonotone T)
    (W : Set (X × StrongDual ℝ X)) : IsMonotoneRel T W :=
  (isGlobalMonotone_iff_isMonotoneRel_univ.mp hT).mono (Set.subset_univ W)

/-- Global monotonicity of a partial single-valued dual operator `partialOp D T`. -/
theorem isGlobalMonotone_partialOp_iff {D : Set X} {T : D → StrongDual ℝ X} :
    IsGlobalMonotone (partialOp D T) ↔ ∀ x y : D, 0 ≤ (T x - T y) (x.1 - y.1) := by
  rw [isGlobalMonotone_iff]
  refine ⟨fun h x y ↦ h (mem_partialOp_of_mem T x.2) (mem_partialOp_of_mem T y.2), ?_⟩
  rintro h x _ ⟨hx, rfl⟩ y _ ⟨hy, rfl⟩
  exact h ⟨x, hx⟩ ⟨y, hy⟩

/-- Global maximal monotonicity of a set-valued dual operator $T : X \rightrightarrows X^*$ on a
real topological vector space: $T$ is globally monotone and $\mathrm{gph}(T) = \mathrm{gph}(S)$ for
every globally monotone $S : X \rightrightarrows X^*$ satisfying
$\mathrm{gph}(T) \subseteq \mathrm{gph}(S)$. -/
def IsGlobalMaximalMonotone (T : X → Set (StrongDual ℝ X)) : Prop :=
  IsGlobalMonotone T ∧ ∀ ⦃S : X → Set (StrongDual ℝ X)⦄, IsGlobalMonotone S →
    MonotoneOperator.graph T ⊆ MonotoneOperator.graph S →
    MonotoneOperator.graph T = MonotoneOperator.graph S
theorem isGlobalMaximalMonotone_def (T : X → Set (StrongDual ℝ X)) :
    IsGlobalMaximalMonotone T ↔ IsGlobalMonotone T ∧
      ∀ ⦃S : X → Set (StrongDual ℝ X)⦄, IsGlobalMonotone S →
        MonotoneOperator.graph T ⊆ MonotoneOperator.graph S →
        MonotoneOperator.graph T = MonotoneOperator.graph S := Iff.rfl
@[grind =] theorem isGlobalMaximalMonotone_iff {T : X → Set (StrongDual ℝ X)} :
    IsGlobalMaximalMonotone T ↔ IsGlobalMonotone T ∧
      ∀ ⦃S : X → Set (StrongDual ℝ X)⦄, IsGlobalMonotone S →
        MonotoneOperator.graph T ⊆ MonotoneOperator.graph S →
        MonotoneOperator.graph T = MonotoneOperator.graph S := Iff.rfl

/-- Every globally maximal monotone dual operator is globally monotone. -/
theorem IsGlobalMaximalMonotone.isGlobalMonotone {T : X → Set (StrongDual ℝ X)}
    (hT : IsGlobalMaximalMonotone T) : IsGlobalMonotone T := hT.1

/-- Pointwise characterization of global maximal monotonicity: $T : X \rightrightarrows X^*$ is
globally maximal monotone if and only if it is globally monotone and every pair
$(x, x^*) \in X \times X^*$ monotonically related to $\mathrm{gph}(T)$ satisfies $x^* \in T(x)$. -/
theorem isGlobalMaximalMonotone_iff_forall_mem {T : X → Set (StrongDual ℝ X)} :
    IsGlobalMaximalMonotone T ↔
      IsGlobalMonotone T ∧ ∀ ⦃x : X⦄ ⦃xStar : StrongDual ℝ X⦄,
        (∀ ⦃y : X⦄ ⦃yStar : StrongDual ℝ X⦄, yStar ∈ T y → 0 ≤ (xStar - yStar) (x - y)) →
          xStar ∈ T x := by
  rw [isGlobalMaximalMonotone_iff]
  constructor
  · rintro ⟨hm, hmax⟩
    refine ⟨hm, fun x xStar hrel ↦ ?_⟩
    let S : X → Set (StrongDual ℝ X) := fun z ↦ T z ∪ {w | z = x ∧ w = xStar}
    have hsub : MonotoneOperator.graph T ⊆ MonotoneOperator.graph S := fun _ hp ↦ Or.inl hp
    have hmS : IsGlobalMonotone S := by
      rintro z₁ z₁' (hz₁ | ⟨rfl, rfl⟩) z₂ z₂' (hz₂ | ⟨rfl, rfl⟩)
      · exact hm hz₁ hz₂
      · rw [dual_pairing_sub_comm_tvs]; exact hrel hz₁
      · exact hrel hz₂
      · simp
    have hxS : (x, xStar) ∈ MonotoneOperator.graph S :=
      MonotoneOperator.mem_graph_iff.mpr (Or.inr ⟨rfl, rfl⟩)
    exact MonotoneOperator.mem_graph_iff.mp (hmax hmS hsub ▸ hxS)
  · rintro ⟨hm, hall⟩
    refine ⟨hm, fun S hmS hsub ↦ Set.Subset.antisymm hsub fun ⟨x, xStar⟩ hxS ↦ ?_⟩
    exact MonotoneOperator.mem_graph_iff.mpr <| hall fun y yStar hyT ↦
      hmS (MonotoneOperator.mem_graph_iff.mp hxS)
        (MonotoneOperator.mem_graph_iff.mp
          (hsub (MonotoneOperator.mem_graph_iff (p := (y, yStar)).mpr hyT)))

/-- Pointwise membership criterion for globally maximal monotone dual operators. -/
theorem IsGlobalMaximalMonotone.mem_of_monotone {T : X → Set (StrongDual ℝ X)}
    (hT : IsGlobalMaximalMonotone T) {x : X} {xStar : StrongDual ℝ X}
    (h : ∀ ⦃y : X⦄ ⦃yStar : StrongDual ℝ X⦄, yStar ∈ T y → 0 ≤ (xStar - yStar) (x - y)) :
    xStar ∈ T x :=
  (isGlobalMaximalMonotone_iff_forall_mem.mp hT).2 h

/-- Every globally maximal monotone dual operator $T : X \rightrightarrows X^*$ is proper. -/
theorem IsGlobalMaximalMonotone.isProper {T : X → Set (StrongDual ℝ X)}
    (hT : IsGlobalMaximalMonotone T) : IsProper T := by
  by_contra hne
  rw [isProper_iff_graph_nonempty, Set.not_nonempty_iff_eq_empty] at hne
  have h0 : (0 : StrongDual ℝ X) ∈ T 0 := hT.mem_of_monotone fun y yStar hy ↦
    False.elim (show (y, yStar) ∈ (∅ : Set (X × StrongDual ℝ X)) from
      hne ▸ MonotoneOperator.mem_graph_iff.mpr hy)
  exact False.elim (show ((0 : X), (0 : StrongDual ℝ X)) ∈ (∅ : Set (X × StrongDual ℝ X)) from
    hne ▸ MonotoneOperator.mem_graph_iff.mpr h0)

/-- Every globally monotone dual operator $T : X \rightrightarrows X^*$ on a real topological
vector space admits a globally maximal monotone graph extension via Zorn's lemma. -/
theorem IsGlobalMonotone.exists_isGlobalMaximalMonotone_extension
    {T : X → Set (StrongDual ℝ X)} (hT : IsGlobalMonotone T) :
    ∃ TBar : X → Set (StrongDual ℝ X),
      MonotoneOperator.graph T ⊆ MonotoneOperator.graph TBar ∧ IsGlobalMaximalMonotone TBar := by
  let 𝒜 : Set (Set (X × StrongDual ℝ X)) :=
    {G | ∀ ⦃p : X × StrongDual ℝ X⦄, p ∈ G → ∀ ⦃q : X × StrongDual ℝ X⦄, q ∈ G →
      0 ≤ (p.2 - q.2) (p.1 - q.1)}
  have hT𝒜 : MonotoneOperator.graph T ∈ 𝒜 := fun _ hp _ hq ↦
    hT (MonotoneOperator.mem_graph_iff.mp hp) (MonotoneOperator.mem_graph_iff.mp hq)
  obtain ⟨M, hTM, hM⟩ := zorn_subset_nonempty 𝒜 (fun c hcs hc _ ↦ by
    refine ⟨⋃₀ c, fun _ hp _ hq ↦ ?_, fun _ hG ↦ Set.subset_sUnion_of_mem hG⟩
    rcases Set.mem_sUnion.mp hp with ⟨G₁, hG₁, hp₁⟩
    rcases Set.mem_sUnion.mp hq with ⟨G₂, hG₂, hq₂⟩
    rcases hc.total hG₁ hG₂ with h12 | h21
    · exact hcs hG₂ (h12 hp₁) hq₂
    · exact hcs hG₁ hp₁ (h21 hq₂)) (MonotoneOperator.graph T) hT𝒜
  let TBar : X → Set (StrongDual ℝ X) := fun x ↦ {xStar | (x, xStar) ∈ M}
  have hgra : MonotoneOperator.graph TBar = M := by
    ext ⟨x, xStar⟩; simp [TBar, MonotoneOperator.mem_graph_iff]
  refine ⟨TBar, hgra ▸ hTM, isGlobalMaximalMonotone_iff.mpr
    ⟨fun _ _ hx _ _ hy ↦ hM.prop hx hy, fun S hmS hsub ↦ ?_⟩⟩
  have hS𝒜 : MonotoneOperator.graph S ∈ 𝒜 := fun _ hp _ hq ↦
    hmS (MonotoneOperator.mem_graph_iff.mp hp) (MonotoneOperator.mem_graph_iff.mp hq)
  rw [hgra]; exact hM.eq_of_subset hS𝒜 (hgra ▸ hsub)

/-- Local monotonicity of $T : X \rightrightarrows X^*$ around $(u, u^*) \in X \times X^*$: there
exists a neighborhood $W \in \mathcal{N}(u, u^*)$ such that $T$ is monotone relative to $W$. -/
def IsLocallyMonotoneAt (T : X → Set (StrongDual ℝ X)) (u : X) (uStar : StrongDual ℝ X) : Prop :=
  ∃ W ∈ 𝓝 (u, uStar), IsMonotoneRel T W
theorem isLocallyMonotoneAt_def (T : X → Set (StrongDual ℝ X)) (u : X) (uStar : StrongDual ℝ X) :
    IsLocallyMonotoneAt T u uStar ↔ ∃ W ∈ 𝓝 (u, uStar), IsMonotoneRel T W := Iff.rfl
@[simp, grind =] theorem isLocallyMonotoneAt_iff {T : X → Set (StrongDual ℝ X)}
    {u : X} {uStar : StrongDual ℝ X} :
    IsLocallyMonotoneAt T u uStar ↔ ∃ W ∈ 𝓝 (u, uStar), IsMonotoneRel T W := Iff.rfl

/-- Open-neighborhood characterization of `IsLocallyMonotoneAt`. -/
theorem isLocallyMonotoneAt_iff_exists_open {T : X → Set (StrongDual ℝ X)}
    {u : X} {uStar : StrongDual ℝ X} :
    IsLocallyMonotoneAt T u uStar ↔
      ∃ W : Set (X × StrongDual ℝ X), IsOpen W ∧ (u, uStar) ∈ W ∧ IsMonotoneRel T W := by
  rw [isLocallyMonotoneAt_def]
  exact ⟨fun ⟨_, hW, hmono⟩ ↦ let ⟨U, hUW, hUo, huU⟩ := mem_nhds_iff.mp hW
      ⟨U, hUo, huU, hmono.mono hUW⟩,
    fun ⟨W, hWo, huW, hmono⟩ ↦ ⟨W, hWo.mem_nhds huW, hmono⟩⟩

/-- Product-neighborhood characterization of `IsLocallyMonotoneAt`. -/
theorem isLocallyMonotoneAt_iff_exists_prod {T : X → Set (StrongDual ℝ X)}
    {u : X} {uStar : StrongDual ℝ X} :
    IsLocallyMonotoneAt T u uStar ↔
      ∃ U ∈ 𝓝 u, ∃ V ∈ 𝓝 uStar, IsMonotoneRel T (U ×ˢ V) := by
  rw [isLocallyMonotoneAt_def]
  constructor
  · rintro ⟨W, hW, hmono⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
    rcases hW with ⟨U, hU, V, hV, hUV⟩
    exact ⟨U, hU, V, hV, hmono.mono hUV⟩
  · rintro ⟨U, hU, V, hV, hmono⟩
    exact ⟨U ×ˢ V, by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU hV, hmono⟩

/-- Every globally monotone dual operator is locally monotone around every point. -/
theorem IsGlobalMonotone.isLocallyMonotoneAt {T : X → Set (StrongDual ℝ X)}
    (hT : IsGlobalMonotone T) (u : X) (uStar : StrongDual ℝ X) :
    IsLocallyMonotoneAt T u uStar :=
  ⟨Set.univ, Filter.univ_mem, hT.isMonotoneRel Set.univ⟩

/-- Robustness of local monotonicity on open sets: if $T$ is monotone relative to an open set $W$,
then $T$ is locally monotone around every point $(x, x^*) \in W$. -/
theorem IsMonotoneRel.isLocallyMonotoneAt_of_isOpen {T : X → Set (StrongDual ℝ X)}
    {W : Set (X × StrongDual ℝ X)} (hT : IsMonotoneRel T W) (hW : IsOpen W)
    {x : X} {xStar : StrongDual ℝ X} (hx : (x, xStar) ∈ W) :
    IsLocallyMonotoneAt T x xStar := ⟨W, hW.mem_nhds hx, hT⟩

/-- Robustness of local monotonicity on neighborhood interiors: if $T$ is monotone relative to $W$,
then $T$ is locally monotone around every point $(x, x^*) \in \mathrm{int}(W)$. -/
theorem IsMonotoneRel.isLocallyMonotoneAt_of_mem_interior {T : X → Set (StrongDual ℝ X)}
    {W : Set (X × StrongDual ℝ X)} (hT : IsMonotoneRel T W)
    {x : X} {xStar : StrongDual ℝ X} (hx : (x, xStar) ∈ interior W) :
    IsLocallyMonotoneAt T x xStar := ⟨W, mem_interior_iff_mem_nhds.mp hx, hT⟩

/-- Local maximal monotonicity of **type (A)** around $(u, u^*) \in X \times X^*$: there exists a
neighborhood $W \in \mathcal{N}(u, u^*)$ such that $T$ is monotone relative to $W$ and
$\mathrm{gph}(T) \cap W = \mathrm{gph}(S) \cap W$ for every $S : X \rightrightarrows X^*$ monotone
relative to $W$ satisfying $\mathrm{gph}(T) \cap W \subseteq \mathrm{gph}(S) \cap W$. -/
def IsLocallyMaximalMonotoneTypeA (T : X → Set (StrongDual ℝ X))
    (u : X) (uStar : StrongDual ℝ X) : Prop :=
  ∃ W ∈ 𝓝 (u, uStar), IsMonotoneRel T W ∧ ∀ ⦃S : X → Set (StrongDual ℝ X)⦄, IsMonotoneRel S W →
    MonotoneOperator.graph T ∩ W ⊆ MonotoneOperator.graph S ∩ W →
    MonotoneOperator.graph T ∩ W = MonotoneOperator.graph S ∩ W
theorem isLocallyMaximalMonotoneTypeA_def (T : X → Set (StrongDual ℝ X))
    (u : X) (uStar : StrongDual ℝ X) :
    IsLocallyMaximalMonotoneTypeA T u uStar ↔ ∃ W ∈ 𝓝 (u, uStar), IsMonotoneRel T W ∧
      ∀ ⦃S : X → Set (StrongDual ℝ X)⦄, IsMonotoneRel S W →
        MonotoneOperator.graph T ∩ W ⊆ MonotoneOperator.graph S ∩ W →
        MonotoneOperator.graph T ∩ W = MonotoneOperator.graph S ∩ W := Iff.rfl
@[simp, grind =] theorem isLocallyMaximalMonotoneTypeA_iff {T : X → Set (StrongDual ℝ X)}
    {u : X} {uStar : StrongDual ℝ X} :
    IsLocallyMaximalMonotoneTypeA T u uStar ↔ ∃ W ∈ 𝓝 (u, uStar), IsMonotoneRel T W ∧
      ∀ ⦃S : X → Set (StrongDual ℝ X)⦄, IsMonotoneRel S W →
        MonotoneOperator.graph T ∩ W ⊆ MonotoneOperator.graph S ∩ W →
        MonotoneOperator.graph T ∩ W = MonotoneOperator.graph S ∩ W := Iff.rfl

/-- Local maximal monotonicity of **type (B)** around $(u, u^*) \in X \times X^*$: there exist a
globally maximal monotone mapping $\overline{T} : X \rightrightarrows X^*$ and a neighborhood
$W \in \mathcal{N}(u, u^*)$ such that $\mathrm{gph}(\overline{T}) \cap W = \mathrm{gph}(T) \cap W$.
-/
def IsLocallyMaximalMonotoneTypeB (T : X → Set (StrongDual ℝ X))
    (u : X) (uStar : StrongDual ℝ X) : Prop :=
  ∃ (TBar : X → Set (StrongDual ℝ X)) (W : Set (X × StrongDual ℝ X)),
    IsGlobalMaximalMonotone TBar ∧ W ∈ 𝓝 (u, uStar) ∧
      MonotoneOperator.graph TBar ∩ W = MonotoneOperator.graph T ∩ W
theorem isLocallyMaximalMonotoneTypeB_def (T : X → Set (StrongDual ℝ X))
    (u : X) (uStar : StrongDual ℝ X) :
    IsLocallyMaximalMonotoneTypeB T u uStar ↔
      ∃ (TBar : X → Set (StrongDual ℝ X)) (W : Set (X × StrongDual ℝ X)),
        IsGlobalMaximalMonotone TBar ∧ W ∈ 𝓝 (u, uStar) ∧
          MonotoneOperator.graph TBar ∩ W = MonotoneOperator.graph T ∩ W := Iff.rfl
@[simp, grind =] theorem isLocallyMaximalMonotoneTypeB_iff {T : X → Set (StrongDual ℝ X)}
    {u : X} {uStar : StrongDual ℝ X} :
    IsLocallyMaximalMonotoneTypeB T u uStar ↔
      ∃ (TBar : X → Set (StrongDual ℝ X)) (W : Set (X × StrongDual ℝ X)),
        IsGlobalMaximalMonotone TBar ∧ W ∈ 𝓝 (u, uStar) ∧
          MonotoneOperator.graph TBar ∩ W = MonotoneOperator.graph T ∩ W := Iff.rfl

/-- Local maximal monotonicity of type (A) implies local monotonicity. -/
theorem IsLocallyMaximalMonotoneTypeA.isLocallyMonotoneAt {T : X → Set (StrongDual ℝ X)}
    {u : X} {uStar : StrongDual ℝ X} (h : IsLocallyMaximalMonotoneTypeA T u uStar) :
    IsLocallyMonotoneAt T u uStar := let ⟨W, hW, hm, _⟩ := h; ⟨W, hW, hm⟩

/-- Local maximal monotonicity of type (B) implies local monotonicity. -/
theorem IsLocallyMaximalMonotoneTypeB.isLocallyMonotoneAt {T : X → Set (StrongDual ℝ X)}
    {u : X} {uStar : StrongDual ℝ X} (h : IsLocallyMaximalMonotoneTypeB T u uStar) :
    IsLocallyMonotoneAt T u uStar := by
  rcases h with ⟨TBar, W, hTBar, hW, heq⟩
  exact ⟨W, hW, fun _ _ hx _ _ hy ↦
    (hTBar.isGlobalMonotone.isMonotoneRel W) (heq.symm ▸ hx) (heq.symm ▸ hy)⟩

/-- Every globally maximal monotone dual operator is locally maximal monotone of type (B) around
every point. -/
theorem IsGlobalMaximalMonotone.isLocallyMaximalMonotoneTypeB {T : X → Set (StrongDual ℝ X)}
    (hT : IsGlobalMaximalMonotone T) (u : X) (uStar : StrongDual ℝ X) :
    IsLocallyMaximalMonotoneTypeB T u uStar := ⟨T, Set.univ, hT, Filter.univ_mem, rfl⟩

/-- On any real topological vector space, local maximal monotonicity of type (A) around $(u, u^*)$
implies local maximal monotonicity of type (B) around $(u, u^*)$, obtained by extending the
truncated monotone graph $\mathrm{gph}(T) \cap W$ to a globally maximal monotone operator via
Zorn's lemma. -/
theorem IsLocallyMaximalMonotoneTypeA.isLocallyMaximalMonotoneTypeB {T : X → Set (StrongDual ℝ X)}
    {u : X} {uStar : StrongDual ℝ X} (h : IsLocallyMaximalMonotoneTypeA T u uStar) :
    IsLocallyMaximalMonotoneTypeB T u uStar := by
  rcases h with ⟨W, hW, hTW_mono, hTW_max⟩
  let T₀ : X → Set (StrongDual ℝ X) := fun x ↦ {xStar | (x, xStar) ∈ MonotoneOperator.graph T ∩ W}
  have hgra₀ : MonotoneOperator.graph T₀ = MonotoneOperator.graph T ∩ W := by
    ext ⟨x, xStar⟩; simp [T₀, MonotoneOperator.mem_graph_iff]
  have hT₀_mono : IsGlobalMonotone T₀ := fun _ _ hx _ _ hy ↦ hTW_mono hx hy
  obtain ⟨TBar, hsub, hTBar⟩ := hT₀_mono.exists_isGlobalMaximalMonotone_extension
  have heq : MonotoneOperator.graph T ∩ W = MonotoneOperator.graph TBar ∩ W :=
    hTW_max (hTBar.isGlobalMonotone.isMonotoneRel W) (fun p hp ↦ ⟨hsub (hgra₀.symm ▸ hp), hp.2⟩)
  exact ⟨TBar, W, hTBar, hW, heq.symm⟩

end TVSDualMonotonicity

/-! ### Seminormed-Space Bridges to `MonotoneOperator` Dual Predicates -/

section SeminormedDualBridge

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- On a real seminormed space, `IsGlobalMonotone` coincides with
`MonotoneOperator.IsDualMonotone`. -/
@[simp] theorem isGlobalMonotone_iff_isDualMonotone {T : X → Set (StrongDual ℝ X)} :
    IsGlobalMonotone T ↔ MonotoneOperator.IsDualMonotone T := Iff.rfl

/-- On a real seminormed space, `IsGlobalMaximalMonotone` coincides with
`MonotoneOperator.IsMaximalDualMonotone`. -/
@[simp] theorem isGlobalMaximalMonotone_iff_isMaximalDualMonotone {T : X → Set (StrongDual ℝ X)} :
    IsGlobalMaximalMonotone T ↔ MonotoneOperator.IsMaximalDualMonotone T := by
  rw [isGlobalMaximalMonotone_iff_forall_mem, MonotoneOperator.isMaximalDualMonotone_iff_forall_mem,
    isGlobalMonotone_iff_isDualMonotone]

end SeminormedDualBridge

/-! ### Hilbert-Space Primal Monotonicity, Local Hypomonotonicity, and Pennanen's Equivalence -/

section InnerProductLocalMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Monotonicity of a primal operator $T : H \rightrightarrows H$ on a real inner product space
relative to $W \subseteq H \times H$: $\langle u - v, x - y \rangle \ge 0$ for all
$(x, u), (y, v) \in \mathrm{gph}(T) \cap W$. -/
def IsHilbertMonotoneRel (T : H → Set H) (W : Set (H × H)) : Prop :=
  ∀ ⦃x y u v : H⦄, (x, u) ∈ MonotoneOperator.graph T ∩ W →
    (y, v) ∈ MonotoneOperator.graph T ∩ W → 0 ≤ ⟪u - v, x - y⟫_ℝ
theorem isHilbertMonotoneRel_def (T : H → Set H) (W : Set (H × H)) :
    IsHilbertMonotoneRel T W ↔ ∀ ⦃x y u v : H⦄, (x, u) ∈ MonotoneOperator.graph T ∩ W →
      (y, v) ∈ MonotoneOperator.graph T ∩ W → 0 ≤ ⟪u - v, x - y⟫_ℝ := Iff.rfl
@[grind =] theorem isHilbertMonotoneRel_iff {T : H → Set H} {W : Set (H × H)} :
    IsHilbertMonotoneRel T W ↔ ∀ ⦃x y u v : H⦄, (x, u) ∈ MonotoneOperator.graph T ∩ W →
      (y, v) ∈ MonotoneOperator.graph T ∩ W → 0 ≤ ⟪u - v, x - y⟫_ℝ := Iff.rfl

/-- Symmetry characterization of `IsHilbertMonotoneRel` with swapped real inner-product arguments
$\langle x - y, u - v \rangle \ge 0$. -/
theorem isHilbertMonotoneRel_iff_inner_right {T : H → Set H} {W : Set (H × H)} :
    IsHilbertMonotoneRel T W ↔ ∀ ⦃x y u v : H⦄, (x, u) ∈ MonotoneOperator.graph T ∩ W →
      (y, v) ∈ MonotoneOperator.graph T ∩ W → 0 ≤ ⟪x - y, u - v⟫_ℝ := by
  rw [isHilbertMonotoneRel_iff]
  exact ⟨fun h x y u v hx hy ↦ by rw [real_inner_comm]; exact h hx hy,
    fun h x y u v hx hy ↦ by rw [real_inner_comm]; exact h hx hy⟩

/-- `IsHilbertMonotoneRel` is anti-monotone in the restricting subset $W$. -/
theorem IsHilbertMonotoneRel.mono {T : H → Set H} {W₁ W₂ : Set (H × H)}
    (h : IsHilbertMonotoneRel T W₂) (hW : W₁ ⊆ W₂) : IsHilbertMonotoneRel T W₁ :=
  fun _ _ _ _ hx hy ↦ h ⟨hx.1, hW hx.2⟩ ⟨hy.1, hW hy.2⟩

/-- Relative monotonicity on `Set.univ` coincides with `MonotoneOperator.IsSetMonotone`. -/
@[simp] theorem isHilbertMonotoneRel_univ_iff {T : H → Set H} :
    IsHilbertMonotoneRel T Set.univ ↔ MonotoneOperator.IsSetMonotone T := by
  simp only [isHilbertMonotoneRel_iff_inner_right, Set.inter_univ, MonotoneOperator.mem_graph_iff,
    MonotoneOperator.isSetMonotone_iff]

/-- Global monotonicity of a partial single-valued Hilbert-space operator `partialOp D T`. -/
theorem isSetMonotone_partialOp_iff {D : Set H} {T : D → H} :
    MonotoneOperator.IsSetMonotone (partialOp D T) ↔
      ∀ x y : D, 0 ≤ ⟪x.1 - y.1, T x - T y⟫_ℝ := by
  rw [MonotoneOperator.isSetMonotone_iff]
  refine ⟨fun h x y ↦ h (mem_partialOp_of_mem T x.2) (mem_partialOp_of_mem T y.2), ?_⟩
  rintro h x y _ _ ⟨hx, rfl⟩ ⟨hy, rfl⟩; exact h ⟨x, hx⟩ ⟨y, hy⟩

/-- Local monotonicity of $T : H \rightrightarrows H$ around $(u, v) \in H \times H$. -/
def IsHilbertLocallyMonotoneAt (T : H → Set H) (u v : H) : Prop :=
  ∃ W ∈ 𝓝 (u, v), IsHilbertMonotoneRel T W
theorem isHilbertLocallyMonotoneAt_def (T : H → Set H) (u v : H) :
    IsHilbertLocallyMonotoneAt T u v ↔ ∃ W ∈ 𝓝 (u, v), IsHilbertMonotoneRel T W := Iff.rfl
@[simp, grind =] theorem isHilbertLocallyMonotoneAt_iff {T : H → Set H} {u v : H} :
    IsHilbertLocallyMonotoneAt T u v ↔ ∃ W ∈ 𝓝 (u, v), IsHilbertMonotoneRel T W := Iff.rfl

/-- Open-neighborhood characterization of `IsHilbertLocallyMonotoneAt`. -/
theorem isHilbertLocallyMonotoneAt_iff_exists_open {T : H → Set H} {u v : H} :
    IsHilbertLocallyMonotoneAt T u v ↔
      ∃ W : Set (H × H), IsOpen W ∧ (u, v) ∈ W ∧ IsHilbertMonotoneRel T W := by
  rw [isHilbertLocallyMonotoneAt_def]
  exact ⟨fun ⟨_, hW, hmono⟩ ↦ let ⟨U, hUW, hUo, huU⟩ := mem_nhds_iff.mp hW
      ⟨U, hUo, huU, hmono.mono hUW⟩,
    fun ⟨W, hWo, huW, hmono⟩ ↦ ⟨W, hWo.mem_nhds huW, hmono⟩⟩

/-- Product-neighborhood characterization of `IsHilbertLocallyMonotoneAt`. -/
theorem isHilbertLocallyMonotoneAt_iff_exists_prod {T : H → Set H} {u v : H} :
    IsHilbertLocallyMonotoneAt T u v ↔
      ∃ U ∈ 𝓝 u, ∃ V ∈ 𝓝 v, IsHilbertMonotoneRel T (U ×ˢ V) := by
  rw [isHilbertLocallyMonotoneAt_def]
  constructor
  · rintro ⟨W, hW, hmono⟩
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hW
    rcases hW with ⟨U, hU, V, hV, hUV⟩
    exact ⟨U, hU, V, hV, hmono.mono hUV⟩
  · rintro ⟨U, hU, V, hV, hmono⟩
    exact ⟨U ×ˢ V, by rw [nhds_prod_eq]; exact Filter.prod_mem_prod hU hV, hmono⟩

/-- Robustness of `IsHilbertLocallyMonotoneAt` across points of an open set $W$. -/
theorem IsHilbertMonotoneRel.isHilbertLocallyMonotoneAt_of_isOpen {T : H → Set H}
    {W : Set (H × H)} (hT : IsHilbertMonotoneRel T W) (hW : IsOpen W) {x u : H}
    (hx : (x, u) ∈ W) : IsHilbertLocallyMonotoneAt T x u := ⟨W, hW.mem_nhds hx, hT⟩

/-- Robustness of `IsHilbertLocallyMonotoneAt` across interior points of $W$. -/
theorem IsHilbertMonotoneRel.isHilbertLocallyMonotoneAt_of_mem_interior {T : H → Set H}
    {W : Set (H × H)} (hT : IsHilbertMonotoneRel T W) {x u : H}
    (hx : (x, u) ∈ interior W) : IsHilbertLocallyMonotoneAt T x u :=
  ⟨W, mem_interior_iff_mem_nhds.mp hx, hT⟩

/-- Every globally monotone operator $T : H \rightrightarrows H$ is locally monotone around every
point $(u, v) \in H \times H$. -/
theorem MonotoneOperator.IsSetMonotone.isHilbertLocallyMonotoneAt {T : H → Set H}
    (hT : MonotoneOperator.IsSetMonotone T) (u v : H) : IsHilbertLocallyMonotoneAt T u v :=
  ⟨Set.univ, Filter.univ_mem, isHilbertMonotoneRel_univ_iff.mpr hT⟩

/-- Local maximal monotonicity of **type (A)** for $T : H \rightrightarrows H$ around
$(u, v) \in H \times H$. -/
def IsHilbertLocallyMaximalMonotoneTypeA (T : H → Set H) (u v : H) : Prop :=
  ∃ W ∈ 𝓝 (u, v), IsHilbertMonotoneRel T W ∧ ∀ ⦃S : H → Set H⦄, IsHilbertMonotoneRel S W →
    MonotoneOperator.graph T ∩ W ⊆ MonotoneOperator.graph S ∩ W →
    MonotoneOperator.graph T ∩ W = MonotoneOperator.graph S ∩ W
theorem isHilbertLocallyMaximalMonotoneTypeA_def (T : H → Set H) (u v : H) :
    IsHilbertLocallyMaximalMonotoneTypeA T u v ↔ ∃ W ∈ 𝓝 (u, v), IsHilbertMonotoneRel T W ∧
      ∀ ⦃S : H → Set H⦄, IsHilbertMonotoneRel S W →
        MonotoneOperator.graph T ∩ W ⊆ MonotoneOperator.graph S ∩ W →
        MonotoneOperator.graph T ∩ W = MonotoneOperator.graph S ∩ W := Iff.rfl
@[simp, grind =] theorem isHilbertLocallyMaximalMonotoneTypeA_iff_exists
    {T : H → Set H} {u v : H} :
    IsHilbertLocallyMaximalMonotoneTypeA T u v ↔ ∃ W ∈ 𝓝 (u, v), IsHilbertMonotoneRel T W ∧
      ∀ ⦃S : H → Set H⦄, IsHilbertMonotoneRel S W →
        MonotoneOperator.graph T ∩ W ⊆ MonotoneOperator.graph S ∩ W →
        MonotoneOperator.graph T ∩ W = MonotoneOperator.graph S ∩ W := Iff.rfl

/-- Hilbert-space local maximal monotonicity of type (A) implies local monotonicity. -/
theorem IsHilbertLocallyMaximalMonotoneTypeA.isHilbertLocallyMonotoneAt {T : H → Set H} {u v : H}
    (h : IsHilbertLocallyMaximalMonotoneTypeA T u v) : IsHilbertLocallyMonotoneAt T u v :=
  let ⟨W, hW, hm, _⟩ := h; ⟨W, hW, hm⟩

/-- Local maximal monotonicity (type (B)) of $T : H \rightrightarrows H$ around
$(u, v) \in H \times H$: there exist a globally maximal monotone operator
$\overline{T} : H \rightrightarrows H$ and $W \in \mathcal{N}(u, v)$ such that
$\mathrm{gph}(\overline{T}) \cap W = \mathrm{gph}(T) \cap W$. -/
def IsHilbertLocallyMaximalMonotoneAt (T : H → Set H) (u v : H) : Prop :=
  ∃ (TBar : H → Set H) (W : Set (H × H)),
    MonotoneOperator.IsMaximalMonotone TBar ∧ W ∈ 𝓝 (u, v) ∧
      MonotoneOperator.graph TBar ∩ W = MonotoneOperator.graph T ∩ W
theorem isHilbertLocallyMaximalMonotoneAt_def (T : H → Set H) (u v : H) :
    IsHilbertLocallyMaximalMonotoneAt T u v ↔ ∃ (TBar : H → Set H) (W : Set (H × H)),
      MonotoneOperator.IsMaximalMonotone TBar ∧ W ∈ 𝓝 (u, v) ∧
        MonotoneOperator.graph TBar ∩ W = MonotoneOperator.graph T ∩ W := Iff.rfl
@[simp, grind =] theorem isHilbertLocallyMaximalMonotoneAt_iff {T : H → Set H} {u v : H} :
    IsHilbertLocallyMaximalMonotoneAt T u v ↔ ∃ (TBar : H → Set H) (W : Set (H × H)),
      MonotoneOperator.IsMaximalMonotone TBar ∧ W ∈ 𝓝 (u, v) ∧
        MonotoneOperator.graph TBar ∩ W = MonotoneOperator.graph T ∩ W := Iff.rfl

/-- Hilbert-space local maximal monotonicity implies local monotonicity. -/
theorem IsHilbertLocallyMaximalMonotoneAt.isHilbertLocallyMonotoneAt {T : H → Set H} {u v : H}
    (h : IsHilbertLocallyMaximalMonotoneAt T u v) : IsHilbertLocallyMonotoneAt T u v := by
  rcases h with ⟨TBar, W, hTBar, hW, heq⟩
  have hrel : IsHilbertMonotoneRel TBar W :=
    (isHilbertMonotoneRel_univ_iff.mpr hTBar.isSetMonotone).mono (Set.subset_univ W)
  exact ⟨W, hW, fun _ _ _ _ hx hy ↦ hrel (heq.symm ▸ hx) (heq.symm ▸ hy)⟩

/-- Every globally maximal monotone operator $T : H \rightrightarrows H$ is locally maximal
monotone around every point $(u, v) \in H \times H$. -/
theorem MonotoneOperator.IsMaximalMonotone.isHilbertLocallyMaximalMonotoneAt {T : H → Set H}
    (hT : MonotoneOperator.IsMaximalMonotone T) (u v : H) :
    IsHilbertLocallyMaximalMonotoneAt T u v := ⟨T, Set.univ, hT, Filter.univ_mem, rfl⟩

/-- Local $r$-hypomonotonicity of $T : H \rightrightarrows H$ around $(u, v) \in H \times H$: there
exists $W \in \mathcal{N}(u, v)$ such that
$-r \|x_1 - x_2\|^2 \le \langle y_1 - y_2, x_1 - x_2 \rangle$ for all
$(x_1, y_1), (x_2, y_2) \in \mathrm{gph}(T) \cap W$. -/
def IsLocallyHypomonotoneAt (r : ℝ) (T : H → Set H) (u v : H) : Prop :=
  ∃ W ∈ 𝓝 (u, v), ∀ ⦃x₁ x₂ y₁ y₂ : H⦄, (x₁, y₁) ∈ MonotoneOperator.graph T ∩ W →
    (x₂, y₂) ∈ MonotoneOperator.graph T ∩ W → -r * ‖x₁ - x₂‖ ^ 2 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ
theorem isLocallyHypomonotoneAt_def (r : ℝ) (T : H → Set H) (u v : H) :
    IsLocallyHypomonotoneAt r T u v ↔ ∃ W ∈ 𝓝 (u, v), ∀ ⦃x₁ x₂ y₁ y₂ : H⦄,
      (x₁, y₁) ∈ MonotoneOperator.graph T ∩ W → (x₂, y₂) ∈ MonotoneOperator.graph T ∩ W →
        -r * ‖x₁ - x₂‖ ^ 2 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ := Iff.rfl
@[simp, grind =] theorem isLocallyHypomonotoneAt_iff {r : ℝ} {T : H → Set H} {u v : H} :
    IsLocallyHypomonotoneAt r T u v ↔ ∃ W ∈ 𝓝 (u, v), ∀ ⦃x₁ x₂ y₁ y₂ : H⦄,
      (x₁, y₁) ∈ MonotoneOperator.graph T ∩ W → (x₂, y₂) ∈ MonotoneOperator.graph T ∩ W →
        -r * ‖x₁ - x₂‖ ^ 2 ≤ ⟪y₁ - y₂, x₁ - x₂⟫_ℝ := Iff.rfl

/-- Local hypomonotonicity is monotone in the modulus $r$. -/
theorem IsLocallyHypomonotoneAt.mono {r₁ r₂ : ℝ} {T : H → Set H} {u v : H}
    (h : IsLocallyHypomonotoneAt r₁ T u v) (hr : r₁ ≤ r₂) :
    IsLocallyHypomonotoneAt r₂ T u v := by
  rcases h with ⟨W, hW, hrel⟩
  exact ⟨W, hW, fun _ _ _ _ hx₁ hx₂ ↦
    (mul_le_mul_of_nonneg_right (neg_le_neg hr) (sq_nonneg _)).trans (hrel hx₁ hx₂)⟩

/-- Every globally $r$-hypomonotone operator $T : H \rightrightarrows H$ is locally
$r$-hypomonotone around every point $(u, v) \in H \times H$. -/
theorem MonotoneOperator.IsSetHypomonotone.isLocallyHypomonotoneAt {r : ℝ} {T : H → Set H}
    (hT : MonotoneOperator.IsSetHypomonotone r T) (u v : H) :
    IsLocallyHypomonotoneAt r T u v := by
  refine ⟨Set.univ, Filter.univ_mem, fun x₁ x₂ y₁ y₂ hx₁ hx₂ ↦ ?_⟩
  rw [real_inner_comm]; exact MonotoneOperator.isSetHypomonotone_iff.mp hT hx₁.1 hx₂.1

/-- Local monotonicity around $(u, v)$ implies local $r$-hypomonotonicity around $(u, v)$ for every
$r \ge 0$. -/
theorem IsHilbertLocallyMonotoneAt.isLocallyHypomonotoneAt {T : H → Set H} {u v : H}
    (h : IsHilbertLocallyMonotoneAt T u v) {r : ℝ} (hr : 0 ≤ r) :
    IsLocallyHypomonotoneAt r T u v := by
  rcases h with ⟨W, hW, hmono⟩
  exact ⟨W, hW, fun _ _ _ _ hx₁ hx₂ ↦
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) (sq_nonneg _)).trans (hmono hx₁ hx₂)⟩

end InnerProductLocalMonotonicity

/-! ### Complete Hilbert-Space Fréchet–Riesz Bridges and Pennanen's Type (A) ↔ Type (B) Theorem -/

section CompleteHilbertMonotonicity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (H) in
private noncomputable def prodToDualHomeomorph : H × H ≃ₜ H × StrongDual ℝ H :=
  (Homeomorph.refl H).prodCongr (InnerProductSpace.toDual ℝ H).toHomeomorph

private lemma prodToDualHomeomorph_apply (x u : H) :
    prodToDualHomeomorph H (x, u) = (x, InnerProductSpace.toDual ℝ H u) := rfl

private lemma prodToDualHomeomorph_symm_apply (x : H) (xStar : StrongDual ℝ H) :
    (prodToDualHomeomorph H).symm (x, xStar) =
      (x, (InnerProductSpace.toDual ℝ H).symm xStar) := rfl

private lemma mem_nhds_symm_preimage_prodToDual {u v : H} {W : Set (H × H)} (hW : W ∈ 𝓝 (u, v)) :
    (prodToDualHomeomorph H).symm ⁻¹' W ∈ 𝓝 (u, InnerProductSpace.toDual ℝ H v) :=
  (prodToDualHomeomorph H).symm.continuous.continuousAt.preimage_mem_nhds
    (by simpa [prodToDualHomeomorph_symm_apply] using hW)

private lemma mem_nhds_preimage_prodToDual {u v : H} {W' : Set (H × StrongDual ℝ H)}
    (hW' : W' ∈ 𝓝 (u, InnerProductSpace.toDual ℝ H v)) :
    prodToDualHomeomorph H ⁻¹' W' ∈ 𝓝 (u, v) :=
  (prodToDualHomeomorph H).continuous.continuousAt.preimage_mem_nhds
    (by simpa [prodToDualHomeomorph_apply] using hW')

private noncomputable def fromDualOp (S' : H → Set (StrongDual ℝ H)) (x : H) : Set H :=
  (InnerProductSpace.toDual ℝ H) ⁻¹' S' x

private lemma toDualOp_fromDualOp (S' : H → Set (StrongDual ℝ H)) :
    MonotoneOperator.toDualOp (fromDualOp S') = S' := by
  funext x; ext xStar
  simp only [MonotoneOperator.toDualOp_def, fromDualOp, Set.mem_image, Set.mem_preimage]
  exact ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ hw, fun hx ↦ ⟨(InnerProductSpace.toDual ℝ H).symm xStar,
    by simpa using hx, (InnerProductSpace.toDual ℝ H).apply_symm_apply xStar⟩⟩

private lemma toDual_sub_eval_sub (x y u v : H) :
    (InnerProductSpace.toDual ℝ H u - InnerProductSpace.toDual ℝ H v) (x - y) =
      ⟪u - v, x - y⟫_ℝ := by
  rw [sub_apply, InnerProductSpace.toDual_apply_apply,
    InnerProductSpace.toDual_apply_apply, ← inner_sub_left]

private lemma isMonotoneRel_toDualOp_preimage_iff (T : H → Set H) (W : Set (H × H)) :
    IsMonotoneRel (MonotoneOperator.toDualOp T) ((prodToDualHomeomorph H).symm ⁻¹' W) ↔
      IsHilbertMonotoneRel T W := by
  rw [isMonotoneRel_iff, isHilbertMonotoneRel_iff]
  constructor
  · intro h x y u v hx hy
    rw [← toDual_sub_eval_sub]
    refine h ⟨MonotoneOperator.mem_graph_iff.mpr (MonotoneOperator.mem_toDualOp_iff.mpr hx.1), ?_⟩
      ⟨MonotoneOperator.mem_graph_iff.mpr (MonotoneOperator.mem_toDualOp_iff.mpr hy.1), ?_⟩
    · simpa [Set.mem_preimage, prodToDualHomeomorph_symm_apply] using hx.2
    · simpa [Set.mem_preimage, prodToDualHomeomorph_symm_apply] using hy.2
  · intro h x xStar hx y yStar hy
    rcases hx.1 with ⟨u, hu, rfl⟩
    rcases hy.1 with ⟨v, hv, rfl⟩
    rw [toDual_sub_eval_sub]
    refine h ⟨hu, ?_⟩ ⟨hv, ?_⟩
    · simpa [Set.mem_preimage, prodToDualHomeomorph_symm_apply] using hx.2
    · simpa [Set.mem_preimage, prodToDualHomeomorph_symm_apply] using hy.2

private lemma isHilbertMonotoneRel_preimage_iff (T : H → Set H)
    (W' : Set (H × StrongDual ℝ H)) :
    IsHilbertMonotoneRel T (prodToDualHomeomorph H ⁻¹' W') ↔
      IsMonotoneRel (MonotoneOperator.toDualOp T) W' := by
  rw [← isMonotoneRel_toDualOp_preimage_iff]
  have heq : (prodToDualHomeomorph H).symm ⁻¹' (prodToDualHomeomorph H ⁻¹' W') = W' := by
    ext p; simp
  rw [heq]

/-- Fréchet–Riesz bridge for local monotonicity: $T : H \rightrightarrows H$ is locally monotone
around $(u, v)$ if and only if `MonotoneOperator.toDualOp T` is locally monotone around
$(u, \Phi(v))$. -/
theorem isHilbertLocallyMonotoneAt_iff_toDualOp {T : H → Set H} {u v : H} :
    IsHilbertLocallyMonotoneAt T u v ↔
      IsLocallyMonotoneAt (MonotoneOperator.toDualOp T) u (InnerProductSpace.toDual ℝ H v) := by
  rw [isHilbertLocallyMonotoneAt_def, isLocallyMonotoneAt_def]
  exact ⟨fun ⟨W, hW, hm⟩ ↦ ⟨(prodToDualHomeomorph H).symm ⁻¹' W,
      mem_nhds_symm_preimage_prodToDual hW, (isMonotoneRel_toDualOp_preimage_iff T W).mpr hm⟩,
    fun ⟨W', hW', hm'⟩ ↦ ⟨prodToDualHomeomorph H ⁻¹' W',
      mem_nhds_preimage_prodToDual hW', (isHilbertMonotoneRel_preimage_iff T W').mpr hm'⟩⟩

private lemma mem_graph_toDualOp_inter_iff (A : H → Set H) (W : Set (H × H)) (x w : H) :
    (x, InnerProductSpace.toDual ℝ H w) ∈
        MonotoneOperator.graph (MonotoneOperator.toDualOp A) ∩
          ((prodToDualHomeomorph H).symm ⁻¹' W) ↔
      (x, w) ∈ MonotoneOperator.graph A ∩ W := by
  simp [MonotoneOperator.mem_graph_iff, prodToDualHomeomorph_symm_apply]

/-- Fréchet–Riesz bridge for local maximal monotonicity of type (A) on a real Hilbert space. -/
theorem isHilbertLocallyMaximalMonotoneTypeA_iff_toDualOp {T : H → Set H} {u v : H} :
    IsHilbertLocallyMaximalMonotoneTypeA T u v ↔
      IsLocallyMaximalMonotoneTypeA (MonotoneOperator.toDualOp T) u
        (InnerProductSpace.toDual ℝ H v) := by
  rw [isHilbertLocallyMaximalMonotoneTypeA_def, isLocallyMaximalMonotoneTypeA_def]
  constructor
  · rintro ⟨W, hW, hmono, hmax⟩
    let W' : Set (H × StrongDual ℝ H) := (prodToDualHomeomorph H).symm ⁻¹' W
    refine ⟨W', mem_nhds_symm_preimage_prodToDual hW,
      (isMonotoneRel_toDualOp_preimage_iff T W).mpr hmono, fun S' hS' hsub' ↦ ?_⟩
    have htoS := toDualOp_fromDualOp S'
    have hSW : IsHilbertMonotoneRel (fromDualOp S') W := by
      rw [← isMonotoneRel_toDualOp_preimage_iff, htoS]; exact hS'
    have hsubW : MonotoneOperator.graph T ∩ W ⊆ MonotoneOperator.graph (fromDualOp S') ∩ W :=
      fun ⟨x, w⟩ hxw ↦ (mem_graph_toDualOp_inter_iff (fromDualOp S') W x w).mp
        (htoS.symm ▸ hsub' ((mem_graph_toDualOp_inter_iff T W x w).mpr hxw))
    have heqW := hmax hSW hsubW
    refine Set.Subset.antisymm hsub' fun ⟨x, xStar⟩ hxS' ↦ ?_
    let w : H := (InnerProductSpace.toDual ℝ H).symm xStar
    have hxStar : xStar = InnerProductSpace.toDual ℝ H w :=
      ((InnerProductSpace.toDual ℝ H).apply_symm_apply xStar).symm
    rw [hxStar] at hxS' ⊢
    exact (mem_graph_toDualOp_inter_iff T W x w).mpr
      (heqW ▸ (mem_graph_toDualOp_inter_iff (fromDualOp S') W x w).mp (htoS.symm ▸ hxS'))
  · rintro ⟨W', hW', hmono', hmax'⟩
    let W : Set (H × H) := prodToDualHomeomorph H ⁻¹' W'
    have hWW' : (prodToDualHomeomorph H).symm ⁻¹' W = W' := Set.ext fun _ ↦ by simp [W]
    refine ⟨W, mem_nhds_preimage_prodToDual hW',
      (isHilbertMonotoneRel_preimage_iff T W').mpr hmono', fun S hS hsub ↦ ?_⟩
    have hS' : IsMonotoneRel (MonotoneOperator.toDualOp S) W' := by
      rw [← hWW', isMonotoneRel_toDualOp_preimage_iff]; exact hS
    have hsub' : MonotoneOperator.graph (MonotoneOperator.toDualOp T) ∩ W' ⊆
        MonotoneOperator.graph (MonotoneOperator.toDualOp S) ∩ W' := by
      rw [← hWW']
      rintro ⟨x, xStar⟩ hxT'
      let w : H := (InnerProductSpace.toDual ℝ H).symm xStar
      have hxStar : xStar = InnerProductSpace.toDual ℝ H w :=
        ((InnerProductSpace.toDual ℝ H).apply_symm_apply xStar).symm
      rw [hxStar] at hxT' ⊢
      exact (mem_graph_toDualOp_inter_iff S W x w).mpr
        (hsub ((mem_graph_toDualOp_inter_iff T W x w).mp hxT'))
    have heq' := hmax' hS' hsub'
    refine Set.Subset.antisymm hsub fun ⟨x, w⟩ hxw ↦ ?_
    refine (mem_graph_toDualOp_inter_iff T W x w).mp ?_
    rw [hWW', heq', ← hWW']
    exact (mem_graph_toDualOp_inter_iff S W x w).mpr hxw

/-- Fréchet–Riesz bridge for local maximal monotonicity of type (B) on a real Hilbert space. -/
theorem isHilbertLocallyMaximalMonotoneAt_iff_toDualOp {T : H → Set H} {u v : H} :
    IsHilbertLocallyMaximalMonotoneAt T u v ↔
      IsLocallyMaximalMonotoneTypeB (MonotoneOperator.toDualOp T) u
        (InnerProductSpace.toDual ℝ H v) := by
  rw [isHilbertLocallyMaximalMonotoneAt_def, isLocallyMaximalMonotoneTypeB_def]
  constructor
  · rintro ⟨TBar, W, hTBar, hW, heq⟩
    refine ⟨MonotoneOperator.toDualOp TBar, (prodToDualHomeomorph H).symm ⁻¹' W,
      isGlobalMaximalMonotone_iff_isMaximalDualMonotone.mpr
        (MonotoneOperator.isMaximalDualMonotone_toDualOp_iff.mpr hTBar),
      mem_nhds_symm_preimage_prodToDual hW, ?_⟩
    ext ⟨x, xStar⟩
    let w : H := (InnerProductSpace.toDual ℝ H).symm xStar
    rw [((InnerProductSpace.toDual ℝ H).apply_symm_apply xStar).symm]
    exact (mem_graph_toDualOp_inter_iff TBar W x w).trans
      ((Set.ext_iff.mp heq (x, w)).trans (mem_graph_toDualOp_inter_iff T W x w).symm)
  · rintro ⟨TBar', W', hTBar', hW', heq'⟩
    have hto := toDualOp_fromDualOp TBar'
    have hmax : MonotoneOperator.IsMaximalMonotone (fromDualOp TBar') := by
      rw [← MonotoneOperator.isMaximalDualMonotone_toDualOp_iff, hto,
        ← isGlobalMaximalMonotone_iff_isMaximalDualMonotone]
      exact hTBar'
    let W : Set (H × H) := prodToDualHomeomorph H ⁻¹' W'
    have hWW' : (prodToDualHomeomorph H).symm ⁻¹' W = W' := Set.ext fun _ ↦ by simp [W]
    refine ⟨fromDualOp TBar', W, hmax, mem_nhds_preimage_prodToDual hW', Set.ext fun ⟨x, w⟩ ↦ ?_⟩
    rw [← mem_graph_toDualOp_inter_iff, ← mem_graph_toDualOp_inter_iff, hWW', hto]
    exact Set.ext_iff.mp heq' (x, InnerProductSpace.toDual ℝ H w)

/-- On a real Hilbert space, local maximal monotonicity of type (A) implies local maximal
monotonicity of type (B). -/
theorem IsHilbertLocallyMaximalMonotoneTypeA.isHilbertLocallyMaximalMonotoneAt
    {T : H → Set H} {u v : H} (h : IsHilbertLocallyMaximalMonotoneTypeA T u v) :
    IsHilbertLocallyMaximalMonotoneAt T u v :=
  isHilbertLocallyMaximalMonotoneAt_iff_toDualOp.mpr
    (isHilbertLocallyMaximalMonotoneTypeA_iff_toDualOp.mp h).isLocallyMaximalMonotoneTypeB

/-- **Pennanen's equivalence on Hilbert spaces**: around any graph point
$(u, v) \in \mathrm{gph}(T)$ of a set-valued operator $T : H \rightrightarrows H$ on a real Hilbert
space $H$, local maximal monotonicity of type (A) is equivalent to local maximal monotonicity of
type (B). -/
theorem isHilbertLocallyMaximalMonotoneTypeA_iff {T : H → Set H} {u v : H} (huv : v ∈ T u) :
    IsHilbertLocallyMaximalMonotoneTypeA T u v ↔ IsHilbertLocallyMaximalMonotoneAt T u v := by
  refine ⟨fun h ↦ h.isHilbertLocallyMaximalMonotoneAt, ?_⟩
  rintro ⟨TBar, W₀, hTBar, hW₀, hgra₀⟩
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hW₀
  rcases hW₀ with ⟨U₀, hU₀, V₀, hV₀, hUV₀⟩
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.mp hU₀
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.mem_nhds_iff.mp hV₀
  let ε : ℝ := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  have hball_sub : Metric.ball u ε ×ˢ Metric.ball v ε ⊆ W₀ := fun p hp ↦
    hUV₀ ⟨hball₁ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hp.1).trans_le (min_le_left _ _))),
      hball₂ (Metric.mem_ball.mpr ((Metric.mem_ball.mp hp.2).trans_le (min_le_right _ _)))⟩
  have huv_bar : v ∈ TBar u := by
    have hmem : (u, v) ∈ MonotoneOperator.graph TBar ∩ W₀ :=
      hgra₀.symm ▸ ⟨MonotoneOperator.mem_graph_iff.mpr huv,
        hball_sub ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩⟩
    exact MonotoneOperator.mem_graph_iff.mp hmem.1
  have hu_res : u = MonotoneOperator.resolvent TBar 1 (u + v) := by
    rw [hTBar.eq_resolvent_iff_mem zero_lt_one]; simpa using huv_bar
  let W : Set (H × H) :=
    {p : H × H | p.1 ∈ Metric.ball u ε ∧ p.2 ∈ Metric.ball v ε ∧
      ‖(p.1 + p.2) - (u + v)‖ < ε / 2}
  have hW_sub : W ⊆ W₀ := fun p hp ↦ hball_sub ⟨hp.1, hp.2.1⟩
  have hW_open : IsOpen W :=
    (Metric.isOpen_ball.preimage continuous_fst).inter <|
      (Metric.isOpen_ball.preimage continuous_snd).inter <|
        isOpen_lt (((continuous_fst.add continuous_snd).sub continuous_const).norm) continuous_const
  have huv_W : (u, v) ∈ W :=
    ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε, by simp [half_pos hε]⟩
  have hgra_W : MonotoneOperator.graph TBar ∩ W = MonotoneOperator.graph T ∩ W := by
    rw [← Set.inter_eq_right.mpr hW_sub, ← Set.inter_assoc, hgra₀, Set.inter_assoc]
  have hTW_mono : IsHilbertMonotoneRel T W := fun _ _ _ _ hx hy ↦
    ((isHilbertMonotoneRel_univ_iff.mpr hTBar.isSetMonotone).mono (Set.subset_univ W))
      (hgra_W.symm ▸ hx) (hgra_W.symm ▸ hy)
  refine ⟨W, hW_open.mem_nhds huv_W, hTW_mono, fun S hS_mono hTS ↦ Set.Subset.antisymm hTS ?_⟩
  rintro ⟨x, xStar⟩ hxS
  let q : H := x + xStar
  let y : H := MonotoneOperator.resolvent TBar 1 q
  let yStar : H := q - y
  have hyStar_bar : yStar ∈ TBar y := by
    simpa [y, yStar] using hTBar.sub_resolvent_mem zero_lt_one q
  have hy_dist : ‖y - u‖ ≤ ‖q - (u + v)‖ := by
    have hd := ((hTBar.isFirmlyNonexpansive_resolvent zero_lt_one).lipschitzWith_one).dist_le_mul
      q (u + v)
    rwa [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hu_res] at hd
  have hq_lt : ‖q - (u + v)‖ < ε / 2 := hxS.2.2.2
  have hyStar_ball : yStar ∈ Metric.ball v ε := by
    rw [Metric.mem_ball, dist_eq_norm, show yStar - v = (q - (u + v)) - (y - u) by
      dsimp only [yStar]; abel]
    linarith [norm_sub_le (q - (u + v)) (y - u)]
  have hyW : (y, yStar) ∈ W := ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, hyStar_ball,
    by rwa [show y + yStar = q from add_sub_cancel y q]⟩
  have hyT : (y, yStar) ∈ MonotoneOperator.graph T ∩ W :=
    hgra_W ▸ ⟨MonotoneOperator.mem_graph_iff.mpr hyStar_bar, hyW⟩
  have hineq : 0 ≤ ⟪xStar - yStar, x - y⟫_ℝ := hS_mono hxS (hTS hyT)
  have hdiff : xStar - yStar = -(x - y) := by dsimp only [yStar, q]; abel
  rw [hdiff, inner_neg_left, real_inner_self_eq_norm_sq] at hineq
  have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)]))
  have hxStar_eq : xStar = yStar := sub_eq_zero.mp (by rw [hdiff, hxy, sub_self, neg_zero])
  rw [hxy, hxStar_eq]
  exact hyT

end CompleteHilbertMonotonicity

/-! ### Univariate Real Specializations -/

section RealSpecializations

/-- On $\mathbb{R}$, `MonotoneOperator.IsSetMonotone T` simplifies to
$(x - y)(u - v) \ge 0$ for all $u \in T(x)$ and $v \in T(y)$. -/
theorem isSetMonotone_real_iff {T : ℝ → Set ℝ} :
    MonotoneOperator.IsSetMonotone T ↔
      ∀ ⦃x y u v : ℝ⦄, u ∈ T x → v ∈ T y → 0 ≤ (x - y) * (u - v) := by
  rw [MonotoneOperator.isSetMonotone_iff]
  refine ⟨fun h x y u v hu hv ↦ ?_, fun h x y u v hu hv ↦ ?_⟩
  · have h' := h hu hv
    simp only [RCLike.inner_apply, conj_trivial] at h'; linarith
  · simp only [RCLike.inner_apply, conj_trivial]; linarith [h hu hv]

/-- On $\mathbb{R}$, `IsHilbertMonotoneRel T W` simplifies to $(x - y)(u - v) \ge 0$ for all
$(x, u), (y, v) \in \mathrm{gph}(T) \cap W$. -/
theorem isHilbertMonotoneRel_real_iff {T : ℝ → Set ℝ} {W : Set (ℝ × ℝ)} :
    IsHilbertMonotoneRel T W ↔
      ∀ ⦃x y u v : ℝ⦄, (x, u) ∈ MonotoneOperator.graph T ∩ W →
        (y, v) ∈ MonotoneOperator.graph T ∩ W → 0 ≤ (x - y) * (u - v) := by
  rw [isHilbertMonotoneRel_iff]
  refine ⟨fun h x y u v hx hy ↦ ?_, fun h x y u v hx hy ↦ ?_⟩
  · have h' := h hx hy
    simp only [RCLike.inner_apply, conj_trivial] at h'; exact h'
  · simp only [RCLike.inner_apply, conj_trivial]; exact h hx hy

/-- On $\mathbb{R}$, `IsHilbertLocallyMonotoneAt T u v` simplifies to the existence of
$W \in \mathcal{N}(u, v)$ on which $(x_1 - x_2)(y_1 - y_2) \ge 0$ across $\mathrm{gph}(T) \cap W$.
-/
theorem isHilbertLocallyMonotoneAt_real_iff {T : ℝ → Set ℝ} {u v : ℝ} :
    IsHilbertLocallyMonotoneAt T u v ↔
      ∃ W ∈ 𝓝 (u, v), ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄,
        (x₁, y₁) ∈ MonotoneOperator.graph T ∩ W →
          (x₂, y₂) ∈ MonotoneOperator.graph T ∩ W → 0 ≤ (x₁ - x₂) * (y₁ - y₂) := by
  simp only [isHilbertLocallyMonotoneAt_iff, isHilbertMonotoneRel_real_iff]

/-- On $\mathbb{R}$, `MonotoneOperator.IsMaximalMonotone T` simplifies via scalar multiplication
$(x - y)(u - v) \ge 0$. -/
theorem isMaximalMonotone_real_iff {T : ℝ → Set ℝ} :
    MonotoneOperator.IsMaximalMonotone T ↔
      (∀ ⦃x y u v : ℝ⦄, u ∈ T x → v ∈ T y → 0 ≤ (x - y) * (u - v)) ∧
        ∀ x u : ℝ, (∀ ⦃y v : ℝ⦄, v ∈ T y → 0 ≤ (x - y) * (u - v)) → u ∈ T x := by
  rw [MonotoneOperator.isMaximalMonotone_iff, isSetMonotone_real_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun _ _ ↦ ⟨fun h hall ↦ h fun _ _ hv ↦ ?_,
    fun h hall ↦ h fun _ _ hv ↦ ?_⟩
  · simp only [RCLike.inner_apply, conj_trivial]; linarith [hall hv]
  · have h' := hall hv
    simp only [RCLike.inner_apply, conj_trivial] at h'; linarith

/-- On $\mathbb{R}$, `IsHilbertLocallyMaximalMonotoneAt T u v` simplifies via scalar multiplication
$(x - y)(a - b) \ge 0$. -/
theorem isHilbertLocallyMaximalMonotoneAt_real_iff {T : ℝ → Set ℝ} {u v : ℝ} :
    IsHilbertLocallyMaximalMonotoneAt T u v ↔
      ∃ (TBar : ℝ → Set ℝ) (W : Set (ℝ × ℝ)),
        ((∀ ⦃x y a b : ℝ⦄, a ∈ TBar x → b ∈ TBar y → 0 ≤ (x - y) * (a - b)) ∧
          ∀ x a : ℝ, (∀ ⦃y b : ℝ⦄, b ∈ TBar y → 0 ≤ (x - y) * (a - b)) → a ∈ TBar x) ∧
        W ∈ 𝓝 (u, v) ∧ MonotoneOperator.graph TBar ∩ W = MonotoneOperator.graph T ∩ W := by
  simp only [isHilbertLocallyMaximalMonotoneAt_iff, isMaximalMonotone_real_iff]

end RealSpecializations

end Papers.arxiv_2403_20227
