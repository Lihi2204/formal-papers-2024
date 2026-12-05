module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Emelyanov, Nazife Erkurşun-Özcan,
   Svetlana Gorokhova, "d-Operators in Banach Lattices", arXiv:2401.08792,
   https://arxiv.org/abs/2401.08792. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2401_08792.ClassicalOperators

import Mathlib.Analysis.LocallyConvex.AbsConvex

/-!
# Section 2 Definitions and Sequential/Countable Characterizations of d-Operators

Formalization of Section 2 (`\label{d-o-bdd}` through `\label{d-A-elem-1}`) of Emelyanov,
Erkurşun-Özcan, and Gorokhova, *d-Operators in Banach Lattices* (`arXiv:2401.08792`), under
standard Lean axioms:

1. **Order bounded and almost order bounded sets, d-order bounded and d-semi-compact operators
   (Definition 3)**: `IsOrderBoundedSet`, `IsAlmostOrderBoundedSet`,
   `isAlmostOrderBoundedSet_iff_forall_posPart_abs_sub_lt`, `IsDOrderBounded`,
   `IsSigmaDOrderBounded`, `IsDSemiCompact`, `IsSigmaDSemiCompact`, inclusions, and the Section 2.1
   strong-order-unit remark (`isOrderBoundedSet_of_isBounded_of_strongOrderUnit`,
   `isDOrderBounded_of_strongOrderUnit_codomain`, `isDOrderBounded_of_strongOrderUnit_of_pos`).
2. **d-Compact operators and Proposition 2 (Definition 4, and
   `\label{d-K-elem-1}`)**: `IsDCompact`, `IsSigmaDCompact`, `isDCompact_of_isCompactOperator`,
   `exists_disjointSeq_nonneg_norm_eq_one`, `isDCompact_id_iff_finiteDimensional`,
   `forall_isDCompact_iff_finiteDimensional`, and the 4-way TFAE `isDCompact_tfae`.
3. **d-Weakly compact operators (Definition 5)**: `IsDWeaklyCompact`,
   `IsSigmaDWeaklyCompact`, `isDWeaklyCompact_of_isWeaklyCompact`, and
   `isDWeaklyCompact_of_isCompact_closure_image_closedBall`.
4. **d-Limited and d-almost limited operators and Proposition 4 (Definition 6, and
`\label{d-L-elem-1}`)**: `IsDLimited`, `IsSigmaDLimited`,
   `IsDAlmostLimited`, `IsSigmaDAlmostLimited`, inclusions, and the 4-way TFAEs `isDLimited_tfae`
   and `isDAlmostLimited_tfae`.
5. **d-Andrews and d-almost Andrews operators and Proposition 5 (Definition 7,
   and `\label{d-A-elem-1}`)**: `IsDAndrews`, `IsSigmaDAndrews`, `IsDAlmostAndrews`,
   `IsSigmaDAlmostAndrews`, inclusions, and the 4-way TFAEs `isDAndrews_tfae` and
   `isDAlmostAndrews_tfae`.

## Formalization Notes

- Section 2.1 (lines 220-221) claims that if `E` is lattice isomorphic to an AM-space with a
  strong order unit then `d-o(E, F) = L(E, F)` for all Banach lattices `F`. While every bounded
  subset of `E` is indeed order bounded (`isOrderBoundedSet_of_isBounded_of_strongOrderUnit`),
  an arbitrary bounded operator into a Banach lattice lacking a strong order unit (such as
  `T : C[0, 1] → c₀`, `(Tf)_k = f(1/(k+1)) - f(0)`) need not carry disjoint bounded sets to
  order-bounded sets; the conclusion holds when `F` also has a strong order unit or `T` is
  positive.
-/

public section

open Filter Set Topology
open scoped Pointwise

namespace Papers.arxiv_2401_08792

/-! ### Section 2.1: Order Boundedness, Semi-Compactness, and Definition 3 -/

section OrderBoundedSets

/-- A subset `A` of a preordered type `F` is *order bounded* if `A ⊆ Set.Icc a b` for some
`a, b : F`. -/
def IsOrderBoundedSet {F : Type*} [Preorder F] (A : Set F) : Prop := ∃ a b : F, A ⊆ Set.Icc a b

lemma isOrderBoundedSet_def {F : Type*} [Preorder F] (A : Set F) :
    IsOrderBoundedSet A ↔ ∃ a b : F, A ⊆ Set.Icc a b := Iff.rfl

@[simp, grind =] lemma isOrderBoundedSet_iff {F : Type*} [Preorder F] {A : Set F} :
    IsOrderBoundedSet A ↔ ∃ a b : F, A ⊆ Set.Icc a b := Iff.rfl

theorem isOrderBoundedSet_empty {F : Type*} [Preorder F] [Nonempty F] :
    IsOrderBoundedSet (∅ : Set F) := let ⟨a⟩ := ‹Nonempty F›; ⟨a, a, empty_subset _⟩

theorem isOrderBoundedSet_singleton {F : Type*} [Preorder F] (x : F) :
    IsOrderBoundedSet ({x} : Set F) := ⟨x, x, singleton_subset_iff.mpr (left_mem_Icc.mpr le_rfl)⟩

theorem IsOrderBoundedSet.subset {F : Type*} [Preorder F] {A₁ A₂ : Set F} (hsub : A₁ ⊆ A₂)
    (hA₂ : IsOrderBoundedSet A₂) : IsOrderBoundedSet A₁ :=
  let ⟨a, b, hab⟩ := hA₂; ⟨a, b, hsub.trans hab⟩

/-- In a lattice-ordered group, `A` is order bounded iff `∃ u ≥ 0, ∀ x ∈ A, |x| ≤ u`. -/
theorem isOrderBoundedSet_iff_exists_nonneg_abs_le {F : Type*} [AddCommGroup F] [Lattice F]
    [IsOrderedAddMonoid F] {A : Set F} :
    IsOrderBoundedSet A ↔ ∃ u : F, 0 ≤ u ∧ ∀ x ∈ A, |x| ≤ u := by
  refine ⟨?_, fun ⟨u, _, hu⟩ ↦ ⟨-u, u, fun x hx ↦
    ⟨neg_le.mp ((neg_le_abs x).trans (hu x hx)), (le_abs_self x).trans (hu x hx)⟩⟩⟩
  rintro ⟨a, b, hab⟩
  exact ⟨|a| ⊔ |b|, le_sup_of_le_left (abs_nonneg a), fun x hx ↦
    sup_le ((hab hx).2.trans ((le_abs_self b).trans le_sup_right))
      ((neg_le_neg (hab hx).1).trans ((neg_le_abs a).trans le_sup_left))⟩

/-- A subset `A` of a normed Riesz space `F` is *almost order bounded* if for every `ε > 0`
there exist `a, b : F` with `A ⊆ Set.Icc a b + ε • Metric.closedBall 0 1`. -/
def IsAlmostOrderBoundedSet {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    (A : Set F) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ a b : F, A ⊆ Set.Icc a b + ε • Metric.closedBall 0 1

lemma isAlmostOrderBoundedSet_def {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [Preorder F] (A : Set F) :
    IsAlmostOrderBoundedSet A ↔
      ∀ ε : ℝ, 0 < ε → ∃ a b : F, A ⊆ Set.Icc a b + ε • Metric.closedBall 0 1 := Iff.rfl

@[simp, grind =] lemma isAlmostOrderBoundedSet_iff {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [Preorder F] {A : Set F} :
    IsAlmostOrderBoundedSet A ↔
      ∀ ε : ℝ, 0 < ε → ∃ a b : F, A ⊆ Set.Icc a b + ε • Metric.closedBall 0 1 := Iff.rfl

theorem IsOrderBoundedSet.isAlmostOrderBoundedSet {F : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [Preorder F] {A : Set F} (hA : IsOrderBoundedSet A) :
    IsAlmostOrderBoundedSet A := fun ε _ ↦
  let ⟨a, b, hab⟩ := hA
  ⟨a, b, fun x hx ↦ ⟨x, hab hx, ε • (0 : F),
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩, by simp⟩⟩

theorem IsAlmostOrderBoundedSet.subset {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [Preorder F] {A₁ A₂ : Set F} (hsub : A₁ ⊆ A₂) (hA₂ : IsAlmostOrderBoundedSet A₂) :
    IsAlmostOrderBoundedSet A₁ := fun ε hε ↦ let ⟨a, b, hab⟩ := hA₂ ε hε; ⟨a, b, hsub.trans hab⟩

/-- In a normed Riesz space, almost order boundedness of `A` is equivalent to uniform smallness of
the excess `(|x| - u)⁺` outside order intervals `[-u, u]` (`u ≥ 0`). -/
theorem isAlmostOrderBoundedSet_iff_forall_posPart_abs_sub_lt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] {A : Set F} :
    IsAlmostOrderBoundedSet A ↔ ∀ ε : ℝ, 0 < ε → ∃ u : F, 0 ≤ u ∧ ∀ x ∈ A, ‖(|x| - u)⁺‖ < ε := by
  constructor
  · intro hA ε hε
    obtain ⟨a, b, hab⟩ := hA (ε / 2) (half_pos hε)
    refine ⟨|a| ⊔ |b|, le_sup_of_le_left (abs_nonneg a), fun x hx ↦ ?_⟩
    obtain ⟨y, hy, _, ⟨z, hz, rfl⟩, rfl⟩ := hab hx
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hyu : |y| ≤ |a| ⊔ |b| := sup_le (hy.2.trans ((le_abs_self b).trans le_sup_right))
      ((neg_le_neg hy.1).trans ((neg_le_abs a).trans le_sup_left))
    have hdiff : |y + (ε / 2) • z| - (|a| ⊔ |b|) ≤ |(ε / 2) • z| := sub_le_iff_le_add.mpr
      (((abs_add_le y ((ε / 2) • z)).trans (add_le_add_left hyu _)).trans_eq (add_comm _ _))
    calc ‖(|y + (ε / 2) • z| - (|a| ⊔ |b|))⁺‖
        ≤ ‖|(ε / 2) • z|‖ := norm_le_norm_of_nonneg_of_le (posPart_nonneg _)
          (sup_le hdiff (abs_nonneg _))
      _ = (ε / 2) * ‖z‖ := by
        rw [norm_abs_eq_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      _ ≤ (ε / 2) * 1 := mul_le_mul_of_nonneg_left hz (half_pos hε).le
      _ < ε := by linarith
  · intro h ε hε
    obtain ⟨u, hu, hxu⟩ := h ε hε
    refine ⟨-u, u, fun x hx ↦ ?_⟩
    let y : F := (x ⊓ u) ⊔ (-u)
    have hy : y ∈ Set.Icc (-u) u := ⟨le_sup_right, sup_le inf_le_right (neg_le_self hu)⟩
    have hxy_abs : |x - y| ≤ (|x| - u)⁺ := by
      let z : F := x ⊓ u
      have hxz : x - z = (x - u)⁺ := by
        have hinf : x ⊓ u = u + ((x - u) ⊓ 0) := by
          rw [← sub_add_cancel x u]; simpa [add_comm] using (add_inf (x - u) 0 u).symm
        calc x - (x ⊓ u) = (x - u) - ((x - u) ⊓ 0) := by rw [hinf]; abel
          _ = (x - u)⁺ := by rw [sub_inf, sub_self, sub_zero, sup_comm]; rfl
      have hyz : y - z = (-x - u)⁺ := by
        have h1 : y - z = 0 ⊔ (-u - z) := by dsimp [y, z]; rw [sup_sub, sub_self]
        have h2 : -u - z = (-x - u) ⊔ (-(2 • u)) := by
          dsimp [z]; rw [sub_inf]; congr 1 <;> [abel; (rw [two_nsmul]; abel)]
        have h2nonpos : -(2 • u) ≤ 0 := neg_nonpos.mpr (nsmul_nonneg hu 2)
        have h3 : 0 ⊔ ((-x - u) ⊔ (-(2 • u))) = 0 ⊔ (-x - u) :=
          le_antisymm (sup_le le_sup_left (sup_le le_sup_right (h2nonpos.trans le_sup_left)))
            (sup_le le_sup_left (le_sup_of_le_right le_sup_left))
        rw [h1, h2, h3, sup_comm]; rfl
      have hdisj : VectorLattice.Disjoint (x - u)⁺ (-x - u)⁺ :=
        VectorLattice.disjoint_of_abs_le_left
          (by rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg x)]
              exact sup_le ((sub_le_self x hu).trans le_sup_left) (posPart_nonneg x))
          (VectorLattice.disjoint_of_abs_le_right
            (by rw [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (negPart_nonneg x)]
                exact sup_le ((sub_le_self (-x) hu).trans le_sup_left) (negPart_nonneg x))
            (VectorLattice.disjoint_posPart_negPart x))
      have hsub_eq : x - y = (x - u)⁺ - (-x - u)⁺ := by
        calc x - y = (x - z) - (y - z) := by abel
          _ = (x - u)⁺ - (-x - u)⁺ := by rw [hxz, hyz]
      rw [hsub_eq, VectorLattice.abs_sub_eq_of_disjoint hdisj,
        abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _),
        ← inf_add_sup (x - u)⁺ (-x - u)⁺,
        (VectorLattice.disjoint_iff_of_nonneg (posPart_nonneg _) (posPart_nonneg _)).mp hdisj,
        zero_add]
      exact sup_le
        (sup_le ((sub_le_sub_right (le_abs_self x) u).trans le_sup_left) (posPart_nonneg _))
        (sup_le ((sub_le_sub_right (neg_le_abs x) u).trans le_sup_left) (posPart_nonneg _))
    refine ⟨y, hy, ε • (ε⁻¹ • (x - y)), ⟨ε⁻¹ • (x - y), ?_, rfl⟩, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hε)]
      have hnorm : ‖x - y‖ ≤ ε := by
        rw [← norm_abs_eq_norm]
        exact (norm_le_norm_of_nonneg_of_le (abs_nonneg _) hxy_abs).trans (hxu x hx).le
      exact (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hε.le)).trans_eq
        (inv_mul_cancel₀ hε.ne')
    · dsimp only; rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul, add_sub_cancel]

end OrderBoundedSets

section DOrderBoundedDefs

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- `T : E →L[ℝ] F` is *d-order bounded* (`d-o(E, F)`) if `T '' D` is order bounded for every
disjoint bounded `D ⊆ E`. -/
def IsDOrderBounded (T : E →L[ℝ] F) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → IsOrderBoundedSet (T '' D)

lemma isDOrderBounded_def (T : E →L[ℝ] F) :
    IsDOrderBounded T ↔ ∀ D : Set E, IsDisjointBounded D → IsOrderBoundedSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isDOrderBounded_iff {T : E →L[ℝ] F} :
    IsDOrderBounded T ↔ ∀ D : Set E, IsDisjointBounded D → IsOrderBoundedSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] F` is *σd-order bounded* (`σd-o(E, F)`) if `T '' D` is order bounded for every
countable disjoint bounded `D ⊆ E`. -/
def IsSigmaDOrderBounded (T : E →L[ℝ] F) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → D.Countable → IsOrderBoundedSet (T '' D)

lemma isSigmaDOrderBounded_def (T : E →L[ℝ] F) :
    IsSigmaDOrderBounded T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsOrderBoundedSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isSigmaDOrderBounded_iff {T : E →L[ℝ] F} :
    IsSigmaDOrderBounded T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsOrderBoundedSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] F` is *d-semi-compact* (`d-semi(E, F)`) if `T '' D` is almost order bounded for
every disjoint bounded `D ⊆ E`. -/
def IsDSemiCompact (T : E →L[ℝ] F) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → IsAlmostOrderBoundedSet (T '' D)

lemma isDSemiCompact_def (T : E →L[ℝ] F) :
    IsDSemiCompact T ↔
      ∀ D : Set E, IsDisjointBounded D → IsAlmostOrderBoundedSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isDSemiCompact_iff {T : E →L[ℝ] F} :
    IsDSemiCompact T ↔
      ∀ D : Set E, IsDisjointBounded D → IsAlmostOrderBoundedSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] F` is *σd-semi-compact* (`σd-semi(E, F)`) if `T '' D` is almost order bounded for
every countable disjoint bounded `D ⊆ E`. -/
def IsSigmaDSemiCompact (T : E →L[ℝ] F) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostOrderBoundedSet (T '' D)

lemma isSigmaDSemiCompact_def (T : E →L[ℝ] F) :
    IsSigmaDSemiCompact T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostOrderBoundedSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isSigmaDSemiCompact_iff {T : E →L[ℝ] F} :
    IsSigmaDSemiCompact T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostOrderBoundedSet (T '' D) := Iff.rfl

theorem IsDOrderBounded.isDSemiCompact {T : E →L[ℝ] F} (hT : IsDOrderBounded T) :
    IsDSemiCompact T := fun D hD ↦ (hT D hD).isAlmostOrderBoundedSet

theorem IsSigmaDOrderBounded.isSigmaDSemiCompact {T : E →L[ℝ] F} (hT : IsSigmaDOrderBounded T) :
    IsSigmaDSemiCompact T := fun D hD hc ↦ (hT D hD hc).isAlmostOrderBoundedSet

theorem IsDOrderBounded.isSigmaDOrderBounded {T : E →L[ℝ] F} (hT : IsDOrderBounded T) :
    IsSigmaDOrderBounded T := fun D hD _ ↦ hT D hD

theorem IsDSemiCompact.isSigmaDSemiCompact {T : E →L[ℝ] F} (hT : IsDSemiCompact T) :
    IsSigmaDSemiCompact T := fun D hD _ ↦ hT D hD

end DOrderBoundedDefs

section StrongOrderUnitRemark

/-- In a Banach lattice `E` with a strong order unit `u`, every norm-bounded subset of `E` is
order bounded (Section 2.1 remark). -/
theorem isOrderBoundedSet_of_isBounded_of_strongOrderUnit {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    {u : E} (hu_nonneg : 0 ≤ u) (hu_unit : ∀ x : E, ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • u)
    {A : Set E} (hA : Bornology.IsBounded A) : IsOrderBoundedSet A := by
  have hex : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, |x| ≤ (C * ‖x‖) • u := by
    by_contra hno; push Not at hno
    choose x hx using fun n : ℕ ↦ hno n (Nat.cast_nonneg n)
    let M : ℕ → ℕ := fun n ↦ (n + 1) ^ 2 * 2 ^ n
    have hx_ne : ∀ n, x (M n) ≠ 0 := fun n h0 ↦
      hx (M n) (by rw [h0, abs_zero, norm_zero, mul_zero, zero_smul])
    let w : ℕ → E := fun n ↦ (((n + 1 : ℝ) * (2 : ℝ) ^ n)⁻¹ * ‖x (M n)‖⁻¹) • |x (M n)|
    have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ smul_nonneg (by positivity) (abs_nonneg _)
    have hw_norm : ∀ n, ‖w n‖ ≤ (1 / 2 : ℝ) ^ n := by
      intro n; have hpos : 0 < ‖x (M n)‖ := norm_pos_iff.mpr (hx_ne n)
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
      calc ‖w n‖ = ((n + 1 : ℝ) * (2 : ℝ) ^ n)⁻¹ * ‖x (M n)‖⁻¹ * ‖x (M n)‖ := by
            dsimp [w]
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_abs_eq_norm]
        _ = ((n + 1 : ℝ) * (2 : ℝ) ^ n)⁻¹ := by rw [mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
        _ ≤ (1 * (2 : ℝ) ^ n)⁻¹ := by gcongr
        _ = (1 / 2 : ℝ) ^ n := by rw [one_mul, one_div, inv_pow]
    have hsum : Summable w := Summable.of_norm_bounded summable_geometric_two hw_norm
    have hws : ∀ n, w n ≤ ∑' k, w k := fun n ↦
      (Finset.single_le_sum (fun k _ ↦ hw_nonneg k)
        (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
        ((le_add_of_nonneg_right (tsum_nonneg fun k ↦ hw_nonneg _)).trans_eq
          (hsum.sum_add_tsum_nat_add (n + 1)))
    obtain ⟨c, _, hsc⟩ := hu_unit (∑' k, w k)
    let n : ℕ := Nat.ceil c
    have hcn : c ≤ (n + 1 : ℝ) := (Nat.le_ceil c).trans (by linarith)
    have hscale : 0 < (n + 1 : ℝ) * (2 : ℝ) ^ n * ‖x (M n)‖ := by
      have := norm_pos_iff.mpr (hx_ne n); positivity
    have hmul := smul_le_smul_of_nonneg_left
      ((hws n).trans ((le_abs_self (∑' k, w k)).trans hsc)) hscale.le
    dsimp [w] at hmul; rw [smul_smul, smul_smul] at hmul
    have hcancel : (n + 1 : ℝ) * (2 : ℝ) ^ n * ‖x (M n)‖ *
        (((n + 1 : ℝ) * (2 : ℝ) ^ n)⁻¹ * ‖x (M n)‖⁻¹) = 1 := by
      have h1 : (n + 1 : ℝ) * (2 : ℝ) ^ n ≠ 0 := by positivity
      have h2 : ‖x (M n)‖ ≠ 0 := (norm_pos_iff.mpr (hx_ne n)).ne'
      calc _ = ((n + 1 : ℝ) * (2 : ℝ) ^ n * ((n + 1 : ℝ) * (2 : ℝ) ^ n)⁻¹) *
              (‖x (M n)‖ * ‖x (M n)‖⁻¹) := by ring
        _ = 1 := by rw [mul_inv_cancel₀ h1, mul_inv_cancel₀ h2, mul_one]
    rw [hcancel, one_smul] at hmul
    have hMcast : ((n + 1 : ℝ) * (2 : ℝ) ^ n) * (n + 1 : ℝ) = (M n : ℝ) := by
      dsimp [M]; push_cast; ring
    refine hx (M n) (hmul.trans (smul_le_smul_of_nonneg_right ?_ hu_nonneg))
    calc (n + 1 : ℝ) * (2 : ℝ) ^ n * ‖x (M n)‖ * c
        = ((n + 1 : ℝ) * (2 : ℝ) ^ n * c) * ‖x (M n)‖ := by ring
      _ ≤ ((n + 1 : ℝ) * (2 : ℝ) ^ n * (n + 1 : ℝ)) * ‖x (M n)‖ := by gcongr
      _ = (M n : ℝ) * ‖x (M n)‖ := by rw [hMcast]
  obtain ⟨C, hC_nonneg, hC⟩ := hex
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hA
  refine isOrderBoundedSet_iff_exists_nonneg_abs_le.mpr
    ⟨(C * max R 0) • u, smul_nonneg (mul_nonneg hC_nonneg (le_max_right R 0)) hu_nonneg,
     fun x hx ↦ (hC x).trans (smul_le_smul_of_nonneg_right
       (mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left R 0)) hC_nonneg) hu_nonneg)⟩

theorem isDOrderBounded_of_strongOrderUnit_of_pos {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    {u : E} (hu_nonneg : 0 ≤ u) (hu_unit : ∀ x : E, ∃ c : ℝ, 0 ≤ c ∧ |x| ≤ c • u)
    {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) : IsDOrderBounded T := by
  intro D hD
  obtain ⟨v, hv_nonneg, hv⟩ := isOrderBoundedSet_iff_exists_nonneg_abs_le.mp
    (isOrderBoundedSet_of_isBounded_of_strongOrderUnit hu_nonneg hu_unit hD.isBounded)
  have hmono : Monotone T := fun a b hab ↦ by
    rw [← sub_nonneg] at hab ⊢; simpa only [map_sub] using hT hab
  refine isOrderBoundedSet_iff_exists_nonneg_abs_le.mpr ⟨T v, hT hv_nonneg, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (sup_le (hmono (le_abs_self x))
    (map_neg T x ▸ hmono (neg_le_abs x))).trans (hmono (hv x hx))

theorem isDOrderBounded_of_strongOrderUnit_codomain {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    {u : F} (hu_nonneg : 0 ≤ u) (hu_unit : ∀ y : F, ∃ c : ℝ, 0 ≤ c ∧ |y| ≤ c • u)
    (T : E →L[ℝ] F) : IsDOrderBounded T := fun _ hD ↦
  isOrderBoundedSet_of_isBounded_of_strongOrderUnit hu_nonneg hu_unit
    (T.lipschitzWith.isBounded_image hD.isBounded)

end StrongOrderUnitRemark

/-! ### Section 2.2: Infinite-Dimensional Disjoint Sequences, d-Compactness, and Proposition 2 -/

section InfiniteDimDisjoint

private def IsOrderAtomPos {E : Type*} [AddCommGroup E] [Preorder E] [Module ℝ E] (e : E) : Prop :=
  0 < e ∧ ∀ x : E, 0 ≤ x → x ≤ e → ∃ c : ℝ, x = c • e

private lemma exists_split_of_not_isOrderAtomPos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] {b : E} (hb : 0 < b) (hnot : ¬ IsOrderAtomPos b) :
    ∃ a₁ a₂ : E, 0 < a₁ ∧ 0 < a₂ ∧ VectorLattice.Disjoint a₁ a₂ ∧ a₁ + a₂ ≤ b := by
  have hnot' : ∃ x : E, 0 ≤ x ∧ x ≤ b ∧ ∀ c : ℝ, x ≠ c • b := by
    by_contra h; apply hnot; refine ⟨hb, fun x hx0 hxb ↦ ?_⟩; push Not at h; exact h x hx0 hxb
  obtain ⟨x, hx0, hxb, hno_smul⟩ := hnot'
  let U : Set ℝ := {t : ℝ | (x - t • b)⁺ ≠ 0}
  let V : Set ℝ := {t : ℝ | (x - t • b)⁻ ≠ 0}
  have hcont : Continuous (fun t : ℝ ↦ x - t • b) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have hU_open : IsOpen U := isOpen_ne.preimage ((continuous_id.sup continuous_const).comp hcont)
  have hV_open : IsOpen V :=
    isOpen_ne.preimage ((continuous_id.neg.sup continuous_const).comp hcont)
  have h0U : (0 : ℝ) ∈ U := by
    change (x - (0 : ℝ) • b)⁺ ≠ 0
    rw [zero_smul, sub_zero, posPart_eq_self.mpr hx0]
    exact fun h0 ↦ hno_smul 0 (by rw [h0, zero_smul])
  have h1V : (1 : ℝ) ∈ V := by
    change (x - (1 : ℝ) • b)⁻ ≠ 0
    rw [one_smul, ← neg_sub, negPart_neg, posPart_eq_self.mpr (sub_nonneg.mpr hxb)]
    exact fun h0 ↦ hno_smul 1 (by rw [one_smul]; exact (sub_eq_zero.mp h0).symm)
  by_cases hcov : Icc (0 : ℝ) 1 ⊆ U ∪ V
  · obtain ⟨t, htIcc, htU, htV⟩ :=
      (isConnected_Icc zero_le_one).isPreconnected U V hU_open hV_open hcov
        ⟨0, left_mem_Icc.mpr zero_le_one, h0U⟩ ⟨1, right_mem_Icc.mpr zero_le_one, h1V⟩
    let p : E := (x - t • b)⁺
    let q : E := (x - t • b)⁻
    have hpq_sum : p + q ≤ 2 • b := by
      rw [posPart_add_negPart]
      calc |x - t • b| = |x + -(t • b)| := by rw [sub_eq_add_neg]
        _ ≤ |x| + |-(t • b)| := abs_add_le x (-(t • b))
        _ = x + t • b := by
          rw [abs_neg, abs_of_nonneg hx0, abs_of_nonneg (smul_nonneg htIcc.1 hb.le)]
        _ ≤ b + 1 • b := add_le_add hxb (smul_le_smul_of_nonneg_right htIcc.2 hb.le)
        _ = 2 • b := by rw [one_smul, two_nsmul]
    refine ⟨(2 : ℝ)⁻¹ • p, (2 : ℝ)⁻¹ • q,
      lt_of_le_of_ne (smul_nonneg (by positivity) (posPart_nonneg _))
        (fun h ↦ htU ((smul_eq_zero.mp h.symm).resolve_left (by norm_num))),
      lt_of_le_of_ne (smul_nonneg (by positivity) (negPart_nonneg _))
        (fun h ↦ htV ((smul_eq_zero.mp h.symm).resolve_left (by norm_num))),
      VectorLattice.disjoint_smul_left _
        (VectorLattice.disjoint_smul_right _ (VectorLattice.disjoint_posPart_negPart _)), ?_⟩
    rw [← smul_add]
    calc (2 : ℝ)⁻¹ • (p + q) ≤ (2 : ℝ)⁻¹ • ((2 : ℝ) • b) :=
          smul_le_smul_of_nonneg_left (hpq_sum.trans_eq (Nat.cast_smul_eq_nsmul ℝ 2 b).symm)
            (by positivity)
      _ = b := by rw [smul_smul]; norm_num
  · exfalso
    obtain ⟨t, -, htUV⟩ := not_subset.mp hcov
    dsimp only [U, V] at htUV; rw [mem_union, not_or] at htUV
    change ¬ ((x - t • b)⁺ ≠ 0) ∧ ¬ ((x - t • b)⁻ ≠ 0) at htUV
    rw [not_not, not_not] at htUV
    exact hno_smul t (sub_eq_zero.mp ((posPart_sub_negPart (x - t • b)).symm.trans
      (by rw [htUV.1, htUV.2, sub_zero])))

private lemma exists_disjoint_pos_seq_of_atomless_below {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] {z : E} (hz : 0 < z)
    (hatomless : ∀ e : E, 0 < e → e ≤ z → ¬ IsOrderAtomPos e) :
    ∃ x : ℕ → E, (∀ n, 0 < x n) ∧ IsDisjointSeq x := by
  let S := {p : E × E // 0 < p.2 ∧ p.2 ≤ z}
  have step : ∀ s : S, ∃ s' : S, 0 < s'.1.1 ∧ VectorLattice.Disjoint s'.1.1 s'.1.2 ∧
      s'.1.1 ≤ s.1.2 ∧ s'.1.2 ≤ s.1.2 := by
    rintro ⟨⟨_, b⟩, hb, hbz⟩
    obtain ⟨a₁, a₂, ha₁, ha₂, hdisj, hsum⟩ :=
      exists_split_of_not_isOrderAtomPos hb (hatomless b hb hbz)
    exact ⟨⟨⟨a₁, a₂⟩, ha₂, (le_add_of_nonneg_left ha₁.le).trans (hsum.trans hbz)⟩,
      ha₁, hdisj, (le_add_of_nonneg_right ha₂.le).trans hsum,
      (le_add_of_nonneg_left ha₁.le).trans hsum⟩
  let P : ℕ → S := fun n ↦ Nat.rec ⟨⟨z, z⟩, hz, le_rfl⟩ (fun _ ih ↦ Classical.choose (step ih)) n
  let a : ℕ → E := fun n ↦ (P (n + 1)).1.1
  have hb_mono : ∀ m n, m ≤ n → (P n).1.2 ≤ (P m).1.2 := by
    intro m n hmn; induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact (Classical.choose_spec (step (P k))).2.2.2.trans ih
  refine ⟨a, fun n ↦ (Classical.choose_spec (step (P n))).1,
    isDisjointSeq_iff.mpr fun m n hmn ↦ ?_⟩
  suffices hlt : ∀ i j, i < j → VectorLattice.Disjoint (a i) (a j) by
    rcases lt_or_gt_of_ne hmn with h | h
    · exact hlt m n h
    · exact (hlt n m h).symm
  intro i j hij
  have ha_pos : ∀ k, 0 < a k := fun k ↦ (Classical.choose_spec (step (P k))).1
  have hle : |a j| ≤ |(P (i + 1)).1.2| := by
    rw [abs_of_nonneg (ha_pos j).le, abs_of_nonneg (P (i + 1)).2.1.le]
    exact ((Classical.choose_spec (step (P j))).2.2.1).trans
      (hb_mono (i + 1) j (Nat.succ_le_of_lt hij))
  exact VectorLattice.disjoint_of_abs_le_right hle (Classical.choose_spec (step (P i))).2.1

private lemma exists_sub_smul_disjoint_of_isOrderAtomPos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] {e z : E} (he : IsOrderAtomPos e) (hz : 0 ≤ z) :
    ∃ (c : ℝ) (z' : E), 0 ≤ z' ∧ z' ≤ z ∧ VectorLattice.Disjoint z' e ∧ z = z' + c • e := by
  by_cases hneg : ∀ t : ℝ, 0 < t → (z - t • e)⁻ = 0
  · exfalso
    have henorm : 0 < ‖e‖ := norm_pos_iff.mpr he.1.ne'
    obtain ⟨n, hn⟩ := exists_nat_gt (‖z‖ / ‖e‖)
    have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have h0 : (z - (n + 1 : ℝ) • e)⁻ = (0 : E) := hneg (n + 1 : ℝ) hn1_pos
    have hnorm := norm_le_norm_of_nonneg_of_le (smul_nonneg hn1_pos.le he.1.le)
      (sub_nonneg.mp (negPart_eq_zero.mp h0))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hn1_pos] at hnorm
    have h1 : ‖z‖ < (n : ℝ) * ‖e‖ := (div_lt_iff₀ henorm).mp hn
    nlinarith
  · push Not at hneg
    obtain ⟨t, ht, hne⟩ := hneg
    let b : E := (z - t • e)⁻
    have hb_pos : 0 < b := lt_of_le_of_ne (negPart_nonneg _) hne.symm
    have hb_le : b ≤ t • e := by
      have h1 : b = (t • e - z)⁺ := by
        change (z - t • e)⁻ = (t • e - z)⁺; rw [← neg_sub, negPart_neg]
      rw [h1]; exact sup_le (sub_le_self (t • e) hz) (smul_nonneg ht.le he.1.le)
    have htb_le : t⁻¹ • b ≤ e := by
      have := smul_le_smul_of_nonneg_left hb_le (inv_nonneg.mpr ht.le)
      rwa [smul_smul, inv_mul_cancel₀ ht.ne', one_smul] at this
    obtain ⟨α, hα⟩ := he.2 (t⁻¹ • b) (smul_nonneg (inv_nonneg.mpr ht.le) hb_pos.le) htb_le
    have hb_eq : b = (t * α) • e := by
      have := congrArg (fun w : E ↦ t • w) hα
      rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, smul_smul] at this
    have htα : t * α ≠ 0 := fun h0 ↦ hb_pos.ne' (by rw [hb_eq, h0, zero_smul])
    let z' : E := (z - t • e)⁺
    refine ⟨t - t * α, z', posPart_nonneg _,
      sup_le (sub_le_self z (smul_nonneg ht.le he.1.le)) hz, ?_, ?_⟩
    · have hdisj : VectorLattice.Disjoint z' b := VectorLattice.disjoint_posPart_negPart (z - t • e)
      rw [hb_eq] at hdisj
      have hsmul := VectorLattice.disjoint_smul_right (t * α)⁻¹ hdisj
      rwa [smul_smul, inv_mul_cancel₀ htα, one_smul] at hsmul
    · have hdecomp : z - t • e = z' - b := (posPart_sub_negPart (z - t • e)).symm
      rw [hb_eq] at hdecomp
      calc z = (z - t • e) + t • e := (sub_add_cancel z (t • e)).symm
        _ = (z' - (t * α) • e) + t • e := by rw [hdecomp]
        _ = z' + (t - t * α) • e := by rw [sub_smul]; abel

private lemma disjoint_sum_finset {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [PosSMulMono ℝ E] {z : E} (s : Finset E) (c : E → ℝ)
    (hdisj : ∀ e ∈ s, VectorLattice.Disjoint z e) :
    VectorLattice.Disjoint z (∑ e ∈ s, c e • e) := by
  induction s using Finset.cons_induction_on with
  | empty => simp [VectorLattice.disjoint_iff]
  | @cons a t ha ih =>
    rw [Finset.sum_cons]
    exact VectorLattice.disjoint_add_right
      (VectorLattice.disjoint_smul_right _ (hdisj a (Finset.mem_cons_self a t)))
      (ih fun e he ↦ hdisj e (Finset.mem_cons_of_mem he))

private lemma exists_finset_atom_decomp {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    (s : Finset E) (hatom : ∀ e ∈ s, IsOrderAtomPos e) (z : E) (hz : 0 ≤ z) :
    ∃ (z' : E) (c : E → ℝ), 0 ≤ z' ∧ (∀ e ∈ s, VectorLattice.Disjoint z' e) ∧
      z = z' + ∑ e ∈ s, c e • e := by
  classical
  induction s using Finset.cons_induction_on generalizing z with
  | empty => exact ⟨z, 0, hz, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
  | @cons a s ha ih =>
    obtain ⟨clast, z₁, hz₁, _, hdisj_a, hz_eq⟩ :=
      exists_sub_smul_disjoint_of_isOrderAtomPos (hatom a (Finset.mem_cons_self a s)) hz
    obtain ⟨z', c', hz', hdisj_s, hz₁_eq⟩ :=
      ih (fun e he ↦ hatom e (Finset.mem_cons_of_mem he)) z₁ hz₁
    have hz'_le_z₁ : z' ≤ z₁ := by
      let w : E := ∑ e ∈ s, c' e • e
      have habs : |z'| ⊓ |w| = 0 := disjoint_sum_finset s c' hdisj_s
      have hneg_le : -w ≤ z' := neg_le_iff_add_nonneg.mpr (hz₁_eq ▸ hz₁)
      have hle0 : -w ≤ 0 := by
        calc -w = z' ⊓ (-w) := (inf_eq_right.mpr hneg_le).symm
          _ ≤ |z'| ⊓ |w| := inf_le_inf (le_abs_self z') (neg_le_abs w)
          _ = 0 := habs
      calc z' ≤ z' + w := le_add_of_nonneg_right (neg_nonpos.mp hle0)
        _ = z₁ := hz₁_eq.symm
    refine ⟨z', Function.update c' a clast, hz', fun e he ↦ ?_, ?_⟩
    · rcases Finset.mem_cons.mp he with rfl | hes
      · have habs : |z'| ≤ |z₁| := by rw [abs_of_nonneg hz', abs_of_nonneg hz₁]; exact hz'_le_z₁
        exact VectorLattice.disjoint_of_abs_le_left habs hdisj_a
      · exact hdisj_s e hes
    · rw [Finset.sum_cons, Function.update_self, hz_eq, hz₁_eq]
      have hsum_eq : ∑ e ∈ s, Function.update c' a clast e • e = ∑ e ∈ s, c' e • e :=
        Finset.sum_congr rfl fun e he ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem he ha)]
      rw [hsum_eq]; abel

/-- Every infinite-dimensional normed vector lattice contains a disjoint normalized sequence in its
positive cone (Section 2.2 remark). -/
theorem exists_disjointSeq_nonneg_norm_eq_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] (hdim : ¬ FiniteDimensional ℝ E) :
    ∃ x : ℕ → E, IsDisjointSeq x ∧ (∀ n, 0 ≤ x n) ∧ (∀ n, ‖x n‖ = 1) := by
  suffices hpos : ∃ y : ℕ → E, (∀ n, 0 < y n) ∧ IsDisjointSeq y by
    obtain ⟨y, hy_pos, hy_disj⟩ := hpos
    refine ⟨fun n ↦ ‖y n‖⁻¹ • y n,
      isDisjointSeq_iff.mpr fun m n hmn ↦ VectorLattice.disjoint_smul_left _
        (VectorLattice.disjoint_smul_right _ ((isDisjointSeq_iff.mp hy_disj) hmn)),
      fun n ↦ smul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hy_pos n).le, fun n ↦ ?_⟩
    have hnorm : ‖y n‖ ≠ 0 := (norm_pos_iff.mpr (hy_pos n).ne').ne'
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hy_pos n).ne')),
      inv_mul_cancel₀ hnorm]
  by_cases hatom : ∃ z : E, 0 < z ∧ ∀ e : E, 0 < e → e ≤ z → ¬ IsOrderAtomPos e
  · obtain ⟨z, hz, hatomless⟩ := hatom
    exact exists_disjoint_pos_seq_of_atomless_below hz hatomless
  · have hatom' : ∀ z : E, 0 < z → ∃ e : E, IsOrderAtomPos e ∧ e ≤ z := by
      intro z hz; by_contra h; apply hatom; refine ⟨z, hz, fun e _ hez ha ↦ h ⟨e, ha, hez⟩⟩
    by_contra hno
    classical
    have hex_max : ∃ s : Finset E, (∀ e ∈ s, IsOrderAtomPos e) ∧
        (∀ z : E, 0 ≤ z → (∀ e ∈ s, VectorLattice.Disjoint z e) → z = 0) := by
      by_contra hno_max; push Not at hno_max
      let Q := {s : Finset E // ∀ e ∈ s, IsOrderAtomPos e}
      have step : ∀ q : Q, ∃ a : E, IsOrderAtomPos a ∧ ∀ e ∈ q.1, VectorLattice.Disjoint a e := by
        rintro ⟨s, hat⟩
        obtain ⟨z, hz0, hz_disj, hzne⟩ := hno_max s hat
        obtain ⟨a, ha_atom, haz⟩ := hatom' z (lt_of_le_of_ne hz0 hzne.symm)
        refine ⟨a, ha_atom, fun e he ↦ ?_⟩
        have habs : |a| ≤ |z| := by rw [abs_of_nonneg ha_atom.1.le, abs_of_nonneg hz0]; exact haz
        exact VectorLattice.disjoint_of_abs_le_left habs (hz_disj e he)
      let seqQ : ℕ → Q := fun n ↦ Nat.rec ⟨∅, by simp⟩
        (fun _ ih ↦ ⟨insert (Classical.choose (step ih)) ih.1,
          fun e he ↦ (Finset.mem_insert.mp he).elim
            (fun h ↦ h ▸ (Classical.choose_spec (step ih)).1) (ih.2 e)⟩) n
      let y : ℕ → E := fun n ↦ Classical.choose (step (seqQ n))
      have hy_mem : ∀ m n, m < n → y m ∈ (seqQ n).1 := by
        intro m n hmn; induction hmn with
        | refl => exact Finset.mem_insert_self _ _
        | @step _ _ ih => exact Finset.mem_insert_of_mem ih
      refine hno ⟨y, fun n ↦ (Classical.choose_spec (step (seqQ n))).1.1,
        isDisjointSeq_iff.mpr fun m n hmn ↦ ?_⟩
      rcases lt_or_gt_of_ne hmn with h | h
      · exact ((Classical.choose_spec (step (seqQ n))).2 (y m) (hy_mem m n h)).symm
      · exact (Classical.choose_spec (step (seqQ m))).2 (y n) (hy_mem n m h)
    obtain ⟨s, hatom_s, hmax_s⟩ := hex_max
    apply hdim
    have hspan : Submodule.span ℝ (s : Set E) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have hnonneg_mem : ∀ z : E, 0 ≤ z → z ∈ Submodule.span ℝ (s : Set E) := by
        intro z hz
        obtain ⟨z', c, hz', hz'_disj, hz_eq⟩ := exists_finset_atom_decomp s hatom_s z hz
        rw [hz_eq, hmax_s z' hz' hz'_disj, zero_add]
        exact sum_mem fun e he ↦ Submodule.smul_mem _ _ (Submodule.subset_span he)
      rw [← posPart_sub_negPart x]
      exact Submodule.sub_mem _ (hnonneg_mem x⁺ (posPart_nonneg x))
        (hnonneg_mem x⁻ (negPart_nonneg x))
    have htop : Module.Finite ℝ (⊤ : Submodule ℝ E) := Module.Finite.iff_fg.mpr ⟨s, hspan⟩
    exact Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule ℝ E) rfl)

end InfiniteDimDisjoint

section SharedImageHelpers

private lemma image_subset_smul_image_closedBall {E Y : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : E →L[ℝ] Y) {D : Set E} (hDbdd : Bornology.IsBounded D) :
    ∃ R : ℝ, 0 < R ∧ T '' D ⊆ R • (T '' Metric.closedBall 0 1) := by
  obtain ⟨R₀, hR₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hDbdd
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  refine ⟨R, hR, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxR := Metric.closedBall_subset_closedBall (le_max_left R₀ 1) (hR₀ hx)
  rw [Metric.mem_closedBall, dist_zero_right] at hxR
  refine ⟨T (R⁻¹ • x), mem_image_of_mem T ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left hxR (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  · dsimp only; rw [map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

end SharedImageHelpers

section DCompactDefs

variable {E Y : Type*}
  [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `T : E →L[ℝ] Y` is *d-compact* (`d-K(E, Y)`) if `T '' D` is relatively compact for every
disjoint bounded `D ⊆ E`. -/
def IsDCompact (T : E →L[ℝ] Y) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → IsCompact (_root_.closure (T '' D))

lemma isDCompact_def (T : E →L[ℝ] Y) :
    IsDCompact T ↔ ∀ D : Set E, IsDisjointBounded D → IsCompact (_root_.closure (T '' D)) :=
  Iff.rfl

@[simp, grind =] lemma isDCompact_iff {T : E →L[ℝ] Y} :
    IsDCompact T ↔ ∀ D : Set E, IsDisjointBounded D → IsCompact (_root_.closure (T '' D)) :=
  Iff.rfl

/-- `T : E →L[ℝ] Y` is *σd-compact* (`σd-K(E, Y)`) if `T '' D` is relatively compact for every
countable disjoint bounded `D ⊆ E`. -/
def IsSigmaDCompact (T : E →L[ℝ] Y) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → D.Countable → IsCompact (_root_.closure (T '' D))

lemma isSigmaDCompact_def (T : E →L[ℝ] Y) :
    IsSigmaDCompact T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsCompact (_root_.closure (T '' D)) :=
  Iff.rfl

@[simp, grind =] lemma isSigmaDCompact_iff {T : E →L[ℝ] Y} :
    IsSigmaDCompact T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsCompact (_root_.closure (T '' D)) :=
  Iff.rfl

theorem IsDCompact.isSigmaDCompact {T : E →L[ℝ] Y} (hT : IsDCompact T) :
    IsSigmaDCompact T := fun D hD _ ↦ hT D hD

theorem isDCompact_of_isCompactOperator {T : E →L[ℝ] Y} (hT : IsCompactOperator T) :
    IsDCompact T := by
  intro D hD
  obtain ⟨R, _, hsub⟩ := image_subset_smul_image_closedBall T hD.isBounded
  have hc := (isCompactOperator_iff_isCompact_closure_image_closedBall
    (T : E →ₗ[ℝ] Y) zero_lt_one).mp hT
  have hsmul : IsCompact ((fun y : Y ↦ R • y) '' _root_.closure (T '' Metric.closedBall 0 1)) :=
    hc.image (continuous_const_smul R)
  have hcl : IsCompact (_root_.closure (R • (T '' Metric.closedBall 0 1))) :=
    hsmul.of_isClosed_subset isClosed_closure (closure_minimal
      (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, subset_closure hy, rfl⟩) hsmul.isClosed)
  exact hcl.of_isClosed_subset isClosed_closure (closure_minimal (hsub.trans subset_closure)
    hcl.isClosed)

end DCompactDefs

section DCompactFiniteDim

/-- On a normed vector lattice `E`, `ContinuousLinearMap.id ℝ E` is d-compact iff `E` is
finite-dimensional (Section 2.2 remark). -/
theorem isDCompact_id_iff_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] :
    IsDCompact (ContinuousLinearMap.id ℝ E) ↔ FiniteDimensional ℝ E := by
  constructor
  · intro hid
    by_contra hdim
    obtain ⟨x, hx_disj, hx_nonneg, hx_norm⟩ := exists_disjointSeq_nonneg_norm_eq_one hdim
    have hD : IsDisjointBounded (Set.range x) :=
      isDisjointBounded_iff.mpr ⟨hx_disj.range, isBounded_iff_forall_norm_le.mpr
        ⟨1, by rintro _ ⟨n, rfl⟩; exact (hx_norm n).le⟩⟩
    have hcomp : IsCompact (_root_.closure (Set.range x)) := by simpa using hid (Set.range x) hD
    obtain ⟨_, _, φ, hφ, hlim⟩ := hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self n)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
    have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
    rw [Function.comp_apply, Function.comp_apply, dist_eq_norm] at hlt
    have hdisj : VectorLattice.Disjoint (x (φ N)) (x (φ (N + 1))) :=
      (isDisjointSeq_iff.mp hx_disj) (hφ.injective.ne (Nat.ne_of_lt (Nat.lt_succ_self N)))
    have hge : (1 : ℝ) ≤ ‖x (φ N) - x (φ (N + 1))‖ := by
      calc (1 : ℝ) = ‖x (φ N)‖ := (hx_norm (φ N)).symm
        _ ≤ ‖x (φ N) + x (φ (N + 1))‖ :=
            norm_le_norm_of_nonneg_of_le (hx_nonneg _) (le_add_of_nonneg_right (hx_nonneg _))
        _ = ‖|x (φ N) + x (φ (N + 1))|‖ := (norm_abs_eq_norm _).symm
        _ = ‖|x (φ N) - x (φ (N + 1))|‖ := by
            rw [VectorLattice.abs_add_eq_of_disjoint hdisj,
              VectorLattice.abs_sub_eq_of_disjoint hdisj]
        _ = ‖x (φ N) - x (φ (N + 1))‖ := norm_abs_eq_norm _
    linarith
  · intro hdim D hD
    have _ : FiniteDimensional ℝ E := hdim
    have _ : ProperSpace E := FiniteDimensional.proper ℝ E
    simpa using hD.isBounded.isCompact_closure

theorem forall_isDCompact_iff_finiteDimensional {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] :
    (∀ T : E →L[ℝ] E, IsDCompact T) ↔ FiniteDimensional ℝ E :=
  ⟨fun h ↦ isDCompact_id_iff_finiteDimensional.mp (h (ContinuousLinearMap.id ℝ E)),
   fun hdim T _ hD ↦
     have _ : FiniteDimensional ℝ E := hdim
     have _ : ProperSpace E := FiniteDimensional.proper ℝ E
     (T.lipschitzWith.isBounded_image hD.isBounded).isCompact_closure⟩

end DCompactFiniteDim

section ReductionHelpers

private lemma isDisjointBounded_of_pairwiseDisjoint_norm_one {E : Type*}
    [SeminormedAddCommGroup E] [Lattice E] {D : Set E} (hD : IsPairwiseDisjoint D)
    (hnorm : ∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) : IsDisjointBounded D :=
  isDisjointBounded_iff.mpr ⟨hD, isBounded_iff_forall_norm_le.mpr ⟨1, fun x hx ↦ (hnorm x hx).2.le⟩⟩

private lemma normalize_part_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E]
    {D₀ : Set E} (hD₀ : IsPairwiseDisjoint D₀) (hnonneg : ∀ z ∈ D₀, 0 ≤ z)
    (hne0 : ∀ z ∈ D₀, z ≠ 0) :
    IsPairwiseDisjoint ((fun z : E ↦ ‖z‖⁻¹ • z) '' D₀) ∧
      ∀ w ∈ (fun z : E ↦ ‖z‖⁻¹ • z) '' D₀, 0 ≤ w ∧ ‖w‖ = 1 := by
  refine ⟨?_, ?_⟩
  · rw [isPairwiseDisjoint_iff] at hD₀ ⊢
    rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩ hne
    exact VectorLattice.disjoint_smul_left _ (VectorLattice.disjoint_smul_right _
      (hD₀ hz₁ hz₂ fun h ↦ hne (congrArg (fun z : E ↦ ‖z‖⁻¹ • z) h)))
  · rintro _ ⟨z, hz, rfl⟩
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr (hne0 z hz)
    refine ⟨smul_nonneg (inv_nonneg.mpr hpos.le) (hnonneg z hz), ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']

private lemma d_hull_reduction {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Set Y → Prop) (hzero : P ({0} : Set Y))
    (hunion : ∀ {A B : Set Y}, P A → P B → P (A ∪ B))
    (hadd : ∀ {A B : Set Y}, P A → P B → P (A + B))
    (habsConv : ∀ {A : Set Y}, P A → P (closedAbsConvexHull ℝ A))
    (hsub : ∀ {A B : Set Y}, A ⊆ B → P B → P A)
    (hsmul : ∀ (r : ℝ) {A : Set Y}, P A → P (r • A)) (T : E →L[ℝ] Y)
    (hpos : ∀ N : Set E, IsPairwiseDisjoint N → (∀ x ∈ N, 0 ≤ x ∧ ‖x‖ = 1) → P (T '' N))
    {D : Set E} (hD : IsDisjointBounded D) : P (T '' D) := by
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hD.isBounded
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  let D' : Set E := (fun x ↦ R⁻¹ • x) '' D
  have hD'_disj : IsPairwiseDisjoint D' := by
    rw [isPairwiseDisjoint_iff]
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ hne
    exact VectorLattice.disjoint_smul_left R⁻¹ (VectorLattice.disjoint_smul_right R⁻¹
      ((isPairwiseDisjoint_iff.mp hD.isPairwiseDisjoint) hx hy fun h ↦ hne (congrArg _ h)))
  have hD'_norm : ∀ x ∈ D', ‖x‖ ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact (mul_le_mul_of_nonneg_left ((hR₀ x hx).trans (le_max_left R₀ 1))
      (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
  let D₁ : Set E := {z : E | ∃ x ∈ D', z = x⁺ ∧ x⁺ ≠ 0}
  let D₂ : Set E := {z : E | ∃ x ∈ D', z = x⁻ ∧ x⁻ ≠ 0}
  let N₁ : Set E := (fun z : E ↦ ‖z‖⁻¹ • z) '' D₁
  let N₂ : Set E := (fun z : E ↦ ‖z‖⁻¹ • z) '' D₂
  obtain ⟨hN₁_disj, hN₁_norm⟩ := normalize_part_props (D₀ := D₁)
    (hD'_disj.posPart_image.subset (by rintro _ ⟨x, hx, rfl, _⟩; exact ⟨x, hx, rfl⟩))
    (by rintro _ ⟨x, _, rfl, _⟩; exact posPart_nonneg x)
    (by rintro _ ⟨x, _, rfl, h⟩; exact h)
  obtain ⟨hN₂_disj, hN₂_norm⟩ := normalize_part_props (D₀ := D₂)
    (hD'_disj.negPart_image.subset (by rintro _ ⟨x, hx, rfl, _⟩; exact ⟨x, hx, rfl⟩))
    (by rintro _ ⟨x, _, rfl, _⟩; exact negPart_nonneg x)
    (by rintro _ ⟨x, _, rfl, h⟩; exact h)
  have hbal : ∀ S : Set Y, Balanced ℝ (closedAbsConvexHull ℝ S) := fun S ↦ by
    rw [closedAbsConvexHull_eq_closure_absConvexHull]
    exact (balanced_absConvexHull (𝕜 := ℝ)).closure
  let K₁ : Set Y := closedAbsConvexHull ℝ (T '' N₁)
  let K₂ : Set Y := closedAbsConvexHull ℝ (T '' N₂)
  have hD'_sub : T '' D' ⊆ (K₁ ∪ {0}) + (K₂ ∪ {0}) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ ≤ 1 := hD'_norm x hx
    have hxp : T x⁺ ∈ K₁ ∪ {0} := by
      by_cases hp0 : x⁺ = 0
      · exact Or.inr (by simp [hp0])
      · left
        have hTw : T (‖x⁺‖⁻¹ • x⁺) ∈ K₁ :=
          subset_closedAbsConvexHull (mem_image_of_mem T ⟨x⁺, ⟨x, hx, rfl, hp0⟩, rfl⟩)
        have hnorm_le : ‖‖x⁺‖‖ ≤ 1 := by
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact ((norm_le_norm_of_nonneg_of_le (posPart_nonneg x)
            (sup_le (le_abs_self x) (abs_nonneg x))).trans_eq (norm_abs_eq_norm x)).trans hx1
        have hmem := hbal (T '' N₁) ‖x⁺‖ hnorm_le (smul_mem_smul_set hTw)
        rwa [← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hp0), one_smul] at hmem
    have hxm : -T x⁻ ∈ K₂ ∪ {0} := by
      by_cases hm0 : x⁻ = 0
      · exact Or.inr (by simp [hm0])
      · left
        have hTw : T (‖x⁻‖⁻¹ • x⁻) ∈ K₂ :=
          subset_closedAbsConvexHull (mem_image_of_mem T ⟨x⁻, ⟨x, hx, rfl, hm0⟩, rfl⟩)
        have hnorm_le : ‖-‖x⁻‖‖ ≤ 1 := by
          rw [norm_neg, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          exact ((norm_le_norm_of_nonneg_of_le (negPart_nonneg x)
            (sup_le (neg_le_abs x) (abs_nonneg x))).trans_eq (norm_abs_eq_norm x)).trans hx1
        have hmem := hbal (T '' N₂) (-‖x⁻‖) hnorm_le (smul_mem_smul_set hTw)
        rwa [neg_smul, ← map_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hm0),
          one_smul] at hmem
    refine ⟨T x⁺, hxp, -T x⁻, hxm, ?_⟩
    dsimp only; rw [← sub_eq_add_neg, ← map_sub, posPart_sub_negPart]
  have hPD' : P (T '' D') := hsub hD'_sub
    (hadd (hunion (habsConv (hpos N₁ hN₁_disj hN₁_norm)) hzero)
      (hunion (habsConv (hpos N₂ hN₂_disj hN₂_norm)) hzero))
  have hTD_sub : T '' D ⊆ R • (T '' D') := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨T (R⁻¹ • x), mem_image_of_mem T ⟨x, hx, rfl⟩, ?_⟩
    dsimp only; rw [map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
  exact hsub hTD_sub (hsmul R hPD')

private lemma tendstoUniformlyZeroOn_of_countable_subset {E Y Z : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    [SeminormedAddCommGroup Z] (T : E →L[ℝ] Y) (g : ℕ → Y → Z) (D : Set E)
    (hcount : ∀ D₀ : Set E, D₀ ⊆ D → D₀.Countable → TendstoUniformlyZeroOn g (T '' D₀)) :
    TendstoUniformlyZeroOn g (T '' D) := by
  by_contra hnot; rw [tendstoUniformlyZeroOn_iff] at hnot; push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  have hstep : ∀ N : ℕ, ∃ p : ℕ × E, N ≤ p.1 ∧ p.2 ∈ D ∧ ε ≤ ‖g p.1 (T p.2)‖ := fun N ↦
    let ⟨n, hn, _, ⟨x, hx, rfl⟩, hge⟩ := hex N; ⟨⟨n, x⟩, hn, hx, hge⟩
  let seq : ℕ → ℕ × E := fun k ↦
    Nat.rec (Classical.choose (hstep 0)) (fun _ ih ↦ Classical.choose (hstep (ih.1 + 1))) k
  let φ : ℕ → ℕ := fun k ↦ (seq k).1
  let d : ℕ → E := fun k ↦ (seq k).2
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (Classical.choose_spec (hstep ((seq k).1 + 1))).1
  have hd_mem : ∀ k, d k ∈ D := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0)).2.1
    | succ k => exact (Classical.choose_spec (hstep ((seq k).1 + 1))).2.1
  have hd_ge : ∀ k, ε ≤ ‖g (φ k) (T (d k))‖ := fun k ↦ by
    cases k with
    | zero => exact (Classical.choose_spec (hstep 0)).2.2
    | succ k => exact (Classical.choose_spec (hstep ((seq k).1 + 1))).2.2
  obtain ⟨N, hN⟩ := tendstoUniformlyZeroOn_iff.mp
    (hcount (Set.range d) (range_subset_iff.mpr hd_mem) (countable_range d)) ε hε
  exact (hd_ge N).not_gt
    (hN (φ N) (hφ_mono.id_le N) (T (d N)) (mem_image_of_mem T (mem_range_self N)))

private lemma d_symmHull_tfae {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (P : Set Y → Prop) (hzero : P ({0} : Set Y))
    (hunion : ∀ {A B : Set Y}, P A → P B → P (A ∪ B))
    (hadd : ∀ {A B : Set Y}, P A → P B → P (A + B))
    (hconv : ∀ {A : Set Y}, P A → P (_root_.closure (convexHull ℝ (A ∪ -A))))
    (hsub : ∀ {A B : Set Y}, A ⊆ B → P B → P A)
    (hsmul : ∀ (r : ℝ) {A : Set Y}, P A → P (r • A))
    (hcount : ∀ (T : E →L[ℝ] Y) (D : Set E), IsPairwiseDisjoint D → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
      (∀ D₀ : Set E, D₀ ⊆ D → D₀.Countable → P (T '' D₀)) → P (T '' D))
    (T : E →L[ℝ] Y) :
    List.TFAE [
      ∀ D : Set E, IsDisjointBounded D → P (T '' D),
      ∀ D : Set E, IsPairwiseDisjoint D → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) → P (T '' D),
      ∀ D : Set E, IsDisjointBounded D → D.Countable → P (T '' D),
      ∀ D : Set E, IsPairwiseDisjoint D → D.Countable → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) → P (T '' D)
    ] := by
  tfae_have 1 → 2 := fun hT D hD hnorm ↦
    hT D (isDisjointBounded_of_pairwiseDisjoint_norm_one hD hnorm)
  tfae_have 1 → 3 := fun hT D hD _ ↦ hT D hD
  tfae_have 3 → 4 := fun hT D hD hc hnorm ↦
    hT D (isDisjointBounded_of_pairwiseDisjoint_norm_one hD hnorm) hc
  tfae_have 2 → 1 := fun h2 D hD ↦ d_hull_reduction P hzero hunion hadd
    (fun hA ↦ by
      rw [closedAbsConvexHull_eq_closure_absConvexHull, ← convexHull_union_neg_eq_absConvexHull]
      exact hconv hA)
    hsub hsmul T h2 hD
  tfae_have 4 → 2 := fun h4 D hD hnorm ↦
    hcount T D hD hnorm fun D₀ hsubD hc ↦ h4 D₀ (hD.subset hsubD) hc fun x hx ↦ hnorm x (hsubD hx)
  tfae_finish

end ReductionHelpers

section Proposition2

/-- **Proposition 2**: Sequential and countable characterizations of
d-compact operators `T : E →L[ℝ] Y` from a normed Riesz space into a Banach space. -/
theorem isDCompact_tfae {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : E →L[ℝ] Y) :
    List.TFAE [
      IsDCompact T,
      ∀ D : Set E, IsPairwiseDisjoint D → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsCompact (_root_.closure (T '' D)),
      IsSigmaDCompact T,
      ∀ D : Set E, IsPairwiseDisjoint D → D.Countable → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsCompact (_root_.closure (T '' D))
    ] := by
  tfae_have 1 → 2 := fun hT D hD hnorm ↦
    hT D (isDisjointBounded_of_pairwiseDisjoint_norm_one hD hnorm)
  tfae_have 1 → 3 := fun hT ↦ hT.isSigmaDCompact
  tfae_have 3 → 4 := fun hT D hD hc hnorm ↦
    hT D (isDisjointBounded_of_pairwiseDisjoint_norm_one hD hnorm) hc
  tfae_have 2 → 1 := fun h2 D hD ↦ d_hull_reduction (fun A : Set Y ↦ IsCompact (_root_.closure A))
    (by simp) (fun hA hB ↦ by rw [closure_union]; exact hA.union hB)
    (fun hA hB ↦ (hA.add hB).of_isClosed_subset isClosed_closure
      (closure_minimal (add_subset_add subset_closure subset_closure) (hA.add hB).isClosed))
    (fun hA ↦ (isCompact_closedAbsConvexHull_of_totallyBounded
      (hA.totallyBounded.subset subset_closure)).of_isClosed_subset isClosed_closure
        (by rw [isClosed_closedAbsConvexHull.closure_eq]))
    (fun hsub hB ↦ hB.of_isClosed_subset isClosed_closure (closure_mono hsub))
    (fun r _ hA ↦ (IsCompact.image hA (continuous_const_smul r)).of_isClosed_subset isClosed_closure
      (closure_minimal (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, subset_closure hy, rfl⟩)
        (IsCompact.image hA (continuous_const_smul r)).isClosed)) T h2 hD
  tfae_have 4 → 2 := by
    intro h4 D hD hnorm
    refine IsSeqCompact.isCompact fun u hu ↦ ?_
    have hex : ∀ n : ℕ, ∃ x : E, x ∈ D ∧ dist (u n) (T x) < (1 : ℝ) / (n + 1) := fun n ↦
      let ⟨_, ⟨x, hx, rfl⟩, hdist⟩ :=
        Metric.mem_closure_iff.mp (hu n) ((1 : ℝ) / (n + 1)) (by positivity)
      ⟨x, hx, hdist⟩
    choose x hxD hxdist using hex
    have hcomp0 : IsCompact (_root_.closure (T '' Set.range x)) :=
      h4 (Set.range x) (hD.subset (range_subset_iff.mpr hxD)) (countable_range x)
        (by rintro _ ⟨n, rfl⟩; exact hnorm (x n) (hxD n))
    obtain ⟨a, ha, φ, hφ, hlim⟩ :=
      hcomp0.isSeqCompact fun n ↦ subset_closure (mem_image_of_mem T (mem_range_self n))
    refine ⟨a, closure_mono (image_mono (range_subset_iff.mpr hxD)) ha, φ, hφ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    change Tendsto (fun n ↦ dist (u (φ n)) a) atTop (nhds 0)
    refine squeeze_zero (g := fun n ↦ (1 : ℝ) / (φ n + 1) + dist (T (x (φ n))) a)
      (fun _ ↦ dist_nonneg)
      (fun n ↦ (dist_triangle (u (φ n)) (T (x (φ n))) a).trans
        (add_le_add_left (hxdist (φ n)).le _)) ?_
    simpa only [Function.comp_apply, zero_add] using (tendsto_one_div_add_atTop_nhds_zero_nat.comp
      hφ.tendsto_atTop).add hlim
  tfae_finish

end Proposition2

section SubseqExtraction

/-- Pigeonhole subsequence extraction: any sequence with finite range admits a constant strictly
monotone subsequence. -/
theorem exists_strictMono_const_of_finite_range {α : Type*} {x : ℕ → α}
    (hfin : (Set.range x).Finite) :
    ∃ (a : α) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ k, x (φ k) = a := by
  classical
  have _ : Finite (Set.range x) := hfin
  obtain ⟨⟨a, _⟩, hinf⟩ := Finite.exists_infinite_fiber
    (fun n ↦ (⟨x n, mem_range_self n⟩ : Set.range x))
  have hinfSet : {n : ℕ | x n = a}.Infinite := by
    rw [Set.infinite_coe_iff] at hinf
    exact hinf.mono fun n hn ↦ congrArg Subtype.val hn
  have _ : Infinite {n : ℕ | x n = a} := hinfSet.to_subtype
  let e : ℕ ↪o ℕ := Nat.orderEmbeddingOfSet {n : ℕ | x n = a}
  refine ⟨a, e, e.strictMono, fun k ↦ ?_⟩
  have hmem : e k ∈ {n : ℕ | x n = a} := by
    rw [← Nat.orderEmbeddingOfSet_range (s := {n : ℕ | x n = a})]
    exact mem_range_self k
  exact hmem

/-- Any sequence with infinite range admits an injective strictly monotone subsequence. -/
theorem exists_strictMono_injective_of_infinite_range {α : Type*} {x : ℕ → α}
    (hinf : (Set.range x).Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Function.Injective (x ∘ φ) := by
  have hstep : ∀ N : ℕ, ∃ m > N, ∀ j ≤ N, x m ≠ x j := by
    intro N
    obtain ⟨z, ⟨m, rfl⟩, hz⟩ := (hinf.sdiff ((Set.finite_Iic N).image x)).nonempty
    have hne : ∀ j ≤ N, x m ≠ x j := fun j hj h ↦ hz ⟨j, hj, h.symm⟩
    refine ⟨m, ?_, hne⟩
    by_contra hle; push Not at hle; exact hne m hle rfl
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hstep prev)
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hstep (φ k))).1
  refine ⟨φ, hφ_mono, fun i j hij ↦ ?_⟩
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hle : φ i ≤ φ (j - 1) := hφ_mono.monotone (by omega)
    have hne : x (Classical.choose (hstep (φ (j - 1)))) ≠ x (φ i) :=
      (Classical.choose_spec (hstep (φ (j - 1)))).2 (φ i) hle
    have hstep_eq : φ j = Classical.choose (hstep (φ (j - 1))) := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ j)]
    exact absurd (hstep_eq ▸ hij.symm) hne
  · rfl
  · have hle : φ j ≤ φ (i - 1) := hφ_mono.monotone (by omega)
    have hne : x (Classical.choose (hstep (φ (i - 1)))) ≠ x (φ j) :=
      (Classical.choose_spec (hstep (φ (i - 1)))).2 (φ j) hle
    have hstep_eq : φ i = Classical.choose (hstep (φ (i - 1))) := by
      rw [← Nat.sub_add_cancel (by omega : 1 ≤ i)]
    exact absurd (hstep_eq ▸ hij) hne

end SubseqExtraction

section MWeaklyCompact

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A continuous linear operator `T : E →L[ℝ] Y` is *M-weakly compact*
(`\cite[Definition 5.36]{AB1}`) if `‖T x_n‖ → 0` for every disjoint bounded sequence `(x_n)` in
`E`. -/
def IsMWeaklyCompact (T : E →L[ℝ] Y) : Prop :=
  ∀ x : ℕ → E, IsDisjointSeq x → Bornology.IsBounded (Set.range x) →
    Tendsto (fun n ↦ ‖T (x n)‖) atTop (nhds 0)

lemma isMWeaklyCompact_def (T : E →L[ℝ] Y) :
    IsMWeaklyCompact T ↔ ∀ x : ℕ → E, IsDisjointSeq x → Bornology.IsBounded (Set.range x) →
      Tendsto (fun n ↦ ‖T (x n)‖) atTop (nhds 0) := Iff.rfl

@[simp, grind =] lemma isMWeaklyCompact_iff {T : E →L[ℝ] Y} :
    IsMWeaklyCompact T ↔ ∀ x : ℕ → E, IsDisjointSeq x → Bornology.IsBounded (Set.range x) →
      Tendsto (fun n ↦ ‖T (x n)‖) atTop (nhds 0) := Iff.rfl

/-- Every M-weakly compact operator into a Banach space is d-compact (Section 2.2 remark). -/
theorem IsMWeaklyCompact.isDCompact [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [CompleteSpace Y] {T : E →L[ℝ] Y} (hT : IsMWeaklyCompact T) :
    IsDCompact T := by
  refine ((isDCompact_tfae T).out 1 4).mpr fun D hD _ hnorm ↦ ?_
  refine IsSeqCompact.isCompact fun u hu ↦ ?_
  have hex : ∀ n : ℕ, ∃ x : E, x ∈ D ∧ dist (u n) (T x) < (1 : ℝ) / (n + 1) := fun n ↦
    let ⟨_, ⟨x, hx, rfl⟩, hdist⟩ :=
      Metric.mem_closure_iff.mp (hu n) ((1 : ℝ) / (n + 1)) (by positivity)
    ⟨x, hx, hdist⟩
  choose x hxD hxdist using hex
  by_cases hfin : (Set.range x).Finite
  · obtain ⟨a, φ, hφ, hconst⟩ := exists_strictMono_const_of_finite_range hfin
    refine ⟨T a, subset_closure (mem_image_of_mem T (hconst 0 ▸ hxD (φ 0))), φ, hφ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ (1 : ℝ) / (φ k + 1)) (fun _ ↦ dist_nonneg)
      (fun k ↦ by
        change dist (u (φ k)) (T a) ≤ (1 : ℝ) / (φ k + 1)
        rw [← hconst k]
        exact (hxdist (φ k)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  · obtain ⟨φ, hφ, hx'_inj⟩ := exists_strictMono_injective_of_infinite_range hfin
    let x' : ℕ → E := x ∘ φ
    have hx'_disj : IsDisjointSeq x' := isDisjointSeq_iff.mpr fun j k hjk ↦
      (isPairwiseDisjoint_iff.mp hD) (hxD _) (hxD _) (hx'_inj.ne hjk)
    have hx'_bdd : Bornology.IsBounded (Set.range x') :=
      isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; exact (hnorm _ (hxD _)).2.le⟩
    have hTx'_zero : Tendsto (fun k ↦ T (x' k)) atTop (nhds 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr ((isMWeaklyCompact_iff.mp hT) x' hx'_disj hx'_bdd)
    have h0_mem : (0 : Y) ∈ _root_.closure (T '' D) :=
      isClosed_closure.mem_of_tendsto hTx'_zero
        (Eventually.of_forall fun k ↦ subset_closure (mem_image_of_mem T (hxD _)))
    refine ⟨0, h0_mem, φ, hφ, ?_⟩
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k ↦ (1 : ℝ) / (φ k + 1) + dist (T (x' k)) 0)
      (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (u (φ k)) (T (x' k)) 0).trans
        (add_le_add_left (hxdist (φ k)).le _)) ?_
    rw [tendsto_iff_dist_tendsto_zero] at hTx'_zero
    simpa only [Function.comp_apply, zero_add] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).add hTx'_zero

end MWeaklyCompact

/-! ### Section 2.3: d-Weakly Compact Operators (Definition 5) -/

section DWeaklyCompactDefs

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `T : E →L[ℝ] Y` is *d-weakly compact* (`d-W(E, Y)`) if `T '' D` is relatively weakly compact
for every disjoint bounded `D ⊆ E`. -/
def IsDWeaklyCompact (T : E →L[ℝ] Y) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D)))

lemma isDWeaklyCompact_def (T : E →L[ℝ] Y) :
    IsDWeaklyCompact T ↔
      ∀ D : Set E, IsDisjointBounded D →
        IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D))) := Iff.rfl

@[simp, grind =] lemma isDWeaklyCompact_iff {T : E →L[ℝ] Y} :
    IsDWeaklyCompact T ↔
      ∀ D : Set E, IsDisjointBounded D →
        IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D))) := Iff.rfl

/-- `T : E →L[ℝ] Y` is *σd-weakly compact* (`σd-W(E, Y)`) if `T '' D` is relatively weakly compact
for every countable disjoint bounded `D ⊆ E`. -/
def IsSigmaDWeaklyCompact (T : E →L[ℝ] Y) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → D.Countable →
    IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D)))

lemma isSigmaDWeaklyCompact_def (T : E →L[ℝ] Y) :
    IsSigmaDWeaklyCompact T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable →
        IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D))) := Iff.rfl

@[simp, grind =] lemma isSigmaDWeaklyCompact_iff {T : E →L[ℝ] Y} :
    IsSigmaDWeaklyCompact T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable →
        IsCompact (_root_.closure (toWeakSpace ℝ Y '' (T '' D))) := Iff.rfl

theorem IsDWeaklyCompact.isSigmaDWeaklyCompact {T : E →L[ℝ] Y} (hT : IsDWeaklyCompact T) :
    IsSigmaDWeaklyCompact T := fun D hD _ ↦ hT D hD

theorem isDWeaklyCompact_of_isWeaklyCompact {T : E →L[ℝ] Y} (hT : T.IsWeaklyCompact) :
    IsDWeaklyCompact T := fun _ hD ↦ hT.isCompact_closure_image hD.isBounded

theorem isDWeaklyCompact_of_isCompact_closure_image_closedBall {T : E →L[ℝ] Y}
    (hT : IsCompact (_root_.closure (T '' Metric.closedBall 0 1))) : IsDWeaklyCompact T :=
  isDWeaklyCompact_of_isWeaklyCompact
    (((isCompactOperator_iff_isCompact_closure_image_closedBall
      (T : E →ₗ[ℝ] Y) zero_lt_one).mpr hT).isWeaklyCompact)

end DWeaklyCompactDefs

/-! ### Section 2.4: d-Limited and d-Almost Limited Operators (Definition 6 & Proposition 4) -/

section DLimitedDefs

variable {E Y F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- `T : E →L[ℝ] Y` is *d-limited* (`d-Lim(E, Y)`) if `T '' D` is limited for every disjoint
bounded `D ⊆ E`. -/
def IsDLimited (T : E →L[ℝ] Y) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → IsLimitedSet (T '' D)

lemma isDLimited_def (T : E →L[ℝ] Y) :
    IsDLimited T ↔ ∀ D : Set E, IsDisjointBounded D → IsLimitedSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isDLimited_iff {T : E →L[ℝ] Y} :
    IsDLimited T ↔ ∀ D : Set E, IsDisjointBounded D → IsLimitedSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] Y` is *σd-limited* (`σd-Lim(E, Y)`) if `T '' D` is limited for every countable
disjoint bounded `D ⊆ E`. -/
def IsSigmaDLimited (T : E →L[ℝ] Y) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → D.Countable → IsLimitedSet (T '' D)

lemma isSigmaDLimited_def (T : E →L[ℝ] Y) :
    IsSigmaDLimited T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsLimitedSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isSigmaDLimited_iff {T : E →L[ℝ] Y} :
    IsSigmaDLimited T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsLimitedSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] F` is *d-almost limited* (`d-aLim(E, F)`) if `T '' D` is almost limited for every
disjoint bounded `D ⊆ E`. -/
def IsDAlmostLimited (T : E →L[ℝ] F) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → IsAlmostLimitedSet (T '' D)

lemma isDAlmostLimited_def (T : E →L[ℝ] F) :
    IsDAlmostLimited T ↔
      ∀ D : Set E, IsDisjointBounded D → IsAlmostLimitedSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isDAlmostLimited_iff {T : E →L[ℝ] F} :
    IsDAlmostLimited T ↔
      ∀ D : Set E, IsDisjointBounded D → IsAlmostLimitedSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] F` is *σd-almost limited* (`σd-aLim(E, F)`) if `T '' D` is almost limited for every
countable disjoint bounded `D ⊆ E`. -/
def IsSigmaDAlmostLimited (T : E →L[ℝ] F) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostLimitedSet (T '' D)

lemma isSigmaDAlmostLimited_def (T : E →L[ℝ] F) :
    IsSigmaDAlmostLimited T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostLimitedSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isSigmaDAlmostLimited_iff {T : E →L[ℝ] F} :
    IsSigmaDAlmostLimited T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostLimitedSet (T '' D) := Iff.rfl

theorem IsDLimited.isSigmaDLimited {T : E →L[ℝ] Y} (hT : IsDLimited T) :
    IsSigmaDLimited T := fun D hD _ ↦ hT D hD

theorem IsDAlmostLimited.isSigmaDAlmostLimited {T : E →L[ℝ] F} (hT : IsDAlmostLimited T) :
    IsSigmaDAlmostLimited T := fun D hD _ ↦ hT D hD

theorem IsLimitedOperator.isDLimited {T : E →L[ℝ] Y} (hT : IsLimitedOperator T) :
    IsDLimited T := fun _ hD ↦
  let ⟨R, _, hsub⟩ := image_subset_smul_image_closedBall T hD.isBounded
  ((isLimitedOperator_iff.mp hT).smul R).subset hsub

theorem IsAlmostLimitedOperator.isDAlmostLimited {T : E →L[ℝ] F}
    (hT : IsAlmostLimitedOperator T) : IsDAlmostLimited T := fun _ hD ↦
  let ⟨R, _, hsub⟩ := image_subset_smul_image_closedBall T hD.isBounded
  ((isAlmostLimitedOperator_iff.mp hT).smul R).subset hsub

theorem IsDCompact.isDLimited [CompleteSpace Y] {T : E →L[ℝ] Y} (hT : IsDCompact T) :
    IsDLimited T := fun D hD ↦ isLimitedSet_of_isCompact_closure (hT D hD)

theorem IsDLimited.isDAlmostLimited {T : E →L[ℝ] F} (hT : IsDLimited T) :
    IsDAlmostLimited T := fun D hD ↦ (hT D hD).isAlmostLimitedSet

end DLimitedDefs

section Proposition4

/-- **Proposition 4**: Sequential and countable characterizations of
d-limited operators `T : E →L[ℝ] Y`. -/
theorem isDLimited_tfae {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : E →L[ℝ] Y) :
    List.TFAE [
      IsDLimited T,
      ∀ D : Set E, IsPairwiseDisjoint D → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) → IsLimitedSet (T '' D),
      IsSigmaDLimited T,
      ∀ D : Set E, IsPairwiseDisjoint D → D.Countable → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsLimitedSet (T '' D)
    ] :=
  d_symmHull_tfae IsLimitedSet (isLimitedSet_singleton 0) (fun hA hB ↦ hA.union hB)
    (fun hA hB ↦ hA.add hB) (fun hA ↦ hA.convexHull_symm) (fun hsub hB ↦ hB.subset hsub)
    (fun r _ hA ↦ hA.smul r) (fun T' D hD hnorm hcount ↦ isLimitedSet_iff.mpr
      ⟨T'.lipschitzWith.isBounded_image
        (isDisjointBounded_of_pairwiseDisjoint_norm_one hD hnorm).isBounded,
       fun f hf ↦ tendstoUniformlyZeroOn_of_countable_subset T' (fun n y ↦ f n y) D
         fun D₀ hsub hc ↦ (isLimitedSet_iff.mp (hcount D₀ hsub hc)).2 f hf⟩) T

/-- **Proposition 4, almost version**: Sequential and countable
characterizations of d-almost limited operators `T : E →L[ℝ] F`. -/
theorem isDAlmostLimited_tfae {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    (T : E →L[ℝ] F) :
    List.TFAE [
      IsDAlmostLimited T,
      ∀ D : Set E, IsPairwiseDisjoint D → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsAlmostLimitedSet (T '' D),
      IsSigmaDAlmostLimited T,
      ∀ D : Set E, IsPairwiseDisjoint D → D.Countable → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsAlmostLimitedSet (T '' D)
    ] :=
  d_symmHull_tfae IsAlmostLimitedSet (isAlmostLimitedSet_singleton 0) (fun hA hB ↦ hA.union hB)
    (fun hA hB ↦ hA.add hB) (fun hA ↦ hA.convexHull_symm) (fun hsub hB ↦ hB.subset hsub)
    (fun r _ hA ↦ hA.smul r) (fun T' D hD hnorm hcount ↦ isAlmostLimitedSet_iff.mpr
      ⟨T'.lipschitzWith.isBounded_image
        (isDisjointBounded_of_pairwiseDisjoint_norm_one hD hnorm).isBounded,
       fun f hdisj hf ↦ tendstoUniformlyZeroOn_of_countable_subset T'
         (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) D fun D₀ hsub hc ↦
           (isAlmostLimitedSet_iff.mp (hcount D₀ hsub hc)).2 f hdisj hf⟩) T

end Proposition4

/-! ### Section 2.5: d-Andrews and d-Almost Andrews Operators (Definition 7 & Proposition 5) -/

section DAndrewsDefs

variable {E Y F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

/-- `T : E →L[ℝ] Y` is a *d-Andrews operator* (`d-And(E, Y)`) if `T '' D` is a Dunford–Pettis set
for every disjoint bounded `D ⊆ E`. -/
def IsDAndrews (T : E →L[ℝ] Y) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → IsDunfordPettisSet (T '' D)

lemma isDAndrews_def (T : E →L[ℝ] Y) :
    IsDAndrews T ↔ ∀ D : Set E, IsDisjointBounded D → IsDunfordPettisSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isDAndrews_iff {T : E →L[ℝ] Y} :
    IsDAndrews T ↔ ∀ D : Set E, IsDisjointBounded D → IsDunfordPettisSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] Y` is a *σd-Andrews operator* (`σd-And(E, Y)`) if `T '' D` is a Dunford–Pettis set
for every countable disjoint bounded `D ⊆ E`. -/
def IsSigmaDAndrews (T : E →L[ℝ] Y) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → D.Countable → IsDunfordPettisSet (T '' D)

lemma isSigmaDAndrews_def (T : E →L[ℝ] Y) :
    IsSigmaDAndrews T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsDunfordPettisSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isSigmaDAndrews_iff {T : E →L[ℝ] Y} :
    IsSigmaDAndrews T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsDunfordPettisSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] F` is a *d-almost Andrews operator* (`d-aAnd(E, F)`) if `T '' D` is an almost
Dunford–Pettis set for every disjoint bounded `D ⊆ E`. -/
def IsDAlmostAndrews (T : E →L[ℝ] F) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → IsAlmostDunfordPettisSet (T '' D)

lemma isDAlmostAndrews_def (T : E →L[ℝ] F) :
    IsDAlmostAndrews T ↔
      ∀ D : Set E, IsDisjointBounded D → IsAlmostDunfordPettisSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isDAlmostAndrews_iff {T : E →L[ℝ] F} :
    IsDAlmostAndrews T ↔
      ∀ D : Set E, IsDisjointBounded D → IsAlmostDunfordPettisSet (T '' D) := Iff.rfl

/-- `T : E →L[ℝ] F` is a *σd-almost Andrews operator* (`σd-aAnd(E, F)`) if `T '' D` is an almost
Dunford–Pettis set for every countable disjoint bounded `D ⊆ E`. -/
def IsSigmaDAlmostAndrews (T : E →L[ℝ] F) : Prop :=
  ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostDunfordPettisSet (T '' D)

lemma isSigmaDAlmostAndrews_def (T : E →L[ℝ] F) :
    IsSigmaDAlmostAndrews T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostDunfordPettisSet (T '' D) := Iff.rfl

@[simp, grind =] lemma isSigmaDAlmostAndrews_iff {T : E →L[ℝ] F} :
    IsSigmaDAlmostAndrews T ↔
      ∀ D : Set E, IsDisjointBounded D → D.Countable → IsAlmostDunfordPettisSet (T '' D) := Iff.rfl

theorem IsDAndrews.isSigmaDAndrews {T : E →L[ℝ] Y} (hT : IsDAndrews T) :
    IsSigmaDAndrews T := fun D hD _ ↦ hT D hD

theorem IsDAlmostAndrews.isSigmaDAlmostAndrews {T : E →L[ℝ] F} (hT : IsDAlmostAndrews T) :
    IsSigmaDAlmostAndrews T := fun D hD _ ↦ hT D hD

theorem IsAndrewsOperator.isDAndrews {T : E →L[ℝ] Y} (hT : IsAndrewsOperator T) :
    IsDAndrews T := fun _ hD ↦
  let ⟨R, _, hsub⟩ := image_subset_smul_image_closedBall T hD.isBounded
  ((isAndrewsOperator_iff.mp hT).smul R).subset hsub

theorem IsAlmostAndrewsOperator.isDAlmostAndrews {T : E →L[ℝ] F}
    (hT : IsAlmostAndrewsOperator T) : IsDAlmostAndrews T := fun _ hD ↦
  let ⟨R, _, hsub⟩ := image_subset_smul_image_closedBall T hD.isBounded
  ((isAlmostAndrewsOperator_iff.mp hT).smul R).subset hsub

theorem IsDCompact.isDAndrews {T : E →L[ℝ] Y} (hT : IsDCompact T) :
    IsDAndrews T := fun D hD ↦ isDunfordPettisSet_of_isCompact_closure (hT D hD)

theorem IsDLimited.isDAndrews {T : E →L[ℝ] Y} (hT : IsDLimited T) :
    IsDAndrews T := fun D hD ↦ (hT D hD).isDunfordPettisSet

theorem IsDAndrews.isDAlmostAndrews {T : E →L[ℝ] F} (hT : IsDAndrews T) :
    IsDAlmostAndrews T := fun D hD ↦ (hT D hD).isAlmostDunfordPettisSet

theorem IsDAlmostLimited.isDAlmostAndrews {T : E →L[ℝ] F} (hT : IsDAlmostLimited T) :
    IsDAlmostAndrews T := fun D hD ↦ (hT D hD).isAlmostDunfordPettisSet

end DAndrewsDefs

section Proposition5

/-- **Proposition 5**: Sequential and countable characterizations of
d-Andrews operators `T : E →L[ℝ] Y`. -/
theorem isDAndrews_tfae {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : E →L[ℝ] Y) :
    List.TFAE [
      IsDAndrews T,
      ∀ D : Set E, IsPairwiseDisjoint D → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsDunfordPettisSet (T '' D),
      IsSigmaDAndrews T,
      ∀ D : Set E, IsPairwiseDisjoint D → D.Countable → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsDunfordPettisSet (T '' D)
    ] :=
  d_symmHull_tfae IsDunfordPettisSet (isDunfordPettisSet_singleton 0) (fun hA hB ↦ hA.union hB)
    (fun hA hB ↦ hA.add hB) (fun hA ↦ hA.convexHull_symm) (fun hsub hB ↦ hB.subset hsub)
    (fun r _ hA ↦ hA.smul r) (fun T' D hD hnorm hcount ↦ isDunfordPettisSet_iff.mpr
      ⟨T'.lipschitzWith.isBounded_image
        (isDisjointBounded_of_pairwiseDisjoint_norm_one hD hnorm).isBounded,
       fun f hf ↦ tendstoUniformlyZeroOn_of_countable_subset T' (fun n y ↦ f n y) D
         fun D₀ hsub hc ↦ (isDunfordPettisSet_iff.mp (hcount D₀ hsub hc)).2 f hf⟩) T

/-- **Proposition 5, almost version**: Sequential and countable
characterizations of d-almost Andrews operators `T : E →L[ℝ] F`. -/
theorem isDAlmostAndrews_tfae {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]
    (T : E →L[ℝ] F) :
    List.TFAE [
      IsDAlmostAndrews T,
      ∀ D : Set E, IsPairwiseDisjoint D → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsAlmostDunfordPettisSet (T '' D),
      IsSigmaDAlmostAndrews T,
      ∀ D : Set E, IsPairwiseDisjoint D → D.Countable → (∀ x ∈ D, 0 ≤ x ∧ ‖x‖ = 1) →
        IsAlmostDunfordPettisSet (T '' D)
    ] :=
  d_symmHull_tfae IsAlmostDunfordPettisSet (isAlmostDunfordPettisSet_singleton 0)
    (fun hA hB ↦ hA.union hB) (fun hA hB ↦ hA.add hB) (fun hA ↦ hA.convexHull_symm)
    (fun hsub hB ↦ hB.subset hsub) (fun r _ hA ↦ hA.smul r)
    (fun T' D hD hnorm hcount ↦ isAlmostDunfordPettisSet_iff.mpr
      ⟨T'.lipschitzWith.isBounded_image
        (isDisjointBounded_of_pairwiseDisjoint_norm_one hD hnorm).isBounded,
       fun f hdisj hf ↦ tendstoUniformlyZeroOn_of_countable_subset T'
         (fun n y ↦ OrderedDual.ofOrderedDual (f n) y) D fun D₀ hsub hc ↦
           (isAlmostDunfordPettisSet_iff.mp (hcount D₀ hsub hc)).2 f hdisj hf⟩) T

end Proposition5

/-! ### Section 2.6: Concrete Non-Vacuity Witnesses -/

section Witnesses

theorem isDOrderBounded_id_real : IsDOrderBounded (ContinuousLinearMap.id ℝ ℝ) :=
  isDOrderBounded_of_strongOrderUnit_codomain (u := (1 : ℝ)) zero_le_one
    (fun x ↦ ⟨|x|, abs_nonneg x, by simp⟩) _

theorem isDCompact_id_real : IsDCompact (ContinuousLinearMap.id ℝ ℝ) :=
  isDCompact_id_iff_finiteDimensional.mpr inferInstance

theorem isDWeaklyCompact_id_real : IsDWeaklyCompact (ContinuousLinearMap.id ℝ ℝ) :=
  isDWeaklyCompact_of_isCompact_closure_image_closedBall
    (by simpa [Metric.isClosed_closedBall.closure_eq] using isCompact_closedBall (0 : ℝ) 1)

theorem isDLimited_id_real : IsDLimited (ContinuousLinearMap.id ℝ ℝ) :=
  isLimitedOperator_id_real.isDLimited

theorem isDAndrews_id_real : IsDAndrews (ContinuousLinearMap.id ℝ ℝ) :=
  isDLimited_id_real.isDAndrews

end Witnesses

end Papers.arxiv_2401_08792
