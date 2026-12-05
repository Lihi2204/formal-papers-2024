module

public import PaperLib.Analysis.Real.CardanoCubic
public import PaperLib.LinearAlgebra.NearVectorSpace.Dimension
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Papers.arxiv_2407_17134.Additions
public import Papers.arxiv_2407_17134.NearFieldExamples
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Tactic.FinCases

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leandro Boonzaaier, Sophie Marques,
   Daniella Moore, "Distributive decomposition of near-vector spaces", arXiv:2407.17134,
   https://arxiv.org/abs/2407.17134, DOI: https://doi.org/10.1142/s021949882650088x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Concrete Examples, Counterexamples, and Remark 4.6(1) / Lemma 4.7 Disproofs

Formalization of Example 4.4, Remark 4.6(1), and the literal counterexample to Lemma 4.7 of
*Distributive decomposition of near-vector spaces* (`arXiv:2407.17134v1`) inside
`Papers.«arxiv-2407.17134»` under standard Lean axioms:

1. **Example 4.4 (`F52NearField` and `(F_{5^2})^2`, `\label{5^2}`)**: distributive subring
   `ZMod 5`, basis `{1, γ}` (`f52FieldBasis`, `f52RightBasis`), coset representatives `f52Reps`,
   fibers `Q_1`, `Q_{d+γ}`, disjoint union partitions, direct sums, and erratum witnessing
   non-closure of `Q((F_{5^2})^2)` under addition (`draft20june2024.tex:772`).
2. **Remark 4.6(1) (`\label{rem}`)**: `RealCubicTwist` with `nearDim = 3`, failure of
   regularity, `Q_{(1,0,0)} = ℝ × {0} × {0}` of dimension `1`, and `remark_4_6_1_counterexample`.
3. **Lemma 4.7 (`\label{spanfamily}`)**: `lemma_4_7_literal_counterexample` on `RealCubicTwist`.
-/

public section

namespace Papers.arxiv_2407_17134

open NearVectorSpace
open scoped NearVectorSpace.CoordinateSpace NearVectorSpace.Decomposition

private theorem directSum_isInternal_fin2 {S V : Type*} [AddCommGroup V]
    [SetLike S V] [AddSubgroupClass S V] (W : Fin 2 → S)
    (huniq : ∀ (a : W 0) (b : W 1), (a : V) + (b : V) = 0 → (a : V) = 0 ∧ (b : V) = 0)
    (hspan : ∀ v : V, ∃ (a : W 0) (b : W 1), (a : V) + (b : V) = v) :
    DirectSum.IsInternal W := by
  refine ⟨fun x y hxy ↦ ?_, fun v ↦ ?_⟩
  · rw [← sub_eq_zero] at hxy ⊢
    have hz : x - y = DirectSum.of (fun i ↦ ↥(W i)) 0 ((x - y) 0) +
        DirectSum.of (fun i ↦ ↥(W i)) 1 ((x - y) 1) := by
      simpa only [Fin.sum_univ_two] using (DirectSum.sum_univ_of (x - y)).symm
    have hcoe := congrArg (DirectSum.coeAddMonoidHom W) hz
    rw [map_sub, hxy, map_add, DirectSum.coeAddMonoidHom_of,
      DirectSum.coeAddMonoidHom_of] at hcoe
    obtain ⟨ha, hb⟩ := huniq _ _ hcoe.symm
    rw [hz, show (x - y) 0 = 0 from Subtype.ext ha, show (x - y) 1 = 0 from Subtype.ext hb,
      map_zero, map_zero, add_zero]
  · obtain ⟨a, b, hab⟩ := hspan v
    exact ⟨DirectSum.of (fun i ↦ ↥(W i)) 0 a + DirectSum.of (fun i ↦ ↥(W i)) 1 b,
      by rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of, hab]⟩

/-! ### 1. Example 4.4 on the order-25 Dickson near-field `F52NearField` -/

section Example44F52

private theorem f52_isSquare_algebraMap (r : ZMod 5) : IsSquare (algebraMap (ZMod 5) F52 r) := by
  have hex : ∀ x : ZMod 5, ∃ a b : ZMod 5, a * a + 3 * b * b = x ∧ a * b + b * a = 0 := by decide
  rcases hex r with ⟨a, b, h1, h2⟩
  exact ⟨⟨a, b⟩, QuadraticAlgebra.ext
    (by simpa [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_mul] using h1.symm)
    (by simpa [← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.im_mul] using h2.symm)⟩

private theorem f52NearField_mul_algebraMap_val (x : F52NearField) (r : ZMod 5) :
    (x * ⟨algebraMap (ZMod 5) F52 r⟩).val = x.val * algebraMap (ZMod 5) F52 r := by
  rw [← f52NearField_mul_primeSubfield_comm, f52NearField_mul_eq]
  simp only [f52_isSquare_algebraMap r, ↓reduceIte]; exact mul_comm _ x.val

private theorem f52Map_zero : (⟨algebraMap (ZMod 5) F52 0⟩ : F52NearField) = 0 :=
  DicksonNearField.ext (by simp)
private theorem f52Map_one : (⟨algebraMap (ZMod 5) F52 1⟩ : F52NearField) = 1 :=
  DicksonNearField.ext (by simp)
private theorem f52Map_add (r₁ r₂ : ZMod 5) :
    (⟨algebraMap (ZMod 5) F52 (r₁ + r₂)⟩ : F52NearField) =
      ⟨algebraMap (ZMod 5) F52 r₁⟩ + ⟨algebraMap (ZMod 5) F52 r₂⟩ := DicksonNearField.ext (by simp)
private theorem f52Map_neg (r : ZMod 5) :
    (⟨algebraMap (ZMod 5) F52 (-r)⟩ : F52NearField) = -⟨algebraMap (ZMod 5) F52 r⟩ :=
  DicksonNearField.ext (by simp)
private theorem f52Map_mul (r₁ r₂ : ZMod 5) :
    (⟨algebraMap (ZMod 5) F52 (r₁ * r₂)⟩ : F52NearField) =
      ⟨algebraMap (ZMod 5) F52 r₁⟩ * ⟨algebraMap (ZMod 5) F52 r₂⟩ :=
  DicksonNearField.ext (by rw [f52NearField_mul_algebraMap_val, map_mul])
private theorem f52Map_inv (r : ZMod 5) :
    (⟨algebraMap (ZMod 5) F52 r⟩ : F52NearField)⁻¹ = ⟨algebraMap (ZMod 5) F52 r⁻¹⟩ := by
  rcases eq_or_ne r 0 with rfl | hr
  · exact DicksonNearField.ext (by simp)
  · exact inv_eq_of_mul_eq_one_right (by rw [← f52Map_mul, mul_inv_cancel₀ hr, f52Map_one])
private theorem f52Map_inj :
    Function.Injective (fun r : ZMod 5 ↦ (⟨algebraMap (ZMod 5) F52 r⟩ : F52NearField)) :=
  fun _ _ h ↦ (RingHom.injective (algebraMap (ZMod 5) F52)) (congrArg DicksonNearField.val h)

/-- Characterization of distributive elements in the induced near-field `(F_{5^2})_u` for any
nonzero `u : F52NearField`: `(F_{5^2})_u` has distributive locus `F_5`. -/
theorem f52NearField_induced_isDistributiveElem_iff {u : F52NearField}
    (hu : u ∈ quasiKernel F52NearField F52NearField) (hu0 : u ≠ 0) (x : F52NearField) :
    LeftNearField.IsDistributiveElem (InducedNearField F52NearField u hu hu0) ⟨x⟩ ↔
      ∃ r : ZMod 5, x = ⟨algebraMap (ZMod 5) F52 r⟩ := by
  simp only [LeftNearField.isDistributiveElem_iff]; refine ⟨fun h ↦ ?_, fun ⟨r, hr⟩ a b ↦ ?_⟩
  · have hd : LeftNearField.IsDistributiveElem F52NearField (u⁻¹ * x * u) := by
      rw [LeftNearField.isDistributiveElem_iff]; intro α β
      have hv := congrArg InducedNearField.val (h ⟨α * u⁻¹⟩ ⟨β * u⁻¹⟩)
      simp only [InducedNearField.add_val, InducedNearField.mul_val,
        addAt_self_eq F52NearField hu0, mul_assoc, inv_mul_cancel_right₀ hu0] at hv
      simpa [mul_assoc, inv_mul_cancel₀ hu0] using congrArg (· * u) hv
    obtain ⟨r, hr⟩ := (f52NearField_isDistributiveElem_iff _).mp hd
    refine ⟨r, ?_⟩
    rw [show x = u * (u⁻¹ * x * u) * u⁻¹ by
      simp [mul_assoc, mul_inv_cancel_left₀ hu0, mul_inv_cancel₀ hu0], hr,
      ← f52NearField_mul_primeSubfield_comm r u, mul_assoc, mul_inv_cancel₀ hu0, mul_one]
  · subst hr; apply InducedNearField.ext
    have hk := (LeftNearField.isDistributiveElem_iff F52NearField _).mp
      ((f52NearField_isDistributiveElem_iff _).mpr ⟨r, rfl⟩)
    simp only [InducedNearField.add_val, InducedNearField.mul_val, addAt_self_eq F52NearField hu0]
    rw [mul_assoc, ← f52NearField_mul_primeSubfield_comm r u⁻¹, ← mul_assoc,
      hk (a.val * u) (b.val * u), mul_assoc, mul_assoc,
      ← f52NearField_mul_primeSubfield_comm r u, ← mul_assoc a.val, ← mul_assoc b.val]

/-- Ring isomorphism identifying `ZMod 5` with `LeftNearField.DistributiveSubring F52NearField`. -/
noncomputable def f52ZMod5EquivDistributive :
    ZMod 5 ≃+* LeftNearField.DistributiveSubring F52NearField where
  toFun r := ⟨⟨algebraMap (ZMod 5) F52 r⟩, (f52NearField_isDistributiveElem_iff _).mpr ⟨r, rfl⟩⟩
  invFun d := ((f52NearField_isDistributiveElem_iff (d : F52NearField)).mp d.2).choose
  left_inv r := f52Map_inj ((f52NearField_isDistributiveElem_iff _).mp
    ((f52NearField_isDistributiveElem_iff _).mpr ⟨r, rfl⟩)).choose_spec.symm
  right_inv d := LeftNearField.DistributiveSubring.ext
    ((f52NearField_isDistributiveElem_iff (d : F52NearField)).mp d.2).choose_spec.symm
  map_mul' r₁ r₂ := LeftNearField.DistributiveSubring.ext (f52Map_mul r₁ r₂)
  map_add' r₁ r₂ := LeftNearField.DistributiveSubring.ext (f52Map_add r₁ r₂)

@[simp] theorem f52ZMod5EquivDistributive_apply (r : ZMod 5) :
    ((f52ZMod5EquivDistributive r : LeftNearField.DistributiveSubring F52NearField) :
      F52NearField) = ⟨algebraMap (ZMod 5) F52 r⟩ := by rfl

/-- Ring isomorphism identifying `ZMod 5` with
`LeftNearField.DistributiveSubring (InducedNearField F52NearField u)` for nonzero `u`. -/
noncomputable def f52ZMod5EquivInducedDistributive {u : F52NearField}
    (hu : u ∈ quasiKernel F52NearField F52NearField) (hu0 : u ≠ 0) :
    ZMod 5 ≃+* LeftNearField.DistributiveSubring (InducedNearField F52NearField u hu hu0) where
  toFun r := ⟨⟨⟨algebraMap (ZMod 5) F52 r⟩⟩,
    (f52NearField_induced_isDistributiveElem_iff hu hu0 _).mpr ⟨r, rfl⟩⟩
  invFun d := ((f52NearField_induced_isDistributiveElem_iff hu hu0
    (d : InducedNearField F52NearField u hu hu0).val).mp d.2).choose
  left_inv r := f52Map_inj ((f52NearField_induced_isDistributiveElem_iff hu hu0 _).mp
    ((f52NearField_induced_isDistributiveElem_iff hu hu0 _).mpr ⟨r, rfl⟩)).choose_spec.symm
  right_inv d := LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <|
    ((f52NearField_induced_isDistributiveElem_iff hu hu0
      (d : InducedNearField F52NearField u hu hu0).val).mp d.2).choose_spec.symm
  map_mul' r₁ r₂ :=
    LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <| f52Map_mul r₁ r₂
  map_add' r₁ r₂ := LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <| by
    change (⟨algebraMap (ZMod 5) F52 (r₁ + r₂)⟩ : F52NearField) =
      addAt F52NearField u ⟨algebraMap (ZMod 5) F52 r₁⟩ ⟨algebraMap (ZMod 5) F52 r₂⟩
    rw [addAt_self_eq F52NearField hu0, f52NearField_mul_primeSubfield_comm r₁ u,
      f52NearField_mul_primeSubfield_comm r₂ u, ← left_distrib, ← f52Map_add,
      ← f52NearField_mul_primeSubfield_comm, mul_inv_cancel_right₀ hu0]

@[simp] theorem f52ZMod5EquivInducedDistributive_apply {u : F52NearField}
    (hu : u ∈ quasiKernel F52NearField F52NearField) (hu0 : u ≠ 0) (r : ZMod 5) :
    ((f52ZMod5EquivInducedDistributive hu hu0 r :
      LeftNearField.DistributiveSubring (InducedNearField F52NearField u hu hu0)) :
      InducedNearField F52NearField u hu hu0) = ⟨⟨algebraMap (ZMod 5) F52 r⟩⟩ := by rfl

/-- The two-element family `{1, γ}` in `F52NearField`. -/
noncomputable def f52Basis : Fin 2 → F52NearField := ![1, ⟨QuadraticAlgebra.omega⟩]

@[simp] theorem f52Basis_zero : f52Basis 0 = 1 := by rfl
@[simp] theorem f52Basis_one : f52Basis 1 = ⟨QuadraticAlgebra.omega⟩ := by rfl

/-- Vector-space basis `{1, γ}` of the finite field `(F_{5^2}, +, ·)` over `F_5 = ZMod 5`. -/
noncomputable def f52FieldBasis : Module.Basis (Fin 2) (ZMod 5) F52 :=
  Module.Basis.mk (v := ![1, QuadraticAlgebra.omega])
    (by
      rw [linearIndependent_iff]; intro c hc
      rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype c _ (fun _ ↦ by simp),
        Fin.sum_univ_two] at hc
      have hre := congrArg QuadraticAlgebra.re hc; have him := congrArg QuadraticAlgebra.im hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, mul_one,
        ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
        QuadraticAlgebra.re_C, QuadraticAlgebra.im_C, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        mul_zero, add_zero, zero_add, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hre him
      exact Finsupp.ext fun i ↦ by fin_cases i <;> [exact hre; exact him])
    (fun z _ ↦ (Submodule.mem_span_range_iff_exists_fun (ZMod 5)).mpr ⟨![z.re, z.im], by
      rw [Fin.sum_univ_two]; ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap, Algebra.smul_def]⟩)

/-- Right `(F_{5^2})_d`-linear independence of `{1, γ}` in `F52NearField`. -/
theorem f52Basis_linearIndependent :
    LinearIndependent (LeftNearField.DistributiveSubring F52NearField)ᵐᵒᵖ f52Basis := by
  rw [linearIndependent_iff]; intro c hc
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype c _ (fun _ ↦ by simp),
    Fin.sum_univ_two] at hc
  obtain ⟨r₀, hr₀⟩ := (f52NearField_isDistributiveElem_iff _).mp (MulOpposite.unop (c 0)).2
  obtain ⟨r₁, hr₁⟩ := (f52NearField_isDistributiveElem_iff _).mp (MulOpposite.unop (c 1)).2
  have hc0 : c 0 • f52Basis 0 = ⟨algebraMap (ZMod 5) F52 r₀⟩ := by
    rw [← MulOpposite.op_unop (c 0), LeftNearField.op_smul_eq_mul, f52Basis_zero, one_mul, hr₀]
  have hc1 : c 1 • f52Basis 1 = ⟨⟨0, r₁⟩⟩ := DicksonNearField.ext <| by
    rw [← MulOpposite.op_unop (c 1), LeftNearField.op_smul_eq_mul, f52Basis_one, hr₁,
      f52NearField_mul_algebraMap_val]
    ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap]
  rw [hc0, hc1] at hc
  have hre := congrArg (fun x : F52NearField ↦ x.val.re) hc
  have him := congrArg (fun x : F52NearField ↦ x.val.im) hc
  simp only [DicksonNearField.add_val, DicksonNearField.zero_val, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C,
    QuadraticAlgebra.im_C, add_zero, zero_add, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero] at hre him
  have h0 : c 0 = 0 := MulOpposite.unop_injective (LeftNearField.DistributiveSubring.ext
    (by rw [hr₀, hre, f52Map_zero]; rfl))
  have h1 : c 1 = 0 := MulOpposite.unop_injective (LeftNearField.DistributiveSubring.ext
    (by rw [hr₁, him, f52Map_zero]; rfl))
  exact Finsupp.ext fun i ↦ by fin_cases i <;> assumption

/-- `f52Basis` spans `F52NearField` as a right vector space over
`LeftNearField.DistributiveSubring F52NearField`. -/
theorem f52Basis_span :
    ⊤ ≤ Submodule.span (LeftNearField.DistributiveSubring F52NearField)ᵐᵒᵖ
      (Set.range f52Basis) := by
  intro z _; rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨![MulOpposite.op (f52ZMod5EquivDistributive z.val.re),
      MulOpposite.op (f52ZMod5EquivDistributive z.val.im)], ?_⟩
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, LeftNearField.op_smul_eq_mul,
    f52Basis_zero, f52Basis_one, f52ZMod5EquivDistributive_apply, one_mul]
  apply DicksonNearField.ext; rw [DicksonNearField.add_val, f52NearField_mul_algebraMap_val]
  ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap]

/-- Basis `{1, γ}` of `F52NearField` as a right vector space over
`LeftNearField.DistributiveSubring F52NearField`. -/
noncomputable def f52RightBasis :
    Module.Basis (Fin 2) (LeftNearField.DistributiveSubring F52NearField)ᵐᵒᵖ F52NearField :=
  Module.Basis.mk f52Basis_linearIndependent f52Basis_span

@[simp] theorem f52RightBasis_apply (i : Fin 2) : f52RightBasis i = f52Basis i := by
  simp [f52RightBasis]

/-- Coset representative `d + γ` for `d : ZMod 5`. -/
def f52Rep (d : ZMod 5) : F52NearField := ⟨algebraMap (ZMod 5) F52 d + QuadraticAlgebra.omega⟩

/-- Coordinate description `(d, 1)` of `f52Rep d`. -/
theorem f52Rep_val (d : ZMod 5) : (f52Rep d).val = ⟨d, 1⟩ := by
  ext <;> simp [f52Rep, ← QuadraticAlgebra.C_eq_algebraMap]

/-- `f52Rep d` is nonzero for every `d : ZMod 5`. -/
theorem f52Rep_ne_zero (d : ZMod 5) : f52Rep d ≠ 0 := fun h ↦ by
  have := congrArg (fun x : F52NearField ↦ x.val.im) h; simp [f52Rep_val] at this

/-- The `6` canonical coset representatives `S = {1} ∪ {d + γ | d ∈ F_5}`. -/
noncomputable def f52Reps : Fin 6 → F52NearField :=
  ![1, f52Rep 0, f52Rep 1, f52Rep 2, f52Rep 3, f52Rep 4]

@[simp] theorem f52Reps_zero : f52Reps 0 = 1 := by rfl
@[simp] theorem f52Reps_one : f52Reps 1 = f52Rep 0 := by rfl
@[simp] theorem f52Reps_two : f52Reps 2 = f52Rep 1 := by rfl
@[simp] theorem f52Reps_three : f52Reps 3 = f52Rep 2 := by rfl
@[simp] theorem f52Reps_four : f52Reps 4 = f52Rep 3 := by rfl
@[simp] theorem f52Reps_five : f52Reps 5 = f52Rep 4 := by rfl

private theorem f52Reps_spec : ∀ i : Fin 6,
    (i = 0 ∧ f52Reps i = 1) ∨ (i ≠ 0 ∧ f52Reps i = f52Rep ((i.1 - 1 : ℕ) : ZMod 5))
  | 0 => Or.inl ⟨rfl, rfl⟩
  | 1 => Or.inr ⟨by decide, rfl⟩ | 2 => Or.inr ⟨by decide, rfl⟩
  | 3 => Or.inr ⟨by decide, rfl⟩ | 4 => Or.inr ⟨by decide, rfl⟩
  | 5 => Or.inr ⟨by decide, rfl⟩

/-- The range of `f52Reps` equals `{1} ∪ {d + γ | d ∈ ZMod 5}`. -/
theorem f52Reps_range_eq :
    Set.range f52Reps = Insert.insert (1 : F52NearField) (Set.range f52Rep) := by
  ext s; simp only [Set.mem_range, Set.mem_insert_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨i, rfl⟩
    rcases f52Reps_spec i with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact Or.inl h; exact Or.inr ⟨_, h.symm⟩]
  · rintro (rfl | ⟨d, rfl⟩)
    · exact ⟨0, rfl⟩
    · refine ⟨⟨d.val + 1, by have := ZMod.val_lt d; omega⟩, ?_⟩
      rcases f52Reps_spec ⟨d.val + 1, by have := ZMod.val_lt d; omega⟩ with ⟨h0, _⟩ | ⟨_, hi⟩
      · exact absurd (congrArg Fin.val h0) (by simp)
      · simp [hi]

/-- Every canonical coset representative `f52Reps i` is nonzero. -/
theorem f52Reps_ne_zero (i : Fin 6) : f52Reps i ≠ 0 := by
  rcases f52Reps_spec i with ⟨_, hi⟩ | ⟨_, hi⟩ <;> rw [hi]
  exacts [one_ne_zero, f52Rep_ne_zero _]

private theorem f52Reps_injective : Function.Injective f52Reps := by
  intro i j hij; have hval := congrArg (fun x : F52NearField ↦ (x.val.re, x.val.im)) hij
  have hc : ∀ k : Fin 6, ((f52Reps k).val.re, (f52Reps k).val.im) =
      if k = 0 then (1, 0) else (((k.1 - 1 : ℕ) : ZMod 5), 1) := fun k ↦ by
    rcases f52Reps_spec k with ⟨rfl, hk⟩ | ⟨hk0, hk⟩
    · simp [hk, DicksonNearField.one_val, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
    · simp [hk, f52Rep_val, hk0]
  rw [hc i, hc j] at hval; clear hij; revert i j hval; decide

private theorem f52_factor_exists (x : F52NearField) (hx : x ≠ 0) :
    ∃ (i : Fin 6) (r : ZMod 5), r ≠ 0 ∧ x = f52Reps i * ⟨algebraMap (ZMod 5) F52 r⟩ := by
  rcases eq_or_ne x.val.im 0 with him0 | him0
  · refine ⟨0, x.val.re, fun hre ↦ hx (DicksonNearField.ext (QuadraticAlgebra.ext hre him0)),
      DicksonNearField.ext ?_⟩
    rw [f52Reps_zero, one_mul]
    ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap, him0]
  · obtain ⟨i, hi⟩ := show f52Rep (x.val.re * x.val.im⁻¹) ∈ Set.range f52Reps by
      rw [f52Reps_range_eq]; exact Set.mem_insert_of_mem _ ⟨_, rfl⟩
    refine ⟨i, x.val.im, him0, DicksonNearField.ext ?_⟩
    rw [hi, f52NearField_mul_algebraMap_val, f52Rep_val]
    ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap, mul_assoc, inv_mul_cancel₀ him0]

private theorem f52_factor_unique {i j : Fin 6} {r : ZMod 5} (hr : r ≠ 0)
    (h : f52Reps j = f52Reps i * ⟨algebraMap (ZMod 5) F52 r⟩) : i = j := by
  have him := congrArg (fun x : F52NearField ↦ x.val.im) h
  rw [f52NearField_mul_algebraMap_val, ← QuadraticAlgebra.C_eq_algebraMap] at him
  rcases f52Reps_spec i with ⟨rfl, hi1⟩ | ⟨_, hi_rep⟩ <;>
    rcases f52Reps_spec j with ⟨rfl, hj1⟩ | ⟨_, hj_rep⟩
  · rfl
  · simp [hi1, hj_rep, f52Rep_val, DicksonNearField.one_val] at him
  · simp [hi_rep, hj1, f52Rep_val, DicksonNearField.one_val] at him; exact absurd him.symm hr
  · simp only [hi_rep, hj_rep, f52Rep_val, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_C,
      QuadraticAlgebra.im_C, mul_zero, zero_add, add_zero, one_mul, mul_one] at him
    rw [him.symm, f52Map_one, mul_one] at h; exact (f52Reps_injective h).symm

private theorem f52_leftRel_rep {u : F52NearField}
    (hu : u ∈ quasiKernel F52NearField F52NearField) (hu0 : u ≠ 0)
    (α : (InducedNearField F52NearField u hu hu0)ˣ) {i : Fin 6} {r : ZMod 5}
    (hfac : (α : InducedNearField F52NearField u hu hu0).val =
      f52Reps i * ⟨algebraMap (ZMod 5) F52 r⟩) :
    (Quotient.mk'' α : leftCosetQuotient F52NearField u hu hu0) = Quotient.mk''
      (Units.mk0 ⟨f52Reps i⟩ (fun h ↦ f52Reps_ne_zero i (congrArg InducedNearField.val h))) := by
  refine Quotient.sound ?_; change QuotientGroup.leftRel _ α _
  rw [QuotientGroup.leftRel_apply, LeftNearField.mem_distributiveUnitsSubgroup_iff]
  have hcoe : ((α⁻¹ * Units.mk0 ⟨f52Reps i⟩
      (fun h ↦ f52Reps_ne_zero i (congrArg InducedNearField.val h)) :
      (InducedNearField F52NearField u hu hu0)ˣ) : InducedNearField F52NearField u hu hu0) =
      ⟨⟨algebraMap (ZMod 5) F52 r⁻¹⟩⟩ := InducedNearField.ext <| by
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0,
      InducedNearField.mul_val, InducedNearField.inv_val, hfac, mul_inv_rev]
    rw [mul_assoc, inv_mul_cancel₀ (f52Reps_ne_zero i), mul_one, f52Map_inv]
  rw [hcoe]; exact (f52NearField_induced_isDistributiveElem_iff hu hu0 _).mpr ⟨r⁻¹, rfl⟩

/-- Every left coset in `(F_{5^2})_u^* / (F_{5^2}_u)_d^*` has a unique representative in
`f52Reps` (`S = {1} ∪ {d + γ | d ∈ F_5}`). -/
theorem f52_existsUnique_leftCoset_idx {u : F52NearField}
    (hu : u ∈ quasiKernel F52NearField F52NearField) (hu0 : u ≠ 0)
    (q : leftCosetQuotient F52NearField u hu hu0) :
    ∃! i : Fin 6, q = Quotient.mk''
      (Units.mk0 ⟨f52Reps i⟩ (fun h ↦ f52Reps_ne_zero i (congrArg InducedNearField.val h))) := by
  let mkRep : Fin 6 → (InducedNearField F52NearField u hu hu0)ˣ := fun k ↦
    Units.mk0 ⟨f52Reps k⟩ (fun h ↦ f52Reps_ne_zero k (congrArg InducedNearField.val h))
  refine Quotient.inductionOn q fun α ↦ ?_
  obtain ⟨i, r, _, hfac⟩ := f52_factor_exists (α : InducedNearField F52NearField u hu hu0).val
    (fun h ↦ α.ne_zero (InducedNearField.ext h))
  refine ⟨i, f52_leftRel_rep hu hu0 α hfac, fun j hj ↦ ?_⟩
  have hrel : QuotientGroup.leftRel
      (LeftNearField.distributiveUnitsSubgroup (InducedNearField F52NearField u hu hu0))
      (mkRep i) (mkRep j) := Quotient.exact ((f52_leftRel_rep hu hu0 α hfac).symm.trans hj)
  rw [QuotientGroup.leftRel_apply, LeftNearField.mem_distributiveUnitsSubgroup_iff] at hrel
  obtain ⟨r', hr'⟩ := (f52NearField_induced_isDistributiveElem_iff hu hu0 _).mp hrel
  have hr'_ne : r' ≠ 0 := fun h0 ↦ (Units.ne_zero ((mkRep i)⁻¹ * mkRep j))
    (InducedNearField.ext <| by
      rw [Units.val_mul, InducedNearField.mul_val, hr', h0, f52Map_zero]; rfl)
  have hr'' : (f52Reps i)⁻¹ * f52Reps j = ⟨algebraMap (ZMod 5) F52 r'⟩ := by
    simpa [mkRep, InducedNearField.mul_val, InducedNearField.inv_val] using hr'
  exact (f52_factor_unique hr'_ne
    (by rw [← hr'', ← mul_assoc, mul_inv_cancel₀ (f52Reps_ne_zero i), one_mul])).symm

/-- Every left coset in `(F_{5^2})_u^* / (F_{5^2}_u)_d^*` has a unique representative in
`S = {1} ∪ {d + γ | d ∈ F_5}`. -/
theorem f52_existsUnique_leftCoset_rep {u : F52NearField}
    (hu : u ∈ quasiKernel F52NearField F52NearField) (hu0 : u ≠ 0)
    (q : leftCosetQuotient F52NearField u hu hu0) :
    ∃! s ∈ Set.range f52Reps, ∃ hs : s ≠ 0,
      q = Quotient.mk'' (Units.mk0 ⟨s⟩ (fun h ↦ hs (congrArg InducedNearField.val h))) := by
  obtain ⟨i, hi, huniq⟩ := f52_existsUnique_leftCoset_idx hu hu0 q
  refine ⟨f52Reps i, ⟨⟨i, rfl⟩, f52Reps_ne_zero i, hi⟩, fun _ hy ↦ ?_⟩
  obtain ⟨⟨j, rfl⟩, _, hj⟩ := hy; exact congrArg f52Reps (huniq j hj)

private theorem f52_quasiKernelAt_eq {s : F52NearField} (hs : s ≠ 0) :
    (quasiKernelAt F52NearField s (by rw [quasiKernel_self]; trivial) hs : Set F52NearField) =
      {x : F52NearField | ∃ r : ZMod 5, x = s * ⟨algebraMap (ZMod 5) F52 r⟩} := by
  ext v; rw [SetLike.mem_coe, mem_quasiKernelAt_iff_forall_addAt, Set.mem_ofPred_eq]
  refine ⟨fun hv ↦ ?_, fun ⟨r, hr⟩ α β ↦ ?_⟩
  · have hd : LeftNearField.IsDistributiveElem F52NearField (s⁻¹ * v) := by
      rw [LeftNearField.isDistributiveElem_iff]; intro a b
      have h := hv (a * s⁻¹) (b * s⁻¹)
      rw [addAt_self_eq F52NearField hs, smul_eq_mul, smul_eq_mul, smul_eq_mul] at h
      simpa [mul_assoc, inv_mul_cancel_right₀ hs] using h.symm
    obtain ⟨r, hr⟩ := (f52NearField_isDistributiveElem_iff _).mp hd
    exact ⟨r, by rw [← hr, ← mul_assoc, mul_inv_cancel₀ hs, one_mul]⟩
  · subst hr
    have hk := (LeftNearField.isDistributiveElem_iff F52NearField _).mp
      ((f52NearField_isDistributiveElem_iff _).mpr ⟨r, rfl⟩)
    simp only [smul_eq_mul, addAt_self_eq F52NearField hs]
    rw [← mul_assoc ((α * s + β * s) * s⁻¹), inv_mul_cancel_right₀ hs,
      hk (α * s) (β * s), mul_assoc, mul_assoc]

/-- Example 4.4: for each `s ∈ Set.range f52Reps`, `Q_s(F_{5^2}) = s F_5`. -/
theorem example_4_4_quasiKernelAt_reps (i : Fin 6) :
    (quasiKernelAt F52NearField (f52Reps i)
      (by rw [quasiKernel_self]; trivial) (f52Reps_ne_zero i) : Set F52NearField) =
      {x : F52NearField | ∃ r : ZMod 5, x = f52Reps i * ⟨algebraMap (ZMod 5) F52 r⟩} :=
  f52_quasiKernelAt_eq (f52Reps_ne_zero i)

/-- Example 4.4: `Q_1(F_{5^2}) = F_5`. -/
theorem example_4_4_quasiKernelAt_one :
    (quasiKernelAt F52NearField (1 : F52NearField)
      (by rw [quasiKernel_self]; trivial) one_ne_zero : Set F52NearField) =
      {x : F52NearField | ∃ r : ZMod 5, x = ⟨algebraMap (ZMod 5) F52 r⟩} := by
  simpa using f52_quasiKernelAt_eq one_ne_zero

/-- Example 4.4: for each `d : ZMod 5`, `Q_{d + γ}(F_{5^2}) = (d + γ) F_5`. -/
theorem example_4_4_quasiKernelAt_rep (d : ZMod 5) :
    (quasiKernelAt F52NearField (f52Rep d)
      (by rw [quasiKernel_self]; trivial) (f52Rep_ne_zero d) : Set F52NearField) =
      {x : F52NearField | ∃ r : ZMod 5, x = f52Rep d * ⟨algebraMap (ZMod 5) F52 r⟩} :=
  f52_quasiKernelAt_eq (f52Rep_ne_zero d)

private theorem f52Reps_eq_of_addAt_eq {i j : Fin 6}
    (hadd : addAt F52NearField (f52Reps j) = addAt F52NearField (f52Reps i)) : i = j := by
  have hj_mem : f52Reps j ∈ quasiKernelAt F52NearField (f52Reps i)
      (by rw [quasiKernel_self]; trivial) (f52Reps_ne_zero i) := by
    rw [quasiKernelAt_eq_of_addAt_eq _ _ (by rw [quasiKernel_self]; trivial)
      (f52Reps_ne_zero j) hadd.symm]; exact self_mem_quasiKernelAt _ _
  obtain ⟨r, hr⟩ := (f52_quasiKernelAt_eq (f52Reps_ne_zero i)).subset hj_mem
  exact f52_factor_unique (fun h0 ↦ f52Reps_ne_zero j (by rw [hr, h0, f52Map_zero, mul_zero])) hr

/-- Example 4.4: `Q(F_{5^2})* = ⋃dot_{s ∈ S} Q_s(F_{5^2})*`. -/
theorem example_4_4_quasiKernel_disjointUnion :
    let fiberNZ : F52NearField → Set F52NearField := fun s ↦
      {x : F52NearField | ∃ (hs : s ∈ quasiKernel F52NearField F52NearField) (hs0 : s ≠ 0),
        x ∈ quasiKernelAt F52NearField s hs hs0 ∧ x ≠ 0}
    (Set.range f52Reps).PairwiseDisjoint fiberNZ ∧
      (⋃ s ∈ Set.range f52Reps, fiberNZ s) = {x : F52NearField | x ≠ 0} := by
  intro fiberNZ
  have hfib : ∀ i : Fin 6, fiberNZ (f52Reps i) =
      (quasiKernelAt F52NearField (f52Reps i) (by rw [quasiKernel_self]; trivial)
        (f52Reps_ne_zero i) : Set F52NearField) \ {0} := fun i ↦ by
    ext x; simp only [fiberNZ, Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨by rw [quasiKernel_self]; trivial, f52Reps_ne_zero i, h⟩⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; change Disjoint (fiberNZ (f52Reps i)) (fiberNZ (f52Reps j))
    rw [hfib i, hfib j, Set.disjoint_left]; rintro x ⟨hxi, hx0⟩ ⟨hxj, _⟩
    have hx0' : x ≠ 0 := by simpa using hx0
    exact hij (congrArg f52Reps (f52Reps_eq_of_addAt_eq
      ((addAt_eq_of_mem_quasiKernelAt_ne _ (f52Reps_ne_zero j) hxj hx0').symm.trans
        (addAt_eq_of_mem_quasiKernelAt_ne _ (f52Reps_ne_zero i) hxi hx0'))))
  · ext x; simp only [Set.mem_iUnion, Set.mem_range, exists_prop, Set.mem_ofPred_eq]
    refine ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ by rw [hfib i] at hi; exact hi.2, fun hx0 ↦ ?_⟩
    obtain ⟨i, r, _, hfac⟩ := f52_factor_exists x hx0; refine ⟨f52Reps i, ⟨i, rfl⟩, ?_⟩
    rw [hfib i, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, ← SetLike.mem_coe,
      example_4_4_quasiKernelAt_reps i]
    exact ⟨⟨r, hfac⟩, hx0⟩

private theorem f52_re_add_rep0_mul_im_eq_zero {r₀ r₁ : ZMod 5}
    (h : (⟨algebraMap (ZMod 5) F52 r₀⟩ : F52NearField) +
      f52Rep 0 * ⟨algebraMap (ZMod 5) F52 r₁⟩ = 0) : r₀ = 0 ∧ r₁ = 0 := by
  have hv := congrArg DicksonNearField.val h
  rw [DicksonNearField.add_val, DicksonNearField.zero_val, f52NearField_mul_algebraMap_val,
    f52Rep_val] at hv
  have hre := congrArg QuadraticAlgebra.re hv; have him := congrArg QuadraticAlgebra.im hv
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul, ← QuadraticAlgebra.C_eq_algebraMap, QuadraticAlgebra.re_C,
    QuadraticAlgebra.im_C, mul_zero, zero_mul, add_zero, zero_add, mul_one,
    QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero] at hre him
  exact ⟨hre, by simpa using him⟩

private theorem f52_eq_re_add_rep0_mul_im (z : F52NearField) :
    ⟨algebraMap (ZMod 5) F52 z.val.re⟩ + f52Rep 0 * ⟨algebraMap (ZMod 5) F52 z.val.im⟩ = z := by
  apply DicksonNearField.ext
  rw [DicksonNearField.add_val, f52NearField_mul_algebraMap_val, f52Rep_val]
  ext <;> simp [← QuadraticAlgebra.C_eq_algebraMap]

/-- Example 4.4: internal direct sum `F_{5^2} = Q_1(F_{5^2}) ⊕ Q_γ(F_{5^2})`. -/
theorem example_4_4_directSum_F52 :
    let hQ : ∀ x : F52NearField, x ∈ quasiKernel F52NearField F52NearField := by
      rw [quasiKernel_self]; intro _; trivial
    let b : Fin 2 → F52NearField := fun i ↦ if i = 0 then 1 else ⟨QuadraticAlgebra.omega⟩
    let hb0 : ∀ i, b i ≠ 0 := fun i ↦ by
      fin_cases i <;> [exact one_ne_zero; exact f52Rep_ne_zero 0]
    DirectSum.IsInternal
      (fun i : Fin 2 ↦ quasiKernelAt F52NearField (b i) (hQ (b i)) (hb0 i)) := by
  intro hQ b hb0
  have hb1 : b 1 = f52Rep 0 := DicksonNearField.ext (by ext <;> simp [b, f52Rep_val])
  refine directSum_isInternal_fin2 _ (fun a c hac ↦ ?_) (fun v ↦ ?_)
  · have ha : (a : F52NearField) ∈ (quasiKernelAt F52NearField (1 : F52NearField) (hQ 1)
        one_ne_zero : Set F52NearField) := a.2
    have hc : (c : F52NearField) ∈ (quasiKernelAt F52NearField (f52Rep 0) (hQ (f52Rep 0))
        (f52Rep_ne_zero 0) : Set F52NearField) :=
      SetLike.mem_coe.mpr ((SetLike.ext_iff.mp (quasiKernelAt_eq_of_addAt_eq (hQ (b 1)) (hb0 1)
        (hQ (f52Rep 0)) (f52Rep_ne_zero 0) (by rw [hb1])) (c : F52NearField)).mp c.2)
    rw [example_4_4_quasiKernelAt_one] at ha; rw [example_4_4_quasiKernelAt_rep 0] at hc
    rcases ha with ⟨r₀, hr₀⟩; rcases hc with ⟨r₁, hr₁⟩; rw [hr₀, hr₁] at hac
    obtain ⟨h0, h1⟩ := f52_re_add_rep0_mul_im_eq_zero hac
    exact ⟨by rw [hr₀, h0, f52Map_zero], by rw [hr₁, h1, f52Map_zero, mul_zero]⟩
  · exact ⟨⟨_, by
        rw [quasiKernelAt_eq_of_addAt_eq (hQ (b 0)) (hb0 0) (hQ 1) one_ne_zero rfl,
          ← SetLike.mem_coe, example_4_4_quasiKernelAt_one]; exact ⟨v.val.re, rfl⟩⟩,
      ⟨_, by
        rw [quasiKernelAt_eq_of_addAt_eq (hQ (b 1)) (hb0 1) (hQ (f52Rep 0)) (f52Rep_ne_zero 0)
          (by rw [hb1]), ← SetLike.mem_coe, example_4_4_quasiKernelAt_rep 0]
        exact ⟨v.val.im, rfl⟩⟩, f52_eq_re_add_rep0_mul_im v⟩

end Example44F52

/-! ### 2. Example 4.4 on `(F_{5^2})^2 = F52NearField × F52NearField` -/

section Example44F52Sq

/-- Canonical `F52NearField`-linear equivalence between `F52NearField × F52NearField` and
`Fin 2 →₀ F52NearField`. -/
noncomputable def f52SqEquivFinsupp :
    NearVectorSpaceLinearEquiv F52NearField (F52NearField × F52NearField)
      (Fin 2 →₀ F52NearField) where
  toFun p := Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  invFun f := (f 0, f 1)
  left_inv p := by ext <;> simp
  right_inv f := Finsupp.ext fun i ↦ by fin_cases i <;> simp
  map_add' _ _ := Finsupp.ext fun i ↦ by fin_cases i <;> simp
  map_smul' _ _ := Finsupp.ext fun i ↦ by fin_cases i <;> simp [Finsupp.smul_apply, smul_eq_mul]

@[simp] theorem f52SqEquivFinsupp_apply (p : F52NearField × F52NearField) :
    f52SqEquivFinsupp p = Finsupp.single 0 p.1 + Finsupp.single 1 p.2 := by rfl

@[simp] theorem f52SqEquivFinsupp_symm_apply (f : Fin 2 →₀ F52NearField) :
    f52SqEquivFinsupp.symm f = (f 0, f 1) := by
  apply f52SqEquivFinsupp.injective
  rw [f52SqEquivFinsupp.apply_symm_apply, f52SqEquivFinsupp_apply]
  exact Finsupp.ext fun i ↦ by fin_cases i <;> simp

/-- Scoped `NearVectorSpace` instance on `F52NearField × F52NearField` over `F52NearField`. -/
scoped instance instNearVectorSpaceF52Sq :
    NearVectorSpace F52NearField (F52NearField × F52NearField) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [smul_eq_mul, mul_assoc]
  smul_add _ _ _ := by ext <;> simp [smul_eq_mul, left_distrib]
  zero_smul _ := by ext <;> simp
  signElem_smul _ := by ext <;> simp [smul_eq_mul, LeftNearField.signElem_eq_neg_one]
  smul_free p hp _ _ h := by
    by_cases hp1 : p.1 = 0
    · exact mul_right_cancel₀ (fun h0 ↦ hp (Prod.ext hp1 h0)) (congrArg Prod.snd h)
    · exact mul_right_cancel₀ hp1 (congrArg Prod.fst h)
  closure_quasiKernel := by
    rw [AddSubgroup.eq_top_iff']; intro p
    rw [show p = (p.1, 0) + (0, p.2) by ext <;> simp]
    exact add_mem
      (AddSubgroup.subset_closure (f52SqEquivFinsupp.mem_quasiKernel_iff.mpr
        (by simpa using single_mem_quasiKernel (F := F52NearField) (ι := Fin 2) 0 p.1)))
      (AddSubgroup.subset_closure (f52SqEquivFinsupp.mem_quasiKernel_iff.mpr
        (by simpa using single_mem_quasiKernel (F := F52NearField) (ι := Fin 2) 1 p.2)))

/-- Example 4.4: `F52NearField × F52NearField` is regular over `F52NearField`. -/
theorem example_4_4_f52Sq_isRegular : IsRegular F52NearField (F52NearField × F52NearField) :=
  (isRegular_iff_of_nearVectorSpaceEquiv f52SqEquivFinsupp).mpr (isRegular_finsupp F52NearField _)

/-- Example 4.4: `nearDim F52NearField (F52NearField × F52NearField) = 2`. -/
theorem example_4_4_f52Sq_nearDim : nearDim F52NearField (F52NearField × F52NearField) = 2 := by
  rw [nearDim_eq_of_equiv f52SqEquivFinsupp, nearDim_finsupp]; simp

/-- Example 4.4: characterization of `Q((F_{5^2})^2)` as
`{λ • (a, b) | λ ∈ F_{5^2}, a, b ∈ F_5}`. -/
theorem example_4_4_f52Sq_quasiKernel :
    quasiKernel F52NearField (F52NearField × F52NearField) =
      {p : F52NearField × F52NearField | ∃ (lam : F52NearField) (a b : ZMod 5),
        p = lam • (⟨algebraMap (ZMod 5) F52 a⟩, ⟨algebraMap (ZMod 5) F52 b⟩)} := by
  ext p; rw [f52SqEquivFinsupp.mem_quasiKernel_iff, mem_quasiKernel_finsupp_iff]
  simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨lam, k, hk, hxk⟩; rw [mem_distributiveFinsupp_iff] at hk
    obtain ⟨a, ha⟩ := (f52NearField_isDistributiveElem_iff _).mp (hk 0)
    obtain ⟨b, hb⟩ := (f52NearField_isDistributiveElem_iff _).mp (hk 1)
    have hsym := congrArg f52SqEquivFinsupp.symm hxk
    rw [f52SqEquivFinsupp.symm_apply_apply, f52SqEquivFinsupp.symm.map_smul,
      f52SqEquivFinsupp_symm_apply, ha, hb] at hsym
    exact ⟨lam, a, b, hsym⟩
  · rintro ⟨lam, a, b, rfl⟩
    refine ⟨lam, Finsupp.single 0 ⟨algebraMap (ZMod 5) F52 a⟩ +
      Finsupp.single 1 ⟨algebraMap (ZMod 5) F52 b⟩, (mem_distributiveFinsupp_iff).mpr fun i ↦ ?_,
      by rw [f52SqEquivFinsupp.map_smul]; rfl⟩
    fin_cases i <;> simpa using (f52NearField_isDistributiveElem_iff _).mpr ⟨_, rfl⟩

/-- Diagonal elements `(s, s)` lie in `quasiKernel F52NearField (F52NearField × F52NearField)`. -/
theorem f52Sq_mem_quasiKernel_pair {s : F52NearField} :
    (s, s) ∈ quasiKernel F52NearField (F52NearField × F52NearField) := by
  rw [example_4_4_f52Sq_quasiKernel]; exact ⟨s, 1, 1, by ext <;> simp⟩

/-- If `s ≠ 0`, then `(s, s) ≠ 0` in `F52NearField × F52NearField`. -/
theorem f52Sq_pair_ne_zero {s : F52NearField} (hs : s ≠ 0) :
    ((s, s) : F52NearField × F52NearField) ≠ 0 := fun h ↦ hs (congrArg Prod.fst h)

/-- Example 4.4: `Q_{(1, 1)}((F_{5^2})^2) = (F_5)^2`. -/
theorem example_4_4_f52Sq_quasiKernelAt_one_one :
    let h11Q : ((1, 1) : F52NearField × F52NearField) ∈
        quasiKernel F52NearField (F52NearField × F52NearField) := f52Sq_mem_quasiKernel_pair
    (quasiKernelAt F52NearField ((1, 1) : F52NearField × F52NearField) h11Q
      (by simp) : Set (F52NearField × F52NearField)) =
      {p : F52NearField × F52NearField | ∃ a b : ZMod 5,
        p = (⟨algebraMap (ZMod 5) F52 a⟩, ⟨algebraMap (ZMod 5) F52 b⟩)} := by
  intro h11Q
  have hadd11 : ∀ α β : F52NearField,
      addAt F52NearField ((1, 1) : F52NearField × F52NearField) α β = α + β := fun α β ↦ by
    rw [addAt_eq_iff h11Q (by simp)]; ext <;> simp [smul_eq_mul]
  ext p; simp only [SetLike.mem_coe, mem_quasiKernelAt_iff_forall_addAt, hadd11, Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ?_, fun ⟨a, b, hab⟩ α β ↦ ?_⟩
  · obtain ⟨a, ha⟩ := (f52NearField_isDistributiveElem_iff _).mp
      fun α β ↦ by simpa [smul_eq_mul] using (congrArg Prod.fst (hp α β)).symm
    obtain ⟨b, hb⟩ := (f52NearField_isDistributiveElem_iff _).mp
      fun α β ↦ by simpa [smul_eq_mul] using (congrArg Prod.snd (hp α β)).symm
    exact ⟨a, b, Prod.ext ha hb⟩
  · rw [hab]; have hda := (f52NearField_isDistributiveElem_iff _).mpr ⟨a, rfl⟩
    have hdb := (f52NearField_isDistributiveElem_iff _).mpr ⟨b, rfl⟩
    ext <;> simp [smul_eq_mul, hda α β, hdb α β]

/-- The subgroup `(s, 0) F_5` inside `F52NearField × F52NearField`. -/
def f52SqLeftLine (s : F52NearField) : AddSubgroup (F52NearField × F52NearField) where
  carrier := {p | ∃ r : ZMod 5, p = (s * ⟨algebraMap (ZMod 5) F52 r⟩, 0)}
  zero_mem' := ⟨0, by rw [f52Map_zero, mul_zero]; rfl⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [ha, hb, f52Map_add, left_distrib]; simp⟩
  neg_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, by rw [ha, f52Map_neg, LeftNearField.mul_neg]; simp⟩

/-- The subgroup `(0, s) F_5` inside `F52NearField × F52NearField`. -/
def f52SqRightLine (s : F52NearField) : AddSubgroup (F52NearField × F52NearField) where
  carrier := {p | ∃ r : ZMod 5, p = (0, s * ⟨algebraMap (ZMod 5) F52 r⟩)}
  zero_mem' := ⟨0, by rw [f52Map_zero, mul_zero]; rfl⟩
  add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by rw [ha, hb, f52Map_add, left_distrib]; simp⟩
  neg_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, by rw [ha, f52Map_neg, LeftNearField.mul_neg]; simp⟩

@[simp] theorem mem_f52SqLeftLine_iff (s : F52NearField) (p : F52NearField × F52NearField) :
    p ∈ f52SqLeftLine s ↔ ∃ r : ZMod 5, p = (s * ⟨algebraMap (ZMod 5) F52 r⟩, 0) := Iff.rfl

@[simp] theorem mem_f52SqRightLine_iff (s : F52NearField) (p : F52NearField × F52NearField) :
    p ∈ f52SqRightLine s ↔ ∃ r : ZMod 5, p = (0, s * ⟨algebraMap (ZMod 5) F52 r⟩) := Iff.rfl

private theorem f52Sq_addAt_pair_eq {s : F52NearField} (hs : s ≠ 0) (α β : F52NearField) :
    addAt F52NearField ((s, s) : F52NearField × F52NearField) α β = addAt F52NearField s α β := by
  rw [addAt_eq_iff f52Sq_mem_quasiKernel_pair (f52Sq_pair_ne_zero hs)]
  ext <;> simp [smul_eq_mul, addAt_self_eq F52NearField hs, inv_mul_cancel_right₀ hs]

/-- Example 4.4: characterization of `Q_{(s, s)}((F_{5^2})^2)` for any `s ≠ 0` and its internal
direct sum decomposition `(s, 0) F_5 ⊕ (0, s) F_5`. -/
theorem example_4_4_f52Sq_quasiKernelAt_rep_aux {s : F52NearField} (hs : s ≠ 0) :
    let Q := quasiKernelAt F52NearField (s, s) f52Sq_mem_quasiKernel_pair (f52Sq_pair_ne_zero hs)
    (Q : Set (F52NearField × F52NearField)) =
        {p : F52NearField × F52NearField | ∃ a b : ZMod 5,
          p = (s * ⟨algebraMap (ZMod 5) F52 a⟩, s * ⟨algebraMap (ZMod 5) F52 b⟩)} ∧
      DirectSum.IsInternal (fun i : Fin 2 ↦
        (if i = 0 then f52SqLeftLine s else f52SqRightLine s).comap Q.subtype) := by
  intro Q
  have heq : (Q : Set (F52NearField × F52NearField)) =
      {p : F52NearField × F52NearField | ∃ a b : ZMod 5,
        p = (s * ⟨algebraMap (ZMod 5) F52 a⟩, s * ⟨algebraMap (ZMod 5) F52 b⟩)} := by
    ext p; refine ⟨fun hp ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
    · have hp' := smul_mem_quasiKernelAt_smul (F := F52NearField) (inv_ne_zero hs) hp
      rw [quasiKernelAt_eq_of_addAt_eq _
        (NearVectorSpace.smul_ne_zero (inv_ne_zero hs) (f52Sq_pair_ne_zero hs))
        (f52Sq_mem_quasiKernel_pair (s := 1)) (by simp)
        (by ext <;> simp [smul_eq_mul, inv_mul_cancel₀ hs])] at hp'
      obtain ⟨a, b, h⟩ := example_4_4_f52Sq_quasiKernelAt_one_one ▸ SetLike.mem_coe.mpr hp'
      have h' := congrArg (s • ·) h; rw [NearVectorSpace.smul_inv_smul hs] at h'; exact ⟨a, b, h'⟩
    · rw [SetLike.mem_coe, hab]
      have hmem := smul_mem_quasiKernelAt_smul (F := F52NearField) hs
        (SetLike.mem_coe.mp (by rw [example_4_4_f52Sq_quasiKernelAt_one_one]; exact ⟨a, b, rfl⟩))
      rwa [quasiKernelAt_eq_of_addAt_eq _ (NearVectorSpace.smul_ne_zero hs (by simp))
        f52Sq_mem_quasiKernel_pair (f52Sq_pair_ne_zero hs)
        (by ext <;> simp [smul_eq_mul])] at hmem
  refine ⟨heq, directSum_isInternal_fin2 _ (fun u v huv ↦ ?_) (fun v ↦ ?_)⟩
  · obtain ⟨a, ha⟩ := show (u.1 : F52NearField × F52NearField) ∈ f52SqLeftLine s from u.2
    obtain ⟨b, hb⟩ := show (v.1 : F52NearField × F52NearField) ∈ f52SqRightLine s from v.2
    have hsum := congrArg Subtype.val huv
    change (u.1 : F52NearField × F52NearField) + v.1 = 0 at hsum
    rw [ha, hb] at hsum
    exact ⟨Subtype.ext (by rw [ha, show s * ⟨algebraMap (ZMod 5) F52 a⟩ = 0 by
        simpa using congrArg Prod.fst hsum]; rfl),
      Subtype.ext (by rw [hb, show s * ⟨algebraMap (ZMod 5) F52 b⟩ = 0 by
        simpa using congrArg Prod.snd hsum]; rfl)⟩
  · have hv := v.2; rw [← SetLike.mem_coe, heq] at hv; obtain ⟨a, b, hab⟩ := hv
    exact ⟨⟨⟨_, SetLike.mem_coe.mp (by rw [heq]; exact ⟨a, 0, by rw [f52Map_zero, mul_zero]⟩)⟩,
        ⟨a, by simp⟩⟩,
      ⟨⟨_, SetLike.mem_coe.mp (by rw [heq]; exact ⟨0, b, by rw [f52Map_zero, mul_zero]⟩)⟩,
        ⟨b, by simp⟩⟩,
      Subtype.ext (by change (_ : F52NearField × F52NearField) + _ = _; rw [hab]; ext <;> simp)⟩

/-- Example 4.4: for each `d : ZMod 5`, `Q_{(d+γ, d+γ)}((F_{5^2})^2)` equals
`(d+γ, 0) F_5 ⊕ (0, d+γ) F_5`, and agrees with `Q_{(d+γ, 0)}((F_{5^2})^2)`. -/
theorem example_4_4_f52Sq_quasiKernelAt_rep (d : ZMod 5) :
    let Q := quasiKernelAt F52NearField (f52Rep d, f52Rep d)
      f52Sq_mem_quasiKernel_pair (f52Sq_pair_ne_zero (f52Rep_ne_zero d))
    let hd0Q : (f52Rep d, (0 : F52NearField)) ∈
        quasiKernel F52NearField (F52NearField × F52NearField) := by
      rw [example_4_4_f52Sq_quasiKernel]; exact ⟨f52Rep d, 1, 0, by ext <;> simp⟩
    (Q : Set (F52NearField × F52NearField)) =
        {p : F52NearField × F52NearField | ∃ a b : ZMod 5,
          p = (f52Rep d * ⟨algebraMap (ZMod 5) F52 a⟩,
               f52Rep d * ⟨algebraMap (ZMod 5) F52 b⟩)} ∧
      DirectSum.IsInternal (fun i : Fin 2 ↦
        (if i = 0 then f52SqLeftLine (f52Rep d) else f52SqRightLine (f52Rep d)).comap Q.subtype) ∧
      quasiKernelAt F52NearField (f52Rep d, (0 : F52NearField)) hd0Q
        (fun h ↦ f52Rep_ne_zero d (congrArg Prod.fst h)) = Q := by
  intro Q hd0Q; have hmain := example_4_4_f52Sq_quasiKernelAt_rep_aux (f52Rep_ne_zero d)
  refine ⟨hmain.1, hmain.2, quasiKernelAt_eq_of_addAt_eq _ _ _ _ ?_⟩
  funext α β; rw [f52Sq_addAt_pair_eq (f52Rep_ne_zero d),
    addAt_eq_iff hd0Q (fun h ↦ f52Rep_ne_zero d (congrArg Prod.fst h))]
  ext <;> simp [smul_eq_mul, addAt_self_eq F52NearField (f52Rep_ne_zero d),
    inv_mul_cancel_right₀ (f52Rep_ne_zero d)]

/-- Example 4.4: `Q((F_{5^2})^2)* = ⋃dot_{s ∈ S} Q_{(s, s)}((F_{5^2})^2)*`. -/
theorem example_4_4_f52Sq_disjointUnion :
    let fiberNZ : F52NearField → Set (F52NearField × F52NearField) := fun s ↦
      {p : F52NearField × F52NearField | ∃ hs : s ≠ 0,
        p ∈ quasiKernelAt F52NearField (s, s) f52Sq_mem_quasiKernel_pair
          (f52Sq_pair_ne_zero hs) ∧ p ≠ 0}
    (Set.range f52Reps).PairwiseDisjoint fiberNZ ∧
      (⋃ s ∈ Set.range f52Reps, fiberNZ s) =
        quasiKernel F52NearField (F52NearField × F52NearField) \ {0} := by
  intro fiberNZ
  have hfib : ∀ i : Fin 6, fiberNZ (f52Reps i) =
      (quasiKernelAt F52NearField (f52Reps i, f52Reps i) f52Sq_mem_quasiKernel_pair
        (f52Sq_pair_ne_zero (f52Reps_ne_zero i)) : Set _) \ {0} := fun i ↦ by
    ext p; simp only [fiberNZ, Set.mem_ofPred_eq, Set.mem_sdiff, SetLike.mem_coe,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨f52Reps_ne_zero i, h⟩⟩
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij; change Disjoint (fiberNZ (f52Reps i)) (fiberNZ (f52Reps j))
    rw [hfib i, hfib j, Set.disjoint_left]; rintro p ⟨hpi, hp0⟩ ⟨hpj, _⟩
    have hp0' : p ≠ 0 := by simpa using hp0
    exact hij (congrArg f52Reps (f52Reps_eq_of_addAt_eq (by
      funext α β
      rw [← f52Sq_addAt_pair_eq (f52Reps_ne_zero j), ← f52Sq_addAt_pair_eq (f52Reps_ne_zero i),
        ← addAt_eq_of_mem_quasiKernelAt_ne _ (f52Sq_pair_ne_zero (f52Reps_ne_zero i)) hpi hp0',
        ← addAt_eq_of_mem_quasiKernelAt_ne _ (f52Sq_pair_ne_zero (f52Reps_ne_zero j)) hpj hp0'])))
  · ext p; simp only [Set.mem_iUnion, Set.mem_range, exists_prop, Set.mem_sdiff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ?_, fun ⟨hpQ, hp0⟩ ↦ ?_⟩
    · rw [hfib i, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff] at hi
      exact ⟨quasiKernelAt_subset_quasiKernel f52Sq_mem_quasiKernel_pair
        (f52Sq_pair_ne_zero (f52Reps_ne_zero i)) hi.1, hi.2⟩
    · rw [example_4_4_f52Sq_quasiKernel] at hpQ; obtain ⟨lam, a, b, rfl⟩ := hpQ
      obtain ⟨i, r, _, hfac⟩ := f52_factor_exists lam (fun h0 ↦ hp0 (by simp [h0]))
      refine ⟨f52Reps i, ⟨i, rfl⟩, ?_⟩
      rw [hfib i, Set.mem_sdiff, SetLike.mem_coe, Set.mem_singleton_iff, ← SetLike.mem_coe,
        (example_4_4_f52Sq_quasiKernelAt_rep_aux (f52Reps_ne_zero i)).1]
      exact ⟨⟨r * a, r * b, Prod.ext
        (by rw [Prod.smul_fst, smul_eq_mul, hfac, mul_assoc, ← f52Map_mul])
        (by rw [Prod.smul_snd, smul_eq_mul, hfac, mul_assoc, ← f52Map_mul])⟩, hp0⟩

/-- Example 4.4: internal direct sum
`(F_{5^2})^2 = Q_{(1, 1)}((F_{5^2})^2) ⊕ Q_{(γ, γ)}((F_{5^2})^2)`. -/
theorem example_4_4_f52Sq_directSum :
    let b : Fin 2 → F52NearField × F52NearField :=
      fun i ↦ if i = 0 then (1, 1) else (⟨QuadraticAlgebra.omega⟩, ⟨QuadraticAlgebra.omega⟩)
    let hbQ : ∀ i, b i ∈ quasiKernel F52NearField (F52NearField × F52NearField) := fun i ↦ by
      fin_cases i <;> exact f52Sq_mem_quasiKernel_pair
    let hb0 : ∀ i, b i ≠ 0 := fun i ↦ by
      fin_cases i <;> [exact f52Sq_pair_ne_zero one_ne_zero;
        exact f52Sq_pair_ne_zero (f52Rep_ne_zero 0)]
    DirectSum.IsInternal (fun i : Fin 2 ↦
      quasiKernelAt F52NearField (b i) (hbQ i) (hb0 i)) := by
  intro b hbQ hb0
  have hb1 : b 1 = (f52Rep 0, f52Rep 0) :=
    Prod.ext (DicksonNearField.ext (by ext <;> simp [b, f52Rep_val]))
      (DicksonNearField.ext (by ext <;> simp [b, f52Rep_val]))
  have hQ0 : (quasiKernelAt F52NearField (b 0) (hbQ 0) (hb0 0) :
      Set (F52NearField × F52NearField)) =
      {p | ∃ a b : ZMod 5, p = (⟨algebraMap (ZMod 5) F52 a⟩, ⟨algebraMap (ZMod 5) F52 b⟩)} := by
    simpa [b] using example_4_4_f52Sq_quasiKernelAt_one_one
  have hQ1 : (quasiKernelAt F52NearField (b 1) (hbQ 1) (hb0 1) :
      Set (F52NearField × F52NearField)) = {p | ∃ a b : ZMod 5,
        p = (f52Rep 0 * ⟨algebraMap (ZMod 5) F52 a⟩,
          f52Rep 0 * ⟨algebraMap (ZMod 5) F52 b⟩)} := by
    rw [quasiKernelAt_eq_of_addAt_eq (hbQ 1) (hb0 1) f52Sq_mem_quasiKernel_pair
      (f52Sq_pair_ne_zero (f52Rep_ne_zero 0)) (by rw [hb1])]
    exact (example_4_4_f52Sq_quasiKernelAt_rep 0).1
  refine directSum_isInternal_fin2 _ (fun u v huv ↦ ?_) (fun p ↦ ?_)
  · have hu := u.2; rw [← SetLike.mem_coe, hQ0] at hu; obtain ⟨a₁, a₂, ha⟩ := hu
    have hv := v.2; rw [← SetLike.mem_coe, hQ1] at hv; obtain ⟨b₁, b₂, hb⟩ := hv
    rw [ha, hb] at huv
    obtain ⟨ha1, hb1⟩ := f52_re_add_rep0_mul_im_eq_zero (congrArg Prod.fst huv)
    obtain ⟨ha2, hb2⟩ := f52_re_add_rep0_mul_im_eq_zero (congrArg Prod.snd huv)
    exact ⟨by rw [ha, ha1, ha2, f52Map_zero]; rfl,
      by rw [hb, hb1, hb2, f52Map_zero, mul_zero]; rfl⟩
  · exact ⟨⟨_, SetLike.mem_coe.mp (by rw [hQ0]; exact ⟨p.1.val.re, p.2.val.re, rfl⟩)⟩,
      ⟨_, SetLike.mem_coe.mp (by rw [hQ1]; exact ⟨p.1.val.im, p.2.val.im, rfl⟩)⟩,
      Prod.ext (f52_eq_re_add_rep0_mul_im p.1) (f52_eq_re_add_rep0_mul_im p.2)⟩

/-- **Erratum witness (Example 4.4, `draft20june2024.tex:772`)**: contrary to the claim that
`Q((F_{5^2})^2)` is closed under addition, `(1, 0)` and `(0, γ)` lie in
`quasiKernel F52NearField (F52NearField × F52NearField)` while their sum `(1, γ)` does not. -/
theorem example_4_4_erratum_not_add_closed :
    (¬ ∀ u v : F52NearField × F52NearField,
      u ∈ quasiKernel F52NearField (F52NearField × F52NearField) →
      v ∈ quasiKernel F52NearField (F52NearField × F52NearField) →
      u + v ∈ quasiKernel F52NearField (F52NearField × F52NearField)) ∧
    ((1, 0) : F52NearField × F52NearField) ∈
      quasiKernel F52NearField (F52NearField × F52NearField) ∧
    ((0, ⟨QuadraticAlgebra.omega⟩) : F52NearField × F52NearField) ∈
      quasiKernel F52NearField (F52NearField × F52NearField) ∧
    ((1, 0) + (0, ⟨QuadraticAlgebra.omega⟩) : F52NearField × F52NearField) ∉
      quasiKernel F52NearField (F52NearField × F52NearField) := by
  obtain ⟨h10, h0ω, h1ω⟩ := f52NearField_prod_quasiKernel_not_add_closed
  have hsum : ((1, 0) + (0, ⟨QuadraticAlgebra.omega⟩) : F52NearField × F52NearField) =
      (1, ⟨QuadraticAlgebra.omega⟩) := by ext <;> simp
  refine ⟨fun hcl ↦ h1ω (hsum ▸ hcl _ _ h10 h0ω), h10, h0ω, hsum ▸ h1ω⟩

end Example44F52Sq

/-! ### 3. Remark 4.6(1): Counterexample to Corollary 4.5 without regularity -/

section Remark46AndLemma47

/-- The non-regular left near-vector space `(ℝ^3, +, ★)` of Remark 4.6(1) with scalar action
`α ★ (x, y, z) = (α x, α^3 y, α^3 z)`. -/
@[ext]
structure RealCubicTwist where
  /-- First coordinate in `ℝ`. -/
  x : ℝ
  /-- Second coordinate in `ℝ`. -/
  y : ℝ
  /-- Third coordinate in `ℝ`. -/
  z : ℝ

namespace RealCubicTwist

instance : Zero RealCubicTwist := ⟨⟨0, 0, 0⟩⟩
instance : Add RealCubicTwist := ⟨fun u v ↦ ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩⟩
instance : Neg RealCubicTwist := ⟨fun u ↦ ⟨-u.x, -u.y, -u.z⟩⟩
instance : Sub RealCubicTwist := ⟨fun u v ↦ ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩⟩
instance : SMul ℝ RealCubicTwist := ⟨fun α u ↦ ⟨α * u.x, α ^ 3 * u.y, α ^ 3 * u.z⟩⟩

@[simp] theorem zero_x : (0 : RealCubicTwist).x = 0 := rfl
@[simp] theorem zero_y : (0 : RealCubicTwist).y = 0 := rfl
@[simp] theorem zero_z : (0 : RealCubicTwist).z = 0 := rfl
@[simp] theorem add_x (u v : RealCubicTwist) : (u + v).x = u.x + v.x := rfl
@[simp] theorem add_y (u v : RealCubicTwist) : (u + v).y = u.y + v.y := rfl
@[simp] theorem add_z (u v : RealCubicTwist) : (u + v).z = u.z + v.z := rfl
@[simp] theorem neg_x (u : RealCubicTwist) : (-u).x = -u.x := rfl
@[simp] theorem neg_y (u : RealCubicTwist) : (-u).y = -u.y := rfl
@[simp] theorem neg_z (u : RealCubicTwist) : (-u).z = -u.z := rfl
@[simp] theorem sub_x (u v : RealCubicTwist) : (u - v).x = u.x - v.x := rfl
@[simp] theorem sub_y (u v : RealCubicTwist) : (u - v).y = u.y - v.y := rfl
@[simp] theorem sub_z (u v : RealCubicTwist) : (u - v).z = u.z - v.z := rfl
@[simp] theorem smul_x (α : ℝ) (u : RealCubicTwist) : (α • u).x = α * u.x := rfl
@[simp] theorem smul_y (α : ℝ) (u : RealCubicTwist) : (α • u).y = α ^ 3 * u.y := rfl
@[simp] theorem smul_z (α : ℝ) (u : RealCubicTwist) : (α • u).z = α ^ 3 * u.z := rfl

instance : AddCommGroup RealCubicTwist where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  add_comm _ _ := by ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]

end RealCubicTwist

/-- Characterization of the quasi-kernel of `RealCubicTwist`: `v ∈ Q(RealCubicTwist)` if and
only if `v.x = 0` or `v.y = 0 ∧ v.z = 0`. -/
theorem mem_quasiKernel_realCubicTwist_iff {v : RealCubicTwist} :
    v ∈ quasiKernel ℝ RealCubicTwist ↔ v.x = 0 ∨ (v.y = 0 ∧ v.z = 0) := by
  rw [mem_quasiKernel_iff]; refine ⟨fun hv ↦ ?_, fun h α β ↦ ?_⟩
  · by_contra h; push Not at h; rcases h with ⟨hx, hyz⟩; obtain ⟨γ, hγ⟩ := hv 1 1
    have h1 := congrArg RealCubicTwist.x hγ
    have h2 := congrArg RealCubicTwist.y hγ
    have h3 := congrArg RealCubicTwist.z hγ
    simp only [RealCubicTwist.add_x, RealCubicTwist.add_y, RealCubicTwist.add_z,
      RealCubicTwist.smul_x, RealCubicTwist.smul_y, RealCubicTwist.smul_z, one_mul, one_pow,
      ← two_mul] at h1 h2 h3
    rw [mul_right_cancel₀ hx h1.symm] at h2 h3
    by_cases hy : v.y = 0
    · exact absurd (mul_right_cancel₀ (hyz hy) h3.symm) (by norm_num)
    · exact absurd (mul_right_cancel₀ hy h2.symm) (by norm_num)
  · rcases h with hx | ⟨hy, hz⟩
    · exact ⟨Real.signedCbrtOrderIso (α ^ 3 + β ^ 3), by
        ext <;> simp [hx, Real.signedCbrt_pow_three, add_mul]⟩
    · exact ⟨α + β, by ext <;> simp [hy, hz, add_mul]⟩

/-- `RealCubicTwist` is a left near-vector space over `ℝ`. -/
instance instNearVectorSpaceRealCubicTwist : NearVectorSpace ℝ RealCubicTwist where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by ext <;> simp [mul_pow, mul_assoc]
  smul_add _ _ _ := by ext <;> simp [mul_add]
  zero_smul _ := by ext <;> simp
  signElem_smul _ := by ext <;> simp [LeftNearField.signElem_eq_neg_one] <;> norm_num
  smul_free {u} hu {α β} h := by
    by_cases hx0 : u.x = 0
    · by_cases hy0 : u.y = 0
      · simpa [Real.signedCbrt_cube] using congrArg Real.signedCbrtOrderIso
          (mul_right_cancel₀ (fun h0 ↦ hu (by ext <;> assumption)) (congrArg RealCubicTwist.z h))
      · simpa [Real.signedCbrt_cube] using
          congrArg Real.signedCbrtOrderIso (mul_right_cancel₀ hy0 (congrArg RealCubicTwist.y h))
    · exact mul_right_cancel₀ hx0 (congrArg RealCubicTwist.x h)
  closure_quasiKernel := by
    rw [AddSubgroup.eq_top_iff']; intro u
    rw [show u = (⟨u.x, 0, 0⟩ : RealCubicTwist) + ⟨0, u.y, u.z⟩ by ext <;> simp]
    exact add_mem
      (AddSubgroup.subset_closure (mem_quasiKernel_realCubicTwist_iff.mpr (Or.inr ⟨rfl, rfl⟩)))
      (AddSubgroup.subset_closure (mem_quasiKernel_realCubicTwist_iff.mpr (Or.inl rfl)))

/-- The standard basis `{(1, 0, 0), (0, 1, 0), (0, 0, 1)}` of `RealCubicTwist`. -/
def realCubicTwistBasis : Fin 3 → RealCubicTwist := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]

@[simp] theorem realCubicTwistBasis_zero : realCubicTwistBasis 0 = ⟨1, 0, 0⟩ := by rfl
@[simp] theorem realCubicTwistBasis_one : realCubicTwistBasis 1 = ⟨0, 1, 0⟩ := by rfl
@[simp] theorem realCubicTwistBasis_two : realCubicTwistBasis 2 = ⟨0, 0, 1⟩ := by rfl

/-- `realCubicTwistBasis` is a scalar basis of `RealCubicTwist` over `ℝ`. -/
theorem isScalarBasis_realCubicTwist : IsScalarBasis ℝ realCubicTwistBasis := by
  rw [isScalarBasis_iff, scalarLinearIndependent_iff]
  refine ⟨⟨fun i ↦ by fin_cases i <;> rw [mem_quasiKernel_realCubicTwist_iff] <;> simp,
      fun c hc ↦ ?_⟩, le_antisymm le_top fun v _ ↦ ?_⟩
  · rw [Finsupp.sum_fintype c _ (fun _ ↦ by simp), Fin.sum_univ_three] at hc
    have h0 : c 0 = 0 := by simpa using congrArg RealCubicTwist.x hc
    have h1 : c 1 = 0 := by rw [← Real.signedCbrt_cube (c 1),
      show (c 1) ^ 3 = 0 by simpa using congrArg RealCubicTwist.y hc, Real.signedCbrt_zero]
    have h2 : c 2 = 0 := by rw [← Real.signedCbrt_cube (c 2),
      show (c 2) ^ 3 = 0 by simpa using congrArg RealCubicTwist.z hc, Real.signedCbrt_zero]
    exact Finsupp.ext fun i ↦ by fin_cases i <;> assumption
  · rw [show v = v.x • realCubicTwistBasis 0 +
        (Real.signedCbrtOrderIso v.y • realCubicTwistBasis 1 +
          Real.signedCbrtOrderIso v.z • realCubicTwistBasis 2) by
        ext <;> simp [Real.signedCbrt_pow_three]]
    exact (NearSubspace.span ℝ _).add_mem
      ((NearSubspace.span ℝ _).smul_mem _ (NearSubspace.subset_span ⟨0, rfl⟩))
      ((NearSubspace.span ℝ _).add_mem
        ((NearSubspace.span ℝ _).smul_mem _ (NearSubspace.subset_span ⟨1, rfl⟩))
        ((NearSubspace.span ℝ _).smul_mem _ (NearSubspace.subset_span ⟨2, rfl⟩)))

/-- Remark 4.6(1): `nearDim ℝ RealCubicTwist = 3`. -/
theorem nearDim_realCubicTwist : nearDim ℝ RealCubicTwist = 3 := by
  simpa using isScalarBasis_realCubicTwist.mk_eq_nearDim.symm

/-- `RealCubicTwist` fails regularity over `ℝ`. -/
theorem not_isRegular_realCubicTwist : ¬ IsRegular ℝ RealCubicTwist := by
  rw [isRegular_def]; intro hreg
  obtain ⟨lam, hlam, hcompat⟩ := (compatible_iff _ _ _).mp (hreg ⟨1, 0, 0⟩
    (mem_quasiKernel_realCubicTwist_iff.mpr (Or.inr ⟨rfl, rfl⟩))
    (fun h ↦ one_ne_zero (congrArg RealCubicTwist.x h))
    ⟨0, 1, 0⟩ (mem_quasiKernel_realCubicTwist_iff.mpr (Or.inl rfl))
    (fun h ↦ one_ne_zero (congrArg RealCubicTwist.y h)))
  rcases mem_quasiKernel_realCubicTwist_iff.mp hcompat with hx | ⟨hy, _⟩
  · simp at hx
  · exact hlam (by rw [← Real.signedCbrt_cube lam,
      (by simpa using hy : lam ^ 3 = 0), Real.signedCbrt_zero])

/-- The distinguished basis vector `e₁ = (1, 0, 0)` of `RealCubicTwist`. -/
def realCubicTwistE1 : RealCubicTwist := ⟨1, 0, 0⟩

/-- `realCubicTwistE1` lies in `quasiKernel ℝ RealCubicTwist`. -/
theorem realCubicTwistE1_mem_quasiKernel : realCubicTwistE1 ∈ quasiKernel ℝ RealCubicTwist :=
  mem_quasiKernel_realCubicTwist_iff.mpr (Or.inr ⟨rfl, rfl⟩)

/-- `realCubicTwistE1` is nonzero. -/
theorem realCubicTwistE1_ne_zero : realCubicTwistE1 ≠ 0 := fun h ↦
  one_ne_zero (congrArg RealCubicTwist.x h)

/-- The `x`-axis near-subspace `ℝ × {0} × {0}` of `RealCubicTwist`. -/
def realCubicTwistE1Subspace : NearSubspace ℝ RealCubicTwist where
  carrier := {v : RealCubicTwist | v.y = 0 ∧ v.z = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := fun ⟨hy₁, hz₁⟩ ⟨hy₂, hz₂⟩ ↦ ⟨by simp [hy₁, hy₂], by simp [hz₁, hz₂]⟩
  neg_mem' := fun ⟨hy, hz⟩ ↦ ⟨by simp [hy], by simp [hz]⟩
  smul_mem' := fun _ _ ⟨hy, hz⟩ ↦ ⟨by simp [hy], by simp [hz]⟩

@[simp] theorem mem_realCubicTwistE1Subspace_iff {v : RealCubicTwist} :
    v ∈ realCubicTwistE1Subspace ↔ v.y = 0 ∧ v.z = 0 := Iff.rfl

private theorem addAt_realCubicTwistE1 (α β : ℝ) : addAt ℝ realCubicTwistE1 α β = α + β := by
  rw [addAt_eq_iff realCubicTwistE1_mem_quasiKernel realCubicTwistE1_ne_zero]
  ext <;> simp [realCubicTwistE1]

private abbrev E1Ind := InducedNearField ℝ realCubicTwistE1
  realCubicTwistE1_mem_quasiKernel realCubicTwistE1_ne_zero

private theorem realCubicTwistE1_isDistributiveElem (r : ℝ) :
    LeftNearField.IsDistributiveElem E1Ind ⟨r⟩ := by
  rw [LeftNearField.isDistributiveElem_iff]; intro a b
  exact InducedNearField.ext <| by
    simp [InducedNearField.add_val, InducedNearField.mul_val, addAt_realCubicTwistE1, add_mul]

/-- Remark 4.6(1): `Q_{(1,0,0)}(RealCubicTwist) = ℝ × {0} × {0}` has dimension `1` both as a
near-subspace over `ℝ` and as a vector space over the distributive subring of `(ℝ)_{(1,0,0)}`. -/
theorem quasiKernelAt_realCubicTwist_e1 :
    let Q := quasiKernelAt ℝ realCubicTwistE1 realCubicTwistE1_mem_quasiKernel
      realCubicTwistE1_ne_zero
    let D := LeftNearField.DistributiveSubring (InducedNearField ℝ realCubicTwistE1
      realCubicTwistE1_mem_quasiKernel realCubicTwistE1_ne_zero)
    (Q : Set RealCubicTwist) = {v : RealCubicTwist | v.y = 0 ∧ v.z = 0} ∧
      Q = realCubicTwistE1Subspace.toAddSubgroup ∧
      nearDim ℝ realCubicTwistE1Subspace = 1 ∧ Module.rank D Q = 1 ∧
      (let _ := NearVectorSpace.ofModule (D := D) (V := ↥Q); nearDim D Q = 1) := by
  intro Q D
  have hQ_set : (Q : Set RealCubicTwist) = {v : RealCubicTwist | v.y = 0 ∧ v.z = 0} := by
    ext v; dsimp only [Q]
    rw [SetLike.mem_coe, mem_quasiKernelAt_iff_forall_addAt, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_,
      fun ⟨hy, hz⟩ α β ↦ by ext <;> simp [addAt_realCubicTwistE1, hy, hz, add_mul]⟩
    have hy := congrArg RealCubicTwist.y (h 1 1); have hz := congrArg RealCubicTwist.z (h 1 1)
    simp only [addAt_realCubicTwistE1, RealCubicTwist.add_y, RealCubicTwist.add_z,
      RealCubicTwist.smul_y, RealCubicTwist.smul_z, one_pow, one_mul] at hy hz
    exact ⟨by linarith, by linarith⟩
  have hdim_sub : nearDim ℝ realCubicTwistE1Subspace = 1 := by
    let θ : NearVectorSpaceLinearEquiv ℝ realCubicTwistE1Subspace ℝ :=
      { toFun := fun w ↦ w.1.x, invFun := fun r ↦ ⟨⟨r, 0, 0⟩, ⟨rfl, rfl⟩⟩
        left_inv := fun w ↦ Subtype.ext (by ext <;> simp [w.2.1, w.2.2])
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    let _ := NearVectorSpace.ofModule (D := ℝ) (V := ℝ)
    rw [nearDim_eq_of_equiv θ, nearDim_self]
  have hrank : Module.rank D Q = 1 := by
    dsimp only [D]
    let toD : Q → LeftNearField.DistributiveSubring E1Ind :=
      fun w ↦ ⟨⟨(w : RealCubicTwist).x⟩, realCubicTwistE1_isDistributiveElem _⟩
    let e : Q ≃ₗ[LeftNearField.DistributiveSubring E1Ind]
        LeftNearField.DistributiveSubring E1Ind :=
      { toFun := toD, invFun := fun d ↦ ⟨⟨(d : E1Ind).val, 0, 0⟩,
          SetLike.mem_coe.mp (by rw [hQ_set]; exact ⟨rfl, rfl⟩)⟩
        left_inv := fun w ↦ Subtype.ext <| by
          have hw : (w : RealCubicTwist) ∈ {v : RealCubicTwist | v.y = 0 ∧ v.z = 0} :=
            hQ_set ▸ w.2
          ext <;> simp [toD, hw.1, hw.2]
        right_inv := fun _ ↦ rfl
        map_add' := fun u v ↦ LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <| by
          change (u : RealCubicTwist).x + (v : RealCubicTwist).x =
            ((toD u + toD v : LeftNearField.DistributiveSubring E1Ind) : E1Ind).val
          rw [LeftNearField.DistributiveSubring.coe_add, InducedNearField.add_val,
            addAt_realCubicTwistE1]
        map_smul' := fun d w ↦ LeftNearField.DistributiveSubring.ext <| InducedNearField.ext <| by
          dsimp only [RingHom.id_apply]
          have hL : (toD (d • w) : E1Ind).val = (d : E1Ind).val * (w : RealCubicTwist).x := by
            change ((d • w : Q) : RealCubicTwist).x = _
            rw [quasiKernelAt_coe_smul, RealCubicTwist.smul_x]
          rw [hL, smul_eq_mul, LeftNearField.DistributiveSubring.coe_mul,
            InducedNearField.mul_val] }
    rw [e.rank_eq, Module.rank_self]
  have hdim_D : (let _ := NearVectorSpace.ofModule (D := D) (V := ↥Q); nearDim D Q = 1) := by
    dsimp only; let _ := NearVectorSpace.ofModule (D := D) (V := ↥Q)
    rw [nearDim_eq_rank_of_divisionRing D Q, hrank]
  exact ⟨hQ_set, SetLike.coe_injective hQ_set, hdim_sub, hrank, hdim_D⟩

/-- **Remark 4.6(1)**: Corollary 4.5 fails without regularity. `RealCubicTwist` has dimension `3`
over `ℝ`, while `Q_{(1, 0, 0)}(RealCubicTwist) = ℝ × {0} × {0}` has dimension `1`. -/
theorem remark_4_6_1_counterexample :
    (∃ (F : Type) (_ : LeftNearField F) (V : Type) (_ : AddCommGroup V) (_ : SMul F V)
      (_ : NearVectorSpace F V) (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
      let D := LeftNearField.DistributiveSubring (InducedNearField F u hu hu0)
      let _ := NearVectorSpace.ofModule (D := D) (V := ↥(quasiKernelAt F u hu hu0))
      ¬ IsRegular F V ∧ nearDim F V = 3 ∧ nearDim D (quasiKernelAt F u hu hu0) = 1 ∧
        nearDim F V ≠ nearDim D (quasiKernelAt F u hu hu0)) ∧
    ¬ ∀ (F : Type) [LeftNearField F] (V : Type) [AddCommGroup V] [SMul F V]
      [NearVectorSpace F V] (u : V) (hu : u ∈ quasiKernel F V) (hu0 : u ≠ 0),
      let D := LeftNearField.DistributiveSubring (InducedNearField F u hu hu0)
      let _ := NearVectorSpace.ofModule (D := D) (V := ↥(quasiKernelAt F u hu hu0))
      nearDim F V = nearDim D (quasiKernelAt F u hu hu0) := by
  have hwit := quasiKernelAt_realCubicTwist_e1; have hne : (3 : Cardinal) ≠ 1 := by norm_num
  refine ⟨⟨ℝ, inferInstance, RealCubicTwist, inferInstance, inferInstance, inferInstance,
    realCubicTwistE1, realCubicTwistE1_mem_quasiKernel, realCubicTwistE1_ne_zero,
    not_isRegular_realCubicTwist, nearDim_realCubicTwist, hwit.2.2.2.2,
    by rw [nearDim_realCubicTwist, hwit.2.2.2.2]; exact hne⟩, fun hall ↦ ?_⟩
  have hbad := hall ℝ RealCubicTwist realCubicTwistE1 realCubicTwistE1_mem_quasiKernel
    realCubicTwistE1_ne_zero
  dsimp only at hbad; rw [nearDim_realCubicTwist, hwit.2.2.2.2] at hbad; exact hne hbad

/-! ### 4. Literal counterexample to Lemma 4.7 (`draft20june2024.tex:847`) -/

/-- The two canonical regular near-subspaces `W 0 = ℝ × {0} × {0}` and `W 1 = {0} × ℝ × ℝ` of
`RealCubicTwist`. -/
def realCubicTwistSubspace : Fin 2 → NearSubspace ℝ RealCubicTwist
  | 0 => realCubicTwistE1Subspace
  | 1 => { carrier := {v : RealCubicTwist | v.x = 0}, zero_mem' := rfl
           add_mem' := fun ha hb ↦ by simp [show _ = (0 : ℝ) from ha, show _ = (0 : ℝ) from hb]
           neg_mem' := fun ha ↦ by simp [show _ = (0 : ℝ) from ha]
           smul_mem' := fun _ _ ha ↦ by simp [show _ = (0 : ℝ) from ha] }

@[simp] theorem mem_realCubicTwistSubspace_zero_iff {v : RealCubicTwist} :
    v ∈ realCubicTwistSubspace 0 ↔ v.y = 0 ∧ v.z = 0 := Iff.rfl

@[simp] theorem mem_realCubicTwistSubspace_one_iff {v : RealCubicTwist} :
    v ∈ realCubicTwistSubspace 1 ↔ v.x = 0 := Iff.rfl

private theorem isMaximalRegular_realCubicTwistSubspace (i : Fin 2) (e : RealCubicTwist)
    (heW : e ∈ realCubicTwistSubspace i) (heQ : e ∈ quasiKernel ℝ RealCubicTwist) (he0 : e ≠ 0)
    (hreg : ∀ u v : realCubicTwistSubspace i,
      (u : RealCubicTwist) + v ∈ quasiKernel ℝ RealCubicTwist)
    (hmax : ∀ q ∈ quasiKernel ℝ RealCubicTwist, q ≠ 0 →
      (∃ lam : ℝ, lam ≠ 0 ∧ q + lam • e ∈ quasiKernel ℝ RealCubicTwist) →
      q ∈ realCubicTwistSubspace i) : IsMaximalRegular ℝ (realCubicTwistSubspace i) := by
  rw [isMaximalRegular_def]
  refine ⟨fun hbot ↦ he0 (NearSubspace.mem_bot.mp (by rw [← hbot]; exact heW)),
    (isRegular_def _ _).mpr fun u _ _ v _ _ ↦ (compatible_iff _ _ _).mpr ⟨1, one_ne_zero,
      (NearSubspace.mem_quasiKernel_coe_iff _).mpr
        (by rw [NearVectorSpace.one_smul]; exact hreg u v)⟩,
    fun W' hle hreg' ↦ le_antisymm ?_ hle⟩
  change W'.toAddSubgroup ≤ (realCubicTwistSubspace i).toAddSubgroup
  rw [← NearSubspace.closure_inter_quasiKernel W', AddSubgroup.closure_le]
  rintro q ⟨hqW', hqQ⟩; rcases eq_or_ne q 0 with rfl | hq0
  · exact zero_mem _
  · obtain ⟨lam, hlam, hsum⟩ := (compatible_iff _ _ _).mp ((isRegular_def _ _).mp hreg'
      ⟨q, hqW'⟩ ((NearSubspace.mem_quasiKernel_coe_iff _).mpr hqQ)
      (fun h ↦ hq0 (congrArg Subtype.val h)) ⟨e, hle heW⟩
      ((NearSubspace.mem_quasiKernel_coe_iff _).mpr heQ) (fun h ↦ he0 (congrArg Subtype.val h)))
    exact hmax q hqQ hq0 ⟨lam, hlam, (NearSubspace.mem_quasiKernel_coe_iff _).mp hsum⟩

/-- `realCubicTwistSubspace` is a two-component regular decomposition family of `RealCubicTwist`.
-/
theorem isRegularDecompFamily_realCubicTwist :
    IsRegularDecompFamily ℝ realCubicTwistSubspace := by
  rw [isRegularDecompFamily_def]
  refine ⟨fun i ↦ ?_, directSum_isInternal_fin2 _ (fun u v huv ↦ ?_) (fun v ↦ ?_)⟩
  · fin_cases i
    · refine isMaximalRegular_realCubicTwistSubspace 0 realCubicTwistE1 ⟨rfl, rfl⟩
        realCubicTwistE1_mem_quasiKernel realCubicTwistE1_ne_zero
        (fun u v ↦ mem_quasiKernel_realCubicTwist_iff.mpr
          (Or.inr ⟨by simp [u.2.1, v.2.1], by simp [u.2.2, v.2.2]⟩))
        (fun q hqQ _ ⟨lam, hlam, hsum⟩ ↦ ?_)
      rcases mem_quasiKernel_realCubicTwist_iff.mp hqQ with hx | hyz
      · rcases mem_quasiKernel_realCubicTwist_iff.mp hsum with h1 | h2
        · exact absurd (by simpa [realCubicTwistE1, hx] using h1) hlam
        · exact by simpa [realCubicTwistE1] using h2
      · exact hyz
    · refine isMaximalRegular_realCubicTwistSubspace 1 ⟨0, 1, 0⟩ rfl
        (mem_quasiKernel_realCubicTwist_iff.mpr (Or.inl rfl))
        (fun h ↦ one_ne_zero (congrArg RealCubicTwist.y h))
        (fun u v ↦ mem_quasiKernel_realCubicTwist_iff.mpr (Or.inl (by
          simp [show (u : RealCubicTwist).x = 0 from u.2,
            show (v : RealCubicTwist).x = 0 from v.2])))
        (fun q hqQ _ ⟨lam, hlam, hsum⟩ ↦ ?_)
      rcases mem_quasiKernel_realCubicTwist_iff.mp hqQ with hx | ⟨hy, _⟩
      · exact hx
      · rcases mem_quasiKernel_realCubicTwist_iff.mp hsum with h1 | ⟨h2, _⟩
        · exact by simpa using h1
        · exact absurd (by rw [← Real.signedCbrt_cube lam,
            (by simpa [hy] using h2 : lam ^ 3 = 0), Real.signedCbrt_zero]) hlam
  · refine ⟨RealCubicTwist.ext ?_ u.2.1 u.2.2, RealCubicTwist.ext v.2 ?_ ?_⟩
    · simpa [show (v : RealCubicTwist).x = 0 from v.2] using congrArg RealCubicTwist.x huv
    · simpa [show (u : RealCubicTwist).y = 0 from u.2.1] using congrArg RealCubicTwist.y huv
    · simpa [show (u : RealCubicTwist).z = 0 from u.2.2] using congrArg RealCubicTwist.z huv
  · exact ⟨⟨⟨v.x, 0, 0⟩, ⟨rfl, rfl⟩⟩, ⟨⟨0, v.y, v.z⟩, rfl⟩, by ext <;> simp⟩

/-- **Literal counterexample to Lemma 4.7 (`draft20june2024.tex:847`)**: in `RealCubicTwist` with
regular decomposition family `realCubicTwistSubspace`, the vector `v = (1, 0, 0)` has regular
components `c = ![⟨1, 0, 0⟩, 0]`, so `span {c 1} = ⊥` is not maximal regular in `span {v}`,
refuting the claim that `{span (c i)}_{i ∈ I}` is always a regular decomposition family for
`span {v}`. -/
theorem lemma_4_7_literal_counterexample :
    (∃ (F : Type) (_ : ScalarGroup F) (V : Type) (_ : AddCommGroup V) (_ : SMul F V)
      (_ : NearVectorSpace F V) (I : Type) (_ : DecidableEq I) (W : I → NearSubspace F V)
      (v : V) (c : I → V) (_ : IsRegularComponents F W v c)
      (hcS : ∀ i, c i ∈ NearSubspace.span F {v}),
      ¬ IsRegularDecompFamily F
        (fun i ↦ NearSubspace.span F {(⟨c i, hcS i⟩ : NearSubspace.span F {v})})) ∧
    ¬ ∀ (F : Type) [ScalarGroup F] (V : Type) [AddCommGroup V] [SMul F V] [NearVectorSpace F V]
      (I : Type) [DecidableEq I] (W : I → NearSubspace F V) (v : V) (c : I → V)
      (_ : IsRegularComponents F W v c) (hcS : ∀ i, c i ∈ NearSubspace.span F {v}),
      IsRegularDecompFamily F
        (fun i ↦ NearSubspace.span F {(⟨c i, hcS i⟩ : NearSubspace.span F {v})}) := by
  let c : Fin 2 → RealCubicTwist := ![realCubicTwistE1, 0]
  have hc : IsRegularComponents ℝ realCubicTwistSubspace realCubicTwistE1 c := by
    rw [isRegularComponents_iff]
    refine ⟨isRegularDecompFamily_realCubicTwist, fun i ↦ ?_, Set.toFinite _, ?_⟩
    · fin_cases i <;> [exact ⟨rfl, rfl⟩; exact rfl]
    · rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]; simp [c]
  have hcS : ∀ i : Fin 2, c i ∈ NearSubspace.span ℝ {realCubicTwistE1} := fun i ↦ by
    fin_cases i <;> [exact NearSubspace.subset_span rfl; exact (NearSubspace.span ℝ _).zero_mem]
  have hnot : ¬ IsRegularDecompFamily ℝ (fun i : Fin 2 ↦
      NearSubspace.span ℝ {(⟨c i, hcS i⟩ : NearSubspace.span ℝ {realCubicTwistE1})}) := fun hfam ↦
    ((isMaximalRegular_def _ _).mp (((isRegularDecompFamily_def _ _).mp hfam).1 1)).1
      (le_antisymm (NearSubspace.span_le.mpr (Set.singleton_subset_iff.mpr
        (NearSubspace.mem_bot.mpr (Subtype.ext rfl)))) bot_le)
  exact ⟨⟨ℝ, inferInstance, RealCubicTwist, inferInstance, inferInstance, inferInstance,
    Fin 2, inferInstance, realCubicTwistSubspace, realCubicTwistE1, c, hc, hcS, hnot⟩,
    fun hall ↦ hnot
      (hall ℝ RealCubicTwist (Fin 2) realCubicTwistSubspace realCubicTwistE1 c hc hcS)⟩

end Remark46AndLemma47

end Papers.arxiv_2407_17134
