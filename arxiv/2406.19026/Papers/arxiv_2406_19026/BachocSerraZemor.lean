module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Santonastaso, "Completely
   decomposable rank-metric codes", arXiv:2406.19026, https://arxiv.org/abs/2406.19026, DOI:
   https://doi.org/10.1016/j.laa.2025.07.037. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19026.Defs

import all Papers.arxiv_2406_19026.BachocSerraZemorDescent
import all Papers.arxiv_2406_19026.BachocSerraZemorExtension
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.AdjoinRoot

/-!
# Classification of Critical Pairs in Prime-Degree Finite Field Extensions

Formalization of Theorem 2.5 Part 1 (`teo:bachocserrazemorclass` Part 1, citing
Bachoc–Serra–Zémor 2017, Theorem 3) from Paolo Santonastaso, *"Completely decomposable
rank-metric codes"* (`arXiv:2406.19026`): in a finite field extension `E / F` of prime degree `m`,
every pair of `F`-subspaces `U₁, U₂ ≤ E` with `2 ≤ dim_F U₁, dim_F U₂`, `dim_F (U₁ U₂) ≤ m - 2`,
and `dim_F (U₁ U₂) = dim_F U₁ + dim_F U₂ - 1` consists of twisted geometric progressions with a
common nonzero ratio `λ ∈ E`.

## Source correspondence

* `mainnew2.tex`, Subsection 2.2 (L354–361):
  `bachocSerraZemor_criticalPair_part1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_19026

open Module Submodule Polynomial

universe u v

/-! ### 4. Symmetric Case: Coprime Extension Splitting via Multiplication Operator -/

section SymmetricSplitting

variable {F E : Type v} [Field F] [Field E] [Algebra F E]

private noncomputable def hornerPoly (P : Polynomial F) : ℕ → Polynomial F
  | 0 => 1
  | k + 1 => X * hornerPoly P k + C (P.coeff (P.natDegree - 1 - k))

private lemma hornerPoly_monic_deg {P : Polynomial F} (k : ℕ) :
    (hornerPoly P k).Monic ∧ (hornerPoly P k).natDegree = k := by
  induction k with
  | zero => exact ⟨monic_one, natDegree_one⟩
  | succ k ih =>
    have hXq : (X * hornerPoly P k).Monic := monic_X.mul ih.1
    have hXq_deg : (X * hornerPoly P k).natDegree = k + 1 := by
      rw [natDegree_X_mul ih.1.ne_zero, ih.2]
    refine ⟨hXq.add_of_left ?_, ?_⟩
    · rw [degree_eq_natDegree hXq.ne_zero, hXq_deg]
      exact lt_of_le_of_lt degree_C_le (by norm_cast; omega)
    · rw [hornerPoly, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C, hXq_deg]; omega),
        hXq_deg]

private lemma hornerPoly_top {P : Polynomial F} (hP : P.Monic) : hornerPoly P P.natDegree = P := by
  have hcoeff : ∀ k ≤ P.natDegree, ∀ i : ℕ,
      (hornerPoly P k).coeff i = if i ≤ k then P.coeff (P.natDegree - k + i) else 0 := fun k ↦ by
    induction k with
    | zero => intro _ i; rcases i with _ | i <;> simp [hornerPoly, hP.coeff_natDegree, coeff_one]
    | succ k ih =>
      intro hk i; rw [hornerPoly, coeff_add, coeff_C]; rcases i with _ | i
      · simp only [mul_coeff_zero, coeff_X_zero, zero_mul, zero_add, ite_true, Nat.zero_le,
          add_zero]
        congr 1; omega
      · rw [coeff_X_mul, ite_eq_right (Nat.succ_ne_zero i), add_zero, ih (by omega)]
        split_ifs <;> first | rfl | omega | (congr 1; omega)
  ext i; rw [hcoeff P.natDegree le_rfl i, Nat.sub_self, zero_add]
  split_ifs with hi; · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

private lemma horner_wu_mem {A : Submodule F E} {a b₀ b₁ : E} {P : Polynomial F}
    (hP_monic : P.Monic) (hd_ge : 2 ≤ P.natDegree) [Fact (Irreducible (P.map (algebraMap F E)))]
    (uA : Fin P.natDegree → A)
    (hstep_mod : ∀ j : ℕ, (hj : j + 1 < P.natDegree) →
      b₁ * (uA ⟨j, by omega⟩).1 - b₀ * (uA ⟨j + 1, hj⟩).1 ∈ leftMulSubspace a A)
    (htop_mod : b₁ * (uA ⟨P.natDegree - 1, by omega⟩).1 +
      ∑ i : Fin P.natDegree, P.coeff i.1 • (b₀ * (uA i).1) ∈ leftMulSubspace a A) :
    let α := AdjoinRoot.root (P.map (algebraMap F E))
    let rK : ℕ → extK F E P := fun j ↦
      aeval (⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : extK F E P)
        (hornerPoly P (P.natDegree - 1 - j))
    let ι := algebraMap E (ExtF F E P)
    (ι b₁ - α * ι b₀) * (∑ j : Fin P.natDegree, (rK j.1 : ExtF F E P) * ι (uA j).1) ∈
      leftMulSubspace (ι a) (extSub F E P A) := by
  let α : ExtF F E P := AdjoinRoot.root (P.map (algebraMap F E))
  have hα_root : aeval α P = 0 := by
    rw [← aeval_map_algebraMap E, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  let rK : ℕ → extK F E P := fun j ↦
    aeval (⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : extK F E P)
      (hornerPoly P (P.natDegree - 1 - j))
  have hrK_coe : ∀ j, (rK j : ExtF F E P) = aeval α (hornerPoly P (P.natDegree - 1 - j)) :=
    fun j ↦ (aeval_algHom_apply (extK F E P).val
      (⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : extK F E P) _).symm
  let ι := algebraMap E (ExtF F E P)
  have hmem_L : ∀ x ∈ leftMulSubspace a A, ι x ∈ leftMulSubspace (ι a) (extSub F E P A) :=
    fun x hx ↦ by rw [← extSub_lmul]; exact subset_span ⟨x, hx, rfl⟩
  have hsum_L : (∑ j : Fin (P.natDegree - 1), (rK j.1 : ExtF F E P) *
        ι (b₁ * (uA ⟨j.1, by omega⟩).1 - b₀ * (uA ⟨j.1 + 1, by omega⟩).1)) +
      ι (b₁ * (uA ⟨P.natDegree - 1, by omega⟩).1 +
        ∑ i : Fin P.natDegree, P.coeff i.1 • (b₀ * (uA i).1)) ∈
      leftMulSubspace (ι a) (extSub F E P A) :=
    Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (rK j.1) (hmem_L _ (hstep_mod j.1 (by omega)))) (hmem_L _ htop_mod)
  have hr_top : (rK (P.natDegree - 1) : ExtF F E P) = 1 := by
    rw [hrK_coe, Nat.sub_self, hornerPoly, map_one]
  have hr_rec : ∀ j < P.natDegree - 1, (rK j : ExtF F E P) =
      α * (rK (j + 1) : ExtF F E P) + algebraMap F (ExtF F E P) (P.coeff (j + 1)) := fun j hj ↦ by
    rw [hrK_coe, hrK_coe, show P.natDegree - 1 - j = (P.natDegree - 1 - (j + 1)) + 1 by omega,
      hornerPoly, map_add, map_mul, aeval_X, aeval_C,
      show P.natDegree - 1 - (P.natDegree - 1 - (j + 1)) = j + 1 by omega]
  have hr_zero : -(α * (rK 0 : ExtF F E P)) = algebraMap F (ExtF F E P) (P.coeff 0) := by
    have h0 : aeval α (hornerPoly P P.natDegree) = 0 := by rw [hornerPoly_top hP_monic, hα_root]
    rw [show P.natDegree = (P.natDegree - 1) + 1 by omega, hornerPoly, map_add, map_mul, aeval_X,
      aeval_C, show P.natDegree - 1 - (P.natDegree - 1) = 0 by omega,
      show P.natDegree - 1 = P.natDegree - 1 - 0 by omega, ← hrK_coe 0] at h0
    exact (eq_neg_of_add_eq_zero_right h0).symm
  have hsplit : ∀ f : Fin P.natDegree → ExtF F E P, ∑ j : Fin P.natDegree, f j =
      (∑ j : Fin (P.natDegree - 1), f ⟨j.1, by omega⟩) + f ⟨P.natDegree - 1, by omega⟩ :=
    fun f ↦ by
      rw [Fintype.sum_equiv (finCongr (by omega : P.natDegree = (P.natDegree - 1) + 1)) f
        (fun j ↦ f ⟨j.1, by omega⟩) fun _ ↦ rfl, Fin.sum_univ_castSucc]; rfl
  have hsplit0 : ∀ f : Fin P.natDegree → ExtF F E P, ∑ j : Fin P.natDegree, f j =
      f ⟨0, by omega⟩ + ∑ j : Fin (P.natDegree - 1), f ⟨j.1 + 1, by omega⟩ := fun f ↦ by
    rw [Fintype.sum_equiv (finCongr (by omega : P.natDegree = (P.natDegree - 1) + 1)) f
      (fun j ↦ f ⟨j.1, by omega⟩) fun _ ↦ rfl, Fin.sum_univ_succ]; rfl
  have hιF : ∀ c : F, algebraMap F (ExtF F E P) c = ι (algebraMap F E c) :=
    fun c ↦ IsScalarTower.algebraMap_apply F E (ExtF F E P) c
  have hEq_wu : (ι b₁ - α * ι b₀) * (∑ j : Fin P.natDegree, (rK j.1 : ExtF F E P) * ι (uA j).1) =
      (∑ j : Fin (P.natDegree - 1), (rK j.1 : ExtF F E P) *
        ι (b₁ * (uA ⟨j.1, by omega⟩).1 - b₀ * (uA ⟨j.1 + 1, by omega⟩).1)) +
      ι (b₁ * (uA ⟨P.natDegree - 1, by omega⟩).1 +
        ∑ i : Fin P.natDegree, P.coeff i.1 • (b₀ * (uA i).1)) := by
    simp only [sub_mul, Finset.mul_sum, Finset.sum_sub_distrib, map_add, map_sub, map_mul, map_sum,
      Algebra.smul_def, ← hιF]
    rw [hsplit (fun j : Fin P.natDegree ↦ ι b₁ * ((rK j.1 : ExtF F E P) * ι (uA j).1)),
      hsplit0 (fun j : Fin P.natDegree ↦ α * ι b₀ * ((rK j.1 : ExtF F E P) * ι (uA j).1)),
      hsplit0 (fun j : Fin P.natDegree ↦
        algebraMap F (ExtF F E P) (P.coeff j.1) * (ι b₀ * ι (uA j).1))]
    simp only [hr_top, one_mul, mul_sub, Finset.sum_sub_distrib]
    have hterm0 : -(α * ι b₀ * ((rK 0 : ExtF F E P) * ι (uA ⟨0, by omega⟩).1)) =
        algebraMap F (ExtF F E P) (P.coeff 0) * (ι b₀ * ι (uA ⟨0, by omega⟩).1) := by
      rw [← hr_zero]; ring
    have hmid : ∑ j : Fin (P.natDegree - 1),
        (ι b₁ * ((rK j.1 : ExtF F E P) * ι (uA ⟨j.1, by omega⟩).1) -
          α * ι b₀ * ((rK (j.1 + 1) : ExtF F E P) * ι (uA ⟨j.1 + 1, by omega⟩).1)) =
        ∑ j : Fin (P.natDegree - 1), ((rK j.1 : ExtF F E P) * (ι b₁ * ι (uA ⟨j.1, by omega⟩).1) -
          (rK j.1 : ExtF F E P) * (ι b₀ * ι (uA ⟨j.1 + 1, by omega⟩).1) +
          algebraMap F (ExtF F E P) (P.coeff (j.1 + 1)) *
            (ι b₀ * ι (uA ⟨j.1 + 1, by omega⟩).1)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hr_rec j.1 j.isLt]; ring
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hmid
    linear_combination hterm0 + hmid
  dsimp only; rw [hEq_wu]; exact hsum_L

private noncomputable def splitMulQuot
    (A : Submodule F E) (a : E) (haA : a ∈ A) (x : E) (hx : x ∈ A) :
    (A ⧸ span F ({(⟨a, haA⟩ : A)} : Set A)) →ₗ[F]
      (subspaceMul A A ⧸ (leftMulSubspace a A).comap (subspaceMul A A).subtype) :=
  liftQ (span F ({(⟨a, haA⟩ : A)} : Set A))
    ((mkQ ((leftMulSubspace a A).comap (subspaceMul A A).subtype)).comp
      ({ toFun := fun y ↦ ⟨x * y.1, mul_mem_subspaceMul hx y.2⟩
         map_add' := fun _ _ ↦ Subtype.ext (mul_add _ _ _)
         map_smul' := fun _ _ ↦ Subtype.ext (mul_smul_comm _ _ _) } : A →ₗ[F] subspaceMul A A))
    (by rw [span_singleton_le_iff_mem, LinearMap.mem_ker]
        change Submodule.Quotient.mk ⟨x * a, _⟩ =
          (0 : subspaceMul A A ⧸ (leftMulSubspace a A).comap (subspaceMul A A).subtype)
        rw [Submodule.Quotient.mk_eq_zero]
        exact mem_leftMulSubspace_iff.mpr ⟨x, hx, mul_comm a x⟩)

private lemma splitMulQuot_apply {A : Submodule F E} {a : E} (haA : a ∈ A) {x : E} (hx : x ∈ A)
    (y : A) :
    splitMulQuot A a haA x hx (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨x * y.1, mul_mem_subspaceMul hx y.2⟩ := rfl

private lemma splitMulQuot_bij [Finite E] {A : Submodule F E} {a : E} (haA : a ∈ A) (ha0 : a ≠ 0)
    (hA2 : finrank F (subspaceMul A A) = 2 * finrank F A - 1)
    (hsmall : ∀ e : E, e ∉ Set.range (algebraMap F E) → finrank F ↥(A ⊓ leftMulSubspace e A) ≤ 1)
    {x : E} (hx : x ∈ A) (hx_na : x ∉ span F ({a} : Set E)) :
    Function.Bijective (splitMulQuot A a haA x hx) := by
  have _ : FiniteDimensional F E := Finite.of_finite
  set r := finrank F A; let Fa := span F ({(⟨a, haA⟩ : A)} : Set A)
  let aA := (leftMulSubspace a A).comap (subspaceMul A A).subtype
  have hFa_ne : (⟨a, haA⟩ : A) ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
  have hAr : 1 ≤ r := Nat.pos_of_ne_zero fun h0 ↦ ha0 <| by
    have hbot : A = ⊥ := Submodule.finrank_eq_zero.mp h0
    simpa [hbot] using haA
  have hdimV : finrank F (A ⧸ Fa) = r - 1 := by
    have h1 := finrank_quotient_add_finrank Fa
    rw [finrank_span_singleton (K := F) hFa_ne] at h1; omega
  have hdimW : finrank F (subspaceMul A A ⧸ aA) = r - 1 := by
    have h1 := finrank_quotient_add_finrank aA
    have hmap : aA.map (subspaceMul A A).subtype = leftMulSubspace a A :=
      map_comap_eq_self (by rw [range_subtype]; exact lmul_le_smul haA)
    have haA_dim : finrank F aA = r := by
      have h := (equivMapOfInjective (subspaceMul A A).subtype (injective_subtype _) aA).finrank_eq
      rwa [hmap, finrank_lmul ha0] at h
    rw [haA_dim, hA2] at h1; omega
  have hinj : Function.Injective (splitMulQuot A a haA x hx) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro v hv
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Fa v
    rw [LinearMap.mem_ker, splitMulQuot_apply, Submodule.Quotient.mk_eq_zero] at hv
    have hx0 : x ≠ 0 := fun h0 ↦ hx_na (h0 ▸ Submodule.zero_mem _)
    have hxa : x⁻¹ * a ∉ Set.range (algebraMap F E) := by
      rintro ⟨c, hc⟩
      have hc0 : c ≠ 0 := fun h0 ↦ ha0
        ((mul_eq_zero.mp (show x⁻¹ * a = 0 by rw [← hc, h0, map_zero])).resolve_left
          (inv_ne_zero hx0))
      refine hx_na (mem_span_singleton.mpr ⟨c⁻¹, ?_⟩)
      rw [show a = c • x by
        rw [Algebra.smul_def, hc, mul_comm _ a, mul_assoc, inv_mul_cancel₀ hx0, mul_one],
        inv_smul_smul₀ hc0]
    have hdim_le : finrank F ↥(leftMulSubspace x A ⊓ leftMulSubspace a A) ≤ 1 := by
      rw [← lmul_mul_inv hx0 (leftMulSubspace a A), ← lmul_inf hx0, finrank_lmul hx0, ← lmul_mul]
      exact hsmall (x⁻¹ * a) hxa
    have hspan_le : span F ({x * a} : Set E) ≤ leftMulSubspace x A ⊓ leftMulSubspace a A :=
      (span_singleton_le_iff_mem _ _).mpr ⟨mem_leftMulSubspace_iff.mpr ⟨a, haA, rfl⟩,
        mem_leftMulSubspace_iff.mpr ⟨x, hx, mul_comm a x⟩⟩
    have hEq_inf : span F ({x * a} : Set E) = leftMulSubspace x A ⊓ leftMulSubspace a A :=
      eq_of_le_of_finrank_eq hspan_le
        (by have := finrank_span_singleton (K := F) (mul_ne_zero hx0 ha0)
            have := finrank_mono hspan_le; omega)
    rcases mem_span_singleton.mp (hEq_inf ▸ ⟨mem_leftMulSubspace_iff.mpr ⟨y.1, y.2, rfl⟩, hv⟩ :
        x * y.1 ∈ span F ({x * a} : Set E)) with ⟨c, hc⟩
    have hy_eq : y = c • ⟨a, haA⟩ := Subtype.ext <| mul_left_cancel₀ hx0 <| by
      rw [SetLike.val_smul, mul_smul_comm]; exact hc.symm
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, hy_eq]
    exact Submodule.smul_mem _ c (subset_span rfl)
  exact ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hdimV.trans hdimW.symm)).mp hinj⟩

private lemma exists_split_poly_vec [Finite E] (hm : (finrank F E).Prime) {A : Submodule F E}
    (hA3 : 3 ≤ finrank F A) (hA2 : finrank F (subspaceMul A A) = 2 * finrank F A - 1)
    (hsmall : ∀ e : E, e ∉ Set.range (algebraMap F E) → finrank F ↥(A ⊓ leftMulSubspace e A) ≤ 1) :
    ∃ (a b₀ b₁ : E) (haA : a ∈ A) (hb₀A : b₀ ∈ A) (hb₁A : b₁ ∈ A) (P : Polynomial F)
      (T : (A ⧸ span F ({(⟨a, haA⟩ : A)} : Set A)) →ₗ[F]
        (A ⧸ span F ({(⟨a, haA⟩ : A)} : Set A)))
      (v : A ⧸ span F ({(⟨a, haA⟩ : A)} : Set A)),
      a ≠ 0 ∧ b₀ ∉ span F ({a} : Set E) ∧ P.Monic ∧ Irreducible P ∧ 2 ≤ P.natDegree ∧
      P.natDegree < finrank F E ∧ v ≠ 0 ∧ (aeval T P) v = 0 ∧
      (∀ x, splitMulQuot A a haA b₀ hb₀A (T x) = splitMulQuot A a haA b₁ hb₁A x) := by
  have _ : FiniteDimensional F E := Finite.of_finite; set r := finrank F A
  let bas := finBasis F A; let a : E := (bas ⟨0, by omega⟩ : E)
  let b₀ : E := (bas ⟨1, by omega⟩ : E); let b₁ : E := (bas ⟨2, by omega⟩ : E)
  have haA : a ∈ A := (bas ⟨0, by omega⟩).2; have hb₀A : b₀ ∈ A := (bas ⟨1, by omega⟩).2
  have hb₁A : b₁ ∈ A := (bas ⟨2, by omega⟩).2
  have ha0 : a ≠ 0 := fun h0 ↦ bas.ne_zero ⟨0, by omega⟩ (Subtype.ext h0)
  have hlin3 : ∀ c₀ c₁ c₂ : F, c₀ • a + c₁ • b₀ + c₂ • b₁ = 0 → c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 :=
    fun c₀ c₁ c₂ hsum ↦ by
      have h0 : c₀ • bas ⟨0, by omega⟩ + c₁ • bas ⟨1, by omega⟩ + c₂ • bas ⟨2, by omega⟩ = 0 :=
        Subtype.ext (by simpa [a, b₀, b₁] using hsum)
      have hr := fun idx : Fin r ↦ congrArg (fun x ↦ bas.repr x idx) h0
      have hr0 := hr ⟨0, by omega⟩; have hr1 := hr ⟨1, by omega⟩; have hr2 := hr ⟨2, by omega⟩
      simp only [map_add, map_smul, map_zero, Basis.repr_self, Finsupp.add_apply,
        Finsupp.smul_apply, Finsupp.zero_apply, Finsupp.single_apply, smul_eq_mul,
        Fin.mk.injEq] at hr0 hr1 hr2
      exact ⟨by simpa using hr0, by simpa using hr1, by simpa using hr2⟩
  let Fa := span F ({(⟨a, haA⟩ : A)} : Set A); let V := A ⧸ Fa
  let aA := (leftMulSubspace a A).comap (subspaceMul A A).subtype
  have hFa_ne : (⟨a, haA⟩ : A) ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
  have hdimV : finrank F V = r - 1 := by
    have h1 := finrank_quotient_add_finrank Fa
    rw [finrank_span_singleton (K := F) hFa_ne] at h1; exact Nat.eq_sub_of_add_eq h1
  have hb₀_na : b₀ ∉ span F ({a} : Set E) := fun h ↦ by
    rcases mem_span_singleton.mp h with ⟨c, hc⟩
    exact neg_ne_zero.mpr one_ne_zero (hlin3 c (-1) 0 (by simp [hc])).2.1
  let e₀ : V ≃ₗ[F] (subspaceMul A A ⧸ aA) :=
    LinearEquiv.ofBijective (splitMulQuot A a haA b₀ hb₀A)
      (splitMulQuot_bij haA ha0 hA2 hsmall hb₀A hb₀_na)
  let T : V →ₗ[F] V := e₀.symm.toLinearMap.comp (splitMulQuot A a haA b₁ hb₁A)
  have hφT : ∀ x : V, splitMulQuot A a haA b₀ hb₀A (T x) = splitMulQuot A a haA b₁ hb₁A x :=
    fun x ↦ LinearEquiv.apply_symm_apply e₀ _
  have hT_no_eig : ∀ (c : F) (v : V), T v = c • v → v = 0 := fun c v hv ↦ by
    have hdiff_mem : b₁ - c • b₀ ∈ A := A.sub_mem hb₁A (A.smul_mem c hb₀A)
    have hdiff_na : b₁ - c • b₀ ∉ span F ({a} : Set E) := fun h ↦ by
      rcases mem_span_singleton.mp h with ⟨d, hd⟩
      exact neg_ne_zero.mpr one_ne_zero (hlin3 d c (-1) (by rw [hd]; module)).2.2
    have hker : splitMulQuot A a haA (b₁ - c • b₀) hdiff_mem v = 0 := by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective Fa v
      have h1 : splitMulQuot A a haA b₁ hb₁A (Submodule.Quotient.mk y) =
          c • splitMulQuot A a haA b₀ hb₀A (Submodule.Quotient.mk y) := by
        rw [← hφT, hv, map_smul]
      rw [splitMulQuot_apply, Submodule.Quotient.mk_eq_zero]
      have h2 := (Submodule.Quotient.mk_eq_zero aA).mp (by
        change mkQ aA (⟨b₁ * y.1, mul_mem_subspaceMul hb₁A y.2⟩ -
          c • ⟨b₀ * y.1, mul_mem_subspaceMul hb₀A y.2⟩) = 0
        rw [map_sub, map_smul]; exact sub_eq_zero.mpr h1)
      change (b₁ - c • b₀) * y.1 ∈ leftMulSubspace a A; rwa [sub_mul, Algebra.smul_mul_assoc]
    exact (splitMulQuot_bij haA ha0 hA2 hsmall hdiff_mem hdiff_na).1 (hker.trans (map_zero _).symm)
  let M : Polynomial F := minpoly F T
  have hM_monic : M.Monic := minpoly.monic (LinearMap.isIntegral T)
  have hM_deg_le : M.natDegree ≤ r - 1 := by
    have h := natDegree_le_of_dvd (LinearMap.minpoly_dvd_charpoly T) T.charpoly_monic.ne_zero
    rwa [LinearMap.charpoly_natDegree, hdimV] at h
  have _ : Nontrivial V := nontrivial_of_finrank_pos (R := F) (by omega)
  have hM_deg_pos : 1 ≤ M.natDegree := by
    by_contra h0; have haev : aeval T M = 0 := minpoly.aeval F T
    rw [eq_one_of_monic_natDegree_zero hM_monic (by omega), map_one] at haev
    obtain ⟨v, hv⟩ := exists_ne (0 : V); exact hv (by simpa using LinearMap.congr_fun haev v)
  obtain ⟨P₀, hP₀_irr, hP₀_dvd⟩ := WfDvdMonoid.exists_irreducible_factor
    (fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega) hM_monic.ne_zero
  let P : Polynomial F := P₀ * C P₀.leadingCoeff⁻¹
  have hP₀_lc : P₀.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hP₀_irr.ne_zero
  have hP_unit : IsUnit (C P₀.leadingCoeff⁻¹) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hP₀_lc))
  have hP_monic : P.Monic := by rw [Monic, leadingCoeff_mul, leadingCoeff_C, mul_inv_cancel₀ hP₀_lc]
  have hP_irr : Irreducible P := (Associated.irreducible_iff ⟨hP_unit.unit, rfl⟩).mp hP₀_irr
  obtain ⟨Q, hMQ⟩ : P ∣ M := (Associated.dvd_iff_dvd_left ⟨hP_unit.unit, rfl⟩).mp hP₀_dvd
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hM_monic.ne_zero (by rw [hMQ, h0, mul_zero])
  have hQ_lt : Q.degree < M.degree := by
    have := hP_irr.natDegree_pos; have := natDegree_mul hP_monic.ne_zero hQ_ne
    rw [degree_eq_natDegree hQ_ne, degree_eq_natDegree hM_monic.ne_zero, Nat.cast_lt]
    rw [← hMQ] at this; omega
  have haevQ_ne : aeval T Q ≠ 0 :=
    fun h0 ↦ not_lt_of_ge (minpoly.min F T (hP_monic.of_mul_monic_left (hMQ ▸ hM_monic)) h0) hQ_lt
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : V, (aeval T Q) v₀ ≠ 0 := by
    by_contra h; push Not at h; exact haevQ_ne (LinearMap.ext h)
  let v : V := (aeval T Q) v₀
  have hPv : (aeval T P) v = 0 := by
    change (aeval T P * aeval T Q) v₀ = 0
    rw [← map_mul, ← hMQ, minpoly.aeval, LinearMap.zero_apply]
  have hd_ge : 2 ≤ P.natDegree := by
    have := hP_irr.natDegree_pos; by_contra hlt; have hdeg1 : P.natDegree = 1 := by omega
    have hP_lin : P = X + C (P.coeff 0) := by
      ext n; rcases n with _ | _ | n
      · simp
      · simp [show P.coeff 1 = 1 from by rw [← hdeg1]; exact hP_monic.leadingCoeff]
      · simp [coeff_X, coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n + 2)]
    rw [hP_lin, map_add, aeval_X, aeval_C, LinearMap.add_apply, Algebra.algebraMap_eq_smul_one,
      LinearMap.smul_apply, one_apply_eq_self] at hPv
    exact hv₀ (hT_no_eig (-P.coeff 0) v (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hPv))
  have hd_lt : P.natDegree < finrank F E := by
    have := natDegree_le_of_dvd ⟨Q, hMQ⟩ hM_monic.ne_zero
    have : r ≤ finrank F E := Submodule.finrank_le A; have := hm.two_le; omega
  exact ⟨a, b₀, b₁, haA, hb₀A, hb₁A, P, T, v, ha0, hb₀_na, hP_monic, hP_irr, hd_ge, hd_lt,
    hv₀, hPv, hφT⟩

private lemma split_elem_non_span [Finite E] {A : Submodule F E} (a b₀ b₁ : E) (haA : a ∈ A)
    {P : Polynomial F} (hP_monic : P.Monic) (hP_irr : Irreducible P) (hd_ge : 2 ≤ P.natDegree)
    [hPE : Fact (Irreducible (P.map (algebraMap F E)))] (hb₀_na : b₀ ∉ span F ({a} : Set E))
    (T : (A ⧸ span F ({(⟨a, haA⟩ : A)} : Set A)) →ₗ[F]
      (A ⧸ span F ({(⟨a, haA⟩ : A)} : Set A)))
    {v : A ⧸ span F ({(⟨a, haA⟩ : A)} : Set A)} (hv₀ : v ≠ 0) (uA : Fin P.natDegree → A)
    (huA : ∀ j : Fin P.natDegree, Submodule.Quotient.mk (uA j) = (T ^ j.1) v) :
    let α := AdjoinRoot.root (P.map (algebraMap F E))
    let rK : ℕ → extK F E P := fun j ↦
      aeval (⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : extK F E P)
        (hornerPoly P (P.natDegree - 1 - j))
    let ι := algebraMap E (ExtF F E P)
    let u := ∑ j : Fin P.natDegree, (rK j.1 : ExtF F E P) * ι (uA j).1
    let w := ι b₁ - α * ι b₀
    (∀ k : extK F E P, u ≠ (k : ExtF F E P) * ι a) ∧
      (∀ k : extK F E P, w ≠ (k : ExtF F E P) * ι a) := by
  have _ : FiniteDimensional F E := Finite.of_finite
  let d₀ := P.natDegree; let α := AdjoinRoot.root (P.map (algebraMap F E))
  let rK : ℕ → extK F E P := fun j ↦
    aeval (⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : extK F E P)
      (hornerPoly P (d₀ - 1 - j))
  have hrK_coe : ∀ j, (rK j : ExtF F E P) = aeval α (hornerPoly P (d₀ - 1 - j)) := fun j ↦
    (aeval_algHom_apply (extK F E P).val
      (⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : extK F E P) _).symm
  let ι := algebraMap E (ExtF F E P); let pb := AdjoinRoot.powerBasis hPE.out.ne_zero
  have hpb_dim : pb.dim = d₀ := by rw [AdjoinRoot.powerBasis_dim, hP_monic.natDegree_map]
  have hrepr_polyE : ∀ (q : Polynomial E), q.natDegree < d₀ → ∀ i : Fin pb.dim,
      pb.basis.repr (aeval α q) i = q.coeff i.1 := fun q hq i ↦ by
    have hsum : aeval α q = ∑ m : Fin pb.dim, q.coeff m.1 • pb.basis m := by
      rw [aeval_eq_sum_range' (by omega : q.natDegree < pb.dim), ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [pb.basis_eq_pow, show pb.gen = α from AdjoinRoot.powerBasis_gen _]
    rw [hsum]; exact congrFun (pb.basis.repr_sum_self _) i
  have hrepr_poly : ∀ (q : Polynomial F), q.natDegree < d₀ → ∀ i : Fin pb.dim,
      pb.basis.repr (aeval α q) i = algebraMap F E (q.coeff i.1) := fun q hq i ↦ by
    rw [← aeval_map_algebraMap E α q, hrepr_polyE _ (lt_of_le_of_lt natDegree_map_le hq), coeff_map]
  obtain ⟨fK, _, hfKsum⟩ := extK_coe_sum (F := F) (E := E) hP_monic hP_irr
  have hK_repr_span : ∀ (k : extK F E P) (i : Fin pb.dim),
      pb.basis.repr ((k : ExtF F E P) * ι a) i ∈ span F ({a} : Set E) := fun k i ↦ by
    have hka : (k : ExtF F E P) * ι a = ∑ m : Fin pb.dim, (fK k m • a) • pb.basis m := by
      rw [hfKsum k, Finset.sum_mul]
      exact Finset.sum_congr rfl fun m _ ↦ by simp only [Algebra.smul_def, map_mul]; ring
    rw [hka, congrFun (pb.basis.repr_sum_self _) i]
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_singleton a))
  refine ⟨fun k huk ↦ ?_, fun k hwk ↦ ?_⟩
  · let topI : Fin pb.dim := ⟨d₀ - 1, by omega⟩
    have hrepr_u : pb.basis.repr (∑ j : Fin d₀, (rK j.1 : ExtF F E P) * ι (uA j).1) topI =
        (uA ⟨0, by omega⟩).1 := by
      have hu_smul : (∑ j : Fin d₀, (rK j.1 : ExtF F E P) * ι (uA j).1) =
          ∑ j : Fin d₀, (uA j).1 • (rK j.1 : ExtF F E P) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_def, mul_comm]
      have h1 : pb.basis.repr (∑ j : Fin d₀, (rK j.1 : ExtF F E P) * ι (uA j).1) topI =
          ∑ j : Fin d₀, (uA j).1 * pb.basis.repr (rK j.1 : ExtF F E P) topI := by
        change (Finsupp.lapply topI : (Fin pb.dim →₀ E) →ₗ[E] E) (pb.basis.repr _) = _
        rw [hu_smul, map_sum, map_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, smul_eq_mul]; rfl
      rw [h1, Finset.sum_eq_single ⟨0, by omega⟩]
      · have ⟨hm0, hd0⟩ := hornerPoly_monic_deg (P := P) (d₀ - 1)
        have hlc : (hornerPoly P (d₀ - 1)).coeff (d₀ - 1) = 1 := by
          have h := hm0.coeff_natDegree; rwa [hd0] at h
        rw [hrK_coe, Nat.sub_zero, hrepr_poly _ (by omega) topI]; simp [topI, hlc]
      · intro j _ hj0; have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hj0 (Fin.ext h)
        have ⟨_, hdj⟩ := hornerPoly_monic_deg (P := P) (d₀ - 1 - j.1)
        rw [hrK_coe, hrepr_poly _ (by omega) topI,
          coeff_eq_zero_of_natDegree_lt (by simp [topI]; omega), map_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmem : (uA ⟨0, by omega⟩).1 ∈ span F ({a} : Set E) := by
      rw [← hrepr_u, huk]; exact hK_repr_span k topI
    rcases mem_span_singleton.mp hmem with ⟨c, hc⟩
    exact hv₀ (by
      have h1 := huA ⟨0, by omega⟩; simp only [pow_zero, one_apply_eq_self] at h1
      rw [← h1, Submodule.Quotient.mk_eq_zero,
        show uA ⟨0, by omega⟩ = c • (⟨a, haA⟩ : A) from Subtype.ext hc.symm]
      exact Submodule.smul_mem _ c (subset_span rfl))
  · let idx1 : Fin pb.dim := ⟨1, by omega⟩; let q_w : Polynomial E := C b₁ - C b₀ * X
    have hqw_deg : q_w.natDegree < d₀ := lt_of_le_of_lt (natDegree_sub_le _ _)
      (max_lt (by rw [natDegree_C]; omega)
        (lt_of_le_of_lt (natDegree_C_mul_le b₀ X) (by rw [natDegree_X]; omega)))
    have hrepr_w : pb.basis.repr (ι b₁ - α * ι b₀) idx1 = -b₀ := by
      have hqw_eval : aeval α q_w = ι b₁ - α * ι b₀ := by
        simp only [q_w, ι, map_sub, map_mul, aeval_C, aeval_X]; ring
      rw [← hqw_eval, hrepr_polyE q_w hqw_deg idx1]; simp [q_w, idx1]
    exact hb₀_na (show b₀ ∈ span F ({a} : Set E) by
      rw [show b₀ = -(-b₀) from (neg_neg b₀).symm]
      exact Submodule.neg_mem _ (by rw [← hrepr_w, hwk]; exact hK_repr_span k idx1))

private lemma exists_split_elem [Finite E] (hm : (finrank F E).Prime) {A : Submodule F E}
    (hA3 : 3 ≤ finrank F A) (hA2 : finrank F (subspaceMul A A) = 2 * finrank F A - 1)
    (hsmall : ∀ e : E, e ∉ Set.range (algebraMap F E) → finrank F ↥(A ⊓ leftMulSubspace e A) ≤ 1) :
    ∃ (P : Polynomial F) (hP_monic : P.Monic) (hP_irr : Irreducible P)
      (hd_ge : 2 ≤ P.natDegree) (hd_lt : P.natDegree < finrank F E),
      let _ : Fact (Irreducible (P.map (algebraMap F E))) :=
        ⟨irred_map_coprime hm hP_monic hP_irr hd_ge hd_lt⟩
      ∃ e : ExtF F E P, e ≠ 0 ∧
        2 ≤ finrank (extK F E P) ↥(extSub F E P A ⊓ leftMulSubspace e⁻¹ (extSub F E P A)) ∧
        finrank (extK F E P) ↥(extSub F E P A ⊓ leftMulSubspace e⁻¹ (extSub F E P A)) <
          finrank F A := by
  have _ : FiniteDimensional F E := Finite.of_finite
  obtain ⟨a, b₀, b₁, haA, hb₀A, hb₁A, P, T, v, ha0, hb₀_na, hP_monic, hP_irr, hd_ge, hd_lt,
    hv₀, hPv, hφT⟩ := exists_split_poly_vec hm hA3 hA2 hsmall
  refine ⟨P, hP_monic, hP_irr, hd_ge, hd_lt, ?_⟩
  have hPE : Fact (Irreducible (P.map (algebraMap F E))) :=
    ⟨irred_map_coprime hm hP_monic hP_irr hd_ge hd_lt⟩
  have ⟨_, _, hfinKE, hfinExt⟩ := ext_finranks (F := F) (E := E) hP_monic hP_irr
  have _ : Finite (ExtF F E P) := hfinExt; set d₀ := P.natDegree
  let Fa := span F ({(⟨a, haA⟩ : A)} : Set A)
  let aA := (leftMulSubspace a A).comap (subspaceMul A A).subtype
  let α : ExtF F E P := AdjoinRoot.root (P.map (algebraMap F E))
  let rK : ℕ → extK F E P := fun j ↦
    aeval (⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : extK F E P)
      (hornerPoly P (d₀ - 1 - j))
  choose uA huA using fun j : Fin d₀ ↦ Submodule.Quotient.mk_surjective Fa ((T ^ j.1) v)
  let ι := algebraMap E (ExtF F E P)
  let u : ExtF F E P := ∑ j : Fin d₀, (rK j.1 : ExtF F E P) * ι (uA j).1
  let w : ExtF F E P := ι b₁ - α * ι b₀
  have hu_mem : u ∈ extSub F E P A := Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (rK j.1) (subset_span ⟨(uA j).1, (uA j).2, rfl⟩)
  have hw_mem : w ∈ extSub F E P A := Submodule.sub_mem _ (subset_span ⟨b₁, hb₁A, rfl⟩)
    (Submodule.smul_mem _ (⟨α, IntermediateField.mem_adjoin_simple_self F α⟩ : extK F E P)
      (subset_span ⟨b₀, hb₀A, rfl⟩))
  have hstep_mod : ∀ j : ℕ, (hj : j + 1 < d₀) →
      b₁ * (uA ⟨j, by omega⟩).1 - b₀ * (uA ⟨j + 1, hj⟩).1 ∈ leftMulSubspace a A := fun j hj ↦ by
    have h1 : splitMulQuot A a haA b₁ hb₁A ((T ^ j) v) =
        splitMulQuot A a haA b₀ hb₀A ((T ^ (j + 1)) v) := by
      rw [pow_succ']; exact (hφT ((T ^ j) v)).symm
    rw [← huA ⟨j, by omega⟩, ← huA ⟨j + 1, hj⟩, splitMulQuot_apply, splitMulQuot_apply] at h1
    exact (Submodule.Quotient.mk_eq_zero aA).mp (by
      change mkQ aA (⟨b₁ * (uA ⟨j, by omega⟩).1, mul_mem_subspaceMul hb₁A (uA _).2⟩ -
        ⟨b₀ * (uA ⟨j + 1, hj⟩).1, mul_mem_subspaceMul hb₀A (uA _).2⟩) = 0
      rw [map_sub]; exact sub_eq_zero.mpr h1)
  have htop_mod : b₁ * (uA ⟨d₀ - 1, by omega⟩).1 +
      ∑ i : Fin d₀, P.coeff i.1 • (b₀ * (uA i).1) ∈ leftMulSubspace a A := by
    have hsum_P : (T ^ d₀) v + ∑ i : Fin d₀, P.coeff i.1 • (T ^ i.1) v = 0 := by
      have h1 : (aeval T P) v = ∑ i ∈ Finset.range (d₀ + 1), P.coeff i • (T ^ i) v := by
        rw [aeval_eq_sum_range, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp
      rw [Finset.sum_range_succ, hP_monic.coeff_natDegree, one_smul, add_comm,
        ← Fin.sum_univ_eq_sum_range] at h1; exact h1.symm.trans hPv
    have h2 : splitMulQuot A a haA b₁ hb₁A ((T ^ (d₀ - 1)) v) +
        ∑ i : Fin d₀, P.coeff i.1 • splitMulQuot A a haA b₀ hb₀A ((T ^ i.1) v) = 0 := by
      rw [← hφT, show T ((T ^ (d₀ - 1)) v) = (T ^ d₀) v by
        rw [show d₀ = (d₀ - 1) + 1 by omega, pow_succ']; rfl]
      simp_rw [← map_smul (splitMulQuot A a haA b₀ hb₀A)]
      rw [← map_sum, ← map_add, hsum_P, map_zero]
    have h4 := (Submodule.Quotient.mk_eq_zero aA).mp (by
      change mkQ aA (⟨b₁ * (uA ⟨d₀ - 1, by omega⟩).1, mul_mem_subspaceMul hb₁A (uA _).2⟩ +
        ∑ i : Fin d₀, P.coeff i.1 • ⟨b₀ * (uA i).1, mul_mem_subspaceMul hb₀A (uA i).2⟩) = 0
      rw [map_add, map_sum]; simp_rw [map_smul]
      rw [← h2, ← huA ⟨d₀ - 1, by omega⟩, splitMulQuot_apply]
      simp_rw [← huA, splitMulQuot_apply]; rfl)
    rw [mem_comap] at h4
    simpa only [coe_subtype, coe_add, coe_sum, SetLike.val_smul] using h4
  have hwu_mem := horner_wu_mem hP_monic hd_ge uA hstep_mod htop_mod
  have ⟨hu_na, hw_na⟩ := split_elem_non_span a b₀ b₁ haA hP_monic hP_irr hd_ge hb₀_na T hv₀ uA huA
  have hu_na' : ∀ k : extK F E P, u ≠ (k : ExtF F E P) * ι a := hu_na
  have hw_na' : ∀ k : extK F E P, w ≠ (k : ExtF F E P) * ι a := hw_na
  rcases mem_leftMulSubspace_iff.mp hwu_mem with ⟨z, hz, hwuz⟩
  have hιa0 : ι a ≠ 0 := fun h ↦ ha0 (ι.injective (h.trans (map_zero ι).symm))
  let e : ExtF F E P := u * (ι a)⁻¹
  have he0 : e ≠ 0 := mul_ne_zero (fun h0 ↦ hu_na' 0 (by simp [h0])) (inv_ne_zero hιa0)
  have he_notK : e ∉ Set.range (algebraMap (extK F E P) (ExtF F E P)) := fun ⟨k, hk⟩ ↦
    hu_na' k (by rw [show (k : ExtF F E P) = e from hk, mul_assoc, inv_mul_cancel₀ hιa0, mul_one])
  refine ⟨e, he0, ?_, ?_⟩
  · have hιa_in : ι a ∈ extSub F E P A ⊓ leftMulSubspace e⁻¹ (extSub F E P A) :=
      ⟨subset_span ⟨a, haA, rfl⟩,
        (mem_lmul_inv he0).mpr (by simpa [e, inv_mul_cancel_right₀ hιa0] using hu_mem)⟩
    have hw_in : w ∈ extSub F E P A ⊓ leftMulSubspace e⁻¹ (extSub F E P A) :=
      ⟨hw_mem, (mem_lmul_inv he0).mpr (by
        have h1 : e * w = z := mul_left_cancel₀ hιa0 (by
          rw [hwuz, show ι a * (e * w) = w * (e * ι a) by ring,
            show e * ι a = u by simp [e, inv_mul_cancel_right₀ hιa0]])
        rwa [h1])⟩
    have hpair := pair_not_prop hιa_in hw_in hιa0 fun ⟨k, hk⟩ ↦ hw_na' k (by
      rw [← mul_inv_cancel_left₀ hιa0 w, mul_comm (ι a) ((ι a)⁻¹ * w),
        show (ι a)⁻¹ * w = (k : ExtF F E P) from hk.symm])
    exact hpair.2.trans (finrank_mono hpair.1)
  · rw [← finrank_extSub hP_monic hP_irr A]
    refine finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun hEq ↦ ?_)
    have hAK_dim : finrank (extK F E P) (extSub F E P A) = finrank F A :=
      finrank_extSub hP_monic hP_irr A
    have hAK_lt : finrank F A < finrank F E := by
      have := Submodule.finrank_le (subspaceMul A A); omega
    exact he_notK (mem_range_of_lmul_le (hfinKE.symm ▸ hm) (by rw [hAK_dim]; omega)
      (by rw [hAK_dim, hfinKE]; exact hAK_lt)
      ((lmul_le_iff he0).mpr fun x hx ↦ by rw [← hEq] at hx; exact hx.2))

end SymmetricSplitting

/-! ### 5. Main Induction and Theorem 2.5 Part 1 -/

section MainTheorem

private theorem eTransform_crit {K E' : Type v} [Field K] [Field E'] [Algebra K E']
    [Finite K] [Finite E'] (hm' : (finrank K E').Prime) {N k : ℕ}
    (ihk : ∀ k' < k, ∀ (F₀ E₀ : Type v) [Field F₀] [Field E₀] [Algebra F₀ E₀]
      [Finite F₀] [Finite E₀], (finrank F₀ E₀).Prime → ∀ (A₀ B₀ : Submodule F₀ E₀),
      2 ≤ finrank F₀ A₀ → 2 ≤ finrank F₀ B₀ → finrank F₀ A₀ + finrank F₀ B₀ = N →
      min (finrank F₀ A₀) (finrank F₀ B₀) = k' →
      finrank F₀ (subspaceMul A₀ B₀) ≤ finrank F₀ E₀ - 2 →
      finrank F₀ (subspaceMul A₀ B₀) = finrank F₀ A₀ + finrank F₀ B₀ - 1 →
      ∃ c₁ c₂ lam : E₀, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ lam ≠ 0 ∧
        A₀ = leftMulSubspace c₁ (geomProgSubspace F₀ lam (finrank F₀ A₀)) ∧
        B₀ = leftMulSubspace c₂ (geomProgSubspace F₀ lam (finrank F₀ B₀)))
    (A B : Submodule K E') (hA2 : 2 ≤ finrank K A) (hB2 : 2 ≤ finrank K B)
    (hsum_eq : finrank K A + finrank K B = N)
    (hprod_le' : finrank K (subspaceMul A B) ≤ finrank K E' - 2)
    (hcrit' : finrank K (subspaceMul A B) = finrank K A + finrank K B - 1) {e : E'} (he0 : e ≠ 0)
    (hB'2 : 2 ≤ finrank K ↥(B ⊓ leftMulSubspace e⁻¹ A))
    (hB'lt : finrank K ↥(B ⊓ leftMulSubspace e⁻¹ A) < k)
    (hprod_lt' : finrank K (subspaceMul A B) < finrank K E') :
    ∃ c₁ c₂ lam : E', c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ lam ∉ Set.range (algebraMap K E') ∧
      A = leftMulSubspace c₁ (geomProgSubspace K lam (finrank K A)) ∧
      B = leftMulSubspace c₂ (geomProgSubspace K lam (finrank K B)) := by
  have ⟨hmul_le, hsum'⟩ := eTransform_facts (A := A) (B := B) he0
  have hA'ge : finrank K A ≤ finrank K ↥(A ⊔ leftMulSubspace e B) := finrank_mono le_sup_left
  have hmul_fin_le := finrank_mono hmul_le
  have hmul_fin_ge := linear_cauchy_davenport hm' _ (A ⊔ leftMulSubspace e B)
    (B ⊓ leftMulSubspace e⁻¹ A) rfl (by omega) (by omega) (lt_of_le_of_lt hmul_fin_le hprod_lt')
  have hmul_eq : subspaceMul (A ⊔ leftMulSubspace e B) (B ⊓ leftMulSubspace e⁻¹ A) =
      subspaceMul A B := eq_of_le_of_finrank_eq hmul_le (by omega)
  obtain ⟨c₁', c₂', lam, hc₁'0, hc₂'0, _, hA'eq, hB'eq⟩ := ihk _
    (lt_of_le_of_lt (min_le_right _ _) hB'lt) K E' hm' (A ⊔ leftMulSubspace e B)
    (B ⊓ leftMulSubspace e⁻¹ A) (by omega) hB'2 (by omega) rfl (by rw [hmul_eq]; exact hprod_le')
    (by rw [hmul_eq]; omega)
  have hlam : lam ∉ Set.range (algebraMap K E') :=
    notMem_range_of_gp_ge_two (by rw [← hB'eq]; exact hB'2)
  have hmul_gp : subspaceMul A B =
      leftMulSubspace (c₁' * c₂') (geomProgSubspace K lam (finrank K (subspaceMul A B))) := by
    conv_lhs => rw [← hmul_eq, hA'eq, hB'eq, smul_lmul_gp _ _ _ (by omega) (by omega)]
    congr 2; omega
  obtain ⟨c₁, c₂, hc₁0, hc₂0, h₁, h₂⟩ := factors_eq_gp hm' hA2 hB2 hprod_le' hcrit'
    (mul_ne_zero hc₁'0 hc₂'0) hlam hmul_gp
  exact ⟨c₁, c₂, lam, hc₁0, hc₂0, hlam, h₁, h₂⟩

private theorem criticalPair_sameUniverse :
    ∀ N k : ℕ, ∀ (F E : Type v) [Field F] [Field E] [Algebra F E] [Finite F] [Finite E],
      (finrank F E).Prime → ∀ (U₁ U₂ : Submodule F E), 2 ≤ finrank F U₁ → 2 ≤ finrank F U₂ →
      finrank F U₁ + finrank F U₂ = N → min (finrank F U₁) (finrank F U₂) = k →
      finrank F (subspaceMul U₁ U₂) ≤ finrank F E - 2 →
      finrank F (subspaceMul U₁ U₂) = finrank F U₁ + finrank F U₂ - 1 →
      ∃ c₁ c₂ lam : E, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ lam ≠ 0 ∧
        U₁ = leftMulSubspace c₁ (geomProgSubspace F lam (finrank F U₁)) ∧
        U₂ = leftMulSubspace c₂ (geomProgSubspace F lam (finrank F U₂)) := by
  intro N; induction N using Nat.strong_induction_on with
  | ind N ihN =>
    intro k; induction k using Nat.strong_induction_on with
    | ind k ihk =>
      suffices hle_case : ∀ (F E : Type v) [Field F] [Field E] [Algebra F E] [Finite F] [Finite E],
          (finrank F E).Prime → ∀ (U₁ U₂ : Submodule F E), 2 ≤ finrank F U₂ →
          finrank F U₂ ≤ finrank F U₁ → finrank F U₁ + finrank F U₂ = N → finrank F U₂ = k →
          finrank F (subspaceMul U₁ U₂) ≤ finrank F E - 2 →
          finrank F (subspaceMul U₁ U₂) = finrank F U₁ + finrank F U₂ - 1 →
          ∃ c₁ c₂ lam : E, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ lam ≠ 0 ∧
            U₁ = leftMulSubspace c₁ (geomProgSubspace F lam (finrank F U₁)) ∧
            U₂ = leftMulSubspace c₂ (geomProgSubspace F lam (finrank F U₂)) by
        intro F E _ _ _ _ _ hm U₁ U₂ hU₁ hU₂ hsum hmin hprod_le hcrit
        by_cases hle : finrank F U₂ ≤ finrank F U₁
        · exact hle_case F E hm U₁ U₂ hU₂ hle hsum (by omega) hprod_le hcrit
        · obtain ⟨c₂, c₁, lam, hc₂0, hc₁0, hlam0, h₂, h₁⟩ := hle_case F E hm U₂ U₁ hU₁ (by omega)
            (by omega) (by omega) (by rwa [smul_comm]) (by rw [smul_comm, hcrit]; omega)
          exact ⟨c₁, c₂, lam, hc₁0, hc₂0, hlam0, h₁, h₂⟩
      intro F E _ _ _ _ _ hm U₁ U₂ hU₂ hle hsum hk hprod_le hcrit
      have _ : FiniteDimensional F E := Finite.of_finite
      by_cases hs2 : finrank F U₂ = 2
      · obtain ⟨c₂, lam, hc₂0, hlam, hU₂_eq⟩ := eq_gp_two hs2
        obtain ⟨_, _, c₁, hc₁0, hU₁_eq⟩ := eq_gp_right_of_left hm (U₂ := U₁) (by omega) (by omega)
          (by rw [smul_comm]; omega) (by rw [smul_comm]; omega) (by rw [hs2]; exact hU₂_eq)
        exact ⟨c₁, c₂, lam, hc₁0, hc₂0, fun h ↦ hlam ⟨0, by rw [h, map_zero]⟩, hU₁_eq,
          by rw [hs2]; exact hU₂_eq⟩
      have hs3 : 3 ≤ finrank F U₂ := by omega
      by_cases hex : ∃ e : E, e ≠ 0 ∧ 2 ≤ finrank F ↥(U₂ ⊓ leftMulSubspace e⁻¹ U₁) ∧
          finrank F ↥(U₂ ⊓ leftMulSubspace e⁻¹ U₁) < finrank F U₂
      · obtain ⟨e, he0, hB'2, hB'lt⟩ := hex
        obtain ⟨c₁, c₂, lam, hc₁0, hc₂0, hlam, h₁, h₂⟩ := eTransform_crit hm ihk U₁ U₂ (by omega)
          hU₂ hsum hprod_le hcrit he0 hB'2 (by omega) (by have := hm.two_le; omega)
        exact ⟨c₁, c₂, lam, hc₁0, hc₂0, fun h ↦ hlam ⟨0, by rw [h, map_zero]⟩, h₁, h₂⟩
      push Not at hex
      let X : Submodule F E :=
        { carrier := {e : E | leftMulSubspace e U₂ ≤ U₁}, zero_mem' := by simp [lmul_zero]
          add_mem' := fun h₁ h₂ _ hx ↦ by
            rcases mem_leftMulSubspace_iff.mp hx with ⟨b, hb, rfl⟩; rw [add_mul]
            exact U₁.add_mem (h₁ (mem_leftMulSubspace_iff.mpr ⟨b, hb, rfl⟩))
              (h₂ (mem_leftMulSubspace_iff.mpr ⟨b, hb, rfl⟩))
          smul_mem' := fun c _ h _ hx ↦ by
            rcases mem_leftMulSubspace_iff.mp hx with ⟨b, hb, rfl⟩; rw [Algebra.smul_mul_assoc]
            exact U₁.smul_mem c (h (mem_leftMulSubspace_iff.mpr ⟨b, hb, rfl⟩)) }
      obtain ⟨b₁, hb₁, b₂, hb₂, hb₁0, hb₂0, hbnp⟩ := exists_pair_not_prop hU₂
      let I : Submodule F E := leftMulSubspace b₁ U₁ ⊓ leftMulSubspace b₂ U₁
      have hI_ge : finrank F U₁ - finrank F U₂ + 1 ≤ finrank F I := by
        have hgr := finrank_sup_add_finrank_inf_eq (leftMulSubspace b₁ U₁) (leftMulSubspace b₂ U₁)
        have := finrank_mono (show leftMulSubspace b₁ U₁ ⊔ leftMulSubspace b₂ U₁ ≤ subspaceMul U₁ U₂
          by rw [smul_comm]; exact sup_le (lmul_le_smul hb₁) (lmul_le_smul hb₂))
        rw [finrank_lmul hb₁0, finrank_lmul hb₂0] at hgr; change _ + finrank F I = _ at hgr; omega
      have hIX : leftMulSubspace (b₁ * b₂)⁻¹ I ≤ X := fun _ he ↦ by
        rcases mem_leftMulSubspace_iff.mp he with ⟨x, ⟨hx₁, hx₂⟩, rfl⟩
        by_cases he0 : (b₁ * b₂)⁻¹ * x = 0; · rw [he0]; exact X.zero_mem
        rcases mem_leftMulSubspace_iff.mp hx₁ with ⟨a₁, ha₁, hxa₁⟩
        rcases mem_leftMulSubspace_iff.mp hx₂ with ⟨a₂, ha₂, hxa₂⟩
        have hb₂_in : b₂ ∈ U₂ ⊓ leftMulSubspace ((b₁ * b₂)⁻¹ * x)⁻¹ U₁ := ⟨hb₂,
          (mem_lmul_inv he0).mpr (by rw [← hxa₁]; convert ha₁ using 1; field_simp [hb₁0, hb₂0])⟩
        have hb₁_in : b₁ ∈ U₂ ⊓ leftMulSubspace ((b₁ * b₂)⁻¹ * x)⁻¹ U₁ := ⟨hb₁,
          (mem_lmul_inv he0).mpr (by rw [← hxa₂]; convert ha₂ using 1; field_simp [hb₁0, hb₂0])⟩
        have hpair := pair_not_prop hb₁_in hb₂_in hb₁0 hbnp
        have hEq : U₂ ⊓ leftMulSubspace ((b₁ * b₂)⁻¹ * x)⁻¹ U₁ = U₂ :=
          eq_of_le_of_finrank_eq inf_le_left (le_antisymm (finrank_mono inf_le_left)
            (hex ((b₁ * b₂)⁻¹ * x) he0 (hpair.2.trans (finrank_mono hpair.1))))
        exact (lmul_le_iff he0).mpr (fun y hy ↦ by rw [← hEq] at hy; exact hy.2)
      have hX_ge : finrank F U₁ - finrank F U₂ + 1 ≤ finrank F X := by
        have := finrank_mono hIX; rw [finrank_lmul (inv_ne_zero (mul_ne_zero hb₁0 hb₂0))] at this
        omega
      by_cases hslt : finrank F U₂ < finrank F U₁
      · have hXU₂_le : subspaceMul X U₂ ≤ U₁ :=
          Submodule.subspaceMul_le.mpr fun e he b hb ↦ he (mem_leftMulSubspace_iff.mpr ⟨b, hb, rfl⟩)
        have := finrank_mono hXU₂_le
        have := linear_cauchy_davenport hm _ X U₂ rfl (by omega) (by omega) (by omega)
        have hXU₂_eq : subspaceMul X U₂ = U₁ := eq_of_le_of_finrank_eq hXU₂_le (by omega)
        obtain ⟨cX, c₂, lam, hcX0, hc₂0, hlam0, hXeq, hU₂eq⟩ := ihN (finrank F X + finrank F U₂)
          (by omega) (min (finrank F X) (finrank F U₂)) F E hm X U₂ (by omega) hU₂ rfl rfl
          (by omega) (by rw [hXU₂_eq]; omega)
        refine ⟨cX * c₂, c₂, lam, mul_ne_zero hcX0 hc₂0, hc₂0, hlam0, ?_, hU₂eq⟩
        conv_lhs => rw [← hXU₂_eq, hXeq, hU₂eq, smul_lmul_gp _ _ _ (by omega) (by omega)]
        congr 2; omega
      have hsr : finrank F U₁ = finrank F U₂ := by omega
      obtain ⟨e₀, he₀X, he₀0⟩ := exists_ne0 (by omega : 1 ≤ finrank F X)
      have hU₁_eq_e₀ : U₁ = leftMulSubspace e₀ U₂ :=
        (eq_of_le_of_finrank_eq he₀X (by rw [finrank_lmul he₀0]; omega)).symm
      have hU₂_sq : finrank F (subspaceMul U₂ U₂) = 2 * finrank F U₂ - 1 := by
        have h1 : subspaceMul U₁ U₂ = leftMulSubspace e₀ (subspaceMul U₂ U₂) := by
          conv_lhs => rw [hU₁_eq_e₀]; exact smul_lmul_left e₀ U₂ U₂
        rw [h1, finrank_lmul he₀0] at hcrit; omega
      have hsmall : ∀ e : E, e ∉ Set.range (algebraMap F E) →
          finrank F ↥(U₂ ⊓ leftMulSubspace e U₂) ≤ 1 := fun e heF ↦ by
        by_contra hgt; have he0 : e ≠ 0 := fun h ↦ heF ⟨0, by rw [h, map_zero]⟩
        let e' : E := e₀ * e⁻¹; have he'0 : e' ≠ 0 := mul_ne_zero he₀0 (inv_ne_zero he0)
        have hinf_eq : U₂ ⊓ leftMulSubspace e'⁻¹ U₁ = U₂ ⊓ leftMulSubspace e U₂ := by
          rw [hU₁_eq_e₀, ← lmul_mul]; simp [e', mul_inv_rev, mul_assoc, inv_mul_cancel₀ he₀0]
        have hge_s := hex e' he'0 (by rw [hinf_eq]; omega); rw [hinf_eq] at hge_s
        have hEq_inf : U₂ ⊓ leftMulSubspace e U₂ = U₂ :=
          eq_of_le_of_finrank_eq inf_le_left (le_antisymm (finrank_mono inf_le_left) hge_s)
        have hEq_e : leftMulSubspace e U₂ = U₂ :=
          (eq_of_le_of_finrank_eq (fun x hx ↦ by rw [← hEq_inf] at hx; exact hx.2)
            (finrank_lmul he0 U₂).symm).symm
        exact heF (mem_range_of_lmul_le hm (by omega) (by omega) hEq_e.le)
      obtain ⟨P, hP_monic, hP_irr, hd_ge, hd_lt, eK, heK0, hK2, hKlt⟩ :=
        exists_split_elem hm hs3 hU₂_sq hsmall
      have _ : Fact (Irreducible (P.map (algebraMap F E))) :=
        ⟨irred_map_coprime hm hP_monic hP_irr hd_ge hd_lt⟩
      have ⟨_, _, hfinKE, hfinExt⟩ := ext_finranks (F := F) (E := E) hP_monic hP_irr
      have _ : Finite (ExtF F E P) := hfinExt; have _ : Finite (extK F E P) := Subtype.finite
      have hmK : (finrank (extK F E P) (ExtF F E P)).Prime := hfinKE.symm ▸ hm
      set AK := extSub F E P U₂
      have hAK_dim : finrank (extK F E P) AK = finrank F U₂ := finrank_extSub hP_monic hP_irr U₂
      have hAK_sq : finrank (extK F E P) (subspaceMul AK AK) = 2 * finrank F U₂ - 1 := by
        rw [← extSub_mul, finrank_extSub hP_monic hP_irr, hU₂_sq]
      obtain ⟨cK, _, lamK, hcK0, _, hlamK, hAK_gp, _⟩ := eTransform_crit hmK ihk AK AK (by omega)
        (by omega) (by omega) (by rw [hAK_sq, hfinKE]; omega) (by rw [hAK_sq, hAK_dim]; omega) heK0
        hK2 (by omega) (by rw [hAK_sq, hfinKE]; have := hm.two_le; omega)
      rw [hAK_dim] at hAK_gp
      obtain ⟨c₂, lam₀, hc₂0, hlam₀, hU₂_gp⟩ :=
        descend_gp hm hP_monic hP_irr hd_ge hd_lt hs3 (by omega) hcK0 hlamK hAK_gp
      refine ⟨e₀ * c₂, c₂, lam₀, mul_ne_zero he₀0 hc₂0, hc₂0,
        fun h ↦ hlam₀ ⟨0, by rw [h, map_zero]⟩, ?_, hU₂_gp⟩
      rw [hsr, hU₁_eq_e₀, lmul_mul, ← hU₂_gp]

/-- **Bachoc–Serra–Zémor Classification of Critical Pairs (Theorem 2.5 Part 1)**
(`teo:bachocserrazemorclass` Part 1, citing Bachoc–Serra–Zémor 2017, Theorem 3):
if `E / F` is a finite field extension of prime degree `m`, and `U₁, U₂ ≤ E` are `F`-subspaces
with `2 ≤ dim_F U₁`, `2 ≤ dim_F U₂`, `dim_F (U₁ U₂) ≤ m - 2`, and
`dim_F (U₁ U₂) = dim_F U₁ + dim_F U₂ - 1`, then `U₁` and `U₂` are twisted geometric progressions
with the same nonzero common ratio `lam : E`. -/
theorem bachocSerraZemor_criticalPair_part1
    {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E] [Finite E]
    (hm : (finrank F E).Prime) {U₁ U₂ : Submodule F E}
    (hU₁ : 2 ≤ finrank F U₁) (hU₂ : 2 ≤ finrank F U₂)
    (hprod_le : finrank F (subspaceMul U₁ U₂) ≤ finrank F E - 2)
    (hcrit : finrank F (subspaceMul U₁ U₂) = finrank F U₁ + finrank F U₂ - 1) :
    ∃ (c₁ c₂ lam : E), c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ lam ≠ 0 ∧
      U₁ = leftMulSubspace c₁ (geomProgSubspace F lam (finrank F U₁)) ∧
      U₂ = leftMulSubspace c₂ (geomProgSubspace F lam (finrank F U₂)) := by
  let F' : Type v := (⊥ : IntermediateField F E)
  have _ : Finite F' := Subtype.finite; have _ : FiniteDimensional F E := Finite.of_finite
  have hfin_bot : finrank F F' = 1 := IntermediateField.finrank_bot
  have hfin_E' : finrank F' E = finrank F E := by
    have h := finrank_mul_finrank F F' E; rwa [hfin_bot, one_mul] at h
  let toF' (U : Submodule F E) : Submodule F' E :=
    { carrier := U, add_mem' := U.add_mem, zero_mem' := U.zero_mem
      smul_mem' := fun ⟨_, hx⟩ y hy ↦ by
        rcases IntermediateField.mem_bot.mp hx with ⟨r, rfl⟩
        change algebraMap F E r * y ∈ U; rw [← Algebra.smul_def]; exact U.smul_mem r hy }
  have hfin_toF' : ∀ U : Submodule F E, finrank F' (toF' U) = finrank F U := fun U ↦ by
    have h1 := finrank_mul_finrank F F' (toF' U); rw [hfin_bot, one_mul] at h1
    let eqv : (toF' U) ≃ₗ[F] U :=
      { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    exact h1.trans (LinearEquiv.finrank_eq eqv)
  have hspan_toF' : ∀ S : Set E, toF' (span F S) = span F' S := fun S ↦ by
    refine le_antisymm ?_ (span_le.mpr subset_span)
    intro x hx; change x ∈ span F S at hx
    refine span_induction (p := fun z _ ↦ z ∈ span F' S)
      (fun _ hs ↦ subset_span hs) (Submodule.zero_mem _)
      (fun _ _ _ _ h₁ h₂ ↦ Submodule.add_mem _ h₁ h₂) (fun r z _ h ↦ by
        rw [show r • z = (⟨algebraMap F E r, IntermediateField.mem_bot.mpr ⟨r, rfl⟩⟩ : F') • z from
          Algebra.smul_def r z]
        exact Submodule.smul_mem _ _ h) hx
  have hmul_toF' : toF' (subspaceMul U₁ U₂) = subspaceMul (toF' U₁) (toF' U₂) := by
    rw [Submodule.subspaceMul_def, Submodule.subspaceMul_def, hspan_toF']; rfl
  have hleft_toF' : ∀ (c : E) (U : Submodule F E),
      toF' (leftMulSubspace c U) = leftMulSubspace c (toF' U) := fun c U ↦ by
    ext x; change x ∈ leftMulSubspace c U ↔ x ∈ leftMulSubspace c (toF' U)
    simp only [mem_leftMulSubspace_iff]; rfl
  have hgp_toF' : ∀ (lam : E) (k : ℕ),
      toF' (geomProgSubspace F lam k) = geomProgSubspace F' lam k :=
    fun lam k ↦ by rw [geomProgSubspace_def, geomProgSubspace_def, hspan_toF']
  obtain ⟨c₁, c₂, lam, hc₁0, hc₂0, hlam0, h₁', h₂'⟩ :=
    criticalPair_sameUniverse (finrank F U₁ + finrank F U₂) (min (finrank F U₁) (finrank F U₂)) F' E
      (hfin_E'.symm ▸ hm) (toF' U₁) (toF' U₂) (by rw [hfin_toF']; exact hU₁)
      (by rw [hfin_toF']; exact hU₂) (by rw [hfin_toF', hfin_toF']) (by rw [hfin_toF', hfin_toF'])
      (by rw [← hmul_toF', hfin_toF', hfin_E']; exact hprod_le)
      (by rw [← hmul_toF', hfin_toF', hfin_toF', hfin_toF']; exact hcrit)
  refine ⟨c₁, c₂, lam, hc₁0, hc₂0, hlam0, ?_, ?_⟩
  · ext x; have hx := SetLike.ext_iff.mp h₁' x; rwa [hfin_toF', ← hgp_toF', ← hleft_toF'] at hx
  · ext x; have hx := SetLike.ext_iff.mp h₂' x; rwa [hfin_toF', ← hgp_toF', ← hleft_toF'] at hx

end MainTheorem

end Papers.arxiv_2406_19026
