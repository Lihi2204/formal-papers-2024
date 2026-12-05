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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2406_19026.BitFieldCompute
public import Papers.arxiv_2406_19026.Defs

import all Papers.arxiv_2406_19026.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Papers.arxiv_2406_19026.RankCodesGeometry
import Papers.arxiv_2406_19026.WeightDistribution

/-!
# Fast Weight-Count Reductions over `AdjoinRoot` in Characteristic `2`

Decidable bitmask irreducibility criteria and exact `Finset`/`xorRank` weight-counting reductions
for 3-block identical completely decomposable binary codes and their Euclidean duals in
`AdjoinRoot f` (`f : (ZMod 2)[X]`), supporting Examples 1 and 2 (`mainnew2.tex` L1301–1334) in
Paolo Santonastaso, *"Completely decomposable rank-metric codes"* (`arXiv:2406.19026`).
-/

public section

namespace Papers.arxiv_2406_19026

open Matrix Polynomial Submodule

/-! ### 1. Polynomial Irreducibility Helpers over `ZMod 2` -/

section IrredHelpers

private lemma add_two_pow_eq_xor' {m r : ℕ} (hr : r < 2 ^ m) : 2 ^ m + r = 2 ^ m ^^^ r := by
  induction m generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    rfl
  | succ m ih =>
    have hr2 : r / 2 < 2 ^ m := by rw [pow_succ'] at hr; omega
    have hpow : 2 ^ (m + 1) = Nat.bit false (2 ^ m) := by simp [Nat.bit, pow_succ']
    have hr_bit : r = Nat.bit r.bodd r.div2 := (Nat.bit_bodd_div2 r).symm
    have hdiv : r.div2 = r / 2 := Nat.div2_val r
    rw [hpow, hr_bit, hdiv, Nat.xor_bit, Bool.false_bne, Nat.bit_val, Nat.bit_val,
      Nat.bit_val, Bool.toNat_false, ← ih hr2]
    omega

/-- `X^m + X + 1 : Polynomial (ZMod 2)` is monic for `2 ≤ m`. -/
theorem monic_X_pow_add_X_add_one {m : ℕ} (hm : 2 ≤ m) :
    (X ^ m + X + 1 : Polynomial (ZMod 2)).Monic := by
  rw [add_assoc]
  refine (monic_X_pow m).add_of_left ?_
  rw [Polynomial.degree_X_pow]
  refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
  · simpa [Polynomial.degree_X] using Nat.cast_lt (α := WithBot ℕ).mpr (by omega : 1 < m)
  · simpa [Polynomial.degree_one] using Nat.cast_lt (α := WithBot ℕ).mpr (by omega : 0 < m)

/-- `natDegree (X^m + X + 1 : Polynomial (ZMod 2)) = m` for `2 ≤ m`. -/
theorem natDegree_X_pow_add_X_add_one {m : ℕ} (hm : 2 ≤ m) :
    (X ^ m + X + 1 : Polynomial (ZMod 2)).natDegree = m := by
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · calc (X + 1 : Polynomial (ZMod 2)).natDegree
        ≤ max (X : Polynomial (ZMod 2)).natDegree (1 : Polynomial (ZMod 2)).natDegree :=
          Polynomial.natDegree_add_le _ _
      _ ≤ 1 := by simp
      _ < m := by omega
      _ = (X ^ m : Polynomial (ZMod 2)).natDegree := by simp

private lemma maskPoly_three_eq : maskPoly 3 = X + 1 := by
  ext i
  rw [coeff_maskPoly, coeff_add, coeff_X, coeff_one]
  rcases i with _ | _ | i
  · rw [show (3 : ℕ).testBit 0 = true by decide]; simp
  · rw [show (3 : ℕ).testBit 1 = true by decide]; simp
  · have ht : (3 : ℕ).testBit (i + 2) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ i + 2)))
    have h1 : 1 ≠ i + 2 := by omega
    have h0 : i + 2 ≠ 0 := by omega
    rw [ht, ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    simp

/-- For `2 ≤ m`, `X^m + X + 1 : Polynomial (ZMod 2)` equals `maskPoly (2 ^ m + 3)`. -/
theorem X_pow_add_X_add_one_eq_maskPoly {m : ℕ} (hm : 2 ≤ m) :
    (X ^ m + X + 1 : Polynomial (ZMod 2)) = maskPoly (2 ^ m + 3) := by
  have h3_lt : 3 < 2 ^ m := lt_of_lt_of_le (by decide : 3 < 2 ^ 2)
    (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hm)
  rw [add_two_pow_eq_xor' h3_lt, maskPoly_xor, maskPoly_two_pow, maskPoly_three_eq, add_assoc]

/-- List-verified irreducibility wrapper over `ZMod 2`. -/
theorem irreducible_of_maskPoly_list {f : Polynomial (ZMod 2)} {m fMask : ℕ} (hm : 2 ≤ m)
    (hf : f = maskPoly fMask) (hdeg : f.natDegree = m)
    (hb : ((List.range (2 ^ (m / 2 + 1))).all fun a ↦
      decide (a < 2) ||
        ((List.range (2 ^ m)).all fun b ↦ decide (b < 2) || decide (bmul a b ≠ fMask))) = true) :
    Irreducible f := by
  refine irreducible_of_maskPoly hm hf hdeg fun a ha b hb' ↦ ?_
  have ha' := List.all_eq_true.mp hb a (List.mem_range.mpr ha)
  rcases Bool.or_eq_true_iff.mp ha' with ha2 | hrest
  · exact Or.inl (of_decide_eq_true ha2)
  · have hb'' := List.all_eq_true.mp hrest b (List.mem_range.mpr hb')
    rcases Bool.or_eq_true_iff.mp hb'' with hb2 | hne
    · exact Or.inr (Or.inl (of_decide_eq_true hb2))
    · exact Or.inr (Or.inr (of_decide_eq_true hne))

end IrredHelpers

/-! ### 2. Characteristic-2 Helpers and 3-Block Primal Weight Counting -/

section PrimalCount

private lemma char_two_neg_eq {E : Type*} [Ring E] [Algebra (ZMod 2) E] (x : E) : -x = x := by
  have h2 : (1 : E) + 1 = 0 := by
    rw [← map_one (algebraMap (ZMod 2) E), ← map_add]
    exact (congrArg (algebraMap (ZMod 2) E) (by decide : (1 + 1 : ZMod 2) = 0)).trans (map_zero _)
  exact neg_eq_iff_add_eq_zero.mpr (by rw [← one_mul x, ← add_mul, h2, zero_mul])

private lemma list_ofFn_append {α : Type*} {a b : ℕ} (f : Fin a → α) (g : Fin b → α) :
    List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn]
    rcases lt_or_ge i a with hi | hi
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_ofFn,
        show (⟨i, by simp only [List.length_ofFn] at h₁; exact h₁⟩ : Fin (a + b)) =
          Fin.castAdd b ⟨i, hi⟩ from Fin.ext rfl, Fin.append_left]
    · rw [List.getElem_append_right (by simp [hi]), List.getElem_ofFn,
        show (⟨i, by simp only [List.length_ofFn] at h₁; exact h₁⟩ : Fin (a + b)) =
          Fin.natAdd a ⟨i - a, by simp only [List.length_ofFn] at h₁; omega⟩ from
          Fin.ext (by simp; omega), Fin.append_right]
      simp only [List.length_ofFn]

private lemma rankWeight_fin_append_zero_left {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a b : ℕ} (g : Fin b → E) :
    rankWeight F (Fin.append (0 : Fin a → E) g) = rankWeight F g := by
  rw [rankWeight_def, rankWeight_def]
  have hsp : Submodule.span F (Set.range (Fin.append (0 : Fin a → E) g)) =
      Submodule.span F (Set.range g) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases lt_or_ge i.1 a with hi | hi
      · rw [show i = Fin.castAdd b ⟨i.1, hi⟩ from Fin.ext rfl, Fin.append_left]
        exact Submodule.zero_mem _
      · rw [show i = Fin.natAdd a ⟨i.1 - a, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right]
        exact Submodule.subset_span (Set.mem_range_self _)
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact Submodule.subset_span ⟨Fin.natAdd a j, by simp [Fin.append_right]⟩
  rw [hsp]

private lemma rankWeight_fin_append_zero_left_three {F E : Type*} [Field F] [Field E] [Algebra F E]
    {a b c : ℕ} (g : Fin b → E) (h : Fin c → E) :
    rankWeight F (Fin.append (Fin.append (0 : Fin a → E) g) h) = rankWeight F (Fin.append g h) := by
  rw [rankWeight_def, rankWeight_def]
  have hsp : Submodule.span F (Set.range (Fin.append (Fin.append (0 : Fin a → E) g) h)) =
      Submodule.span F (Set.range (Fin.append g h)) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rcases lt_or_ge i.1 (a + b) with hi | hi
      · rw [show i = Fin.castAdd c ⟨i.1, hi⟩ from Fin.ext rfl, Fin.append_left]
        rcases lt_or_ge i.1 a with hi0 | hi0
        · rw [show (⟨i.1, hi⟩ : Fin (a + b)) = Fin.castAdd b ⟨i.1, hi0⟩ from Fin.ext rfl,
            Fin.append_left]
          exact Submodule.zero_mem _
        · rw [show (⟨i.1, hi⟩ : Fin (a + b)) = Fin.natAdd a ⟨i.1 - a, by omega⟩ from
            Fin.ext (by simp; omega), Fin.append_right]
          exact Submodule.subset_span
            ⟨Fin.castAdd c ⟨i.1 - a, by omega⟩, by rw [Fin.append_left]⟩
      · rw [show i = Fin.natAdd (a + b) ⟨i.1 - (a + b), by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right]
        exact Submodule.subset_span
          ⟨Fin.natAdd b ⟨i.1 - (a + b), by omega⟩, by rw [Fin.append_right]⟩
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases lt_or_ge j.1 b with hj | hj
      · rw [show j = Fin.castAdd c ⟨j.1, hj⟩ from Fin.ext rfl, Fin.append_left]
        exact Submodule.subset_span ⟨Fin.castAdd c (Fin.natAdd a ⟨j.1, hj⟩), by
          rw [Fin.append_left, Fin.append_right]⟩
      · rw [show j = Fin.natAdd b ⟨j.1 - b, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right]
        exact Submodule.subset_span ⟨Fin.natAdd (a + b) ⟨j.1 - b, by omega⟩, by
          rw [Fin.append_right]⟩
  rw [hsp]

private def blockVec3 {E : Type*} [Mul E] {t : ℕ} (u : Fin t → E) (α : Fin 3 → E) :
    Fin (∑ _ : Fin 3, t) → E :=
  fun idx ↦ let p := finSigmaFinEquiv.symm idx; α p.1 * u p.2

private def sumThreeEquiv (t : ℕ) : Fin (t + t + t) ≃ Fin (∑ _ : Fin 3, t) where
  toFun i :=
    if h0 : i.1 < t then finSigmaFinEquiv ⟨0, ⟨i.1, h0⟩⟩
    else if h1 : i.1 < t + t then finSigmaFinEquiv ⟨1, ⟨i.1 - t, by omega⟩⟩
    else finSigmaFinEquiv ⟨2, ⟨i.1 - (t + t), by omega⟩⟩
  invFun idx :=
    let p := finSigmaFinEquiv.symm idx
    match p.1 with
    | ⟨0, _⟩ => ⟨p.2.1, by omega⟩
    | ⟨1, _⟩ => ⟨t + p.2.1, by omega⟩
    | ⟨2, _⟩ => ⟨t + t + p.2.1, by omega⟩
  left_inv i := by
    by_cases h0 : i.1 < t
    · simp [h0]
    · by_cases h1 : i.1 < t + t
      · simp [h0, h1, Fin.ext_iff]; omega
      · simp [h0, h1, Fin.ext_iff]; omega
  right_inv idx := by
    obtain ⟨⟨a, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    fin_cases a
    · simp [j.2]
    · simp only [Equiv.symm_apply_apply]
      have h1 : ¬ (t + j.1 < t) := by omega
      have h2 : t + j.1 < t + t := by omega
      simp [h1, h2]
    · simp only [Equiv.symm_apply_apply]
      have h1 : ¬ (t + t + j.1 < t) := by omega
      have h2 : ¬ (t + t + j.1 < t + t) := by omega
      simp [h1, h2]

private lemma blockVec3_comp_sumThreeEquiv {E : Type*} [Mul E] {t : ℕ} (u : Fin t → E)
    (α : Fin 3 → E) :
    blockVec3 u α ∘ sumThreeEquiv t =
      Fin.append (Fin.append (α 0 • u) (α 1 • u)) (α 2 • u) := by
  ext i
  by_cases h0 : i.1 < t
  · have hi : i = Fin.castAdd t (Fin.castAdd t ⟨i.1, h0⟩) := Fin.ext rfl
    simp only [Function.comp_apply, blockVec3, sumThreeEquiv, Equiv.coe_fn_mk, h0, ↓reduceDIte,
      Equiv.symm_apply_apply]
    conv_rhs => rw [hi, Fin.append_left, Fin.append_left]
    rfl
  · by_cases h1 : i.1 < t + t
    · have hi : i = Fin.castAdd t (Fin.natAdd t ⟨i.1 - t, by omega⟩) :=
        Fin.ext (by simp; omega)
      simp only [Function.comp_apply, blockVec3, sumThreeEquiv, Equiv.coe_fn_mk, h0, ↓reduceDIte,
        h1, Equiv.symm_apply_apply]
      conv_rhs => rw [hi, Fin.append_left, Fin.append_right]
      rfl
    · have hi : i = Fin.natAdd (t + t) ⟨i.1 - (t + t), by omega⟩ :=
        Fin.ext (by simp; omega)
      simp only [Function.comp_apply, blockVec3, sumThreeEquiv, Equiv.coe_fn_mk, h0, ↓reduceDIte,
        h1, Equiv.symm_apply_apply]
      conv_rhs => rw [hi, Fin.append_right]
      rfl

private lemma blockVec3_mem_piDirectSum {E : Type*} [Field E] {t : ℕ} (u : Fin t → E)
    (α : Fin 3 → E) :
    blockVec3 u α ∈ piDirectSum (fun _ : Fin 3 ↦ Submodule.span E {u}) := by
  rw [mem_piDirectSum_iff]
  intro i
  refine Submodule.mem_span_singleton.mpr ⟨α i, funext fun j ↦ ?_⟩
  simp [blockVec3]

private lemma exists_unique_blockVec3 {E : Type*} [Field E] {t : ℕ} {u : Fin t → E} (hu0 : u ≠ 0)
    {c : Fin (∑ _ : Fin 3, t) → E}
    (hc : c ∈ piDirectSum (fun _ : Fin 3 ↦ Submodule.span E {u})) :
    ∃! α : Fin 3 → E, blockVec3 u α = c := by
  rw [mem_piDirectSum_iff] at hc
  choose α hα using fun i ↦ Submodule.mem_span_singleton.mp (hc i)
  refine ⟨α, ?_, fun β hβ ↦ funext fun i ↦ ?_⟩
  · ext idx
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    simpa [blockVec3] using congrFun (hα i) j
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
    have hval := congrFun hβ (finSigmaFinEquiv ⟨i, j⟩)
    have ha := congrFun (hα i) j
    simp only [blockVec3, Equiv.symm_apply_apply] at hval
    simp only [Pi.smul_apply, smul_eq_mul] at ha
    exact mul_right_cancel₀ hj (hval.trans ha.symm)

private lemma ncard_filter_eq_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    ({x : α | P x}).ncard = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter P)]
  congr 1
  ext x
  simp

private lemma rankWeight_blockVec3_zero_gt {f : Polynomial (ZMod 2)} [Fact (Irreducible f)]
    (hf : f.Monic) {m t : ℕ} (hm2 : 2 ≤ m) (hf_eq : f = X ^ m + X + 1) (hdeg : f.natDegree = m)
    {uMask : Fin t → ℕ} (hu_lt : ∀ j, uMask j < 2 ^ m) (a : (AdjoinRoot f)ˣ)
    {b c : ℕ} (_hb : b < 2 ^ m) (_hc : c < 2 ^ m) :
    rankWeight (ZMod 2) (blockVec3 (fun j ↦ elemOfMask f (uMask j))
        ![(a : AdjoinRoot f), (a : AdjoinRoot f) * elemOfMask f b,
          (a : AdjoinRoot f) * elemOfMask f c]) =
      xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b) ++
        List.ofFn (fun j ↦ fmul m (uMask j) c)) := by
  let u : Fin t → AdjoinRoot f := fun j ↦ elemOfMask f (uMask j)
  let ms : Fin (t + t + t) → ℕ :=
    Fin.append (Fin.append uMask (fun j ↦ fmul m (uMask j) b)) (fun j ↦ fmul m (uMask j) c)
  have hms : ∀ j, ms j < 2 ^ m := fun j ↦ by
    rcases lt_or_ge j.1 (t + t) with hj | hj
    · rw [show j = Fin.castAdd t ⟨j.1, hj⟩ from Fin.ext rfl]
      simp only [ms, Fin.append_left]
      rcases lt_or_ge j.1 t with hj0 | hj0
      · rw [show (⟨j.1, hj⟩ : Fin (t + t)) = Fin.castAdd t ⟨j.1, hj0⟩ from Fin.ext rfl,
          Fin.append_left]
        exact hu_lt _
      · rw [show (⟨j.1, hj⟩ : Fin (t + t)) = Fin.natAdd t ⟨j.1 - t, by omega⟩ from
          Fin.ext (by simp; omega), Fin.append_right]
        exact fmul_lt hm2 (hu_lt _) b
    · rw [show j = Fin.natAdd (t + t) ⟨j.1 - (t + t), by omega⟩ from Fin.ext (by simp; omega)]
      simp only [ms, Fin.append_right]
      exact fmul_lt hm2 (hu_lt _) c
  have hsc : blockVec3 u ![ (a : AdjoinRoot f), (a : AdjoinRoot f) * elemOfMask f b,
      (a : AdjoinRoot f) * elemOfMask f c ] =
      (a : AdjoinRoot f) • blockVec3 u ![1, elemOfMask f b, elemOfMask f c] := by
    ext idx
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    fin_cases i <;> simp [blockVec3, mul_assoc]
  rw [hsc, rankWeight_smul_of_ne_zero (ZMod 2) a.ne_zero,
    ← rankWeight_comp_equiv (ZMod 2) (sumThreeEquiv t), blockVec3_comp_sumThreeEquiv]
  rw [show ![1, elemOfMask f b, elemOfMask f c] 0 = (1 : AdjoinRoot f) from rfl,
    show ![1, elemOfMask f b, elemOfMask f c] 1 = elemOfMask f b from rfl,
    show ![1, elemOfMask f b, elemOfMask f c] 2 = elemOfMask f c from rfl]
  have hvec : Fin.append (Fin.append ((1 : AdjoinRoot f) • u) (elemOfMask f b • u))
      (elemOfMask f c • u) = fun j ↦ elemOfMask f (ms j) := by
    ext j
    dsimp only [ms]
    rcases lt_or_ge j.1 (t + t) with hj | hj
    · conv_lhs => rw [show j = Fin.castAdd t ⟨j.1, hj⟩ from Fin.ext rfl, Fin.append_left]
      conv_rhs => rw [show j = Fin.castAdd t ⟨j.1, hj⟩ from Fin.ext rfl, Fin.append_left]
      rcases lt_or_ge j.1 t with hj0 | hj0
      · conv_lhs =>
          rw [show (⟨j.1, hj⟩ : Fin (t + t)) = Fin.castAdd t ⟨j.1, hj0⟩ from Fin.ext rfl,
            Fin.append_left]
        conv_rhs =>
          rw [show (⟨j.1, hj⟩ : Fin (t + t)) = Fin.castAdd t ⟨j.1, hj0⟩ from Fin.ext rfl,
            Fin.append_left]
        simp [u]
      · conv_lhs =>
          rw [show (⟨j.1, hj⟩ : Fin (t + t)) = Fin.natAdd t ⟨j.1 - t, by omega⟩ from
            Fin.ext (by simp; omega), Fin.append_right]
        conv_rhs =>
          rw [show (⟨j.1, hj⟩ : Fin (t + t)) = Fin.natAdd t ⟨j.1 - t, by omega⟩ from
            Fin.ext (by simp; omega), Fin.append_right]
        simp only [Pi.smul_apply, smul_eq_mul, u]
        rw [mul_comm, ← elemOfMask_fmul hm2 hf_eq (hu_lt _) b]
    · conv_lhs =>
        rw [show j = Fin.natAdd (t + t) ⟨j.1 - (t + t), by omega⟩ from
          Fin.ext (by simp; omega), Fin.append_right]
      conv_rhs =>
        rw [show j = Fin.natAdd (t + t) ⟨j.1 - (t + t), by omega⟩ from
          Fin.ext (by simp; omega), Fin.append_right]
      simp only [Pi.smul_apply, smul_eq_mul, u]
      rw [mul_comm, ← elemOfMask_fmul hm2 hf_eq (hu_lt _) c]
  rw [hvec, rankWeight_elemOfMask_eq_xorRank hf hdeg hms]
  simp only [ms, list_ofFn_append]

private lemma rankWeight_blockVec3_one_gt {f : Polynomial (ZMod 2)} [Fact (Irreducible f)]
    (hf : f.Monic) {m t : ℕ} (hm2 : 2 ≤ m) (hf_eq : f = X ^ m + X + 1) (hdeg : f.natDegree = m)
    {uMask : Fin t → ℕ} (hu_lt : ∀ j, uMask j < 2 ^ m) (a : (AdjoinRoot f)ˣ)
    {b : ℕ} (_hb : b < 2 ^ m) :
    rankWeight (ZMod 2) (blockVec3 (fun j ↦ elemOfMask f (uMask j))
        ![0, (a : AdjoinRoot f), (a : AdjoinRoot f) * elemOfMask f b]) =
      xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b)) := by
  let u : Fin t → AdjoinRoot f := fun j ↦ elemOfMask f (uMask j)
  let ms : Fin (t + t) → ℕ := Fin.append uMask (fun j ↦ fmul m (uMask j) b)
  have hms : ∀ j, ms j < 2 ^ m := fun j ↦ by
    dsimp only [ms]
    rcases lt_or_ge j.1 t with hj | hj
    · rw [show j = Fin.castAdd t ⟨j.1, hj⟩ from Fin.ext rfl, Fin.append_left]
      exact hu_lt _
    · rw [show j = Fin.natAdd t ⟨j.1 - t, by omega⟩ from Fin.ext (by simp; omega),
        Fin.append_right]
      exact fmul_lt hm2 (hu_lt _) b
  have hsc : blockVec3 u ![0, (a : AdjoinRoot f), (a : AdjoinRoot f) * elemOfMask f b] =
      (a : AdjoinRoot f) • blockVec3 u ![0, 1, elemOfMask f b] := by
    ext idx
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    fin_cases i <;> simp [blockVec3, mul_assoc]
  rw [hsc, rankWeight_smul_of_ne_zero (ZMod 2) a.ne_zero,
    ← rankWeight_comp_equiv (ZMod 2) (sumThreeEquiv t), blockVec3_comp_sumThreeEquiv]
  rw [show ![0, 1, elemOfMask f b] 0 = (0 : AdjoinRoot f) from rfl,
    show ![0, 1, elemOfMask f b] 1 = (1 : AdjoinRoot f) from rfl,
    show ![0, 1, elemOfMask f b] 2 = elemOfMask f b from rfl]
  have h0 : ((0 : AdjoinRoot f) • u) = 0 := by ext; simp
  rw [h0, rankWeight_fin_append_zero_left_three]
  have hvec : Fin.append ((1 : AdjoinRoot f) • u) (elemOfMask f b • u) =
      fun j ↦ elemOfMask f (ms j) := by
    ext j
    dsimp only [ms]
    rcases lt_or_ge j.1 t with hj | hj
    · conv_lhs => rw [show j = Fin.castAdd t ⟨j.1, hj⟩ from Fin.ext rfl, Fin.append_left]
      conv_rhs => rw [show j = Fin.castAdd t ⟨j.1, hj⟩ from Fin.ext rfl, Fin.append_left]
      simp [u]
    · conv_lhs =>
        rw [show j = Fin.natAdd t ⟨j.1 - t, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right]
      conv_rhs =>
        rw [show j = Fin.natAdd t ⟨j.1 - t, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right]
      simp only [Pi.smul_apply, smul_eq_mul, u]
      rw [mul_comm, ← elemOfMask_fmul hm2 hf_eq (hu_lt _) b]
  rw [hvec, rankWeight_elemOfMask_eq_xorRank hf hdeg hms]
  simp only [ms, list_ofFn_append]

private lemma rankWeight_blockVec3_two_gt {E : Type*} [Field E] {F : Type*} [Field F] [Algebra F E]
    {t : ℕ} (u : Fin t → E) (a : Eˣ) :
    rankWeight F (blockVec3 u ![0, 0, (a : E)]) = rankWeight F u := by
  have hsc : blockVec3 u ![0, 0, (a : E)] = (a : E) • blockVec3 u ![0, 0, 1] := by
    ext idx
    obtain ⟨⟨i, j⟩, rfl⟩ := finSigmaFinEquiv.surjective idx
    fin_cases i <;> simp [blockVec3]
  rw [hsc, rankWeight_smul_of_ne_zero F a.ne_zero,
    ← rankWeight_comp_equiv F (sumThreeEquiv t), blockVec3_comp_sumThreeEquiv]
  rw [show ![0, 0, (1 : E)] 0 = (0 : E) from rfl,
    show ![0, 0, (1 : E)] 1 = (0 : E) from rfl,
    show ![0, 0, (1 : E)] 2 = (1 : E) from rfl]
  have h0 : ((0 : E) • u) = 0 := by ext; simp
  have h00 : Fin.append (0 : Fin t → E) (0 : Fin t → E) = (0 : Fin (t + t) → E) := by
    ext j
    rcases lt_or_ge j.1 t with hj | hj
    · rw [show j = Fin.castAdd t ⟨j.1, hj⟩ from Fin.ext rfl, Fin.append_left]; rfl
    · rw [show j = Fin.natAdd t ⟨j.1 - t, by omega⟩ from Fin.ext (by simp; omega),
        Fin.append_right]; rfl
  rw [h0, h00, rankWeight_fin_append_zero_left]
  simp

private lemma list_countP_eq_card_filter {l : List ℕ} (hl : l.Nodup) (P : ℕ → Bool) :
    l.countP (fun x ↦ P x) = (l.toFinset.filter fun x ↦ P x = true).card := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
    have ha_fin : a ∉ l.toFinset := by simpa using ha
    rw [List.countP_cons, List.toFinset_cons]
    by_cases hPa : P a = true
    · rw [Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hPa))]
      simp [hPa, ha_fin, ih hl', add_comm]
    · have hPa_f : P a = false := Bool.eq_false_iff.mpr hPa
      rw [Finset.filter_insert, ite_eq_right_iff.mpr (fun h ↦ False.elim (hPa h))]
      simp [hPa_f, ih hl']

/-- **Exact 3-block primal weight count via `xorRank` and candidate filtering**:
expresses `codeWeightCount (ZMod 2) C w` (`w ≠ 0`) for `C = ⨁_{i=0}^2 ⟨u⟩_{AdjoinRoot f}` directly
in terms of decidable `xorRank` counts over a verified candidate list `cands0`. -/
theorem codeWeightCount_three_blocks {f : Polynomial (ZMod 2)} (hf : f.Monic)
    [Fact (Irreducible f)] {m t : ℕ} (hm2 : 2 ≤ m) (hf_eq : f = X ^ m + X + 1)
    (hdeg : f.natDegree = m)
    (ht : 1 ≤ t) (uMask : Fin t → ℕ) (hu_lt : ∀ j, uMask j < 2 ^ m)
    (hu_wt : rankWeight (ZMod 2) (fun j ↦ elemOfMask f (uMask j)) = t)
    (w : ℕ) (hw0 : w ≠ 0) (cands0 : List ℕ) (hcands_nd : cands0.Nodup)
    (hcands_lt : ∀ b ∈ cands0, b < 2 ^ m)
    (hcands_cov : ((List.range (2 ^ m)).all fun b ↦
      decide (b ∈ cands0) ||
        decide (w < xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b)))) =
        true) :
    let u : Fin t → AdjoinRoot f := fun j ↦ elemOfMask f (uMask j)
    let C : TauCeti.LinearCode (AdjoinRoot f) (Fin (∑ _ : Fin 3, t)) :=
      piDirectSum fun _ : Fin 3 ↦ Submodule.span (AdjoinRoot f) {u}
    let n0 : ℕ := (cands0.map fun b ↦ cands0.countP fun c ↦
      decide (xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b) ++
        List.ofFn (fun j ↦ fmul m (uMask j) c)) = w)).sum
    let n1 : ℕ := cands0.countP fun b ↦
      decide (xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b)) = w)
    let n2 : ℕ := if w = t then 1 else 0
    codeWeightCount (ZMod 2) C w = (2 ^ m - 1) * (n0 + n1 + n2) := by
  classical
  dsimp only
  let E := AdjoinRoot f
  let u : Fin t → E := fun j ↦ elemOfMask f (uMask j)
  let C : TauCeti.LinearCode E (Fin (∑ _ : Fin 3, t)) :=
    piDirectSum fun _ : Fin 3 ↦ Submodule.span E {u}
  have he_bij := elemOfMask_bijective hf hdeg
  let eMask : Fin (2 ^ m) ≃ E := Equiv.ofBijective (fun a ↦ elemOfMask f a.1) he_bij
  have _ : Fintype E := Fintype.ofEquiv (Fin (2 ^ m)) eMask
  have hE_card : Fintype.card E = 2 ^ m :=
    (Fintype.card_congr eMask).symm.trans (Fintype.card_fin _)
  have hU_card : Fintype.card Eˣ = 2 ^ m - 1 := by rw [Fintype.card_units, hE_card]
  have hu0 : u ≠ 0 := fun h0 ↦ by
    have h0' : rankWeight (ZMod 2) u = 0 := by rw [h0, rankWeight_zero]
    have ht' : rankWeight (ZMod 2) u = t := hu_wt
    omega
  rw [codeWeightCount_def, weightCount_def]
  have hbij_code : ({v ∈ (C : Set (Fin (∑ _ : Fin 3, t) → E)) | rankWeight (ZMod 2) v = w}).ncard =
      ({α : Fin 3 → E | rankWeight (ZMod 2) (blockVec3 u α) = w}).ncard := by
    refine (Set.ncard_congr (fun α _ ↦ blockVec3 u α) ?_ ?_ ?_).symm
    · intro α hα; exact ⟨blockVec3_mem_piDirectSum u α, hα⟩
    · intro α₁ α₂ _ _ h
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hu0
      ext i
      have := congrFun h (finSigmaFinEquiv ⟨i, j⟩)
      simp only [blockVec3, Equiv.symm_apply_apply] at this
      exact mul_right_cancel₀ hj this
    · intro v ⟨hvC, hvw⟩
      obtain ⟨α, rfl, _⟩ := exists_unique_blockVec3 hu0 hvC
      exact ⟨α, hvw, rfl⟩
  rw [hbij_code, ncard_filter_eq_card]
  have hcov : ∀ b : Fin (2 ^ m),
      xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b.1)) ≤ w →
        b.1 ∈ cands0 := by
    intro b hle
    have hb := List.all_eq_true.mp hcands_cov b.1 (List.mem_range.mpr b.2)
    rcases Bool.or_eq_true_iff.mp hb with hin | hgt
    · exact of_decide_eq_true hin
    · exfalso; exact absurd hle (not_le.mpr (of_decide_eq_true hgt))
  have hpart : (Finset.univ.filter fun α : Fin 3 → E ↦ rankWeight (ZMod 2) (blockVec3 u α) = w) =
      (Finset.univ.filter fun α : Fin 3 → E ↦ α 0 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w) ∪
      (Finset.univ.filter fun α : Fin 3 → E ↦
        α 0 = 0 ∧ α 1 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w) ∪
      (Finset.univ.filter fun α : Fin 3 → E ↦
        α 0 = 0 ∧ α 1 = 0 ∧ α 2 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w) := by
    ext α
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hwt
      by_cases h0 : α 0 = 0
      · by_cases h1 : α 1 = 0
        · by_cases h2 : α 2 = 0
          · exfalso
            have hα0 : α = 0 := funext fun i ↦ by fin_cases i <;> assumption
            have hb0 : blockVec3 u α = 0 := by ext idx; simp [blockVec3, hα0]
            rw [hb0, rankWeight_zero] at hwt
            exact hw0 hwt.symm
          · exact Or.inr ⟨h0, h1, h2, hwt⟩
        · exact Or.inl (Or.inr ⟨h0, h1, hwt⟩)
      · exact Or.inl (Or.inl ⟨h0, hwt⟩)
    · rintro ((⟨_, h⟩ | ⟨_, _, h⟩) | ⟨_, _, _, h⟩) <;> exact h
  have hdisj01 : Disjoint
      (Finset.univ.filter fun α : Fin 3 → E ↦ α 0 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w)
      (Finset.univ.filter fun α : Fin 3 → E ↦
        α 0 = 0 ∧ α 1 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w) := by
    rw [Finset.disjoint_left]; intro α h1 h2
    exact (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hdisj012 : Disjoint
      ((Finset.univ.filter fun α : Fin 3 → E ↦ α 0 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w) ∪
       (Finset.univ.filter fun α : Fin 3 → E ↦
        α 0 = 0 ∧ α 1 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w))
      (Finset.univ.filter fun α : Fin 3 → E ↦
        α 0 = 0 ∧ α 1 = 0 ∧ α 2 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w) := by
    rw [Finset.disjoint_left]; intro α h1 h2
    have h2' := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with h1a | h1b
    · exact (Finset.mem_filter.mp h1a).2.1 h2'.1
    · exact (Finset.mem_filter.mp h1b).2.2.1 h2'.2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01]
  let S0 : Finset (ℕ × ℕ) :=
    (cands0.toFinset ×ˢ cands0.toFinset).filter fun bc ↦
      xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) bc.1) ++
        List.ofFn (fun j ↦ fmul m (uMask j) bc.2)) = w
  have hc0 : (Finset.univ.filter fun α : Fin 3 → E ↦
        α 0 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w).card =
      (2 ^ m - 1) * S0.card := by
    rw [← hU_card, ← Finset.card_univ (α := Eˣ), ← Finset.card_product]
    refine Finset.card_bij
      (fun α hα ↦
        let hα0 := (Finset.mem_filter.mp hα).2.1
        let a := Units.mk0 (α 0) hα0
        let b := (eMask.symm (a⁻¹ • α 1)).1
        let c := (eMask.symm (a⁻¹ • α 2)).1
        (a, (b, c)))
      (fun α hα ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        rcases hα with ⟨hα0, hwt⟩
        let a := Units.mk0 (α 0) hα0
        let b := eMask.symm (a⁻¹ • α 1)
        let c := eMask.symm (a⁻¹ • α 2)
        have hα_eq : α = ![ (a : E), (a : E) * elemOfMask f b.1, (a : E) * elemOfMask f c.1 ] := by
          have hb_eq : elemOfMask f b.1 = (α 0)⁻¹ * α 1 := eMask.apply_symm_apply _
          have hc_eq : elemOfMask f c.1 = (α 0)⁻¹ * α 2 := eMask.apply_symm_apply _
          ext i
          fin_cases i
          · rfl
          · change α 1 = (a : E) * elemOfMask f b.1
            rw [hb_eq, Units.val_mk0, mul_inv_cancel_left₀ hα0]
          · change α 2 = (a : E) * elemOfMask f c.1
            rw [hc_eq, Units.val_mk0, mul_inv_cancel_left₀ hα0]
        have hxwt : xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b.1) ++
            List.ofFn (fun j ↦ fmul m (uMask j) c.1)) = w := by
          rw [← rankWeight_blockVec3_zero_gt hf hm2 hf_eq hdeg hu_lt a b.2 c.2, ← hα_eq, hwt]
        have hlt_b :
            xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b.1)) ≤ w := by
          rw [← hxwt]
          refine xorRank_le_of_subset
            (fun x hx ↦ by
              rcases List.mem_append.mp hx with hx1 | hx2
              · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx1; exact hu_lt j
              · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx2; exact fmul_lt hm2 (hu_lt j) b.1)
            (fun y hy ↦ by
              rcases List.mem_append.mp hy with hy12 | hy3
              · rcases List.mem_append.mp hy12 with hy1 | hy2
                · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy1; exact hu_lt j
                · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy2; exact fmul_lt hm2 (hu_lt j) b.1
              · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy3; exact fmul_lt hm2 (hu_lt j) c.1)
            (fun x hx ↦ List.mem_append_left _ hx)
        have hlt_c :
            xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) c.1)) ≤ w := by
          rw [← hxwt]
          refine xorRank_le_of_subset
            (fun x hx ↦ by
              rcases List.mem_append.mp hx with hx1 | hx2
              · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx1; exact hu_lt j
              · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx2; exact fmul_lt hm2 (hu_lt j) c.1)
            (fun y hy ↦ by
              rcases List.mem_append.mp hy with hy12 | hy3
              · rcases List.mem_append.mp hy12 with hy1 | hy2
                · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy1; exact hu_lt j
                · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy2; exact fmul_lt hm2 (hu_lt j) b.1
              · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy3; exact fmul_lt hm2 (hu_lt j) c.1)
            (fun x hx ↦ by
              rcases List.mem_append.mp hx with hx1 | hx2
              · exact List.mem_append_left _ (List.mem_append_left _ hx1)
              · exact List.mem_append_right _ hx2)
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (hcov b hlt_b),
            List.mem_toFinset.mpr (hcov c hlt_c)⟩, hxwt⟩⟩)
      (fun α₁ hα₁ α₂ hα₂ h ↦ by
        obtain ⟨ha, hbc⟩ := Prod.mk.inj h
        obtain ⟨hb, hc⟩ := Prod.mk.inj hbc
        have h₁0 : α₁ 0 ≠ 0 := (Finset.mem_filter.mp hα₁).2.1
        have h₂0 : α₂ 0 ≠ 0 := (Finset.mem_filter.mp hα₂).2.1
        have ha0 : α₁ 0 = α₂ 0 := congrArg Units.val ha
        have hb0 := congrArg (fun x ↦ elemOfMask f x) hb
        have hc0 := congrArg (fun x ↦ elemOfMask f x) hc
        have he1 : elemOfMask f (eMask.symm ((Units.mk0 (α₁ 0) h₁0)⁻¹ • α₁ 1)).1 =
            (Units.mk0 (α₁ 0) h₁0)⁻¹ • α₁ 1 := eMask.apply_symm_apply _
        have he2 : elemOfMask f (eMask.symm ((Units.mk0 (α₂ 0) h₂0)⁻¹ • α₂ 1)).1 =
            (Units.mk0 (α₂ 0) h₂0)⁻¹ • α₂ 1 := eMask.apply_symm_apply _
        have hc1 : elemOfMask f (eMask.symm ((Units.mk0 (α₁ 0) h₁0)⁻¹ • α₁ 2)).1 =
            (Units.mk0 (α₁ 0) h₁0)⁻¹ • α₁ 2 := eMask.apply_symm_apply _
        have hc2 : elemOfMask f (eMask.symm ((Units.mk0 (α₂ 0) h₂0)⁻¹ • α₂ 2)).1 =
            (Units.mk0 (α₂ 0) h₂0)⁻¹ • α₂ 2 := eMask.apply_symm_apply _
        rw [he1, he2, Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val,
          Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← ha0] at hb0
        rw [hc1, hc2, Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val,
          Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← ha0] at hc0
        ext i
        fin_cases i
        · exact ha0
        · exact mul_left_cancel₀ (inv_ne_zero h₁0) hb0
        · exact mul_left_cancel₀ (inv_ne_zero h₁0) hc0)
      (fun ⟨a, bc⟩ habc ↦ by
        have hbc := Finset.mem_filter.mp (Finset.mem_product.mp habc).2
        have hb_mem := List.mem_toFinset.mp (Finset.mem_product.mp hbc.1).1
        have hc_mem := List.mem_toFinset.mp (Finset.mem_product.mp hbc.1).2
        have hb_lt := hcands_lt bc.1 hb_mem
        have hc_lt := hcands_lt bc.2 hc_mem
        let α : Fin 3 → E := ![ (a : E), (a : E) * elemOfMask f bc.1, (a : E) * elemOfMask f bc.2 ]
        have hα_wt : rankWeight (ZMod 2) (blockVec3 u α) = w := by
          rw [rankWeight_blockVec3_zero_gt hf hm2 hf_eq hdeg hu_lt a hb_lt hc_lt]
          exact hbc.2
        refine ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [α, a.ne_zero], hα_wt⟩, ?_⟩
        refine Prod.ext (Units.ext rfl) (Prod.ext ?_ ?_)
        · change (eMask.symm ((Units.mk0 (α 0) _ )⁻¹ • α 1)).1 = bc.1
          have h1 : (Units.mk0 (α 0) (by simp [α, a.ne_zero]))⁻¹ • α 1 = eMask ⟨bc.1, hb_lt⟩ := by
            simp [α, Units.smul_def, eMask]
          rw [h1, eMask.symm_apply_apply]
        · change (eMask.symm ((Units.mk0 (α 0) _ )⁻¹ • α 2)).1 = bc.2
          have h2 : (Units.mk0 (α 0) (by simp [α, a.ne_zero]))⁻¹ • α 2 = eMask ⟨bc.2, hc_lt⟩ := by
            simp [α, Units.smul_def, eMask]
          rw [h2, eMask.symm_apply_apply])
  let S1 : Finset ℕ := cands0.toFinset.filter fun b ↦
    xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b)) = w
  have hc1 : (Finset.univ.filter fun α : Fin 3 → E ↦
        α 0 = 0 ∧ α 1 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w).card =
      (2 ^ m - 1) * S1.card := by
    rw [← hU_card, ← Finset.card_univ (α := Eˣ), ← Finset.card_product]
    refine Finset.card_bij
      (fun α hα ↦
        let hα1 := (Finset.mem_filter.mp hα).2.2.1
        let a := Units.mk0 (α 1) hα1
        let b := (eMask.symm (a⁻¹ • α 2)).1
        (a, b))
      (fun α hα ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        rcases hα with ⟨h0, h1, hwt⟩
        let a := Units.mk0 (α 1) h1
        let b := eMask.symm (a⁻¹ • α 2)
        have hα_eq : α = ![0, (a : E), (a : E) * elemOfMask f b.1] := by
          have hb_eq : elemOfMask f b.1 = (α 1)⁻¹ * α 2 := eMask.apply_symm_apply _
          ext i
          fin_cases i
          · exact h0
          · rfl
          · change α 2 = (a : E) * elemOfMask f b.1
            rw [hb_eq, Units.val_mk0, mul_inv_cancel_left₀ h1]
        have hxwt :
            xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b.1)) = w := by
          rw [← rankWeight_blockVec3_one_gt hf hm2 hf_eq hdeg hu_lt a b.2, ← hα_eq, hwt]
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hcov b hxwt.le), hxwt⟩⟩)
      (fun α₁ hα₁ α₂ hα₂ h ↦ by
        obtain ⟨ha, hb⟩ := Prod.mk.inj h
        have h10 := (Finset.mem_filter.mp hα₁).2.1
        have h11 : α₁ 1 ≠ 0 := (Finset.mem_filter.mp hα₁).2.2.1
        have h21 : α₂ 1 ≠ 0 := (Finset.mem_filter.mp hα₂).2.2.1
        have h20 := (Finset.mem_filter.mp hα₂).2.1
        have ha1 : α₁ 1 = α₂ 1 := congrArg Units.val ha
        have hb0 := congrArg (fun x ↦ elemOfMask f x) hb
        have he1 : elemOfMask f (eMask.symm ((Units.mk0 (α₁ 1) h11)⁻¹ • α₁ 2)).1 =
            (Units.mk0 (α₁ 1) h11)⁻¹ • α₁ 2 := eMask.apply_symm_apply _
        have he2 : elemOfMask f (eMask.symm ((Units.mk0 (α₂ 1) h21)⁻¹ • α₂ 2)).1 =
            (Units.mk0 (α₂ 1) h21)⁻¹ • α₂ 2 := eMask.apply_symm_apply _
        rw [he1, he2, Units.smul_def, Units.smul_def, Units.val_inv_eq_inv_val,
          Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0, ← ha1] at hb0
        ext i
        fin_cases i
        · exact h10.trans h20.symm
        · exact ha1
        · exact mul_left_cancel₀ (inv_ne_zero h11) hb0)
      (fun ⟨a, b⟩ hab ↦ by
        have hb := Finset.mem_filter.mp (Finset.mem_product.mp hab).2
        have hb_lt := hcands_lt b (List.mem_toFinset.mp hb.1)
        let α : Fin 3 → E := ![0, (a : E), (a : E) * elemOfMask f b]
        have hα_wt : rankWeight (ZMod 2) (blockVec3 u α) = w := by
          rw [rankWeight_blockVec3_one_gt hf hm2 hf_eq hdeg hu_lt a hb_lt]
          exact hb.2
        refine ⟨α, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, rfl, by simp [α, a.ne_zero], hα_wt⟩, ?_⟩
        refine Prod.ext (Units.ext rfl) ?_
        change (eMask.symm ((Units.mk0 (α 1) _ )⁻¹ • α 2)).1 = b
        have h1 : (Units.mk0 (α 1) (by simp [α, a.ne_zero]))⁻¹ • α 2 = eMask ⟨b, hb_lt⟩ := by
          simp [α, Units.smul_def, eMask]
        rw [h1, eMask.symm_apply_apply])
  have hc2 : (Finset.univ.filter fun α : Fin 3 → E ↦
        α 0 = 0 ∧ α 1 = 0 ∧ α 2 ≠ 0 ∧ rankWeight (ZMod 2) (blockVec3 u α) = w).card =
      (2 ^ m - 1) * (if w = t then 1 else 0) := by
    by_cases hwt : w = t
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hwt)), mul_one, ← hU_card,
        ← Finset.card_univ (α := Eˣ)]
      refine Finset.card_bij
        (fun α hα ↦ Units.mk0 (α 2) (Finset.mem_filter.mp hα).2.2.2.1)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun α₁ hα₁ α₂ hα₂ h ↦ by
          have h1 := (Finset.mem_filter.mp hα₁).2
          have h2 := (Finset.mem_filter.mp hα₂).2
          ext i
          fin_cases i
          · exact h1.1.trans h2.1.symm
          · exact h1.2.1.trans h2.2.1.symm
          · exact congrArg Units.val h)
        (fun a _ ↦ by
          let α : Fin 3 → E := ![0, 0, (a : E)]
          have hα_wt : rankWeight (ZMod 2) (blockVec3 u α) = w := by
            rw [rankWeight_blockVec3_two_gt u a, hu_wt, hwt]
          exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, a.ne_zero, hα_wt⟩,
            Units.ext rfl⟩)
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hwt h)), mul_zero, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      rintro α _ ⟨h0, h1, h2, h⟩
      let a := Units.mk0 (α 2) h2
      have hα_eq : α = ![0, 0, (a : E)] := funext fun i ↦ by fin_cases i <;> simp [a, h0, h1]
      rw [hα_eq, rankWeight_blockVec3_two_gt u a, hu_wt] at h
      exact hwt h.symm
  have hS0_eq : S0.card = (cands0.map fun b ↦ cands0.countP fun c ↦
      decide (xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b) ++
        List.ofFn (fun j ↦ fmul m (uMask j) c)) = w)).sum := by
    have hbij : S0 = cands0.toFinset.biUnion fun b ↦
        (cands0.toFinset.filter fun c ↦
          xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b) ++
            List.ofFn (fun j ↦ fmul m (uMask j) c)) = w).image (fun c ↦ (b, c)) := by
      ext ⟨b, c⟩
      simp only [S0, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hb, hc⟩, h⟩
        exact ⟨b, hb, c, ⟨hc, h⟩, rfl, rfl⟩
      · rintro ⟨b', hb', c', ⟨hc', h⟩, rfl, rfl⟩
        exact ⟨⟨hb', hc'⟩, h⟩
    have hdisj : (cands0.toFinset : Set ℕ).PairwiseDisjoint fun b ↦
        (cands0.toFinset.filter fun c ↦
          xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b) ++
            List.ofFn (fun j ↦ fmul m (uMask j) c)) = w).image (fun c ↦ (b, c)) := by
      intro b₁ _ b₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      rintro ⟨x, y⟩ h1 h2
      simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, rfl, rfl⟩
      rcases h2 with ⟨_, _, rfl, rfl⟩
      exact hne rfl
    rw [hbij, Finset.card_biUnion hdisj]
    have hcard_f : ∀ b ∈ cands0.toFinset,
        ((cands0.toFinset.filter fun c ↦
          xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b) ++
            List.ofFn (fun j ↦ fmul m (uMask j) c)) = w).image (fun c ↦ (b, c))).card =
          cands0.countP fun c ↦
            decide (xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b) ++
              List.ofFn (fun j ↦ fmul m (uMask j) c)) = w) := fun b _ ↦ by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2),
        list_countP_eq_card_filter hcands_nd]
      simp only [decide_eq_true_eq]
    rw [Finset.sum_congr rfl hcard_f, ← List.sum_toFinset _ hcands_nd]
  have hS1_eq : S1.card = cands0.countP fun b ↦
      decide (xorRank m (List.ofFn uMask ++ List.ofFn (fun j ↦ fmul m (uMask j) b)) = w) := by
    rw [list_countP_eq_card_filter hcands_nd]
    simp only [S1, decide_eq_true_eq]
  rw [hc0, hc1, hc2, hS0_eq, hS1_eq]
  ring

end PrimalCount

/-! ### 3. Dual Weight Counts in Characteristic `2` -/

section DualCount

/-- **Block-swap weight symmetry for `t = 2`**: for `E / ZMod 2` and `u : Fin 2 → E` with
`u 0 = 1`, swapping coordinates `(0 ↔ 1)` in each block preserves `rankWeight` and maps
`C.euclideanDual` bijectively onto `C = ⨁_{i=0}^2 ⟨u⟩_E`, so `B_w(C⊥) = A_w(C)`. -/
theorem codeWeightCount_euclideanDual_two_block {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {u : Fin 2 → E} (hu0 : u 0 = 1) (w : ℕ) :
    let C : TauCeti.LinearCode E (Fin (∑ _ : Fin 3, 2)) :=
      piDirectSum fun _ : Fin 3 ↦ Submodule.span E {u}
    codeWeightCount (ZMod 2) C.euclideanDual w = codeWeightCount (ZMod 2) C w := by
  dsimp only
  let C : TauCeti.LinearCode E (Fin (∑ _ : Fin 3, 2)) :=
    piDirectSum fun _ : Fin 3 ↦ Submodule.span E {u}
  let σ : Fin (∑ _ : Fin 3, 2) ≃ Fin (∑ _ : Fin 3, 2) :=
    finSigmaFinEquiv.symm.trans
      ((Equiv.sigmaCongrRight fun _ ↦ Equiv.swap (0 : Fin 2) 1).trans finSigmaFinEquiv)
  rw [codeWeightCount_def, codeWeightCount_def, weightCount_def, weightCount_def]
  refine Set.ncard_congr (fun v _ ↦ v ∘ σ)
    (fun v ⟨hv, hwt⟩ ↦ ⟨?_, (rankWeight_comp_equiv (ZMod 2) σ v).trans hwt⟩)
    (fun v₁ v₂ _ _ h ↦ funext fun x ↦ by simpa using congrFun h (σ.symm x))
    (fun c ⟨hc, hwt⟩ ↦ ⟨c ∘ σ.symm, ⟨?_, ?_⟩, funext fun x ↦ by simp⟩)
  · rw [SetLike.mem_coe, mem_piDirectSum_iff]
    intro i
    refine Submodule.mem_span_singleton.mpr ⟨v (finSigmaFinEquiv ⟨i, 1⟩), funext fun j ↦ ?_⟩
    have hdot := Submodule.mem_euclideanDual.mp hv (blockEmbed (fun _ : Fin 3 ↦ 2) i u) (by
      rw [mem_piDirectSum_iff]; intro i'
      rcases eq_or_ne i' i with rfl | hne
      · refine Submodule.mem_span_singleton.mpr ⟨1, funext fun r ↦ ?_⟩
        simp [blockEmbed_apply_self]
      · refine Submodule.mem_span_singleton.mpr ⟨0, funext fun r ↦ ?_⟩
        simp [blockEmbed_apply_of_ne _ hne])
    have hsum : u 0 * v (finSigmaFinEquiv ⟨i, 0⟩) + u 1 * v (finSigmaFinEquiv ⟨i, 1⟩) = 0 := by
      rw [dotProduct, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma,
        Finset.sum_eq_single i (fun j' _ hj' ↦ Finset.sum_eq_zero fun r _ ↦ by
          rw [blockEmbed_apply_of_ne _ hj', zero_mul]) (fun h ↦ absurd (Finset.mem_univ i) h),
        Fin.sum_univ_two, blockEmbed_apply_self, blockEmbed_apply_self] at hdot
      exact hdot
    rw [hu0, one_mul, add_eq_zero_iff_eq_neg, char_two_neg_eq, mul_comm (u 1)] at hsum
    fin_cases j
    · dsimp [σ]; simp [hu0]
    · dsimp [σ]; simp [hsum]
  · rw [SetLike.mem_coe, Submodule.mem_euclideanDual]
    intro y hy
    rw [SetLike.mem_coe, mem_piDirectSum_iff] at hc
    rw [mem_piDirectSum_iff] at hy
    have hdot_i : ∀ i : Fin 3,
        ∑ j : Fin 2, c (σ.symm (finSigmaFinEquiv ⟨i, j⟩)) * y (finSigmaFinEquiv ⟨i, j⟩) = 0 := by
      intro i
      obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp (hc i)
      obtain ⟨β, hβ⟩ := Submodule.mem_span_singleton.mp (hy i)
      have hc0 := congrFun hα 0; have hc1 := congrFun hα 1
      have hy0 := congrFun hβ 0; have hy1 := congrFun hβ 1
      simp only [Pi.smul_apply, smul_eq_mul, hu0, mul_one] at hc0 hc1 hy0 hy1
      rw [Fin.sum_univ_two]
      have hs0 : σ.symm (finSigmaFinEquiv ⟨i, 0⟩) = finSigmaFinEquiv ⟨i, 1⟩ := by
        simp [σ, Equiv.swap_apply_left]
      have hs1 : σ.symm (finSigmaFinEquiv ⟨i, 1⟩) = finSigmaFinEquiv ⟨i, 0⟩ := by
        simp [σ, Equiv.swap_apply_right]
      rw [hs0, hs1, ← hc0, ← hc1, ← hy0, ← hy1]
      have hz : (2 : E) = 0 := by
        rw [← one_add_one_eq_two, ← map_one (algebraMap (ZMod 2) E), ← map_add]
        exact (congrArg (algebraMap (ZMod 2) E) (by decide : (1 + 1 : ZMod 2) = 0)).trans
          (map_zero _)
      rw [show (α * u 1) * β + α * (β * u 1) = (2 : E) * (α * (β * u 1)) by ring, hz, zero_mul]
    exact (dotProduct_comm y _).trans (by
      rw [dotProduct, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
      exact Finset.sum_eq_zero fun i _ ↦ hdot_i i)
  · exact (rankWeight_comp_equiv (ZMod 2) σ.symm c).trans hwt

end DualCount

end Papers.arxiv_2406_19026
