module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import PaperLib.NumberTheory.MultipleZeta.HoffmanAlgebra
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.GradedAlgebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Two-Letter and MZV Shuffle Algebras, Retraction, and Weight Grading

This module formalizes the two-letter shuffle algebra, the MZV shuffle algebra, the one-sided
shuffle-regularization retraction, the depth-1 Euler decomposition product formula, and the
weight grading from Section 1 of Li Guo, Wenchuan Hu, Hongyu Xiang, and Bin Zhang,
*Hopf algebras for the shuffle algebra and fractions from multiple zeta values*
(`arXiv:2401.01372`), under standard Lean axioms:

1. **Two-letter shuffle algebra, word reversal, and shuffle retraction**: `TwoLetterWord`,
   `wordRev`, `TwoLetterShuffleAlg`, `twoLetterRevAlgEquiv`, `TwoLetterShuffleSubalg`,
   `TwoLetterAdmissibleSubalg`, `twoLetterShuffleRetract`, `twoLetterWordOfIndex`,
   `IsAdmissibleIndex`, and `twoLetterPosIndexEquiv`.
2. **MZV shuffle algebra and Euler decomposition**: `MzvShuffleAlgebra`, `mzvVec`, `mzvBasis`,
   `rhoLinearEquiv`, `rhoAlgEquiv`, `mzvVec_singleton_mul_singleton`, `mzvVec_one_mul_one`, and
   `mzvVec_two_mul_one`.
3. **Weight grading**: `indexWeight`, `indexDepth`, `mzvWeightSubmodule`, `mzvWeight_isInternal`,
   and `mzvWeight_gradedAlgebra`.

## Source correspondence & errata

- `Shuffle_Hopf_AlgebraMZV.tex` Section 1 (`L396–560`): Equations `eq:rho`, `eq:hgeq0`, `eq:rho2`,
  Section 1.3 Euler decomposition display (`L532–534`), and Notations (`L559`).
- **Source erratum (`L532–534`)**: the displayed depth-1 shuffle product formula writes upper
  summation limits $s - 1$ (for $[s + i, t - i]$) and $t - 1$ (for $[t + j, s - j]$), which are
  transposed: for $s = 2, t = 1$ at $i = 1$, $t - i = 0 \notin \mathbb{Z}_{\ge 1}$
  (`euler_decomp_literal_bound_nonpos_witness`), and omitting out-of-domain terms gives
  $[2, 1] + [1, 2] \ne 2[2, 1] + [1, 2] = [2] \overline{\sha} [1]$
  (`euler_decomp_swapped_bounds_ne_two_one`). With upper limits $t - 1$ and $s - 1$, the identity
  holds for all $s, t \in \mathbb{N}_+$ (`mzvVec_singleton_mul_singleton`).
-/

public section

namespace Papers.arxiv_2401_01372

open MultipleZeta
open scoped DirectSum

/-! ### Part 1: Two-Letter Shuffle Algebra, Word Reversal, and Shuffle Retraction -/

/-- Two-letter words in $\{x_0, x_1\}^*$, identified with `MultipleZeta.HoffmanWord`
(`.x` is $x_0$ and `.y` is $x_1$). -/
abbrev TwoLetterWord : Type := MultipleZeta.HoffmanWord

/-- Word reversal $w \mapsto w^{\mathrm{rev}}$ on two-letter words. -/
def wordRev (w : TwoLetterWord) : TwoLetterWord := FreeMonoid.ofList w.toList.reverse

theorem wordRev_def (w : TwoLetterWord) : wordRev w = FreeMonoid.ofList w.toList.reverse := by rfl
@[simp, grind =] theorem wordRev_one : wordRev 1 = 1 := by rfl
@[simp, grind =] theorem wordRev_of (a : HoffmanLetter) :
    wordRev (FreeMonoid.of a) = FreeMonoid.of a := by rfl
@[simp, grind =] theorem wordRev_involutive (w : TwoLetterWord) : wordRev (wordRev w) = w :=
  FreeMonoid.toListEquiv.injective (by simp [wordRev_def])
theorem wordRev_injective : Function.Injective wordRev :=
  Function.Involutive.injective wordRev_involutive
@[simp, grind =] theorem wordRev_eq_one_iff (w : TwoLetterWord) : wordRev w = 1 ↔ w = 1 :=
  ⟨fun h ↦ by simpa [wordRev_involutive, wordRev_one] using congrArg wordRev h,
    fun h ↦ h ▸ wordRev_one⟩
@[simp, grind =] theorem wordRev_mul (u v : TwoLetterWord) :
    wordRev (u * v) = wordRev v * wordRev u :=
  FreeMonoid.toListEquiv.injective (by simp [wordRev_def, FreeMonoid.toList_mul])
@[simp, grind =] theorem wordRev_pow (u : TwoLetterWord) (n : ℕ) :
    wordRev (u ^ n) = wordRev u ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ, wordRev_mul, ih, pow_succ']

private lemma listShuffle_append_singleton (x y : List HoffmanLetter) (c d : HoffmanLetter) :
    List.Perm (listShuffle (x ++ [c]) (y ++ [d]))
      ((listShuffle x (y ++ [d])).map (· ++ [c]) ++
        (listShuffle (x ++ [c]) y).map (· ++ [d])) := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil =>
      simp only [List.nil_append, listShuffle_cons_cons, listShuffle_nil_left,
        listShuffle_nil_right, List.map_singleton, List.cons_append]
      exact List.Perm.swap [d, c] [c, d] []
    | cons e y ihy =>
      have h1 := (List.Perm.refl [c :: e :: (y ++ [d])]).append (ihy.map (e :: ·))
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, listShuffle_cons_cons, listShuffle_nil_left,
        List.map_singleton] at h1 ⊢
      rw [h1]; simp only [List.map_cons, List.map_map, Function.comp_def, List.cons_append,
        ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
  | cons e x ihx =>
    induction y with
    | nil =>
      have h1 := ((ihx []).map (e :: ·)).append (List.Perm.refl [d :: e :: (x ++ [c])])
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.nil_append, List.cons_append, listShuffle_cons_cons, listShuffle_nil_right,
        List.map_singleton, List.map_append, List.map_map, Function.comp_def] at h1 ⊢
      rw [h1]; simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel
    | cons f y ihy =>
      have h1 := ((ihx (f :: y)).map (e :: ·)).append (ihy.map (f :: ·))
      rw [← Multiset.coe_eq_coe] at h1 ⊢
      simp only [List.cons_append, listShuffle_cons_cons, List.map_append, List.map_map,
        Function.comp_def] at h1 ⊢
      rw [h1]; simp only [← Multiset.coe_add]; abel

private lemma listShuffle_reverse_perm (u v : List HoffmanLetter) :
    List.Perm ((listShuffle u v).map List.reverse) (listShuffle u.reverse v.reverse) := by
  induction u using List.reverseRecOn generalizing v with
  | nil => simp
  | append_singleton u a ihu =>
    induction v using List.reverseRecOn with
    | nil => simp
    | append_singleton v b ihv =>
      have h1 := (listShuffle_append_singleton u v a b).map List.reverse
      simp only [List.map_append, List.map_map, Function.comp_def, List.reverse_append,
        List.reverse_singleton, List.singleton_append] at h1 ⊢
      rw [listShuffle_cons_cons]
      have hA : List.Perm ((listShuffle u (v ++ [b])).map fun x ↦ a :: x.reverse)
          ((listShuffle u.reverse (b :: v.reverse)).map (a :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append, List.reverse_singleton,
          List.singleton_append] using (ihu (v ++ [b])).map (a :: ·)
      have hB : List.Perm ((listShuffle (u ++ [a]) v).map fun x ↦ b :: x.reverse)
          ((listShuffle (a :: u.reverse) v.reverse).map (b :: ·)) := by
        simpa only [List.map_map, Function.comp_def, List.reverse_append, List.reverse_singleton,
          List.singleton_append] using ihv.map (b :: ·)
      exact h1.trans (hA.append hB)

/-- Word reversal preserves `wordShuffle` up to list permutation. -/
theorem wordRev_wordShuffle (u v : TwoLetterWord) :
    List.Perm ((wordShuffle u v).map wordRev) (wordShuffle (wordRev u) (wordRev v)) := by
  rw [wordShuffle_def, wordShuffle_def, List.map_map]
  simpa only [wordRev_def, Function.comp_def, FreeMonoid.toList_ofList, List.map_map] using
    (listShuffle_reverse_perm u.toList v.toList).map FreeMonoid.ofList

/-- Words in $\mathbb{Q}\mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1$:
empty or ending in $x_1$ (`.y`). -/
def IsEndX1Word (w : TwoLetterWord) : Prop := w = 1 ∨ w.toList.getLast? = some .y

@[grind =] theorem isEndX1Word_iff (w : TwoLetterWord) :
    IsEndX1Word w ↔ w = 1 ∨ w.toList.getLast? = some .y := by rfl
instance instDecidablePredIsEndX1Word : DecidablePred IsEndX1Word :=
  fun w ↦ inferInstanceAs (Decidable (w = 1 ∨ w.toList.getLast? = some .y))

/-- Admissible words in $\mathbb{Q}\mathbf{1} \oplus x_0\mathbb{Q}\langle x_0, x_1\rangle x_1$:
empty or starting with $x_0$ (`.x`) and ending with $x_1$ (`.y`). -/
def IsAdmissibleWord (w : TwoLetterWord) : Prop :=
  w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y)

@[simp, grind =] theorem isAdmissibleWord_iff (w : TwoLetterWord) :
    IsAdmissibleWord w ↔
      w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y) := by rfl
instance instDecidablePredIsAdmissibleWord : DecidablePred IsAdmissibleWord :=
  fun w ↦ inferInstanceAs
    (Decidable (w = 1 ∨ (w.toList.head? = some .x ∧ w.toList.getLast? = some .y)))

/-- Reversal identifies `IsEndX1Word` with `IsHoffmanOneWord`. -/
theorem isEndX1Word_iff_isHoffmanOneWord_wordRev (w : TwoLetterWord) :
    IsEndX1Word w ↔ IsHoffmanOneWord (wordRev w) := by
  rw [isEndX1Word_iff, isHoffmanOneWord_iff, wordRev_eq_one_iff]
  simp only [wordRev_def, FreeMonoid.toList_ofList, List.head?_reverse]

/-- Reversal identifies `IsAdmissibleWord` with `IsHoffmanZeroWord`. -/
theorem isAdmissibleWord_iff_isHoffmanZeroWord_wordRev (w : TwoLetterWord) :
    IsAdmissibleWord w ↔ IsHoffmanZeroWord (wordRev w) := by
  rw [isAdmissibleWord_iff, isHoffmanZeroWord_iff, wordRev_eq_one_iff]
  simp only [wordRev_def, FreeMonoid.toList_ofList, List.head?_reverse, List.getLast?_reverse]
  tauto

theorem isAdmissibleWord_imp_endX1 {w : TwoLetterWord} (hw : IsAdmissibleWord w) :
    IsEndX1Word w := hw.elim Or.inl fun h ↦ Or.inr h.2

/-- The two-letter shuffle algebra $(\mathbb{Q}\langle x_0, x_1\rangle, \sha)$ wrapping
`MultipleZeta.HoffmanAlgebra` with multiplication given by `MultipleZeta.hoffmanShuffle`. -/
@[ext] structure TwoLetterShuffleAlg where
  /-- The underlying element of `MultipleZeta.HoffmanAlgebra`. -/
  toHoffman : HoffmanAlgebra

namespace TwoLetterShuffleAlg

/-- Construct an element of `TwoLetterShuffleAlg` from `HoffmanAlgebra`. -/
@[expose] def ofHoffman (f : HoffmanAlgebra) : TwoLetterShuffleAlg := ⟨f⟩
@[simp, grind =] theorem toHoffman_ofHoffman (f : HoffmanAlgebra) :
    (ofHoffman f).toHoffman = f := by rfl
@[simp, grind =] theorem ofHoffman_toHoffman (x : TwoLetterShuffleAlg) :
    ofHoffman x.toHoffman = x := by rfl

/-- Single-word element $c \cdot w$ in `TwoLetterShuffleAlg`. -/
noncomputable def single (w : TwoLetterWord) (c : ℚ) : TwoLetterShuffleAlg :=
  ofHoffman (MonoidAlgebra.single w c)
@[simp, grind =] theorem toHoffman_single (w : TwoLetterWord) (c : ℚ) :
    (single w c).toHoffman = MonoidAlgebra.single w c := by rfl

noncomputable instance instCommRing : CommRing TwoLetterShuffleAlg where
  zero := ⟨0⟩; add x y := ⟨x.toHoffman + y.toHoffman⟩; neg x := ⟨-x.toHoffman⟩
  sub x y := ⟨x.toHoffman - y.toHoffman⟩; nsmul n x := ⟨n • x.toHoffman⟩
  zsmul n x := ⟨n • x.toHoffman⟩; one := ⟨1⟩; mul x y := ⟨hoffmanShuffle x.toHoffman y.toHoffman⟩
  add_assoc _ _ _ := TwoLetterShuffleAlg.ext (add_assoc _ _ _)
  zero_add _ := TwoLetterShuffleAlg.ext (zero_add _)
  add_zero _ := TwoLetterShuffleAlg.ext (add_zero _)
  nsmul_zero _ := TwoLetterShuffleAlg.ext (zero_smul ℕ _)
  nsmul_succ _ _ := TwoLetterShuffleAlg.ext (succ_nsmul _ _)
  zsmul_zero' _ := TwoLetterShuffleAlg.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := TwoLetterShuffleAlg.ext (succ_nsmul _ _)
  zsmul_neg' _ _ := TwoLetterShuffleAlg.ext (negSucc_zsmul _ _)
  neg_add_cancel _ := TwoLetterShuffleAlg.ext (neg_add_cancel _)
  add_comm _ _ := TwoLetterShuffleAlg.ext (add_comm _ _)
  sub_eq_add_neg _ _ := TwoLetterShuffleAlg.ext (sub_eq_add_neg _ _)
  mul_assoc _ _ _ := TwoLetterShuffleAlg.ext (hoffmanShuffle_assoc _ _ _)
  one_mul _ := TwoLetterShuffleAlg.ext (hoffmanShuffle_one_left _)
  mul_one _ := TwoLetterShuffleAlg.ext (hoffmanShuffle_one_right _)
  left_distrib x _ _ := TwoLetterShuffleAlg.ext (map_add (hoffmanShuffle x.toHoffman) _ _)
  right_distrib _ _ _ := TwoLetterShuffleAlg.ext (LinearMap.map_add₂ hoffmanShuffle _ _ _)
  zero_mul _ := TwoLetterShuffleAlg.ext (LinearMap.map_zero₂ hoffmanShuffle _)
  mul_zero x := TwoLetterShuffleAlg.ext (map_zero (hoffmanShuffle x.toHoffman))
  mul_comm _ _ := TwoLetterShuffleAlg.ext (hoffmanShuffle_comm _ _)

noncomputable instance instAlgebra : Algebra ℚ TwoLetterShuffleAlg where
  smul q x := ⟨q • x.toHoffman⟩
  algebraMap :=
    { toFun := fun q ↦ ⟨q • (1 : HoffmanAlgebra)⟩
      map_one' := TwoLetterShuffleAlg.ext (one_smul ℚ _)
      map_mul' := fun a b ↦ TwoLetterShuffleAlg.ext (by
        change (a * b) • (1 : HoffmanAlgebra) = hoffmanShuffle (a • 1) (b • 1)
        rw [LinearMap.map_smul₂, map_smul, hoffmanShuffle_one_left, smul_smul])
      map_zero' := TwoLetterShuffleAlg.ext (zero_smul ℚ _)
      map_add' := fun a b ↦ TwoLetterShuffleAlg.ext (add_smul a b _) }
  commutes' _ _ := mul_comm _ _
  smul_def' q x := TwoLetterShuffleAlg.ext (by
    change q • x.toHoffman = hoffmanShuffle (q • (1 : HoffmanAlgebra)) x.toHoffman
    rw [LinearMap.map_smul₂, hoffmanShuffle_one_left])

@[simp] theorem toHoffman_zero : (0 : TwoLetterShuffleAlg).toHoffman = 0 := by rfl
@[simp] theorem toHoffman_add (x y : TwoLetterShuffleAlg) :
    (x + y).toHoffman = x.toHoffman + y.toHoffman := by rfl
@[simp] theorem toHoffman_neg (x : TwoLetterShuffleAlg) :
    (-x).toHoffman = -x.toHoffman := by rfl
@[simp] theorem toHoffman_sub (x y : TwoLetterShuffleAlg) :
    (x - y).toHoffman = x.toHoffman - y.toHoffman := by rfl
@[simp] theorem toHoffman_smul (q : ℚ) (x : TwoLetterShuffleAlg) :
    (q • x).toHoffman = q • x.toHoffman := by rfl
@[simp] theorem toHoffman_one : (1 : TwoLetterShuffleAlg).toHoffman = 1 := by rfl
@[simp] theorem toHoffman_mul (x y : TwoLetterShuffleAlg) :
    (x * y).toHoffman = hoffmanShuffle x.toHoffman y.toHoffman := by rfl
theorem one_def : (1 : TwoLetterShuffleAlg) = ofHoffman 1 := by rfl
theorem mul_def (x y : TwoLetterShuffleAlg) :
    x * y = ofHoffman (hoffmanShuffle x.toHoffman y.toHoffman) := by rfl

/-- Linear equivalence between `TwoLetterShuffleAlg` and `HoffmanAlgebra`. -/
noncomputable def toHoffmanLinearEquiv : TwoLetterShuffleAlg ≃ₗ[ℚ] HoffmanAlgebra :=
  { toFun := toHoffman, invFun := ofHoffman, left_inv := ofHoffman_toHoffman,
    right_inv := toHoffman_ofHoffman, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
@[simp] theorem toHoffman_list_sum (L : List TwoLetterShuffleAlg) :
    L.sum.toHoffman = (L.map toHoffman).sum := by
  induction L with | nil => rfl | cons a l ih => simp [ih]
@[simp] theorem single_one_one : single 1 1 = 1 :=
  TwoLetterShuffleAlg.ext (by rw [toHoffman_single, toHoffman_one, MonoidAlgebra.one_def])
theorem single_mul_single (u v : TwoLetterWord) (c d : ℚ) :
    single u c * single v d = (c * d) • ((wordShuffle u v).map fun w ↦ single w 1).sum :=
  TwoLetterShuffleAlg.ext (by simp [hoffmanShuffle_single, List.map_map, Function.comp_def])
end TwoLetterShuffleAlg

private noncomputable def hoffmanRevLinear : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift fun w ↦ MonoidAlgebra.single (wordRev w) 1

private lemma hoffmanRevLinear_single (w : TwoLetterWord) (c : ℚ) :
    hoffmanRevLinear (MonoidAlgebra.single w c) = MonoidAlgebra.single (wordRev w) c := by
  rw [hoffmanRevLinear, hoffmanLinearLift_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma hoffmanRevLinear_involutive (f : HoffmanAlgebra) :
    hoffmanRevLinear (hoffmanRevLinear f) = f := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [hoffmanRevLinear_single, hoffmanRevLinear_single, wordRev_involutive]

private lemma hoffmanRevLinear_one : hoffmanRevLinear 1 = 1 := by
  change hoffmanRevLinear (MonoidAlgebra.single 1 1) = MonoidAlgebra.single 1 1
  rw [hoffmanRevLinear_single, wordRev_one]

private lemma hoffmanRevLinear_shuffle (f g : HoffmanAlgebra) :
    hoffmanRevLinear (hoffmanShuffle f g) =
      hoffmanShuffle (hoffmanRevLinear f) (hoffmanRevLinear g) := by
  rw [← MonoidAlgebra.sum_coeff_single f, ← MonoidAlgebra.sum_coeff_single g]
  simp only [Finsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hoffmanRevLinear_single, hoffmanRevLinear_single, hoffmanShuffle_single,
    hoffmanShuffle_single, map_smul]; congr 1
  have hmap : ∀ L : List TwoLetterWord,
      hoffmanRevLinear ((L.map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum) =
        ((L.map wordRev).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum := by
    intro L; induction L with | nil => simp | cons a l ih => simp [ih, hoffmanRevLinear_single]
  rw [hmap]; exact ((wordRev_wordShuffle u v).map fun w ↦ MonoidAlgebra.single w (1 : ℚ)).sum_eq

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (F : ι → HoffmanAlgebra)
    (w : TwoLetterWord) : (∑ i ∈ s, F i).coeff w = ∑ i ∈ s, (F i).coeff w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

private lemma coeff_hoffmanRevLinear (f : HoffmanAlgebra) (w : TwoLetterWord) :
    (hoffmanRevLinear f).coeff w = f.coeff (wordRev w) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  rw [coeff_finset_sum]
  by_cases hmem : wordRev w ∈ f.coeff.support
  · rw [Finset.sum_eq_single (wordRev w)]
    · rw [hoffmanRevLinear_single, wordRev_involutive, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same]
    · intro u _ hu
      rw [hoffmanRevLinear_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        ite_eq_right_iff.mpr]
      exact fun h ↦ absurd (by simpa [wordRev_involutive] using congrArg wordRev h) hu
    · exact fun hnot ↦ absurd hmem hnot
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [hoffmanRevLinear_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff.mpr]
    exact fun h ↦ absurd
      ((by simpa [wordRev_involutive] using congrArg wordRev h : u = wordRev w) ▸ hu) hmem

/-- Word reversal as an involutive $\mathbb{Q}$-algebra automorphism of `TwoLetterShuffleAlg`. -/
noncomputable def twoLetterRevAlgEquiv : TwoLetterShuffleAlg ≃ₐ[ℚ] TwoLetterShuffleAlg :=
  AlgEquiv.ofLinearEquiv
    { toFun := fun x ↦ ⟨hoffmanRevLinear x.toHoffman⟩
      invFun := fun x ↦ ⟨hoffmanRevLinear x.toHoffman⟩
      left_inv := fun x ↦ TwoLetterShuffleAlg.ext (hoffmanRevLinear_involutive x.toHoffman)
      right_inv := fun x ↦ TwoLetterShuffleAlg.ext (hoffmanRevLinear_involutive x.toHoffman)
      map_add' := fun _ _ ↦ TwoLetterShuffleAlg.ext (map_add hoffmanRevLinear _ _)
      map_smul' := fun q _ ↦ TwoLetterShuffleAlg.ext (map_smul hoffmanRevLinear q _) }
    (TwoLetterShuffleAlg.ext hoffmanRevLinear_one)
    (fun _ _ ↦ TwoLetterShuffleAlg.ext (hoffmanRevLinear_shuffle _ _))

@[simp, grind =] theorem twoLetterRevAlgEquiv_single (w : TwoLetterWord) (c : ℚ) :
    twoLetterRevAlgEquiv (TwoLetterShuffleAlg.single w c) =
      TwoLetterShuffleAlg.single (wordRev w) c :=
  TwoLetterShuffleAlg.ext (hoffmanRevLinear_single w c)
@[simp, grind =] theorem twoLetterRevAlgEquiv_symm :
    twoLetterRevAlgEquiv.symm = twoLetterRevAlgEquiv := by ext x; rfl
@[simp, grind =] theorem twoLetterRevAlgEquiv_involutive (x : TwoLetterShuffleAlg) :
    twoLetterRevAlgEquiv (twoLetterRevAlgEquiv x) = x :=
  TwoLetterShuffleAlg.ext (hoffmanRevLinear_involutive x.toHoffman)

/-- Coefficient of `twoLetterRevAlgEquiv x` at a two-letter word `w`. -/
@[simp, grind =] theorem coeff_twoLetterRevAlgEquiv (x : TwoLetterShuffleAlg) (w : TwoLetterWord) :
    (twoLetterRevAlgEquiv x).toHoffman.coeff w = x.toHoffman.coeff (wordRev w) :=
  coeff_hoffmanRevLinear x.toHoffman w

private lemma rev_mem_hoffmanOne_iff {x : TwoLetterShuffleAlg} :
    (∀ w : TwoLetterWord, x.toHoffman.coeff w ≠ 0 → IsEndX1Word w) ↔
      (twoLetterRevAlgEquiv x).toHoffman ∈ HoffmanOne := by
  rw [mem_hoffmanOne_iff]; refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [← wordRev_involutive w, ← isEndX1Word_iff_isHoffmanOneWord_wordRev]
    exact h (wordRev w) (by rwa [← coeff_twoLetterRevAlgEquiv])
  · rw [isEndX1Word_iff_isHoffmanOneWord_wordRev]
    exact h (wordRev w) (by rwa [coeff_twoLetterRevAlgEquiv, wordRev_involutive])

private lemma rev_mem_hoffmanZero_iff {x : TwoLetterShuffleAlg} :
    (∀ w : TwoLetterWord, x.toHoffman.coeff w ≠ 0 → IsAdmissibleWord w) ↔
      (twoLetterRevAlgEquiv x).toHoffman ∈ HoffmanZero := by
  rw [mem_hoffmanZero_iff]; refine ⟨fun h w hw ↦ ?_, fun h w hw ↦ ?_⟩
  · rw [← wordRev_involutive w, ← isAdmissibleWord_iff_isHoffmanZeroWord_wordRev]
    exact h (wordRev w) (by rwa [← coeff_twoLetterRevAlgEquiv])
  · rw [isAdmissibleWord_iff_isHoffmanZeroWord_wordRev]
    exact h (wordRev w) (by rwa [coeff_twoLetterRevAlgEquiv, wordRev_involutive])

/-- The shuffle subalgebra $\mathbb{Q}\mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1$
of `TwoLetterShuffleAlg`, consisting of elements supported on `IsEndX1Word`. -/
noncomputable def TwoLetterShuffleSubalg : Subalgebra ℚ TwoLetterShuffleAlg where
  carrier := {x | ∀ w : TwoLetterWord, x.toHoffman.coeff w ≠ 0 → IsEndX1Word w}
  mul_mem' hx hy := rev_mem_hoffmanOne_iff.mpr (by
    rw [map_mul, TwoLetterShuffleAlg.toHoffman_mul]
    exact hoffmanShuffle_mem_hoffmanOne (rev_mem_hoffmanOne_iff.mp hx)
      (rev_mem_hoffmanOne_iff.mp hy))
  one_mem' := rev_mem_hoffmanOne_iff.mpr (by
    rw [map_one, TwoLetterShuffleAlg.toHoffman_one]; exact one_mem_hoffmanOne)
  add_mem' hx hy := rev_mem_hoffmanOne_iff.mpr (by
    rw [map_add, TwoLetterShuffleAlg.toHoffman_add]
    exact HoffmanOne.add_mem (rev_mem_hoffmanOne_iff.mp hx) (rev_mem_hoffmanOne_iff.mp hy))
  zero_mem' := rev_mem_hoffmanOne_iff.mpr (by
    rw [map_zero, TwoLetterShuffleAlg.toHoffman_zero]; exact HoffmanOne.zero_mem)
  algebraMap_mem' q := rev_mem_hoffmanOne_iff.mpr (by
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, TwoLetterShuffleAlg.toHoffman_smul,
      TwoLetterShuffleAlg.toHoffman_one]
    exact HoffmanOne.smul_mem q one_mem_hoffmanOne)

@[simp, grind =] theorem mem_twoLetterShuffleSubalg_iff {x : TwoLetterShuffleAlg} :
    x ∈ TwoLetterShuffleSubalg ↔
      ∀ w : TwoLetterWord, x.toHoffman.coeff w ≠ 0 → IsEndX1Word w := by rfl

theorem mem_twoLetterShuffleSubalg_iff_rev_mem_hoffmanOne {x : TwoLetterShuffleAlg} :
    x ∈ TwoLetterShuffleSubalg ↔ (twoLetterRevAlgEquiv x).toHoffman ∈ HoffmanOne :=
  rev_mem_hoffmanOne_iff

theorem single_mem_twoLetterShuffleSubalg {w : TwoLetterWord} (hw : IsEndX1Word w) (c : ℚ) :
    TwoLetterShuffleAlg.single w c ∈ TwoLetterShuffleSubalg := by
  rw [mem_twoLetterShuffleSubalg_iff_rev_mem_hoffmanOne, twoLetterRevAlgEquiv_single,
    TwoLetterShuffleAlg.toHoffman_single]
  exact single_mem_hoffmanOne ((isEndX1Word_iff_isHoffmanOneWord_wordRev w).mp hw) c

/-- The admissible shuffle subalgebra $\mathbb{Q}\mathbf{1} \oplus x_0\mathbb{Q}\langle x_0,
x_1\rangle x_1$ of `TwoLetterShuffleAlg`, supported on `IsAdmissibleWord`. -/
noncomputable def TwoLetterAdmissibleSubalg : Subalgebra ℚ TwoLetterShuffleAlg where
  carrier := {x | ∀ w : TwoLetterWord, x.toHoffman.coeff w ≠ 0 → IsAdmissibleWord w}
  mul_mem' hx hy := rev_mem_hoffmanZero_iff.mpr (by
    rw [map_mul, TwoLetterShuffleAlg.toHoffman_mul]
    exact hoffmanShuffle_mem_hoffmanZero (rev_mem_hoffmanZero_iff.mp hx)
      (rev_mem_hoffmanZero_iff.mp hy))
  one_mem' := rev_mem_hoffmanZero_iff.mpr (by
    rw [map_one, TwoLetterShuffleAlg.toHoffman_one]; exact one_mem_hoffmanZero)
  add_mem' hx hy := rev_mem_hoffmanZero_iff.mpr (by
    rw [map_add, TwoLetterShuffleAlg.toHoffman_add]
    exact HoffmanZero.add_mem (rev_mem_hoffmanZero_iff.mp hx) (rev_mem_hoffmanZero_iff.mp hy))
  zero_mem' := rev_mem_hoffmanZero_iff.mpr (by
    rw [map_zero, TwoLetterShuffleAlg.toHoffman_zero]; exact HoffmanZero.zero_mem)
  algebraMap_mem' q := rev_mem_hoffmanZero_iff.mpr (by
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, TwoLetterShuffleAlg.toHoffman_smul,
      TwoLetterShuffleAlg.toHoffman_one]
    exact HoffmanZero.smul_mem q one_mem_hoffmanZero)

@[simp, grind =] theorem mem_twoLetterAdmissibleSubalg_iff {x : TwoLetterShuffleAlg} :
    x ∈ TwoLetterAdmissibleSubalg ↔
      ∀ w : TwoLetterWord, x.toHoffman.coeff w ≠ 0 → IsAdmissibleWord w := by rfl

theorem mem_twoLetterAdmissibleSubalg_iff_rev_mem_hoffmanZero {x : TwoLetterShuffleAlg} :
    x ∈ TwoLetterAdmissibleSubalg ↔ (twoLetterRevAlgEquiv x).toHoffman ∈ HoffmanZero :=
  rev_mem_hoffmanZero_iff

theorem twoLetterAdmissibleSubalg_le_shuffleSubalg :
    TwoLetterAdmissibleSubalg ≤ TwoLetterShuffleSubalg :=
  fun _ hx w hw ↦ isAdmissibleWord_imp_endX1 (hx w hw)

/-! #### One-sided shuffle-regularization retraction onto `TwoLetterShuffleSubalg` -/

private def splitLeadingX : List HoffmanLetter → ℕ × List HoffmanLetter
  | [] => (0, [])
  | .y :: rest => (0, .y :: rest)
  | .x :: rest => ((splitLeadingX rest).1 + 1, (splitLeadingX rest).2)

private lemma splitLeadingX_spec (l : List HoffmanLetter) :
    l = List.replicate (splitLeadingX l).1 .x ++ (splitLeadingX l).2 ∧
      ((splitLeadingX l).2 = [] ∨ ∃ v, (splitLeadingX l).2 = .y :: v) := by
  induction l with
  | nil => exact ⟨rfl, Or.inl rfl⟩
  | cons a rest ih =>
    cases a with
    | y => exact ⟨rfl, Or.inr ⟨rest, rfl⟩⟩
    | x => exact ⟨by simpa only [splitLeadingX, List.replicate_succ, List.cons_append] using
              congrArg (.x :: ·) ih.1, ih.2⟩

private noncomputable def regLeftElem (w : HoffmanWord) : HoffmanAlgebra :=
  let p := splitLeadingX w.toList
  match p.2 with
  | [] => if p.1 = 0 then 1 else 0
  | .x :: _ => 0
  | .y :: v => ((-1 : ℚ) ^ p.1) •
      (hoffmanY * hoffmanShuffle (hoffmanX ^ p.1) (MonoidAlgebra.single (FreeMonoid.ofList v) 1))

private noncomputable def shuffleRegLeftProj : HoffmanAlgebra →ₗ[ℚ] HoffmanAlgebra :=
  hoffmanLinearLift regLeftElem

private lemma shuffleRegLeftProj_single (w : HoffmanWord) (c : ℚ) :
    shuffleRegLeftProj (MonoidAlgebra.single w c) = c • regLeftElem w :=
  hoffmanLinearLift_single regLeftElem w c

private lemma hoffmanX_pow_single (m : ℕ) :
    hoffmanX ^ m = MonoidAlgebra.single (FreeMonoid.of .x ^ m) 1 := by
  rw [hoffmanX_def, MonoidAlgebra.single_pow, one_pow]

private lemma toList_of_x_pow (n : ℕ) :
    (FreeMonoid.of HoffmanLetter.x ^ n).toList = List.replicate n .x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', FreeMonoid.toList_mul, FreeMonoid.toList_of, ih, List.replicate_succ]; rfl

private lemma splitLeadingX_replicate_x_append (m : ℕ) (t : List HoffmanLetter)
    (ht : t = [] ∨ ∃ v, t = .y :: v) : splitLeadingX (List.replicate m .x ++ t) = (m, t) := by
  induction m with
  | zero => rw [List.replicate_zero, List.nil_append]; rcases ht with rfl | ⟨v, rfl⟩ <;> rfl
  | succ m ihm => rw [List.replicate_succ, List.cons_append, splitLeadingX, ihm]

private lemma shuffleRegLeftProj_x_pow (m : ℕ) :
    shuffleRegLeftProj (hoffmanX ^ m) = if m = 0 then 1 else 0 := by
  rw [hoffmanX_pow_single, shuffleRegLeftProj_single, one_smul]; dsimp only [regLeftElem]
  have hx : splitLeadingX ((FreeMonoid.of HoffmanLetter.x ^ m).toList) = (m, []) := by
    rw [toList_of_x_pow]; simpa using splitLeadingX_replicate_x_append m [] (Or.inl rfl)
  rw [hx]

private lemma shuffleRegLeftProj_x_pow_mul_y (m : ℕ) (v : HoffmanWord) :
    shuffleRegLeftProj (hoffmanX ^ m * (hoffmanY * MonoidAlgebra.single v 1)) =
      ((-1 : ℚ) ^ m) • (hoffmanY * hoffmanShuffle (hoffmanX ^ m) (MonoidAlgebra.single v 1)) := by
  rw [hoffmanX_pow_single, hoffmanY_def, MonoidAlgebra.single_mul_single,
    MonoidAlgebra.single_mul_single, one_mul, one_mul, shuffleRegLeftProj_single, one_smul]
  dsimp only [regLeftElem]
  have hxy : splitLeadingX
      ((FreeMonoid.of HoffmanLetter.x ^ m * (FreeMonoid.of HoffmanLetter.y * v)).toList) =
      (m, .y :: v.toList) := by
    rw [FreeMonoid.toList_mul, toList_of_x_pow, FreeMonoid.toList_mul, FreeMonoid.toList_of,
      List.singleton_append]
    exact splitLeadingX_replicate_x_append m (.y :: v.toList) (Or.inr ⟨v.toList, rfl⟩)
  rw [hxy]; simp only [← hoffmanX_pow_single, ← hoffmanY_def, FreeMonoid.ofList_toList]

private lemma shuffleRegLeftProj_of_mem_hoffmanOne {f : HoffmanAlgebra} (hf : f ∈ HoffmanOne) :
    shuffleRegLeftProj f = f := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum]
  refine Finset.sum_congr rfl fun w hw ↦ ?_; rw [shuffleRegLeftProj_single]
  rcases mem_hoffmanOne_iff.mp hf w (Finsupp.mem_support_iff.mp hw) with rfl | hy
  · change f.coeff 1 • (1 : HoffmanAlgebra) = MonoidAlgebra.single 1 (f.coeff 1)
    rw [MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  · cases hlist : w.toList with
    | nil => simp [hlist] at hy
    | cons a v =>
      simp only [hlist, List.head?_cons, Option.some.injEq] at hy; subst hy
      have hw_eq : w = FreeMonoid.of .y * FreeMonoid.ofList v := by
        rw [← FreeMonoid.ofList_toList w, hlist, FreeMonoid.ofList_cons]
      dsimp only [regLeftElem]; rw [hlist]; dsimp only [splitLeadingX]
      rw [pow_zero, one_smul, show hoffmanX ^ 0 = 1 from pow_zero _, hoffmanShuffle_one_left,
        hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul, ← hw_eq,
        MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma hoffmanY_mul_mem_hoffmanOne (g : HoffmanAlgebra) : hoffmanY * g ∈ HoffmanOne := by
  rw [← MonoidAlgebra.sum_coeff_single g, Finsupp.sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  rw [hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]
  exact single_mem_hoffmanOne (isHoffmanOneWord_y_mul u) _

private lemma shuffleRegLeftProj_mem_hoffmanOne (f : HoffmanAlgebra) :
    shuffleRegLeftProj f ∈ HoffmanOne := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun w _ ↦ ?_
  rw [shuffleRegLeftProj_single]; refine Submodule.smul_mem _ _ ?_; dsimp only [regLeftElem]
  cases (splitLeadingX w.toList).2 with
  | nil =>
    split_ifs
    · exact single_mem_hoffmanOne isHoffmanOneWord_one 1
    · exact Submodule.zero_mem _
  | cons a _ =>
    cases a with
    | x => exact Submodule.zero_mem _
    | y => exact Submodule.smul_mem _ _ (hoffmanY_mul_mem_hoffmanOne _)

private lemma hoffmanShuffle_x_pow (a b : ℕ) :
    hoffmanShuffle (hoffmanX ^ a) (hoffmanX ^ b) =
      (((a + b).choose a : ℕ) : ℚ) • hoffmanX ^ (a + b) := by
  induction a generalizing b with
  | zero =>
    rw [pow_zero, hoffmanShuffle_one_left, zero_add, Nat.choose_zero_right, Nat.cast_one, one_smul]
  | succ a iha =>
    induction b with
    | zero =>
      rw [pow_zero, hoffmanShuffle_one_right, add_zero, Nat.choose_self, Nat.cast_one, one_smul]
    | succ b ihb =>
      have hxa : hoffmanX ^ (a + 1) =
          MonoidAlgebra.single (FreeMonoid.of .x * FreeMonoid.of .x ^ a) 1 := by
        rw [hoffmanX_pow_single, pow_succ']
      have hxb : hoffmanX ^ (b + 1) =
          MonoidAlgebra.single (FreeMonoid.of .x * FreeMonoid.of .x ^ b) 1 := by
        rw [hoffmanX_pow_single, pow_succ']
      rw [hxa, hxb, hoffmanShuffle_of_mul_single, ← hoffmanX_def, ← hoffmanX_pow_single,
        ← hoffmanX_pow_single, ← hxa, ← hxb, iha (b + 1), ihb,
        Algebra.mul_smul_comm, Algebra.mul_smul_comm, ← pow_succ', ← pow_succ',
        show a + (b + 1) + 1 = a + 1 + (b + 1) by omega,
        show a + 1 + b + 1 = a + 1 + (b + 1) by omega, ← add_smul]
      congr 1; rw [show a + 1 + b = a + (b + 1) by omega, ← Nat.cast_add,
        show a + 1 + (b + 1) = (a + (b + 1)) + 1 by omega, Nat.choose_succ_succ (a + (b + 1)) a]

private lemma x_pow_mul_y_eq_sum_shuffle (m : ℕ) (v : HoffmanWord) :
    hoffmanX ^ m * (hoffmanY * MonoidAlgebra.single v 1) =
      ∑ j ∈ Finset.range (m + 1), ((-1 : ℚ) ^ (m - j)) • hoffmanShuffle (hoffmanX ^ j)
        (hoffmanY * hoffmanShuffle (hoffmanX ^ (m - j)) (MonoidAlgebra.single v 1)) := by
  induction m with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, Nat.sub_self, pow_zero, pow_zero, one_mul,
      one_smul, hoffmanShuffle_one_left, hoffmanShuffle_one_left]
  | succ m ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, hoffmanShuffle_one_left]
    have hstep : ∀ k ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ (m + 1 - (k + 1))) • hoffmanShuffle (hoffmanX ^ (k + 1))
            (hoffmanY * hoffmanShuffle (hoffmanX ^ (m + 1 - (k + 1))) (MonoidAlgebra.single v 1)) =
          hoffmanX * (((-1 : ℚ) ^ (m - k)) • hoffmanShuffle (hoffmanX ^ k)
              (hoffmanY * hoffmanShuffle (hoffmanX ^ (m - k)) (MonoidAlgebra.single v 1))) +
            (((-1 : ℚ) ^ (m - k)) * (((m + 1).choose (k + 1) : ℕ) : ℚ)) •
              (hoffmanY * hoffmanShuffle (hoffmanX ^ (m + 1)) (MonoidAlgebra.single v 1)) := by
      intro k hk; rw [Finset.mem_range] at hk
      have hxk : hoffmanX ^ (k + 1) =
          MonoidAlgebra.single (FreeMonoid.of .x * FreeMonoid.of .x ^ k) 1 := by
        rw [hoffmanX_pow_single, pow_succ']
      rw [show m + 1 - (k + 1) = m - k by omega, hxk, hoffmanY_def, hoffmanShuffle_of_mul_left,
        ← hoffmanX_def, ← hoffmanY_def, ← hoffmanX_pow_single, ← hxk, ← hoffmanShuffle_assoc,
        hoffmanShuffle_x_pow, LinearMap.map_smul₂, Algebra.mul_smul_comm,
        show k + 1 + (m - k) = m + 1 by omega, smul_add, Algebra.mul_smul_comm, smul_smul]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← Finset.mul_sum, ← ih,
      pow_succ' hoffmanX m, mul_assoc]
    have hbinom_zero : (∑ k ∈ Finset.range (m + 1),
        ((-1 : ℚ) ^ (m - k)) * (((m + 1).choose (k + 1) : ℕ) : ℚ)) + (-1 : ℚ) ^ (m + 1) = 0 := by
      have hb := add_pow (1 : ℚ) (-1 : ℚ) (m + 1)
      rw [add_neg_cancel, zero_pow (Nat.succ_ne_zero m), Finset.sum_range_succ'] at hb
      simp only [one_pow, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        mul_one] at hb
      rw [← hb.symm]; congr 1
      exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk; rw [show m + 1 - (k + 1) = m - k by omega]
    rw [← Finset.sum_smul, add_assoc, ← add_smul, hbinom_zero, zero_smul, add_zero]

private lemma shuffleRegLeftProj_shuffle_x_pow_right_hoffmanOne :
    ∀ (j : ℕ), 1 ≤ j → ∀ {f : HoffmanAlgebra}, f ∈ HoffmanOne →
      shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) f) = 0 := by
  intro j; induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj f hf; rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [show MonoidAlgebra.single v (f.coeff v) = f.coeff v • MonoidAlgebra.single v 1 by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
    suffices shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) (MonoidAlgebra.single v 1)) = 0 by
      rw [this, smul_zero]
    rcases mem_hoffmanOne_iff.mp hf v (Finsupp.mem_support_iff.mp hv) with rfl | hy
    · change shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) 1) = 0
      rw [hoffmanShuffle_one_right, shuffleRegLeftProj_x_pow, ite_eq_right (by omega)]
    · cases hvlist : v.toList with
      | nil => simp [hvlist] at hy
      | cons a u =>
        simp only [hvlist, List.head?_cons, Option.some.injEq] at hy; subst hy
        rw [show MonoidAlgebra.single v (1 : ℚ) =
            hoffmanY * MonoidAlgebra.single (FreeMonoid.ofList u) 1 by
          rw [show v = FreeMonoid.of .y * FreeMonoid.ofList u by
            rw [← FreeMonoid.ofList_toList v, hvlist, FreeMonoid.ofList_cons],
            hoffmanY_def, MonoidAlgebra.single_mul_single, one_mul]]
        have hid := congrArg shuffleRegLeftProj
          (x_pow_mul_y_eq_sum_shuffle j (FreeMonoid.ofList u))
        rw [shuffleRegLeftProj_x_pow_mul_y, map_sum] at hid
        cases j with
        | zero => omega
        | succ j' =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ'] at hid
          have hmid : ∑ k ∈ Finset.range j', shuffleRegLeftProj ((-1 : ℚ) ^ (j' + 1 - (k + 1)) •
              hoffmanShuffle (hoffmanX ^ (k + 1)) (hoffmanY * hoffmanShuffle
                (hoffmanX ^ (j' + 1 - (k + 1))) (MonoidAlgebra.single (FreeMonoid.ofList u) 1))) =
              0 := Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_range] at hk
            rw [map_smul, ih (k + 1) (by omega) (by omega) (hoffmanY_mul_mem_hoffmanOne _),
              smul_zero]
          rw [hmid, zero_add, Nat.sub_zero, pow_zero, hoffmanShuffle_one_left, map_smul,
            shuffleRegLeftProj_of_mem_hoffmanOne (hoffmanY_mul_mem_hoffmanOne _),
            Nat.sub_self, pow_zero, one_smul, pow_zero, hoffmanShuffle_one_left] at hid
          simpa only [add_sub_cancel_left, sub_self] using congrArg (· - ((-1 : ℚ) ^ (j' + 1)) •
            (hoffmanY * hoffmanShuffle (hoffmanX ^ (j' + 1))
              (MonoidAlgebra.single (FreeMonoid.ofList u) 1))) hid.symm

private lemma single_word_decomp_x_pow (v : HoffmanWord) :
    (∃ m : ℕ, MonoidAlgebra.single v (1 : ℚ) = hoffmanX ^ m) ∨ ∃ (m : ℕ) (u : HoffmanWord),
      MonoidAlgebra.single v (1 : ℚ) = hoffmanX ^ m * (hoffmanY * MonoidAlgebra.single u 1) := by
  obtain ⟨hl, hcases⟩ := splitLeadingX_spec v.toList; set m := (splitLeadingX v.toList).1
  rcases hcases with hnil | ⟨u, hu⟩
  · refine Or.inl ⟨m, ?_⟩
    rw [show v = FreeMonoid.of .x ^ m by rw [← FreeMonoid.ofList_toList v, hl, hnil,
      List.append_nil, ← toList_of_x_pow, FreeMonoid.ofList_toList], hoffmanX_pow_single]
  · refine Or.inr ⟨m, FreeMonoid.ofList u, ?_⟩
    have hlist_eq : v.toList = (FreeMonoid.of HoffmanLetter.x ^ m *
        (FreeMonoid.of HoffmanLetter.y * FreeMonoid.ofList u)).toList := by
      rw [FreeMonoid.toList_mul, toList_of_x_pow, FreeMonoid.toList_mul, FreeMonoid.toList_of,
        FreeMonoid.toList_ofList, List.singleton_append, ← hu]; exact hl
    rw [show v = FreeMonoid.of .x ^ m * (FreeMonoid.of .y * FreeMonoid.ofList u) by
      rw [← FreeMonoid.ofList_toList v, hlist_eq, FreeMonoid.ofList_toList],
      hoffmanX_pow_single, hoffmanY_def, MonoidAlgebra.single_mul_single,
      MonoidAlgebra.single_mul_single, one_mul, one_mul]

private lemma shuffleRegLeftProj_shuffle_x_pow_right (f : HoffmanAlgebra) {j : ℕ} (hj : 1 ≤ j) :
    shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) f) = 0 := by
  rw [← MonoidAlgebra.sum_coeff_single f, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [show MonoidAlgebra.single v (f.coeff v) = f.coeff v • MonoidAlgebra.single v 1 by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul, map_smul]
  suffices shuffleRegLeftProj (hoffmanShuffle (hoffmanX ^ j) (MonoidAlgebra.single v 1)) = 0 by
    rw [this, smul_zero]
  rcases single_word_decomp_x_pow v with ⟨m, hm⟩ | ⟨m, u, hmu⟩
  · rw [hm, hoffmanShuffle_x_pow, map_smul, shuffleRegLeftProj_x_pow,
      ite_eq_right (by omega : j + m ≠ 0), smul_zero]
  · rw [hmu, x_pow_mul_y_eq_sum_shuffle, map_sum, map_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [LinearMap.map_smul, map_smul, ← hoffmanShuffle_assoc, hoffmanShuffle_x_pow,
      LinearMap.map_smul₂, map_smul, shuffleRegLeftProj_shuffle_x_pow_right_hoffmanOne (j + k)
        (by omega) (hoffmanY_mul_mem_hoffmanOne _), smul_zero, smul_zero]

private lemma shuffleRegLeftProj_eq_proj_left (a b : HoffmanAlgebra) :
    shuffleRegLeftProj (hoffmanShuffle a b) =
      shuffleRegLeftProj (hoffmanShuffle (shuffleRegLeftProj a) b) := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, LinearMap.map_sum₂, map_sum]
  conv_rhs =>
    rw [← MonoidAlgebra.sum_coeff_single a, Finsupp.sum, map_sum, LinearMap.map_sum₂, map_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [show MonoidAlgebra.single u (a.coeff u) = a.coeff u • MonoidAlgebra.single u 1 by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
    LinearMap.map_smul₂, map_smul, map_smul, LinearMap.map_smul₂, map_smul]; congr 1
  rcases single_word_decomp_x_pow u with ⟨m, hm⟩ | ⟨m, v, hmu⟩
  · rw [hm, shuffleRegLeftProj_x_pow]; cases m with
    | zero => rw [pow_zero, ite_eq_left rfl]
    | succ k =>
      rw [ite_eq_right (Nat.succ_ne_zero k), LinearMap.map_zero, LinearMap.zero_apply, map_zero]
      exact shuffleRegLeftProj_shuffle_x_pow_right b (Nat.succ_pos k)
  · rw [hmu, shuffleRegLeftProj_x_pow_mul_y, x_pow_mul_y_eq_sum_shuffle, LinearMap.map_sum₂,
      map_sum, Finset.sum_range_succ']
    have hmid : ∑ k ∈ Finset.range m, shuffleRegLeftProj (hoffmanShuffle
        (((-1 : ℚ) ^ (m - (k + 1))) • hoffmanShuffle (hoffmanX ^ (k + 1))
          (hoffmanY * hoffmanShuffle (hoffmanX ^ (m - (k + 1))) (MonoidAlgebra.single v 1))) b) =
        0 := Finset.sum_eq_zero fun k _ ↦ by
      rw [LinearMap.map_smul₂, map_smul, hoffmanShuffle_assoc,
        shuffleRegLeftProj_shuffle_x_pow_right _ (Nat.succ_pos k), smul_zero]
    rw [hmid, zero_add, Nat.sub_zero, pow_zero, hoffmanShuffle_one_left]

private lemma shuffleRegLeftProj_shuffle (f g : HoffmanAlgebra) :
    shuffleRegLeftProj (hoffmanShuffle f g) =
      hoffmanShuffle (shuffleRegLeftProj f) (shuffleRegLeftProj g) := by
  rw [shuffleRegLeftProj_eq_proj_left f g, hoffmanShuffle_comm,
    shuffleRegLeftProj_eq_proj_left g (shuffleRegLeftProj f), hoffmanShuffle_comm,
    shuffleRegLeftProj_of_mem_hoffmanOne (hoffmanShuffle_mem_hoffmanOne
      (shuffleRegLeftProj_mem_hoffmanOne f) (shuffleRegLeftProj_mem_hoffmanOne g))]

/-- The one-sided shuffle-regularization algebra retraction
$(\mathbb{Q}\langle x_0, x_1\rangle, \sha) \to (\mathbb{Q}\mathbf{1} \oplus
\mathbb{Q}\langle x_0, x_1\rangle x_1, \sha)$, fixing `TwoLetterShuffleSubalg` elementwise and
sending $x_0^m \mapsto 0$ for all $m \ge 1$. -/
noncomputable def twoLetterShuffleRetract :
    TwoLetterShuffleAlg →ₐ[ℚ] TwoLetterShuffleSubalg where
  toFun x := ⟨twoLetterRevAlgEquiv (TwoLetterShuffleAlg.ofHoffman
      (shuffleRegLeftProj (twoLetterRevAlgEquiv x).toHoffman)), by
    rw [mem_twoLetterShuffleSubalg_iff_rev_mem_hoffmanOne, twoLetterRevAlgEquiv_involutive,
      TwoLetterShuffleAlg.toHoffman_ofHoffman]; exact shuffleRegLeftProj_mem_hoffmanOne _⟩
  map_one' := Subtype.ext (by dsimp only; rw [map_one, TwoLetterShuffleAlg.toHoffman_one,
    shuffleRegLeftProj_of_mem_hoffmanOne one_mem_hoffmanOne, ← TwoLetterShuffleAlg.one_def,
    map_one, Subalgebra.coe_one])
  map_mul' x y := Subtype.ext (by
    rw [Subalgebra.coe_mul]; dsimp only
    rw [map_mul, TwoLetterShuffleAlg.toHoffman_mul, shuffleRegLeftProj_shuffle,
      ← TwoLetterShuffleAlg.toHoffman_ofHoffman (shuffleRegLeftProj _),
      ← TwoLetterShuffleAlg.toHoffman_ofHoffman
        (shuffleRegLeftProj (twoLetterRevAlgEquiv y).toHoffman),
      ← TwoLetterShuffleAlg.mul_def, map_mul]
    simp only [TwoLetterShuffleAlg.toHoffman_ofHoffman])
  map_zero' := Subtype.ext (by rw [Subalgebra.coe_zero]; dsimp only; rw [map_zero,
    TwoLetterShuffleAlg.toHoffman_zero, map_zero]; exact map_zero twoLetterRevAlgEquiv)
  map_add' x y := Subtype.ext (by rw [Subalgebra.coe_add]; dsimp only; rw [map_add,
    TwoLetterShuffleAlg.toHoffman_add, map_add, ← map_add twoLetterRevAlgEquiv]; rfl)
  commutes' q := Subtype.ext (by
    rw [Subalgebra.coe_algebraMap]; dsimp only
    rw [AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one, TwoLetterShuffleAlg.toHoffman_smul,
      TwoLetterShuffleAlg.toHoffman_one, map_smul,
      shuffleRegLeftProj_of_mem_hoffmanOne one_mem_hoffmanOne]
    change twoLetterRevAlgEquiv (q • (1 : TwoLetterShuffleAlg)) = q • 1; rw [map_smul, map_one])

@[simp, grind =] theorem twoLetterShuffleRetract_of_mem {x : TwoLetterShuffleAlg}
    (hx : x ∈ TwoLetterShuffleSubalg) : twoLetterShuffleRetract x = ⟨x, hx⟩ := Subtype.ext (by
  change twoLetterRevAlgEquiv (TwoLetterShuffleAlg.ofHoffman
    (shuffleRegLeftProj (twoLetterRevAlgEquiv x).toHoffman)) = x
  rw [shuffleRegLeftProj_of_mem_hoffmanOne
      (mem_twoLetterShuffleSubalg_iff_rev_mem_hoffmanOne.mp hx),
    TwoLetterShuffleAlg.ofHoffman_toHoffman, twoLetterRevAlgEquiv_involutive])

@[simp, grind =] theorem twoLetterShuffleRetract_single_of_endX1 {w : TwoLetterWord}
    (hw : IsEndX1Word w) (c : ℚ) :
    (twoLetterShuffleRetract (TwoLetterShuffleAlg.single w c) : TwoLetterShuffleAlg) =
      TwoLetterShuffleAlg.single w c := by
  rw [twoLetterShuffleRetract_of_mem (single_mem_twoLetterShuffleSubalg hw c)]

@[simp, grind =] theorem twoLetterShuffleRetract_single_x0_pow {m : ℕ} (hm : 1 ≤ m) (c : ℚ) :
    twoLetterShuffleRetract (TwoLetterShuffleAlg.single (FreeMonoid.of .x ^ m) c) = 0 := by
  apply Subtype.ext; rw [Subalgebra.coe_zero]
  have hcoe : (twoLetterShuffleRetract (TwoLetterShuffleAlg.single (FreeMonoid.of .x ^ m) c) :
      TwoLetterShuffleAlg) = twoLetterRevAlgEquiv (TwoLetterShuffleAlg.ofHoffman
        (shuffleRegLeftProj (twoLetterRevAlgEquiv
          (TwoLetterShuffleAlg.single (FreeMonoid.of .x ^ m) c)).toHoffman)) := rfl
  rw [hcoe, twoLetterRevAlgEquiv_single, wordRev_pow, wordRev_of,
    TwoLetterShuffleAlg.toHoffman_single,
    show MonoidAlgebra.single (FreeMonoid.of HoffmanLetter.x ^ m) c = c • hoffmanX ^ m by
      rw [hoffmanX_pow_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one],
    map_smul, shuffleRegLeftProj_x_pow, ite_eq_right (by omega), smul_zero]
  exact map_zero twoLetterRevAlgEquiv

@[simp, grind =] theorem twoLetterShuffleRetract_single_x0 :
    twoLetterShuffleRetract (TwoLetterShuffleAlg.single (FreeMonoid.of .x) 1) = 0 := by
  simpa using twoLetterShuffleRetract_single_x0_pow le_rfl 1

/-! #### Index-to-word encoding and admissibility -/

/-- Index-to-word encoding $[s_1, \dots, s_k] \mapsto x_0^{s_1 - 1} x_1 \cdots x_0^{s_k - 1} x_1$
in `TwoLetterWord`. -/
def twoLetterWordOfIndex : List ℕ+ → TwoLetterWord
  | [] => 1
  | a :: s => FreeMonoid.of .x ^ (a.val - 1) * FreeMonoid.of .y * twoLetterWordOfIndex s

@[simp] theorem twoLetterWordOfIndex_nil : twoLetterWordOfIndex [] = 1 := by rfl
@[simp] theorem twoLetterWordOfIndex_cons (a : ℕ+) (s : List ℕ+) :
    twoLetterWordOfIndex (a :: s) =
      FreeMonoid.of .x ^ (a.val - 1) * FreeMonoid.of .y * twoLetterWordOfIndex s := by rfl

theorem twoLetterWordOfIndex_append (s t : List ℕ+) :
    twoLetterWordOfIndex (s ++ t) = twoLetterWordOfIndex s * twoLetterWordOfIndex t := by
  induction s with | nil => simp | cons a s ih => simp [ih, mul_assoc]

/-- Reversing `twoLetterWordOfIndex s` yields Hoffman's word for the reversed index list. -/
theorem wordRev_twoLetterWordOfIndex (s : List ℕ+) :
    wordRev (twoLetterWordOfIndex s) = hoffmanWordOfIndex (s.reverse.map PNat.val) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [twoLetterWordOfIndex_cons, wordRev_mul, wordRev_mul, wordRev_pow, wordRev_of, wordRev_of,
      ih, List.reverse_cons, List.map_append, List.map_singleton, hoffmanWordOfIndex_append,
      hoffmanWordOfIndex_cons, hoffmanWordOfIndex_nil, mul_one]

/-- Every word `twoLetterWordOfIndex s` lies in `IsEndX1Word`. -/
theorem isEndX1Word_twoLetterWordOfIndex (s : List ℕ+) :
    IsEndX1Word (twoLetterWordOfIndex s) := by
  rw [isEndX1Word_iff_isHoffmanOneWord_wordRev, wordRev_twoLetterWordOfIndex]
  exact isHoffmanOneWord_wordOfIndex _

/-- Admissibility of a positive index tuple $[s_1, \dots, s_k]$: empty or $s_1 \ge 2$. -/
def IsAdmissibleIndex (s : List ℕ+) : Prop := ∀ h : s ≠ [], 2 ≤ (s.head h).val

@[simp] theorem isAdmissibleIndex_nil : IsAdmissibleIndex [] := fun h ↦ absurd rfl h
@[simp, grind =] theorem isAdmissibleIndex_cons (a : ℕ+) (s : List ℕ+) :
    IsAdmissibleIndex (a :: s) ↔ 2 ≤ a.val := by simp [IsAdmissibleIndex]
instance instDecidablePredIsAdmissibleIndex : DecidablePred IsAdmissibleIndex :=
  fun s ↦ match s with
    | [] => isTrue isAdmissibleIndex_nil
    | a :: s => decidable_of_iff (2 ≤ a.val) (isAdmissibleIndex_cons a s).symm

/-- A word `twoLetterWordOfIndex s` is admissible iff `s` is an admissible index. -/
theorem isAdmissibleWord_twoLetterWordOfIndex_iff (s : List ℕ+) :
    IsAdmissibleWord (twoLetterWordOfIndex s) ↔ IsAdmissibleIndex s := by
  cases s with
  | nil => simp
  | cons a s =>
    rw [isAdmissibleWord_iff, isAdmissibleIndex_cons]
    have hne : twoLetterWordOfIndex (a :: s) ≠ 1 := fun h1 ↦ by
      have hlen := congrArg (fun w : TwoLetterWord ↦ w.toList.length) (congrArg wordRev h1)
      rw [wordRev_twoLetterWordOfIndex, wordRev_one] at hlen
      simp [List.reverse_cons, hoffmanWordOfIndex_append, FreeMonoid.toList_mul] at hlen
    rw [or_iff_right hne, and_iff_left ((isEndX1Word_twoLetterWordOfIndex _).resolve_left hne),
      twoLetterWordOfIndex_cons]
    cases hm : a.val - 1 with
    | zero => have ha1 : a.val = 1 := by have := a.pos; omega
              simp [ha1, FreeMonoid.toList_mul]
    | succ m => have ha2 : 2 ≤ a.val := by omega
                simp [ha2, pow_succ', FreeMonoid.toList_mul]

/-- The bijection `List ℕ+ ≃ {w : TwoLetterWord // IsEndX1Word w}` via `twoLetterWordOfIndex`. -/
def twoLetterPosIndexEquiv : List ℕ+ ≃ {w : TwoLetterWord // IsEndX1Word w} where
  toFun s := ⟨twoLetterWordOfIndex s, isEndX1Word_twoLetterWordOfIndex s⟩
  invFun w := (hoffmanPosIndexEquiv.symm
    ⟨wordRev w.1, (isEndX1Word_iff_isHoffmanOneWord_wordRev w.1).mp w.2⟩).reverse
  left_inv s := by
    dsimp only
    have hsub : (⟨wordRev (twoLetterWordOfIndex s),
        (isEndX1Word_iff_isHoffmanOneWord_wordRev _).mp (isEndX1Word_twoLetterWordOfIndex s)⟩ :
        {w : HoffmanWord // IsHoffmanOneWord w}) = hoffmanPosIndexEquiv s.reverse :=
      Subtype.ext (by simp [hoffmanPosIndexEquiv_apply, wordRev_twoLetterWordOfIndex])
    rw [hsub, Equiv.symm_apply_apply, List.reverse_reverse]
  right_inv w := by
    apply Subtype.ext; apply wordRev_injective; dsimp only
    rw [wordRev_twoLetterWordOfIndex, List.reverse_reverse]
    exact congrArg Subtype.val (hoffmanPosIndexEquiv.apply_symm_apply
      ⟨wordRev w.1, (isEndX1Word_iff_isHoffmanOneWord_wordRev w.1).mp w.2⟩)

@[simp, grind =] theorem twoLetterPosIndexEquiv_apply (s : List ℕ+) :
    (twoLetterPosIndexEquiv s).1 = twoLetterWordOfIndex s := by rfl
theorem twoLetterWordOfIndex_injective : Function.Injective twoLetterWordOfIndex :=
  fun _ _ h ↦ twoLetterPosIndexEquiv.injective (Subtype.ext h)

/-! ### Part 2: The MZV Shuffle Algebra $(\mathcal{H}_{\mathbb{Z}_{\ge 1}}, \overline{\sha})$ -/

/-- The MZV shuffle algebra $(\mathcal{H}_{\mathbb{Z}_{\ge 1}}, \overline{\sha})$, freely
spanned over $\mathbb{Q}$ by positive integer lists `List ℕ+` (with `[]` representing
$\mathbf{1}$). -/
@[ext] structure MzvShuffleAlgebra where
  /-- The underlying finitely supported function `List ℕ+ →₀ ℚ`. -/
  toFinsupp : List ℕ+ →₀ ℚ

namespace MzvShuffleAlgebra
/-- Construct an element of `MzvShuffleAlgebra` from `List ℕ+ →₀ ℚ`. -/
@[expose] def ofFinsupp (f : List ℕ+ →₀ ℚ) : MzvShuffleAlgebra := ⟨f⟩
@[simp, grind =] theorem toFinsupp_ofFinsupp (f : List ℕ+ →₀ ℚ) :
    (ofFinsupp f).toFinsupp = f := by rfl
@[simp, grind =] theorem ofFinsupp_toFinsupp (x : MzvShuffleAlgebra) :
    ofFinsupp x.toFinsupp = x := by rfl

noncomputable instance instAddCommGroup : AddCommGroup MzvShuffleAlgebra where
  zero := ⟨0⟩; add x y := ⟨x.toFinsupp + y.toFinsupp⟩; neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩; nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc _ _ _ := MzvShuffleAlgebra.ext (add_assoc _ _ _)
  zero_add _ := MzvShuffleAlgebra.ext (zero_add _)
  add_zero _ := MzvShuffleAlgebra.ext (add_zero _)
  nsmul_zero _ := MzvShuffleAlgebra.ext (zero_smul ℕ _)
  nsmul_succ _ _ := MzvShuffleAlgebra.ext (succ_nsmul _ _)
  zsmul_zero' _ := MzvShuffleAlgebra.ext (zero_smul ℤ _)
  zsmul_succ' _ _ := MzvShuffleAlgebra.ext (succ_nsmul _ _)
  zsmul_neg' _ _ := MzvShuffleAlgebra.ext (negSucc_zsmul _ _)
  neg_add_cancel _ := MzvShuffleAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := MzvShuffleAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := MzvShuffleAlgebra.ext (sub_eq_add_neg _ _)

noncomputable instance instSMul : SMul ℚ MzvShuffleAlgebra := ⟨fun q x ↦ ⟨q • x.toFinsupp⟩⟩
noncomputable instance instModule : Module ℚ MzvShuffleAlgebra where
  toSMul := instSMul
  one_smul _ := MzvShuffleAlgebra.ext (one_smul ℚ _)
  mul_smul a b _ := MzvShuffleAlgebra.ext (mul_smul a b _)
  smul_zero q := MzvShuffleAlgebra.ext (smul_zero q)
  smul_add q _ _ := MzvShuffleAlgebra.ext (smul_add q _ _)
  add_smul a b _ := MzvShuffleAlgebra.ext (add_smul a b _)
  zero_smul _ := MzvShuffleAlgebra.ext (zero_smul ℚ _)

@[simp] theorem toFinsupp_zero : (0 : MzvShuffleAlgebra).toFinsupp = 0 := by rfl
@[simp] theorem toFinsupp_add (x y : MzvShuffleAlgebra) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := by rfl
@[simp] theorem toFinsupp_neg (x : MzvShuffleAlgebra) :
    (-x).toFinsupp = -x.toFinsupp := by rfl
@[simp] theorem toFinsupp_sub (x y : MzvShuffleAlgebra) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := by rfl
@[simp] theorem toFinsupp_smul (q : ℚ) (x : MzvShuffleAlgebra) :
    (q • x).toFinsupp = q • x.toFinsupp := by rfl

/-- Linear equivalence `MzvShuffleAlgebra ≃ₗ[ℚ] (List ℕ+ →₀ ℚ)`. -/
noncomputable def toFinsuppLinearEquiv : MzvShuffleAlgebra ≃ₗ[ℚ] (List ℕ+ →₀ ℚ) :=
  { toFun := toFinsupp, invFun := ofFinsupp, left_inv := ofFinsupp_toFinsupp,
    right_inv := toFinsupp_ofFinsupp, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
end MzvShuffleAlgebra

/-- The canonical basis vector $[\vec{s}] \in \mathcal{H}_{\mathbb{Z}_{\ge 1}}$ (with `mzvVec []`
representing $\mathbf{1}$). -/
noncomputable def mzvVec (s : List ℕ+) : MzvShuffleAlgebra :=
  MzvShuffleAlgebra.ofFinsupp (Finsupp.single s 1)
theorem mzvVec_def (s : List ℕ+) :
    mzvVec s = MzvShuffleAlgebra.ofFinsupp (Finsupp.single s 1) := by rfl
@[simp, grind =] theorem toFinsupp_mzvVec (s : List ℕ+) :
    (mzvVec s).toFinsupp = Finsupp.single s 1 := by rfl

/-- The canonical $\mathbb{Q}$-basis of `MzvShuffleAlgebra` indexed by `List ℕ+`. -/
noncomputable def mzvBasis : Module.Basis (List ℕ+) ℚ MzvShuffleAlgebra :=
  Module.Basis.ofRepr MzvShuffleAlgebra.toFinsuppLinearEquiv
@[simp, grind =] theorem mzvBasis_repr (x : MzvShuffleAlgebra) :
    mzvBasis.repr x = x.toFinsupp := by rfl
@[simp, grind =] theorem mzvBasis_apply (s : List ℕ+) : mzvBasis s = mzvVec s :=
  MzvShuffleAlgebra.toFinsuppLinearEquiv.injective (by
    change mzvBasis.repr (mzvBasis s) = (mzvVec s).toFinsupp
    rw [Module.Basis.repr_self, toFinsupp_mzvVec])

/-- Weight $|[s_1, \dots, s_k]| = s_1 + \cdots + s_k$ of a positive integer index tuple. -/
def indexWeight (s : List ℕ+) : ℕ := (s.map PNat.val).sum
/-- Depth $\mathrm{dep}(s_1, \dots, s_k) = k$ of a positive integer index tuple. -/
def indexDepth (s : List ℕ+) : ℕ := s.length
@[simp, grind =] theorem indexWeight_nil : indexWeight [] = 0 := by rfl
@[simp, grind =] theorem indexWeight_cons (a : ℕ+) (s : List ℕ+) :
    indexWeight (a :: s) = a.val + indexWeight s := by rfl
theorem indexWeight_append (s t : List ℕ+) :
    indexWeight (s ++ t) = indexWeight s + indexWeight t := by simp [indexWeight]
@[simp, grind =] theorem indexWeight_reverse (s : List ℕ+) :
    indexWeight s.reverse = indexWeight s := by simp [indexWeight]
@[simp, grind =] theorem indexDepth_nil : indexDepth [] = 0 := by rfl
@[simp, grind =] theorem indexDepth_cons (a : ℕ+) (s : List ℕ+) :
    indexDepth (a :: s) = indexDepth s + 1 := by rfl

theorem length_twoLetterWordOfIndex (s : List ℕ+) :
    (twoLetterWordOfIndex s).toList.length = indexWeight s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rw [twoLetterWordOfIndex_cons, FreeMonoid.toList_mul, FreeMonoid.toList_mul,
      FreeMonoid.toList_of, toList_of_x_pow, List.length_append, List.length_append,
      List.length_replicate, List.length_singleton, ih, indexWeight_cons]
    have ha := a.pos; omega

private noncomputable def rhoRawTo (x : MzvShuffleAlgebra) : TwoLetterShuffleSubalg :=
  ⟨TwoLetterShuffleAlg.ofHoffman (x.toFinsupp.sum fun s c ↦
      MonoidAlgebra.single (twoLetterWordOfIndex s) c), by
    have hmem : (∑ s ∈ x.toFinsupp.support,
        TwoLetterShuffleAlg.single (twoLetterWordOfIndex s) (x.toFinsupp s)) ∈
        TwoLetterShuffleSubalg :=
      Subalgebra.sum_mem _ fun s _ ↦
        single_mem_twoLetterShuffleSubalg (isEndX1Word_twoLetterWordOfIndex s) _
    have hcoe : (∑ s ∈ x.toFinsupp.support,
        TwoLetterShuffleAlg.single (twoLetterWordOfIndex s) (x.toFinsupp s)).toHoffman =
        x.toFinsupp.sum fun s c ↦ MonoidAlgebra.single (twoLetterWordOfIndex s) c := by
      rw [Finsupp.sum]
      exact map_sum TwoLetterShuffleAlg.toHoffmanLinearEquiv
        (fun s ↦ TwoLetterShuffleAlg.single (twoLetterWordOfIndex s) (x.toFinsupp s)) _
    rw [mem_twoLetterShuffleSubalg_iff, ← hcoe]; exact hmem⟩

private noncomputable def rhoRawInv (y : TwoLetterShuffleSubalg) : MzvShuffleAlgebra :=
  MzvShuffleAlgebra.ofFinsupp (y.1.toHoffman.coeff.sum fun w c ↦
    if hw : IsEndX1Word w then Finsupp.single (twoLetterPosIndexEquiv.symm ⟨w, hw⟩) c else 0)

private lemma coeff_rhoRawTo (x : MzvShuffleAlgebra) (w : TwoLetterWord) :
    (rhoRawTo x).1.toHoffman.coeff w =
      if hw : IsEndX1Word w then x.toFinsupp (twoLetterPosIndexEquiv.symm ⟨w, hw⟩) else 0 := by
  change (x.toFinsupp.sum fun s c ↦ MonoidAlgebra.single (twoLetterWordOfIndex s) c).coeff w = _
  rw [Finsupp.sum, coeff_finset_sum]; split_ifs with hw
  · let t := twoLetterPosIndexEquiv.symm ⟨w, hw⟩
    have ht : twoLetterWordOfIndex t = w :=
      congrArg Subtype.val (twoLetterPosIndexEquiv.apply_symm_apply ⟨w, hw⟩)
    by_cases hmem : t ∈ x.toFinsupp.support
    · rw [Finset.sum_eq_single t]
      · rw [ht, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro s _ hs; rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff.mpr]
        exact fun heq ↦ (hs (twoLetterWordOfIndex_injective (heq.trans ht.symm))).elim
      · exact fun hnot ↦ absurd hmem hnot
    · rw [Finsupp.notMem_support_iff.mp hmem]; refine Finset.sum_eq_zero fun s hs ↦ ?_
      rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff.mpr]
      exact fun heq ↦ (hmem ((twoLetterWordOfIndex_injective (heq.trans ht.symm)) ▸ hs)).elim
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, ite_eq_right_iff.mpr]
    exact fun heq ↦ (hw (heq ▸ isEndX1Word_twoLetterWordOfIndex s)).elim

private lemma rhoRaw_left_inv (x : MzvShuffleAlgebra) : rhoRawInv (rhoRawTo x) = x := by
  apply MzvShuffleAlgebra.ext; ext s
  change ((rhoRawTo x).1.toHoffman.coeff.sum fun w c ↦
    if hw : IsEndX1Word w then Finsupp.single (twoLetterPosIndexEquiv.symm ⟨w, hw⟩) c else 0) s =
    x.toFinsupp s
  rw [Finsupp.sum_apply, Finsupp.sum]
  let w₀ := twoLetterWordOfIndex s
  have hw₀ : IsEndX1Word w₀ := isEndX1Word_twoLetterWordOfIndex s
  have hsymm : twoLetterPosIndexEquiv.symm ⟨w₀, hw₀⟩ = s :=
    twoLetterPosIndexEquiv.symm_apply_apply s
  by_cases hmem : w₀ ∈ (rhoRawTo x).1.toHoffman.coeff.support
  · rw [Finset.sum_eq_single w₀]
    · rw [dite_eq_left hw₀, hsymm, Finsupp.single_eq_same, coeff_rhoRawTo, dite_eq_left hw₀, hsymm]
    · intro w _ hne; split_ifs with hw
      · rw [Finsupp.single_apply, ite_eq_right_iff.mpr]; intro hseq
        have := congrArg (fun t ↦ (twoLetterPosIndexEquiv t).1) hseq
        rw [twoLetterPosIndexEquiv.apply_symm_apply, twoLetterPosIndexEquiv_apply] at this
        exact (hne this).elim
      · simp
    · exact fun hnot ↦ absurd hmem hnot
  · have hc0 := Finsupp.notMem_support_iff.mp hmem
    rw [coeff_rhoRawTo, dite_eq_left hw₀, hsymm] at hc0; rw [hc0]
    refine Finset.sum_eq_zero fun w hw_supp ↦ ?_; split_ifs with hw
    · rw [Finsupp.single_apply, ite_eq_right_iff.mpr]; intro hseq
      have := congrArg (fun t ↦ (twoLetterPosIndexEquiv t).1) hseq
      rw [twoLetterPosIndexEquiv.apply_symm_apply, twoLetterPosIndexEquiv_apply] at this
      have hweq : w = w₀ := this
      exact (hmem (hweq ▸ hw_supp)).elim
    · simp

private lemma rhoRaw_right_inv (y : TwoLetterShuffleSubalg) : rhoRawTo (rhoRawInv y) = y := by
  apply Subtype.ext; apply TwoLetterShuffleAlg.ext
  change ((y.1.toHoffman.coeff.sum fun w c ↦
      if hw : IsEndX1Word w then Finsupp.single (twoLetterPosIndexEquiv.symm ⟨w, hw⟩) c else 0).sum
      fun s c ↦ MonoidAlgebra.single (twoLetterWordOfIndex s) c) = y.1.toHoffman
  rw [Finsupp.sum_sum_index (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [MonoidAlgebra.single_add])]
  conv_rhs => rw [← MonoidAlgebra.sum_coeff_single y.1.toHoffman]
  rw [Finsupp.sum, Finsupp.sum]; refine Finset.sum_congr rfl fun w hw_supp ↦ ?_
  have hw : IsEndX1Word w := y.2 w (Finsupp.mem_support_iff.mp hw_supp)
  rw [dite_eq_left hw, Finsupp.sum_single_index (by simp)]
  congr 1; exact congrArg Subtype.val (twoLetterPosIndexEquiv.apply_symm_apply ⟨w, hw⟩)

private lemma rhoRawTo_ofFinsupp_add (f g : List ℕ+ →₀ ℚ) :
    rhoRawTo ⟨f + g⟩ = rhoRawTo ⟨f⟩ + rhoRawTo ⟨g⟩ :=
  Subtype.ext (TwoLetterShuffleAlg.ext
    (Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [MonoidAlgebra.single_add])))

private lemma rhoRawTo_ofFinsupp_smul (q : ℚ) (f : List ℕ+ →₀ ℚ) :
    rhoRawTo ⟨q • f⟩ = q • rhoRawTo ⟨f⟩ := by
  apply Subtype.ext; apply TwoLetterShuffleAlg.ext
  change ((q • f).sum fun s c ↦ MonoidAlgebra.single (twoLetterWordOfIndex s) c) =
    q • (f.sum fun s c ↦ MonoidAlgebra.single (twoLetterWordOfIndex s) c)
  rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [MonoidAlgebra.smul_single]

/-- The linear isomorphism $\rho : \mathcal{H}_{\mathbb{Z}_{\ge 1}} \xrightarrow{\sim}
\mathbb{Q}\mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1$ (Eq. `eq:rho2`), sending
$[s_1, \dots, s_k] \mapsto x_0^{s_1 - 1} x_1 \cdots x_0^{s_k - 1} x_1$. -/
noncomputable def rhoLinearEquiv : MzvShuffleAlgebra ≃ₗ[ℚ] TwoLetterShuffleSubalg where
  toFun := rhoRawTo; invFun := rhoRawInv
  left_inv := rhoRaw_left_inv; right_inv := rhoRaw_right_inv
  map_add' x y := rhoRawTo_ofFinsupp_add x.toFinsupp y.toFinsupp
  map_smul' q x := rhoRawTo_ofFinsupp_smul q x.toFinsupp

/-- Coefficient of `rhoLinearEquiv x` at a two-letter word `w`. -/
@[simp, grind =] theorem coeff_rhoLinearEquiv (x : MzvShuffleAlgebra) (w : TwoLetterWord) :
    (rhoLinearEquiv x).1.toHoffman.coeff w =
      if hw : IsEndX1Word w then x.toFinsupp (twoLetterPosIndexEquiv.symm ⟨w, hw⟩) else 0 :=
  coeff_rhoRawTo x w

@[simp, grind =] theorem rhoLinearEquiv_mzvVec (s : List ℕ+) :
    (rhoLinearEquiv (mzvVec s) : TwoLetterShuffleAlg) =
      TwoLetterShuffleAlg.single (twoLetterWordOfIndex s) 1 :=
  TwoLetterShuffleAlg.ext (by
    change ((Finsupp.single s (1 : ℚ)).sum fun t c ↦
      MonoidAlgebra.single (twoLetterWordOfIndex t) c) = _
    rw [Finsupp.sum_single_index (by simp)]; rfl)

@[simp, grind =] theorem rhoLinearEquiv_mzvVec_nil : rhoLinearEquiv (mzvVec []) = 1 :=
  Subtype.ext (by rw [rhoLinearEquiv_mzvVec, twoLetterWordOfIndex_nil,
    TwoLetterShuffleAlg.single_one_one, Subalgebra.coe_one])

noncomputable instance instOneMzvShuffleAlgebra : One MzvShuffleAlgebra := ⟨mzvVec []⟩
noncomputable instance instMulMzvShuffleAlgebra : Mul MzvShuffleAlgebra :=
  ⟨fun x y ↦ rhoLinearEquiv.symm (rhoLinearEquiv x * rhoLinearEquiv y)⟩
theorem mzvShuffle_one_def : (1 : MzvShuffleAlgebra) = mzvVec [] := by rfl
theorem mzvShuffle_mul_def (x y : MzvShuffleAlgebra) :
    x * y = rhoLinearEquiv.symm (rhoLinearEquiv x * rhoLinearEquiv y) := by rfl
@[simp, grind =] theorem rhoLinearEquiv_one : rhoLinearEquiv 1 = 1 := rhoLinearEquiv_mzvVec_nil
@[simp, grind =] theorem rhoLinearEquiv_mul (x y : MzvShuffleAlgebra) :
    rhoLinearEquiv (x * y) = rhoLinearEquiv x * rhoLinearEquiv y :=
  rhoLinearEquiv.apply_symm_apply _

/-- Commutative ring structure on `MzvShuffleAlgebra` with the pulled-back shuffle product
$\overline{\sha}$. -/
noncomputable instance instCommRingMzvShuffleAlgebra : CommRing MzvShuffleAlgebra where
  __ := MzvShuffleAlgebra.instAddCommGroup; one := 1; mul := (· * ·)
  mul_assoc _ _ _ := rhoLinearEquiv.injective (by simp only [rhoLinearEquiv_mul, mul_assoc])
  one_mul _ := rhoLinearEquiv.injective (by simp only [rhoLinearEquiv_mul, rhoLinearEquiv_one,
    one_mul])
  mul_one _ := rhoLinearEquiv.injective (by simp only [rhoLinearEquiv_mul, rhoLinearEquiv_one,
    mul_one])
  left_distrib _ _ _ := rhoLinearEquiv.injective (by simp only [rhoLinearEquiv_mul, map_add,
    mul_add])
  right_distrib _ _ _ := rhoLinearEquiv.injective (by simp only [rhoLinearEquiv_mul, map_add,
    add_mul])
  zero_mul _ := rhoLinearEquiv.injective (by simp only [rhoLinearEquiv_mul, map_zero, zero_mul])
  mul_zero _ := rhoLinearEquiv.injective (by simp only [rhoLinearEquiv_mul, map_zero, mul_zero])
  mul_comm _ _ := rhoLinearEquiv.injective (by simp only [rhoLinearEquiv_mul, mul_comm])

/-- The $\mathbb{Q}$-algebra structure on `MzvShuffleAlgebra`. -/
noncomputable instance instAlgebraMzvShuffleAlgebra : Algebra ℚ MzvShuffleAlgebra where
  toSMul := MzvShuffleAlgebra.instSMul
  algebraMap :=
    { toFun := fun q ↦ q • (1 : MzvShuffleAlgebra)
      map_one' := one_smul ℚ _
      map_mul' := fun a b ↦ rhoLinearEquiv.injective (by
        change rhoLinearEquiv ((a * b) • 1) = rhoLinearEquiv ((a • 1) * (b • 1))
        rw [rhoLinearEquiv_mul, map_smul, map_smul, map_smul, rhoLinearEquiv_one,
          smul_mul_smul_comm, mul_one])
      map_zero' := zero_smul ℚ _
      map_add' := fun a b ↦ add_smul a b _ }
  commutes' _ _ := mul_comm _ _
  smul_def' q x := rhoLinearEquiv.injective (by
    change rhoLinearEquiv (q • x) = rhoLinearEquiv ((q • (1 : MzvShuffleAlgebra)) * x)
    rw [rhoLinearEquiv_mul, map_smul, map_smul, rhoLinearEquiv_one, smul_mul_assoc, one_mul])

/-- The algebra isomorphism $\rho : (\mathcal{H}_{\mathbb{Z}_{\ge 1}}, \overline{\sha})
\xrightarrow{\sim} (\mathbb{Q}\mathbf{1} \oplus \mathbb{Q}\langle x_0, x_1\rangle x_1, \sha)$
(Eq. `eq:rho2`). -/
noncomputable def rhoAlgEquiv : MzvShuffleAlgebra ≃ₐ[ℚ] TwoLetterShuffleSubalg :=
  AlgEquiv.ofLinearEquiv rhoLinearEquiv rhoLinearEquiv_one rhoLinearEquiv_mul
@[simp, grind =] theorem rhoAlgEquiv_toLinearEquiv :
    rhoAlgEquiv.toLinearEquiv = rhoLinearEquiv := by rfl
@[simp, grind =] theorem rhoAlgEquiv_apply (x : MzvShuffleAlgebra) :
    rhoAlgEquiv x = rhoLinearEquiv x := by rfl
@[grind =] theorem rhoAlgEquiv_mzvVec (s : List ℕ+) :
    (rhoAlgEquiv (mzvVec s) : TwoLetterShuffleAlg) =
      TwoLetterShuffleAlg.single (twoLetterWordOfIndex s) 1 := rhoLinearEquiv_mzvVec s

/-! #### Explicit shuffle products and depth-1 Euler decomposition formula -/

private noncomputable def depthOneWordElem (a : ℕ) : HoffmanAlgebra :=
  MonoidAlgebra.single (FreeMonoid.of .x ^ a * FreeMonoid.of .y) 1
private noncomputable def depthTwoWordElem (a b : ℕ) : HoffmanAlgebra :=
  MonoidAlgebra.single (FreeMonoid.of .x ^ a * FreeMonoid.of .y *
    (FreeMonoid.of .x ^ b * FreeMonoid.of .y)) 1

private lemma hoffmanX_mul_depthTwoWordElem (a b : ℕ) :
    hoffmanX * depthTwoWordElem a b = depthTwoWordElem (a + 1) b := by
  simp only [hoffmanX_def, depthTwoWordElem, MonoidAlgebra.single_mul_single, one_mul,
    pow_succ', mul_assoc]
private lemma hoffmanY_mul_depthOneWordElem (b : ℕ) :
    hoffmanY * depthOneWordElem b = depthTwoWordElem 0 b := by
  simp only [hoffmanY_def, depthOneWordElem, depthTwoWordElem, MonoidAlgebra.single_mul_single,
    one_mul, pow_zero]

private lemma hoffmanShuffle_depthOne_zero_left (b : ℕ) :
    hoffmanShuffle (depthOneWordElem 0) (depthOneWordElem b) =
      (∑ i ∈ Finset.range (b + 1), depthTwoWordElem i (b - i)) + depthTwoWordElem b 0 := by
  have h0 : depthOneWordElem 0 = MonoidAlgebra.single (FreeMonoid.of .y * 1) 1 := by
    simp [depthOneWordElem]
  have hone : MonoidAlgebra.single (1 : HoffmanWord) (1 : ℚ) = 1 := MonoidAlgebra.one_def.symm
  induction b with
  | zero =>
    rw [h0, hoffmanShuffle_of_mul_single, hone, hoffmanShuffle_one_left, hoffmanShuffle_one_right,
      ← h0, ← hoffmanY_def, hoffmanY_mul_depthOneWordElem]; simp
  | succ b ihb =>
    have hb1 : depthOneWordElem (b + 1) = MonoidAlgebra.single
        (FreeMonoid.of .x * (FreeMonoid.of .x ^ b * FreeMonoid.of .y)) 1 := by
      rw [depthOneWordElem, pow_succ', mul_assoc]
    rw [h0, hb1, hoffmanShuffle_of_mul_single, hone, hoffmanShuffle_one_left, ← h0, ← hb1,
      ← hoffmanY_def, ← hoffmanX_def, hoffmanY_mul_depthOneWordElem]
    change depthTwoWordElem 0 (b + 1) +
        hoffmanX * hoffmanShuffle (depthOneWordElem 0) (depthOneWordElem b) = _
    rw [ihb, mul_add, Finset.mul_sum]; simp only [hoffmanX_mul_depthTwoWordElem]
    rw [Finset.sum_range_succ' _ (b + 1)]; simp only [Nat.sub_zero, Nat.add_sub_add_right]; abel

private lemma sum_choose_pascal (a b : ℕ) :
    (∑ k ∈ Finset.range (b + 1),
        (((a + (k + 1)).choose (k + 1) : ℕ) : ℚ) • depthTwoWordElem (a + (k + 1) + 1) (b - k)) +
      (∑ k ∈ Finset.range (b + 1),
        (((a + 1 + k).choose k : ℕ) : ℚ) • depthTwoWordElem (a + 1 + k + 1) (b - k)) =
      ∑ k ∈ Finset.range (b + 1),
        (((a + 1 + (k + 1)).choose (k + 1) : ℕ) : ℚ) •
          depthTwoWordElem (a + 1 + (k + 1)) (b - k) := by
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show a + (k + 1) + 1 = a + 1 + (k + 1) by omega,
    show a + 1 + k + 1 = a + 1 + (k + 1) by omega, ← add_smul,
    show a + (k + 1) = a + 1 + k by omega, add_comm (((a + 1 + k).choose (k + 1) : ℕ) : ℚ),
    ← Nat.cast_add, ← Nat.choose_succ_succ (a + 1 + k) k]; rfl

private lemma hoffmanShuffle_depthOneWordElem (a b : ℕ) :
    hoffmanShuffle (depthOneWordElem a) (depthOneWordElem b) =
      (∑ i ∈ Finset.range (b + 1),
          (((a + i).choose i : ℕ) : ℚ) • depthTwoWordElem (a + i) (b - i)) +
        (∑ j ∈ Finset.range (a + 1),
          (((b + j).choose j : ℕ) : ℚ) • depthTwoWordElem (b + j) (a - j)) := by
  induction a generalizing b with
  | zero => rw [hoffmanShuffle_depthOne_zero_left]; simp [zero_add]
  | succ a iha =>
    induction b with
    | zero => rw [hoffmanShuffle_comm, hoffmanShuffle_depthOne_zero_left]; simp [zero_add, add_comm]
    | succ b ihb =>
      have ha1 : depthOneWordElem (a + 1) = MonoidAlgebra.single
          (FreeMonoid.of .x * (FreeMonoid.of .x ^ a * FreeMonoid.of .y)) 1 := by
        rw [depthOneWordElem, pow_succ', mul_assoc]
      have hb1 : depthOneWordElem (b + 1) = MonoidAlgebra.single
          (FreeMonoid.of .x * (FreeMonoid.of .x ^ b * FreeMonoid.of .y)) 1 := by
        rw [depthOneWordElem, pow_succ', mul_assoc]
      rw [ha1, hb1, hoffmanShuffle_of_mul_single, ← ha1, ← hb1, ← hoffmanX_def]
      change hoffmanX * hoffmanShuffle (depthOneWordElem a) (depthOneWordElem (b + 1)) +
          hoffmanX * hoffmanShuffle (depthOneWordElem (a + 1)) (depthOneWordElem b) = _
      rw [iha (b + 1), ihb, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        Finset.mul_sum]; simp only [Algebra.mul_smul_comm, hoffmanX_mul_depthTwoWordElem]
      rw [Finset.sum_range_succ' _ (b + 1), Finset.sum_range_succ' _ (a + 1),
        Finset.sum_range_succ' _ (b + 1), Finset.sum_range_succ' _ (a + 1)]
      simp only [add_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_smul,
        Nat.add_sub_add_right]
      have hsum2 := (add_comm _ _).trans (sum_choose_pascal b a)
      rw [← sum_choose_pascal a b, ← hsum2]; abel

/-- **Section 1.3 Euler decomposition formula (`Shuffle_Hopf_AlgebraMZV.tex` lines 532–534,
repaired upper bounds)**: for any $s, t \in \mathbb{N}_+$,
$$[s] \overline{\sha} [t] = \sum_{i=0}^{t-1} \binom{s + i - 1}{i} [s + i, t - i]
  + \sum_{j=0}^{s-1} \binom{t + j - 1}{j} [t + j, s - j].$$ -/
theorem mzvVec_singleton_mul_singleton (s t : ℕ+) :
    mzvVec [s] * mzvVec [t] =
      (∑ i : Fin t.val,
          (((s.val + i.val - 1).choose i.val : ℕ) : ℚ) •
            mzvVec [Nat.toPNat (s.val + i.val) (Nat.add_pos_left s.pos _),
              Nat.toPNat (t.val - i.val) (Nat.sub_pos_of_lt i.isLt)]) +
        (∑ j : Fin s.val,
          (((t.val + j.val - 1).choose j.val : ℕ) : ℚ) •
            mzvVec [Nat.toPNat (t.val + j.val) (Nat.add_pos_left t.pos _),
              Nat.toPNat (s.val - j.val) (Nat.sub_pos_of_lt j.isLt)]) := by
  let toH : MzvShuffleAlgebra →ₗ[ℚ] HoffmanAlgebra :=
    TwoLetterShuffleAlg.toHoffmanLinearEquiv.toLinearMap.comp
      (TwoLetterShuffleSubalg.toSubmodule.subtype.comp rhoLinearEquiv.toLinearMap)
  have htoH : Function.Injective toH := fun _ _ h ↦
    rhoLinearEquiv.injective (Subtype.val_injective
      (TwoLetterShuffleAlg.toHoffmanLinearEquiv.injective h))
  apply htoH
  have hmul : toH (mzvVec [s] * mzvVec [t]) =
      hoffmanShuffle (depthOneWordElem (s.val - 1)) (depthOneWordElem (t.val - 1)) := by
    change (rhoAlgEquiv (mzvVec [s] * mzvVec [t])).1.toHoffman = _
    rw [map_mul, Subalgebra.coe_mul, TwoLetterShuffleAlg.toHoffman_mul, rhoAlgEquiv_mzvVec,
      rhoAlgEquiv_mzvVec, TwoLetterShuffleAlg.toHoffman_single,
      TwoLetterShuffleAlg.toHoffman_single, twoLetterWordOfIndex_cons, twoLetterWordOfIndex_cons,
      twoLetterWordOfIndex_nil, mul_one, mul_one]; rfl
  have h2 : ∀ u v : ℕ+, toH (mzvVec [u, v]) = depthTwoWordElem (u.val - 1) (v.val - 1) := by
    intro u v; change (rhoAlgEquiv (mzvVec [u, v])).1.toHoffman = _
    rw [rhoAlgEquiv_mzvVec, TwoLetterShuffleAlg.toHoffman_single, twoLetterWordOfIndex_cons,
      twoLetterWordOfIndex_cons, twoLetterWordOfIndex_nil, mul_one]; rfl
  rw [hmul, hoffmanShuffle_depthOneWordElem, map_add, map_sum, map_sum]
  simp only [map_smul, h2]; congr 1
  · obtain ⟨b, hb⟩ : ∃ b, t.val = b + 1 := ⟨t.val - 1, (Nat.sub_add_cancel t.pos).symm⟩
    change ∑ i ∈ Finset.range (t.val - 1 + 1), _ =
      ∑ i : Fin t.val, (((s.val + i.val - 1).choose i.val : ℕ) : ℚ) •
        depthTwoWordElem (s.val + i.val - 1) (t.val - i.val - 1)
    rw [show t.val - 1 = b by omega, Fin.sum_univ_eq_sum_range
      (fun i ↦ (((s.val + i - 1).choose i : ℕ) : ℚ) •
        depthTwoWordElem (s.val + i - 1) (t.val - i - 1)) t.val, hb]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    rw [show s.val - 1 + i = s.val + i - 1 by have := s.pos; omega,
      show b - i = b + 1 - i - 1 by omega]
  · obtain ⟨a, ha⟩ : ∃ a, s.val = a + 1 := ⟨s.val - 1, (Nat.sub_add_cancel s.pos).symm⟩
    change ∑ j ∈ Finset.range (s.val - 1 + 1), _ =
      ∑ j : Fin s.val, (((t.val + j.val - 1).choose j.val : ℕ) : ℚ) •
        depthTwoWordElem (t.val + j.val - 1) (s.val - j.val - 1)
    rw [show s.val - 1 = a by omega, Fin.sum_univ_eq_sum_range
      (fun j ↦ (((t.val + j - 1).choose j : ℕ) : ℚ) •
        depthTwoWordElem (t.val + j - 1) (s.val - j - 1)) s.val, ha]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [Finset.mem_range] at hj
    rw [show t.val - 1 + j = t.val + j - 1 by have := t.pos; omega,
      show a - j = a + 1 - j - 1 by omega]

/-- Explicit shuffle product $[1] \overline{\sha} [1] = 2[1, 1]$. -/
theorem mzvVec_one_mul_one : mzvVec [1] * mzvVec [1] = (2 : ℚ) • mzvVec [1, 1] := by
  rw [mzvVec_singleton_mul_singleton]; change (∑ i : Fin 1, _) + (∑ j : Fin 1, _) = _
  rw [Fin.sum_univ_one]
  have h1 : (((1 + 0 - 1).choose 0 : ℕ) : ℚ) = 1 := by norm_num
  change (((1 + 0 - 1).choose 0 : ℕ) : ℚ) • mzvVec [1, 1] +
    (((1 + 0 - 1).choose 0 : ℕ) : ℚ) • mzvVec [1, 1] = _
  rw [h1, one_smul, two_smul]

/-- Explicit shuffle product $[2] \overline{\sha} [1] = 2[2, 1] + [1, 2]$. -/
theorem mzvVec_two_mul_one :
    mzvVec [2] * mzvVec [1] = (2 : ℚ) • mzvVec [2, 1] + mzvVec [1, 2] := by
  rw [mzvVec_singleton_mul_singleton]; change (∑ i : Fin 1, _) + (∑ j : Fin 2, _) = _
  rw [Fin.sum_univ_one, Fin.sum_univ_two]
  have h1 : (((2 + 0 - 1).choose 0 : ℕ) : ℚ) = 1 := by norm_num
  have h2 : (((1 + 0 - 1).choose 0 : ℕ) : ℚ) = 1 := by norm_num
  have h3 : (((1 + 1 - 1).choose 1 : ℕ) : ℚ) = 1 := by norm_num
  change (((2 + 0 - 1).choose 0 : ℕ) : ℚ) • mzvVec [2, 1] +
    ((((1 + 0 - 1).choose 0 : ℕ) : ℚ) • mzvVec [1, 2] +
      (((1 + 1 - 1).choose 1 : ℕ) : ℚ) • mzvVec [2, 1]) = _
  rw [h1, h2, h3]; simp only [one_smul, two_smul]; abel

/-- **Erratum witness (`Shuffle_Hopf_AlgebraMZV.tex` lines 532–534)**:
at $s = 2, t = 1$, the literal upper bound $i \le s - 1 = 1$ includes $i = 1$, where
$t - i = 0 \notin \mathbb{Z}_{\ge 1}$. -/
theorem euler_decomp_literal_bound_nonpos_witness :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ ((2 : ℕ+).val : ℤ) - 1 ∧ ((1 : ℕ+).val : ℤ) - i ≤ 0 :=
  ⟨1, by decide, by decide, by decide⟩

/-- **Erratum counterexample (`Shuffle_Hopf_AlgebraMZV.tex` lines 532–534)**:
in `MzvShuffleAlgebra`, evaluating the displayed sum with literal upper bounds $s - 1$ and $t - 1$
at $s = 2, t = 1$ (omitting non-positive second components outside `ℕ+`) yields
$[2, 1] + [1, 2] \ne 2[2, 1] + [1, 2] = [2] \overline{\sha} [1]$. -/
theorem euler_decomp_swapped_bounds_ne_two_one :
    (∑ i ∈ Finset.range (2 : ℕ), if h : 0 < (1 : ℕ) - i then
        (((2 + i - 1).choose i : ℕ) : ℚ) •
          mzvVec [Nat.toPNat (2 + i) (by omega), Nat.toPNat (1 - i) h]
      else 0) +
      (∑ j ∈ Finset.range (1 : ℕ), if h : 0 < (2 : ℕ) - j then
        (((1 + j - 1).choose j : ℕ) : ℚ) •
          mzvVec [Nat.toPNat (1 + j) (by omega), Nat.toPNat (2 - j) h]
      else 0) ≠ mzvVec [2] * mzvVec [1] := by
  intro heq; have hcoeff := congrArg (fun x : MzvShuffleAlgebra ↦ x.toFinsupp [2, 1]) heq
  rw [mzvVec_two_mul_one, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_one] at hcoeff
  simp only [Nat.sub_zero, Nat.sub_self, lt_self_iff_false, dite_false, add_zero, zero_lt_one,
    Nat.zero_lt_two, dite_true, Nat.choose_zero_right, Nat.cast_one, one_smul,
    MzvShuffleAlgebra.toFinsupp_add, MzvShuffleAlgebra.toFinsupp_smul, toFinsupp_mzvVec,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hcoeff
  have h21 : ([Nat.toPNat 2 (by omega), Nat.toPNat 1 zero_lt_one] : List ℕ+) = [2, 1] := rfl
  have h12 : ([Nat.toPNat 1 (by omega), Nat.toPNat 2 Nat.zero_lt_two] : List ℕ+) = [1, 2] := rfl
  rw [h21, h12, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)] at hcoeff
  norm_num at hcoeff

/-! ### Part 3: Weight Grading on `MzvShuffleAlgebra` -/

/-- Homogeneous weight-$m$ submodule of `MzvShuffleAlgebra`, spanned by `mzvVec s` of weight $m$. -/
noncomputable def mzvWeightSubmodule (m : ℕ) : Submodule ℚ MzvShuffleAlgebra :=
  Submodule.span ℚ {x | ∃ s : List ℕ+, indexWeight s = m ∧ x = mzvVec s}
theorem mzvWeightSubmodule_def (m : ℕ) :
    mzvWeightSubmodule m =
      Submodule.span ℚ {x | ∃ s : List ℕ+, indexWeight s = m ∧ x = mzvVec s} := by rfl
theorem mzvVec_mem_mzvWeightSubmodule (s : List ℕ+) :
    mzvVec s ∈ mzvWeightSubmodule (indexWeight s) := Submodule.subset_span ⟨s, rfl, rfl⟩

private lemma listShuffle_length {u v w : List HoffmanLetter} (hw : w ∈ listShuffle u v) :
    w.length = u.length + v.length := by
  induction u generalizing v w with
  | nil => rw [listShuffle_nil_left, List.mem_singleton] at hw; simp [hw]
  | cons a u ihu =>
    induction v generalizing w with
    | nil => rw [listShuffle_nil_right, List.mem_singleton] at hw; simp [hw]
    | cons b v ihv =>
      simp only [listShuffle_cons_cons, List.mem_append, List.mem_map] at hw
      rcases hw with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
      · have := ihu hz; simp at this ⊢; omega
      · have := ihv hz; simp at this ⊢; omega

/-- Shuffle multiplication adds weights on basis elements. -/
theorem mzvVec_mul_mem_mzvWeightSubmodule (s t : List ℕ+) :
    mzvVec s * mzvVec t ∈ mzvWeightSubmodule (indexWeight s + indexWeight t) := by
  have hmem_word : ∀ w ∈ wordShuffle (twoLetterWordOfIndex s) (twoLetterWordOfIndex t),
      IsEndX1Word w ∧ w.toList.length = indexWeight s + indexWeight t := fun w hw ↦
    ⟨by rw [isEndX1Word_iff_isHoffmanOneWord_wordRev]
        exact isHoffmanOneWord_of_mem_wordShuffle
          ((isEndX1Word_iff_isHoffmanOneWord_wordRev _).mp (isEndX1Word_twoLetterWordOfIndex s))
          ((isEndX1Word_iff_isHoffmanOneWord_wordRev _).mp (isEndX1Word_twoLetterWordOfIndex t))
          ((wordRev_wordShuffle _ _).subset (List.mem_map_of_mem hw)),
     by rcases List.mem_map.mp (wordShuffle_def _ _ ▸ hw) with ⟨l, hl, rfl⟩
        rw [FreeMonoid.toList_ofList, listShuffle_length hl, length_twoLetterWordOfIndex,
          length_twoLetterWordOfIndex]⟩
  have hlist_eq : ∀ L : List TwoLetterWord,
      (∀ w ∈ L, IsEndX1Word w ∧ w.toList.length = indexWeight s + indexWeight t) →
      ∃ hL : (L.map fun w ↦ TwoLetterShuffleAlg.single w 1).sum ∈ TwoLetterShuffleSubalg,
        rhoAlgEquiv.symm ⟨(L.map fun w ↦ TwoLetterShuffleAlg.single w 1).sum, hL⟩ ∈
          mzvWeightSubmodule (indexWeight s + indexWeight t) := by
    intro L hL; induction L with
    | nil => exact ⟨Subalgebra.zero_mem _, by
        change rhoAlgEquiv.symm 0 ∈ _; rw [map_zero]; exact Submodule.zero_mem _⟩
    | cons w ws ih =>
      have hw := hL w List.mem_cons_self
      obtain ⟨hws_mem, hws_wt⟩ := ih fun z hz ↦ hL z (List.mem_cons_of_mem w hz)
      have hw_mem := single_mem_twoLetterShuffleSubalg hw.1 1
      refine ⟨Subalgebra.add_mem _ hw_mem hws_mem, ?_⟩
      have hsplit : (⟨((w :: ws).map fun z ↦ TwoLetterShuffleAlg.single z 1).sum,
            Subalgebra.add_mem _ hw_mem hws_mem⟩ : TwoLetterShuffleSubalg) =
          ⟨TwoLetterShuffleAlg.single w 1, hw_mem⟩ +
            ⟨(ws.map fun z ↦ TwoLetterShuffleAlg.single z 1).sum, hws_mem⟩ := rfl
      rw [hsplit, map_add]; refine Submodule.add_mem _ ?_ hws_wt
      let r := twoLetterPosIndexEquiv.symm ⟨w, hw.1⟩
      have hr_word : twoLetterWordOfIndex r = w :=
        congrArg Subtype.val (twoLetterPosIndexEquiv.apply_symm_apply ⟨w, hw.1⟩)
      have hr_wt : indexWeight r = indexWeight s + indexWeight t := by
        rw [← length_twoLetterWordOfIndex, hr_word, hw.2]
      have hr_eq : rhoAlgEquiv.symm ⟨TwoLetterShuffleAlg.single w 1, hw_mem⟩ = mzvVec r :=
        rhoAlgEquiv.injective (Subtype.ext
          (by rw [AlgEquiv.apply_symm_apply, rhoAlgEquiv_mzvVec, hr_word]))
      rw [hr_eq, ← hr_wt]; exact mzvVec_mem_mzvWeightSubmodule r
  obtain ⟨hL, hwt⟩ := hlist_eq _ hmem_word
  have heq : mzvVec s * mzvVec t =
      rhoAlgEquiv.symm ⟨((wordShuffle (twoLetterWordOfIndex s) (twoLetterWordOfIndex t)).map
        fun w ↦ TwoLetterShuffleAlg.single w 1).sum, hL⟩ :=
    rhoAlgEquiv.injective (Subtype.ext (by
      rw [AlgEquiv.apply_symm_apply, map_mul, Subalgebra.coe_mul, rhoAlgEquiv_mzvVec,
        rhoAlgEquiv_mzvVec, TwoLetterShuffleAlg.single_mul_single, mul_one, one_smul]))
  rw [heq]; exact hwt

/-- The weight submodules form a multiplicative `ℕ`-graded monoid on `MzvShuffleAlgebra`. -/
noncomputable instance instGradedMonoidMzvWeightSubmodule :
    SetLike.GradedMonoid mzvWeightSubmodule where
  one_mem := mzvVec_mem_mzvWeightSubmodule []
  mul_mem i j x y hx hy := by
    rw [mzvWeightSubmodule_def] at hx hy
    refine Submodule.span_induction₂ (p := fun x y _ _ ↦
      x * y ∈ mzvWeightSubmodule (i + j)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
    · rintro _ _ ⟨s, rfl, rfl⟩ ⟨t, rfl, rfl⟩; exact mzvVec_mul_mem_mzvWeightSubmodule s t
    · intro _ _; rw [zero_mul]; exact Submodule.zero_mem _
    · intro _ _; rw [mul_zero]; exact Submodule.zero_mem _
    · intro _ _ _ _ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
    · intro _ _ _ _ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
    · intro q _ _ _ _ h1; rw [smul_mul_assoc]; exact Submodule.smul_mem _ q h1
    · intro q _ _ _ _ h1; rw [mul_smul_comm]; exact Submodule.smul_mem _ q h1

private noncomputable def decomposeMzvWeight :
    MzvShuffleAlgebra →ₗ[ℚ] ⨁ m : ℕ, mzvWeightSubmodule m :=
  mzvBasis.constr ℚ fun s ↦ DirectSum.lof ℚ ℕ (fun m ↦ mzvWeightSubmodule m) (indexWeight s)
    ⟨mzvVec s, mzvVec_mem_mzvWeightSubmodule s⟩

private lemma decomposeMzvWeight_mzvVec (s : List ℕ+) :
    decomposeMzvWeight (mzvVec s) = DirectSum.lof ℚ ℕ (fun m ↦ mzvWeightSubmodule m)
      (indexWeight s) ⟨mzvVec s, mzvVec_mem_mzvWeightSubmodule s⟩ := by
  conv_lhs => rw [← mzvBasis_apply s, decomposeMzvWeight, Module.Basis.constr_basis]

private lemma coe_decomposeMzvWeight :
    (DirectSum.coeLinearMap mzvWeightSubmodule).comp decomposeMzvWeight = LinearMap.id :=
  mzvBasis.ext fun s ↦ by
    rw [LinearMap.comp_apply, mzvBasis_apply, decomposeMzvWeight_mzvVec, DirectSum.lof_eq_of,
      DirectSum.coeLinearMap_of, LinearMap.id_apply]

private lemma decomposeMzvWeight_coe :
    decomposeMzvWeight.comp (DirectSum.coeLinearMap mzvWeightSubmodule) = LinearMap.id := by
  ext m ⟨x, hx⟩ : 2
  simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.lof_eq_of,
    DirectSum.coeLinearMap_of]
  rw [← DirectSum.lof_eq_of ℚ]; rw [mzvWeightSubmodule_def] at hx
  refine Submodule.span_induction (p := fun y hy ↦
      decomposeMzvWeight y = DirectSum.lof ℚ ℕ (fun i ↦ mzvWeightSubmodule i) m ⟨y, hy⟩)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨s, rfl, rfl⟩; exact decomposeMzvWeight_mzvVec s
  · rw [map_zero]; exact (map_zero _).symm
  · intro a b _ _ iha ihb; rw [map_add, iha, ihb, ← map_add]; rfl
  · intro q a _ iha; rw [map_smul, iha, ← map_smul]; rfl

/-- The weight submodules give an internal `ℕ`-direct sum decomposition of `MzvShuffleAlgebra`. -/
theorem mzvWeight_isInternal : DirectSum.IsInternal mzvWeightSubmodule :=
  Function.bijective_iff_has_inverse.mpr
    ⟨decomposeMzvWeight, DFunLike.congr_fun decomposeMzvWeight_coe,
      DFunLike.congr_fun coe_decomposeMzvWeight⟩

noncomputable instance instDecompositionMzvWeight : DirectSum.Decomposition mzvWeightSubmodule :=
  DirectSum.IsInternal.chooseDecomposition mzvWeightSubmodule mzvWeight_isInternal

/-- The `ℕ`-graded `ℚ`-algebra structure on `MzvShuffleAlgebra` by weight. -/
noncomputable instance mzvWeight_gradedAlgebra : GradedAlgebra mzvWeightSubmodule := {}

end Papers.arxiv_2401_01372
