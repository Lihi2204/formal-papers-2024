module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allan Berele, Peter Danchev, Bridget Eileen
   Tenner, "Two-Term Polynomial Identities", arXiv:2407.09666, https://arxiv.org/abs/2407.09666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09666.Defs
public import PaperLib.RingTheory.MvPolynomial.CohenSIdeal
public import PaperLib.RingTheory.NoncommutativeGeometry.Abelianization
public import Mathlib.Algebra.Algebra.NonUnitalSubalgebra

import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Data.Finset.Sort
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite Generation of $T_0$-Ideals of Eventually Commutative Algebras

Formalization of Section 5 ("Finite Generation") of Berele, Danchev, and Tenner, "Two-Term
Polynomial Identities" (`arXiv:2407.09666`, `main.tex` L603--673):
`abelianizeHom`, `isSIdeal_abelianizedIdeal` (`main.tex:608-617`), `cohen_sIdeal_fg` (`thm:Coh`,
`main.tex:622-623`), `commutatorDeg`, `commutatorGe`, `commutatorLe`,
`isEventuallyCommutativeDeg_iff_commutatorGe_le` (`main.tex:627, 640-641`), `lem:5.2`
(`freeSIdealClosure_commutatorDeg_inter_varsBelow`), `lem:5.3`
(`exists_finset_sub_deg_lt_of_commutatorDeg_subset`), `lem:5.4`
(`mem_nonUnitalTIdealSpan_deg_lt_inter_varsBelow`), and
`finite_generation_of_isEventuallyCommutative` (`main.tex:667-672`).

## Formalization notes

Lemmas `lem:5.2` and `lem:5.3` (`main.tex:633, 643`) require `2 ≤ n` (see
`README.md#formalization-notes` and `Errata.erratum_boundary_cases`).
-/

public section

namespace Papers.arxiv_2407_09666

/-! ### 0. Word multidegrees and algebra helpers -/

section WordHelpers

/-- Multidegree vector `wordDegree w : X →₀ ℕ` counting variable occurrences in
`w : FreeSemigroup X`. -/
noncomputable def wordDegree {X : Type*} (w : FreeSemigroup X) : X →₀ ℕ :=
  (FreeSemigroup.lift (fun x ↦ Multiplicative.ofAdd (Finsupp.single x 1)) w).toAdd

/-- Definitional formula for `wordDegree`. -/
theorem wordDegree_def {X : Type*} (w : FreeSemigroup X) :
    wordDegree w =
      (FreeSemigroup.lift (fun x ↦ Multiplicative.ofAdd (Finsupp.single x 1)) w).toAdd := by rfl

@[simp]
theorem wordDegree_of {X : Type*} (x : X) :
    wordDegree (FreeSemigroup.of x) = Finsupp.single x 1 := by simp [wordDegree_def]

@[simp]
theorem wordDegree_mul {X : Type*} (u v : FreeSemigroup X) :
    wordDegree (u * v) = wordDegree u + wordDegree v := by simp [wordDegree_def, map_mul]

/-- Every word `w : FreeSemigroup X` has nonzero multidegree `wordDegree w`. -/
theorem wordDegree_ne_zero {X : Type*} (w : FreeSemigroup X) : wordDegree w ≠ 0 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x | ih2 x _ _ _ => exact fun h ↦ by simpa using congrArg (fun f : X →₀ ℕ ↦ f x) h

private lemma length_pos {X : Type*} (w : FreeSemigroup X) : 0 < w.length := by
  simp [FreeSemigroup.length]

private lemma toList_map {X Y : Type*} (e : X → Y) (w : FreeSemigroup X) :
    (FreeSemigroup.map e w).toFreeMonoid.toList = w.toFreeMonoid.toList.map e := by
  induction w using FreeSemigroup.recOnMul with | ih1 _ => simp | ih2 _ _ _ ih => simp [ih]

private lemma length_toList {X : Type*} (w : FreeSemigroup X) :
    w.toFreeMonoid.toList.length = w.length := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp | ih2 _ _ _ ih => simp [ih, add_comm]

private lemma toList_injective {X : Type*} :
    Function.Injective (fun w : FreeSemigroup X ↦ w.toFreeMonoid.toList) := fun _ _ h ↦
  FreeSemigroup.toFreeMonoid_injective (FreeMonoid.ext h)

private lemma toList_ne_nil {X : Type*} (w : FreeSemigroup X) : w.toFreeMonoid.toList ≠ [] := by
  cases w; simp [FreeSemigroup.toFreeMonoid_mk_eq_cons]

private def listToWord {X : Type*} : (l : List X) → l ≠ [] → FreeSemigroup X
  | [], h => absurd rfl h
  | x :: xs, _ => ⟨x, xs⟩

private lemma toList_listToWord {X : Type*} (l : List X) (hl : l ≠ []) :
    (listToWord l hl).toFreeMonoid.toList = l := by
  cases l <;> [exact absurd rfl hl; simp [listToWord, FreeSemigroup.toFreeMonoid_mk_eq_cons]]

private lemma listToWord_toList {X : Type*} (w : FreeSemigroup X) :
    listToWord w.toFreeMonoid.toList (toList_ne_nil w) = w :=
  toList_injective (toList_listToWord _ _)

private lemma list_map_eq_self {X : Type*} {e : X → X} (l : List X) (h : ∀ x ∈ l, e x = x) :
    l.map e = l :=
  (List.map_congr_left (f := e) (g := id) h).trans (List.map_id l)

private lemma wordDegree_apply_eq_count {X : Type*} [DecidableEq X] (w : FreeSemigroup X)
    (x : X) : wordDegree w x = w.toFreeMonoid.toList.count x := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp [Finsupp.single_apply, List.count_singleton]
  | ih2 _ _ _ ih => simp [Finsupp.single_apply, ih, List.count_cons, Nat.add_comm]

private lemma wordDegree_ofFin {X : Type*} {n : ℕ} (hn : 0 < n) (v : Fin n → X) :
    wordDegree (FreeSemigroup.ofFin hn v) = ∑ k : Fin n, Finsupp.single (v k) 1 := by
  induction n with
  | zero => exact absurd hn (Nat.not_lt_zero 0)
  | succ m ih =>
    rcases m with _ | m
    · rw [FreeSemigroup.ofFin_one, wordDegree_of, Fin.sum_univ_one]
    · rw [FreeSemigroup.ofFin_succ (Nat.succ_pos m), wordDegree_mul, wordDegree_of,
        ih (Nat.succ_pos m)]
      conv_rhs => rw [Fin.sum_univ_succ]
      rfl

private lemma exists_wordDegree_eq {X : Type*} {d : X →₀ ℕ} (hd : d ≠ 0) :
    ∃ w : FreeSemigroup X, wordDegree w = d := by
  classical
  induction d using Finsupp.induction with
  | zero => exact absurd rfl hd
  | single_add a b f _ hb ih =>
    have hwa : wordDegree (FreeSemigroup.ofFin (Nat.pos_of_ne_zero hb) (fun _ ↦ a)) =
        Finsupp.single a b := by
      rw [wordDegree_ofFin, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finsupp.smul_single, smul_eq_mul, mul_one]
    rcases eq_or_ne f 0 with rfl | hf
    · exact ⟨_, by simpa using hwa⟩
    · obtain ⟨wf, hwf⟩ := ih hf; exact ⟨_ * wf, by rw [wordDegree_mul, hwa, hwf]⟩

private lemma eq_sum_single {F X : Type*} [CommRing F] (f : NonUnitalFreeAlgebra F X) :
    f = ∑ w ∈ f.coeff.support, MonoidAlgebra.single w (f.coeff w) :=
  (MonoidAlgebra.sum_coeff_single f).symm

private lemma single_eq_smul {F X : Type*} [CommRing F] (w : FreeSemigroup X) (r : F) :
    MonoidAlgebra.single w r = r • MonoidAlgebra.single w (1 : F) := by
  ext u; simp [MonoidAlgebra.coeff_single]

private lemma twoSidedIdeal_sum_mem {A ι : Type*} [NonUnitalNonAssocRing A]
    (I : TwoSidedIdeal A) (s : Finset ι) (f : ι → A) (hf : ∀ i ∈ s, f i ∈ I) :
    ∑ i ∈ s, f i ∈ I :=
  Finset.sum_induction f (· ∈ I) (fun _ _ ↦ I.add_mem) I.zero_mem hf

private noncomputable def wordFilter (F X : Type*) [CommRing F]
    (P : FreeSemigroup X → Prop) [DecidablePred P] :
    NonUnitalFreeAlgebra F X →ₗ[F] NonUnitalFreeAlgebra F X where
  toFun f := MonoidAlgebra.ofCoeff (f.coeff.filter P)
  map_add' _ _ := by ext w; simp [Finsupp.filter_apply]
  map_smul' _ _ := by ext w; simp [Finsupp.filter_apply]

private lemma coeff_wordFilter {F X : Type*} [CommRing F]
    (P : FreeSemigroup X → Prop) [DecidablePred P]
    (f : NonUnitalFreeAlgebra F X) (w : FreeSemigroup X) :
    (wordFilter F X P f).coeff w = if P w then f.coeff w else 0 := by
  simp [wordFilter, Finsupp.filter_apply]

end WordHelpers

/-! ### 1. Abelianization of `NonUnitalFreeAlgebra F ℕ` and $S$-ideals -/

section Abelianization

/-- The canonical abelianization homomorphism $\pi : F\langle \mathbb{N} \rangle_+ \to
F[\mathbb{N}]$ sending each generator `of i` to `MvPolynomial.X i`. -/
noncomputable def abelianizeHom (F : Type*) [CommRing F] :
    NonUnitalFreeAlgebra F ℕ →ₙₐ[F] MvPolynomial ℕ F :=
  NonUnitalFreeAlgebra.eval (fun i ↦ MvPolynomial.X i)

/-- Definitional formula for `abelianizeHom`. -/
theorem abelianizeHom_def (F : Type*) [CommRing F] :
    abelianizeHom F = NonUnitalFreeAlgebra.eval (fun i ↦ MvPolynomial.X i) := by rfl

@[simp]
theorem abelianizeHom_of (F : Type*) [CommRing F] (i : ℕ) :
    abelianizeHom F (NonUnitalFreeAlgebra.of i) = MvPolynomial.X i := by simp [abelianizeHom_def]

private lemma lift_mvPolynomial_X (F : Type*) [CommRing F] (w : FreeSemigroup ℕ) :
    FreeSemigroup.lift (MvPolynomial.X : ℕ → MvPolynomial ℕ F) w =
      MvPolynomial.monomial (wordDegree w) 1 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => simp [MvPolynomial.X]
  | ih2 _ _ _ ih => simp [ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial]

@[simp]
theorem abelianizeHom_single (F : Type*) [CommRing F] (w : FreeSemigroup ℕ) (r : F) :
    abelianizeHom F (MonoidAlgebra.single w r) = MvPolynomial.monomial (wordDegree w) r := by
  rw [abelianizeHom_def, NonUnitalFreeAlgebra.eval_single, lift_mvPolynomial_X,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- `abelianizeHom` commutes with variable renaming `e : ℕ → ℕ`. -/
theorem abelianizeHom_rename (F : Type*) [CommRing F] (e : ℕ → ℕ)
    (f : NonUnitalFreeAlgebra F ℕ) :
    abelianizeHom F (NonUnitalFreeAlgebra.rename e f) =
      MvPolynomial.rename e (abelianizeHom F f) := by
  let ren : MvPolynomial ℕ F →ₙₐ[F] MvPolynomial ℕ F :=
    { toFun := MvPolynomial.rename e, map_zero' := map_zero _, map_add' := map_add _,
      map_mul' := map_mul _, map_smul' := map_smul _ }
  exact DFunLike.congr_fun
    (NonUnitalFreeAlgebra.hom_ext fun i ↦ by simp [ren, MvPolynomial.rename_X] :
      (abelianizeHom F).comp (NonUnitalFreeAlgebra.rename e) = ren.comp (abelianizeHom F)) f

/-- Every element in the image of `abelianizeHom F` has zero constant coefficient. -/
@[simp]
theorem constantCoeff_abelianizeHom (F : Type*) [CommRing F] (f : NonUnitalFreeAlgebra F ℕ) :
    MvPolynomial.constantCoeff (abelianizeHom F f) = 0 := by
  rw [eq_sum_single f, map_sum]
  simp only [abelianizeHom_single, map_sum, MvPolynomial.constantCoeff_monomial]
  exact Finset.sum_eq_zero fun w _ ↦ by simp [wordDegree_ne_zero w]

/-- Every polynomial in `MvPolynomial ℕ F` with zero constant term lifts to
`NonUnitalFreeAlgebra F ℕ` under `abelianizeHom F`. -/
theorem abelianizeHom_surjective_of_constantCoeff_eq_zero (F : Type*) [CommRing F]
    {p : MvPolynomial ℕ F} (hp : MvPolynomial.constantCoeff p = 0) :
    ∃ f : NonUnitalFreeAlgebra F ℕ, abelianizeHom F f = p := by
  classical
  have hmem : ∀ d ∈ p.support, d ≠ 0 := by
    rintro d hd rfl
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hd; exact hd hp
  choose w hw using fun d : p.support ↦ exists_wordDegree_eq (hmem d.1 d.2)
  refine ⟨∑ d ∈ p.support.attach, MonoidAlgebra.single (w d) (p.coeff d.1), ?_⟩
  rw [map_sum]; simp only [abelianizeHom_single]
  conv_lhs => arg 2; ext d; rw [hw d]
  rw [Finset.sum_attach p.support (fun d ↦ MvPolynomial.monomial d (p.coeff d))]
  exact MvPolynomial.support_sum_monomial_coeff p

/-- The range of `abelianizeHom F` consists of polynomials with zero constant coefficient. -/
theorem range_abelianizeHom (F : Type*) [CommRing F] :
    Set.range (abelianizeHom F) = {p : MvPolynomial ℕ F | MvPolynomial.constantCoeff p = 0} :=
  Set.ext fun _ ↦ ⟨fun ⟨f, hf⟩ ↦ hf ▸ constantCoeff_abelianizeHom F f,
    fun hp ↦ abelianizeHom_surjective_of_constantCoeff_eq_zero F hp⟩

/-- Over any `CommRing F`, `TwoSidedIdeal.commutator A` is closed under `F`-scalar
multiplication. -/
theorem commutator_smul_mem {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (c : F) {x : A}
    (hx : x ∈ TwoSidedIdeal.commutator A) : c • x ∈ TwoSidedIdeal.commutator A := by
  let C := TwoSidedIdeal.commutator A
  induction hx using TwoSidedIdeal.span_induction with
  | mem _ hy =>
    rcases hy with ⟨⟨a, b⟩, rfl⟩; rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact TwoSidedIdeal.mul_sub_mul_mem_commutator (c • a) b
  | zero => simp
  | add _ _ _ _ ix iy => rw [smul_add]; exact C.add_mem ix iy
  | neg _ _ ix => rw [smul_neg]; exact C.neg_mem ix
  | left_absorb a _ _ ix => rw [← mul_smul_comm]; exact C.mul_mem_left a _ ix
  | right_absorb b _ _ ix => rw [← smul_mul_assoc]; exact C.mul_mem_right _ b ix

private noncomputable def elemComm (F : Type*) [CommRing F]
    (u : List ℕ) (i j : ℕ) (v : List ℕ) : NonUnitalFreeAlgebra F ℕ :=
  MonoidAlgebra.single (listToWord (u ++ i :: j :: v) (by simp)) 1 -
    MonoidAlgebra.single (listToWord (u ++ j :: i :: v) (by simp)) 1

private lemma elemComm_nil (F : Type*) [CommRing F] (i j : ℕ) :
    elemComm F [] i j [] = NonUnitalFreeAlgebra.of i * NonUnitalFreeAlgebra.of j -
      NonUnitalFreeAlgebra.of j * NonUnitalFreeAlgebra.of i := by
  simp only [elemComm, NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul]
  rfl

private lemma single_listToWord_mul {F : Type*} [CommRing F] {l₁ l₂ : List ℕ}
    (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    MonoidAlgebra.single (listToWord l₁ h₁) (1 : F) *
      MonoidAlgebra.single (listToWord l₂ h₂) 1 =
      MonoidAlgebra.single (listToWord (l₁ ++ l₂) (by simp [h₁])) 1 := by
  rw [MonoidAlgebra.single_mul_single, one_mul]
  congr 1; exact toList_injective (by simp [toList_listToWord])

private lemma single_mul_elemComm {F : Type*} [CommRing F] (w : FreeSemigroup ℕ)
    (u : List ℕ) (i j : ℕ) (v : List ℕ) :
    MonoidAlgebra.single w (1 : F) * elemComm F u i j v =
      elemComm F (w.toFreeMonoid.toList ++ u) i j v := by
  conv_lhs => rw [← listToWord_toList w]
  rw [elemComm, elemComm, mul_sub, single_listToWord_mul, single_listToWord_mul]
  simp only [List.append_assoc]

private lemma elemComm_mul_single {F : Type*} [CommRing F] (u : List ℕ) (i j : ℕ) (v : List ℕ)
    (w : FreeSemigroup ℕ) :
    elemComm F u i j v * MonoidAlgebra.single w (1 : F) =
      elemComm F u i j (v ++ w.toFreeMonoid.toList) := by
  conv_lhs => rw [← listToWord_toList w]
  rw [elemComm, elemComm, sub_mul, single_listToWord_mul, single_listToWord_mul]
  simp only [List.append_assoc, List.cons_append]

private lemma elemComm_mem_twoSidedIdeal_of_sub {F : Type*} [CommRing F]
    (I : TwoSidedIdeal (NonUnitalFreeAlgebra F ℕ))
    (u₁ u₂ : List ℕ) (i j : ℕ) (v₁ v₂ : List ℕ) (h : elemComm F u₂ i j v₁ ∈ I) :
    elemComm F (u₁ ++ u₂) i j (v₁ ++ v₂) ∈ I := by
  have hL : elemComm F (u₁ ++ u₂) i j v₁ ∈ I := by
    rcases u₁ with _ | ⟨a, as⟩
    · exact h
    · simpa [single_mul_elemComm, FreeSemigroup.toFreeMonoid_mk_eq_cons] using
        I.mul_mem_left (MonoidAlgebra.single (⟨a, as⟩ : FreeSemigroup ℕ) 1) _ h
  rcases v₂ with _ | ⟨b, bs⟩
  · simpa using hL
  · simpa [elemComm_mul_single, FreeSemigroup.toFreeMonoid_mk_eq_cons] using
      I.mul_mem_right _ (MonoidAlgebra.single (⟨b, bs⟩ : FreeSemigroup ℕ) 1) hL

private lemma elemComm_mem_commutator (F : Type*) [CommRing F]
    (u : List ℕ) (i j : ℕ) (v : List ℕ) :
    elemComm F u i j v ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) := by
  simpa using elemComm_mem_twoSidedIdeal_of_sub (TwoSidedIdeal.commutator _) u [] i j [] v
    (elemComm_nil F i j ▸ TwoSidedIdeal.mul_sub_mul_mem_commutator _ _)

private noncomputable def elemCommSpan (F : Type*) [CommRing F] :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  Submodule.span F
    (Set.range fun t : List ℕ × ℕ × ℕ × List ℕ ↦ elemComm F t.1 t.2.1 t.2.2.1 t.2.2.2)

private lemma mul_elemCommSpan (F : Type*) [CommRing F] (g f : NonUnitalFreeAlgebra F ℕ)
    (hf : f ∈ elemCommSpan F) : g * f ∈ elemCommSpan F ∧ f * g ∈ elemCommSpan F := by
  induction g using MonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ hx hy =>
    exact ⟨by rw [add_mul]; exact Submodule.add_mem _ hx.1 hy.1,
      by rw [mul_add]; exact Submodule.add_mem _ hx.2 hy.2⟩
  | single w r =>
    rw [single_eq_smul, smul_mul_assoc, mul_smul_comm]
    refine ⟨Submodule.smul_mem _ _ ?_, Submodule.smul_mem _ _ ?_⟩ <;>
    · refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb ↦ by
          first | (rw [mul_add]; exact Submodule.add_mem _ ha hb)
                | (rw [add_mul]; exact Submodule.add_mem _ ha hb))
        (fun _ _ _ ha ↦ by
          first | (rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ha)
                | (rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ ha)) hf
      rintro _ ⟨⟨u, i, j, v⟩, rfl⟩; dsimp only
      first | (rw [single_mul_elemComm]
               exact Submodule.subset_span ⟨(w.toFreeMonoid.toList ++ u, i, j, v), rfl⟩)
            | (rw [elemComm_mul_single]
               exact Submodule.subset_span ⟨(u, i, j, v ++ w.toFreeMonoid.toList), rfl⟩)

private lemma list_perm_single_sub_mem_elemCommSpan (F : Type*) [CommRing F] :
    ∀ {l₁ l₂ : List ℕ}, l₁.Perm l₂ → ∀ (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []),
      MonoidAlgebra.single (listToWord l₁ h₁) (1 : F) -
        MonoidAlgebra.single (listToWord l₂ h₂) 1 ∈ elemCommSpan F := by
  intro l₁ l₂ hp; induction hp with
  | nil => intro h₁; exact absurd rfl h₁
  | @cons a l₁ l₂ hp ih =>
    intro h₁ h₂; cases l₁ with
    | nil => obtain rfl : l₂ = [] := hp.nil_eq.symm; simp
    | cons b bs =>
      have hl₂ : l₂ ≠ [] := fun h ↦ by have := hp.length_eq; simp [h] at this
      have hcons (l : List ℕ) (hl : l ≠ []) (hal : a :: l ≠ []) :
          MonoidAlgebra.single (listToWord (a :: l) hal) (1 : F) =
            NonUnitalFreeAlgebra.of a * MonoidAlgebra.single (listToWord l hl) 1 := by
        cases l with
        | nil => exact absurd rfl hl
        | cons _ _ =>
          rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul]; rfl
      rw [hcons (b :: bs) (List.cons_ne_nil _ _) h₁, hcons l₂ hl₂ h₂, ← mul_sub]
      exact (mul_elemCommSpan F _ _ (ih _ hl₂)).1
  | swap x y l => intro _ _; exact Submodule.subset_span ⟨([], y, x, l), rfl⟩
  | @trans l₁ l₂ l₃ hp₁₂ hp₂₃ ih₁₂ ih₂₃ =>
    intro h₁ h₃; have h₂ : l₂ ≠ [] := fun h ↦ by subst h; exact h₁ hp₁₂.symm.nil_eq.symm
    simpa [sub_add_sub_cancel] using Submodule.add_mem _ (ih₁₂ h₁ h₂) (ih₂₃ h₂ h₃)

private lemma commutator_eq_elemCommSpan (F : Type*) [CommRing F] :
    (TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) : Set (NonUnitalFreeAlgebra F ℕ)) =
      (elemCommSpan F : Set (NonUnitalFreeAlgebra F ℕ)) := by
  refine Set.Subset.antisymm ?_ ?_
  · let S := elemCommSpan F
    let J := TwoSidedIdeal.mk' S (Submodule.zero_mem _)
      (fun ha hb ↦ S.add_mem ha hb) (fun ha ↦ S.neg_mem ha)
      (fun {g _} hf ↦ (mul_elemCommSpan F g _ hf).1)
      (fun {_ g} hf ↦ (mul_elemCommSpan F g _ hf).2)
    have hle : TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) ≤ J := by
      rw [TwoSidedIdeal.commutator_le_iff]; intro x y; rw [TwoSidedIdeal.mem_mk']
      induction x using MonoidAlgebra.induction_linear with
      | zero => simp
      | add _ _ hx₁ hx₂ => rw [add_mul, mul_add, add_sub_add_comm]; exact S.add_mem hx₁ hx₂
      | single u r =>
        induction y using MonoidAlgebra.induction_linear with
        | zero => simp
        | add _ _ hy₁ hy₂ => rw [mul_add, add_mul, add_sub_add_comm]; exact S.add_mem hy₁ hy₂
        | single v s =>
          rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, mul_comm s r,
            single_eq_smul (u * v), single_eq_smul (v * u), ← smul_sub]
          refine Submodule.smul_mem _ _ ?_
          have hperm : (u * v).toFreeMonoid.toList.Perm (v * u).toFreeMonoid.toList := by
            simpa [map_mul, FreeMonoid.toList_mul] using List.perm_append_comm
              (l₁ := u.toFreeMonoid.toList) (l₂ := v.toFreeMonoid.toList)
          have hp := list_perm_single_sub_mem_elemCommSpan F hperm
            (toList_ne_nil (u * v)) (toList_ne_nil (v * u))
          rwa [listToWord_toList, listToWord_toList] at hp
    exact fun _ hf ↦ (TwoSidedIdeal.mem_mk' ..).mp (hle hf)
  · intro _ hf
    refine Submodule.span_induction ?_ (TwoSidedIdeal.zero_mem _)
      (fun _ _ _ _ ha hb ↦ (TwoSidedIdeal.commutator _).add_mem ha hb)
      (fun c _ _ ha ↦ commutator_smul_mem c ha) hf
    rintro _ ⟨⟨u, i, j, v⟩, rfl⟩; exact elemComm_mem_commutator F u i j v

private lemma mem_commutator_iff_mem_elemCommSpan {F : Type*} [CommRing F]
    {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) ↔ f ∈ elemCommSpan F := by
  rw [← SetLike.mem_coe, commutator_eq_elemCommSpan, SetLike.mem_coe]

private lemma single_sub_single_mem_commutator_of_wordDegree_eq (F : Type*) [CommRing F]
    {w₁ w₂ : FreeSemigroup ℕ} (hw : wordDegree w₁ = wordDegree w₂) (r : F) :
    MonoidAlgebra.single w₁ r - MonoidAlgebra.single w₂ r ∈
      TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) := by
  have hperm : w₁.toFreeMonoid.toList.Perm w₂.toFreeMonoid.toList := by
    rw [List.perm_iff_count]; intro x
    rw [← wordDegree_apply_eq_count, ← wordDegree_apply_eq_count, hw]
  have h1 := mem_commutator_iff_mem_elemCommSpan.mpr
    (list_perm_single_sub_mem_elemCommSpan F hperm (toList_ne_nil w₁) (toList_ne_nil w₂))
  rw [listToWord_toList, listToWord_toList] at h1
  rw [single_eq_smul w₁ r, single_eq_smul w₂ r, ← smul_sub]
  exact commutator_smul_mem r h1

/-- The kernel of `abelianizeHom F` equals
`TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ)`. -/
theorem twoSidedIdeal_ker_abelianizeHom (F : Type*) [CommRing F] :
    TwoSidedIdeal.ker (abelianizeHom F) =
      TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) := by
  classical
  refine le_antisymm ?_ (TwoSidedIdeal.commutator_le_ker_of_commRing (abelianizeHom F))
  intro f hf; rw [TwoSidedIdeal.mem_ker] at hf
  rw [eq_sum_single f, ← Finset.sum_fiberwise_of_maps_to
    (t := f.coeff.support.image wordDegree) (fun w hw ↦ Finset.mem_image_of_mem _ hw)
    (fun w ↦ MonoidAlgebra.single w (f.coeff w))]
  refine twoSidedIdeal_sum_mem _ _ _ fun d hd ↦ ?_
  obtain ⟨w₀, _, rfl⟩ := Finset.mem_image.mp hd
  have hcoeff : (∑ w ∈ f.coeff.support with wordDegree w = wordDegree w₀, f.coeff w) = 0 := by
    have h0 : (abelianizeHom F f).coeff (wordDegree w₀) = 0 := by rw [hf]; simp
    rw [← h0]; conv_rhs => rw [eq_sum_single f, map_sum]
    simp only [abelianizeHom_single, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      Finset.sum_filter]
  have hzero : (∑ w ∈ f.coeff.support with wordDegree w = wordDegree w₀,
      MonoidAlgebra.single w₀ (f.coeff w)) = 0 := by
    rw [Finset.sum_congr rfl fun w _ ↦ single_eq_smul w₀ (f.coeff w), ← Finset.sum_smul,
      hcoeff, zero_smul]
  rw [← sub_zero (∑ w ∈ f.coeff.support with wordDegree w = wordDegree w₀,
      MonoidAlgebra.single w (f.coeff w)), ← hzero, ← Finset.sum_sub_distrib]
  exact twoSidedIdeal_sum_mem _ _ _ fun w hw ↦
    single_sub_single_mem_commutator_of_wordDegree_eq F (Finset.mem_filter.mp hw).2 (f.coeff w)

/-- `f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ)` iff `abelianizeHom F f = 0`. -/
theorem mem_commutator_iff_abelianizeHom_eq_zero {F : Type*} [CommRing F]
    {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) ↔ abelianizeHom F f = 0 := by
  rw [← twoSidedIdeal_ker_abelianizeHom, TwoSidedIdeal.mem_ker]

private lemma exists_mem_nonUnitalTIdeal_mul_abelianizeHom {F : Type*} [CommRing F]
    {I : NonUnitalTIdeal F ℕ} {f : NonUnitalFreeAlgebra F ℕ} (hf : f ∈ I)
    (p : MvPolynomial ℕ F) :
    ∃ h ∈ I, abelianizeHom F h = p * abelianizeHom F f := by
  let c : F := MvPolynomial.constantCoeff p
  obtain ⟨g, hg⟩ := abelianizeHom_surjective_of_constantCoeff_eq_zero F
    (show MvPolynomial.constantCoeff (p - MvPolynomial.C c) = 0 by simp [c])
  refine ⟨c • f + g * f, I.add_mem (I.smul_mem c hf) (I.mul_mem_left g hf), ?_⟩
  rw [map_add, map_smul, map_mul, hg, MvPolynomial.smul_eq_C_mul, ← add_mul]; simp [c]

/-- The abelianized ideal $\pi(I) \lhd F[\mathbb{N}]$ associated to a `NonUnitalTIdeal F ℕ`. -/
noncomputable def abelianizedIdeal {F : Type*} [CommRing F] (I : NonUnitalTIdeal F ℕ) :
    Ideal (MvPolynomial ℕ F) where
  carrier := abelianizeHom F '' (I : Set (NonUnitalFreeAlgebra F ℕ))
  zero_mem' := ⟨0, I.zero_mem, map_zero _⟩
  add_mem' := by rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩; exact ⟨a + b, I.add_mem ha hb, map_add ..⟩
  smul_mem' p _ := by rintro ⟨f, hf, rfl⟩; exact exists_mem_nonUnitalTIdeal_mul_abelianizeHom hf p

@[simp]
theorem mem_abelianizedIdeal {F : Type*} [CommRing F] {I : NonUnitalTIdeal F ℕ}
    {p : MvPolynomial ℕ F} :
    p ∈ abelianizedIdeal I ↔ ∃ f ∈ I, abelianizeHom F f = p := by rfl

/-- For every `I : NonUnitalTIdeal F ℕ`, `abelianizedIdeal I` is an $S$-ideal. -/
theorem isSIdeal_abelianizedIdeal {F : Type*} [CommRing F] (I : NonUnitalTIdeal F ℕ) :
    MvPolynomial.IsSIdeal (abelianizedIdeal I) := by
  rw [MvPolynomial.isSIdeal_iff]; rintro σ _ ⟨f, hf, rfl⟩
  exact ⟨NonUnitalFreeAlgebra.rename σ f, I.rename_mem σ hf, abelianizeHom_rename F σ f⟩

end Abelianization

/-! ### 2. Cohen's $S$-ideal theorem (`thm:Coh`) -/

section CohenTheorem

/-- **Cohen's Theorem (`thm:Coh`)**: over any Noetherian commutative ring `F`, every $S$-ideal
of `MvPolynomial ℕ F` is generated as an $S$-ideal by a finite subset. -/
theorem cohen_sIdeal_fg {F : Type*} [CommRing F] [IsNoetherianRing F]
    (I : Ideal (MvPolynomial ℕ F)) (hI : MvPolynomial.IsSIdeal I) :
    ∃ s : Finset (MvPolynomial ℕ F), (s : Set (MvPolynomial ℕ F)) ⊆ I ∧
      MvPolynomial.sIdealClosure (s : Set (MvPolynomial ℕ F)) = I :=
  MvPolynomial.exists_finset_sIdealClosure_eq I hI

/-- **Cohen's Theorem (`thm:Coh`, Noetherian property)**: over any Noetherian commutative ring
`F`, every ascending chain of $S$-ideals in `MvPolynomial ℕ F` stabilizes. -/
theorem cohen_sIdeal_noetherian {F : Type*} [CommRing F] [IsNoetherianRing F]
    (I : ℕ →o Ideal (MvPolynomial ℕ F)) (hI : ∀ n, MvPolynomial.IsSIdeal (I n)) :
    ∃ N, ∀ n, N ≤ n → I n = I N :=
  MvPolynomial.sIdeal_noetherian I hI

/-- Lifting Cohen's basis theorem to `abelianizedIdeal I`: there is a finite `s ⊆ I` whose
abelianized images generate `abelianizedIdeal I` as an $S$-ideal. -/
theorem exists_finset_sIdealClosure_abelianizedIdeal {F : Type*} [CommRing F]
    [IsNoetherianRing F] (I : NonUnitalTIdeal F ℕ) :
    ∃ s : Finset (NonUnitalFreeAlgebra F ℕ), (s : Set (NonUnitalFreeAlgebra F ℕ)) ⊆ I ∧
      MvPolynomial.sIdealClosure (abelianizeHom F '' (s : Set (NonUnitalFreeAlgebra F ℕ))) =
        abelianizedIdeal I := by
  classical
  obtain ⟨s₀, hs₀_sub, hs₀_eq⟩ :=
    cohen_sIdeal_fg (abelianizedIdeal I) (isSIdeal_abelianizedIdeal I)
  choose liftF hliftF using fun p : s₀ ↦ mem_abelianizedIdeal.mp (hs₀_sub p.2)
  refine ⟨s₀.attach.image liftF, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx); exact (hliftF p).1
  · have himg : abelianizeHom F '' (s₀.attach.image liftF : Set (NonUnitalFreeAlgebra F ℕ)) =
        (s₀ : Set (MvPolynomial ℕ F)) := by
      ext q
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_image, Finset.mem_attach, true_and]
      exact ⟨by rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact (hliftF p).2 ▸ p.2,
        fun hq ↦ ⟨liftF ⟨q, hq⟩, ⟨⟨q, hq⟩, rfl⟩, (hliftF ⟨q, hq⟩).2⟩⟩
    rw [himg, hs₀_eq]

/-- Any element of `MvPolynomial.sIdealClosure (abelianizeHom F '' S)` lifts to
`nonUnitalTIdealSpan F S`. -/
theorem exists_mem_nonUnitalTIdealSpan_abelianizeHom_eq {F : Type*} [CommRing F]
    {S : Set (NonUnitalFreeAlgebra F ℕ)} {p : MvPolynomial ℕ F}
    (hp : p ∈ MvPolynomial.sIdealClosure (abelianizeHom F '' S)) :
    ∃ h ∈ nonUnitalTIdealSpan F S, abelianizeHom F h = p := by
  rw [MvPolynomial.sIdealClosure_def] at hp
  refine Submodule.span_induction
    (p := fun q _ ↦ ∃ h ∈ nonUnitalTIdealSpan F S, abelianizeHom F h = q)
    ?_ ⟨0, NonUnitalTIdeal.zero_mem _, map_zero _⟩ ?_ ?_ hp
  · intro q hq; rcases Set.mem_iUnion.mp hq with ⟨σ, _, ⟨f, hf, rfl⟩, rfl⟩
    exact ⟨NonUnitalFreeAlgebra.rename σ f,
      (nonUnitalTIdealSpan F S).rename_mem σ (subset_nonUnitalTIdealSpan hf),
      abelianizeHom_rename F σ f⟩
  · rintro _ _ _ _ ⟨h₁, hh₁, rfl⟩ ⟨h₂, hh₂, rfl⟩
    exact ⟨h₁ + h₂, NonUnitalTIdeal.add_mem hh₁ hh₂, map_add _ _ _⟩
  · rintro r _ _ ⟨h, hh, rfl⟩; exact exists_mem_nonUnitalTIdeal_mul_abelianizeHom hh r

end CohenTheorem

/-! ### 3. Degree grading, variable bounds, and commutator ideal structure -/

section GradingAndCommutator

/-- The `F`-submodule of homogeneous elements of degree `d` in `NonUnitalFreeAlgebra F X`. -/
def homogeneousSubmodule (F X : Type*) [CommRing F] (d : ℕ) :
    Submodule F (NonUnitalFreeAlgebra F X) where
  carrier := {f | ∀ w : FreeSemigroup X, w.length ≠ d → f.coeff w = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb w hw := by simp [ha w hw, hb w hw]
  smul_mem' _ _ ha w hw := by simp [ha w hw]

@[simp]
theorem mem_homogeneousSubmodule_iff {F X : Type*} [CommRing F] {d : ℕ}
    {f : NonUnitalFreeAlgebra F X} :
    f ∈ homogeneousSubmodule F X d ↔ ∀ w : FreeSemigroup X, w.length ≠ d → f.coeff w = 0 := by
  rfl

/-- Projection onto the homogeneous component of degree `d` in `NonUnitalFreeAlgebra F X`. -/
noncomputable def homogeneousPart (F X : Type*) [CommRing F] (d : ℕ) :
    NonUnitalFreeAlgebra F X →ₗ[F] NonUnitalFreeAlgebra F X :=
  wordFilter F X fun w ↦ w.length = d

/-- Definitional formula for `homogeneousPart`. -/
theorem homogeneousPart_def (F X : Type*) [CommRing F] (d : ℕ) (f : NonUnitalFreeAlgebra F X) :
    homogeneousPart F X d f = MonoidAlgebra.ofCoeff (f.coeff.filter fun w ↦ w.length = d) := by
  rfl

@[simp]
theorem coeff_homogeneousPart {F X : Type*} [CommRing F] (d : ℕ)
    (f : NonUnitalFreeAlgebra F X) (w : FreeSemigroup X) :
    (homogeneousPart F X d f).coeff w = if w.length = d then f.coeff w else 0 := by
  rw [homogeneousPart_def, MonoidAlgebra.coeff_ofCoeff, Finsupp.filter_apply]

@[simp]
theorem homogeneousPart_single {F X : Type*} [CommRing F] (d : ℕ)
    (w : FreeSemigroup X) (r : F) :
    homogeneousPart F X d (MonoidAlgebra.single w r) =
      if w.length = d then MonoidAlgebra.single w r else 0 := by
  ext u; rw [coeff_homogeneousPart]
  by_cases hwu : u = w
  · subst hwu; split_ifs with hw <;> simp
  · split_ifs <;> simp [MonoidAlgebra.coeff_single, hwu]

/-- `homogeneousPart F X d f` lies in `homogeneousSubmodule F X d`. -/
theorem homogeneousPart_mem_homogeneousSubmodule {F X : Type*} [CommRing F] (d : ℕ)
    (f : NonUnitalFreeAlgebra F X) :
    homogeneousPart F X d f ∈ homogeneousSubmodule F X d := fun _ hw ↦ by simp [hw]

/-- Any homogeneous element of degree `d` equals its `d`-th homogeneous part. -/
theorem homogeneousPart_eq_self_of_mem {F X : Type*} [CommRing F] {d : ℕ}
    {f : NonUnitalFreeAlgebra F X} (hf : f ∈ homogeneousSubmodule F X d) :
    homogeneousPart F X d f = f := by
  ext w; rw [coeff_homogeneousPart]; split_ifs with hw <;> [rfl; exact (hf w hw).symm]

private lemma homogeneousPart_eq_zero_of_disjoint {F X : Type*} [CommRing F] {d : ℕ}
    {f : NonUnitalFreeAlgebra F X} (h : ∀ w : FreeSemigroup X, w.length = d → f.coeff w = 0) :
    homogeneousPart F X d f = 0 := by
  ext w; rw [coeff_homogeneousPart]; split_ifs with hw <;> [exact h w hw; rfl]

/-- Any polynomial `f` with word lengths `≤ N` equals the sum of its homogeneous parts
`0, ..., N`. -/
theorem sum_homogeneousPart_eq_self {F X : Type*} [CommRing F]
    {f : NonUnitalFreeAlgebra F X} {N : ℕ} (hN : ∀ w ∈ f.coeff.support, w.length ≤ N) :
    (∑ d ∈ Finset.range (N + 1), homogeneousPart F X d f) = f := by
  ext w; rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [coeff_homogeneousPart, Finset.sum_ite_eq, Finset.mem_range]
  split_ifs with hw
  · rfl
  · by_contra hne
    exact hw (Nat.lt_succ_of_le (hN w (Finsupp.mem_support_iff.mpr (Ne.symm hne))))

/-- The `F`-submodule of `NonUnitalFreeAlgebra F X` consisting of polynomials of degree `< n`. -/
def degLtSubmodule (F X : Type*) [CommRing F] (n : ℕ) :
    Submodule F (NonUnitalFreeAlgebra F X) where
  carrier := {f | ∀ w : FreeSemigroup X, n ≤ w.length → f.coeff w = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb w hw := by simp [ha w hw, hb w hw]
  smul_mem' _ _ ha w hw := by simp [ha w hw]

@[simp]
theorem mem_degLtSubmodule_iff {F X : Type*} [CommRing F] {n : ℕ}
    {f : NonUnitalFreeAlgebra F X} :
    f ∈ degLtSubmodule F X n ↔ ∀ w : FreeSemigroup X, n ≤ w.length → f.coeff w = 0 := by rfl

/-- The subalgebra `F⟨x₀, ..., x_{n-1}⟩` of `NonUnitalFreeAlgebra F ℕ` on variables `< n`. -/
noncomputable def varsBelow (F : Type*) [CommRing F] (n : ℕ) :
    NonUnitalSubalgebra F (NonUnitalFreeAlgebra F ℕ) where
  carrier := {f | ∀ w : FreeSemigroup ℕ, f.coeff w ≠ 0 → ∀ x ∈ w.toFreeMonoid.toList, x < n}
  mul_mem' {a b} ha hb w hw x hx := by
    classical
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp
      (MonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr hw))
    simp only [map_mul, FreeMonoid.toList_mul, List.mem_append] at hx
    rcases hx with hxu | hxv
    · exact ha u (Finsupp.mem_support_iff.mp hu) x hxu
    · exact hb v (Finsupp.mem_support_iff.mp hv) x hxv
  zero_mem' _ hw := absurd rfl hw
  add_mem' {a b} ha hb w hw x hx := by
    rcases eq_or_ne (a.coeff w) 0 with h | h
    · exact hb w (by simpa [h] using hw) x hx
    · exact ha w h x hx
  smul_mem' _ _ ha w hw x hx := ha w (right_ne_zero_of_mul (by simpa using hw)) x hx

@[simp]
theorem mem_varsBelow_iff {F : Type*} [CommRing F] {n : ℕ} {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ varsBelow F n ↔
      ∀ w : FreeSemigroup ℕ, f.coeff w ≠ 0 → ∀ x ∈ w.toFreeMonoid.toList, x < n := by rfl

private lemma elemComm_mem_homogeneousSubmodule (F : Type*) [CommRing F]
    (u : List ℕ) (i j : ℕ) (v : List ℕ) :
    elemComm F u i j v ∈ homogeneousSubmodule F ℕ (u.length + 2 + v.length) := by
  have hlen (a b : ℕ) :
      (listToWord (u ++ a :: b :: v) (by simp)).length = u.length + 2 + v.length := by
    rw [← length_toList, toList_listToWord]; simp; omega
  intro w hw
  have hne (a b : ℕ) : listToWord (u ++ a :: b :: v) (by simp) ≠ w := fun h ↦ hw (h ▸ hlen a b)
  simp [elemComm, MonoidAlgebra.coeff_single, hne i j, hne j i]

/-- `TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ)` viewed as a `NonUnitalTIdeal F ℕ`. -/
noncomputable def commutatorTIdeal (F : Type*) [CommRing F] : NonUnitalTIdeal F ℕ where
  toTwoSidedIdeal := TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ)
  smul_mem' c _ hf := commutator_smul_mem c hf
  hom_mem' φ _ hf := TwoSidedIdeal.map_mem_commutator φ hf

@[simp]
theorem mem_commutatorTIdeal {F : Type*} [CommRing F] {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ commutatorTIdeal F ↔ f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) := by rfl

private lemma homogeneousPart_mem_elemCommDegSpan (F : Type*) [CommRing F] (d : ℕ)
    {f : NonUnitalFreeAlgebra F ℕ} (hf : f ∈ elemCommSpan F) :
    homogeneousPart F ℕ d f ∈ Submodule.span F
      {x | ∃ (u : List ℕ) (i j : ℕ) (v : List ℕ),
        u.length + 2 + v.length = d ∧ elemComm F u i j v = x} := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ _ ha) hf
  rintro _ ⟨⟨u, i, j, v⟩, rfl⟩
  by_cases hdeg : u.length + 2 + v.length = d
  · rw [homogeneousPart_eq_self_of_mem (hdeg ▸ elemComm_mem_homogeneousSubmodule F u i j v)]
    exact Submodule.subset_span ⟨u, i, j, v, hdeg, rfl⟩
  · rw [homogeneousPart_eq_zero_of_disjoint fun w hw ↦
      elemComm_mem_homogeneousSubmodule F u i j v w (hw ▸ Ne.symm hdeg)]
    exact Submodule.zero_mem _

/-- Every homogeneous component `homogeneousPart F ℕ d f` of a commutator-ideal element `f`
again belongs to `TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ)`. -/
theorem homogeneousPart_mem_commutator {F : Type*} [CommRing F] (d : ℕ)
    {f : NonUnitalFreeAlgebra F ℕ}
    (hf : f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ)) :
    homogeneousPart F ℕ d f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) := by
  rw [mem_commutator_iff_mem_elemCommSpan] at hf ⊢
  refine Submodule.span_mono ?_ (homogeneousPart_mem_elemCommDegSpan F d hf)
  rintro _ ⟨u, i, j, v, _, rfl⟩; exact ⟨(u, i, j, v), rfl⟩

private noncomputable def commutatorSubmodule (F : Type*) [CommRing F] :
    Submodule F (NonUnitalFreeAlgebra F ℕ) where
  carrier := TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ)
  zero_mem' := TwoSidedIdeal.zero_mem _
  add_mem' ha hb := (TwoSidedIdeal.commutator _).add_mem ha hb
  smul_mem' c _ ha := commutator_smul_mem c ha

/-- The `F`-submodule `C_n` of homogeneous elements of degree `n` in the commutator ideal. -/
noncomputable def commutatorDeg (F : Type*) [CommRing F] (n : ℕ) :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  commutatorSubmodule F ⊓ homogeneousSubmodule F ℕ n

@[simp]
theorem mem_commutatorDeg_iff {F : Type*} [CommRing F] {n : ℕ}
    {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ commutatorDeg F n ↔ f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) ∧
      ∀ w : FreeSemigroup ℕ, w.length ≠ n → f.coeff w = 0 := by rfl

/-- The `F`-submodule `C_{\le n}` of commutator-ideal elements of degree `≤ n`. -/
noncomputable def commutatorLe (F : Type*) [CommRing F] (n : ℕ) :
    Submodule F (NonUnitalFreeAlgebra F ℕ) :=
  commutatorSubmodule F ⊓ degLtSubmodule F ℕ (n + 1)

@[simp]
theorem mem_commutatorLe_iff {F : Type*} [CommRing F] {n : ℕ}
    {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ commutatorLe F n ↔ f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) ∧
      ∀ w : FreeSemigroup ℕ, n < w.length → f.coeff w = 0 := by
  simp only [commutatorLe, Submodule.mem_inf, mem_degLtSubmodule_iff, Nat.succ_le_iff]; rfl

private lemma coeff_eq_zero_of_length_lt_mul {F X : Type*} [CommRing F] {k m : ℕ}
    {a b : NonUnitalFreeAlgebra F X}
    (ha : ∀ u : FreeSemigroup X, u.length < k → a.coeff u = 0)
    (hb : ∀ v : FreeSemigroup X, v.length < m → b.coeff v = 0) :
    ∀ w : FreeSemigroup X, w.length < k + m → (a * b).coeff w = 0 := by
  classical
  intro w hw; by_contra hne
  obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_mul.mp
    (MonoidAlgebra.support_coeff_mul_subset a b (Finsupp.mem_support_iff.mpr hne))
  have hku : k ≤ u.length := not_lt.mp fun h ↦ (Finsupp.mem_support_iff.mp hu) (ha u h)
  have hmv : m ≤ v.length := not_lt.mp fun h ↦ (Finsupp.mem_support_iff.mp hv) (hb v h)
  rw [FreeSemigroup.length_mul] at hw; omega

private lemma coeff_single_hom_eq_zero_of_length_lt {F X : Type*} [CommRing F]
    (φ : NonUnitalFreeAlgebra F X →ₙₐ[F] NonUnitalFreeAlgebra F X) (w : FreeSemigroup X) :
    ∀ u : FreeSemigroup X, u.length < w.length → (φ (MonoidAlgebra.single w 1)).coeff u = 0 := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 _ => intro u hu; have := length_pos u; rw [FreeSemigroup.length_of] at hu; omega
  | ih2 x v _ ih =>
    intro u hu
    rw [show MonoidAlgebra.single (FreeSemigroup.of x * v) (1 : F) =
        NonUnitalFreeAlgebra.of x * MonoidAlgebra.single v 1 by
      rw [NonUnitalFreeAlgebra.of_def, MonoidAlgebra.single_mul_single, one_mul], map_mul]
    rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hu
    refine coeff_eq_zero_of_length_lt_mul (k := 1) (m := v.length) (fun z hz ↦ ?_) ih u hu
    have := length_pos z; omega

/-- The non-unital $T_0$-ideal `C_{\ge n}` of commutator-ideal elements all of whose monomials
have degree `≥ n`. -/
noncomputable def commutatorGe (F : Type*) [CommRing F] (n : ℕ) : NonUnitalTIdeal F ℕ where
  toTwoSidedIdeal := TwoSidedIdeal.mk'
    {f | f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) ∧
      ∀ w : FreeSemigroup ℕ, w.length < n → f.coeff w = 0}
    ⟨TwoSidedIdeal.zero_mem _, fun _ _ ↦ rfl⟩
    (fun ha hb ↦ ⟨(TwoSidedIdeal.commutator _).add_mem ha.1 hb.1,
      fun w hw ↦ by simp [ha.2 w hw, hb.2 w hw]⟩)
    (fun ha ↦ ⟨(TwoSidedIdeal.commutator _).neg_mem ha.1, fun w hw ↦ by simp [ha.2 w hw]⟩)
    (fun {g _} hf ↦ ⟨(TwoSidedIdeal.commutator _).mul_mem_left g _ hf.1, by
      simpa using coeff_eq_zero_of_length_lt_mul (k := 0) (m := n)
        (fun _ h ↦ absurd h (Nat.not_lt_zero _)) hf.2⟩)
    (fun {_ g} hf ↦ ⟨(TwoSidedIdeal.commutator _).mul_mem_right _ g hf.1, by
      simpa using coeff_eq_zero_of_length_lt_mul (k := n) (m := 0) hf.2
        (fun _ h ↦ absurd h (Nat.not_lt_zero _))⟩)
  smul_mem' c _ hf := by
    rw [TwoSidedIdeal.mem_mk'] at hf ⊢
    exact ⟨commutator_smul_mem c hf.1, fun w hw ↦ by simp [hf.2 w hw]⟩
  hom_mem' φ f hf := by
    rw [TwoSidedIdeal.mem_mk'] at hf ⊢
    refine ⟨TwoSidedIdeal.map_mem_commutator φ hf.1, fun u hu ↦ ?_⟩
    rw [eq_sum_single f, map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hlen : n ≤ w.length := not_lt.mp fun hlt ↦ (Finsupp.mem_support_iff.mp hw) (hf.2 w hlt)
    rw [single_eq_smul, map_smul, MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      coeff_single_hom_eq_zero_of_length_lt φ w u (lt_of_lt_of_le hu hlen), mul_zero]

@[simp]
theorem mem_commutatorGe_iff {F : Type*} [CommRing F] {n : ℕ}
    {f : NonUnitalFreeAlgebra F ℕ} :
    f ∈ commutatorGe F n ↔ f ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) ∧
      ∀ w : FreeSemigroup ℕ, w.length < n → f.coeff w = 0 := by
  rw [← NonUnitalTIdeal.mem_toTwoSidedIdeal]; dsimp only [commutatorGe]
  exact TwoSidedIdeal.mem_mk' ..

/-- Homogeneous degree-`n` commutator polynomials belong to `commutatorGe F n`. -/
theorem commutatorDeg_subset_commutatorGe {F : Type*} [CommRing F] (n : ℕ) :
    (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ⊆ commutatorGe F n := fun _ hf ↦
  mem_commutatorGe_iff.mpr ⟨hf.1, fun w hw ↦ hf.2 w (Nat.ne_of_lt hw)⟩

/-- Graded decomposition of any commutator element `c = c₀ + c₁` with `c₀` of degree `< n`
and `c₁ ∈ commutatorGe F n`. -/
theorem commutator_decompose {F : Type*} [CommRing F] (n : ℕ) {c : NonUnitalFreeAlgebra F ℕ}
    (hc : c ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ)) :
    ∃ c₀ c₁ : NonUnitalFreeAlgebra F ℕ, c = c₀ + c₁ ∧
      c₀ ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) ∧
      c₀ ∈ degLtSubmodule F ℕ n ∧ c₁ ∈ commutatorGe F n := by
  classical
  let c₀ := ∑ d ∈ Finset.range n, homogeneousPart F ℕ d c
  have hc₀ : c₀ ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) :=
    twoSidedIdeal_sum_mem _ _ _ fun d _ ↦ homogeneousPart_mem_commutator d hc
  have hc₀_coeff (w : FreeSemigroup ℕ) : c₀.coeff w = if w.length < n then c.coeff w else 0 := by
    rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp [coeff_homogeneousPart, Finset.sum_ite_eq, Finset.mem_range]
  refine ⟨c₀, c - c₀, (add_sub_cancel c₀ c).symm, hc₀, fun w hw ↦ ?_,
    mem_commutatorGe_iff.mpr ⟨(TwoSidedIdeal.commutator _).sub_mem hc hc₀, fun w hw ↦ ?_⟩⟩
  · simp [hc₀_coeff w, not_lt.mpr hw]
  · simp [hc₀_coeff w, hw]

private lemma elemComm_mem_commutatorGe_span (F : Type*) [CommRing F] (n : ℕ)
    {f : NonUnitalFreeAlgebra F ℕ} (hf : f ∈ commutatorGe F n) :
    f ∈ Submodule.span F {x | ∃ (u : List ℕ) (i j : ℕ) (v : List ℕ),
      n ≤ u.length + 2 + v.length ∧ elemComm F u i j v = x} := by
  classical
  rw [← sum_homogeneousPart_eq_self (f := f) (N := f.coeff.support.sup FreeSemigroup.length)
    (fun _ hw ↦ Finset.le_sup (f := FreeSemigroup.length) hw)]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  by_cases hdn : d < n
  · rw [homogeneousPart_eq_zero_of_disjoint fun w hw ↦
      (mem_commutatorGe_iff.mp hf).2 w (hw ▸ hdn)]
    exact Submodule.zero_mem _
  · refine Submodule.span_mono ?_ (homogeneousPart_mem_elemCommDegSpan F d
      (mem_commutator_iff_mem_elemCommSpan.mp (mem_commutatorGe_iff.mp hf).1))
    rintro x ⟨u, i, j, v, hdeg, rfl⟩; exact ⟨u, i, j, v, hdeg ▸ not_lt.mp hdn, rfl⟩

end GradingAndCommutator

/-! ### 4. `lem:5.2` and equivalence with `IsEventuallyCommutativeDeg` -/

section Lemma52AndEventualComm

/-- A two-sided ideal `I` of `NonUnitalFreeAlgebra F ℕ` is an $S$-ideal if it is closed under
`F`-scalar multiplication and all strictly increasing renamings `σ : ℕ ↪o ℕ`. -/
def IsFreeSIdeal (F : Type*) [CommRing F]
    (I : TwoSidedIdeal (NonUnitalFreeAlgebra F ℕ)) : Prop :=
  (∀ c : F, ∀ f ∈ I, c • f ∈ I) ∧
    (∀ σ : ℕ ↪o ℕ, ∀ f ∈ I, NonUnitalFreeAlgebra.rename σ f ∈ I)

/-- Definitional formula for `IsFreeSIdeal`. -/
theorem isFreeSIdeal_def (F : Type*) [CommRing F]
    (I : TwoSidedIdeal (NonUnitalFreeAlgebra F ℕ)) :
    IsFreeSIdeal F I = ((∀ c : F, ∀ f ∈ I, c • f ∈ I) ∧
      (∀ σ : ℕ ↪o ℕ, ∀ f ∈ I, NonUnitalFreeAlgebra.rename σ f ∈ I)) := by rfl

/-- Characterization of `IsFreeSIdeal`. -/
theorem isFreeSIdeal_iff (F : Type*) [CommRing F]
    (I : TwoSidedIdeal (NonUnitalFreeAlgebra F ℕ)) :
    IsFreeSIdeal F I ↔ ((∀ c : F, ∀ f ∈ I, c • f ∈ I) ∧
      (∀ σ : ℕ ↪o ℕ, ∀ f ∈ I, NonUnitalFreeAlgebra.rename σ f ∈ I)) := by rfl

/-- The $S$-ideal closure of a subset `S ⊆ NonUnitalFreeAlgebra F ℕ`. -/
noncomputable def freeSIdealClosure (F : Type*) [CommRing F]
    (S : Set (NonUnitalFreeAlgebra F ℕ)) : TwoSidedIdeal (NonUnitalFreeAlgebra F ℕ) :=
  TwoSidedIdeal.span
    (⋃ (c : F) (σ : ℕ ↪o ℕ), (fun f ↦ c • NonUnitalFreeAlgebra.rename σ f) '' S)

/-- Definitional formula for `freeSIdealClosure`. -/
theorem freeSIdealClosure_def (F : Type*) [CommRing F]
    (S : Set (NonUnitalFreeAlgebra F ℕ)) :
    freeSIdealClosure F S = TwoSidedIdeal.span
      (⋃ (c : F) (σ : ℕ ↪o ℕ), (fun f ↦ c • NonUnitalFreeAlgebra.rename σ f) '' S) := by rfl

/-- `freeSIdealClosure F S` is an $S$-ideal. -/
theorem isFreeSIdeal_freeSIdealClosure (F : Type*) [CommRing F]
    (S : Set (NonUnitalFreeAlgebra F ℕ)) : IsFreeSIdeal F (freeSIdealClosure F S) := by
  refine ⟨fun a f hf ↦ ?_, fun τ f hf ↦ ?_⟩ <;> rw [freeSIdealClosure_def] at hf ⊢
  · induction hf using TwoSidedIdeal.span_induction with
    | mem _ hx =>
      simp only [Set.mem_iUnion, Set.mem_image] at hx; rcases hx with ⟨c, σ, g, hg, rfl⟩
      rw [smul_smul]; exact TwoSidedIdeal.subset_span
        (Set.mem_iUnion.mpr ⟨a * c, Set.mem_iUnion.mpr ⟨σ, g, hg, rfl⟩⟩)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [smul_add]; exact TwoSidedIdeal.add_mem _ ih1 ih2
    | neg _ _ ih => rw [smul_neg]; exact TwoSidedIdeal.neg_mem _ ih
    | left_absorb _ _ _ ih => rw [← mul_smul_comm]; exact TwoSidedIdeal.mul_mem_left _ _ _ ih
    | right_absorb _ _ _ ih => rw [← smul_mul_assoc]; exact TwoSidedIdeal.mul_mem_right _ _ _ ih
  · induction hf using TwoSidedIdeal.span_induction with
    | mem _ hx =>
      simp only [Set.mem_iUnion, Set.mem_image] at hx; rcases hx with ⟨c, σ, g, hg, rfl⟩
      rw [map_smul, NonUnitalFreeAlgebra.rename_rename]
      exact TwoSidedIdeal.subset_span
        (Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨σ.trans τ, g, hg, rfl⟩⟩)
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add]; exact TwoSidedIdeal.add_mem _ ih1 ih2
    | neg _ _ ih => rw [map_neg]; exact TwoSidedIdeal.neg_mem _ ih
    | left_absorb _ _ _ ih => rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ ih
    | right_absorb _ _ _ ih => rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ ih

/-- Every element of `S` belongs to `freeSIdealClosure F S`. -/
theorem subset_freeSIdealClosure (F : Type*) [CommRing F]
    (S : Set (NonUnitalFreeAlgebra F ℕ)) :
    S ⊆ (freeSIdealClosure F S : Set (NonUnitalFreeAlgebra F ℕ)) := fun f hf ↦ by
  refine TwoSidedIdeal.subset_span (Set.mem_iUnion.mpr ⟨1,
    Set.mem_iUnion.mpr ⟨RelEmbedding.refl (· ≤ ·), f, hf, ?_⟩⟩)
  change (1 : F) • NonUnitalFreeAlgebra.rename id f = f; simp

/-- Every strictly increasing renaming of an element of `S` belongs to `freeSIdealClosure F S`. -/
theorem rename_mem_freeSIdealClosure {F : Type*} [CommRing F]
    {S : Set (NonUnitalFreeAlgebra F ℕ)} (σ : ℕ ↪o ℕ) {f : NonUnitalFreeAlgebra F ℕ}
    (hf : f ∈ S) : NonUnitalFreeAlgebra.rename σ f ∈ freeSIdealClosure F S :=
  (isFreeSIdeal_freeSIdealClosure F S).2 σ f (subset_freeSIdealClosure F S hf)

/-- Galois characterization: for an $S$-ideal `I`, `freeSIdealClosure F S ≤ I ↔ S ⊆ I`. -/
theorem freeSIdealClosure_le_iff {F : Type*} [CommRing F]
    {S : Set (NonUnitalFreeAlgebra F ℕ)} {I : TwoSidedIdeal (NonUnitalFreeAlgebra F ℕ)}
    (hI : IsFreeSIdeal F I) :
    freeSIdealClosure F S ≤ I ↔ S ⊆ (I : Set (NonUnitalFreeAlgebra F ℕ)) := by
  refine ⟨fun h ↦ (subset_freeSIdealClosure F S).trans h, fun h ↦ ?_⟩
  rw [freeSIdealClosure_def, TwoSidedIdeal.span_le]; intro _ hx
  simp only [Set.mem_iUnion, Set.mem_image] at hx; rcases hx with ⟨c, σ, g, hg, rfl⟩
  exact hI.1 c _ (hI.2 σ g (h hg))

/-- `freeSIdealClosure F S` is contained in `nonUnitalTIdealSpan F S`. -/
theorem freeSIdealClosure_le_nonUnitalTIdealSpan (F : Type*) [CommRing F]
    (S : Set (NonUnitalFreeAlgebra F ℕ)) :
    freeSIdealClosure F S ≤ (nonUnitalTIdealSpan F S).toTwoSidedIdeal :=
  (freeSIdealClosure_le_iff ⟨fun c _ h ↦ (nonUnitalTIdealSpan F S).smul_mem c h,
    fun σ _ h ↦ (nonUnitalTIdealSpan F S).rename_mem σ h⟩).mpr subset_nonUnitalTIdealSpan

private lemma exists_orderEmb_compress (K : Finset ℕ) :
    ∃ (invK : ℕ → ℕ) (σ : ℕ ↪o ℕ), (∀ x ∈ K, invK x < K.card) ∧ (∀ x ∈ K, σ (invK x) = x) := by
  let eK := K.orderEmbOfFin rfl; let isoK := K.orderIsoOfFin rfl; let B := K.sup Nat.succ
  let σFun (m : ℕ) : ℕ := if hm : m < K.card then eK ⟨m, hm⟩ else B + (m - K.card)
  have hσ_strict : StrictMono σFun := fun a b hab ↦ by
    by_cases ha : a < K.card <;> by_cases hb : b < K.card
    · simp only [σFun, ha, hb, ↓reduceDIte]; exact eK.strictMono (Fin.mk_lt_mk.mpr hab)
    · simp only [σFun, ha, hb, ↓reduceDIte]
      have hltB : Nat.succ (eK ⟨a, ha⟩) ≤ B :=
        Finset.le_sup (f := Nat.succ) (Finset.orderEmbOfFin_mem K rfl ⟨a, ha⟩)
      omega
    · exact absurd (hab.trans hb) ha
    · simp only [σFun, ha, hb, ↓reduceDIte]; omega
  let invK (x : ℕ) : ℕ := if hx : x ∈ K then (isoK.symm ⟨x, hx⟩ : ℕ) else 0
  refine ⟨invK, OrderEmbedding.ofStrictMono σFun hσ_strict, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [invK, hx, ↓reduceDIte]; exact (isoK.symm ⟨x, hx⟩).isLt
  · simp only [OrderEmbedding.coe_ofStrictMono, σFun, invK, hx, ↓reduceDIte, Fin.isLt, Fin.eta]
    exact congrArg Subtype.val (isoK.apply_symm_apply ⟨x, hx⟩)

private lemma rename_elemComm (F : Type*) [CommRing F] (e : ℕ → ℕ)
    (u : List ℕ) (i j : ℕ) (v : List ℕ) :
    NonUnitalFreeAlgebra.rename e (elemComm F u i j v) =
      elemComm F (u.map e) (e i) (e j) (v.map e) := by
  have hw (a b : ℕ) : FreeSemigroup.map e (listToWord (u ++ a :: b :: v) (by simp)) =
      listToWord (u.map e ++ e a :: e b :: v.map e) (by simp) :=
    toList_injective (by simp [toList_map, toList_listToWord])
  simp [elemComm, hw i j, hw j i]

private lemma elemComm_mem_varsBelow (F : Type*) [CommRing F] (u : List ℕ) (i j : ℕ)
    (v : List ℕ) {n : ℕ} (hu : ∀ x ∈ u, x < n) (hi : i < n) (hj : j < n)
    (hv : ∀ x ∈ v, x < n) : elemComm F u i j v ∈ varsBelow F n := by
  intro w hw x hx
  have hmem (a b : ℕ) (ha : a < n) (hb : b < n)
      (h : w = listToWord (u ++ a :: b :: v) (by simp)) : x < n := by
    subst h; rw [toList_listToWord] at hx; simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with h | rfl | rfl | h <;> [exact hu x h; exact ha; exact hb; exact hv x h]
  by_cases h1 : listToWord (u ++ i :: j :: v) (by simp) = w
  · exact hmem i j hi hj h1.symm
  · by_cases h2 : listToWord (u ++ j :: i :: v) (by simp) = w
    · exact hmem j i hj hi h2.symm
    · simp [elemComm, MonoidAlgebra.coeff_single, h1, h2] at hw

private lemma elemComm_mem_freeSIdealClosure_commutatorDeg_inter_varsBelow
    (F : Type*) [CommRing F] {n : ℕ} (hn : 2 ≤ n)
    (u : List ℕ) (i j : ℕ) (v : List ℕ) (hdeg : n ≤ u.length + 2 + v.length) :
    elemComm F u i j v ∈ freeSIdealClosure F
      ((commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ∩
        (varsBelow F n : Set (NonUnitalFreeAlgebra F ℕ))) := by
  classical
  let p : ℕ := min u.length (n - 2); let q : ℕ := (n - 2) - p
  have hp_le : p ≤ u.length := min_le_left _ _; have hq_le : q ≤ v.length := by omega
  let u₂ := u.drop (u.length - p); let v₁ := v.take q
  have hu₂_len : u₂.length = p := by simp [u₂, List.length_drop]; omega
  have hv₁_len : v₁.length = q := by simp [v₁, List.length_take]; omega
  rw [← List.take_append_drop (u.length - p) u, ← List.take_append_drop q v]
  refine elemComm_mem_twoSidedIdeal_of_sub _ _ _ i j _ _ ?_
  let K : Finset ℕ := (u₂ ++ [i, j] ++ v₁).toFinset
  have hK_card : K.card ≤ n := by
    have hle : K.card ≤ (u₂ ++ [i, j] ++ v₁).length := List.toFinset_card_le _
    simp only [List.length_append, List.length_cons, List.length_nil] at hle; omega
  obtain ⟨invK, σ, hinvK_lt, hσ_invK⟩ := exists_orderEmb_compress K
  have hlt : ∀ x ∈ K, invK x < n := fun x hx ↦ lt_of_lt_of_le (hinvK_lt x hx) hK_card
  have hu₂_sub : ∀ x ∈ u₂, x ∈ K := fun x hx ↦ List.mem_toFinset.mpr (by simp [hx])
  have hv₁_sub : ∀ x ∈ v₁, x ∈ K := fun x hx ↦ List.mem_toFinset.mpr (List.mem_append_right _ hx)
  let g : NonUnitalFreeAlgebra F ℕ := NonUnitalFreeAlgebra.rename invK (elemComm F u₂ i j v₁)
  have hg_mem : g ∈ (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ∩
      (varsBelow F n : Set (NonUnitalFreeAlgebra F ℕ)) := by
    rw [Set.mem_inter_iff, SetLike.mem_coe, SetLike.mem_coe, mem_commutatorDeg_iff,
      show g = elemComm F (u₂.map invK) (invK i) (invK j) (v₁.map invK) from
        rename_elemComm F invK u₂ i j v₁]
    refine ⟨⟨elemComm_mem_commutator F _ _ _ _, ?_⟩, elemComm_mem_varsBelow F _ _ _ _
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hlt y (hu₂_sub y hy))
      (hlt i (List.mem_toFinset.mpr (by simp))) (hlt j (List.mem_toFinset.mpr (by simp)))
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩; exact hlt y (hv₁_sub y hy))⟩
    have hdeg_g : (u₂.map invK).length + 2 + (v₁.map invK).length = n := by
      simp [hu₂_len, hv₁_len]; omega
    exact hdeg_g ▸ elemComm_mem_homogeneousSubmodule F _ _ _ _
  have hren_g : NonUnitalFreeAlgebra.rename σ g = elemComm F u₂ i j v₁ := by
    rw [show g = NonUnitalFreeAlgebra.rename invK (elemComm F u₂ i j v₁) from rfl,
      NonUnitalFreeAlgebra.rename_rename, rename_elemComm,
      list_map_eq_self (e := ⇑σ ∘ invK) u₂ fun x hx ↦ hσ_invK x (hu₂_sub x hx),
      list_map_eq_self (e := ⇑σ ∘ invK) v₁ fun x hx ↦ hσ_invK x (hv₁_sub x hx),
      Function.comp_apply, Function.comp_apply,
      hσ_invK i (List.mem_toFinset.mpr (by simp)), hσ_invK j (List.mem_toFinset.mpr (by simp))]
  exact hren_g ▸ rename_mem_freeSIdealClosure σ hg_mem

/-- **Lemma `lem:5.2` (`main.tex:633-638`, $S$-ideal version)**: for `2 ≤ n`, the $S$-ideal
generated by `commutatorDeg F n ∩ varsBelow F n` equals `commutatorGe F n`. -/
theorem freeSIdealClosure_commutatorDeg_inter_varsBelow (F : Type*) [CommRing F]
    {n : ℕ} (hn : 2 ≤ n) :
    freeSIdealClosure F ((commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ∩
        (varsBelow F n : Set (NonUnitalFreeAlgebra F ℕ))) =
      (commutatorGe F n).toTwoSidedIdeal := by
  refine le_antisymm ?_ fun f hf ↦ ?_
  · refine (freeSIdealClosure_le_nonUnitalTIdealSpan F _).trans ?_
    rw [NonUnitalTIdeal.toTwoSidedIdeal_le_iff, nonUnitalTIdealSpan_le_iff]
    exact Set.inter_subset_left.trans (commutatorDeg_subset_commutatorGe n)
  · rw [NonUnitalTIdeal.mem_toTwoSidedIdeal] at hf
    refine Submodule.span_induction ?_ (TwoSidedIdeal.zero_mem _)
      (fun _ _ _ _ ha hb ↦ TwoSidedIdeal.add_mem _ ha hb)
      (fun c _ _ ha ↦ (isFreeSIdeal_freeSIdealClosure F _).1 c _ ha)
      (elemComm_mem_commutatorGe_span F n hf)
    rintro _ ⟨u, i, j, v, hdeg, rfl⟩
    exact elemComm_mem_freeSIdealClosure_commutatorDeg_inter_varsBelow F hn u i j v hdeg

/-- **Lemma `lem:5.2` (`main.tex:633-638`, $T_0$-ideal version)**: for `2 ≤ n`,
`nonUnitalTIdealSpan F (commutatorDeg F n ∩ varsBelow F n) = commutatorGe F n`. -/
theorem nonUnitalTIdealSpan_commutatorDeg_inter_varsBelow (F : Type*) [CommRing F]
    {n : ℕ} (hn : 2 ≤ n) :
    nonUnitalTIdealSpan F ((commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ∩
        (varsBelow F n : Set (NonUnitalFreeAlgebra F ℕ))) = commutatorGe F n := by
  refine le_antisymm ?_ ?_
  · rw [nonUnitalTIdealSpan_le_iff]
    exact Set.inter_subset_left.trans (commutatorDeg_subset_commutatorGe n)
  · rw [← NonUnitalTIdeal.toTwoSidedIdeal_le_iff,
      ← freeSIdealClosure_commutatorDeg_inter_varsBelow F hn]
    exact freeSIdealClosure_le_nonUnitalTIdealSpan F _

/-- For `2 ≤ n`, `commutatorGe F n` is also the $T_0$-ideal generated by `commutatorDeg F n`. -/
theorem nonUnitalTIdealSpan_commutatorDeg (F : Type*) [CommRing F] {n : ℕ} (hn : 2 ≤ n) :
    nonUnitalTIdealSpan F (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) =
      commutatorGe F n := by
  refine le_antisymm (nonUnitalTIdealSpan_le_iff.mpr (commutatorDeg_subset_commutatorGe n)) ?_
  rw [← nonUnitalTIdealSpan_commutatorDeg_inter_varsBelow F hn]
  exact nonUnitalTIdealSpan_mono Set.inter_subset_left

private lemma elemComm_eq_rename_permPoly (F : Type*) [CommRing F]
    (u : List ℕ) (i j : ℕ) (v : List ℕ) :
    let d := u.length + 2 + v.length
    have hd : 0 < d := by dsimp [d]; omega
    let w₁List := u ++ i :: j :: v
    let g : Fin d → ℕ := fun t ↦ w₁List[t.1]'(by simp [w₁List, d]; omega)
    let τ : Equiv.Perm (Fin d) := Equiv.swap ⟨u.length, by dsimp [d]; omega⟩
      ⟨u.length + 1, by dsimp [d]; omega⟩
    elemComm F u i j v = NonUnitalFreeAlgebra.rename g (permPoly F hd τ) := by
  intro d hd w₁List g τ; let w₂List := u ++ j :: i :: v
  have hmap (σ : Equiv.Perm (Fin d)) (l : List ℕ) (hl : l.length = d)
      (hlf : ∀ t (ht : t < d), g (σ ⟨t, ht⟩) = l[t]) :
      FreeSemigroup.map g (NonUnitalFreeAlgebra.permWord hd σ) =
        listToWord l (by rintro rfl; simp at hl; omega) := by
    apply toList_injective; dsimp only
    rw [toList_map, NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.toFreeMonoid_ofFin,
      toList_listToWord, List.map_ofFn]
    exact List.ext_getElem (by simp [hl]) fun t ht _ ↦ by simpa using hlf t (by simpa using ht)
  have h1 := hmap 1 w₁List (by simp [w₁List, d]; omega) fun t ht ↦ by simp [g]
  have h2 := hmap τ w₂List (by simp [w₂List, d]; omega) fun t ht ↦ by
    simp only [g, τ, w₁List, w₂List, Equiv.swap_apply_def]
    split_ifs with hta htb
    · obtain rfl : t = u.length := congrArg Fin.val hta; simp [List.getElem_append_right]
    · have : t = u.length + 1 := congrArg Fin.val htb; subst this
      simp [List.getElem_append_right]
    · have ht1 : t ≠ u.length := fun h ↦ hta (Fin.ext h)
      have ht2 : t ≠ u.length + 1 := fun h ↦ htb (Fin.ext h)
      by_cases hlt : t < u.length
      · simp [List.getElem_append_left hlt]
      · obtain ⟨m, hm⟩ : ∃ m, t - u.length = m + 2 := ⟨t - u.length - 2, by omega⟩
        simp [List.getElem_append_right (not_lt.mp hlt), hm]
  rw [elemComm, permPoly_def, NonUnitalFreeAlgebra.permMonomial_def,
    NonUnitalFreeAlgebra.permMonomial_def, map_sub, NonUnitalFreeAlgebra.rename_single,
    NonUnitalFreeAlgebra.rename_single, h1, h2]

private lemma permPolyNat_mem_commutatorDeg (F : Type*) [CommRing F] {n : ℕ} (hn : 0 < n)
    (τ : Equiv.Perm (Fin n)) : permPolyNat F hn τ ∈ commutatorDeg F n := by
  rw [mem_commutatorDeg_iff, mem_commutator_iff_abelianizeHom_eq_zero]
  have hwc (σ : Equiv.Perm (Fin n)) :
      wordDegree (FreeSemigroup.map Fin.val (NonUnitalFreeAlgebra.permWord hn σ)) =
        ∑ k : Fin n, Finsupp.single (k : ℕ) 1 := by
    rw [NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.map_ofFin, wordDegree_ofFin]
    exact Equiv.sum_comp σ (fun k : Fin n ↦ Finsupp.single (k : ℕ) 1)
  have hlen (σ : Equiv.Perm (Fin n)) :
      (FreeSemigroup.map Fin.val (NonUnitalFreeAlgebra.permWord hn σ)).length = n := by
    rw [FreeSemigroup.length_map, NonUnitalFreeAlgebra.permWord_def, FreeSemigroup.length_ofFin]
  simp only [permPolyNat_def, permPoly_def, NonUnitalFreeAlgebra.permMonomial_def,
    map_sub, NonUnitalFreeAlgebra.rename_single]
  refine ⟨by rw [abelianizeHom_single, abelianizeHom_single, hwc 1, hwc τ, sub_self], ?_⟩
  intro w hw
  have hne (σ : Equiv.Perm (Fin n)) :
      FreeSemigroup.map Fin.val (NonUnitalFreeAlgebra.permWord hn σ) ≠ w :=
    fun h ↦ hw (h ▸ hlen σ)
  simp [MonoidAlgebra.coeff_single, hne 1, hne τ]

/-- For `2 ≤ n`, `IsEventuallyCommutativeDeg F A n` holds iff
`commutatorGe F n ≤ ordinaryTIdeal_toNonUnitalTIdeal F A ℕ`. -/
theorem isEventuallyCommutativeDeg_iff_commutatorGe_le {F A : Type*} [CommRing F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} (hn : 2 ≤ n) :
    IsEventuallyCommutativeDeg F A n ↔
      commutatorGe F n ≤ ordinaryTIdeal_toNonUnitalTIdeal F A ℕ := by
  refine ⟨fun hA f hf ↦ ?_, fun hle ↦ ?_⟩
  · refine Submodule.span_induction ?_ (NonUnitalTIdeal.zero_mem _)
      (fun _ _ _ _ ha hb ↦ NonUnitalTIdeal.add_mem ha hb)
      (fun c _ _ ha ↦ (ordinaryTIdeal_toNonUnitalTIdeal F A ℕ).smul_mem c ha)
      (elemComm_mem_commutatorGe_span F n hf)
    rintro _ ⟨u, i, j, v, hdeg, rfl⟩; rw [elemComm_eq_rename_permPoly]
    have hsat := isEventuallyCommutativeDeg_satisfiesPermId
      (isEventuallyCommutativeDeg_mono hdeg hA)
      (Equiv.swap ⟨u.length, by omega⟩ ⟨u.length + 1, by omega⟩)
    rw [satisfiesPermId_iff] at hsat
    exact mem_ordinaryTIdeal_toNonUnitalTIdeal_iff.mpr (hsat.rename _)
  · rw [isEventuallyCommutativeDeg_iff]; refine ⟨hn, fun hn0 τ ↦ ?_⟩
    rw [satisfiesPermId_iff_nat, ← mem_ordinaryTIdeal_toNonUnitalTIdeal_iff]
    exact hle (commutatorDeg_subset_commutatorGe n (permPolyNat_mem_commutatorDeg F hn0 τ))

/-- For `2 ≤ n`, `IsEventuallyCommutativeDeg F A n` holds iff
`commutatorDeg F n ⊆ ordinaryTIdeal_toNonUnitalTIdeal F A ℕ`. -/
theorem isEventuallyCommutativeDeg_iff_commutatorDeg_subset {F A : Type*} [CommRing F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} (hn : 2 ≤ n) :
    IsEventuallyCommutativeDeg F A n ↔
      (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ⊆
        (ordinaryTIdeal_toNonUnitalTIdeal F A ℕ : Set (NonUnitalFreeAlgebra F ℕ)) := by
  rw [isEventuallyCommutativeDeg_iff_commutatorGe_le hn, ← nonUnitalTIdealSpan_commutatorDeg F hn,
    nonUnitalTIdealSpan_le_iff]

end Lemma52AndEventualComm

/-! ### 5. Reduction modulo $C_n$ (`lem:5.3`) and degree `$< n$` variable reduction (`lem:5.4`) -/

section ReductionLemmas

/-- **Lemma `lem:5.3` (`main.tex:643-653`, fixed Cohen basis version)**: given `2 ≤ n` and `s`
whose abelianized image generates `abelianizedIdeal I`, any `g ∈ I` differs from some
`f ∈ nonUnitalTIdealSpan F (s ∪ commutatorDeg F n)` by an element of degree `< n`. -/
theorem exists_sub_deg_lt_of_sIdealClosure_abelianized {F : Type*} [CommRing F]
    {I : NonUnitalTIdeal F ℕ} {n : ℕ} (hn : 2 ≤ n) {s : Finset (NonUnitalFreeAlgebra F ℕ)}
    (hgen : MvPolynomial.sIdealClosure (abelianizeHom F '' (s : Set (NonUnitalFreeAlgebra F ℕ))) =
      abelianizedIdeal I) {g : NonUnitalFreeAlgebra F ℕ} (hg : g ∈ I) :
    ∃ f ∈ nonUnitalTIdealSpan F ((s : Set (NonUnitalFreeAlgebra F ℕ)) ∪
        (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ))), g - f ∈ degLtSubmodule F ℕ n := by
  have hab_g : abelianizeHom F g ∈
      MvPolynomial.sIdealClosure (abelianizeHom F '' (s : Set (NonUnitalFreeAlgebra F ℕ))) := by
    rw [hgen, mem_abelianizedIdeal]; exact ⟨g, hg, rfl⟩
  obtain ⟨h, hh, hheq⟩ := exists_mem_nonUnitalTIdealSpan_abelianizeHom_eq hab_g
  have hc_comm : g - h ∈ TwoSidedIdeal.commutator (NonUnitalFreeAlgebra F ℕ) := by
    rw [mem_commutator_iff_abelianizeHom_eq_zero, map_sub, hheq, sub_self]
  obtain ⟨c₀, c₁, hc_eq, _, hc₀_deg, hc₁_ge⟩ := commutator_decompose n hc_comm
  refine ⟨h + c₁, NonUnitalTIdeal.add_mem (nonUnitalTIdealSpan_mono Set.subset_union_left hh)
    (nonUnitalTIdealSpan_mono Set.subset_union_right
      ((nonUnitalTIdealSpan_commutatorDeg F hn).symm ▸ hc₁_ge)), ?_⟩
  rwa [show g - (h + c₁) = c₀ by rw [← sub_sub, hc_eq, add_sub_cancel_right]]

/-- **Lemma `lem:5.3` (`main.tex:643-653`, existential version)**: over any Noetherian ring `F`,
if `I` contains `commutatorDeg F n` (`2 ≤ n`), there exists `s : Finset _` (`s ⊆ I`) such that
every `g ∈ I` differs from some `f ∈ nonUnitalTIdealSpan F (s ∪ C_n)` by degree `< n`. -/
theorem exists_finset_sub_deg_lt_of_commutatorDeg_subset {F : Type*} [CommRing F]
    [IsNoetherianRing F] {I : NonUnitalTIdeal F ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hCn : (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ⊆ I) :
    ∃ s : Finset (NonUnitalFreeAlgebra F ℕ), (s : Set (NonUnitalFreeAlgebra F ℕ)) ⊆ I ∧
      ∀ g ∈ I, ∃ f ∈ nonUnitalTIdealSpan F ((s : Set (NonUnitalFreeAlgebra F ℕ)) ∪
          (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ))),
        f ∈ I ∧ g - f ∈ degLtSubmodule F ℕ n := by
  obtain ⟨s, hs, hgen⟩ := exists_finset_sIdealClosure_abelianizedIdeal I
  refine ⟨s, hs, fun g hg ↦ ?_⟩
  obtain ⟨f, hf, hdeg⟩ := exists_sub_deg_lt_of_sIdealClosure_abelianized hn hgen hg
  exact ⟨f, hf, (nonUnitalTIdealSpan_le_iff.mpr (Set.union_subset hs hCn)) hf, hdeg⟩

private noncomputable def dropVarHom (F : Type*) [CommRing F] (i : ℕ) :
    NonUnitalFreeAlgebra F ℕ →ₙₐ[F] NonUnitalFreeAlgebra F ℕ :=
  NonUnitalFreeAlgebra.eval fun j ↦ if j = i then 0 else NonUnitalFreeAlgebra.of j

private lemma dropVarHom_eq_wordFilter (F : Type*) [CommRing F] (i : ℕ)
    (f : NonUnitalFreeAlgebra F ℕ) :
    dropVarHom F i f = wordFilter F ℕ (fun w ↦ i ∉ w.toFreeMonoid.toList) f := by
  have hsingle (w : FreeSemigroup ℕ) (r : F) : dropVarHom F i (MonoidAlgebra.single w r) =
      wordFilter F ℕ (fun w ↦ i ∉ w.toFreeMonoid.toList) (MonoidAlgebra.single w r) := by
    have hlift : FreeSemigroup.lift
        (fun j ↦ if j = i then (0 : NonUnitalFreeAlgebra F ℕ) else NonUnitalFreeAlgebra.of j) w =
        if i ∈ w.toFreeMonoid.toList then 0 else MonoidAlgebra.single w 1 := by
      induction w using FreeSemigroup.recOnMul with
      | ih1 x => by_cases hxi : x = i <;> simp [hxi, Ne.symm, NonUnitalFreeAlgebra.of_def]
      | ih2 x u _ ih =>
        rw [map_mul, FreeSemigroup.lift_of, ih]
        by_cases hxi : i = x
        · subst hxi; simp
        · by_cases hiu : i ∈ u.toFreeMonoid.toList <;>
            simp [Ne.symm hxi, hxi, hiu, NonUnitalFreeAlgebra.of_def,
              MonoidAlgebra.single_mul_single]
    rw [dropVarHom, NonUnitalFreeAlgebra.eval_single, hlift]; ext u; rw [coeff_wordFilter]
    by_cases hwu : w = u
    · subst hwu; by_cases hi : i ∈ w.toFreeMonoid.toList <;> simp [hi]
    · by_cases hi : i ∈ w.toFreeMonoid.toList <;> simp [hi, hwu, MonoidAlgebra.coeff_single]
  rw [eq_sum_single f, map_sum, map_sum]
  exact Finset.sum_congr rfl fun w _ ↦ hsingle w (f.coeff w)

private lemma split_finset_vars_mem {F : Type*} [CommRing F] (I : NonUnitalTIdeal F ℕ)
    (T S : Finset ℕ) {f : NonUnitalFreeAlgebra F ℕ} (hf : f ∈ I) :
    wordFilter F ℕ (fun w ↦ ∀ i ∈ S, (i ∈ w.toFreeMonoid.toList ↔ i ∈ T)) f ∈ I := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => convert hf using 1; ext w; simp [coeff_wordFilter]
  | @insert a S _ ih =>
    let f' := wordFilter F ℕ (fun w ↦ ∀ i ∈ S, (i ∈ w.toFreeMonoid.toList ↔ i ∈ T)) f
    have hf' : f' ∈ I := ih hf
    have hmem : (if a ∈ T then f' - dropVarHom F a f' else dropVarHom F a f') ∈ I := by
      split_ifs <;> [exact I.sub_mem hf' (I.hom_mem _ hf'); exact I.hom_mem _ hf']
    refine (show wordFilter F ℕ (fun w ↦ ∀ i ∈ insert a S, i ∈ w.toFreeMonoid.toList ↔ i ∈ T) f =
        if a ∈ T then f' - dropVarHom F a f' else dropVarHom F a f' from ?_) ▸ hmem
    split_ifs with haT <;>
    · rw [dropVarHom_eq_wordFilter]; ext w
      simp only [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_wordFilter, f',
        Finset.mem_insert, forall_eq_or_imp, haT, iff_true, iff_false]
      by_cases haW : a ∈ w.toFreeMonoid.toList <;>
        by_cases hPS : ∀ i ∈ S, (i ∈ w.toFreeMonoid.toList ↔ i ∈ T) <;> simp [haW, hPS]

/-- **Lemma `lem:5.4` (`main.tex:657-663`)**: any `g ∈ I` of degree `< n` lies in
`nonUnitalTIdealSpan F (I ∩ degLtSubmodule F ℕ n ∩ varsBelow F n)`. -/
theorem mem_nonUnitalTIdealSpan_deg_lt_inter_varsBelow {F : Type*} [CommRing F]
    {I : NonUnitalTIdeal F ℕ} {n : ℕ} {g : NonUnitalFreeAlgebra F ℕ}
    (hgI : g ∈ I) (hgdeg : g ∈ degLtSubmodule F ℕ n) :
    g ∈ nonUnitalTIdealSpan F ((I : Set (NonUnitalFreeAlgebra F ℕ)) ∩
      ((degLtSubmodule F ℕ n : Set (NonUnitalFreeAlgebra F ℕ)) ∩
        (varsBelow F n : Set (NonUnitalFreeAlgebra F ℕ)))) := by
  classical
  let allVars : Finset ℕ := g.coeff.support.biUnion fun w ↦ w.toFreeMonoid.toList.toFinset
  let block (T : Finset ℕ) : NonUnitalFreeAlgebra F ℕ :=
    wordFilter F ℕ (fun w ↦ ∀ i ∈ allVars, i ∈ w.toFreeMonoid.toList ↔ i ∈ T) g
  have hsum : g = ∑ T ∈ allVars.powerset, block T := by
    ext w; rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    simp only [block, coeff_wordFilter]
    by_cases hw : w ∈ g.coeff.support
    · have hw_sub : w.toFreeMonoid.toList.toFinset ⊆ allVars :=
        fun x hx ↦ Finset.mem_biUnion.mpr ⟨w, hw, hx⟩
      rw [Finset.sum_eq_single w.toFreeMonoid.toList.toFinset]
      · simp
      · intro T hT hne; split_ifs with hiff
        · exact absurd (Finset.ext fun i ↦ ⟨fun hi ↦ List.mem_toFinset.mpr
            ((hiff i (Finset.mem_powerset.mp hT hi)).mpr hi),
            fun hi ↦ (hiff i (hw_sub hi)).mp (List.mem_toFinset.mp hi)⟩) hne
        · rfl
      · exact fun habs ↦ absurd (Finset.mem_powerset.mpr hw_sub) habs
    · simp [Finsupp.notMem_support_iff.mp hw]
  rw [hsum]
  refine Finset.sum_induction _ (· ∈ _) (fun _ _ ↦ NonUnitalTIdeal.add_mem)
    (NonUnitalTIdeal.zero_mem _) fun T hT ↦ ?_
  by_cases hb0 : block T = 0
  · rw [hb0]; exact NonUnitalTIdeal.zero_mem _
  have hbI : block T ∈ I := split_finset_vars_mem I T allVars hgI
  have hb_deg : block T ∈ degLtSubmodule F ℕ n := fun w hw ↦ by
    rw [coeff_wordFilter]; split_ifs <;> [exact hgdeg w hw; rfl]
  have hb_supp_T : ∀ w ∈ (block T).coeff.support, w.toFreeMonoid.toList.toFinset = T := by
    intro w hw; have hne := Finsupp.mem_support_iff.mp hw; rw [coeff_wordFilter] at hne
    have hiff : ∀ i ∈ allVars, i ∈ w.toFreeMonoid.toList ↔ i ∈ T := by
      by_contra h; simp [h] at hne
    have hw_supp : w ∈ g.coeff.support := Finsupp.mem_support_iff.mpr fun h0 ↦ by simp [h0] at hne
    ext i
    exact ⟨fun hi ↦ (hiff i (Finset.mem_biUnion.mpr ⟨w, hw_supp, hi⟩)).mp
      (List.mem_toFinset.mp hi),
      fun hi ↦ List.mem_toFinset.mpr ((hiff i (Finset.mem_powerset.mp hT hi)).mpr hi)⟩
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : FreeSemigroup ℕ, (block T).coeff w₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hb0 (MonoidAlgebra.ext (Finsupp.ext hall))
  have hT_card : T.card < n := by
    have hw₀_len : w₀.length < n := not_le.mp fun hge ↦ hw₀ (hb_deg w₀ hge)
    have hle := List.toFinset_card_le w₀.toFreeMonoid.toList
    rw [hb_supp_T w₀ (Finsupp.mem_support_iff.mpr hw₀), length_toList] at hle; omega
  obtain ⟨invT, σ, hinvT_lt, hσ_invT⟩ := exists_orderEmb_compress T
  let b' : NonUnitalFreeAlgebra F ℕ := NonUnitalFreeAlgebra.rename invT (block T)
  have hb'_supp : ∀ u, b'.coeff u ≠ 0 →
      ∃ w ∈ (block T).coeff.support, FreeSemigroup.map invT w = u := fun u hu ↦ by
    by_contra hno; push Not at hno; apply hu
    rw [show b' = NonUnitalFreeAlgebra.rename invT (block T) from rfl, eq_sum_single (block T),
      map_sum, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun w hw ↦ by
      rw [single_eq_smul, map_smul, NonUnitalFreeAlgebra.rename_single]
      simp [MonoidAlgebra.coeff_single, hno w hw]
  have hb'_mem : b' ∈ (I : Set (NonUnitalFreeAlgebra F ℕ)) ∩
      ((degLtSubmodule F ℕ n : Set (NonUnitalFreeAlgebra F ℕ)) ∩
        (varsBelow F n : Set (NonUnitalFreeAlgebra F ℕ))) := by
    refine ⟨I.rename_mem invT hbI, fun u hu ↦ ?_, fun u hu x hx ↦ ?_⟩
    · by_contra hne; obtain ⟨w, hw, rfl⟩ := hb'_supp u hne
      rw [FreeSemigroup.length_map] at hu; exact Finsupp.mem_support_iff.mp hw (hb_deg w hu)
    · obtain ⟨w, hw, rfl⟩ := hb'_supp u hu
      rw [toList_map, List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
      exact lt_trans (hinvT_lt y (hb_supp_T w hw ▸ List.mem_toFinset.mpr hy)) hT_card
  have hren_b' : NonUnitalFreeAlgebra.rename σ b' = block T := by
    rw [show b' = NonUnitalFreeAlgebra.rename invT (block T) from rfl,
      NonUnitalFreeAlgebra.rename_rename]
    conv_lhs => arg 2; rw [eq_sum_single (block T)]
    conv_rhs => rw [eq_sum_single (block T)]
    rw [map_sum]; refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hmap_w : FreeSemigroup.map (⇑σ ∘ invT) w = w := toList_injective <| by
      dsimp only; rw [toList_map]
      exact list_map_eq_self _ fun y hy ↦ hσ_invT y (hb_supp_T w hw ▸ List.mem_toFinset.mpr hy)
    rw [single_eq_smul, map_smul, NonUnitalFreeAlgebra.rename_single, hmap_w, ← single_eq_smul]
  exact hren_b' ▸ (nonUnitalTIdealSpan F _).rename_mem σ (subset_nonUnitalTIdealSpan hb'_mem)

end ReductionLemmas

/-! ### 6. Main finite generation theorem (`main.tex:667-672`) -/

section FiniteGeneration

private def boundedWords (n : ℕ) : ℕ → Finset (FreeSemigroup ℕ)
  | 0 => ∅
  | m + 1 => (Finset.range n).image FreeSemigroup.of ∪
      (Finset.range n).biUnion fun x ↦ (boundedWords n m).image fun u ↦ FreeSemigroup.of x * u

private lemma mem_boundedWords_of_length_le {n m : ℕ} {w : FreeSemigroup ℕ}
    (hlen : w.length ≤ m) (hvars : ∀ x ∈ w.toFreeMonoid.toList, x < n) :
    w ∈ boundedWords n m := by
  induction m generalizing w with
  | zero => have := length_pos w; omega
  | succ m ih =>
    rw [boundedWords, Finset.mem_union]
    induction w using FreeSemigroup.recOnMul with
    | ih1 x => left; exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (hvars x (by simp)), rfl⟩
    | ih2 x u _ _ =>
      right; rw [Finset.mem_biUnion]
      refine ⟨x, Finset.mem_range.mpr (hvars x (by simp)),
        Finset.mem_image.mpr ⟨u, ih ?_ fun y hy ↦ hvars y (by simp [hy]), rfl⟩⟩
      rw [FreeSemigroup.length_mul, FreeSemigroup.length_of] at hlen; omega

/-- Any `F`-submodule of `NonUnitalFreeAlgebra F ℕ` bounded in degree (`≤ m`) and variables
(`< n`) over a Noetherian commutative ring `F` is finitely generated as an `F`-submodule. -/
theorem fg_submodule_of_deg_le_varsBelow {F : Type*} [CommRing F] [IsNoetherianRing F]
    {n m : ℕ} (V : Submodule F (NonUnitalFreeAlgebra F ℕ))
    (hdeg : ∀ f ∈ V, ∀ w : FreeSemigroup ℕ, m < w.length → f.coeff w = 0)
    (hvars : ∀ f ∈ V, f ∈ varsBelow F n) : V.FG := by
  classical
  let B : Finset (NonUnitalFreeAlgebra F ℕ) :=
    (boundedWords n m).image fun w ↦ MonoidAlgebra.single w 1
  refine Submodule.FG.of_le (Submodule.fg_span B.finite_toSet) fun f hf ↦ ?_
  rw [eq_sum_single f]; refine Submodule.sum_mem _ fun w hw ↦ ?_
  rw [single_eq_smul]; refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  rw [Finset.mem_coe, Finset.mem_image]
  exact ⟨w, mem_boundedWords_of_length_le
    (not_lt.mp fun hlt ↦ (Finsupp.mem_support_iff.mp hw) (hdeg f hf w hlt))
    (hvars f hf w (Finsupp.mem_support_iff.mp hw)), rfl⟩

/-- Over any Noetherian commutative ring `F`, every `NonUnitalTIdeal F ℕ` containing
`commutatorDeg F n` for some `2 ≤ n` is finitely generated as a `NonUnitalTIdeal`. -/
theorem nonUnitalTIdeal_fg_of_commutatorDeg_subset {F : Type*} [CommRing F]
    [IsNoetherianRing F] {I : NonUnitalTIdeal F ℕ} {n : ℕ} (hn : 2 ≤ n)
    (hCn : (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ⊆ I) :
    ∃ s : Finset (NonUnitalFreeAlgebra F ℕ),
      I = nonUnitalTIdealSpan F (s : Set (NonUnitalFreeAlgebra F ℕ)) := by
  classical
  obtain ⟨s_ab, hs_ab, hgen⟩ := exists_finset_sIdealClosure_abelianizedIdeal I
  let VC : Submodule F (NonUnitalFreeAlgebra F ℕ) :=
    commutatorDeg F n ⊓ (varsBelow F n).toSubmodule
  obtain ⟨s_C, hs_C⟩ := fg_submodule_of_deg_le_varsBelow VC
    (fun f hf w hw ↦ (mem_commutatorDeg_iff.mp hf.1).2 w (Nat.ne_of_gt hw)) (fun _ hf ↦ hf.2)
  let ISub : Submodule F (NonUnitalFreeAlgebra F ℕ) :=
    { carrier := I, zero_mem' := I.zero_mem, add_mem' := fun ha hb ↦ I.add_mem ha hb,
      smul_mem' := fun c _ ha ↦ I.smul_mem c ha }
  let V0 : Submodule F (NonUnitalFreeAlgebra F ℕ) :=
    (ISub ⊓ degLtSubmodule F ℕ n) ⊓ (varsBelow F n).toSubmodule
  obtain ⟨s_0, hs_0⟩ := fg_submodule_of_deg_le_varsBelow V0
    (fun f hf w hw ↦ hf.1.2 w hw.le) (fun _ hf ↦ hf.2)
  let s : Finset (NonUnitalFreeAlgebra F ℕ) := s_ab ∪ s_C ∪ s_0
  have hspan_sub (V : Submodule F (NonUnitalFreeAlgebra F ℕ))
      (s₀ : Finset (NonUnitalFreeAlgebra F ℕ))
      (hs₀ : Submodule.span F (s₀ : Set (NonUnitalFreeAlgebra F ℕ)) = V) :
      (V : Set (NonUnitalFreeAlgebra F ℕ)) ⊆
        (nonUnitalTIdealSpan F (s₀ : Set (NonUnitalFreeAlgebra F ℕ)) : Set _) := by
    intro x hx; rw [← hs₀] at hx
    exact Submodule.span_induction (fun _ hy ↦ subset_nonUnitalTIdealSpan hy)
      (NonUnitalTIdeal.zero_mem _) (fun _ _ _ _ ha hb ↦ NonUnitalTIdeal.add_mem ha hb)
      (fun c _ _ ha ↦ (nonUnitalTIdealSpan F _).smul_mem c ha) hx
  refine ⟨s, le_antisymm (fun g hg ↦ ?_) ?_⟩
  · obtain ⟨f, hf_span, hgf_deg⟩ := exists_sub_deg_lt_of_sIdealClosure_abelianized hn hgen hg
    have hCn_le : nonUnitalTIdealSpan F (commutatorDeg F n : Set (NonUnitalFreeAlgebra F ℕ)) ≤
        nonUnitalTIdealSpan F (s_C : Set (NonUnitalFreeAlgebra F ℕ)) := by
      rw [nonUnitalTIdealSpan_commutatorDeg F hn,
        ← nonUnitalTIdealSpan_commutatorDeg_inter_varsBelow F hn, nonUnitalTIdealSpan_le_iff]
      exact hspan_sub VC s_C hs_C
    have hf_s : f ∈ nonUnitalTIdealSpan F (s : Set (NonUnitalFreeAlgebra F ℕ)) :=
      (nonUnitalTIdealSpan_le_iff.mpr (Set.union_subset
        (fun _ hx ↦ subset_nonUnitalTIdealSpan (by simp [s, hx]))
        (subset_nonUnitalTIdealSpan.trans
          (hCn_le.trans (nonUnitalTIdealSpan_mono fun _ hx ↦ by simp [s, hx]))))) hf_span
    have hgf_I : g - f ∈ I :=
      I.sub_mem hg ((nonUnitalTIdealSpan_le_iff.mpr (Set.union_subset hs_ab hCn)) hf_span)
    have hgf_s : g - f ∈ nonUnitalTIdealSpan F (s : Set (NonUnitalFreeAlgebra F ℕ)) :=
      nonUnitalTIdealSpan_mono (fun _ hx ↦ by simp [s, hx])
        ((nonUnitalTIdealSpan_le_iff.mpr (hspan_sub V0 s_0 hs_0))
          (nonUnitalTIdealSpan_mono
            (show (I : Set (NonUnitalFreeAlgebra F ℕ)) ∩
                ((degLtSubmodule F ℕ n : Set (NonUnitalFreeAlgebra F ℕ)) ∩
                  (varsBelow F n : Set (NonUnitalFreeAlgebra F ℕ))) ⊆ (V0 : Set _) from
              fun _ hx ↦ ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩)
            (mem_nonUnitalTIdealSpan_deg_lt_inter_varsBelow hgf_I hgf_deg)))
    exact add_sub_cancel f g ▸ NonUnitalTIdeal.add_mem hf_s hgf_s
  · rw [nonUnitalTIdealSpan_le_iff]; intro x hx
    simp only [s, Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx
    rcases hx with (hx | hx) | hx
    · exact hs_ab hx
    · exact hCn (hs_C ▸ Submodule.subset_span hx : x ∈ VC).1
    · exact (hs_0 ▸ Submodule.subset_span hx : x ∈ V0).1.1

/-- Over any field `F`, the $T_0$-ideal of identities of an eventually commutative degree-`n`
algebra `A` is finitely generated as a `NonUnitalTIdeal`. -/
theorem finite_generation_of_isEventuallyCommutativeDeg {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} (hA : IsEventuallyCommutativeDeg F A n) :
    ∃ s : Finset (NonUnitalFreeAlgebra F ℕ),
      ordinaryTIdeal_toNonUnitalTIdeal F A ℕ =
        nonUnitalTIdealSpan F (s : Set (NonUnitalFreeAlgebra F ℕ)) :=
  nonUnitalTIdeal_fg_of_commutatorDeg_subset (isEventuallyCommutativeDeg_le hA)
    ((isEventuallyCommutativeDeg_iff_commutatorDeg_subset
      (isEventuallyCommutativeDeg_le hA)).mp hA)

/-- **Main Finite Generation Theorem (`main.tex:667-672`, Specht property)**: over any field `F`,
the $T_0$-ideal of any eventually commutative `F`-algebra `A` is finitely generated. -/
theorem finite_generation_of_isEventuallyCommutative {F A : Type*} [Field F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    (hA : IsEventuallyCommutative F A) :
    ∃ s : Finset (NonUnitalFreeAlgebra F ℕ),
      ordinaryTIdeal_toNonUnitalTIdeal F A ℕ =
        nonUnitalTIdealSpan F (s : Set (NonUnitalFreeAlgebra F ℕ)) := by
  obtain ⟨_, hAn⟩ := isEventuallyCommutative_iff.mp hA
  exact finite_generation_of_isEventuallyCommutativeDeg hAn

private lemma word01_ne_word10 :
    listToWord [1, 0] (by simp) ≠ listToWord [0, 1] (by simp) :=
  mt (congrArg (fun w : FreeSemigroup ℕ ↦ w.toFreeMonoid.toList))
    (by simp [toList_listToWord])

/-- Non-vacuity witness: over any nontrivial commutative ring `F`, `[x₀, x₁] ∈ commutatorDeg F 2`
is nonzero. -/
theorem commutatorDeg_two_ne_bot {F : Type*} [CommRing F] [Nontrivial F] :
    commutatorDeg F 2 ≠ ⊥ := fun hbot ↦ by
  have hmem : elemComm F [] 0 1 [] ∈ commutatorDeg F 2 :=
    ⟨elemComm_mem_commutator F [] 0 1 [], elemComm_mem_homogeneousSubmodule F [] 0 1 []⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have hc := congrArg (fun p : NonUnitalFreeAlgebra F ℕ ↦
    p.coeff (listToWord [0, 1] (by simp))) hmem
  simp [elemComm, MonoidAlgebra.coeff_single, word01_ne_word10] at hc

/-- Non-vacuity: `FreeQuotient (commutatorGe F n)` is eventually commutative (`2 ≤ n`). -/
theorem isEventuallyCommutativeDeg_freeQuotient_commutatorGe {F : Type*} [CommRing F]
    {n : ℕ} (hn : 2 ≤ n) : IsEventuallyCommutativeDeg F (FreeQuotient (commutatorGe F n)) n :=
  (isEventuallyCommutativeDeg_iff_commutatorGe_le hn).mpr fun _ hf ↦
    mem_ordinaryTIdeal_toNonUnitalTIdeal_iff.mpr (satisfiesPoly_freeQuotient_iff.mpr hf)

/-- Non-vacuity: `FreeQuotient (commutatorGe F n)` (`3 ≤ n`) is non-commutative. -/
theorem freeQuotient_commutatorGe_noncomm {F : Type*} [CommRing F] [Nontrivial F]
    {n : ℕ} (hn : 3 ≤ n) :
    FreeQuotient.mkHom (commutatorGe F n) (NonUnitalFreeAlgebra.of 0) *
        FreeQuotient.mkHom (commutatorGe F n) (NonUnitalFreeAlgebra.of 1) ≠
      FreeQuotient.mkHom (commutatorGe F n) (NonUnitalFreeAlgebra.of 1) *
        FreeQuotient.mkHom (commutatorGe F n) (NonUnitalFreeAlgebra.of 0) := by
  intro h; rw [← map_mul, ← map_mul, FreeQuotient.mkHom_eq_iff, mem_commutatorGe_iff] at h
  have hlen : (listToWord [0, 1] (by simp)).length < n := by
    rw [← length_toList, toList_listToWord]; simp; omega
  have hc := h.2 (listToWord [0, 1] (by simp)) hlen
  rw [← elemComm_nil (F := F) 0 1, elemComm] at hc
  simp [MonoidAlgebra.coeff_single, word01_ne_word10] at hc

/-- Non-vacuity witness: over any field `F` and `3 ≤ n`, `FreeQuotient (commutatorGe F n)`
has finitely generated $T_0$-ideal. -/
theorem finite_generation_freeQuotient_witness {F : Type*} [Field F] {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : Finset (NonUnitalFreeAlgebra F ℕ),
      ordinaryTIdeal_toNonUnitalTIdeal F (FreeQuotient (commutatorGe F n)) ℕ =
        nonUnitalTIdealSpan F (s : Set (NonUnitalFreeAlgebra F ℕ)) :=
  finite_generation_of_isEventuallyCommutativeDeg
    (isEventuallyCommutativeDeg_freeQuotient_commutatorGe (by omega))

/-- Non-vacuity witness: `ordinaryTIdeal_toNonUnitalTIdeal ℚ ℚ ℕ` is finitely generated. -/
theorem finite_generation_rat_witness :
    ∃ s : Finset (NonUnitalFreeAlgebra ℚ ℕ),
      ordinaryTIdeal_toNonUnitalTIdeal ℚ ℚ ℕ =
        nonUnitalTIdealSpan ℚ (s : Set (NonUnitalFreeAlgebra ℚ ℕ)) :=
  finite_generation_of_isEventuallyCommutative isEventuallyCommutative_of_comm

end FiniteGeneration

end Papers.arxiv_2407_09666
