module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, "A Hopf algebra
   generalization of the symmetric functions in partially commutative variables",
   arXiv:2412.11013, https://arxiv.org/abs/2412.11013. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11013.ClassicalNSym
public import Papers.arxiv_2412_11013.PCSeries

/-!
# Classical Quasisymmetric Functions (`ClassicalQSym`), Hopf Duality, and Inclusion of `Sym`

Formalization of the classical quasisymmetric functions `ClassicalQSym` (`QSym`) over `ℚ`, the
monomial (`qsymM`) and fundamental (`qsymF`) bases and Möbius inversion, the dual Hopf pairing
`nsymQSymPairing` with `ClassicalNSym`, the quasishuffle commutative algebra and deconcatenation
coalgebra structures, the antipode formula `S^*(M_α) = (-1)^{ℓ(α)} ∑_{β^r ≥ α} M_β`, and the
injective Hopf inclusion `symInclude : Sym →ₐc[ℚ] ClassicalQSym` adjoint to `nsymChi` for Spencer
Daugherty's paper *A Hopf algebra generalization of the symmetric functions in partially
commutative variables* (`arXiv:2412.11013v1`).

## Main declarations

- **Wrapper, bases & Möbius inversion**: `ClassicalQSym`, `equivQSym`, `qsymM`, `qsymF`,
  `qsymCoeffM`, `qsymBasisM`, `qsymBasisF`, `qsymGrade`, `qsymF_eq_sum_refinements_qsymM`,
  `qsymM_eq_sum_refinements_qsymF`.
- **Pairing & Hopf structure**: `nsymQSymPairing`, `areDualBases_nsymH_qsymM`,
  `areDualBases_nsymR_qsymF`, `ClassicalQSym.instCommRing`, `ClassicalQSym.instAlgebraRat`,
  `qsymM_mul`, `instBialgebraClassicalQSym`, `comul_qsymM`, `counit_qsymM`,
  `instGradedAlgebraQsymGrade`, `instIsConnectedGradedClassicalQSym`,
  `instHopfAlgebraClassicalQSym`, `isBialgPairing_nsymQSymPairing`,
  `isHopfPairing_nsymQSymPairing`, `antipode_qsymM`.
- **Classical diagram inclusion**: `symInclude`, `symInclude_symM`,
  `isAdjoint_nsymChi_symInclude`, `symInclude_injective`.

## Source correspondence

- `arXiv:2412.11013v1`, Section 2.2–2.3 and Figure
  `\label{fig:alg_diag}`: `ClassicalQSym`, `qsymM`, `qsymF`, `qsymF_eq_sum_refinements_qsymM`,
  `qsymM_eq_sum_refinements_qsymF`, `qsymM_mul`, `comul_qsymM`, `counit_qsymM`, `antipode_qsymM`,
  `nsymQSymPairing`, `isHopfPairing_nsymQSymPairing`, `symInclude`,
  `isAdjoint_nsymChi_symInclude`, `symInclude_injective`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

open TensorProduct Coalgebra Bialgebra Finset
open scoped Coalgebra

/-! ### Part 1: Raw Quasishuffle Algebra on `NSym.QSym ℚ` and `ClassicalQSym` Wrapper -/

section RawQuasishuffle

/-- Positive natural number size of a nonempty word over `Unit`. -/
def wordSizePNat (w : NonemptyWord Unit) : ℕ+ := ⟨w.size, w.size_pos⟩

/-- Canonical equivalence between strong compositions and sentences over `Unit`. -/
def compEquivSentenceUnit : List ℕ+ ≃ Sentence Unit where
  toFun α := α.map fun a ↦ NonemptyWord.replicate () a.val a.pos
  invFun I := I.map wordSizePNat
  left_inv α := by
    induction α with
    | nil => rfl
    | cons a α ih =>
      dsimp only at ih ⊢; rw [List.map_cons, List.map_cons, ih]
      exact congrArg (· :: α) (PNat.eq (NonemptyWord.size_replicate () a.val a.pos))
  right_inv I := by
    induction I with
    | nil => rfl
    | cons w I ih =>
      dsimp only at ih ⊢; rw [List.map_cons, List.map_cons, ih]
      exact congrArg (· :: I)
        (NonemptyWord.size_injective (NonemptyWord.size_replicate () w.size w.size_pos))

@[simp] theorem compEquivSentenceUnit_nil : compEquivSentenceUnit [] = [] := rfl
@[simp] theorem compEquivSentenceUnit_cons (a : ℕ+) (α : List ℕ+) :
    compEquivSentenceUnit (a :: α) =
      NonemptyWord.replicate () a.val a.pos :: compEquivSentenceUnit α := rfl
@[simp] theorem compEquivSentenceUnit_size (α : List ℕ+) :
    (compEquivSentenceUnit α).size = NSym.compWeight α := by
  induction α with | nil => simp | cons a α ih => simp [Sentence.size_cons, ih]
@[simp] theorem compEquivSentenceUnit_reverse (α : List ℕ+) :
    compEquivSentenceUnit α.reverse = (compEquivSentenceUnit α).reverse := by
  simp [compEquivSentenceUnit, List.map_reverse, Sentence.reverse_def]

private lemma word_replicate_unit_append (b c : ℕ+) :
    NonemptyWord.replicate () b.val b.pos ++ NonemptyWord.replicate () c.val c.pos =
      NonemptyWord.replicate () (b + c).val (b + c).pos := by
  apply NonemptyWord.size_injective
  simp

private lemma word_replicate_unit_eq_iff (b c : ℕ+) :
    NonemptyWord.replicate () b.val b.pos = NonemptyWord.replicate () c.val c.pos ↔ b = c := by
  constructor
  · intro h
    have hs := congrArg NonemptyWord.size h
    simp only [NonemptyWord.size_replicate] at hs
    exact PNat.eq hs
  · rintro rfl; rfl

/-- Raw quasishuffle bilinear product on `NSym.QSym ℚ` (used to construct `CommRing ClassicalQSym`
cleanly with zero `AddCommMonoid`/`Module` diamonds). -/
noncomputable def qsymMulRaw : NSym.QSym ℚ →ₗ[ℚ] NSym.QSym ℚ →ₗ[ℚ] NSym.QSym ℚ :=
  (NSym.basisM ℚ).constr ℚ fun β ↦
    (NSym.basisM ℚ).constr ℚ fun γ ↦
      ((Sentence.quasishuffle (compEquivSentenceUnit β) (compEquivSentenceUnit γ)).map
        fun K ↦ NSym.monomialQSym (R := ℚ) (compEquivSentenceUnit.symm K)).sum

/-- Raw multiplicative unit `M_{[]}` in `NSym.QSym ℚ`. -/
noncomputable def qsymOneRaw : NSym.QSym ℚ := NSym.monomialQSym []

/-- Raw pairing `ClassicalNSym × NSym.QSym ℚ → ℚ` used to prove ring axioms for `qsymMulRaw`. -/
noncomputable def rawNSymQSymPairing : ClassicalNSym →ₗ[ℚ] NSym.QSym ℚ →ₗ[ℚ] ℚ :=
  (NSym.nsymQSymPairing (R := ℚ)).comp equivNSym.toLinearMap

private lemma multiset_sum_ite_eq_count {α : Type*} [DecidableEq α]
    (M : Multiset α) (x : α) :
    (M.map fun K ↦ if x = K then (1 : ℚ) else 0).sum = (M.count x : ℚ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih]
    by_cases hxa : x = a
    · subst hxa; simp [add_comm]
    · simp [hxa]

private lemma multiset_count_map_cons {α : Type*} [DecidableEq α]
    (x u : α) (K : List α) (M : Multiset (List α)) :
    (M.map (x :: ·)).count (u :: K) = if x = u then M.count K else 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.count_cons, ih]
    by_cases hxu : x = u
    · subst hxu; simp
    · simp [hxu, Ne.symm hxu]

private lemma multiset_count_map_cons_nil {α : Type*} [DecidableEq α]
    (x : α) (M : Multiset (List α)) :
    (M.map (x :: ·)).count [] = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons _ _ ih => simp

private lemma quasishuffle_count_nil_left {I J : Sentence Unit} :
    (Sentence.quasishuffle I J).count [] = if I = [] ∧ J = [] then 1 else 0 := by
  cases I with
  | nil =>
    cases J with
    | nil => simp
    | cons v J => simp [List.cons_ne_nil]
  | cons x I =>
    cases J with
    | nil => simp [List.cons_ne_nil]
    | cons v J =>
      rw [Sentence.quasishuffle_cons_cons, Multiset.count_add, Multiset.count_add,
        multiset_count_map_cons_nil, multiset_count_map_cons_nil, multiset_count_map_cons_nil]
      simp

private lemma quasishuffle_count_cons_cons (w v u : NonemptyWord Unit) (I J K : Sentence Unit) :
    (Sentence.quasishuffle (w :: I) (v :: J)).count (u :: K) =
      (if w = u then (Sentence.quasishuffle I (v :: J)).count K else 0) +
      (if v = u then (Sentence.quasishuffle (w :: I) J).count K else 0) +
      (if w ++ v = u then (Sentence.quasishuffle I J).count K else 0) := by
  rw [Sentence.quasishuffle_cons_cons, Multiset.count_add, Multiset.count_add,
    multiset_count_map_cons, multiset_count_map_cons, multiset_count_map_cons]

private lemma rawPairing_nsymH_qsymMulRaw (α β γ : List ℕ+) :
    rawNSymQSymPairing (nsymH α) (qsymMulRaw (NSym.monomialQSym β) (NSym.monomialQSym γ)) =
      ((Sentence.quasishuffle (compEquivSentenceUnit β) (compEquivSentenceUnit γ)).count
        (compEquivSentenceUnit α) : ℚ) := by
  have hM : ∀ δ : List ℕ+, (NSym.basisM ℚ) δ = NSym.monomialQSym δ := fun δ ↦ by simp
  rw [← hM β, ← hM γ, qsymMulRaw, Module.Basis.constr_basis, Module.Basis.constr_basis,
    map_multiset_sum, Multiset.map_map]
  have heq : (rawNSymQSymPairing (nsymH α) ∘
        fun K ↦ NSym.monomialQSym (R := ℚ) (compEquivSentenceUnit.symm K)) =
      fun K ↦ if compEquivSentenceUnit α = K then (1 : ℚ) else 0 := by
    funext K
    change NSym.nsymQSymPairing (NSym.HBasis α)
        (NSym.monomialQSym (compEquivSentenceUnit.symm K)) = _
    rw [NSym.nsymQSymPairing_HBasis_monomialQSym]
    exact if_congr (Equiv.eq_symm_apply compEquivSentenceUnit) rfl rfl
  rw [heq]
  exact multiset_sum_ite_eq_count _ _

private noncomputable def headDropRaw (i : ℕ) : NSym.QSym ℚ →ₗ[ℚ] NSym.QSym ℚ :=
  (NSym.basisM ℚ).constr ℚ fun β ↦
    if i = 0 then NSym.monomialQSym β
    else match β with
      | [] => 0
      | b :: β' => if b.val = i then NSym.monomialQSym β' else 0

@[simp] private lemma headDropRaw_zero (y : NSym.QSym ℚ) : headDropRaw 0 y = y := by
  have hlin : headDropRaw 0 = LinearMap.id := (NSym.basisM ℚ).ext fun β ↦ by
    rw [headDropRaw, Module.Basis.constr_basis]; simp
  rw [hlin, LinearMap.id_apply]

@[simp] private lemma headDropRaw_succ_nil (k : ℕ) :
    headDropRaw (k + 1) (NSym.monomialQSym []) = 0 := by
  have hM : (NSym.basisM ℚ) [] = NSym.monomialQSym [] := by simp
  rw [← hM, headDropRaw, Module.Basis.constr_basis]; simp

@[simp] private lemma headDropRaw_succ_cons (k : ℕ) (b : ℕ+) (β' : List ℕ+) :
    headDropRaw (k + 1) (NSym.monomialQSym (b :: β')) =
      if b.val = k + 1 then NSym.monomialQSym β' else 0 := by
  have hM : (NSym.basisM ℚ) (b :: β') = NSym.monomialQSym (b :: β') := by simp
  rw [← hM, headDropRaw, Module.Basis.constr_basis]; simp

private lemma headDropRaw_pnat_cons (a b : ℕ+) (β' : List ℕ+) :
    headDropRaw a.val (NSym.monomialQSym (b :: β')) =
      if b = a then NSym.monomialQSym β' else 0 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero a.ne_zero
  rw [hk, headDropRaw_succ_cons]
  exact if_congr (by constructor <;> intro h <;> [exact PNat.eq (h.trans hk.symm);
    exact (congrArg PNat.val h).trans hk]) rfl rfl

private lemma rawPairing_nsymHGen_mul (i : ℕ) (x : ClassicalNSym) (y : NSym.QSym ℚ) :
    rawNSymQSymPairing (nsymHGen i * x) y = rawNSymQSymPairing x (headDropRaw i y) := by
  have hlin : (rawNSymQSymPairing.comp (LinearMap.mul ℚ ClassicalNSym (nsymHGen i))) =
      rawNSymQSymPairing.compl₂ (headDropRaw i) := by
    refine nsymBasisH.ext fun δ ↦ (NSym.basisM ℚ).ext fun β ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.mul_apply', LinearMap.compl₂_apply,
      nsymBasisH_apply, NSym.basisM_apply]
    cases i with
    | zero => simp
    | succ k =>
      let a : ℕ+ := ⟨k + 1, Nat.succ_pos k⟩
      have ha : nsymHGen (k + 1) = nsymH [a] := nsymHGen_succ k
      rw [ha, nsymH_mul, List.singleton_append]
      change NSym.nsymQSymPairing (NSym.HBasis (a :: δ)) (NSym.monomialQSym β) =
        NSym.nsymQSymPairing (NSym.HBasis δ) (headDropRaw (k + 1) (NSym.monomialQSym β))
      rw [NSym.nsymQSymPairing_HBasis_monomialQSym]
      cases β with
      | nil => simp
      | cons b β' =>
        rw [headDropRaw_succ_cons]
        by_cases hba : b.val = k + 1
        · have hb_eq : b = a := PNat.eq hba
          subst hb_eq
          rw [ite_eq_left hba]
          simp
        · have hne : a ≠ b := fun h ↦ hba (congrArg PNat.val h.symm)
          simp [hba, hne]
  exact LinearMap.congr_fun₂ hlin x y

private lemma rawTensorPairing_nsymHGen_tmul_mul (i j : ℕ)
    (z : ClassicalNSym ⊗[ℚ] ClassicalNSym) (y₁ y₂ : NSym.QSym ℚ) :
    tensorPairing rawNSymQSymPairing ((nsymHGen i ⊗ₜ[ℚ] nsymHGen j) * z) (y₁ ⊗ₜ[ℚ] y₂) =
      tensorPairing rawNSymQSymPairing z (headDropRaw i y₁ ⊗ₜ[ℚ] headDropRaw j y₂) := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
    rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hz₁, hz₂]
  | tmul u v =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, tensorPairing_tmul, tensorPairing_tmul,
      rawPairing_nsymHGen_mul, rawPairing_nsymHGen_mul]

private lemma rawTensorPairing_comul_nsymH (α β γ : List ℕ+) :
    tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (nsymH α))
        (NSym.monomialQSym β ⊗ₜ[ℚ] NSym.monomialQSym γ) =
      ((Sentence.quasishuffle (compEquivSentenceUnit β) (compEquivSentenceUnit γ)).count
        (compEquivSentenceUnit α) : ℚ) := by
  induction α generalizing β γ with
  | nil =>
    rw [nsymH_nil, Bialgebra.comul_one, Algebra.TensorProduct.one_def, tensorPairing_tmul,
      ← nsymH_nil]
    change NSym.nsymQSymPairing (NSym.HBasis []) (NSym.monomialQSym β) *
        NSym.nsymQSymPairing (NSym.HBasis []) (NSym.monomialQSym γ) = _
    rw [NSym.nsymQSymPairing_HBasis_monomialQSym, NSym.nsymQSymPairing_HBasis_monomialQSym,
      compEquivSentenceUnit_nil, quasishuffle_count_nil_left]
    cases β <;> cases γ <;> simp
  | cons a α ih =>
    have hcomul : Coalgebra.comul (R := ℚ) (nsymH (a :: α)) =
        (∑ p ∈ Finset.antidiagonal a.val, nsymHGen p.1 ⊗ₜ[ℚ] nsymHGen p.2) *
          Coalgebra.comul (R := ℚ) (nsymH α) := by
      rw [← comul_nsymHGen a.val, nsymHGen_pnat a, ← Bialgebra.comul_mul, nsymH_mul,
        List.singleton_append]
    rw [hcomul, Finset.sum_mul, map_sum, LinearMap.sum_apply]
    simp_rw [rawTensorPairing_nsymHGen_tmul_mul]
    cases β with
    | nil =>
      cases γ with
      | nil =>
        have hzero : ∀ p ∈ Finset.antidiagonal a.val,
            tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (nsymH α))
              (headDropRaw p.1 (NSym.monomialQSym []) ⊗ₜ[ℚ]
                headDropRaw p.2 (NSym.monomialQSym [])) = 0 := by
          intro p hp
          have hps : p.1 + p.2 = a.val := Finset.mem_antidiagonal.mp hp
          have hpos : 0 < p.1 ∨ 0 < p.2 := by have := a.pos; omega
          rcases hpos with h1 | h2
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h1.ne'
            rw [hk, headDropRaw_succ_nil, TensorProduct.zero_tmul, map_zero]
          · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h2.ne'
            rw [hk, headDropRaw_succ_nil, TensorProduct.tmul_zero, map_zero]
        rw [Finset.sum_eq_zero hzero, compEquivSentenceUnit_nil, Sentence.quasishuffle_nil_left,
          compEquivSentenceUnit_cons]
        simp
      | cons c γ' =>
        rw [Finset.sum_eq_single (0, a.val)]
        · rw [headDropRaw_zero, headDropRaw_pnat_cons, compEquivSentenceUnit_nil,
            compEquivSentenceUnit_cons, Sentence.quasishuffle_nil_left, compEquivSentenceUnit_cons]
          by_cases hca : c = a
          · subst hca
            rw [ite_eq_left rfl, ih [] γ', compEquivSentenceUnit_nil,
              Sentence.quasishuffle_nil_left]
            simp [Multiset.count_singleton]
          · rw [ite_eq_right hca, TensorProduct.tmul_zero, map_zero]
            have hne : NonemptyWord.replicate () a.val a.pos ≠
                NonemptyWord.replicate () c.val c.pos :=
              fun heq ↦ hca ((word_replicate_unit_eq_iff a c).mp heq).symm
            simp [hne]
        · intro p hp hne
          have hps : p.1 + p.2 = a.val := Finset.mem_antidiagonal.mp hp
          have hp1 : 0 < p.1 := by
            by_contra h0
            exact hne (Prod.ext (by omega) (by omega))
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp1.ne'
          rw [hk, headDropRaw_succ_nil, TensorProduct.zero_tmul, map_zero]
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (zero_add a.val)) hnot
    | cons b β' =>
      cases γ with
      | nil =>
        rw [Finset.sum_eq_single (a.val, 0)]
        · rw [headDropRaw_zero, headDropRaw_pnat_cons, compEquivSentenceUnit_nil,
            compEquivSentenceUnit_cons, Sentence.quasishuffle_nil_right,
            compEquivSentenceUnit_cons]
          by_cases hba : b = a
          · subst hba
            rw [ite_eq_left rfl, ih β' [], compEquivSentenceUnit_nil,
              Sentence.quasishuffle_nil_right]
            simp [Multiset.count_singleton]
          · rw [ite_eq_right hba, TensorProduct.zero_tmul, map_zero]
            have hne : NonemptyWord.replicate () a.val a.pos ≠
                NonemptyWord.replicate () b.val b.pos :=
              fun heq ↦ hba ((word_replicate_unit_eq_iff a b).mp heq).symm
            simp [hne]
        · intro p hp hne
          have hps : p.1 + p.2 = a.val := Finset.mem_antidiagonal.mp hp
          have hp2 : 0 < p.2 := by
            by_contra h0
            exact hne (Prod.ext (by omega) (by omega))
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hp2.ne'
          rw [hk, headDropRaw_succ_nil, TensorProduct.tmul_zero, map_zero]
        · intro hnot
          exact absurd (Finset.mem_antidiagonal.mpr (add_zero a.val)) hnot
      | cons c γ' =>
        rw [compEquivSentenceUnit_cons, compEquivSentenceUnit_cons, compEquivSentenceUnit_cons,
          quasishuffle_count_cons_cons, word_replicate_unit_append]
        simp only [word_replicate_unit_eq_iff]
        have hzero : ∀ p ∈ Finset.antidiagonal a.val,
            p ≠ (0, a.val) → p ≠ (a.val, 0) → p ≠ (b.val, c.val) →
            tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (nsymH α))
              (headDropRaw p.1 (NSym.monomialQSym (b :: β')) ⊗ₜ[ℚ]
                headDropRaw p.2 (NSym.monomialQSym (c :: γ'))) = 0 := by
          intro p hp hp1 hp2 hp3
          have hps : p.1 + p.2 = a.val := Finset.mem_antidiagonal.mp hp
          by_cases h01 : p.1 = 0
          · exact absurd (Prod.ext h01 (by omega)) hp1
          · by_cases h02 : p.2 = 0
            · exact absurd (Prod.ext (by omega) h02) hp2
            · obtain ⟨k1, hk1⟩ := Nat.exists_eq_succ_of_ne_zero h01
              obtain ⟨k2, hk2⟩ := Nat.exists_eq_succ_of_ne_zero h02
              rw [hk1, hk2, headDropRaw_succ_cons, headDropRaw_succ_cons]
              by_cases hb1 : b.val = k1 + 1
              · have hc2 : c.val ≠ k2 + 1 := fun h ↦ hp3 (Prod.ext (hk1.trans hb1.symm)
                  (hk2.trans h.symm))
                rw [ite_eq_right hc2, TensorProduct.tmul_zero, map_zero]
              · rw [ite_eq_right hb1, TensorProduct.zero_tmul, map_zero]
        have h1 : tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (nsymH α))
            (headDropRaw a.val (NSym.monomialQSym (b :: β')) ⊗ₜ[ℚ]
              headDropRaw 0 (NSym.monomialQSym (c :: γ'))) =
            if b = a then ((Sentence.quasishuffle (compEquivSentenceUnit β')
              (compEquivSentenceUnit (c :: γ'))).count (compEquivSentenceUnit α) : ℚ)
            else 0 := by
          rw [headDropRaw_zero, headDropRaw_pnat_cons]
          by_cases hba : b = a
          · rw [ite_eq_left hba, ite_eq_left hba, ih β' (c :: γ')]
          · simp [hba]
        have h2 : tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (nsymH α))
            (headDropRaw 0 (NSym.monomialQSym (b :: β')) ⊗ₜ[ℚ]
              headDropRaw a.val (NSym.monomialQSym (c :: γ'))) =
            if c = a then ((Sentence.quasishuffle (compEquivSentenceUnit (b :: β'))
              (compEquivSentenceUnit γ')).count (compEquivSentenceUnit α) : ℚ)
            else 0 := by
          rw [headDropRaw_zero, headDropRaw_pnat_cons]
          by_cases hca : c = a
          · rw [ite_eq_left hca, ite_eq_left hca, ih (b :: β') γ']
          · simp [hca]
        have hd12 : (0, a.val) ≠ (a.val, 0) := fun h ↦ a.ne_zero (congrArg Prod.fst h).symm
        by_cases hbc : b + c = a
        · have hmem3 : (b.val, c.val) ∈ Finset.antidiagonal a.val :=
            Finset.mem_antidiagonal.mpr (congrArg PNat.val hbc)
          have hd13 : (0, a.val) ≠ (b.val, c.val) := fun h ↦ b.ne_zero (congrArg Prod.fst h).symm
          have hd23 : (a.val, 0) ≠ (b.val, c.val) := fun h ↦ c.ne_zero (congrArg Prod.snd h).symm
          have hsub : {(0, a.val), (a.val, 0), (b.val, c.val)} ⊆ Finset.antidiagonal a.val := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl | rfl
            · exact Finset.mem_antidiagonal.mpr (zero_add a.val)
            · exact Finset.mem_antidiagonal.mpr (add_zero a.val)
            · exact hmem3
          rw [← Finset.sum_subset hsub (fun p hp hnot ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hzero p hp hnot.1 hnot.2.1 hnot.2.2)]
          rw [Finset.sum_insert (by simp [hd12, hd13]),
            Finset.sum_insert (by simp [hd23]), Finset.sum_singleton]
          have h3' : tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (nsymH α))
              (headDropRaw b.val (NSym.monomialQSym (b :: β')) ⊗ₜ[ℚ]
                headDropRaw c.val (NSym.monomialQSym (c :: γ'))) =
              ((Sentence.quasishuffle (compEquivSentenceUnit β')
                (compEquivSentenceUnit γ')).count (compEquivSentenceUnit α) : ℚ) := by
            rw [headDropRaw_pnat_cons, headDropRaw_pnat_cons, ite_eq_left rfl, ite_eq_left rfl,
              ih β' γ']
          rw [h1, h2, h3', ite_eq_left hbc, ← compEquivSentenceUnit_cons c γ',
            ← compEquivSentenceUnit_cons b β']
          push_cast
          ring
        · have hsub : {(0, a.val), (a.val, 0)} ⊆ Finset.antidiagonal a.val := by
            intro p hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hp
            rcases hp with rfl | rfl
            · exact Finset.mem_antidiagonal.mpr (zero_add a.val)
            · exact Finset.mem_antidiagonal.mpr (add_zero a.val)
          rw [← Finset.sum_subset hsub (fun p hp hnot ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            refine hzero p hp hnot.1 hnot.2 fun hEq ↦ hbc (PNat.eq ?_)
            have hps := Finset.mem_antidiagonal.mp hp
            rw [hEq] at hps
            exact hps)]
          rw [Finset.sum_insert (by simp [hd12]), Finset.sum_singleton, h1, h2, ite_eq_right hbc,
            ← compEquivSentenceUnit_cons c γ', ← compEquivSentenceUnit_cons b β']
          push_cast
          ring

private lemma rawPairing_qsymMulRaw (x : ClassicalNSym) (y z : NSym.QSym ℚ) :
    rawNSymQSymPairing x (qsymMulRaw y z) =
      tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) x) (y ⊗ₜ[ℚ] z) := by
  let L : ClassicalNSym →ₗ[ℚ] NSym.QSym ℚ →ₗ[ℚ] NSym.QSym ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun x' ↦
        { toFun := fun y' ↦ (rawNSymQSymPairing x').comp (qsymMulRaw y')
          map_add' := fun y₁ y₂ ↦ by
            ext z'
            change rawNSymQSymPairing x' (qsymMulRaw (y₁ + y₂) _) =
              rawNSymQSymPairing x' (qsymMulRaw y₁ _) + rawNSymQSymPairing x' (qsymMulRaw y₂ _)
            rw [map_add, LinearMap.add_apply, map_add]
          map_smul' := fun q y₁ ↦ by
            ext z'
            change rawNSymQSymPairing x' (qsymMulRaw (q • y₁) _) =
              q * rawNSymQSymPairing x' (qsymMulRaw y₁ _)
            rw [map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul] }
      map_add' := fun x₁ x₂ ↦ by
        ext y' z'
        change rawNSymQSymPairing (x₁ + x₂) (qsymMulRaw _ _) =
          rawNSymQSymPairing x₁ (qsymMulRaw _ _) + rawNSymQSymPairing x₂ (qsymMulRaw _ _)
        rw [map_add, LinearMap.add_apply]
      map_smul' := fun q x₁ ↦ by
        ext y' z'
        change rawNSymQSymPairing (q • x₁) (qsymMulRaw _ _) =
          q * rawNSymQSymPairing x₁ (qsymMulRaw _ _)
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul] }
  let R : ClassicalNSym →ₗ[ℚ] NSym.QSym ℚ →ₗ[ℚ] NSym.QSym ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun x' ↦
        LinearMap.mk₂ ℚ
          (fun y' z' ↦
            tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) x') (y' ⊗ₜ[ℚ] z'))
          (fun y₁ y₂ z' ↦ by rw [TensorProduct.add_tmul, map_add])
          (fun q y₁ z' ↦ by rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul])
          (fun y' z₁ z₂ ↦ by rw [TensorProduct.tmul_add, map_add])
          (fun q y' z₁ ↦ by rw [TensorProduct.tmul_smul, map_smul])
      map_add' := fun x₁ x₂ ↦ by
        ext y' z'
        change tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (x₁ + x₂)) _ =
          tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) x₁) _ +
            tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) x₂) _
        rw [map_add, map_add, LinearMap.add_apply]
      map_smul' := fun q x₁ ↦ by
        ext y' z'
        change tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (q • x₁)) _ =
          q * tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) x₁) _
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] }
  have hLR : L = R :=
    nsymBasisH.ext fun α ↦ (NSym.basisM ℚ).ext fun β ↦ (NSym.basisM ℚ).ext fun γ ↦ by
      change rawNSymQSymPairing (nsymBasisH α)
          (qsymMulRaw ((NSym.basisM ℚ) β) ((NSym.basisM ℚ) γ)) =
        tensorPairing rawNSymQSymPairing (Coalgebra.comul (R := ℚ) (nsymBasisH α))
          ((NSym.basisM ℚ) β ⊗ₜ[ℚ] (NSym.basisM ℚ) γ)
      rw [nsymBasisH_apply, NSym.basisM_apply, NSym.basisM_apply,
        rawPairing_nsymH_qsymMulRaw, rawTensorPairing_comul_nsymH]
  exact DFunLike.congr_fun (DFunLike.congr_fun (DFunLike.congr_fun hLR x) y) z

private lemma rawPairing_qsymOneRaw (x : ClassicalNSym) :
    rawNSymQSymPairing x qsymOneRaw = Coalgebra.counit (R := ℚ) x := by
  have hlin : rawNSymQSymPairing.flip qsymOneRaw = Coalgebra.counit (R := ℚ) :=
    nsymBasisH.ext fun α ↦ by
      simp [rawNSymQSymPairing, qsymOneRaw]
  exact DFunLike.congr_fun hlin x

private noncomputable def rawTensorPairing3R :
    (ClassicalNSym ⊗[ℚ] (ClassicalNSym ⊗[ℚ] ClassicalNSym)) →ₗ[ℚ]
      NSym.QSym ℚ →ₗ[ℚ] NSym.QSym ℚ →ₗ[ℚ] NSym.QSym ℚ →ₗ[ℚ] ℚ :=
  TensorProduct.lift <| LinearMap.mk₂ ℚ
    (fun u v ↦
      { toFun := fun a ↦
          LinearMap.mk₂ ℚ
            (fun b c ↦ rawNSymQSymPairing u a * tensorPairing rawNSymQSymPairing v (b ⊗ₜ[ℚ] c))
            (fun b₁ b₂ c ↦ by rw [TensorProduct.add_tmul, map_add, mul_add])
            (fun q b c ↦ by
              rw [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, smul_eq_mul,
                smul_eq_mul, mul_left_comm])
            (fun b c₁ c₂ ↦ by rw [TensorProduct.tmul_add, map_add, mul_add])
            (fun q b c ↦ by
              rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_left_comm])
        map_add' := fun a₁ a₂ ↦ by
          ext b c
          change rawNSymQSymPairing u (a₁ + a₂) * _ =
            rawNSymQSymPairing u a₁ * _ + rawNSymQSymPairing u a₂ * _
          rw [map_add, add_mul]
        map_smul' := fun q a ↦ by
          ext b c
          change rawNSymQSymPairing u (q • a) * _ = q * (rawNSymQSymPairing u a * _)
          rw [map_smul, smul_eq_mul, mul_assoc] })
    (fun u₁ u₂ v ↦ by
      ext a b c
      change rawNSymQSymPairing (u₁ + u₂) _ * _ =
        rawNSymQSymPairing u₁ _ * _ + rawNSymQSymPairing u₂ _ * _
      rw [map_add, LinearMap.add_apply, add_mul])
    (fun q u v ↦ by
      ext a b c
      change rawNSymQSymPairing (q • u) _ * _ = q * (rawNSymQSymPairing u _ * _)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc])
    (fun u v₁ v₂ ↦ by
      ext a b c
      change rawNSymQSymPairing u _ * tensorPairing rawNSymQSymPairing (v₁ + v₂) _ =
        rawNSymQSymPairing u _ * tensorPairing rawNSymQSymPairing v₁ _ +
          rawNSymQSymPairing u _ * tensorPairing rawNSymQSymPairing v₂ _
      rw [map_add, LinearMap.add_apply, mul_add])
    (fun q u v ↦ by
      ext a b c
      change rawNSymQSymPairing u _ * tensorPairing rawNSymQSymPairing (q • v) _ =
        q * (rawNSymQSymPairing u _ * tensorPairing rawNSymQSymPairing v _)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm])

@[simp] private lemma rawTensorPairing3R_tmul (u v w : ClassicalNSym) (a b c : NSym.QSym ℚ) :
    rawTensorPairing3R (u ⊗ₜ[ℚ] (v ⊗ₜ[ℚ] w)) a b c =
      rawNSymQSymPairing u a * rawNSymQSymPairing v b * rawNSymQSymPairing w c := by
  change rawNSymQSymPairing u a * tensorPairing rawNSymQSymPairing (v ⊗ₜ[ℚ] w) (b ⊗ₜ[ℚ] c) = _
  rw [tensorPairing_tmul, mul_assoc]

private lemma rawTensorPairing_qsymMulRaw_left (z : ClassicalNSym ⊗[ℚ] ClassicalNSym)
    (a b c : NSym.QSym ℚ) :
    tensorPairing rawNSymQSymPairing z (qsymMulRaw a b ⊗ₜ[ℚ] c) =
      rawTensorPairing3R
        ((TensorProduct.assoc ℚ ClassicalNSym ClassicalNSym ClassicalNSym)
          (TensorProduct.map (Coalgebra.comul (R := ℚ)) LinearMap.id z))
        a b c := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
    rw [map_add, map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.add_apply, hz₁, hz₂]
  | tmul u v =>
    rw [tensorPairing_tmul, rawPairing_qsymMulRaw, TensorProduct.map_tmul, LinearMap.id_apply]
    induction Coalgebra.comul (R := ℚ) u using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, LinearMap.add_apply, add_mul, ht₁, ht₂, TensorProduct.add_tmul, map_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply]
    | tmul u₁ u₂ => simp

private lemma rawTensorPairing_qsymMulRaw_right (z : ClassicalNSym ⊗[ℚ] ClassicalNSym)
    (a b c : NSym.QSym ℚ) :
    tensorPairing rawNSymQSymPairing z (a ⊗ₜ[ℚ] qsymMulRaw b c) =
      rawTensorPairing3R
        (TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℚ)) z) a b c := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.add_apply, hz₁, hz₂]
  | tmul u v =>
    rw [tensorPairing_tmul, rawPairing_qsymMulRaw, TensorProduct.map_tmul, LinearMap.id_apply]
    induction Coalgebra.comul (R := ℚ) v using TensorProduct.inductionOn with
    | add t₁ t₂ ht₁ ht₂ =>
      rw [map_add, LinearMap.add_apply, mul_add, ht₁, ht₂, TensorProduct.tmul_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply]
    | tmul v₁ v₂ => simp [mul_assoc]

theorem qsymMulRaw_one_mul (y : NSym.QSym ℚ) : qsymMulRaw qsymOneRaw y = y := by
  apply NSym.ext_pairing_right
  intro f
  change rawNSymQSymPairing ⟨f⟩ (qsymMulRaw qsymOneRaw y) = rawNSymQSymPairing ⟨f⟩ y
  rw [rawPairing_qsymMulRaw]
  have h1 : ∀ z : ClassicalNSym ⊗[ℚ] ClassicalNSym,
      tensorPairing rawNSymQSymPairing z (qsymOneRaw ⊗ₜ[ℚ] y) =
        rawNSymQSymPairing ((TensorProduct.lid ℚ ClassicalNSym)
          ((Coalgebra.counit (R := ℚ)).rTensor ClassicalNSym z)) y := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, LinearMap.add_apply, hz₁, hz₂, map_add, map_add, map_add, LinearMap.add_apply]
    | tmul u v =>
      simp [rawPairing_qsymOneRaw]
  rw [h1, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

theorem qsymMulRaw_mul_one (y : NSym.QSym ℚ) : qsymMulRaw y qsymOneRaw = y := by
  apply NSym.ext_pairing_right
  intro f
  change rawNSymQSymPairing ⟨f⟩ (qsymMulRaw y qsymOneRaw) = rawNSymQSymPairing ⟨f⟩ y
  rw [rawPairing_qsymMulRaw]
  have h1 : ∀ z : ClassicalNSym ⊗[ℚ] ClassicalNSym,
      tensorPairing rawNSymQSymPairing z (y ⊗ₜ[ℚ] qsymOneRaw) =
        rawNSymQSymPairing ((TensorProduct.rid ℚ ClassicalNSym)
          ((Coalgebra.counit (R := ℚ)).lTensor ClassicalNSym z)) y := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, LinearMap.add_apply, hz₁, hz₂, map_add, map_add, map_add, LinearMap.add_apply]
    | tmul u v =>
      simp [rawPairing_qsymOneRaw, mul_comm]
  rw [h1, Coalgebra.lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

theorem qsymMulRaw_assoc (a b c : NSym.QSym ℚ) :
    qsymMulRaw (qsymMulRaw a b) c = qsymMulRaw a (qsymMulRaw b c) := by
  apply NSym.ext_pairing_right
  intro f
  change rawNSymQSymPairing ⟨f⟩ (qsymMulRaw (qsymMulRaw a b) c) =
    rawNSymQSymPairing ⟨f⟩ (qsymMulRaw a (qsymMulRaw b c))
  rw [rawPairing_qsymMulRaw, rawPairing_qsymMulRaw,
    rawTensorPairing_qsymMulRaw_left, rawTensorPairing_qsymMulRaw_right]
  have hcoassoc :
      (TensorProduct.assoc ℚ ClassicalNSym ClassicalNSym ClassicalNSym)
          (TensorProduct.map (Coalgebra.comul (R := ℚ)) LinearMap.id
            (Coalgebra.comul (R := ℚ) (⟨f⟩ : ClassicalNSym))) =
        TensorProduct.map LinearMap.id (Coalgebra.comul (R := ℚ))
          (Coalgebra.comul (R := ℚ) (⟨f⟩ : ClassicalNSym)) := by
    have h := Coalgebra.coassoc_apply (R := ℚ) (⟨f⟩ : ClassicalNSym)
    simpa [LinearMap.rTensor_def, LinearMap.lTensor_def] using h
  exact congrArg (fun t ↦ rawTensorPairing3R t a b c) hcoassoc

theorem qsymMulRaw_comm (a b : NSym.QSym ℚ) : qsymMulRaw a b = qsymMulRaw b a := by
  apply NSym.ext_pairing_right
  intro f
  change rawNSymQSymPairing ⟨f⟩ (qsymMulRaw a b) = rawNSymQSymPairing ⟨f⟩ (qsymMulRaw b a)
  rw [rawPairing_qsymMulRaw, rawPairing_qsymMulRaw]
  have hswap : ∀ z : ClassicalNSym ⊗[ℚ] ClassicalNSym,
      tensorPairing rawNSymQSymPairing (TensorProduct.comm ℚ ClassicalNSym ClassicalNSym z)
        (a ⊗ₜ[ℚ] b) =
      tensorPairing rawNSymQSymPairing z (b ⊗ₜ[ℚ] a) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hz₁, hz₂]
    | tmul u v => simp [mul_comm]
  have hcocomm : Coalgebra.comul (R := ℚ) (⟨f⟩ : ClassicalNSym) =
      TensorProduct.comm ℚ ClassicalNSym ClassicalNSym
        (Coalgebra.comul (R := ℚ) (⟨f⟩ : ClassicalNSym)) :=
    (LinearMap.congr_fun
      (Coalgebra.IsCocomm.comm_comp_comul (R := ℚ) (A := ClassicalNSym)) (⟨f⟩ : ClassicalNSym)).symm
  rw [← hswap]
  exact congrArg (fun t ↦ tensorPairing rawNSymQSymPairing t (a ⊗ₜ[ℚ] b)) hcocomm

/-- Wrapper around `NSym.QSym ℚ` carrying the classical Hopf algebra structure of quasisymmetric
functions over `ℚ`. -/
@[ext]
structure ClassicalQSym where
  /-- The underlying element of `NSym.QSym ℚ`. -/
  toQSym : NSym.QSym ℚ

namespace ClassicalQSym

theorem toQSym_injective : Function.Injective toQSym := fun _ _ h ↦ ClassicalQSym.ext h

noncomputable instance instZero : Zero ClassicalQSym := ⟨⟨0⟩⟩
noncomputable instance instOne : One ClassicalQSym := ⟨⟨qsymOneRaw⟩⟩
noncomputable instance instAdd : Add ClassicalQSym := ⟨fun x y ↦ ⟨x.toQSym + y.toQSym⟩⟩
noncomputable instance instNeg : Neg ClassicalQSym := ⟨fun x ↦ ⟨-x.toQSym⟩⟩
noncomputable instance instSub : Sub ClassicalQSym := ⟨fun x y ↦ ⟨x.toQSym - y.toQSym⟩⟩
noncomputable instance instMul : Mul ClassicalQSym := ⟨fun x y ↦ ⟨qsymMulRaw x.toQSym y.toQSym⟩⟩
noncomputable instance instSMulNat : SMul ℕ ClassicalQSym := ⟨fun n x ↦ ⟨n • x.toQSym⟩⟩
noncomputable instance instSMulInt : SMul ℤ ClassicalQSym := ⟨fun z x ↦ ⟨z • x.toQSym⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup ClassicalQSym where
  add_assoc _ _ _ := ClassicalQSym.ext (add_assoc _ _ _)
  zero_add _ := ClassicalQSym.ext (zero_add _)
  add_zero _ := ClassicalQSym.ext (add_zero _)
  nsmul n x := n • x
  nsmul_zero _ := ClassicalQSym.ext (zero_smul ℕ _)
  nsmul_succ _ _ := ClassicalQSym.ext (succ_nsmul _ _)
  zsmul z x := z • x
  zsmul_zero' _ := ClassicalQSym.ext (zero_smul ℤ _)
  zsmul_succ' n x := ClassicalQSym.ext (SubNegMonoid.zsmul_succ' n x.toQSym)
  zsmul_neg' n x := ClassicalQSym.ext (SubNegMonoid.zsmul_neg' n x.toQSym)
  neg_add_cancel _ := ClassicalQSym.ext (neg_add_cancel _)
  add_comm _ _ := ClassicalQSym.ext (add_comm _ _)
  sub_eq_add_neg _ _ := ClassicalQSym.ext (sub_eq_add_neg _ _)

noncomputable instance instCommRing : CommRing ClassicalQSym where
  __ := instAddCommGroup
  left_distrib x y z := ClassicalQSym.ext (map_add (qsymMulRaw x.toQSym) y.toQSym z.toQSym)
  right_distrib x y z := ClassicalQSym.ext (by
    change qsymMulRaw (x.toQSym + y.toQSym) z.toQSym =
      qsymMulRaw x.toQSym z.toQSym + qsymMulRaw y.toQSym z.toQSym
    rw [map_add, LinearMap.add_apply])
  zero_mul y := ClassicalQSym.ext (by
    change qsymMulRaw 0 y.toQSym = 0
    rw [map_zero, LinearMap.zero_apply])
  mul_zero x := ClassicalQSym.ext (map_zero (qsymMulRaw x.toQSym))
  one_mul y := ClassicalQSym.ext (qsymMulRaw_one_mul y.toQSym)
  mul_one y := ClassicalQSym.ext (qsymMulRaw_mul_one y.toQSym)
  mul_assoc a b c := ClassicalQSym.ext (qsymMulRaw_assoc a.toQSym b.toQSym c.toQSym)
  mul_comm a b := ClassicalQSym.ext (qsymMulRaw_comm a.toQSym b.toQSym)
  natCast n := ⟨(n : ℚ) • qsymOneRaw⟩
  natCast_zero := ClassicalQSym.ext (by change (0 : ℚ) • qsymOneRaw = 0; simp)
  natCast_succ n := ClassicalQSym.ext (by
    change (((n + 1 : ℕ) : ℚ) • qsymOneRaw) = (n : ℚ) • qsymOneRaw + qsymOneRaw
    rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul])
  intCast z := ⟨(z : ℚ) • qsymOneRaw⟩
  intCast_ofNat n := ClassicalQSym.ext rfl
  intCast_negSucc n := ClassicalQSym.ext (by
    change ((Int.negSucc n : ℤ) : ℚ) • qsymOneRaw = -(((n + 1 : ℕ) : ℚ) • qsymOneRaw)
    rw [Int.cast_negSucc, neg_smul])
  npow := npowRec
  npow_zero _ := rfl
  npow_succ _ _ := rfl

noncomputable instance instAlgebraRat : Algebra ℚ ClassicalQSym where
  smul q x := ⟨q • x.toQSym⟩
  algebraMap :=
    { toFun := fun q ↦ ⟨q • qsymOneRaw⟩
      map_one' := ClassicalQSym.ext (one_smul ℚ qsymOneRaw)
      map_mul' := fun p q ↦ ClassicalQSym.ext (by
        change (p * q) • qsymOneRaw = qsymMulRaw (p • qsymOneRaw) (q • qsymOneRaw)
        rw [LinearMap.map_smul₂, map_smul, smul_smul, qsymMulRaw_one_mul])
      map_zero' := ClassicalQSym.ext (zero_smul ℚ qsymOneRaw)
      map_add' := fun p q ↦ ClassicalQSym.ext (add_smul p q qsymOneRaw) }
  commutes' _ _ := mul_comm _ _
  smul_def' q y := ClassicalQSym.ext (by
    change q • y.toQSym = qsymMulRaw (q • qsymOneRaw) y.toQSym
    rw [LinearMap.map_smul₂, qsymMulRaw_one_mul])

@[simp] theorem toQSym_zero : (0 : ClassicalQSym).toQSym = 0 := rfl
@[simp] theorem toQSym_one : (1 : ClassicalQSym).toQSym = qsymOneRaw := rfl
@[simp] theorem toQSym_add (x y : ClassicalQSym) : (x + y).toQSym = x.toQSym + y.toQSym := rfl
@[simp] theorem toQSym_neg (x : ClassicalQSym) : (-x).toQSym = -x.toQSym := rfl
@[simp] theorem toQSym_sub (x y : ClassicalQSym) : (x - y).toQSym = x.toQSym - y.toQSym := rfl
@[simp] theorem toQSym_mul (x y : ClassicalQSym) :
    (x * y).toQSym = qsymMulRaw x.toQSym y.toQSym := rfl
@[simp] theorem toQSym_smul (q : ℚ) (x : ClassicalQSym) : (q • x).toQSym = q • x.toQSym := rfl

end ClassicalQSym

end RawQuasishuffle

/-! ### Part 2: Bases, Grading, Möbius Inversion, and Pairing -/

section BasesAndPairing

/-- Linear equivalence identifying `ClassicalQSym` with `NSym.QSym ℚ`. -/
noncomputable def equivQSym : ClassicalQSym ≃ₗ[ℚ] NSym.QSym ℚ where
  toFun := ClassicalQSym.toQSym
  invFun := ClassicalQSym.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem equivQSym_apply (x : ClassicalQSym) : equivQSym x = x.toQSym := rfl
@[simp] theorem equivQSym_symm_apply (x : NSym.QSym ℚ) : equivQSym.symm x = ⟨x⟩ := rfl

/-- Monomial quasisymmetric basis element `M_α` in `ClassicalQSym`. -/
noncomputable def qsymM (α : List ℕ+) : ClassicalQSym := ⟨NSym.monomialQSym α⟩

theorem qsymM_def (α : List ℕ+) : qsymM α = ⟨NSym.monomialQSym α⟩ := rfl
@[simp] theorem toQSym_qsymM (α : List ℕ+) : (qsymM α).toQSym = NSym.monomialQSym α := rfl
@[simp] theorem qsymM_nil : qsymM [] = 1 := rfl

/-- Fundamental quasisymmetric basis element `F_α` in `ClassicalQSym`. -/
noncomputable def qsymF (α : List ℕ+) : ClassicalQSym := ⟨NSym.fundamentalQSym α⟩

theorem qsymF_def (α : List ℕ+) : qsymF α = ⟨NSym.fundamentalQSym α⟩ := rfl
@[simp] theorem toQSym_qsymF (α : List ℕ+) : (qsymF α).toQSym = NSym.fundamentalQSym α := rfl

/-- Linear coordinate functional extracting `[M_α](x)` in `ClassicalQSym`. -/
noncomputable def qsymCoeffM (α : List ℕ+) : ClassicalQSym →ₗ[ℚ] ℚ :=
  (NSym.coeffM (R := ℚ) α).comp equivQSym.toLinearMap

theorem qsymCoeffM_def (α : List ℕ+) (x : ClassicalQSym) :
    qsymCoeffM α x = NSym.coeffM α x.toQSym := rfl

@[simp] theorem qsymCoeffM_qsymM (α β : List ℕ+) :
    qsymCoeffM α (qsymM β) = if β = α then 1 else 0 :=
  NSym.coeffM_monomialQSym α β

theorem ext_qsymCoeffM {x y : ClassicalQSym}
    (h : ∀ α : List ℕ+, qsymCoeffM α x = qsymCoeffM α y) : x = y :=
  ClassicalQSym.ext (NSym.ext_coeffM h)

/-- Monomial basis `{M_α}` of `ClassicalQSym`. -/
noncomputable def qsymBasisM : Module.Basis (List ℕ+) ℚ ClassicalQSym :=
  (NSym.basisM ℚ).map equivQSym.symm

@[simp] theorem qsymBasisM_apply (α : List ℕ+) : qsymBasisM α = qsymM α := by
  simp [qsymBasisM, qsymM]

@[simp] theorem qsymBasisM_repr_apply (x : ClassicalQSym) (α : List ℕ+) :
    qsymBasisM.repr x α = qsymCoeffM α x := rfl

/-- Fundamental basis `{F_α}` of `ClassicalQSym`. -/
noncomputable def qsymBasisF : Module.Basis (List ℕ+) ℚ ClassicalQSym :=
  (NSym.basisFundamental ℚ).map equivQSym.symm

@[simp] theorem qsymBasisF_apply (α : List ℕ+) : qsymBasisF α = qsymF α := by
  simp [qsymBasisF, qsymF]

/-- Quasishuffle multiplication formula on the monomial basis of `ClassicalQSym`. -/
theorem qsymM_mul (β γ : List ℕ+) :
    qsymM β * qsymM γ =
      ((Sentence.quasishuffle (compEquivSentenceUnit β) (compEquivSentenceUnit γ)).map
        fun K ↦ qsymM (compEquivSentenceUnit.symm K)).sum := by
  apply equivQSym.injective
  have hM : ∀ δ : List ℕ+, (NSym.basisM ℚ) δ = NSym.monomialQSym δ := fun δ ↦ by simp
  rw [equivQSym_apply, ClassicalQSym.toQSym_mul, toQSym_qsymM, toQSym_qsymM, ← hM β, ← hM γ,
    qsymMulRaw, Module.Basis.constr_basis, Module.Basis.constr_basis,
    map_multiset_sum, Multiset.map_map]
  rfl

/-- Degree-`n` homogeneous submodule of `ClassicalQSym`. -/
noncomputable def qsymGrade (n : ℕ) : Submodule ℚ ClassicalQSym :=
  (NSym.qsymWeightSubmodule ℚ n).comap equivQSym.toLinearMap

@[simp] theorem mem_qsymGrade_iff {n : ℕ} {x : ClassicalQSym} :
    x ∈ qsymGrade n ↔ ∀ α : List ℕ+, NSym.compWeight α ≠ n → qsymCoeffM α x = 0 :=
  Iff.rfl

theorem qsymM_mem_qsymGrade (α : List ℕ+) : qsymM α ∈ qsymGrade (NSym.compWeight α) :=
  NSym.monomialQSym_mem_qsymWeightSubmodule rfl

theorem eq_sum_compsOfWeight_qsymCoeffM_smul_qsymM {n : ℕ} {x : ClassicalQSym}
    (hx : x ∈ qsymGrade n) :
    x = ∑ α ∈ NSym.compsOfWeight n, qsymCoeffM α x • qsymM α := by
  apply equivQSym.injective
  rw [map_sum]
  simpa [qsymCoeffM_def] using NSym.eq_sum_compsOfWeight_coeffM_smul_monomialQSym hx

/-- Decomposition linear map for the weight grading on `ClassicalQSym`. -/
noncomputable def qsymDecompose : ClassicalQSym →ₗ[ℚ] DirectSum ℕ (fun n ↦ qsymGrade n) :=
  qsymBasisM.constr ℚ fun α ↦
    DirectSum.lof ℚ ℕ (fun n ↦ qsymGrade n) (NSym.compWeight α) ⟨qsymM α, qsymM_mem_qsymGrade α⟩

@[simp] theorem qsymDecompose_qsymM (α : List ℕ+) :
    qsymDecompose (qsymM α) =
      DirectSum.lof ℚ ℕ (fun n ↦ qsymGrade n) (NSym.compWeight α)
        ⟨qsymM α, qsymM_mem_qsymGrade α⟩ := by
  simpa [qsymDecompose] using qsymBasisM.constr_basis (S := ℚ)
    (fun β ↦ DirectSum.lof ℚ ℕ (fun n ↦ qsymGrade n) (NSym.compWeight β)
      ⟨qsymM β, qsymM_mem_qsymGrade β⟩) α

noncomputable instance instDecompositionQsymGrade : DirectSum.Decomposition qsymGrade :=
  DirectSum.Decomposition.ofLinearMap qsymGrade qsymDecompose
    (qsymBasisM.ext fun α ↦ by simp)
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      have hx_eq := eq_sum_compsOfWeight_qsymCoeffM_smul_qsymM x.2
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      have hterm : ∀ (α : List ℕ+) (hα : α ∈ NSym.compsOfWeight n),
          qsymDecompose (qsymCoeffM α x.1 • qsymM α) =
            DirectSum.lof ℚ ℕ (fun m ↦ qsymGrade m) n
              (qsymCoeffM α x.1 • ⟨qsymM α, by
                rw [← NSym.mem_compsOfWeight_iff.mp hα]
                exact qsymM_mem_qsymGrade α⟩) := by
        intro α hα
        have hw : NSym.compWeight α = n := NSym.mem_compsOfWeight_iff.mp hα
        rw [map_smul, qsymDecompose_qsymM, ← map_smul]
        subst hw
        rfl
      rw [← Finset.sum_attach (NSym.compsOfWeight n),
        Finset.sum_congr rfl (fun α _ ↦ hterm α.1 α.2), ← map_sum]
      congr 1
      ext1
      simp only [Submodule.coe_sum, SetLike.val_smul]
      exact (Finset.sum_attach (NSym.compsOfWeight n)
        (fun α ↦ qsymCoeffM α x.1 • qsymM α)).trans hx_eq.symm)

/-- Expansion of Gessel's fundamental function `F_α` in the monomial basis:
`F_α = ∑_{β ≤ α} M_β`. -/
theorem qsymF_eq_sum_refinements_qsymM (α : List ℕ+) :
    qsymF α = ∑ β ∈ refinements α, qsymM β := by
  classical
  apply equivQSym.injective
  rw [equivQSym_apply, toQSym_qsymF, NSym.fundamentalQSym_def, map_sum]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext β
  simp only [Finset.mem_filter, NSym.mem_compsOfWeight_iff, mem_refinements_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(NSym.compWeight_eq_of_coarsens h).symm, h⟩⟩

theorem qsymF_mem_qsymGrade (α : List ℕ+) : qsymF α ∈ qsymGrade (NSym.compWeight α) := by
  rw [qsymF_eq_sum_refinements_qsymM]
  refine Submodule.sum_mem _ fun β hβ ↦ ?_
  rw [← compWeight_eq_of_mem_refinements hβ]
  exact qsymM_mem_qsymGrade β

/-- Möbius inversion expressing `M_α` in the fundamental basis:
`M_α = ∑_{β ≤ α} (-1)^{ℓ(β) - ℓ(α)} F_β`. -/
theorem qsymM_eq_sum_refinements_qsymF (α : List ℕ+) :
    qsymM α = ∑ β ∈ refinements α, ((-1 : ℚ) ^ (β.length - α.length)) • qsymF β := by
  classical
  apply equivQSym.injective
  rw [equivQSym_apply, toQSym_qsymM, NSym.monomialQSym_eq_sum_compsOfWeight_fundamentalQSym,
    map_sum]
  have hcoeff : ∀ β : List ℕ+, NSym.coeffH α (NSym.RBasis (R := ℚ) β) =
      if NSym.Coarsens β α then (-1 : ℚ) ^ (β.length - α.length) else 0 := fun β ↦ by
    rw [NSym.RBasis_eq_sum_coarsenings, map_sum]
    by_cases hβα : NSym.Coarsens β α
    · rw [ite_eq_left hβα, Finset.sum_eq_single α]
      · simp
      · intro γ _ hne; simp [NSym.coeffH_HBasis, hne]
      · intro hnot; exact absurd (NSym.mem_coarsenings_iff.mpr hβα) hnot
    · rw [ite_eq_right hβα]
      refine Finset.sum_eq_zero fun γ hγ ↦ ?_
      have hne : γ ≠ α := fun hEq ↦ hβα (hEq ▸ NSym.mem_coarsenings_iff.mp hγ)
      simp [NSym.coeffH_HBasis, hne]
  simp_rw [hcoeff]
  have hite : ∀ β : List ℕ+,
      (if NSym.Coarsens β α then (-1 : ℚ) ^ (β.length - α.length) else 0) •
        NSym.fundamentalQSym (R := ℚ) β =
      if NSym.Coarsens β α then
        ((-1 : ℚ) ^ (β.length - α.length)) • NSym.fundamentalQSym (R := ℚ) β
      else 0 := fun β ↦ by by_cases h : NSym.Coarsens β α <;> simp [h]
  simp_rw [hite]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun β _ ↦ ?_
  · ext β
    simp only [Finset.mem_filter, NSym.mem_compsOfWeight_iff, mem_refinements_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(NSym.compWeight_eq_of_coarsens h).symm, h⟩⟩
  · simp [toQSym_qsymF]

/-- Canonical `ℚ`-bilinear pairing `ClassicalNSym × ClassicalQSym → ℚ` satisfying
`⟨H_α, M_β⟩ = δ_{α, β}`. -/
noncomputable def nsymQSymPairing : ClassicalNSym →ₗ[ℚ] ClassicalQSym →ₗ[ℚ] ℚ :=
  (NSym.nsymQSymPairing (R := ℚ)).compl₁₂ equivNSym.toLinearMap equivQSym.toLinearMap

theorem nsymQSymPairing_def (x : ClassicalNSym) (y : ClassicalQSym) :
    nsymQSymPairing x y = NSym.nsymQSymPairing x.toNSym y.toQSym := rfl

@[simp] theorem nsymQSymPairing_nsymH_apply (α : List ℕ+) (y : ClassicalQSym) :
    nsymQSymPairing (nsymH α) y = qsymCoeffM α y :=
  NSym.nsymQSymPairing_HBasis_apply α y.toQSym

@[simp] theorem nsymQSymPairing_apply_qsymM (x : ClassicalNSym) (α : List ℕ+) :
    nsymQSymPairing x (qsymM α) = nsymCoeffH α x :=
  NSym.nsymQSymPairing_apply_monomialQSym x.toNSym α

theorem nsymQSymPairing_nsymH_qsymM (α β : List ℕ+) :
    nsymQSymPairing (nsymH α) (qsymM β) = if α = β then 1 else 0 :=
  NSym.nsymQSymPairing_HBasis_monomialQSym α β

theorem nsymQSymPairing_nsymR_qsymF (α β : List ℕ+) :
    nsymQSymPairing (nsymR α) (qsymF β) = if α = β then 1 else 0 :=
  NSym.nsymQSymPairing_RBasis_fundamentalQSym α β

theorem areDualBases_nsymH_qsymM : AreDualBases nsymQSymPairing nsymH qsymM :=
  nsymQSymPairing_nsymH_qsymM

theorem areDualBases_nsymBasisH_qsymBasisM :
    AreDualBases nsymQSymPairing nsymBasisH qsymBasisM := fun α β ↦ by
  simp

theorem areDualBases_nsymR_qsymF : AreDualBases nsymQSymPairing nsymR qsymF :=
  nsymQSymPairing_nsymR_qsymF

theorem areDualBases_nsymBasisR_qsymBasisF :
    AreDualBases nsymQSymPairing nsymBasisR qsymBasisF := fun α β ↦ by
  simp [nsymQSymPairing_nsymR_qsymF]

theorem ext_nsymQSymPairing_left {x₁ x₂ : ClassicalNSym}
    (h : ∀ y : ClassicalQSym, nsymQSymPairing x₁ y = nsymQSymPairing x₂ y) : x₁ = x₂ :=
  ClassicalNSym.ext (NSym.ext_pairing_left fun g ↦ h ⟨g⟩)

theorem ext_nsymQSymPairing_right {y₁ y₂ : ClassicalQSym}
    (h : ∀ x : ClassicalNSym, nsymQSymPairing x y₁ = nsymQSymPairing x y₂) : y₁ = y₂ :=
  ClassicalQSym.ext (NSym.ext_pairing_right fun f ↦ h ⟨f⟩)

theorem ext_tensorPairing_right {T₁ T₂ : ClassicalQSym ⊗[ℚ] ClassicalQSym}
    (h : ∀ α β : List ℕ+,
      tensorPairing nsymQSymPairing (nsymH α ⊗ₜ[ℚ] nsymH β) T₁ =
        tensorPairing nsymQSymPairing (nsymH α ⊗ₜ[ℚ] nsymH β) T₂) : T₁ = T₂ := by
  have hdual : AreDualBases (tensorPairing nsymQSymPairing)
      (nsymBasisH.tensorProduct nsymBasisH) (qsymBasisM.tensorProduct qsymBasisM) :=
    areDualBases_nsymBasisH_qsymBasisM.tensorProduct_basis
  apply (qsymBasisM.tensorProduct qsymBasisM).ext_elem
  rintro ⟨α, β⟩
  rw [hdual.repr_left T₁ (α, β), hdual.repr_left T₂ (α, β),
    Module.Basis.tensorProduct_apply', nsymBasisH_apply, nsymBasisH_apply]
  exact h α β

private lemma nsymQSymPairing_mul_right (x : ClassicalNSym) (y z : ClassicalQSym) :
    nsymQSymPairing x (y * z) =
      tensorPairing nsymQSymPairing (Coalgebra.comul (R := ℚ) x) (y ⊗ₜ[ℚ] z) := by
  have hbridge : ∀ w : ClassicalNSym ⊗[ℚ] ClassicalNSym,
      tensorPairing rawNSymQSymPairing w (y.toQSym ⊗ₜ[ℚ] z.toQSym) =
        tensorPairing nsymQSymPairing w (y ⊗ₜ[ℚ] z) := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hw₁, hw₂]
    | tmul u v => rw [tensorPairing_tmul, tensorPairing_tmul]; rfl
  exact (rawPairing_qsymMulRaw x y.toQSym z.toQSym).trans (hbridge _)

private lemma nsymQSymPairing_one_right (x : ClassicalNSym) :
    nsymQSymPairing x 1 = Coalgebra.counit (R := ℚ) x :=
  rawPairing_qsymOneRaw x

end BasesAndPairing

/-! ### Part 3: Deconcatenation Coalgebra, Hopf Duality, and Antipode -/

section ClassicalQSymHopf

/-- Finite set of all ordered splits `(β, γ)` with `β ++ γ = α`. -/
def compSplits (α : List ℕ+) : Finset (List ℕ+ × List ℕ+) :=
  (Finset.univ : Finset (Fin (α.length + 1))).map
    ⟨fun k ↦ (α.take k.1, α.drop k.1), fun k₁ k₂ h ↦ by
      have hlen : (α.take k₁.1).length = (α.take k₂.1).length :=
        congrArg (fun p ↦ p.1.length) h
      rw [List.length_take_of_le (Nat.le_of_lt_succ k₁.2),
        List.length_take_of_le (Nat.le_of_lt_succ k₂.2)] at hlen
      exact Fin.ext hlen⟩

@[simp] theorem mem_compSplits_iff {α : List ℕ+} {p : List ℕ+ × List ℕ+} :
    p ∈ compSplits α ↔ p.1 ++ p.2 = α := by
  simp only [compSplits, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; exact List.take_append_drop k.1 α
  · intro h
    have hlt : p.1.length < α.length + 1 := by
      have hlen := congrArg List.length h; rw [List.length_append] at hlen; omega
    refine ⟨⟨p.1.length, hlt⟩, ?_⟩
    exact Prod.ext (by change α.take p.1.length = p.1; rw [← h, List.take_left])
      (by change α.drop p.1.length = p.2; rw [← h, List.drop_left])

/-- Deconcatenation comultiplication on `ClassicalQSym`. -/
noncomputable def qsymComulAux : ClassicalQSym →ₗ[ℚ] ClassicalQSym ⊗[ℚ] ClassicalQSym :=
  qsymBasisM.constr ℚ fun α ↦
    ∑ p ∈ compSplits α, qsymM p.1 ⊗ₜ[ℚ] qsymM p.2

/-- Counit linear functional on `ClassicalQSym` extracting the constant term `[M_{[]}]`. -/
noncomputable def qsymCounitAux : ClassicalQSym →ₗ[ℚ] ℚ := qsymCoeffM []

private lemma nsymQSymPairing_mul_left (x₁ x₂ : ClassicalNSym) (y : ClassicalQSym) :
    nsymQSymPairing (x₁ * x₂) y =
      tensorPairing nsymQSymPairing (x₁ ⊗ₜ[ℚ] x₂) (qsymComulAux y) := by
  have hlin : nsymQSymPairing.comp (LinearMap.mul' ℚ ClassicalNSym) =
      (tensorPairing nsymQSymPairing).compl₂ qsymComulAux := by
    refine (nsymBasisH.tensorProduct nsymBasisH).ext fun p ↦ qsymBasisM.ext fun γ ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, Module.Basis.tensorProduct_apply',
      LinearMap.mul'_apply, nsymBasisH_apply, qsymBasisM_apply, nsymH_mul,
      nsymQSymPairing_nsymH_qsymM]
    rw [← qsymBasisM_apply γ, qsymComulAux, Module.Basis.constr_basis, map_sum]
    by_cases h : p.1 ++ p.2 = γ
    · rw [ite_eq_left h, Finset.sum_eq_single p]
      · simp
      · intro q _ hne
        rw [tensorPairing_tmul, nsymQSymPairing_nsymH_qsymM, nsymQSymPairing_nsymH_qsymM]
        by_cases h1 : p.1 = q.1
        · have h2 : p.2 ≠ q.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]
      · intro hnot; exact absurd (mem_compSplits_iff.mpr h) hnot
    · rw [ite_eq_right h]
      symm
      refine Finset.sum_eq_zero fun q hq ↦ ?_
      rw [tensorPairing_tmul, nsymQSymPairing_nsymH_qsymM, nsymQSymPairing_nsymH_qsymM]
      by_cases h1 : p.1 = q.1
      · have h2 : p.2 ≠ q.2 := fun h2 ↦ h (by rw [h1, h2]; exact mem_compSplits_iff.mp hq)
        simp [h2]
      · simp [h1]
  exact LinearMap.congr_fun₂ hlin (x₁ ⊗ₜ[ℚ] x₂) y

private lemma nsymQSymPairing_one_left (y : ClassicalQSym) :
    nsymQSymPairing 1 y = qsymCounitAux y := by
  rw [← nsymH_nil, nsymQSymPairing_nsymH_apply]
  rfl

private lemma qsymComulAux_qsymM (α : List ℕ+) :
    qsymComulAux (qsymM α) = ∑ p ∈ compSplits α, qsymM p.1 ⊗ₜ[ℚ] qsymM p.2 := by
  rw [← qsymBasisM_apply α, qsymComulAux, Module.Basis.constr_basis]

theorem qsymComulAux_one : qsymComulAux 1 = 1 ⊗ₜ[ℚ] 1 := by
  have hsp : compSplits ([] : List ℕ+) = {([], [])} := by ext ⟨a, b⟩; simp
  rw [← qsymM_nil, qsymComulAux_qsymM, hsp, Finset.sum_singleton]

theorem qsymComulAux_mul (y₁ y₂ : ClassicalQSym) :
    qsymComulAux (y₁ * y₂) = qsymComulAux y₁ * qsymComulAux y₂ := by
  apply ext_tensorPairing_right
  intro α β
  rw [← nsymQSymPairing_mul_left, nsymQSymPairing_mul_right, Bialgebra.comul_mul]
  have hmul : ∀ (z₁ z₂ : ClassicalNSym ⊗[ℚ] ClassicalNSym) (w₁ w₂ : ClassicalQSym),
      tensorPairing nsymQSymPairing (z₁ * z₂) (w₁ ⊗ₜ[ℚ] w₂) =
        tensorPairing (tensorPairing nsymQSymPairing)
          (z₁ ⊗ₜ[ℚ] z₂)
          ((TensorProduct.tensorTensorTensorComm ℚ ClassicalQSym ClassicalQSym ClassicalQSym
            ClassicalQSym) (qsymComulAux w₁ ⊗ₜ[ℚ] qsymComulAux w₂)) := by
    intro z₁ z₂ w₁ w₂
    induction z₁ using TensorProduct.inductionOn with
    | add a₁ a₂ ha₁ ha₂ =>
      rw [add_mul, map_add, LinearMap.add_apply, ha₁, ha₂, TensorProduct.add_tmul, map_add,
        LinearMap.add_apply]
    | tmul u₁ v₁ =>
      induction z₂ using TensorProduct.inductionOn with
      | add b₁ b₂ hb₁ hb₂ =>
        rw [mul_add, map_add, LinearMap.add_apply, hb₁, hb₂, TensorProduct.tmul_add, map_add,
          LinearMap.add_apply]
      | tmul u₂ v₂ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, tensorPairing_tmul,
          nsymQSymPairing_mul_left, nsymQSymPairing_mul_left]
        induction qsymComulAux w₁ using TensorProduct.inductionOn with
        | add c₁ c₂ hc₁ hc₂ =>
          rw [map_add, add_mul, hc₁, hc₂, TensorProduct.add_tmul, map_add, map_add]
        | tmul x₁ x₂ =>
          induction qsymComulAux w₂ using TensorProduct.inductionOn with
          | add d₁ d₂ hd₁ hd₂ =>
            rw [map_add, mul_add, hd₁, hd₂, TensorProduct.tmul_add, map_add, map_add]
          | tmul y₁' y₂' =>
            simp only [tensorPairing_tmul, TensorProduct.tensorTensorTensorComm_tmul]
            ring
  have hcomul : ∀ (a b : ClassicalNSym) (w₁ w₂ : ClassicalQSym),
      tensorPairing (tensorPairing nsymQSymPairing)
          (Coalgebra.comul (R := ℚ) a ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) b)
          ((TensorProduct.tensorTensorTensorComm ℚ ClassicalQSym ClassicalQSym ClassicalQSym
            ClassicalQSym) (qsymComulAux w₁ ⊗ₜ[ℚ] qsymComulAux w₂)) =
        tensorPairing nsymQSymPairing (a ⊗ₜ[ℚ] b) (qsymComulAux w₁ * qsymComulAux w₂) := by
    intro a b w₁ w₂
    induction qsymComulAux w₁ using TensorProduct.inductionOn with
    | add c₁ c₂ hc₁ hc₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, add_mul, map_add, hc₁, hc₂]
    | tmul x₁ x₂ =>
      induction qsymComulAux w₂ using TensorProduct.inductionOn with
      | add d₁ d₂ hd₁ hd₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, mul_add, map_add, hd₁, hd₂]
      | tmul y₁' y₂' =>
        rw [TensorProduct.tensorTensorTensorComm_tmul, tensorPairing_tmul,
          ← nsymQSymPairing_mul_right, ← nsymQSymPairing_mul_right,
          Algebra.TensorProduct.tmul_mul_tmul, tensorPairing_tmul]
  rw [hmul, hcomul]

/-- Deconcatenation comultiplication on `ClassicalQSym` as an algebra homomorphism. -/
noncomputable def qsymComulAlgHom :
    ClassicalQSym →ₐ[ℚ] ClassicalQSym ⊗[ℚ] ClassicalQSym :=
  AlgHom.ofLinearMap qsymComulAux qsymComulAux_one qsymComulAux_mul

/-- Counit on `ClassicalQSym` as an algebra homomorphism. -/
noncomputable def qsymCounitAlgHom : ClassicalQSym →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap qsymCounitAux (by simp [qsymCounitAux, ← qsymM_nil]) fun y₁ y₂ ↦ by
    rw [← nsymQSymPairing_one_left, ← nsymQSymPairing_one_left, ← nsymQSymPairing_one_left,
      nsymQSymPairing_mul_right, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      tensorPairing_tmul]

noncomputable instance instBialgebraClassicalQSym : Bialgebra ℚ ClassicalQSym :=
  .ofAlgHom qsymComulAlgHom qsymCounitAlgHom
    (by
      apply AlgHom.toLinearMap_injective
      refine qsymBasisM.ext fun α ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, qsymBasisM_apply,
        AlgHom.coe_toLinearMap, AlgEquiv.coe_toAlgHom]
      have hcomulAlg : ∀ β : List ℕ+,
          qsymComulAlgHom (qsymM β) = ∑ p ∈ compSplits β, qsymM p.1 ⊗ₜ[ℚ] qsymM p.2 :=
        qsymComulAux_qsymM
      rw [hcomulAlg α, map_sum, map_sum, map_sum]
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcomulAlg,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum,
        Algebra.TensorProduct.assoc_tmul]
      have hL : (∑ p ∈ compSplits α, ∑ q ∈ compSplits p.1,
            qsymM q.1 ⊗ₜ[ℚ] (qsymM q.2 ⊗ₜ[ℚ] qsymM p.2)) =
          ∑ t ∈ ((compSplits α).sigma fun p ↦ compSplits p.1),
            qsymM t.2.1 ⊗ₜ[ℚ] (qsymM t.2.2 ⊗ₜ[ℚ] qsymM t.1.2) :=
        (Finset.sum_sigma (compSplits α) (fun p ↦ compSplits p.1)
          (fun t ↦ qsymM t.2.1 ⊗ₜ[ℚ] (qsymM t.2.2 ⊗ₜ[ℚ] qsymM t.1.2))).symm
      have hR : (∑ p ∈ compSplits α, ∑ q ∈ compSplits p.2,
            qsymM p.1 ⊗ₜ[ℚ] (qsymM q.1 ⊗ₜ[ℚ] qsymM q.2)) =
          ∑ t ∈ ((compSplits α).sigma fun p ↦ compSplits p.2),
            qsymM t.1.1 ⊗ₜ[ℚ] (qsymM t.2.1 ⊗ₜ[ℚ] qsymM t.2.2) :=
        (Finset.sum_sigma (compSplits α) (fun p ↦ compSplits p.2)
          (fun t ↦ qsymM t.1.1 ⊗ₜ[ℚ] (qsymM t.2.1 ⊗ₜ[ℚ] qsymM t.2.2))).symm
      rw [hL, hR]
      refine Finset.sum_bij (fun t _ ↦ ⟨(t.2.1, t.2.2 ++ t.1.2), (t.2.2, t.1.2)⟩) ?_ ?_ ?_ ?_
      · intro t ht
        rw [Finset.mem_sigma, mem_compSplits_iff, mem_compSplits_iff] at ht ⊢
        refine ⟨?_, rfl⟩
        rw [← List.append_assoc, ht.2, ht.1]
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [Finset.mem_sigma, mem_compSplits_iff, mem_compSplits_iff] at ht₁ ht₂
        have h1 : t₁.2.1 = t₂.2.1 := congrArg (fun x ↦ x.1.1) heq
        have h2 : t₁.2.2 = t₂.2.2 := congrArg (fun x ↦ x.2.1) heq
        have h3 : t₁.1.2 = t₂.1.2 := congrArg (fun x ↦ x.2.2) heq
        have h4 : t₁.1.1 = t₂.1.1 := ht₁.2.symm.trans (by rw [h1, h2]; exact ht₂.2)
        rcases t₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩
        rcases t₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
        dsimp only at h1 h2 h3 h4
        subst h1 h2 h3 h4; rfl
      · intro s hs
        rw [Finset.mem_sigma, mem_compSplits_iff, mem_compSplits_iff] at hs
        refine ⟨⟨(s.1.1 ++ s.2.1, s.2.2), (s.1.1, s.2.1)⟩, ?_, ?_⟩
        · rw [Finset.mem_sigma, mem_compSplits_iff, mem_compSplits_iff]
          exact ⟨by rw [List.append_assoc, hs.2, hs.1], rfl⟩
        · rcases s with ⟨⟨a, b⟩, ⟨c, d⟩⟩
          dsimp only at hs ⊢
          rw [hs.2]
      · intro _ _; rfl)
    (by
      apply AlgHom.toLinearMap_injective
      refine qsymBasisM.ext fun α ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, qsymBasisM_apply,
        AlgHom.coe_toLinearMap, AlgEquiv.coe_toAlgHom]
      change Algebra.TensorProduct.map qsymCounitAlgHom (AlgHom.id ℚ ClassicalQSym)
          (qsymComulAux (qsymM α)) = (1 : ℚ) ⊗ₜ[ℚ] qsymM α
      rw [qsymComulAux_qsymM, map_sum, Finset.sum_eq_single ([], α)]
      · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change qsymCoeffM [] (qsymM []) ⊗ₜ[ℚ] qsymM α = (1 : ℚ) ⊗ₜ[ℚ] qsymM α
        rw [qsymCoeffM_qsymM, ite_eq_left rfl]
      · intro p hp hne
        have hsp := mem_compSplits_iff.mp hp
        have hp1 : p.1 ≠ [] := fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using hsp))
        simp [qsymCounitAlgHom, qsymCounitAux, hp1]
      · intro hnot; exact absurd (mem_compSplits_iff.mpr rfl) hnot)
    (by
      apply AlgHom.toLinearMap_injective
      refine qsymBasisM.ext fun α ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, qsymBasisM_apply,
        AlgHom.coe_toLinearMap, AlgEquiv.coe_toAlgHom]
      change Algebra.TensorProduct.map (AlgHom.id ℚ ClassicalQSym) qsymCounitAlgHom
          (qsymComulAux (qsymM α)) = qsymM α ⊗ₜ[ℚ] (1 : ℚ)
      rw [qsymComulAux_qsymM, map_sum, Finset.sum_eq_single (α, [])]
      · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change qsymM α ⊗ₜ[ℚ] qsymCoeffM [] (qsymM []) = qsymM α ⊗ₜ[ℚ] (1 : ℚ)
        rw [qsymCoeffM_qsymM, ite_eq_left rfl]
      · intro p hp hne
        have hsp := mem_compSplits_iff.mp hp
        have hp2 : p.2 ≠ [] := fun h0 ↦ hne (Prod.ext (by simpa [h0] using hsp) h0)
        simp [qsymCounitAlgHom, qsymCounitAux, hp2]
      · intro hnot; exact absurd (mem_compSplits_iff.mpr (List.append_nil α)) hnot)

/-- Deconcatenation coproduct formula on the monomial basis of `ClassicalQSym`:
`Δ(M_α) = ∑_{β ++ γ = α} M_β ⊗ M_γ`. -/
@[simp] theorem comul_qsymM (α : List ℕ+) :
    Coalgebra.comul (R := ℚ) (qsymM α) =
      ∑ p ∈ compSplits α, qsymM p.1 ⊗ₜ[ℚ] qsymM p.2 :=
  qsymComulAux_qsymM α

/-- Counit formula on the monomial basis of `ClassicalQSym`: `ε(M_α) = δ_{α, []}`. -/
@[simp] theorem counit_qsymM (α : List ℕ+) :
    Coalgebra.counit (R := ℚ) (qsymM α) = if α = [] then 1 else 0 :=
  qsymCoeffM_qsymM [] α

theorem isBialgPairing_nsymQSymPairing : IsBialgPairing nsymQSymPairing where
  pairing_mul_left := nsymQSymPairing_mul_left
  pairing_one_left := nsymQSymPairing_one_left
  pairing_mul_right := nsymQSymPairing_mul_right
  pairing_one_right := nsymQSymPairing_one_right

instance instGradedMonoidQsymGrade : SetLike.GradedMonoid qsymGrade where
  one_mem := qsymM_mem_qsymGrade []
  mul_mem {i j x y} hx hy := by
    rw [eq_sum_compsOfWeight_qsymCoeffM_smul_qsymM hx,
      eq_sum_compsOfWeight_qsymCoeffM_smul_qsymM hy, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun β hβ ↦ Submodule.sum_mem _ fun γ hγ ↦ ?_
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    rw [mem_qsymGrade_iff]
    intro α hα
    rw [← nsymQSymPairing_nsymH_apply, isBialgPairing_nsymQSymPairing.pairing_mul_right]
    have hmem := comul_nsymH_mem_tensorWeightSpan α
    set S : Set (ClassicalNSym ⊗[ℚ] ClassicalNSym) :=
      {z | ∃ u v : ℕ, u + v = NSym.compWeight α ∧
        ∃ a b : ClassicalNSym, a ∈ nsymGrade u ∧ b ∈ nsymGrade v ∧ z = a ⊗ₜ[ℚ] b}
    have hzero : ∀ z ∈ Submodule.span ℚ S,
        tensorPairing nsymQSymPairing z (qsymM β ⊗ₜ[ℚ] qsymM γ) = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | zero => simp
      | add z₁ z₂ _ _ hz₁ hz₂ => rw [map_add, LinearMap.add_apply, hz₁, hz₂, add_zero]
      | smul q z _ hz => rw [map_smul, LinearMap.smul_apply, hz, smul_zero]
      | mem z hz =>
        rcases hz with ⟨u, v, huv, a, b, ha, hb, rfl⟩
        rw [tensorPairing_tmul, nsymQSymPairing_apply_qsymM, nsymQSymPairing_apply_qsymM]
        have hβw : NSym.compWeight β = i := NSym.mem_compsOfWeight_iff.mp hβ
        have hγw : NSym.compWeight γ = j := NSym.mem_compsOfWeight_iff.mp hγ
        have hne : NSym.compWeight β ≠ u ∨ NSym.compWeight γ ≠ v := by omega
        rcases hne with h1 | h2
        · rw [mem_nsymGrade_iff.mp ha β h1, zero_mul]
        · rw [mem_nsymGrade_iff.mp hb γ h2, mul_zero]
    exact hzero _ hmem

noncomputable instance instGradedAlgebraQsymGrade : GradedAlgebra qsymGrade :=
  { toGradedMonoid := instGradedMonoidQsymGrade
    toDecomposition := instDecompositionQsymGrade }

instance instIsConnectedGradedClassicalQSym :
    Bialgebra.IsConnectedGraded ℚ qsymGrade where
  grade_zero_le_range := by
    rintro x hx
    have hx' := eq_sum_compsOfWeight_qsymCoeffM_smul_qsymM hx
    rw [NSym.compsOfWeight_zero, Finset.sum_singleton, qsymM_nil,
      ← Algebra.algebraMap_eq_smul_one] at hx'
    exact ⟨qsymCoeffM [] x, hx'.symm⟩
  counit_eq_zero_of_mem_pos {n} hn {x} hx := by
    rw [eq_sum_compsOfWeight_qsymCoeffM_smul_qsymM hx, map_sum]
    refine Finset.sum_eq_zero fun α hα ↦ ?_
    have hne : α ≠ [] := fun h0 ↦ by
      have hw := NSym.mem_compsOfWeight_iff.mp hα
      rw [h0, NSym.compWeight_nil] at hw
      omega
    rw [map_smul, counit_qsymM, ite_eq_right hne, smul_zero]
  comul_mem_antidiagonal {n x} hx := by
    rw [eq_sum_compsOfWeight_qsymCoeffM_smul_qsymM hx, map_sum]
    refine Submodule.sum_mem _ fun α hα ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rw [comul_qsymM]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hsp : p.1 ++ p.2 = α := mem_compSplits_iff.mp hp
    have hw : NSym.compWeight p.1 + NSym.compWeight p.2 = n := by
      rw [← NSym.compWeight_append, hsp, NSym.mem_compsOfWeight_iff.mp hα]
    have hij : (NSym.compWeight p.1, NSym.compWeight p.2) ∈ Finset.antidiagonal n :=
      Finset.mem_antidiagonal.mpr hw
    exact IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦
        LinearMap.range (TensorProduct.map (qsymGrade ij.1).subtype (qsymGrade ij.2).subtype))
      (fun _ _ ↦ bot_le) hij)
      ⟨⟨qsymM p.1, qsymM_mem_qsymGrade p.1⟩ ⊗ₜ[ℚ] ⟨qsymM p.2, qsymM_mem_qsymGrade p.2⟩, rfl⟩

noncomputable instance instHopfAlgebraClassicalQSym : HopfAlgebra ℚ ClassicalQSym :=
  Bialgebra.hopfAlgebraOfConnectedGraded qsymGrade

theorem isHopfPairing_nsymQSymPairing : IsHopfPairing nsymQSymPairing :=
  isBialgPairing_nsymQSymPairing.toIsHopfPairing

/-- Antipode formula on the monomial basis of `ClassicalQSym`:
`S^*(M_α) = (-1)^{ℓ(α)} ∑_{β^r ≥ α} M_β`. -/
theorem antipode_qsymM (α : List ℕ+) :
    HopfAlgebra.antipode ℚ (qsymM α) =
      (-1 : ℚ) ^ α.length • ∑ β ∈ (NSym.coarsenings α).image List.reverse, qsymM β := by
  classical
  apply ext_nsymQSymPairing_right
  have hlin : nsymQSymPairing.flip (HopfAlgebra.antipode ℚ (qsymM α)) =
      nsymQSymPairing.flip
        ((-1 : ℚ) ^ α.length • ∑ β ∈ (NSym.coarsenings α).image List.reverse, qsymM β) := by
    refine nsymBasisH.ext fun γ ↦ ?_
    simp only [LinearMap.flip_apply, nsymBasisH_apply]
    rw [← isHopfPairing_nsymQSymPairing.pairing_antipode, antipode_nsymH,
      LinearMap.map_sum₂, map_smul, map_sum]
    have hL : (∑ β ∈ refinements γ.reverse,
          nsymQSymPairing ((-1 : ℚ) ^ β.length • nsymH β) (qsymM α)) =
        if NSym.Coarsens α γ.reverse then (-1 : ℚ) ^ α.length else 0 := by
      by_cases h : NSym.Coarsens α γ.reverse
      · rw [ite_eq_left h, Finset.sum_eq_single α]
        · simp
        · intro β _ hne; simp [hne]
        · intro hnot; exact absurd (mem_refinements_iff.mpr h) hnot
      · rw [ite_eq_right h]
        exact Finset.sum_eq_zero fun β hβ ↦ by
          simp [show β ≠ α from fun hEq ↦ h (hEq ▸ mem_refinements_iff.mp hβ)]
    have hR : (∑ β ∈ (NSym.coarsenings α).image List.reverse,
          nsymQSymPairing (nsymH γ) (qsymM β)) =
        if NSym.Coarsens α γ.reverse then (1 : ℚ) else 0 := by
      have hmem_iff :
          γ ∈ (NSym.coarsenings α).image List.reverse ↔ NSym.Coarsens α γ.reverse := by
        rw [Finset.mem_image]
        exact ⟨by rintro ⟨δ, hδ, rfl⟩; simpa using NSym.mem_coarsenings_iff.mp hδ,
          fun h ↦ ⟨γ.reverse, NSym.mem_coarsenings_iff.mpr h, List.reverse_reverse γ⟩⟩
      by_cases h : NSym.Coarsens α γ.reverse
      · rw [ite_eq_left h, Finset.sum_eq_single γ]
        · simp
        · intro β _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (hmem_iff.mpr h) hnot
      · rw [ite_eq_right h]
        exact Finset.sum_eq_zero fun β hβ ↦ by
          simp [show γ ≠ β from fun hEq ↦ h (hmem_iff.mp (hEq ▸ hβ))]
    rw [hL, hR]; by_cases h : NSym.Coarsens α γ.reverse <;> simp [h]
  intro x; exact DFunLike.congr_fun hlin x

/-! ### Part 4: Canonical Hopf Inclusion `Sym ↪ ClassicalQSym` -/

/-- Underlying `ℚ`-linear inclusion `Sym →ₗ[ℚ] ClassicalQSym` sending
`m_λ ↦ ∑_{sort(α) = λ} M_α`. -/
noncomputable def symIncludeLinear : Sym →ₗ[ℚ] ClassicalQSym :=
  symBasisM.constr ℚ fun lam ↦ ∑ α ∈ compsOfPartition lam, qsymM α

@[simp] theorem symIncludeLinear_symM (lam : Σ n : ℕ, n.Partition) :
    symIncludeLinear (symM lam) = ∑ α ∈ compsOfPartition lam, qsymM α := by
  rw [← symBasisM_apply lam, symIncludeLinear, Module.Basis.constr_basis]

theorem isAdjoint_nsymChi_symIncludeLinear :
    IsAdjoint nsymQSymPairing symHallPairing nsymChi.toLinearMap symIncludeLinear := by
  rw [isAdjoint_iff_basis nsymQSymPairing symHallPairing nsymChi.toLinearMap symIncludeLinear
    nsymBasisH symBasisM]
  intro α lam; rw [nsymBasisH_apply, symBasisM_apply]
  change symHallPairing (nsymChi (nsymH α)) (symM lam) =
    nsymQSymPairing (nsymH α) (symIncludeLinear (symM lam))
  rw [nsymChi_nsymH, symIncludeLinear_symM, areDualBases_symH_symM.apply, map_sum]
  simp only [nsymQSymPairing_nsymH_qsymM]
  by_cases h : partitionOfComp α = lam
  · rw [ite_eq_left h, Finset.sum_eq_single α]
    · simp
    · intro β _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (mem_compsOfPartition_iff.mpr h) hnot
  · rw [ite_eq_right h]; symm
    exact Finset.sum_eq_zero fun β hβ ↦ by
      simp [show α ≠ β from fun hEq ↦ h (hEq ▸ mem_compsOfPartition_iff.mp hβ)]

theorem symIncludeLinear_one : symIncludeLinear 1 = 1 := by
  apply ext_nsymQSymPairing_right; intro x
  have hadj := isAdjoint_nsymChi_symIncludeLinear x 1
  change symHallPairing (nsymChi x) 1 = nsymQSymPairing x (symIncludeLinear 1) at hadj
  rw [← hadj, isBialgPairing_symHallPairing.pairing_one_right,
    isBialgPairing_nsymQSymPairing.pairing_one_right, CoalgHomClass.counit_comp_apply]

theorem symIncludeLinear_mul (x y : Sym) :
    symIncludeLinear (x * y) = symIncludeLinear x * symIncludeLinear y := by
  apply ext_nsymQSymPairing_right; intro z
  have hadj := isAdjoint_nsymChi_symIncludeLinear z (x * y)
  change symHallPairing (nsymChi z) (x * y) = nsymQSymPairing z (symIncludeLinear (x * y)) at hadj
  rw [← hadj, isBialgPairing_symHallPairing.pairing_mul_right,
    isBialgPairing_nsymQSymPairing.pairing_mul_right,
    ← CoalgHomClass.map_comp_comul_apply nsymChi z]
  induction Coalgebra.comul (R := ℚ) z using TensorProduct.inductionOn with
  | add _ _ ht₁ ht₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ht₁, ht₂]
  | tmul u v =>
    rw [TensorProduct.map_tmul, tensorPairing_tmul, tensorPairing_tmul]
    exact congrArg₂ (· * ·) (isAdjoint_nsymChi_symIncludeLinear u x)
      (isAdjoint_nsymChi_symIncludeLinear v y)

/-- Canonical algebra inclusion `Sym →ₐ[ℚ] ClassicalQSym`. -/
noncomputable def symIncludeAlgHom : Sym →ₐ[ℚ] ClassicalQSym :=
  AlgHom.ofLinearMap symIncludeLinear symIncludeLinear_one symIncludeLinear_mul

/-- Canonical injective bialgebra and Hopf morphism `Sym →ₐc[ℚ] ClassicalQSym` sending
`m_λ ↦ ∑_{sort(α) = λ} M_α`. -/
noncomputable def symInclude : Sym →ₐc[ℚ] ClassicalQSym :=
  BialgHom.ofAlgHom symIncludeAlgHom
    (by
      apply AlgHom.toLinearMap_injective; refine symBasisM.ext fun lam ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, symBasisM_apply,
        AlgHom.coe_toLinearMap, Bialgebra.counitAlgHom_apply]
      change Coalgebra.counit (R := ℚ) (symIncludeLinear (symM lam)) =
        Coalgebra.counit (R := ℚ) (symM lam)
      rw [← isBialgPairing_nsymQSymPairing.pairing_one_left,
        ← isAdjoint_nsymChi_symIncludeLinear 1 (symM lam)]
      change symHallPairing (nsymChi 1) (symM lam) = Coalgebra.counit (R := ℚ) (symM lam)
      rw [map_one, isBialgPairing_symHallPairing.pairing_one_left])
    (by
      apply AlgHom.toLinearMap_injective; refine symBasisM.ext fun lam ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, symBasisM_apply,
        AlgHom.coe_toLinearMap, Bialgebra.comulAlgHom_apply]
      change TensorProduct.map symIncludeLinear symIncludeLinear
          (Coalgebra.comul (R := ℚ) (symM lam)) =
        Coalgebra.comul (R := ℚ) (symIncludeLinear (symM lam))
      symm; apply ext_tensorPairing_right; intro α β
      rw [← isBialgPairing_nsymQSymPairing.pairing_mul_left,
        ← isAdjoint_nsymChi_symIncludeLinear (nsymH α * nsymH β) (symM lam)]
      change symHallPairing (nsymChi (nsymH α * nsymH β)) (symM lam) = _
      rw [map_mul, isBialgPairing_symHallPairing.pairing_mul_left]
      induction Coalgebra.comul (R := ℚ) (symM lam) using TensorProduct.inductionOn with
      | add _ _ ht₁ ht₂ => rw [map_add, map_add, map_add, ht₁, ht₂]
      | tmul u v =>
        rw [TensorProduct.map_tmul, tensorPairing_tmul, tensorPairing_tmul]
        exact congrArg₂ (· * ·) (isAdjoint_nsymChi_symIncludeLinear (nsymH α) u)
          (isAdjoint_nsymChi_symIncludeLinear (nsymH β) v))

@[simp] theorem symInclude_symM (lam : Σ n : ℕ, n.Partition) :
    symInclude (symM lam) = ∑ α ∈ compsOfPartition lam, qsymM α := symIncludeLinear_symM lam
theorem isAdjoint_nsymChi_symInclude :
    IsAdjoint nsymQSymPairing symHallPairing nsymChi.toLinearMap symInclude.toLinearMap :=
  isAdjoint_nsymChi_symIncludeLinear
theorem symInclude_injective : Function.Injective symInclude := by
  intro x y hxy; refine symBasisM.ext_elem fun lam ↦ ?_
  have h1 : symHallPairing (symH lam) x = symHallPairing (symH lam) y := by
    obtain ⟨z, hz⟩ := nsymChi_surjective (symH lam)
    have hzx := isAdjoint_nsymChi_symInclude z x
    have hzy := isAdjoint_nsymChi_symInclude z y
    change symHallPairing (nsymChi z) x = nsymQSymPairing z (symInclude x) at hzx
    change symHallPairing (nsymChi z) y = nsymQSymPairing z (symInclude y) at hzy
    rw [← hz, hzx, hzy, hxy]
  rw [areDualBases_symBasisH_symBasisM.repr_left x lam,
    areDualBases_symBasisH_symBasisM.repr_left y lam]; simpa using h1

end ClassicalQSymHopf
end Papers.arxiv_2412_11013
