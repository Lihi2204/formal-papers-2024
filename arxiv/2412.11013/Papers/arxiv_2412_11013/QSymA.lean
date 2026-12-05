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

public import Papers.arxiv_2412_11013.ClassicalQSym
public import Papers.arxiv_2412_11013.NSymA
import Mathlib.Data.Finset.Sigma

/-!
# Colored Quasisymmetric Functions (`QSymA`) and Hopf Duality

Formalization of `QSymA A` (`QSym_A`) over `ℚ` in partially commutative colored variables, its
colored monomial basis `qsymAM` (`M_I`), quasishuffle product `M_I * M_J = ∑_{K ∈ I ⧢_Q J} M_K`,
size grading, deconcatenation coalgebra and graded connected Hopf algebra structures, Hopf duality
pairing `nsymAQSymAPairing` with `NSymA A`, antipode `S^*(M_I) = (-1)^{ℓ(I)} ∑_{J^r ⪰ I} M_J`,
uncoloring Hopf morphism `qsymAUncolor : QSymA A →ₐc[ℚ] ClassicalQSym` and unary isomorphism
`qsymAUncolorEquiv`, and all compiled examples of §2.4.2 (`arXiv:2412.11013v1`, L423–468, 2367–74).
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

open TensorProduct Coalgebra Bialgebra Finset
open scoped Coalgebra

/-! ### Part 1: Quasisymmetric Power Series, `QSymA` Carrier, Monomial Basis, and Size Grading -/

section CarrierBasisGrading

/-- A degree-bounded series `f : PCSeries A` is quasisymmetric if it is invariant under pullback
along every `φ : ℕ ↪o ℕ`, equivalently if same-sentence monomials have equal coefficients. -/
def IsQuasisymmSeries {A : Type*} (f : PCSeries A) : Prop :=
  ∀ φ : ℕ ↪o ℕ, PCSeries.pullbackSeries φ f = f

/-- Sentence-coefficient characterization of `IsQuasisymmSeries` (`main.tex` L431). -/
theorem isQuasisymmSeries_iff_coeff_eq {A : Type*} {f : PCSeries A} :
    IsQuasisymmSeries f ↔
      ∀ m₁ m₂ : PCMonomial A, m₁.toSentence = m₂.toSentence → f.coeff m₁ = f.coeff m₂ :=
  PCSeries.pullbackSeries_eq_self_iff f

namespace IsQuasisymmSeries
variable {A : Type*} {f g : PCSeries A}

theorem coeff_eq_of_toSentence_eq (hf : IsQuasisymmSeries f) {m₁ m₂ : PCMonomial A}
    (h : m₁.toSentence = m₂.toSentence) : f.coeff m₁ = f.coeff m₂ :=
  isQuasisymmSeries_iff_coeff_eq.mp hf m₁ m₂ h
theorem coeff_eq_coeff_stdMonomial (hf : IsQuasisymmSeries f) (m : PCMonomial A) :
    f.coeff m = f.coeff (PCMonomial.stdMonomial m.toSentence) :=
  hf.coeff_eq_of_toSentence_eq (PCMonomial.toSentence_stdMonomial m.toSentence).symm
theorem zero : IsQuasisymmSeries (0 : PCSeries A) := fun φ ↦ map_zero (PCSeries.pullbackSeries φ)
theorem one : IsQuasisymmSeries (1 : PCSeries A) := fun φ ↦ map_one (PCSeries.pullbackSeries φ)
theorem add (hf : IsQuasisymmSeries f) (hg : IsQuasisymmSeries g) : IsQuasisymmSeries (f + g) :=
  fun φ ↦ by rw [map_add, hf φ, hg φ]
theorem neg (hf : IsQuasisymmSeries f) : IsQuasisymmSeries (-f) := fun φ ↦ by rw [map_neg, hf φ]
theorem sub (hf : IsQuasisymmSeries f) (hg : IsQuasisymmSeries g) : IsQuasisymmSeries (f - g) :=
  fun φ ↦ by rw [map_sub, hf φ, hg φ]
theorem mul (hf : IsQuasisymmSeries f) (hg : IsQuasisymmSeries g) : IsQuasisymmSeries (f * g) :=
  fun φ ↦ by rw [map_mul, hf φ, hg φ]
theorem pow (hf : IsQuasisymmSeries f) (n : ℕ) : IsQuasisymmSeries (f ^ n) :=
  fun φ ↦ by rw [map_pow, hf φ]
theorem smul_rat (q : ℚ) (hf : IsQuasisymmSeries f) : IsQuasisymmSeries (q • f) :=
  fun φ ↦ by rw [map_smul, hf φ]
theorem algebraMap_mem (q : ℚ) : IsQuasisymmSeries (algebraMap ℚ (PCSeries A) q) :=
  fun φ ↦ (PCSeries.pullbackSeries φ).commutes q
end IsQuasisymmSeries

/-- Every permutation-invariant series in `PCSeries A` is quasisymmetric (`main.tex` L2389). -/
theorem isQuasisymmSeries_of_renameSeries_eq {A : Type*} [LinearOrder A] {f : PCSeries A}
    (hf : ∀ σ : Equiv.Perm ℕ, PCSeries.renameSeries σ f = f) : IsQuasisymmSeries f :=
  isQuasisymmSeries_iff_coeff_eq.mpr fun m₁ m₂ h ↦
    (PCSeries.renameSeries_eq_self_iff f).mp hf m₁ m₂ (congrArg Sentence.sort h)

/-- The `ℚ`-subalgebra of quasisymmetric formal power series inside `PCSeries A`. -/
noncomputable def qsymASubalgebra (A : Type*) : Subalgebra ℚ (PCSeries A) :=
  { carrier := {f | IsQuasisymmSeries f}, mul_mem' := fun hf hg ↦ hf.mul hg,
    one_mem' := IsQuasisymmSeries.one, add_mem' := fun hf hg ↦ hf.add hg,
    zero_mem' := IsQuasisymmSeries.zero, algebraMap_mem' := IsQuasisymmSeries.algebraMap_mem }

@[simp] theorem mem_qsymASubalgebra_iff {A : Type*} {f : PCSeries A} :
    f ∈ qsymASubalgebra A ↔ IsQuasisymmSeries f := Iff.rfl

/-- Colored quasisymmetric functions `QSym_A` over `ℚ` (`main.tex` L431). -/
@[ext] structure QSymA (A : Type*) where
  /-- The underlying formal power series in `PCSeries A`. -/
  val : PCSeries A
  /-- Invariance under pullback along all strictly increasing index embeddings `ℕ ↪o ℕ`. -/
  isQuasisymm : IsQuasisymmSeries val

namespace QSymA
variable {A : Type*}

theorem val_injective : Function.Injective (val (A := A)) := fun _ _ h ↦ QSymA.ext h

noncomputable instance instZero : Zero (QSymA A) := ⟨⟨0, IsQuasisymmSeries.zero⟩⟩
noncomputable instance instOne : One (QSymA A) := ⟨⟨1, IsQuasisymmSeries.one⟩⟩
noncomputable instance instAdd : Add (QSymA A) :=
  ⟨fun f g ↦ ⟨f.val + g.val, f.isQuasisymm.add g.isQuasisymm⟩⟩
noncomputable instance instNeg : Neg (QSymA A) := ⟨fun f ↦ ⟨-f.val, f.isQuasisymm.neg⟩⟩
noncomputable instance instSub : Sub (QSymA A) :=
  ⟨fun f g ↦ ⟨f.val - g.val, f.isQuasisymm.sub g.isQuasisymm⟩⟩
noncomputable instance instMul : Mul (QSymA A) :=
  ⟨fun f g ↦ ⟨f.val * g.val, f.isQuasisymm.mul g.isQuasisymm⟩⟩
noncomputable instance instSMulNat : SMul ℕ (QSymA A) :=
  ⟨fun n f ↦ ⟨n • f.val, fun φ ↦ by rw [map_nsmul, f.isQuasisymm φ]⟩⟩
noncomputable instance instSMulInt : SMul ℤ (QSymA A) :=
  ⟨fun z f ↦ ⟨z • f.val, fun φ ↦ by rw [map_zsmul, f.isQuasisymm φ]⟩⟩
noncomputable instance instSMulRat : SMul ℚ (QSymA A) :=
  ⟨fun q f ↦ ⟨q • f.val, f.isQuasisymm.smul_rat q⟩⟩

noncomputable instance instAddCommGroup : AddCommGroup (QSymA A) :=
  { add_assoc := fun _ _ _ ↦ QSymA.ext (add_assoc _ _ _)
    zero_add := fun _ ↦ QSymA.ext (zero_add _), add_zero := fun _ ↦ QSymA.ext (add_zero _)
    nsmul := fun n f ↦ n • f, nsmul_zero := fun _ ↦ QSymA.ext (zero_smul ℕ _)
    nsmul_succ := fun _ _ ↦ QSymA.ext (succ_nsmul _ _), zsmul := fun z f ↦ z • f
    zsmul_zero' := fun _ ↦ QSymA.ext (zero_smul ℤ _)
    zsmul_succ' := fun n f ↦ QSymA.ext (SubNegMonoid.zsmul_succ' n f.val)
    zsmul_neg' := fun n f ↦ QSymA.ext (SubNegMonoid.zsmul_neg' n f.val)
    neg_add_cancel := fun _ ↦ QSymA.ext (neg_add_cancel _)
    add_comm := fun _ _ ↦ QSymA.ext (add_comm _ _)
    sub_eq_add_neg := fun _ _ ↦ QSymA.ext (sub_eq_add_neg _ _) }

noncomputable instance instRing : Ring (QSymA A) :=
  { instAddCommGroup with
    mul_assoc := fun _ _ _ ↦ QSymA.ext (mul_assoc _ _ _)
    one_mul := fun _ ↦ QSymA.ext (one_mul _), mul_one := fun _ ↦ QSymA.ext (mul_one _)
    left_distrib := fun _ _ _ ↦ QSymA.ext (left_distrib _ _ _)
    right_distrib := fun _ _ _ ↦ QSymA.ext (right_distrib _ _ _)
    zero_mul := fun _ ↦ QSymA.ext (zero_mul _), mul_zero := fun _ ↦ QSymA.ext (mul_zero _)
    natCast := fun n ↦ ⟨(n : PCSeries A), fun φ ↦ map_natCast (PCSeries.pullbackSeries φ) n⟩
    natCast_zero := QSymA.ext Nat.cast_zero, natCast_succ := fun n ↦ QSymA.ext (Nat.cast_succ n)
    intCast := fun z ↦ ⟨(z : PCSeries A), fun φ ↦ map_intCast (PCSeries.pullbackSeries φ) z⟩
    intCast_ofNat := fun n ↦ QSymA.ext (Int.cast_natCast n)
    intCast_negSucc := fun n ↦ QSymA.ext (Int.cast_negSucc n)
    npow := fun n f ↦ ⟨f.val ^ n, f.isQuasisymm.pow n⟩
    npow_zero := fun _ ↦ QSymA.ext (pow_zero _)
    npow_succ := fun n f ↦ QSymA.ext (pow_succ f.val n) }

noncomputable instance instAlgebraRat : Algebra ℚ (QSymA A) where
  algebraMap :=
    { toFun := fun q ↦ ⟨algebraMap ℚ (PCSeries A) q, IsQuasisymmSeries.algebraMap_mem q⟩
      map_one' := QSymA.ext (map_one _), map_mul' := fun _ _ ↦ QSymA.ext (map_mul _ _ _)
      map_zero' := QSymA.ext (map_zero _), map_add' := fun _ _ ↦ QSymA.ext (map_add _ _ _) }
  commutes' q f := QSymA.ext (Algebra.commutes q f.val)
  smul_def' q f := QSymA.ext (Algebra.smul_def q f.val)

@[simp] theorem val_zero : (0 : QSymA A).val = 0 := rfl
@[simp] theorem val_one : (1 : QSymA A).val = 1 := rfl
@[simp] theorem val_add (f g : QSymA A) : (f + g).val = f.val + g.val := rfl
@[simp] theorem val_neg (f : QSymA A) : (-f).val = -f.val := rfl
@[simp] theorem val_sub (f g : QSymA A) : (f - g).val = f.val - g.val := rfl
@[simp] theorem val_mul (f g : QSymA A) : (f * g).val = f.val * g.val := rfl
@[simp] theorem val_pow (f : QSymA A) (n : ℕ) : (f ^ n).val = f.val ^ n := rfl
@[simp] theorem val_smul (q : ℚ) (f : QSymA A) : (q • f).val = q • f.val := rfl
@[simp] theorem val_natCast (n : ℕ) : ((n : QSymA A)).val = (n : PCSeries A) := rfl
@[simp] theorem val_intCast (z : ℤ) : ((z : QSymA A)).val = (z : PCSeries A) := rfl
@[simp] theorem val_algebraMap (q : ℚ) :
    (algebraMap ℚ (QSymA A) q).val = algebraMap ℚ (PCSeries A) q := rfl
@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → QSymA A) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical induction s using Finset.induction_on with
  | empty => rfl | @insert a s ha ih => simp [ha, ih]
end QSymA

variable {A : Type*}

/-- Canonical `ℚ`-algebra equivalence between `QSymA A` and `qsymASubalgebra A`. -/
noncomputable def qsymASubalgebraEquiv : QSymA A ≃ₐ[ℚ] qsymASubalgebra A :=
  { toFun := fun f ↦ ⟨f.val, f.isQuasisymm⟩, invFun := fun f ↦ ⟨f.1, f.2⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

@[simp] theorem coe_qsymASubalgebraEquiv_apply (f : QSymA A) :
    (qsymASubalgebraEquiv f : PCSeries A) = f.val := rfl

/-- Injective `ℚ`-algebra inclusion of `QSymA A` into `PCSeries A`. -/
noncomputable def qsymAToPCSeries : QSymA A →ₐ[ℚ] PCSeries A :=
  { toFun := QSymA.val, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
    map_zero' := rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

@[simp] theorem qsymAToPCSeries_apply (f : QSymA A) : qsymAToPCSeries f = f.val := rfl
theorem qsymAToPCSeries_injective : Function.Injective (qsymAToPCSeries (A := A)) :=
  QSymA.val_injective

/-- Colored monomial quasisymmetric function `M_I` (`main.tex` L437–L439). -/
noncomputable def qsymAM (I : Sentence A) : QSymA A where
  val :=
    { coeff := fun m ↦ @ite _ (m.toSentence = I) (Classical.propDecidable _) 1 0
      bdd := ⟨I.size, fun m hm ↦ ite_eq_right fun h ↦ by
        rw [← PCMonomial.size_toSentence, h] at hm; exact Nat.lt_irrefl _ hm⟩ }
  isQuasisymm φ := by
    ext m; rw [PCSeries.pullbackSeries_apply_coeff]; dsimp only
    rw [PCMonomial.toSentence_mapOrderEmb]

theorem val_qsymAM_coeff (I : Sentence A) (m : PCMonomial A) [Decidable (m.toSentence = I)] :
    (qsymAM I).val.coeff m = if m.toSentence = I then 1 else 0 := by dsimp [qsymAM]; congr
@[simp] theorem val_qsymAM_coeff_of_eq {I : Sentence A} {m : PCMonomial A}
    (h : m.toSentence = I) : (qsymAM I).val.coeff m = 1 := by
  classical rw [val_qsymAM_coeff, ite_eq_left h]
@[simp] theorem val_qsymAM_coeff_of_ne {I : Sentence A} {m : PCMonomial A}
    (h : m.toSentence ≠ I) : (qsymAM I).val.coeff m = 0 := by
  classical rw [val_qsymAM_coeff, ite_eq_right h]

/-- Explicit strictly-increasing-index expansion of `M_I` (`main.tex` L438). -/
theorem val_qsymAM_coeff_ofStrictInc (I : Sentence A) (j : Fin (List.length I) → ℕ)
    (hj : StrictMono j) : (qsymAM I).val.coeff (PCMonomial.ofStrictInc I j hj) = 1 :=
  val_qsymAM_coeff_of_eq (PCMonomial.toSentence_ofStrictInc I j hj)

/-- Characterization of monomials appearing in `M_I` with coefficient `1` (`main.tex` L438). -/
theorem val_qsymAM_coeff_eq_one_iff (I : Sentence A) (m : PCMonomial A) :
    (qsymAM I).val.coeff m = 1 ↔
      ∃ (j : Fin (List.length I) → ℕ) (hj : StrictMono j), m = PCMonomial.ofStrictInc I j hj := by
  rw [← PCMonomial.toSentence_eq_iff_exists_ofStrictInc]
  by_cases h : m.toSentence = I <;> simp [h]

@[simp] theorem qsymAM_nil : qsymAM ([] : Sentence A) = 1 := by
  apply QSymA.ext; ext m; by_cases hm : m = 1
  · subst hm; simp
  · rw [val_qsymAM_coeff_of_ne (mt PCMonomial.toSentence_eq_nil_iff.mp hm),
      QSymA.val_one, PCSeries.one_coeff_of_ne hm]

/-- Linear coordinate functional extracting `[M_I](f)` in `QSymA A` via `stdMonomial I`. -/
def qsymACoeffM (I : Sentence A) : QSymA A →ₗ[ℚ] ℚ :=
  { toFun := fun f ↦ f.val.coeff (PCMonomial.stdMonomial I),
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

theorem qsymACoeffM_def (I : Sentence A) (f : QSymA A) :
    qsymACoeffM I f = f.val.coeff (PCMonomial.stdMonomial I) := rfl
theorem val_coeff_eq_qsymACoeffM (f : QSymA A) (m : PCMonomial A) :
    f.val.coeff m = qsymACoeffM m.toSentence f := f.isQuasisymm.coeff_eq_coeff_stdMonomial m

@[simp] theorem qsymACoeffM_qsymAM (I J : Sentence A) [Decidable (J = I)] :
    qsymACoeffM I (qsymAM J) = if J = I then 1 else 0 := by
  classical
  rw [qsymACoeffM_def, val_qsymAM_coeff, PCMonomial.toSentence_stdMonomial]
  by_cases h : I = J
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

theorem qsymACoeffM_qsymAM_self (I : Sentence A) : qsymACoeffM I (qsymAM I) = 1 := by
  classical simp
theorem qsymACoeffM_qsymAM_of_ne {I J : Sentence A} (h : J ≠ I) :
    qsymACoeffM I (qsymAM J) = 0 := by classical simp [h]
@[simp] theorem qsymACoeffM_one (I : Sentence A) [Decidable (I = [])] :
    qsymACoeffM I (1 : QSymA A) = if I = [] then 1 else 0 := by
  classical rw [← qsymAM_nil, qsymACoeffM_qsymAM]; by_cases h : I = [] <;> simp [h]

/-- Extensionality for `QSymA A` in terms of sentence coordinates `qsymACoeffM` (for any `A`). -/
theorem ext_qsymACoeffM {f g : QSymA A}
    (h : ∀ I : Sentence A, qsymACoeffM I f = qsymACoeffM I g) : f = g := by
  apply QSymA.ext; ext m; rw [val_coeff_eq_qsymACoeffM, val_coeff_eq_qsymACoeffM, h m.toSentence]

theorem qsymAM_injective : Function.Injective (qsymAM (A := A)) := fun I J h ↦ by
  classical exact (by simpa [qsymACoeffM_qsymAM] using congrArg (qsymACoeffM I) h : J = I).symm
@[simp] theorem qsymAM_inj {I J : Sentence A} : qsymAM I = qsymAM J ↔ I = J :=
  qsymAM_injective.eq_iff
@[simp] theorem qsymAM_ne_zero (I : Sentence A) : qsymAM I ≠ 0 := fun h ↦
  one_ne_zero <| (qsymACoeffM_qsymAM_self I).symm.trans <|
    (congrArg (qsymACoeffM I) h).trans (map_zero _)

/-- Degree-`n` homogeneous submodule of `QSymA A`. -/
def qsymAGrade (n : ℕ) : Submodule ℚ (QSymA A) where
  carrier := {f | ∀ I : Sentence A, I.size ≠ n → qsymACoeffM I f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg I hI := by rw [map_add, hf I hI, hg I hI, add_zero]
  smul_mem' _ _ hf I hI := by rw [map_smul, hf I hI, smul_zero]

@[simp] theorem mem_qsymAGrade_iff {n : ℕ} {f : QSymA A} :
    f ∈ qsymAGrade n ↔ ∀ I : Sentence A, I.size ≠ n → qsymACoeffM I f = 0 := Iff.rfl
theorem qsymAM_mem_qsymAGrade (I : Sentence A) : qsymAM I ∈ qsymAGrade I.size := by
  classical intro J hJ; rw [qsymACoeffM_qsymAM, ite_eq_right]; rintro rfl; exact hJ rfl

/-- Finite set of all sentences over a finite alphabet `A` of total color size `n`. -/
def sentencesOfSize [Fintype A] (n : ℕ) : Finset (Sentence A) :=
  (Finset.univ : Finset {I : Sentence A // I.size = n}).map ⟨Subtype.val, Subtype.val_injective⟩

@[simp] theorem mem_sentencesOfSize_iff [Fintype A] {n : ℕ} {I : Sentence A} :
    I ∈ sentencesOfSize n ↔ I.size = n := by
  simp only [sentencesOfSize, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨J, hJ⟩ ↦ hJ ▸ J.2, fun h ↦ ⟨⟨I, h⟩, rfl⟩⟩

@[simp] theorem sentencesOfSize_zero [Fintype A] : sentencesOfSize (A := A) 0 = {[]} := by
  ext I; simp [Sentence.size_eq_zero_iff]

/-- Finite set of all sentences over a finite alphabet `A` of total color size at most `N`. -/
def sentencesLeSize [Fintype A] (N : ℕ) : Finset (Sentence A) :=
  (Finset.range (N + 1)).disjiUnion sentencesOfSize
    (show (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint sentencesOfSize from
      fun _ _ _ _ hmn ↦ Finset.disjoint_left.mpr fun _ hm hn ↦
        hmn ((mem_sentencesOfSize_iff.mp hm).symm.trans (mem_sentencesOfSize_iff.mp hn)))

@[simp] theorem mem_sentencesLeSize_iff [Fintype A] {N : ℕ} {I : Sentence A} :
    I ∈ sentencesLeSize N ↔ I.size ≤ N := by
  simp only [sentencesLeSize, Finset.mem_disjiUnion, Finset.mem_range, mem_sentencesOfSize_iff]
  exact ⟨fun ⟨_, _, hI⟩ ↦ by omega, fun h ↦ ⟨I.size, by omega, rfl⟩⟩

theorem qsymACoeffM_linearCombination (l : Sentence A →₀ ℚ) (I : Sentence A) :
    qsymACoeffM I (Finsupp.linearCombination ℚ qsymAM l) = l I := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul, qsymACoeffM_qsymAM, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hI : I ∈ l.support
  · rw [Finset.sum_eq_single I (fun _ _ hne ↦ ite_eq_right hne) fun hnot ↦ absurd hI hnot]; simp
  · rw [Finset.sum_eq_zero fun J hJ ↦ ite_eq_right fun hEq : J = I ↦ hI (hEq ▸ hJ)]
    exact (Finsupp.notMem_support_iff.mp hI).symm

/-- Linear equivalence identifying `QSymA A` (for finite `A`) with `Sentence A →₀ ℚ`. -/
noncomputable def qsymARepr [Fintype A] : QSymA A ≃ₗ[ℚ] (Sentence A →₀ ℚ) where
  toFun f := Finsupp.onFinset (sentencesLeSize f.val.bdd.choose) (fun I ↦ qsymACoeffM I f)
    fun I hI ↦ mem_sentencesLeSize_iff.mpr <| not_lt.mp fun hlt ↦ hI <| by
      have hsz : (PCMonomial.stdMonomial I).size = I.size := by
        rw [← PCMonomial.size_toSentence, PCMonomial.toSentence_stdMonomial]
      exact f.val.bdd.choose_spec (PCMonomial.stdMonomial I) (hsz ▸ hlt)
  invFun l := Finsupp.linearCombination ℚ qsymAM l
  left_inv f := ext_qsymACoeffM fun I ↦ qsymACoeffM_linearCombination _ I
  right_inv l := Finsupp.ext fun I ↦ qsymACoeffM_linearCombination l I
  map_add' _ _ := by ext I; simp
  map_smul' _ _ := by ext I; simp

@[simp] theorem qsymARepr_apply [Fintype A] (f : QSymA A) (I : Sentence A) :
    qsymARepr f I = qsymACoeffM I f := rfl

/-- Colored monomial basis `{M_I}_{I : Sentence A}` of `QSymA A` (`main.tex` L438–L439). -/
noncomputable def qsymABasisM [Fintype A] : Module.Basis (Sentence A) ℚ (QSymA A) :=
  Module.Basis.ofRepr qsymARepr

@[simp] theorem qsymABasisM_apply [Fintype A] (I : Sentence A) : qsymABasisM I = qsymAM I := by
  change Finsupp.linearCombination ℚ qsymAM (Finsupp.single I 1) = qsymAM I
  rw [Finsupp.linearCombination_single, one_smul]
@[simp] theorem qsymABasisM_repr_apply [Fintype A] (f : QSymA A) (I : Sentence A) :
    qsymABasisM.repr f I = qsymACoeffM I f := rfl

theorem eq_sum_sentencesOfSize_qsymACoeffM_smul_qsymAM [Fintype A] {n : ℕ} {f : QSymA A}
    (hf : f ∈ qsymAGrade n) : f = ∑ I ∈ sentencesOfSize n, qsymACoeffM I f • qsymAM I := by
  classical
  refine ext_qsymACoeffM fun J ↦ ?_; rw [map_sum]
  simp only [map_smul, qsymACoeffM_qsymAM, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hJ : J.size = n
  · rw [Finset.sum_eq_single J (fun _ _ hne ↦ ite_eq_right hne)
      fun hnot ↦ absurd (mem_sentencesOfSize_iff.mpr hJ) hnot]; simp
  · rw [hf J hJ]
    exact (Finset.sum_eq_zero fun I hI ↦ ite_eq_right fun hEq : I = J ↦
      hJ (hEq ▸ mem_sentencesOfSize_iff.mp hI)).symm

/-- Decomposition linear map for the size grading on `QSymA A`. -/
noncomputable def qsymADecompose [Fintype A] :
    QSymA A →ₗ[ℚ] DirectSum ℕ (fun n ↦ qsymAGrade (A := A) n) :=
  qsymABasisM.constr ℚ fun I ↦
    DirectSum.lof ℚ ℕ (fun n ↦ qsymAGrade (A := A) n) I.size ⟨qsymAM I, qsymAM_mem_qsymAGrade I⟩

@[simp] theorem qsymADecompose_qsymAM [Fintype A] (I : Sentence A) :
    qsymADecompose (qsymAM I) =
      DirectSum.lof ℚ ℕ (fun n ↦ qsymAGrade (A := A) n) I.size
        ⟨qsymAM I, qsymAM_mem_qsymAGrade I⟩ := by
  simpa [qsymADecompose] using qsymABasisM.constr_basis (S := ℚ)
    (fun J ↦ DirectSum.lof ℚ ℕ (fun n ↦ qsymAGrade (A := A) n) J.size
      ⟨qsymAM J, qsymAM_mem_qsymAGrade J⟩) I

noncomputable instance instDecompositionQsymAGrade [Fintype A] :
    DirectSum.Decomposition (qsymAGrade (A := A)) :=
  DirectSum.Decomposition.ofLinearMap qsymAGrade qsymADecompose
    (qsymABasisM.ext fun I ↦ by simp)
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      have hx_eq := eq_sum_sentencesOfSize_qsymACoeffM_smul_qsymAM x.2
      conv_lhs => rw [hx_eq]
      rw [map_sum]
      have hmem : ∀ {J : Sentence A} {m : ℕ}, J.size = m → qsymAM J ∈ qsymAGrade m :=
        fun h ↦ h ▸ qsymAM_mem_qsymAGrade _
      have hterm : ∀ (I : Sentence A) (hI : I ∈ sentencesOfSize n),
          qsymADecompose (qsymACoeffM I x.1 • qsymAM I) =
            DirectSum.lof ℚ ℕ (fun m ↦ qsymAGrade (A := A) m) n
              (qsymACoeffM I x.1 • ⟨qsymAM I, hmem (mem_sentencesOfSize_iff.mp hI)⟩) :=
        fun I hI ↦ by
          have hw : I.size = n := mem_sentencesOfSize_iff.mp hI
          rw [map_smul, qsymADecompose_qsymAM, ← map_smul]; subst hw; rfl
      rw [← Finset.sum_attach (sentencesOfSize n),
        Finset.sum_congr rfl (fun I _ ↦ hterm I.1 I.2), ← map_sum]
      congr 1; ext1; simp only [Submodule.coe_sum, SetLike.val_smul]
      exact (Finset.sum_attach (sentencesOfSize n)
        (fun I ↦ qsymACoeffM I x.1 • qsymAM I)).trans hx_eq.symm)

end CarrierBasisGrading

/-! ### Part 2: Shuffle, Master Factor-Pair Identity, and Quasishuffle Multiplication -/

section QuasishuffleProduct

namespace Sentence
variable {A : Type*}

/-- Usual shuffle `I ⧢ J` of two sentences as a multiset of sentences (`main.tex` L447–L450). -/
def shuffle : Sentence A → Sentence A → Multiset (Sentence A)
  | [], J => {J}
  | I, [] => {I}
  | w :: I, v :: J => (shuffle I (v :: J)).map (w :: ·) + (shuffle (w :: I) J).map (v :: ·)

@[simp] theorem shuffle_nil_left (J : Sentence A) : shuffle ([] : Sentence A) J = {J} := by
  cases J <;> simp [shuffle]
@[simp] theorem shuffle_nil_right (I : Sentence A) : shuffle I ([] : Sentence A) = {I} := by
  cases I <;> simp [shuffle]
@[simp] theorem shuffle_cons_cons (w : NonemptyWord A) (I : Sentence A) (v : NonemptyWord A)
    (J : Sentence A) : shuffle (w :: I) (v :: J) =
      (shuffle I (v :: J)).map (w :: ·) + (shuffle (w :: I) J).map (v :: ·) := by simp [shuffle]

/-- Every usual shuffle of `I` and `J` occurs in `I ⧢_Q J` (`main.tex` L447). -/
theorem shuffle_le_quasishuffle : ∀ (I J : Sentence A), shuffle I J ≤ quasishuffle I J
  | [], _ => by simp
  | _ :: _, [] => by simp
  | w :: I, v :: J => by
    rcases Multiset.le_iff_exists_add.mp (shuffle_le_quasishuffle I (v :: J)) with ⟨u₁, hu₁⟩
    rcases Multiset.le_iff_exists_add.mp (shuffle_le_quasishuffle (w :: I) J) with ⟨u₂, hu₂⟩
    rw [shuffle_cons_cons, quasishuffle_cons_cons, hu₁, hu₂, Multiset.map_add, Multiset.map_add]
    exact Multiset.le_iff_exists_add.mpr
      ⟨u₁.map (w :: ·) + u₂.map (v :: ·) + (quasishuffle I J).map ((w ++ v) :: ·), by ac_rfl⟩
end Sentence

variable {A : Type*}

private lemma list_eq_of_pairwise_lt : ∀ {l₁ l₂ : List ℕ},
    l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | a :: _, [], _, _, h => nomatch (h a).mp List.mem_cons_self
  | [], b :: _, _, _, h => nomatch (h b).mpr List.mem_cons_self
  | a :: l₁, b :: l₂, hp₁, hp₂, h => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with rfl | ha₂
      · rfl
      · rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with rfl | hb₁
        · rfl
        · exact absurd (lt_trans (hp₁.1 b hb₁) (hp₂.1 a ha₂)) (lt_irrefl a)
    subst hab
    refine congrArg (a :: ·) (list_eq_of_pairwise_lt hp₁.2 hp₂.2 fun x ↦
      ⟨fun hx ↦ (List.mem_cons.mp ((h x).mp (List.mem_cons_of_mem a hx))).resolve_left
          (hp₁.1 x hx).ne',
        fun hx ↦ (List.mem_cons.mp ((h x).mpr (List.mem_cons_of_mem a hx))).resolve_left
          (hp₂.1 x hx).ne'⟩)

private lemma map_val_flatten_eq_filter (L : WeakSentence A) :
    (WeakSentence.flatten L).map NonemptyWord.val = L.filter (fun l ↦ !l.isEmpty) := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    by_cases hl : l = []
    · subst hl; simp [ih]
    · have hne : (!l.isEmpty) = true := by cases l with | nil => contradiction | cons _ _ => rfl
      simp [hl, hne, ih]

private lemma flatten_map_range_wordAt {N : ℕ} {m : PCMonomial A}
    (hs : m.support ⊆ Finset.range N) :
    WeakSentence.flatten ((List.range N).map m.wordAt) = m.toSentence := by
  apply List.map_injective_iff.mpr fun _ _ h ↦ NonemptyWord.ext h
  rw [map_val_flatten_eq_filter, List.filter_map, PCMonomial.map_val_toSentence]
  refine congrArg (List.map m.wordAt)
    (list_eq_of_pairwise_lt (List.Pairwise.filter _ List.pairwise_lt_range)
      (Finset.sortedLT_sort m.support).pairwise fun i ↦ ?_)
  simp only [List.mem_filter, List.mem_range, Function.comp_apply, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, Finset.mem_sort, ← m.mem_support_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_range.mp (hs h), h⟩⟩

private lemma wordAt_stdMonomial_of_lt {K : Sentence A} {i : ℕ} (hi : i < List.length K) :
    (PCMonomial.stdMonomial K).wordAt i = K[i].val :=
  PCMonomial.wordAt_ofStrictInc_apply K (fun k : Fin (List.length K) ↦ k.1) Fin.val_strictMono
    ⟨i, hi⟩
private lemma wordAt_stdMonomial_of_ge {K : Sentence A} {i : ℕ} (hi : List.length K ≤ i) :
    (PCMonomial.stdMonomial K).wordAt i = [] :=
  PCMonomial.wordAt_ofStrictInc_of_notMem K _ Fin.val_strictMono fun k _ ↦ by have := k.2; omega
private lemma support_stdMonomial (K : Sentence A) :
    (PCMonomial.stdMonomial K).support = Finset.range (List.length K) := by
  ext i; rw [(PCMonomial.stdMonomial K).mem_support_iff, Finset.mem_range]
  by_cases hi : i < List.length K
  · rw [wordAt_stdMonomial_of_lt hi]; exact ⟨fun _ ↦ hi, fun _ ↦ K[i].ne_nil⟩
  · rw [wordAt_stdMonomial_of_ge (Nat.le_of_not_lt hi)]; simp [hi]

private lemma sum_factorPairs_stdMonomial {M : Type*} [AddCommMonoid M] (K : Sentence A)
    (F : Sentence A → Sentence A → M) :
    ∑ p ∈ PCMonomial.factorPairs (PCMonomial.stdMonomial K), F p.1.toSentence p.2.toSentence =
      ∑ Z ∈ WeakSentence.rightContainedFinset K,
        F (WeakSentence.rightDiv K Z).flatten Z.flatten := by
  have hzip_of : ∀ p ∈ PCMonomial.factorPairs (PCMonomial.stdMonomial K),
      List.zipWith (· ++ ·) ((List.range K.length).map p.1.wordAt)
        ((List.range K.length).map p.2.wordAt) = K.map NonemptyWord.val := fun p hp ↦
    List.ext_getElem (by simp) fun i hi1 _ ↦ by
      have hi : i < List.length K := by simpa using hi1
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range,
        ← PCMonomial.mul_wordAt, PCMonomial.mem_factorPairs_iff.mp hp, wordAt_stdMonomial_of_lt hi]
  refine Finset.sum_bij (fun p _ ↦ (List.range K.length).map p.2.wordAt)
    (fun p hp ↦ WeakSentence.mem_rightContainedFinset_iff.mpr
      (WeakSentence.rightDiv_unique (by simp) (by simp) (hzip_of p hp)).1) ?_ ?_ ?_
  · intro p₁ hp₁ p₂ hp₂ hZ
    have hm₁ := PCMonomial.mem_factorPairs_iff.mp hp₁
    have hm₂ := PCMonomial.mem_factorPairs_iff.mp hp₂
    have hsup₁ : p₁.1.support ∪ p₁.2.support = Finset.range (List.length K) := by
      rw [← PCMonomial.mul_support, hm₁, support_stdMonomial]
    have hsup₂ : p₂.1.support ∪ p₂.2.support = Finset.range (List.length K) := by
      rw [← PCMonomial.mul_support, hm₂, support_stdMonomial]
    have hp2_eq : p₁.2 = p₂.2 := PCMonomial.ext_wordAt fun i ↦ by
      by_cases hi : i < List.length K
      · simpa [hi, Sentence.length_eq_list_length] using
          congrArg (fun L : WeakSentence A ↦ L[i]?) hZ
      · rw [PCMonomial.wordAt_eq_nil_of_notMem fun hm ↦
            hi (Finset.mem_range.mp (hsup₁ ▸ Finset.mem_union_right _ hm)),
          PCMonomial.wordAt_eq_nil_of_notMem fun hm ↦
            hi (Finset.mem_range.mp (hsup₂ ▸ Finset.mem_union_right _ hm))]
    refine Prod.ext (PCMonomial.ext_wordAt fun i ↦ ?_) hp2_eq
    have hw : p₁.1.wordAt i ++ p₁.2.wordAt i = p₂.1.wordAt i ++ p₂.2.wordAt i := by
      rw [← PCMonomial.mul_wordAt, ← PCMonomial.mul_wordAt, hm₁, hm₂]
    rw [hp2_eq] at hw; exact List.append_inj_left' hw rfl
  · intro Z hZ
    have hrc := WeakSentence.mem_rightContainedFinset_iff.mp hZ
    let Y := WeakSentence.rightDiv K Z
    have hYlen : Y.length = List.length K := WeakSentence.length_rightDiv hrc.1
    have hZlen : Z.length = List.length K := hrc.1
    let m₁ := PCMonomial.ofSupportSubset (Finset.range K.length)
      (fun i ↦ if hi : i < List.length K then Y[i]'(hYlen ▸ hi) else [])
      (fun i hi ↦ by simp [Sentence.length_eq_list_length] at hi; simp [hi])
    let m₂ := PCMonomial.ofSupportSubset (Finset.range K.length)
      (fun i ↦ if hi : i < List.length K then Z[i]'(hZlen ▸ hi) else [])
      (fun i hi ↦ by simp [Sentence.length_eq_list_length] at hi; simp [hi])
    refine ⟨(m₁, m₂), PCMonomial.mem_factorPairs_iff.mpr (PCMonomial.ext_wordAt fun i ↦ ?_), ?_⟩
    · simp only [PCMonomial.mul_wordAt, m₁, m₂, PCMonomial.wordAt_ofSupportSubset]
      by_cases hi : i < List.length K
      · simp only [hi, ↓reduceDIte, wordAt_stdMonomial_of_lt hi]
        simpa [Y, hYlen, hZlen, hi] using congrArg (fun L : List (List A) ↦ L[i]?)
          (WeakSentence.rightDiv_append_eq_of_rightContained hrc)
      · simp [hi, wordAt_stdMonomial_of_ge (Nat.le_of_not_lt hi)]
    · exact List.ext_getElem (by simp [hZlen]) fun i hi1 _ ↦ by
        have hi : i < List.length K := by simpa using hi1
        simp [m₂, hi]
  · intro p hp
    have hsup : p.1.support ∪ p.2.support = Finset.range K.length := by
      rw [← PCMonomial.mul_support, PCMonomial.mem_factorPairs_iff.mp hp, support_stdMonomial,
        Sentence.length_eq_list_length]
    rw [← (WeakSentence.rightDiv_unique (by simp) (by simp) (hzip_of p hp)).2,
      flatten_map_range_wordAt (hsup ▸ Finset.subset_union_left),
      flatten_map_range_wordAt (hsup ▸ Finset.subset_union_right)]

/-- Sentence-coordinate formula for multiplication in `QSymA A`. -/
theorem qsymACoeffM_mul (f g : QSymA A) (K : Sentence A) :
    qsymACoeffM K (f * g) = ∑ Z ∈ WeakSentence.rightContainedFinset K,
      qsymACoeffM (WeakSentence.rightDiv K Z).flatten f * qsymACoeffM Z.flatten g := by
  rw [qsymACoeffM_def, QSymA.val_mul, PCSeries.mul_coeff, Finset.sum_congr rfl fun p _ ↦ by
    rw [val_coeff_eq_qsymACoeffM, val_coeff_eq_qsymACoeffM]]
  exact sum_factorPairs_stdMonomial K fun I J ↦ qsymACoeffM I f * qsymACoeffM J g

private lemma multiset_sum_ite_eq_count {α : Type*} [DecidableEq α] (M : Multiset α) (x : α) :
    (M.map fun y ↦ if y = x then (1 : ℚ) else 0).sum = (M.count x : ℚ) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih]
    by_cases hax : a = x
    · subst hax; simp [add_comm]
    · simp [hax, Ne.symm hax]

/-- Quasishuffle product formula `M_I * M_J = ∑_{K ∈ I ⧢_Q J} M_K` (`main.tex` L457). -/
theorem qsymAM_mul (I J : Sentence A) :
    qsymAM I * qsymAM J = ((Sentence.quasishuffle I J).map qsymAM).sum := by
  classical
  refine ext_qsymACoeffM fun K ↦ ?_
  rw [qsymACoeffM_mul, map_multiset_sum, Multiset.map_map]
  have hfun : (qsymACoeffM K ∘ qsymAM) = fun L : Sentence A ↦ if L = K then (1 : ℚ) else 0 := by
    funext L; simp
  rw [hfun, multiset_sum_ite_eq_count, Sentence.quasishuffle_count_eq_card_quasishufflePairs]
  have hcard : (Sentence.quasishufflePairs I J K).card =
      ((WeakSentence.rightContainedFinset K).filter
        fun Z ↦ (WeakSentence.rightDiv K Z).flatten = I ∧ Z.flatten = J).card := by
    refine Finset.card_bij (fun yz _ ↦ yz.2) ?_ ?_ ?_
    · intro yz hyz
      rcases Sentence.mem_quasishufflePairs_iff.mp hyz with ⟨h1, h2, hf1, hf2, hzip⟩
      obtain ⟨hrc, hdiv⟩ := WeakSentence.rightDiv_unique h1 h2 hzip
      exact Finset.mem_filter.mpr
        ⟨WeakSentence.mem_rightContainedFinset_iff.mpr hrc, hdiv ▸ hf1, hf2⟩
    · intro yz₁ hyz₁ yz₂ hyz₂ hEq
      rcases Sentence.mem_quasishufflePairs_iff.mp hyz₁ with ⟨h1₁, h2₁, _, _, hzip₁⟩
      rcases Sentence.mem_quasishufflePairs_iff.mp hyz₂ with ⟨h1₂, h2₂, _, _, hzip₂⟩
      exact Prod.ext (by rw [(WeakSentence.rightDiv_unique h1₁ h2₁ hzip₁).2,
        (WeakSentence.rightDiv_unique h1₂ h2₂ hzip₂).2, hEq]) hEq
    · intro Z hZ
      rcases Finset.mem_filter.mp hZ with ⟨hrc', hf1, hf2⟩
      have hrc := WeakSentence.mem_rightContainedFinset_iff.mp hrc'
      exact ⟨(WeakSentence.rightDiv K Z, Z), Sentence.mem_quasishufflePairs_iff.mpr
        ⟨WeakSentence.length_rightDiv hrc.1, hrc.1, hf1, hf2,
          WeakSentence.rightDiv_append_eq_of_rightContained hrc⟩, rfl⟩
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  rw [qsymACoeffM_qsymAM, qsymACoeffM_qsymAM]
  by_cases h1 : (WeakSentence.rightDiv K Z).flatten = I <;> by_cases h2 : Z.flatten = J
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1, Ne.symm h1, h2]
  · simp [h1, Ne.symm h1, h2, Ne.symm h2]

/-- Homogeneous multiplication compatibility for `qsymAGrade` (valid for any alphabet `A`). -/
theorem qsymAGrade_mul_mem {i j : ℕ} {f g : QSymA A}
    (hf : f ∈ qsymAGrade i) (hg : g ∈ qsymAGrade j) : f * g ∈ qsymAGrade (i + j) := by
  intro K hK; rw [qsymACoeffM_mul]; refine Finset.sum_eq_zero fun Z hZ ↦ ?_
  have hsum := size_rightDiv_flatten_add_size_flatten
    (WeakSentence.mem_rightContainedFinset_iff.mp hZ)
  rcases (show (WeakSentence.rightDiv K Z).flatten.size ≠ i ∨ Z.flatten.size ≠ j by omega) with
    h1 | h2
  · rw [hf _ h1, zero_mul]
  · rw [hg _ h2, mul_zero]

/-- `QSymA A` is genuinely noncommutative when `a ≠ b`: `M_{(a)} * M_{(b)} ≠ M_{(b)} * M_{(a)}`. -/
theorem qsymAM_singleton_mul_ne {a b : A} (hab : a ≠ b) :
    qsymAM [NonemptyWord.singleton a] * qsymAM [NonemptyWord.singleton b] ≠
      qsymAM [NonemptyWord.singleton b] * qsymAM [NonemptyWord.singleton a] := by
  classical
  intro h; let wab : NonemptyWord A := ⟨[a, b], by simp⟩
  have hc := congrArg (qsymACoeffM [wab]) h
  have hwab : NonemptyWord.singleton a ++ NonemptyWord.singleton b = wab := NonemptyWord.ext rfl
  have hba : NonemptyWord.singleton b ++ NonemptyWord.singleton a ≠ wab := fun heq ↦
    hab (List.cons.inj (congrArg NonemptyWord.val heq)).1.symm
  have h1 : qsymACoeffM [wab]
      (qsymAM [NonemptyWord.singleton a] * qsymAM [NonemptyWord.singleton b]) = 1 := by
    rw [qsymAM_mul, Sentence.quasishuffle_cons_cons, Sentence.quasishuffle_nil_left,
      Sentence.quasishuffle_nil_right, Sentence.quasishuffle_nil_left]; simp [wab, hwab]
  have h2 : qsymACoeffM [wab]
      (qsymAM [NonemptyWord.singleton b] * qsymAM [NonemptyWord.singleton a]) = 0 := by
    rw [qsymAM_mul, Sentence.quasishuffle_cons_cons, Sentence.quasishuffle_nil_left,
      Sentence.quasishuffle_nil_right, Sentence.quasishuffle_nil_left]
    simp [hba, show ([NonemptyWord.singleton b, NonemptyWord.singleton a] : Sentence A) ≠ [wab] by
      simp, show ([NonemptyWord.singleton a, NonemptyWord.singleton b] : Sentence A) ≠ [wab] by
      simp]
  exact one_ne_zero (h1.symm.trans (hc.trans h2))

end QuasishuffleProduct

/-! ### Part 3: Pairing with `NSymA`, Coalgebra, Hopf Algebra, Duality, and Antipode -/

section PairingAndHopf
variable {A : Type*}

/-- Canonical `ℚ`-bilinear pairing `NSymA A × QSymA A → ℚ` with `⟨H_I, M_J⟩ = δ_{I, J}` (L444). -/
noncomputable def nsymAQSymAPairing : NSymA A →ₗ[ℚ] QSymA A →ₗ[ℚ] ℚ :=
  nsymABasisH.constr ℚ qsymACoeffM

@[simp] theorem nsymAQSymAPairing_nsymAH_apply (I : Sentence A) (f : QSymA A) :
    nsymAQSymAPairing (nsymAH I) f = qsymACoeffM I f := by
  rw [← nsymABasisH_apply I, nsymAQSymAPairing, Module.Basis.constr_basis]

@[simp] theorem nsymAQSymAPairing_apply_qsymAM (x : NSymA A) (I : Sentence A) :
    nsymAQSymAPairing x (qsymAM I) = nsymACoeffH I x := by
  classical
  refine DFunLike.congr_fun (nsymABasisH.ext fun J ↦ ?_ :
    (nsymAQSymAPairing (A := A)).flip (qsymAM I) = nsymACoeffH I) x
  simp only [LinearMap.flip_apply, nsymABasisH_apply, nsymAQSymAPairing_nsymAH_apply,
    qsymACoeffM_qsymAM, nsymACoeffH_nsymAH]
  by_cases h : J = I
  · subst h; simp
  · simp [h, Ne.symm h]

theorem nsymAQSymAPairing_nsymAH_qsymAM (I J : Sentence A) [Decidable (I = J)] :
    nsymAQSymAPairing (nsymAH I) (qsymAM J) = if I = J then 1 else 0 := by
  classical rw [nsymAQSymAPairing_nsymAH_apply, qsymACoeffM_qsymAM]
  by_cases h : I = J
  · subst h; simp
  · simp [h, Ne.symm h]

theorem areDualBases_nsymAH_qsymAM [DecidableEq A] :
    AreDualBases (nsymAQSymAPairing (A := A)) nsymAH qsymAM :=
  fun I J ↦ nsymAQSymAPairing_nsymAH_qsymAM I J
theorem areDualBases_nsymABasisH_qsymABasisM [Fintype A] [DecidableEq A] :
    AreDualBases (nsymAQSymAPairing (A := A)) nsymABasisH qsymABasisM := fun I J ↦ by
  simp only [nsymABasisH_apply, qsymABasisM_apply, nsymAQSymAPairing_nsymAH_qsymAM]
theorem ext_nsymAQSymAPairing_left {x₁ x₂ : NSymA A}
    (h : ∀ f : QSymA A, nsymAQSymAPairing x₁ f = nsymAQSymAPairing x₂ f) : x₁ = x₂ :=
  ext_nsymACoeffH fun I ↦ by simpa using h (qsymAM I)
theorem ext_nsymAQSymAPairing_right {f₁ f₂ : QSymA A}
    (h : ∀ x : NSymA A, nsymAQSymAPairing x f₁ = nsymAQSymAPairing x f₂) : f₁ = f₂ :=
  ext_qsymACoeffM fun I ↦ by simpa using h (nsymAH I)

theorem ext_tensorPairing_nsymAQSymA_right [Finite A] {T₁ T₂ : QSymA A ⊗[ℚ] QSymA A}
    (h : ∀ I J : Sentence A,
      tensorPairing nsymAQSymAPairing (nsymAH I ⊗ₜ[ℚ] nsymAH J) T₁ =
        tensorPairing nsymAQSymAPairing (nsymAH I ⊗ₜ[ℚ] nsymAH J) T₂) : T₁ = T₂ := by
  classical
  cases nonempty_fintype A
  have hdual := areDualBases_nsymABasisH_qsymABasisM (A := A).tensorProduct_basis
  refine (qsymABasisM.tensorProduct qsymABasisM).ext_elem fun ⟨I, J⟩ ↦ ?_
  rw [hdual.repr_left T₁ (I, J), hdual.repr_left T₂ (I, J),
    Module.Basis.tensorProduct_apply', nsymABasisH_apply, nsymABasisH_apply]
  exact h I J

/-- Multiplication in `QSymA A` is adjoint to comultiplication in `NSymA A` (`main.tex` L457). -/
theorem nsymAQSymAPairing_mul_right (x : NSymA A) (f g : QSymA A) :
    nsymAQSymAPairing x (f * g) =
      tensorPairing nsymAQSymAPairing (Coalgebra.comul (R := ℚ) x) (f ⊗ₜ[ℚ] g) := by
  refine DFunLike.congr_fun (nsymABasisH.ext fun I ↦ ?_ :
    nsymAQSymAPairing.flip (f * g) =
      ((tensorPairing nsymAQSymAPairing).flip (f ⊗ₜ[ℚ] g)).comp (Coalgebra.comul (R := ℚ))) x
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, nsymABasisH_apply,
    nsymAQSymAPairing_nsymAH_apply, qsymACoeffM_mul, comul_nsymAH, LinearMap.map_sum₂,
    tensorPairing_tmul]

theorem nsymAQSymAPairing_one_right (x : NSymA A) :
    nsymAQSymAPairing x 1 = Coalgebra.counit (R := ℚ) x := by
  rw [← qsymAM_nil, nsymAQSymAPairing_apply_qsymAM]
  refine DFunLike.congr_fun (nsymABasisH.ext fun I ↦ ?_ :
    nsymACoeffH ([] : Sentence A) = Coalgebra.counit (R := ℚ)) x
  classical simp only [nsymABasisH_apply, nsymACoeffH_nsymAH, counit_nsymAH]

/-- Finite set of all ordered sentence splits `(J, K)` with `J ++ K = I` (`main.tex` L459). -/
def sentenceSplits (I : Sentence A) : Finset (Sentence A × Sentence A) :=
  (Finset.univ : Finset (Fin (List.length I + 1))).map
    ⟨fun k ↦ (I.take k.1, I.drop k.1), fun k₁ k₂ h ↦ by
      have hlen : (I.take k₁.1).length = (I.take k₂.1).length :=
        congrArg (fun p ↦ List.length p.1) h
      rw [List.length_take_of_le (Nat.le_of_lt_succ k₁.2),
        List.length_take_of_le (Nat.le_of_lt_succ k₂.2)] at hlen
      exact Fin.ext hlen⟩

@[simp] theorem mem_sentenceSplits_iff {I : Sentence A} {p : Sentence A × Sentence A} :
    p ∈ sentenceSplits I ↔ p.1 ++ p.2 = I := by
  simp only [sentenceSplits, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ List.take_append_drop k.1 I, fun h ↦ ?_⟩
  have hlt : List.length p.1 < List.length I + 1 := by
    have hlen := congrArg List.length h; rw [List.length_append] at hlen; omega
  exact ⟨⟨List.length p.1, hlt⟩,
    Prod.ext (by change I.take (List.length p.1) = p.1; rw [← h, List.take_left])
      (by change I.drop (List.length p.1) = p.2; rw [← h, List.drop_left])⟩

/-- Deconcatenation comultiplication linear map on `QSymA A` (`main.tex` L459). -/
noncomputable def qsymAComulAux [Fintype A] : QSymA A →ₗ[ℚ] QSymA A ⊗[ℚ] QSymA A :=
  qsymABasisM.constr ℚ fun I ↦ ∑ p ∈ sentenceSplits I, qsymAM p.1 ⊗ₜ[ℚ] qsymAM p.2

/-- Counit linear functional on `QSymA A` extracting `[M_{[]}]`. -/
def qsymACounitAux : QSymA A →ₗ[ℚ] ℚ := qsymACoeffM []

private lemma qsymAComulAux_qsymAM [Fintype A] (I : Sentence A) :
    qsymAComulAux (qsymAM I) = ∑ p ∈ sentenceSplits I, qsymAM p.1 ⊗ₜ[ℚ] qsymAM p.2 := by
  rw [← qsymABasisM_apply I, qsymAComulAux, Module.Basis.constr_basis]

private lemma nsymAQSymAPairing_mul_left [Fintype A] (x₁ x₂ : NSymA A) (f : QSymA A) :
    nsymAQSymAPairing (x₁ * x₂) f =
      tensorPairing nsymAQSymAPairing (x₁ ⊗ₜ[ℚ] x₂) (qsymAComulAux f) := by
  classical
  refine LinearMap.congr_fun₂ ((nsymABasisH.tensorProduct nsymABasisH).ext fun p ↦
    qsymABasisM.ext fun I ↦ ?_ : nsymAQSymAPairing.comp (LinearMap.mul' ℚ (NSymA A)) =
      (tensorPairing nsymAQSymAPairing).compl₂ qsymAComulAux) (x₁ ⊗ₜ[ℚ] x₂) f
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, Module.Basis.tensorProduct_apply',
    LinearMap.mul'_apply, nsymABasisH_apply, qsymABasisM_apply, nsymAH_mul,
    nsymAQSymAPairing_nsymAH_qsymAM, qsymAComulAux_qsymAM, map_sum]
  by_cases h : p.1 ++ p.2 = I
  · rw [ite_eq_left h, Finset.sum_eq_single p (fun q _ hne ↦ ?_)
      fun hnot ↦ absurd (mem_sentenceSplits_iff.mpr h) hnot]; · simp
    rw [tensorPairing_tmul, nsymAQSymAPairing_nsymAH_qsymAM, nsymAQSymAPairing_nsymAH_qsymAM]
    by_cases h1 : p.1 = q.1
    · simp [show p.2 ≠ q.2 from fun h2 ↦ hne (Prod.ext h1.symm h2.symm)]
    · simp [h1]
  · rw [ite_eq_right h]; symm; refine Finset.sum_eq_zero fun q hq ↦ ?_
    rw [tensorPairing_tmul, nsymAQSymAPairing_nsymAH_qsymAM, nsymAQSymAPairing_nsymAH_qsymAM]
    by_cases h1 : p.1 = q.1
    · simp [show p.2 ≠ q.2 from fun h2 ↦ h (by rw [h1, h2]; exact mem_sentenceSplits_iff.mp hq)]
    · simp [h1]

private lemma nsymAQSymAPairing_one_left (f : QSymA A) :
    nsymAQSymAPairing 1 f = qsymACounitAux f := by
  rw [← nsymAH_nil, nsymAQSymAPairing_nsymAH_apply]; rfl

theorem qsymAComulAux_one [Fintype A] : qsymAComulAux (1 : QSymA A) = 1 ⊗ₜ[ℚ] 1 := by
  have hsp : sentenceSplits ([] : Sentence A) = {([], [])} := by ext ⟨J, K⟩; simp
  rw [← qsymAM_nil, qsymAComulAux_qsymAM, hsp, Finset.sum_singleton]

theorem qsymAComulAux_mul [Fintype A] (f₁ f₂ : QSymA A) :
    qsymAComulAux (f₁ * f₂) = qsymAComulAux f₁ * qsymAComulAux f₂ := by
  apply ext_tensorPairing_nsymAQSymA_right; intro I J
  rw [← nsymAQSymAPairing_mul_left, nsymAQSymAPairing_mul_right, Bialgebra.comul_mul]
  let comm := TensorProduct.tensorTensorTensorComm ℚ (QSymA A) (QSymA A) (QSymA A) (QSymA A)
  have hmul : ∀ (z₁ z₂ : NSymA A ⊗[ℚ] NSymA A) (w₁ w₂ : QSymA A),
      tensorPairing nsymAQSymAPairing (z₁ * z₂) (w₁ ⊗ₜ[ℚ] w₂) =
        tensorPairing (tensorPairing nsymAQSymAPairing) (z₁ ⊗ₜ[ℚ] z₂)
          (comm (qsymAComulAux w₁ ⊗ₜ[ℚ] qsymAComulAux w₂)) := fun z₁ z₂ w₁ w₂ ↦ by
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
          nsymAQSymAPairing_mul_left, nsymAQSymAPairing_mul_left]
        induction qsymAComulAux w₁ using TensorProduct.inductionOn with
        | add c₁ c₂ hc₁ hc₂ =>
          rw [map_add, add_mul, hc₁, hc₂, TensorProduct.add_tmul, map_add, map_add]
        | tmul x₁ x₂ =>
          induction qsymAComulAux w₂ using TensorProduct.inductionOn with
          | add d₁ d₂ hd₁ hd₂ =>
            rw [map_add, mul_add, hd₁, hd₂, TensorProduct.tmul_add, map_add, map_add]
          | tmul y₁ y₂ =>
            simp only [comm, tensorPairing_tmul, TensorProduct.tensorTensorTensorComm_tmul]; ring
  have hcomul : ∀ (a b : NSymA A) (w₁ w₂ : QSymA A),
      tensorPairing (tensorPairing nsymAQSymAPairing)
          (Coalgebra.comul (R := ℚ) a ⊗ₜ[ℚ] Coalgebra.comul (R := ℚ) b)
          (comm (qsymAComulAux w₁ ⊗ₜ[ℚ] qsymAComulAux w₂)) =
        tensorPairing nsymAQSymAPairing (a ⊗ₜ[ℚ] b) (qsymAComulAux w₁ * qsymAComulAux w₂) :=
    fun a b w₁ w₂ ↦ by
      induction qsymAComulAux w₁ using TensorProduct.inductionOn with
      | add c₁ c₂ hc₁ hc₂ =>
        rw [TensorProduct.add_tmul, map_add, map_add, add_mul, map_add, hc₁, hc₂]
      | tmul x₁ x₂ =>
        induction qsymAComulAux w₂ using TensorProduct.inductionOn with
        | add d₁ d₂ hd₁ hd₂ =>
          rw [TensorProduct.tmul_add, map_add, map_add, mul_add, map_add, hd₁, hd₂]
        | tmul y₁ y₂ =>
          rw [TensorProduct.tensorTensorTensorComm_tmul, tensorPairing_tmul,
            ← nsymAQSymAPairing_mul_right, ← nsymAQSymAPairing_mul_right,
            Algebra.TensorProduct.tmul_mul_tmul, tensorPairing_tmul]
  rw [hmul, hcomul]

/-- Deconcatenation comultiplication on `QSymA A` as a `ℚ`-algebra homomorphism. -/
noncomputable def qsymAComulAlgHom [Fintype A] : QSymA A →ₐ[ℚ] QSymA A ⊗[ℚ] QSymA A :=
  AlgHom.ofLinearMap qsymAComulAux qsymAComulAux_one qsymAComulAux_mul

/-- Counit on `QSymA A` as a `ℚ`-algebra homomorphism. -/
noncomputable def qsymACounitAlgHom : QSymA A →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap qsymACounitAux (by simp [qsymACounitAux]) fun f₁ f₂ ↦ by
    rw [← nsymAQSymAPairing_one_left, ← nsymAQSymAPairing_one_left, ← nsymAQSymAPairing_one_left,
      nsymAQSymAPairing_mul_right, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      tensorPairing_tmul]

noncomputable instance instBialgebraQSymA [Fintype A] : Bialgebra ℚ (QSymA A) :=
  .ofAlgHom qsymAComulAlgHom qsymACounitAlgHom
    (by
      apply AlgHom.toLinearMap_injective; refine qsymABasisM.ext fun I ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, qsymABasisM_apply,
        AlgHom.coe_toLinearMap, AlgEquiv.coe_toAlgHom]
      have hcomulAlg : ∀ J : Sentence A,
          qsymAComulAlgHom (qsymAM J) = ∑ p ∈ sentenceSplits J, qsymAM p.1 ⊗ₜ[ℚ] qsymAM p.2 :=
        qsymAComulAux_qsymAM
      rw [hcomulAlg I, map_sum, map_sum, map_sum]
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hcomulAlg,
        TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, Algebra.TensorProduct.assoc_tmul]
      rw [← Finset.sum_sigma (sentenceSplits I) (fun p ↦ sentenceSplits p.1)
          (fun t ↦ qsymAM t.2.1 ⊗ₜ[ℚ] (qsymAM t.2.2 ⊗ₜ[ℚ] qsymAM t.1.2)),
        ← Finset.sum_sigma (sentenceSplits I) (fun p ↦ sentenceSplits p.2)
          (fun t ↦ qsymAM t.1.1 ⊗ₜ[ℚ] (qsymAM t.2.1 ⊗ₜ[ℚ] qsymAM t.2.2))]
      refine Finset.sum_bij (fun t _ ↦ ⟨(t.2.1, t.2.2 ++ t.1.2), (t.2.2, t.1.2)⟩) ?_ ?_ ?_
        fun _ _ ↦ rfl
      · intro t ht; rw [Finset.mem_sigma, mem_sentenceSplits_iff, mem_sentenceSplits_iff] at ht ⊢
        exact ⟨by rw [← List.append_assoc, ht.2, ht.1], rfl⟩
      · intro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ ht₁ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ ht₂ heq
        rw [Finset.mem_sigma, mem_sentenceSplits_iff, mem_sentenceSplits_iff] at ht₁ ht₂
        have h1 : c₁ = c₂ := congrArg (fun x ↦ x.1.1) heq
        have h2 : d₁ = d₂ := congrArg (fun x ↦ x.2.1) heq
        have h3 : b₁ = b₂ := congrArg (fun x ↦ x.2.2) heq
        subst h1 h2 h3; have h4 : a₁ = a₂ := ht₁.2.symm.trans ht₂.2; subst h4; rfl
      · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hs
        rw [Finset.mem_sigma, mem_sentenceSplits_iff, mem_sentenceSplits_iff] at hs
        refine ⟨⟨(a ++ c, d), (a, c)⟩, ?_, by dsimp only at hs ⊢; rw [hs.2]⟩
        rw [Finset.mem_sigma, mem_sentenceSplits_iff, mem_sentenceSplits_iff]
        exact ⟨by rw [List.append_assoc, hs.2, hs.1], rfl⟩)
    (by
      classical
      apply AlgHom.toLinearMap_injective; refine qsymABasisM.ext fun I ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, qsymABasisM_apply,
        AlgHom.coe_toLinearMap, AlgEquiv.coe_toAlgHom]
      change Algebra.TensorProduct.map qsymACounitAlgHom (AlgHom.id ℚ (QSymA A))
          (qsymAComulAux (qsymAM I)) = (1 : ℚ) ⊗ₜ[ℚ] qsymAM I
      rw [qsymAComulAux_qsymAM, map_sum, Finset.sum_eq_single ([], I)]
      · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change qsymACoeffM [] (qsymAM []) ⊗ₜ[ℚ] qsymAM I = (1 : ℚ) ⊗ₜ[ℚ] qsymAM I
        rw [qsymACoeffM_qsymAM_self]
      · intro p hp hne; have hsp := mem_sentenceSplits_iff.mp hp
        simp [qsymACounitAlgHom, qsymACounitAux,
          show p.1 ≠ [] from fun h0 ↦ hne (Prod.ext h0 (by simpa [h0] using hsp))]
      · exact fun hnot ↦ absurd (mem_sentenceSplits_iff.mpr rfl) hnot)
    (by
      classical
      apply AlgHom.toLinearMap_injective; refine qsymABasisM.ext fun I ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, qsymABasisM_apply,
        AlgHom.coe_toLinearMap, AlgEquiv.coe_toAlgHom]
      change Algebra.TensorProduct.map (AlgHom.id ℚ (QSymA A)) qsymACounitAlgHom
          (qsymAComulAux (qsymAM I)) = qsymAM I ⊗ₜ[ℚ] (1 : ℚ)
      rw [qsymAComulAux_qsymAM, map_sum, Finset.sum_eq_single (I, [])]
      · rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
        change qsymAM I ⊗ₜ[ℚ] qsymACoeffM [] (qsymAM []) = qsymAM I ⊗ₜ[ℚ] (1 : ℚ)
        rw [qsymACoeffM_qsymAM_self]
      · intro p hp hne; have hsp := mem_sentenceSplits_iff.mp hp
        simp [qsymACounitAlgHom, qsymACounitAux,
          show p.2 ≠ [] from fun h0 ↦ hne (Prod.ext (by simpa [h0] using hsp) h0)]
      · exact fun hnot ↦ absurd (mem_sentenceSplits_iff.mpr (List.append_nil I)) hnot)

/-- Deconcatenation coproduct formula on `M_I` (`main.tex` L459). -/
@[simp] theorem comul_qsymAM [Fintype A] (I : Sentence A) :
    Coalgebra.comul (R := ℚ) (qsymAM I) =
      ∑ p ∈ sentenceSplits I, qsymAM p.1 ⊗ₜ[ℚ] qsymAM p.2 := qsymAComulAux_qsymAM I

/-- Counit formula on the colored monomial basis: `ε(M_I) = δ_{I, []}`. -/
@[simp] theorem counit_qsymAM [Fintype A] (I : Sentence A) [Decidable (I = [])] :
    Coalgebra.counit (R := ℚ) (qsymAM I) = if I = [] then 1 else 0 := qsymACoeffM_qsymAM [] I

/-- `NSymA A` and `QSymA A` are dually paired `ℚ`-bialgebras (`main.tex` Proposition L444). -/
theorem isBialgPairing_nsymAQSymAPairing [Fintype A] :
    IsBialgPairing (nsymAQSymAPairing (A := A)) :=
  { pairing_mul_left := nsymAQSymAPairing_mul_left, pairing_one_left := nsymAQSymAPairing_one_left,
    pairing_mul_right := nsymAQSymAPairing_mul_right,
    pairing_one_right := nsymAQSymAPairing_one_right }

instance instGradedMonoidQsymAGrade : SetLike.GradedMonoid (qsymAGrade (A := A)) where
  one_mem := by rw [← qsymAM_nil]; exact qsymAM_mem_qsymAGrade []
  mul_mem {_ _ _ _} hf hg := qsymAGrade_mul_mem hf hg

noncomputable instance instGradedAlgebraQsymAGrade [Fintype A] :
    GradedAlgebra (qsymAGrade (A := A)) :=
  { toGradedMonoid := instGradedMonoidQsymAGrade
    toDecomposition := instDecompositionQsymAGrade }

instance instIsConnectedGradedQSymA [Fintype A] :
    Bialgebra.IsConnectedGraded ℚ (qsymAGrade (A := A)) where
  grade_zero_le_range := by
    rintro f hf; have hf' := eq_sum_sentencesOfSize_qsymACoeffM_smul_qsymAM hf
    rw [sentencesOfSize_zero, Finset.sum_singleton, qsymAM_nil,
      ← Algebra.algebraMap_eq_smul_one] at hf'
    exact ⟨qsymACoeffM [] f, hf'.symm⟩
  counit_eq_zero_of_mem_pos {n} hn {f} hf := by
    rw [eq_sum_sentencesOfSize_qsymACoeffM_smul_qsymAM hf, map_sum]
    refine Finset.sum_eq_zero fun I hI ↦ ?_
    have hne : I ≠ [] := fun h0 ↦ by
      have hw := mem_sentencesOfSize_iff.mp hI
      rw [h0, Sentence.size_nil] at hw
      omega
    rw [map_smul, counit_qsymAM, ite_eq_right hne, smul_zero]
  comul_mem_antidiagonal {n f} hf := by
    rw [eq_sum_sentencesOfSize_qsymACoeffM_smul_qsymAM hf, map_sum]
    refine Submodule.sum_mem _ fun I hI ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [comul_qsymAM]
    refine Submodule.sum_mem _ fun p hp ↦ ?_
    have hw : p.1.size + p.2.size = n := by
      rw [← Sentence.size_append, mem_sentenceSplits_iff.mp hp, mem_sentencesOfSize_iff.mp hI]
    have hij : (p.1.size, p.2.size) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr hw
    exact IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦
        LinearMap.range (TensorProduct.map (qsymAGrade ij.1).subtype (qsymAGrade ij.2).subtype))
      (fun _ _ ↦ bot_le) hij)
      ⟨⟨qsymAM p.1, qsymAM_mem_qsymAGrade p.1⟩ ⊗ₜ[ℚ]
        ⟨qsymAM p.2, qsymAM_mem_qsymAGrade p.2⟩, rfl⟩

noncomputable instance instHopfAlgebraQSymA [Fintype A] : HopfAlgebra ℚ (QSymA A) :=
  Bialgebra.hopfAlgebraOfConnectedGraded qsymAGrade

/-- `NSymA A` and `QSymA A` are dual Hopf algebras under `⟨H_I, M_J⟩ = δ_{I, J}` (Prop. L444). -/
theorem isHopfPairing_nsymAQSymAPairing [Fintype A] :
    IsHopfPairing (nsymAQSymAPairing (A := A)) :=
  isBialgPairing_nsymAQSymAPairing.toIsHopfPairing

/-- Embedding-form antipode formula on `M_I` (`main.tex` L461), without `DecidableEq A`. -/
theorem antipode_qsymAM_eq_sum_map [Fintype A] (I : Sentence A) :
    HopfAlgebra.antipode ℚ (qsymAM I) = (-1 : ℚ) ^ I.length •
      ∑ J ∈ (Sentence.coarsensFinset I).map ⟨Sentence.reverse, fun _ _ h ↦ by
        simpa [Sentence.reverse_reverse] using congrArg Sentence.reverse h⟩, qsymAM J := by
  classical
  let revEmb : Sentence A ↪ Sentence A := ⟨Sentence.reverse, fun _ _ h ↦ by
    simpa [Sentence.reverse_reverse] using congrArg Sentence.reverse h⟩
  apply ext_nsymAQSymAPairing_right; intro x
  refine DFunLike.congr_fun (nsymABasisH.ext fun K ↦ ?_ :
    nsymAQSymAPairing.flip (HopfAlgebra.antipode ℚ (qsymAM I)) = nsymAQSymAPairing.flip
      ((-1 : ℚ) ^ I.length • ∑ J ∈ (Sentence.coarsensFinset I).map revEmb, qsymAM J)) x
  simp only [LinearMap.flip_apply, nsymABasisH_apply]
  rw [← isHopfPairing_nsymAQSymAPairing.pairing_antipode, antipode_nsymAH,
    LinearMap.map_sum₂, map_smul, map_sum]
  have hmem_iff : K ∈ (Sentence.coarsensFinset I).map revEmb ↔ I.Refines K.reverse := by
    rw [Finset.mem_map]; refine ⟨fun ⟨L, hL, hLK⟩ ↦ ?_, fun h ↦
      ⟨K.reverse, Sentence.mem_coarsensFinset_iff.mpr h, Sentence.reverse_reverse K⟩⟩
    change L.reverse = K at hLK; rw [← hLK, Sentence.reverse_reverse]
    exact Sentence.mem_coarsensFinset_iff.mp hL
  by_cases h : I.Refines K.reverse
  · rw [Finset.sum_eq_single I (fun _ _ hne ↦ by simp [hne])
        (fun hnot ↦ absurd (Sentence.mem_refinesFinset_iff.mpr h) hnot),
      Finset.sum_eq_single K (fun _ _ hne ↦ by simp [Ne.symm hne])
        (fun hnot ↦ absurd (hmem_iff.mpr h) hnot)]; simp
  · rw [Finset.sum_eq_zero fun J hJ ↦ by
        simp [show J ≠ I from fun hEq ↦ h (hEq ▸ Sentence.mem_refinesFinset_iff.mp hJ)],
      Finset.sum_eq_zero fun J hJ ↦ by
        simp [show K ≠ J from fun hEq ↦ h (hmem_iff.mp (hEq ▸ hJ))], smul_zero]

/-- Antipode formula `S^*(M_I) = (-1)^{ℓ(I)} ∑_{J^r ⪰ I} M_J` (`main.tex` L461). -/
theorem antipode_qsymAM [Fintype A] [DecidableEq A] (I : Sentence A) :
    HopfAlgebra.antipode ℚ (qsymAM I) =
      (-1 : ℚ) ^ I.length • ∑ J ∈ (Sentence.coarsensFinset I).image Sentence.reverse, qsymAM J := by
  rw [antipode_qsymAM_eq_sum_map, Finset.map_eq_image]; rfl

end PairingAndHopf

/-! ### Part 4: Uncoloring Map `υ : QSymA A →ₐc[ℚ] ClassicalQSym` and Unary Isomorphism -/

section Uncoloring
variable {A : Type*}

/-- Power-series uncoloring `QSymA A →ₐ[ℚ] QSymA Unit` via `PCSeries.uncolorPCSeries` (L463). -/
def qsymAUncolorSeriesAlgHom [Fintype A] : QSymA A →ₐ[ℚ] QSymA Unit where
  toFun f :=
    { val := PCSeries.uncolorPCSeries f.val
      isQuasisymm := fun φ ↦ by rw [← PCSeries.uncolorPCSeries_pullbackSeries, f.isQuasisymm φ] }
  map_one' := QSymA.ext (map_one PCSeries.uncolorPCSeries)
  map_mul' f g := QSymA.ext (map_mul PCSeries.uncolorPCSeries f.val g.val)
  map_zero' := QSymA.ext (map_zero PCSeries.uncolorPCSeries)
  map_add' f g := QSymA.ext (map_add PCSeries.uncolorPCSeries f.val g.val)
  commutes' q := QSymA.ext (PCSeries.uncolorPCSeries.commutes q)

@[simp] theorem val_qsymAUncolorSeriesAlgHom [Fintype A] (f : QSymA A) :
    (qsymAUncolorSeriesAlgHom f).val = PCSeries.uncolorPCSeries f.val := rfl

private lemma length_compEquivSentenceUnit (α : List ℕ+) :
    List.length (compEquivSentenceUnit α) = α.length := by
  induction α with | nil => simp | cons _ _ ih => simp [ih]

private lemma map_mapColors_unit_eq_compEquiv (I : Sentence A) :
    I.map (NonemptyWord.mapColors fun _ ↦ ()) =
      compEquivSentenceUnit (compPNatOfSentence I) := by
  induction I with
  | nil => rfl
  | cons w I ih =>
    simp only [List.map_cons, compPNatOfSentence_cons, compEquivSentenceUnit_cons, ih,
      List.cons.injEq, and_true]
    exact NonemptyWord.size_injective (by simp [NonemptyWord.size_replicate])

private lemma uncolorUnit_wordAt (m : PCMonomial A) (i : ℕ) :
    (PCMonomial.uncolorUnit m).wordAt i = (m.wordAt i).map fun _ ↦ () := rfl
private lemma toSentence_uncolorUnit (m : PCMonomial A) :
    (PCMonomial.uncolorUnit m).toSentence =
      m.toSentence.map (NonemptyWord.mapColors fun _ ↦ ()) :=
  PCMonomial.toSentence_uncolorMonomial (fun _ ↦ ()) m

private lemma uncolorUnit_stdMonomial (I : Sentence A) :
    PCMonomial.uncolorUnit (PCMonomial.stdMonomial I) =
      PCMonomial.stdMonomial (compEquivSentenceUnit (compPNatOfSentence I)) := by
  refine PCMonomial.ext_wordAt fun i ↦ ?_; rw [uncolorUnit_wordAt]
  have hlen : List.length (compEquivSentenceUnit (compPNatOfSentence I)) = List.length I := by
    rw [length_compEquivSentenceUnit, length_compPNatOfSentence, Sentence.length_eq_list_length]
  by_cases hi : i < List.length I
  · have hi' : i < List.length (compEquivSentenceUnit (compPNatOfSentence I)) := hlen ▸ hi
    rw [wordAt_stdMonomial_of_lt hi, wordAt_stdMonomial_of_lt hi']
    have hval : (compEquivSentenceUnit (compPNatOfSentence I)).map NonemptyWord.val =
        I.map (fun w ↦ w.val.map fun _ ↦ ()) := by
      rw [← map_mapColors_unit_eq_compEquiv, List.map_map]; rfl
    simpa [hi, hi'] using (congrArg (fun L : List (List Unit) ↦ L[i]?) hval).symm
  · rw [wordAt_stdMonomial_of_ge (Nat.le_of_not_lt hi),
      wordAt_stdMonomial_of_ge (hlen ▸ Nat.le_of_not_lt hi), List.map_nil]

@[simp] theorem qsymAUncolorSeriesAlgHom_qsymAM [Fintype A] (I : Sentence A) :
    qsymAUncolorSeriesAlgHom (qsymAM I) =
      qsymAM (compEquivSentenceUnit (compPNatOfSentence I)) := by
  classical
  refine ext_qsymACoeffM fun K ↦ ?_
  rw [qsymACoeffM_def, val_qsymAUncolorSeriesAlgHom, PCSeries.uncolorPCSeries_apply_coeff,
    qsymACoeffM_qsymAM]
  by_cases hK : compEquivSentenceUnit (compPNatOfSentence I) = K
  · rw [ite_eq_left hK, Finset.sum_eq_single (PCMonomial.stdMonomial I)]
    · exact val_qsymAM_coeff_of_eq (PCMonomial.toSentence_stdMonomial I)
    · intro m hm hne; refine val_qsymAM_coeff_of_ne fun hmI ↦ hne ?_
      have hun := PCMonomial.mem_uncolorFibers_iff.mp hm
      have hsup : m.support = Finset.range (List.length I) := by
        calc m.support = (PCMonomial.uncolorUnit m).support := rfl
          _ = (PCMonomial.stdMonomial K).support := congrArg PCMonomial.support hun
          _ = Finset.range (List.length K) := support_stdMonomial K
          _ = Finset.range (List.length I) := by
                rw [← hK, length_compEquivSentenceUnit, length_compPNatOfSentence,
                  Sentence.length_eq_list_length]
      have hsort : m.support.sort (· ≤ ·) = List.range (List.length I) :=
        list_eq_of_pairwise_lt (Finset.sortedLT_sort m.support).pairwise List.pairwise_lt_range
          fun i ↦ by rw [Finset.mem_sort, hsup, Finset.mem_range, List.mem_range]
      have hmap : (List.range (List.length I)).map m.wordAt = I.map NonemptyWord.val := by
        rw [← hsort, ← PCMonomial.map_val_toSentence, hmI]
      refine PCMonomial.ext_wordAt fun i ↦ ?_
      by_cases hi : i < List.length I
      · rw [wordAt_stdMonomial_of_lt hi]
        simpa [hi] using congrArg (fun L : List (List A) ↦ L[i]?) hmap
      · rw [wordAt_stdMonomial_of_ge (Nat.le_of_not_lt hi)]
        exact PCMonomial.wordAt_eq_nil_of_notMem (by simp [hsup, hi])
    · exact fun hnot ↦ absurd (PCMonomial.mem_uncolorFibers_iff.mpr
        (by rw [uncolorUnit_stdMonomial, hK])) hnot
  · rw [ite_eq_right hK]
    refine Finset.sum_eq_zero fun m hm ↦ val_qsymAM_coeff_of_ne fun hmI ↦ hK ?_
    have hsent := congrArg PCMonomial.toSentence (PCMonomial.mem_uncolorFibers_iff.mp hm)
    rwa [PCMonomial.toSentence_stdMonomial, toSentence_uncolorUnit, hmI,
      map_mapColors_unit_eq_compEquiv] at hsent

/-- Canonical `ℚ`-linear equivalence `QSymA Unit ≃ₗ[ℚ] ClassicalQSym`. -/
noncomputable def qsymAUnitLinearEquiv : QSymA Unit ≃ₗ[ℚ] ClassicalQSym :=
  qsymABasisM.equiv qsymBasisM compEquivSentenceUnit.symm

@[simp] theorem qsymAUnitLinearEquiv_qsymAM (K : Sentence Unit) :
    qsymAUnitLinearEquiv (qsymAM K) = qsymM (compEquivSentenceUnit.symm K) := by
  simpa [qsymAUnitLinearEquiv] using
    (Module.Basis.equiv_apply (b := qsymABasisM) (b' := qsymBasisM)
      (e := compEquivSentenceUnit.symm) K)
@[simp] theorem qsymAUnitLinearEquiv_symm_qsymM (α : List ℕ+) :
    qsymAUnitLinearEquiv.symm (qsymM α) = qsymAM (compEquivSentenceUnit α) := by
  rw [qsymAUnitLinearEquiv, Module.Basis.equiv_symm]; simpa using
    (Module.Basis.equiv_apply (b := qsymBasisM) (b' := qsymABasisM) (e := compEquivSentenceUnit) α)

/-- Canonical `ℚ`-algebra equivalence `QSymA Unit ≃ₐ[ℚ] ClassicalQSym`. -/
noncomputable def qsymAUnitAlgEquiv : QSymA Unit ≃ₐ[ℚ] ClassicalQSym :=
  AlgEquiv.ofLinearEquiv qsymAUnitLinearEquiv
    (by
      have h0 : compEquivSentenceUnit.symm ([] : Sentence Unit) = [] :=
        compEquivSentenceUnit.injective (by simp)
      rw [← qsymAM_nil, qsymAUnitLinearEquiv_qsymAM, h0, qsymM_nil])
    (fun f g ↦ by
      have heq : qsymAUnitLinearEquiv.toLinearMap.comp (LinearMap.mul' ℚ (QSymA Unit)) =
          (LinearMap.mul' ℚ ClassicalQSym).comp
            (TensorProduct.map qsymAUnitLinearEquiv.toLinearMap
              qsymAUnitLinearEquiv.toLinearMap) :=
        (qsymABasisM.tensorProduct qsymABasisM).ext fun ⟨K₁, K₂⟩ ↦ by
          simp only [LinearMap.comp_apply, Module.Basis.tensorProduct_apply',
            TensorProduct.map_tmul, LinearMap.mul'_apply, LinearEquiv.coe_coe, qsymABasisM_apply,
            qsymAUnitLinearEquiv_qsymAM, qsymAM_mul, qsymM_mul, Equiv.apply_symm_apply,
            map_multiset_sum, Multiset.map_map, Function.comp_def]
      exact DFunLike.congr_fun heq (f ⊗ₜ[ℚ] g))

/-- Uncoloring `ℚ`-algebra homomorphism `υ : QSymA A →ₐ[ℚ] ClassicalQSym` (`main.tex` L463). -/
noncomputable def qsymAUncolorAlgHom [Fintype A] : QSymA A →ₐ[ℚ] ClassicalQSym :=
  qsymAUnitAlgEquiv.toAlgHom.comp qsymAUncolorSeriesAlgHom

@[simp] theorem qsymAUncolorAlgHom_qsymAM [Fintype A] (I : Sentence A) :
    qsymAUncolorAlgHom (qsymAM I) = qsymM (compPNatOfSentence I) := by
  change qsymAUnitLinearEquiv (qsymAUncolorSeriesAlgHom (qsymAM I)) = qsymM (compPNatOfSentence I)
  rw [qsymAUncolorSeriesAlgHom_qsymAM, qsymAUnitLinearEquiv_qsymAM, Equiv.symm_apply_apply]

/-- Uncoloring bialgebra and Hopf morphism `υ : QSymA A →ₐc[ℚ] ClassicalQSym` (L463 & L2373). -/
noncomputable def qsymAUncolor [Fintype A] : QSymA A →ₐc[ℚ] ClassicalQSym :=
  BialgHom.ofAlgHom qsymAUncolorAlgHom
    (by
      classical
      apply AlgHom.toLinearMap_injective; refine qsymABasisM.ext fun I ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, qsymABasisM_apply,
        AlgHom.coe_toLinearMap, Bialgebra.counitAlgHom_apply, qsymAUncolorAlgHom_qsymAM,
        counit_qsymM, counit_qsymAM, compPNatOfSentence_def]
      exact if_congr List.map_eq_nil_iff rfl rfl)
    (by
      apply AlgHom.toLinearMap_injective; refine qsymABasisM.ext fun I ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, qsymABasisM_apply,
        AlgHom.coe_toLinearMap]
      change Algebra.TensorProduct.map qsymAUncolorAlgHom qsymAUncolorAlgHom
          (Coalgebra.comul (R := ℚ) (qsymAM I)) =
        Coalgebra.comul (R := ℚ) (qsymAUncolorAlgHom (qsymAM I))
      rw [comul_qsymAM, qsymAUncolorAlgHom_qsymAM, comul_qsymM, map_sum]
      refine Finset.sum_bij (fun p _ ↦ (compPNatOfSentence p.1, compPNatOfSentence p.2))
        ?_ ?_ ?_ fun p _ ↦ by simp [Algebra.TensorProduct.map_tmul]
      · intro p hp
        rw [mem_compSplits_iff, ← compPNatOfSentence_append, mem_sentenceSplits_iff.mp hp]
      · intro p₁ hp₁ p₂ hp₂ hEq
        have hlen : List.length p₁.1 = List.length p₂.1 := by
          have h1 := congrArg (List.length ∘ Prod.fst) hEq; dsimp only [Function.comp_apply] at h1
          rwa [length_compPNatOfSentence, length_compPNatOfSentence,
            Sentence.length_eq_list_length, Sentence.length_eq_list_length] at h1
        have happ := (mem_sentenceSplits_iff.mp hp₁).trans (mem_sentenceSplits_iff.mp hp₂).symm
        exact Prod.ext (List.append_inj_left happ hlen) (List.append_inj_right happ hlen)
      · intro q hq; have hq_eq := mem_compSplits_iff.mp hq
        refine ⟨(I.take q.1.length, I.drop q.1.length),
          mem_sentenceSplits_iff.mpr (List.take_append_drop q.1.length I), Prod.ext ?_ ?_⟩
        · dsimp only; rw [compPNatOfSentence_def, List.map_take, ← compPNatOfSentence_def, ← hq_eq,
            List.take_left]
        · dsimp only; rw [compPNatOfSentence_def, List.map_drop, ← compPNatOfSentence_def, ← hq_eq,
            List.drop_left])

@[simp] theorem coe_qsymAUncolor_toAlgHom [Fintype A] :
    (qsymAUncolor (A := A) : QSymA A →ₐ[ℚ] ClassicalQSym) = qsymAUncolorAlgHom := rfl
@[simp] theorem qsymAUncolor_qsymAM [Fintype A] (I : Sentence A) :
    qsymAUncolor (qsymAM I) = qsymM (compPNatOfSentence I) := qsymAUncolorAlgHom_qsymAM I

/-- Compatibility between `qsymAUncolor` and `PCSeries.uncolorPCSeries` (`main.tex` L463). -/
theorem val_qsymAUnitAlgEquiv_symm_qsymAUncolor [Fintype A] (f : QSymA A) :
    (qsymAUnitAlgEquiv.symm (qsymAUncolor f)).val = PCSeries.uncolorPCSeries f.val := by
  have heq : qsymAUnitAlgEquiv.symm (qsymAUncolor f) = qsymAUncolorSeriesAlgHom f :=
    qsymAUnitLinearEquiv.symm_apply_apply (qsymAUncolorSeriesAlgHom f)
  rw [heq, val_qsymAUncolorSeriesAlgHom]

/-- Explicit coordinate formula for `qsymAUncolor` (`main.tex` L2589). -/
theorem qsymCoeffM_qsymAUncolor [Fintype A] (α : List ℕ+) (f : QSymA A) :
    qsymCoeffM α (qsymAUncolor f) =
      ∑ m ∈ PCMonomial.uncolorFibers (PCMonomial.stdMonomial (compEquivSentenceUnit α)),
        qsymACoeffM m.toSentence f := by
  have hlin : (qsymCoeffM α).comp qsymAUnitLinearEquiv.toLinearMap =
      qsymACoeffM (compEquivSentenceUnit α) :=
    qsymABasisM.ext fun K ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, qsymABasisM_apply,
        qsymAUnitLinearEquiv_qsymAM, qsymCoeffM_qsymM, qsymACoeffM_qsymAM]
      exact if_congr (Equiv.symm_apply_eq compEquivSentenceUnit) rfl rfl
  have h1 : qsymCoeffM α (qsymAUncolor f) =
      qsymACoeffM (compEquivSentenceUnit α) (qsymAUnitAlgEquiv.symm (qsymAUncolor f)) := by
    have hc := DFunLike.congr_fun hlin (qsymAUnitAlgEquiv.symm (qsymAUncolor f))
    change qsymCoeffM α (qsymAUnitLinearEquiv (qsymAUnitLinearEquiv.symm (qsymAUncolor f))) =
      qsymACoeffM (compEquivSentenceUnit α) (qsymAUnitAlgEquiv.symm (qsymAUncolor f)) at hc
    rwa [qsymAUnitLinearEquiv.apply_symm_apply] at hc
  rw [h1, qsymACoeffM_def, val_qsymAUnitAlgEquiv_symm_qsymAUncolor,
    PCSeries.uncolorPCSeries_apply_coeff]
  exact Finset.sum_congr rfl fun m _ ↦ val_coeff_eq_qsymACoeffM f m

theorem qsymAUncolor_antipode [Fintype A] (f : QSymA A) :
    qsymAUncolor (HopfAlgebra.antipode ℚ f) = HopfAlgebra.antipode ℚ (qsymAUncolor f) :=
  BialgHomClass.map_antipode qsymAUncolor f

theorem qsymAUncolor_surjective [Fintype A] [Nonempty A] :
    Function.Surjective (qsymAUncolor (A := A)) := by
  rcases ‹Nonempty A› with ⟨a⟩; intro y
  refine ⟨∑ α ∈ (qsymBasisM.repr y).support,
    qsymBasisM.repr y α • qsymAM (@sentenceOfCompPNat A ⟨a⟩ α), ?_⟩
  rw [map_sum]
  conv_rhs => rw [← qsymBasisM.linearCombination_repr y, Finsupp.linearCombination_apply,
    Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [map_smul, qsymAUncolor_qsymAM, @compPNatOfSentence_sentenceOfCompPNat A ⟨a⟩ α,
    qsymBasisM_apply]

/-- Bijectivity of `υ : QSymA A → ClassicalQSym` when `[Unique A]` (`main.tex` L463 & L2373). -/
theorem qsymAUncolor_bijective [Fintype A] [Unique A] :
    Function.Bijective (qsymAUncolor (A := A)) := by
  let invLin : ClassicalQSym →ₗ[ℚ] QSymA A :=
    qsymBasisM.constr ℚ fun α ↦ qsymAM (sentenceOfCompPNat (A := A) α)
  have hinv : ∀ α : List ℕ+, invLin (qsymM α) = qsymAM (sentenceOfCompPNat (A := A) α) :=
    fun α ↦ by rw [← qsymBasisM_apply α]; dsimp only [invLin]; rw [Module.Basis.constr_basis]
  have hleft : Function.LeftInverse invLin (qsymAUncolor (A := A)) := fun f ↦
    DFunLike.congr_fun (qsymABasisM.ext fun I ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, qsymABasisM_apply]
      change invLin (qsymAUncolor (qsymAM I)) = qsymAM I
      rw [qsymAUncolor_qsymAM, hinv, sentenceOfCompPNat_compPNatOfSentence] :
      invLin.comp (qsymAUncolor (A := A)).toLinearMap = LinearMap.id) f
  have hright : Function.RightInverse invLin (qsymAUncolor (A := A)) := fun y ↦
    DFunLike.congr_fun (qsymBasisM.ext fun α ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, qsymBasisM_apply]
      change qsymAUncolor (invLin (qsymM α)) = qsymM α
      rw [hinv, qsymAUncolor_qsymAM, compPNatOfSentence_sentenceOfCompPNat] :
      (qsymAUncolor (A := A)).toLinearMap.comp invLin = LinearMap.id) y
  exact ⟨hleft.injective, hright.surjective⟩

/-- Bialgebra and Hopf isomorphism `υ : QSymA A ≃ₐc[ℚ] ClassicalQSym` when `[Unique A]`. -/
noncomputable def qsymAUncolorEquiv [Fintype A] [Unique A] : QSymA A ≃ₐc[ℚ] ClassicalQSym :=
  BialgEquiv.ofBijective qsymAUncolor qsymAUncolor_bijective

@[simp] theorem coe_qsymAUncolorEquiv [Fintype A] [Unique A] :
    ⇑(qsymAUncolorEquiv (A := A)) = qsymAUncolor := rfl
@[simp] theorem qsymAUncolorEquiv_apply [Fintype A] [Unique A] (f : QSymA A) :
    qsymAUncolorEquiv f = qsymAUncolor f := rfl
@[simp] theorem qsymAUncolorEquiv_symm_qsymM [Fintype A] [Unique A] (α : List ℕ+) :
    (qsymAUncolorEquiv (A := A)).symm (qsymM α) = qsymAM (sentenceOfCompPNat (A := A) α) := by
  apply EquivLike.injective (qsymAUncolorEquiv (A := A))
  rw [BialgEquiv.apply_symm_apply, qsymAUncolorEquiv_apply, qsymAUncolor_qsymAM,
    compPNatOfSentence_sentenceOfCompPNat]

theorem qsymAUncolor_bijective_of_card_eq_one [Fintype A] (hA : Fintype.card A = 1) :
    Function.Bijective (qsymAUncolor (A := A)) := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hA; exact @qsymAUncolor_bijective A _ ⟨⟨a⟩, ha⟩

/-- Bialgebra and Hopf isomorphism `QSymA A ≃ₐc[ℚ] ClassicalQSym` when `Fintype.card A = 1`. -/
noncomputable def qsymAUncolorEquivOfCardEqOne [Fintype A] (hA : Fintype.card A = 1) :
    QSymA A ≃ₐc[ℚ] ClassicalQSym :=
  BialgEquiv.ofBijective qsymAUncolor (qsymAUncolor_bijective_of_card_eq_one hA)

end Uncoloring

/-! ### Part 5: Compiled Examples in Section 2.4.2 (`main.tex` L427–L455) -/

section Examples

/-- §2.4.2 Example 1 (`main.tex` L427–L429), reordering and combining on `A = Fin 3`. -/
theorem example_monomial_reorder_combine :
    let a : Fin 3 := 0; let b : Fin 3 := 1; let c : Fin 3 := 2
    PCMonomial.var c 2 * PCMonomial.var a 3 * PCMonomial.var b 1 * PCMonomial.var a 2 =
      PCMonomial.var b 1 * PCMonomial.var c 2 * PCMonomial.var a 2 * PCMonomial.var a 3 ∧
    PCMonomial.var b 1 * PCMonomial.var c 2 * PCMonomial.var a 2 * PCMonomial.var a 3 =
      PCMonomial.wordVar ⟨[b], by simp⟩ 1 * PCMonomial.wordVar ⟨[c, a], by simp⟩ 2 *
        PCMonomial.wordVar ⟨[a], by simp⟩ 3 := by
  refine ⟨PCMonomial.ext_wordAt fun j ↦ ?_, PCMonomial.ext_wordAt fun j ↦ ?_⟩ <;>
    simp only [PCMonomial.mul_wordAt, PCMonomial.wordAt_var, PCMonomial.wordAt_wordVar] <;>
    split_ifs <;> simp_all

/-- §2.4.2 Example 1 (`main.tex` L428–L429): associated sentence `(b, ca, a)`. -/
theorem example_monomial_toSentence :
    let a : Fin 3 := 0; let b : Fin 3 := 1; let c : Fin 3 := 2
    (PCMonomial.var c 2 * PCMonomial.var a 3 * PCMonomial.var b 1 *
      PCMonomial.var a 2).toSentence = [⟨[b], by simp⟩, ⟨[c, a], by simp⟩, ⟨[a], by simp⟩] := by
  dsimp only
  rw [example_monomial_reorder_combine.1, example_monomial_reorder_combine.2, mul_assoc,
    PCMonomial.toSentence_wordVar_mul, PCMonomial.toSentence_wordVar_mul,
    PCMonomial.toSentence_wordVar]
  · intro k hk; rw [PCMonomial.support_wordVar, Finset.mem_singleton] at hk; omega
  · intro k hk; rw [PCMonomial.mul_support, PCMonomial.support_wordVar, PCMonomial.support_wordVar,
      Finset.mem_union, Finset.mem_singleton, Finset.mem_singleton] at hk; omega

/-- General two-word monomial coefficient identity for `M_{(w₁, w₂)}`. -/
theorem val_qsymAM_pair_coeff {A : Type*} (w₁ w₂ : NonemptyWord A) {j₁ j₂ : ℕ} (hj : j₁ < j₂) :
    (qsymAM [w₁, w₂]).val.coeff (PCMonomial.wordVar w₁ j₁ * PCMonomial.wordVar w₂ j₂) = 1 := by
  refine val_qsymAM_coeff_of_eq ?_
  rw [PCMonomial.toSentence_wordVar_mul, PCMonomial.toSentence_wordVar]
  intro k hk; rw [PCMonomial.support_wordVar, Finset.mem_singleton] at hk; omega

/-- §2.4.2 Example 2 (`main.tex` L433–L435): `f(x_A) = 3 • M_{(a, bc)}` belongs to `QSym_A`. -/
theorem example_three_qsymAM_isQuasisymm {j₁ j₂ : ℕ} (hj : j₁ < j₂) :
    let wa : NonemptyWord (Fin 3) := ⟨[0], by simp⟩
    let wbc : NonemptyWord (Fin 3) := ⟨[1, 2], by simp⟩
    let f : PCSeries (Fin 3) := ((3 : ℚ) • qsymAM [wa, wbc]).val
    IsQuasisymmSeries f ∧ f.coeff (PCMonomial.wordVar wa j₁ * PCMonomial.wordVar wbc j₂) = 3 :=
  ⟨((3 : ℚ) • qsymAM _).isQuasisymm, by
    simp only [QSymA.val_smul, PCSeries.smul_coeff, val_qsymAM_pair_coeff _ _ hj, mul_one]⟩

/-- §2.4.2 Example 3 (`main.tex` L440–L442): coefficients of `M_{(ab, c)}`. -/
theorem example_qsymAM_ab_c_coeff {j₁ j₂ : ℕ} :
    let wab : NonemptyWord (Fin 3) := ⟨[0, 1], by simp⟩
    let wc : NonemptyWord (Fin 3) := ⟨[2], by simp⟩
    (qsymAM [wab, wc]).val.coeff (PCMonomial.wordVar wab j₁ * PCMonomial.wordVar wc j₂) =
      if j₁ < j₂ then 1 else 0 := by
  dsimp only; by_cases hj : j₁ < j₂
  · rw [ite_eq_left hj]; exact val_qsymAM_pair_coeff _ _ hj
  · rw [ite_eq_right hj]; refine val_qsymAM_coeff_of_ne fun hsent ↦ ?_
    rcases lt_or_eq_of_le (Nat.le_of_not_lt hj) with hlt | rfl
    · rw [PCMonomial.wordVar_mul_wordVar_comm hlt.ne', PCMonomial.toSentence_wordVar_mul,
        PCMonomial.toSentence_wordVar] at hsent
      · have hval := congrArg NonemptyWord.val (List.cons.inj hsent).1; simp at hval
      · intro k hk; rw [PCMonomial.support_wordVar, Finset.mem_singleton] at hk; omega
    · rw [← PCMonomial.wordVar_append, PCMonomial.toSentence_wordVar] at hsent
      have hlen := congrArg List.length hsent; simp at hlen

/-- §2.4.2 Example 4a (`main.tex` L449–L450): 6-term shuffle `(a, bc) ⧢ (d, e)` on `Fin 5`. -/
theorem example_shuffle_eq :
    let wa : NonemptyWord (Fin 5) := ⟨[0], by simp⟩; let wd : NonemptyWord (Fin 5) := ⟨[3], by simp⟩
    let wbc : NonemptyWord (Fin 5) := ⟨[1, 2], by simp⟩
    let we : NonemptyWord (Fin 5) := ⟨[4], by simp⟩
    Sentence.shuffle [wa, wbc] [wd, we] =
      (([ [wa, wbc, wd, we], [wa, wd, wbc, we], [wd, wa, wbc, we], [wa, wd, we, wbc],
          [wd, wa, we, wbc], [wd, we, wa, wbc] ] :
        List (Sentence (Fin 5))) : Multiset (Sentence (Fin 5))) := by
  dsimp only
  simp only [Sentence.shuffle_cons_cons, Sentence.shuffle_nil_left, Sentence.shuffle_nil_right,
    Multiset.map_add, Multiset.map_singleton, ← Multiset.cons_coe, ← Multiset.singleton_add,
    Multiset.coe_nil, add_zero]; ac_rfl

/-- §2.4.2 Example 4b (`main.tex` L452–L454): 13-term quasishuffle `(a, bc) ⧢_Q (d, e)`. -/
theorem example_quasishuffle_eq :
    let wa : NonemptyWord (Fin 5) := ⟨[0], by simp⟩; let wd : NonemptyWord (Fin 5) := ⟨[3], by simp⟩
    let wbc : NonemptyWord (Fin 5) := ⟨[1, 2], by simp⟩
    let we : NonemptyWord (Fin 5) := ⟨[4], by simp⟩
    let wbcd : NonemptyWord (Fin 5) := ⟨[1, 2, 3], by simp⟩
    let wad : NonemptyWord (Fin 5) := ⟨[0, 3], by simp⟩
    let wbce : NonemptyWord (Fin 5) := ⟨[1, 2, 4], by simp⟩
    let wae : NonemptyWord (Fin 5) := ⟨[0, 4], by simp⟩
    Sentence.quasishuffle [wa, wbc] [wd, we] =
      (([ [wa, wbc, wd, we], [wa, wbcd, we], [wa, wd, wbc, we], [wad, wbc, we],
          [wa, wd, wbce], [wad, wbce], [wd, wa, wbc, we], [wd, wa, wbce],
          [wa, wd, we, wbc], [wad, we, wbc], [wd, wa, we, wbc], [wd, wae, wbc],
          [wd, we, wa, wbc] ] : List (Sentence (Fin 5))) : Multiset (Sentence (Fin 5))) := by
  dsimp only
  have hwad : (⟨[0], by simp⟩ : NonemptyWord (Fin 5)) ++ ⟨[3], by simp⟩ = ⟨[0, 3], by simp⟩ :=
    NonemptyWord.ext rfl
  have hwbcd : (⟨[1, 2], by simp⟩ : NonemptyWord (Fin 5)) ++ ⟨[3], by simp⟩ =
      ⟨[1, 2, 3], by simp⟩ := NonemptyWord.ext rfl
  have hwbce : (⟨[1, 2], by simp⟩ : NonemptyWord (Fin 5)) ++ ⟨[4], by simp⟩ =
      ⟨[1, 2, 4], by simp⟩ := NonemptyWord.ext rfl
  have hwae : (⟨[0], by simp⟩ : NonemptyWord (Fin 5)) ++ ⟨[4], by simp⟩ = ⟨[0, 4], by simp⟩ :=
    NonemptyWord.ext rfl
  simp only [Sentence.quasishuffle_cons_cons, Sentence.quasishuffle_nil_left,
    Sentence.quasishuffle_nil_right, Multiset.map_add, Multiset.map_singleton, hwad, hwbcd, hwbce,
    hwae, ← Multiset.cons_coe, ← Multiset.singleton_add, Multiset.coe_nil, add_zero]; ac_rfl

/-- §2.4.2 Example 4 (`main.tex` L451–L455): `((a, bc) ⧢_Q (d, e)).card = 13`. -/
theorem example_quasishuffle_card :
    let wa : NonemptyWord (Fin 5) := ⟨[0], by simp⟩; let wd : NonemptyWord (Fin 5) := ⟨[3], by simp⟩
    let wbc : NonemptyWord (Fin 5) := ⟨[1, 2], by simp⟩
    let we : NonemptyWord (Fin 5) := ⟨[4], by simp⟩
    (Sentence.quasishuffle [wa, wbc] [wd, we]).card = 13 := by
  dsimp only; rw [example_quasishuffle_eq, Multiset.coe_card]; rfl

/-- §2.4.2 Example 4 (`main.tex` L452–L458): 13-term product `M_{(a, bc)} * M_{(d, e)}`. -/
theorem example_qsymAM_mul_ab_c_d_e :
    let wa : NonemptyWord (Fin 5) := ⟨[0], by simp⟩; let wd : NonemptyWord (Fin 5) := ⟨[3], by simp⟩
    let wbc : NonemptyWord (Fin 5) := ⟨[1, 2], by simp⟩
    let we : NonemptyWord (Fin 5) := ⟨[4], by simp⟩
    let wbcd : NonemptyWord (Fin 5) := ⟨[1, 2, 3], by simp⟩
    let wad : NonemptyWord (Fin 5) := ⟨[0, 3], by simp⟩
    let wbce : NonemptyWord (Fin 5) := ⟨[1, 2, 4], by simp⟩
    let wae : NonemptyWord (Fin 5) := ⟨[0, 4], by simp⟩
    qsymAM [wa, wbc] * qsymAM [wd, we] =
      qsymAM [wa, wbc, wd, we] + qsymAM [wa, wbcd, we] + qsymAM [wa, wd, wbc, we] +
        qsymAM [wad, wbc, we] + qsymAM [wa, wd, wbce] + qsymAM [wad, wbce] +
        qsymAM [wd, wa, wbc, we] + qsymAM [wd, wa, wbce] + qsymAM [wa, wd, we, wbc] +
        qsymAM [wad, we, wbc] + qsymAM [wd, wa, we, wbc] + qsymAM [wd, wae, wbc] +
        qsymAM [wd, we, wa, wbc] := by
  dsimp only; rw [qsymAM_mul, example_quasishuffle_eq]; simp [add_assoc]

end Examples

end Papers.arxiv_2412_11013
