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

public import Papers.arxiv_2412_11013.PSymA
public import Papers.arxiv_2412_11013.QSymA
public import TauCeti.Algebra.HopfAlgebra.Subalgebra
public import PaperLib.Algebra.Bialgebra.Subbialgebra.Hopf

/-!
# The Colored Symmetric Functions (`SymA`) and Hopf Duality

Formalization of Section 4 (*The colored symmetric functions: `Sym_A`*, `main.tex` L2375–L2597)
of Spencer Daugherty's paper *A Hopf algebra generalization of the symmetric functions in partially
commutative variables* (`arXiv:2412.11013v1`), covering the noncommutative colored symmetric Hopf
subalgebra `SymA A` of `QSymA A`, its colored monomial basis `symABasisM` (`{m_P}`), size grading
`symAGrade`, multiplication `m_P m_S = ∑_Q r^Q_{P,S} m_Q`, cocommutative coproduct
`Δ(m_P) = ∑_{Q ⊑ P} m_Q ⊗ m_{P ∖∖ Q}`, Hopf pairing `psymASymAPairing` with `PSymA A`,
adjointness `psymAChi ⊣ symAInclude`, variable-uncoloring Hopf morphism `symAUncolor` (unary
isomorphism `symAUncolorEquiv`, commuting 7-algebra diagram `fig_alg_diag_commutes`, and
counterexamples to the literal formula `m_P ↦ m_{wℓ(P)}`), and all compiled §4 examples.

- **Errata**: L2417 writes `m_P m_s` (`m_S`); L2486 writes `m_p` (`m_P`); L2470 omits `Δ` on LHS of
  `Δ(m_{λ_a})`; Def L2459 `υ_lit(m_P) = m_{wℓ(P)}` fails multiplicativity and Prop L2583
  `i ∘ υ = υ ∘ i` when `|A| ≥ 2` (L2588 wrongly equates `∑_{wℓ(P)=sort(α)} d_P` with
  `∑_{wℓ(I)=α} d_{sort(I)}`), whereas `symAUncolor` (`x_{a,i} ↦ x_i`) makes `fig:alg_diag` commute.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

open TensorProduct Coalgebra Bialgebra Finset
open scoped Coalgebra

/-! ### Part 1: Symmetric Power Series, `SymA` Carrier, Monomial Basis, and Size Grading -/

section CarrierBasisGrading

/-- A degree-bounded series `f : PCSeries A` is colored symmetric if it is invariant under
renaming indices along every permutation `σ : Equiv.Perm ℕ` (`main.tex` L2381). -/
def IsSymmSeries {A : Type*} (f : PCSeries A) : Prop :=
  ∀ σ : Equiv.Perm ℕ, PCSeries.renameSeries σ f = f

/-- P-sentence characterization of `IsSymmSeries`: two monomials associated with the same
p-sentence have equal coefficients (`main.tex` L2381). -/
theorem isSymmSeries_iff_coeff_eq {A : Type*} [LinearOrder A] {f : PCSeries A} :
    IsSymmSeries f ↔
      ∀ m₁ m₂ : PCMonomial A, m₁.toSentence.sort = m₂.toSentence.sort →
        f.coeff m₁ = f.coeff m₂ :=
  PCSeries.renameSeries_eq_self_iff f

namespace IsSymmSeries
variable {A : Type*} {f g : PCSeries A}
theorem coeff_eq_of_sort_eq [LinearOrder A] (hf : IsSymmSeries f) {m₁ m₂ : PCMonomial A}
    (h : m₁.toSentence.sort = m₂.toSentence.sort) : f.coeff m₁ = f.coeff m₂ :=
  isSymmSeries_iff_coeff_eq.mp hf m₁ m₂ h
theorem coeff_eq_coeff_stdMonomial [LinearOrder A] (hf : IsSymmSeries f) (m : PCMonomial A) :
    f.coeff m = f.coeff (PCMonomial.stdMonomial m.toSentence.sort.toSentence) :=
  hf.coeff_eq_of_sort_eq (by rw [PCMonomial.toSentence_stdMonomial, PSentence.sort_toSentence])
theorem zero : IsSymmSeries (0 : PCSeries A) := fun _ ↦ map_zero _
theorem one : IsSymmSeries (1 : PCSeries A) := fun _ ↦ map_one _
theorem add (hf : IsSymmSeries f) (hg : IsSymmSeries g) : IsSymmSeries (f + g) :=
  fun σ ↦ by rw [map_add, hf σ, hg σ]
theorem neg (hf : IsSymmSeries f) : IsSymmSeries (-f) := fun σ ↦ by rw [map_neg, hf σ]
theorem sub (hf : IsSymmSeries f) (hg : IsSymmSeries g) : IsSymmSeries (f - g) :=
  fun σ ↦ by rw [map_sub, hf σ, hg σ]
theorem mul (hf : IsSymmSeries f) (hg : IsSymmSeries g) : IsSymmSeries (f * g) :=
  fun σ ↦ by rw [map_mul, hf σ, hg σ]
theorem pow (hf : IsSymmSeries f) (n : ℕ) : IsSymmSeries (f ^ n) := fun σ ↦ by rw [map_pow, hf σ]
theorem smul_rat (q : ℚ) (hf : IsSymmSeries f) : IsSymmSeries (q • f) :=
  fun σ ↦ by rw [map_smul, hf σ]
theorem algebraMap_mem (q : ℚ) : IsSymmSeries (algebraMap ℚ (PCSeries A) q) :=
  fun σ ↦ (PCSeries.renameSeries σ).commutes q
/-- Every colored symmetric series is colored quasisymmetric (`main.tex` L2389). -/
theorem isQuasisymmSeries [LinearOrder A] (hf : IsSymmSeries f) : IsQuasisymmSeries f :=
  isQuasisymmSeries_of_renameSeries_eq hf
end IsSymmSeries

/-- The noncommutative `ℚ`-subalgebra of colored symmetric series inside `PCSeries A`. -/
noncomputable def symASubalgebra (A : Type*) : Subalgebra ℚ (PCSeries A) where
  carrier := {f | IsSymmSeries f}
  mul_mem' hf hg := hf.mul hg; one_mem' := IsSymmSeries.one
  add_mem' hf hg := hf.add hg; zero_mem' := IsSymmSeries.zero
  algebraMap_mem' := IsSymmSeries.algebraMap_mem
@[simp] theorem mem_symASubalgebra_iff {A : Type*} {f : PCSeries A} :
    f ∈ symASubalgebra A ↔ IsSymmSeries f := Iff.rfl

/-- Colored symmetric functions `Sym_A` over `ℚ` (`main.tex` L2380), a noncommutative graded
Hopf subalgebra of `QSymA A`. -/
@[ext] structure SymA (A : Type*) where
  /-- The underlying formal power series in `PCSeries A`. -/
  val : PCSeries A
  /-- Invariance under every permutation `σ : Equiv.Perm ℕ` of the second indices. -/
  isSymm : IsSymmSeries val

namespace SymA
variable {A : Type*}
theorem val_injective : Function.Injective (val (A := A)) := fun _ _ h ↦ SymA.ext h
noncomputable instance instZero : Zero (SymA A) := ⟨⟨0, IsSymmSeries.zero⟩⟩
noncomputable instance instOne : One (SymA A) := ⟨⟨1, IsSymmSeries.one⟩⟩
noncomputable instance instAdd : Add (SymA A) := ⟨fun f g ↦ ⟨f.val + g.val, f.isSymm.add g.isSymm⟩⟩
noncomputable instance instNeg : Neg (SymA A) := ⟨fun f ↦ ⟨-f.val, f.isSymm.neg⟩⟩
noncomputable instance instSub : Sub (SymA A) := ⟨fun f g ↦ ⟨f.val - g.val, f.isSymm.sub g.isSymm⟩⟩
noncomputable instance instMul : Mul (SymA A) := ⟨fun f g ↦ ⟨f.val * g.val, f.isSymm.mul g.isSymm⟩⟩
noncomputable instance instSMulNat : SMul ℕ (SymA A) :=
  ⟨fun n f ↦ ⟨n • f.val, fun σ ↦ by rw [map_nsmul, f.isSymm σ]⟩⟩
noncomputable instance instSMulInt : SMul ℤ (SymA A) :=
  ⟨fun z f ↦ ⟨z • f.val, fun σ ↦ by rw [map_zsmul, f.isSymm σ]⟩⟩
noncomputable instance instSMulRat : SMul ℚ (SymA A) := ⟨fun q f ↦ ⟨q • f.val, f.isSymm.smul_rat q⟩⟩
noncomputable instance instAddCommGroup : AddCommGroup (SymA A) where
  add_assoc _ _ _ := SymA.ext (add_assoc _ _ _); zero_add _ := SymA.ext (zero_add _)
  add_zero _ := SymA.ext (add_zero _); nsmul n f := n • f
  nsmul_zero _ := SymA.ext (zero_smul ℕ _); nsmul_succ _ _ := SymA.ext (succ_nsmul _ _)
  zsmul z f := z • f; zsmul_zero' _ := SymA.ext (zero_smul ℤ _)
  zsmul_succ' n f := SymA.ext (SubNegMonoid.zsmul_succ' n f.val)
  zsmul_neg' n f := SymA.ext (SubNegMonoid.zsmul_neg' n f.val)
  neg_add_cancel _ := SymA.ext (neg_add_cancel _); add_comm _ _ := SymA.ext (add_comm _ _)
  sub_eq_add_neg _ _ := SymA.ext (sub_eq_add_neg _ _)
noncomputable instance instRing : Ring (SymA A) where
  __ := instAddCommGroup; mul_assoc _ _ _ := SymA.ext (mul_assoc _ _ _)
  one_mul _ := SymA.ext (one_mul _); mul_one _ := SymA.ext (mul_one _)
  left_distrib _ _ _ := SymA.ext (left_distrib _ _ _)
  right_distrib _ _ _ := SymA.ext (right_distrib _ _ _)
  zero_mul _ := SymA.ext (zero_mul _); mul_zero _ := SymA.ext (mul_zero _)
  natCast n := ⟨(n : PCSeries A), fun σ ↦ map_natCast (PCSeries.renameSeries σ) n⟩
  natCast_zero := SymA.ext Nat.cast_zero; natCast_succ n := SymA.ext (Nat.cast_succ n)
  intCast z := ⟨(z : PCSeries A), fun σ ↦ map_intCast (PCSeries.renameSeries σ) z⟩
  intCast_ofNat n := SymA.ext (Int.cast_natCast n)
  intCast_negSucc n := SymA.ext (Int.cast_negSucc n)
  npow n f := ⟨f.val ^ n, f.isSymm.pow n⟩
  npow_zero _ := SymA.ext (pow_zero _); npow_succ n f := SymA.ext (pow_succ f.val n)
noncomputable instance instAlgebraRat : Algebra ℚ (SymA A) where
  algebraMap :=
    { toFun := fun q ↦ ⟨algebraMap ℚ (PCSeries A) q, IsSymmSeries.algebraMap_mem q⟩
      map_one' := SymA.ext (map_one _), map_mul' := fun _ _ ↦ SymA.ext (map_mul _ _ _)
      map_zero' := SymA.ext (map_zero _), map_add' := fun _ _ ↦ SymA.ext (map_add _ _ _) }
  commutes' q f := SymA.ext (Algebra.commutes q f.val)
  smul_def' q f := SymA.ext (Algebra.smul_def q f.val)
instance instNontrivial : Nontrivial (SymA A) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg (fun f : SymA A ↦ f.val.coeff 1) h)⟩⟩
@[simp] theorem val_zero : (0 : SymA A).val = 0 := rfl
@[simp] theorem val_one : (1 : SymA A).val = 1 := rfl
@[simp] theorem val_add (f g : SymA A) : (f + g).val = f.val + g.val := rfl
@[simp] theorem val_neg (f : SymA A) : (-f).val = -f.val := rfl
@[simp] theorem val_sub (f g : SymA A) : (f - g).val = f.val - g.val := rfl
@[simp] theorem val_mul (f g : SymA A) : (f * g).val = f.val * g.val := rfl
@[simp] theorem val_pow (f : SymA A) (n : ℕ) : (f ^ n).val = f.val ^ n := rfl
@[simp] theorem val_smul (q : ℚ) (f : SymA A) : (q • f).val = q • f.val := rfl
@[simp] theorem val_natCast (n : ℕ) : ((n : SymA A)).val = (n : PCSeries A) := rfl
@[simp] theorem val_intCast (z : ℤ) : ((z : SymA A)).val = (z : PCSeries A) := rfl
@[simp] theorem val_algebraMap (q : ℚ) : (algebraMap ℚ (SymA A) q).val = algebraMap ℚ _ q := rfl
@[simp] theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → SymA A) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val :=
  map_sum ({ toFun := SymA.val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    SymA A →+ PCSeries A) f s
end SymA

variable {A : Type*}
/-- Canonical `ℚ`-algebra equivalence between `SymA A` and `symASubalgebra A`. -/
noncomputable def symASubalgebraEquiv : SymA A ≃ₐ[ℚ] symASubalgebra A where
  toFun f := ⟨f.val, f.isSymm⟩; invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_mul' _ _ := rfl; map_add' _ _ := rfl
  commutes' _ := rfl
@[simp] theorem coe_symASubalgebraEquiv_apply (f : SymA A) :
    (symASubalgebraEquiv f : PCSeries A) = f.val := rfl
/-- Injective `ℚ`-algebra inclusion of `SymA A` into `PCSeries A`. -/
noncomputable def symAToPCSeries : SymA A →ₐ[ℚ] PCSeries A where
  toFun := SymA.val; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl
  commutes' _ := rfl
@[simp] theorem symAToPCSeries_apply (f : SymA A) : symAToPCSeries f = f.val := rfl
theorem symAToPCSeries_injective : Function.Injective (symAToPCSeries (A := A)) :=
  SymA.val_injective

section LinearOrderCarrier
variable [LinearOrder A]
/-- Injective `ℚ`-algebra inclusion `SymA A →ₐ[ℚ] QSymA A` (`main.tex` L2389). -/
noncomputable def symAIncludeAlgHom : SymA A →ₐ[ℚ] QSymA A where
  toFun f := ⟨f.val, f.isSymm.isQuasisymmSeries⟩
  map_one' := QSymA.ext rfl; map_mul' _ _ := QSymA.ext rfl; map_zero' := QSymA.ext rfl
  map_add' _ _ := QSymA.ext rfl; commutes' _ := QSymA.ext rfl
@[simp] theorem val_symAIncludeAlgHom (f : SymA A) : (symAIncludeAlgHom f).val = f.val := rfl
theorem symAIncludeAlgHom_injective : Function.Injective (symAIncludeAlgHom (A := A)) :=
  fun _ _ h ↦ SymA.ext (congrArg QSymA.val h)

/-- Colored monomial symmetric function `m_P = ∑_{sort(I) = P} M_I` (`main.tex` L2391). -/
noncomputable def symAM (P : PSentence A) : SymA A where
  val :=
    { coeff := fun m ↦ @ite _ (m.toSentence.sort = P) (Classical.propDecidable _) 1 0
      bdd := ⟨P.size, fun m hm ↦ ite_eq_right fun h ↦ by
        rw [← PCMonomial.size_toSentence, ← PSentence.size_sort, h] at hm
        exact Nat.lt_irrefl _ hm⟩ }
  isSymm σ := by
    ext m; rw [PCSeries.renameSeries_apply_coeff]
    change (@ite _ ((PCMonomial.renameMonomial σ⁻¹ m).toSentence.sort = P)
      (Classical.propDecidable _) (1 : ℚ) 0) = _
    rw [PCMonomial.sort_toSentence_renameMonomial]
theorem val_symAM_coeff (P : PSentence A) (m : PCMonomial A)
    [d : Decidable (m.toSentence.sort = P)] :
    (symAM P).val.coeff m = if m.toSentence.sort = P then 1 else 0 := by
  change (@ite _ (m.toSentence.sort = P) (Classical.propDecidable _) (1 : ℚ) 0) =
    @ite _ (m.toSentence.sort = P) d (1 : ℚ) 0; split_ifs <;> rfl
@[simp] theorem val_symAM_coeff_of_eq {P : PSentence A} {m : PCMonomial A}
    (h : m.toSentence.sort = P) : (symAM P).val.coeff m = 1 := by
  classical rw [val_symAM_coeff, ite_eq_left h]
@[simp] theorem val_symAM_coeff_of_ne {P : PSentence A} {m : PCMonomial A}
    (h : m.toSentence.sort ≠ P) : (symAM P).val.coeff m = 0 := by
  classical rw [val_symAM_coeff, ite_eq_right h]
@[simp] theorem symAM_empty : symAM (PSentence.empty : PSentence A) = 1 := by
  apply SymA.ext; ext m; by_cases hm : m = 1
  · subst hm; simp
  · rw [val_symAM_coeff_of_ne fun h ↦ hm <| PCMonomial.size_eq_zero_iff.mp <| by
      simpa [PCMonomial.size_toSentence] using congrArg PSentence.size h, SymA.val_one,
      PCSeries.one_coeff_of_ne hm]

/-- Finite set of all sentences `I` whose sorted p-sentence equals `P`. -/
def sentencesOfPSentence (P : PSentence A) : Finset (Sentence A) :=
  P.toSentence.permutations.toFinset
@[simp] theorem mem_sentencesOfPSentence_iff {P : PSentence A} {I : Sentence A} :
    I ∈ sentencesOfPSentence P ↔ I.sort = P := by
  simp only [sentencesOfPSentence, List.mem_toFinset, List.mem_permutations]
  exact ⟨Sentence.sort_eq_of_perm, fun h ↦ h ▸ (Sentence.sort_toSentence_perm I).symm⟩
@[simp] theorem sentencesOfPSentence_empty :
    sentencesOfPSentence (PSentence.empty : PSentence A) = {[]} := by
  ext I; simp only [Finset.mem_singleton, mem_sentencesOfPSentence_iff]
  rw [← PSentence.sort_nil, Sentence.sort_eq_iff_perm]
  exact ⟨List.Perm.eq_nil, fun h ↦ h ▸ List.Perm.refl []⟩
@[simp] theorem sentencesOfPSentence_single (w : NonemptyWord A) :
    sentencesOfPSentence (PSentence.single w) = {[w]} := by
  ext I; simp only [Finset.mem_singleton, mem_sentencesOfPSentence_iff]
  rw [← (PSentence.single w).sort_toSentence, PSentence.toSentence_single,
    Sentence.sort_eq_iff_perm]; exact List.perm_singleton

/-- Expansion `m_P = ∑_{sort(I) = P} M_I` under `symAIncludeAlgHom` (`main.tex` L2391). -/
theorem symAIncludeAlgHom_symAM (P : PSentence A) :
    symAIncludeAlgHom (symAM P) = ∑ I ∈ sentencesOfPSentence P, qsymAM I := by
  classical refine ext_qsymACoeffM fun K ↦ ?_
  rw [qsymACoeffM_def, val_symAIncludeAlgHom, val_symAM_coeff, PCMonomial.toSentence_stdMonomial,
    map_sum]
  by_cases hK : K.sort = P
  · rw [ite_eq_left hK, Finset.sum_eq_single K (fun _ _ hne ↦ qsymACoeffM_qsymAM_of_ne hne)
      (fun hnot ↦ absurd (mem_sentencesOfPSentence_iff.mpr hK) hnot), qsymACoeffM_qsymAM_self]
  · rw [ite_eq_right hK]; exact (Finset.sum_eq_zero fun I hI ↦ qsymACoeffM_qsymAM_of_ne
      fun hEq : I = K ↦ hK (hEq ▸ mem_sentencesOfPSentence_iff.mp hI)).symm
@[simp] theorem symAIncludeAlgHom_symAM_single (w : NonemptyWord A) :
    symAIncludeAlgHom (symAM (PSentence.single w)) = qsymAM [w] := by
  rw [symAIncludeAlgHom_symAM, sentencesOfPSentence_single, Finset.sum_singleton]

/-- Linear coordinate functional extracting `[m_P](f)` in `SymA A` via `stdMonomial`. -/
def symACoeffM (P : PSentence A) : SymA A →ₗ[ℚ] ℚ where
  toFun f := f.val.coeff (PCMonomial.stdMonomial P.toSentence)
  map_add' _ _ := rfl; map_smul' _ _ := rfl
theorem symACoeffM_def (P : PSentence A) (f : SymA A) :
    symACoeffM P f = f.val.coeff (PCMonomial.stdMonomial P.toSentence) := rfl
theorem val_coeff_eq_symACoeffM (f : SymA A) (m : PCMonomial A) :
    f.val.coeff m = symACoeffM m.toSentence.sort f := f.isSymm.coeff_eq_coeff_stdMonomial m
theorem qsymACoeffM_symAIncludeAlgHom (I : Sentence A) (f : SymA A) :
    qsymACoeffM I (symAIncludeAlgHom f) = symACoeffM I.sort f := by
  rw [qsymACoeffM_def, val_symAIncludeAlgHom, val_coeff_eq_symACoeffM,
    PCMonomial.toSentence_stdMonomial]
@[simp] theorem symACoeffM_symAM (P S : PSentence A) :
    symACoeffM P (symAM S) = if S = P then 1 else 0 := by
  classical rw [symACoeffM_def, val_symAM_coeff, PCMonomial.toSentence_stdMonomial,
    P.sort_toSentence]; by_cases h : P = S <;> simp [h, Ne.symm]
theorem symACoeffM_symAM_self (P : PSentence A) : symACoeffM P (symAM P) = 1 := by simp
theorem symACoeffM_symAM_of_ne {P S : PSentence A} (h : S ≠ P) : symACoeffM P (symAM S) = 0 := by
  simp [h]
@[simp] theorem symACoeffM_one (P : PSentence A) :
    symACoeffM P (1 : SymA A) = if P = PSentence.empty then 1 else 0 := by
  rw [← symAM_empty, symACoeffM_symAM]; exact if_congr eq_comm rfl rfl

/-- Extensionality for `SymA A` in terms of p-sentence coordinates `symACoeffM`. -/
theorem ext_symACoeffM {f g : SymA A} (h : ∀ P : PSentence A, symACoeffM P f = symACoeffM P g) :
    f = g := by
  apply SymA.ext; ext m; rw [val_coeff_eq_symACoeffM, val_coeff_eq_symACoeffM, h m.toSentence.sort]
theorem symAM_injective : Function.Injective (symAM (A := A)) := fun P S h ↦
  (by simpa [symACoeffM_symAM] using congrArg (symACoeffM P) h : S = P).symm
@[simp] theorem symAM_inj {P S : PSentence A} : symAM P = symAM S ↔ P = S := symAM_injective.eq_iff
@[simp] theorem symAM_ne_zero (P : PSentence A) : symAM P ≠ 0 := fun h ↦ one_ne_zero <|
  (symACoeffM_symAM_self P).symm.trans <| (congrArg (symACoeffM P) h).trans (map_zero _)

/-- Degree-`n` homogeneous submodule of `SymA A`, spanned by `m_P` with `P.size = n`. -/
def symAGrade (n : ℕ) : Submodule ℚ (SymA A) where
  carrier := {f | ∀ P : PSentence A, P.size ≠ n → symACoeffM P f = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hf hg P hP := by rw [map_add, hf P hP, hg P hP, add_zero]
  smul_mem' _ _ hf P hP := by rw [map_smul, hf P hP, smul_zero]
@[simp] theorem mem_symAGrade_iff {n : ℕ} {f : SymA A} :
    f ∈ symAGrade n ↔ ∀ P : PSentence A, P.size ≠ n → symACoeffM P f = 0 := Iff.rfl
theorem symAM_mem_symAGrade (P : PSentence A) : symAM P ∈ symAGrade P.size := fun S hS ↦ by
  rw [symACoeffM_symAM, ite_eq_right]; rintro rfl; exact hS rfl
theorem symAIncludeAlgHom_mem_qsymAGrade {n : ℕ} {f : SymA A} (hf : f ∈ symAGrade n) :
    symAIncludeAlgHom f ∈ qsymAGrade n := fun I hI ↦ by
  rw [qsymACoeffM_symAIncludeAlgHom]; exact hf I.sort (by simpa [PSentence.size_sort] using hI)
theorem symAGrade_mul_mem {i j : ℕ} {f g : SymA A}
    (hf : f ∈ symAGrade i) (hg : g ∈ symAGrade j) : f * g ∈ symAGrade (i + j) := fun P hP ↦ by
  have hmul := qsymAGrade_mul_mem (symAIncludeAlgHom_mem_qsymAGrade hf)
    (symAIncludeAlgHom_mem_qsymAGrade hg) P.toSentence (by simpa [PSentence.size_def] using hP)
  rwa [← map_mul, qsymACoeffM_symAIncludeAlgHom, P.sort_toSentence] at hmul

/-- Finite set of all p-sentences over a finite alphabet `A` of total color size `n`. -/
noncomputable def psentencesOfSize [Fintype A] (n : ℕ) : Finset (PSentence A) :=
  (Finset.univ : Finset {P : PSentence A // P.size = n}).map ⟨Subtype.val, Subtype.val_injective⟩
@[simp] theorem mem_psentencesOfSize_iff [Fintype A] {n : ℕ} {P : PSentence A} :
    P ∈ psentencesOfSize n ↔ P.size = n := by
  simp only [psentencesOfSize, Finset.mem_map, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨S, hS⟩ ↦ hS ▸ S.2, fun h ↦ ⟨⟨P, h⟩, rfl⟩⟩
@[simp] theorem psentencesOfSize_zero [Fintype A] :
    psentencesOfSize (A := A) 0 = {PSentence.empty} := by ext P; simp [PSentence.size_eq_zero_iff]
/-- Finite set of all p-sentences over a finite alphabet `A` of total color size at most `N`. -/
noncomputable def psentencesLeSize [Fintype A] (N : ℕ) : Finset (PSentence A) :=
  (Finset.range (N + 1)).disjiUnion psentencesOfSize
    (show (↑(Finset.range (N + 1)) : Set ℕ).PairwiseDisjoint psentencesOfSize from
      fun _ _ _ _ hmn ↦ Finset.disjoint_left.mpr fun _ hm hn ↦
        hmn ((mem_psentencesOfSize_iff.mp hm).symm.trans (mem_psentencesOfSize_iff.mp hn)))
@[simp] theorem mem_psentencesLeSize_iff [Fintype A] {N : ℕ} {P : PSentence A} :
    P ∈ psentencesLeSize N ↔ P.size ≤ N := by
  simp only [psentencesLeSize, Finset.mem_disjiUnion, Finset.mem_range, mem_psentencesOfSize_iff]
  exact ⟨fun ⟨_, _, hP⟩ ↦ by omega, fun h ↦ ⟨P.size, by omega, rfl⟩⟩

theorem symACoeffM_linearCombination (l : PSentence A →₀ ℚ) (P : PSentence A) :
    symACoeffM P (Finsupp.linearCombination ℚ symAM l) = l P := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_smul, symACoeffM_symAM, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hP : P ∈ l.support
  · rw [Finset.sum_eq_single P (fun _ _ hne ↦ ite_eq_right hne) fun hnot ↦ absurd hP hnot]; simp
  · rw [Finset.sum_eq_zero fun S hS ↦ ite_eq_right fun hEq : S = P ↦ hP (hEq ▸ hS)]
    exact (Finsupp.notMem_support_iff.mp hP).symm
/-- Linear equivalence identifying `SymA A` (for finite `A`) with `PSentence A →₀ ℚ`. -/
noncomputable def symARepr [Fintype A] : SymA A ≃ₗ[ℚ] (PSentence A →₀ ℚ) where
  toFun f := Finsupp.onFinset (psentencesLeSize f.val.bdd.choose) (fun P ↦ symACoeffM P f)
    fun P hP ↦ mem_psentencesLeSize_iff.mpr <| not_lt.mp fun hlt ↦ hP <| by
      have hsz : (PCMonomial.stdMonomial P.toSentence).size = P.size := by
        rw [← PCMonomial.size_toSentence, PCMonomial.toSentence_stdMonomial]; rfl
      exact f.val.bdd.choose_spec (PCMonomial.stdMonomial P.toSentence) (hsz ▸ hlt)
  invFun l := Finsupp.linearCombination ℚ symAM l
  left_inv f := ext_symACoeffM fun P ↦ symACoeffM_linearCombination _ P
  right_inv l := Finsupp.ext fun P ↦ symACoeffM_linearCombination l P
  map_add' _ _ := by ext P; simp
  map_smul' _ _ := by ext P; simp
@[simp] theorem symARepr_apply [Fintype A] (f : SymA A) (P : PSentence A) :
    symARepr f P = symACoeffM P f := rfl

/-- Colored monomial basis `{m_P}_{P ∈ PSent_A}` of `SymA A` (`main.tex` Proposition L2401). -/
noncomputable def symABasisM [Fintype A] : Module.Basis (PSentence A) ℚ (SymA A) :=
  Module.Basis.ofRepr symARepr
@[simp] theorem symABasisM_apply [Fintype A] (P : PSentence A) : symABasisM P = symAM P := by
  change Finsupp.linearCombination ℚ symAM (Finsupp.single P 1) = symAM P
  rw [Finsupp.linearCombination_single, one_smul]
@[simp] theorem symABasisM_repr_apply [Fintype A] (f : SymA A) (P : PSentence A) :
    symABasisM.repr f P = symACoeffM P f := rfl
theorem eq_sum_psentencesOfSize_symACoeffM_smul_symAM [Fintype A] {n : ℕ} {f : SymA A}
    (hf : f ∈ symAGrade n) : f = ∑ P ∈ psentencesOfSize n, symACoeffM P f • symAM P := by
  refine ext_symACoeffM fun S ↦ ?_; rw [map_sum]
  simp only [map_smul, symACoeffM_symAM, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hS : S.size = n
  · rw [Finset.sum_eq_single S (fun _ _ hne ↦ ite_eq_right hne)
      fun hnot ↦ absurd (mem_psentencesOfSize_iff.mpr hS) hnot]; simp
  · rw [hf S hS]; exact (Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun hEq : P = S ↦
      hS (hEq ▸ mem_psentencesOfSize_iff.mp hP)).symm

/-- Decomposition linear map for the size grading on `SymA A`. -/
noncomputable def symADecompose [Fintype A] :
    SymA A →ₗ[ℚ] DirectSum ℕ (fun n ↦ symAGrade (A := A) n) :=
  symABasisM.constr ℚ fun P ↦
    DirectSum.lof ℚ ℕ (fun n ↦ symAGrade (A := A) n) P.size ⟨symAM P, symAM_mem_symAGrade P⟩
@[simp] theorem symADecompose_symAM [Fintype A] (P : PSentence A) :
    symADecompose (symAM P) = DirectSum.lof ℚ ℕ (fun n ↦ symAGrade (A := A) n) P.size
      ⟨symAM P, symAM_mem_symAGrade P⟩ := by
  simpa [symADecompose] using symABasisM.constr_basis (S := ℚ) (fun S ↦
    DirectSum.lof ℚ ℕ (fun n ↦ symAGrade (A := A) n) S.size ⟨symAM S, symAM_mem_symAGrade S⟩) P

noncomputable instance instDecompositionSymAGrade [Fintype A] :
    DirectSum.Decomposition (symAGrade (A := A)) :=
  DirectSum.Decomposition.ofLinearMap symAGrade symADecompose (symABasisM.ext fun P ↦ by simp)
    (DirectSum.linearMap_ext ℚ fun n ↦ LinearMap.ext fun x ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, DirectSum.coeLinearMap_lof]
      have hx_eq := eq_sum_psentencesOfSize_symACoeffM_smul_symAM x.2
      conv_lhs => rw [hx_eq, map_sum]
      have hterm : ∀ P (hP : P ∈ psentencesOfSize n),
          symADecompose (symACoeffM P x.1 • symAM P) = DirectSum.lof ℚ ℕ
            (fun m ↦ symAGrade (A := A) m) n (symACoeffM P x.1 •
              ⟨symAM P, mem_psentencesOfSize_iff.mp hP ▸ symAM_mem_symAGrade P⟩) := fun P hP ↦ by
        have hw : P.size = n := mem_psentencesOfSize_iff.mp hP
        rw [map_smul, symADecompose_symAM, ← map_smul]; subst hw; rfl
      rw [← Finset.sum_attach (psentencesOfSize n),
        Finset.sum_congr rfl (fun P _ ↦ hterm P.1 P.2), ← map_sum]
      congr 1; ext1; simp only [Submodule.coe_sum, SetLike.val_smul]
      exact (Finset.sum_attach (psentencesOfSize n) _).trans hx_eq.symm)
end LinearOrderCarrier
end CarrierBasisGrading

/-! ### Part 2: Duality Pairing `PSymA × SymA → ℚ`, Product, Coproduct, and Hopf Structure -/

section DualityProductAndHopf
variable {A : Type*} [LinearOrder A]

/-- Canonical `ℚ`-bilinear pairing `PSymA A × SymA A → ℚ` with `⟨h_P, m_S⟩ = δ_{P, S}`
(`main.tex` Theorem L2476). -/
noncomputable def psymASymAPairing : PSymA A →ₗ[ℚ] SymA A →ₗ[ℚ] ℚ :=
  psymABasisH.constr ℚ symACoeffM
@[simp] theorem psymASymAPairing_psymAH_apply (P : PSentence A) (f : SymA A) :
    psymASymAPairing (psymAH P) f = symACoeffM P f := by
  rw [← psymABasisH_apply P, psymASymAPairing, Module.Basis.constr_basis]
@[simp] theorem psymASymAPairing_apply_symAM (u : PSymA A) (P : PSentence A) :
    psymASymAPairing u (symAM P) = psymACoeffH P u := by
  refine DFunLike.congr_fun (psymABasisH.ext fun S ↦ ?_ :
    (psymASymAPairing (A := A)).flip (symAM P) = psymACoeffH P) u
  simp only [LinearMap.flip_apply, psymABasisH_apply, psymASymAPairing_psymAH_apply,
    symACoeffM_symAM, psymACoeffH_psymAH]; by_cases h : P = S <;> simp [h, Ne.symm]
theorem psymASymAPairing_psymAH_symAM (P S : PSentence A) :
    psymASymAPairing (psymAH P) (symAM S) = if P = S then 1 else 0 := by
  rw [psymASymAPairing_psymAH_apply, symACoeffM_symAM]; by_cases h : P = S <;> simp [h, Ne.symm]
theorem areDualBases_psymAH_symAM :
    AreDualBases (psymASymAPairing (A := A)) psymAH symAM := psymASymAPairing_psymAH_symAM
theorem areDualBases_psymABasisH_symABasisM [Fintype A] :
    AreDualBases (psymASymAPairing (A := A)) psymABasisH symABasisM := fun P S ↦ by
  simp only [psymABasisH_apply, symABasisM_apply, psymASymAPairing_psymAH_symAM]
theorem ext_psymASymAPairing_left {u₁ u₂ : PSymA A}
    (h : ∀ f : SymA A, psymASymAPairing u₁ f = psymASymAPairing u₂ f) : u₁ = u₂ :=
  ext_psymACoeffH fun P ↦ by simpa using h (symAM P)
theorem ext_psymASymAPairing_right {f₁ f₂ : SymA A}
    (h : ∀ u : PSymA A, psymASymAPairing u f₁ = psymASymAPairing u f₂) : f₁ = f₂ :=
  ext_symACoeffM fun P ↦ by simpa using h (psymAH P)

theorem ext_tensorPairing_psymASymA_right [Finite A] {T₁ T₂ : SymA A ⊗[ℚ] SymA A}
    (h : ∀ P S : PSentence A,
      tensorPairing psymASymAPairing (psymAH P ⊗ₜ[ℚ] psymAH S) T₁ =
        tensorPairing psymASymAPairing (psymAH P ⊗ₜ[ℚ] psymAH S) T₂) : T₁ = T₂ := by
  classical cases nonempty_fintype A
  have hdual := areDualBases_psymABasisH_symABasisM (A := A).tensorProduct_basis
  refine (symABasisM.tensorProduct symABasisM).ext_elem fun ⟨P, S⟩ ↦ ?_
  rw [hdual.repr_left T₁ (P, S), hdual.repr_left T₂ (P, S),
    Module.Basis.tensorProduct_apply', psymABasisH_apply, psymABasisH_apply]; exact h P S

/-- Algebra-level adjointness `⟨χ(x), f⟩ = ⟨x, ι(f)⟩` between `psymAChi` and `symAIncludeAlgHom`
(`main.tex` Proposition L2489). -/
theorem isAdjoint_psymAChi_symAIncludeAlgHom :
    IsAdjoint nsymAQSymAPairing psymASymAPairing
      (psymAChi (A := A)).toLinearMap symAIncludeAlgHom.toLinearMap := fun x f ↦ by
  refine DFunLike.congr_fun (nsymABasisH.ext fun I ↦ ?_ :
    (psymASymAPairing.comp (psymAChi (A := A)).toLinearMap).flip f =
      nsymAQSymAPairing.flip (symAIncludeAlgHom f)) x
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, nsymABasisH_apply,
    nsymAQSymAPairing_nsymAH_apply, qsymACoeffM_symAIncludeAlgHom]
  change psymASymAPairing (psymAChi (nsymAH I)) f = symACoeffM I.sort f
  rw [psymAChi_nsymAH, psymASymAPairing_psymAH_apply]

/-- Multiplication in `SymA A` is adjoint to comultiplication in `PSymA A` (`main.tex` L2476). -/
theorem psymASymAPairing_mul_right (u : PSymA A) (f g : SymA A) :
    psymASymAPairing u (f * g) =
      tensorPairing psymASymAPairing (Coalgebra.comul (R := ℚ) u) (f ⊗ₜ[ℚ] g) := by
  obtain ⟨x, rfl⟩ := psymAChi_surjective u
  have hadj := isAdjoint_psymAChi_symAIncludeAlgHom x (f * g)
  change psymASymAPairing (psymAChi x) (f * g) =
    nsymAQSymAPairing x (symAIncludeAlgHom (f * g)) at hadj
  rw [hadj, map_mul, nsymAQSymAPairing_mul_right, ← CoalgHomClass.map_comp_comul_apply psymAChi x]
  induction Coalgebra.comul (R := ℚ) x using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul x₁ x₂ =>
    rw [TensorProduct.map_tmul, tensorPairing_tmul, tensorPairing_tmul]
    exact congrArg₂ (· * ·) (isAdjoint_psymAChi_symAIncludeAlgHom x₁ f).symm
      (isAdjoint_psymAChi_symAIncludeAlgHom x₂ g).symm

theorem psymASymAPairing_one_right (u : PSymA A) :
    psymASymAPairing u 1 = Coalgebra.counit (R := ℚ) u := by
  rw [← symAM_empty, psymASymAPairing_apply_symAM]
  refine DFunLike.congr_fun (psymABasisH.ext fun P ↦ ?_ :
    psymACoeffH (PSentence.empty : PSentence A) = Coalgebra.counit (R := ℚ)) u
  simp only [psymABasisH_apply, psymACoeffH_psymAH, counit_psymAH]

/-- Coordinate extraction for `m_P * m_S` (`main.tex` Thm L2417): `[m_Q](m_P * m_S) = r^Q_{P,S}`. -/
theorem symACoeffM_symAM_mul (P S Q : PSentence A) :
    symACoeffM Q (symAM P * symAM S) = (PSentence.coeffR P S Q : ℚ) := by
  rw [← psymASymAPairing_psymAH_apply, psymASymAPairing_mul_right, comul_psymAH_eq_sum_coeffR,
    LinearMap.map_sum₂]
  have hterm : ∀ ps : PSentence A × PSentence A, ps ≠ (P, S) →
      tensorPairing psymASymAPairing (psymAH ps.1 ⊗ₜ[ℚ] psymAH ps.2) (symAM P ⊗ₜ[ℚ] symAM S) = 0 :=
    fun ps hne ↦ by
      rw [tensorPairing_tmul, psymASymAPairing_psymAH_symAM, psymASymAPairing_psymAH_symAM]
      by_cases h1 : ps.1 = P
      · simp [show ps.2 ≠ S from fun h2 ↦ hne (Prod.ext h1 h2)]
      · simp [h1]
  by_cases hmem : (P, S) ∈ PSentence.comulSupport Q
  · rw [Finset.sum_eq_single (P, S) (fun ps _ hne ↦ by rw [LinearMap.map_smul₂, hterm ps hne,
      smul_zero]) (fun hnot ↦ absurd hmem hnot)]; simp [tensorPairing_tmul]
  · rw [PSentence.coeffR_eq_zero_of_notMem_comulSupport hmem, Nat.cast_zero]
    exact Finset.sum_eq_zero fun ps hps ↦ by
      rw [LinearMap.map_smul₂, hterm ps fun h ↦ hmem (h ▸ hps), smul_zero]

/-- Multiplication formula in `SymA A` (`main.tex` Thm L2417):
`m_P m_S = ∑_{Q ∈ PSent_A} r^Q_{P, S} m_Q`. -/
theorem symAM_mul (P S : PSentence A) :
    symAM P * symAM S = ∑ Q ∈ PSentence.mulSupport P S, (PSentence.coeffR P S Q : ℚ) • symAM Q := by
  refine ext_symACoeffM fun R ↦ ?_; rw [symACoeffM_symAM_mul, map_sum]
  by_cases hR : R ∈ PSentence.mulSupport P S
  · rw [Finset.sum_eq_single R (fun _ _ hne ↦ by simp [hne]) fun hnot ↦ absurd hR hnot]; simp
  · rw [show PSentence.coeffR P S R = 0 from
        by_contra fun hne ↦ hR (PSentence.mem_mulSupport_of_coeffR_ne_zero hne), Nat.cast_zero]
    exact (Finset.sum_eq_zero fun Q hQ ↦ by simp [show Q ≠ R from fun h ↦ hR (h ▸ hQ)]).symm

/-- Submultiset coproduct linear map on `SymA A` (`main.tex` Theorem L2417):
`Δ(m_P) = ∑_{Q ⊑ P} m_Q ⊗ m_{P ∖∖ Q}`. -/
noncomputable def symAComulAux [Fintype A] : SymA A →ₗ[ℚ] SymA A ⊗[ℚ] SymA A :=
  symABasisM.constr ℚ fun P ↦ ∑ Q ∈ P.submultisetFinset, symAM Q ⊗ₜ[ℚ] symAM (P.sdiff Q)
/-- Counit linear functional on `SymA A` extracting `[m_∅]`. -/
def symACounitAux : SymA A →ₗ[ℚ] ℚ := symACoeffM PSentence.empty

private lemma symAComulAux_symAM [Fintype A] (P : PSentence A) :
    symAComulAux (symAM P) = ∑ Q ∈ P.submultisetFinset, symAM Q ⊗ₜ[ℚ] symAM (P.sdiff Q) := by
  rw [← symABasisM_apply P, symAComulAux, Module.Basis.constr_basis]
private lemma sdiff_mulSort_eq_right {P₁ P₂ : PSentence A} : (P₁.mulSort P₂).sdiff P₁ = P₂ := by
  ext1; have heq : (((P₁.mulSort P₂).sdiff P₁).toSentence : Multiset (NonemptyWord A)) =
      (P₂.toSentence : Multiset (NonemptyWord A)) := by
    rw [PSentence.coe_sdiff_toSentence, PSentence.mulSort_def, Sentence.coe_sort_toSentence,
      ← Multiset.coe_add, add_tsub_cancel_left]
  exact (Multiset.coe_eq_coe.mp heq).eq_of_pairwise' ((P₁.mulSort P₂).sdiff P₁).sorted P₂.sorted
private lemma submultiset_mulSort_left (P₁ P₂ : PSentence A) : P₁.Submultiset (P₁.mulSort P₂) := by
  rw [PSentence.submultiset_iff, PSentence.mulSort_def, Sentence.coe_sort_toSentence,
    ← Multiset.coe_add]; exact le_self_add

private lemma psymASymAPairing_mul_left [Fintype A] (u₁ u₂ : PSymA A) (f : SymA A) :
    psymASymAPairing (u₁ * u₂) f =
      tensorPairing psymASymAPairing (u₁ ⊗ₜ[ℚ] u₂) (symAComulAux f) := by
  refine LinearMap.congr_fun₂ ((psymABasisH.tensorProduct psymABasisH).ext fun p ↦
    symABasisM.ext fun S ↦ ?_ : psymASymAPairing.comp (LinearMap.mul' ℚ (PSymA A)) =
      (tensorPairing psymASymAPairing).compl₂ symAComulAux) (u₁ ⊗ₜ[ℚ] u₂) f
  simp only [LinearMap.comp_apply, LinearMap.compl₂_apply, Module.Basis.tensorProduct_apply',
    LinearMap.mul'_apply, psymABasisH_apply, symABasisM_apply, psymAH_mul,
    psymASymAPairing_psymAH_symAM, symAComulAux_symAM, map_sum]
  by_cases h : p.1.mulSort p.2 = S
  · rw [ite_eq_left h, Finset.sum_eq_single p.1
        (fun Q _ hne ↦ by simp [tensorPairing_tmul, hne.symm])
      (fun hnot ↦ absurd (PSentence.mem_submultisetFinset_iff.mpr
        (h ▸ submultiset_mulSort_left p.1 p.2)) hnot)]
    simp [tensorPairing_tmul, ← h, sdiff_mulSort_eq_right]
  · rw [ite_eq_right h]; symm; refine Finset.sum_eq_zero fun Q hQ ↦ ?_
    rw [tensorPairing_tmul, psymASymAPairing_psymAH_symAM, psymASymAPairing_psymAH_symAM]
    by_cases h1 : p.1 = Q
    · subst h1; simp [show p.2 ≠ S.sdiff p.1 from fun h2 ↦ h (by
        rw [h2]; exact PSentence.mulSort_sdiff_of_submultiset
          (PSentence.mem_submultisetFinset_iff.mp hQ))]
    · simp [h1]

private lemma psymASymAPairing_one_left (f : SymA A) : psymASymAPairing 1 f = symACounitAux f := by
  rw [← psymAH_empty, psymASymAPairing_psymAH_apply]; rfl
theorem symAComulAux_one [Fintype A] : symAComulAux (1 : SymA A) = 1 ⊗ₜ[ℚ] 1 := by
  have hsub : (PSentence.empty : PSentence A).submultisetFinset = {PSentence.empty} := by
    ext Q; rw [PSentence.mem_submultisetFinset_iff, PSentence.submultiset_empty_iff,
      Finset.mem_singleton]
  rw [← symAM_empty, symAComulAux_symAM, hsub, Finset.sum_singleton, PSentence.sdiff_empty]

theorem symAComulAux_mul [Fintype A] (f₁ f₂ : SymA A) :
    symAComulAux (f₁ * f₂) = symAComulAux f₁ * symAComulAux f₂ := by
  apply ext_tensorPairing_psymASymA_right; intro P S
  rw [← psymASymAPairing_mul_left, psymASymAPairing_mul_right, Bialgebra.comul_mul]
  let comm := TensorProduct.tensorTensorTensorComm ℚ (SymA A) (SymA A) (SymA A) (SymA A)
  have ht₁ : ∀ z₁ z₂ : PSymA A ⊗[ℚ] PSymA A,
      tensorPairing psymASymAPairing (z₁ * z₂) (f₁ ⊗ₜ[ℚ] f₂) =
        tensorPairing (tensorPairing psymASymAPairing) (z₁ ⊗ₜ[ℚ] z₂)
          (comm (symAComulAux f₁ ⊗ₜ[ℚ] symAComulAux f₂)) := fun z₁ z₂ ↦ by
    induction z₁ using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ =>
      simp only [add_mul, map_add, LinearMap.add_apply, TensorProduct.add_tmul, h₁, h₂]
    | tmul _ _ => induction z₂ using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ =>
        simp only [mul_add, map_add, LinearMap.add_apply, TensorProduct.tmul_add, h₁, h₂]
      | tmul _ _ =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, tensorPairing_tmul, psymASymAPairing_mul_left,
          psymASymAPairing_mul_left]
        induction symAComulAux f₁ using TensorProduct.inductionOn with
        | add _ _ h₁ h₂ => simp only [map_add, add_mul, TensorProduct.add_tmul, h₁, h₂]
        | tmul _ _ => induction symAComulAux f₂ using TensorProduct.inductionOn with
          | add _ _ h₁ h₂ => simp only [map_add, mul_add, TensorProduct.tmul_add, h₁, h₂]
          | tmul _ _ =>
            simp only [comm, tensorPairing_tmul, TensorProduct.tensorTensorTensorComm_tmul]; ring
  rw [ht₁]
  induction symAComulAux f₁ using TensorProduct.inductionOn with
  | add _ _ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, add_mul, h₁, h₂]
  | tmul _ _ => induction symAComulAux f₂ using TensorProduct.inductionOn with
    | add _ _ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, mul_add, h₁, h₂]
    | tmul _ _ =>
      rw [TensorProduct.tensorTensorTensorComm_tmul, tensorPairing_tmul,
        ← psymASymAPairing_mul_right, ← psymASymAPairing_mul_right,
        Algebra.TensorProduct.tmul_mul_tmul, tensorPairing_tmul]
/-- Submultiset comultiplication on `SymA A` as a `ℚ`-algebra homomorphism. -/
noncomputable def symAComulAlgHom [Fintype A] : SymA A →ₐ[ℚ] SymA A ⊗[ℚ] SymA A :=
  AlgHom.ofLinearMap symAComulAux symAComulAux_one symAComulAux_mul
/-- Counit on `SymA A` as a `ℚ`-algebra homomorphism. -/
noncomputable def symACounitAlgHom : SymA A →ₐ[ℚ] ℚ :=
  AlgHom.ofLinearMap symACounitAux (by simp [symACounitAux]) fun f₁ f₂ ↦ by
    rw [← psymASymAPairing_one_left, ← psymASymAPairing_one_left, ← psymASymAPairing_one_left,
      psymASymAPairing_mul_right, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      tensorPairing_tmul]

private lemma submultiset_trans_sdiff {R Q P : PSentence A}
    (hRQ : R.Submultiset Q) (hQP : Q.Submultiset P) :
    (Q.sdiff R).Submultiset (P.sdiff R) ∧ (P.sdiff R).sdiff (Q.sdiff R) = P.sdiff Q := by
  obtain ⟨A₁, hA₁⟩ := Multiset.le_iff_exists_add.mp hRQ
  obtain ⟨A₂, hA₂⟩ := Multiset.le_iff_exists_add.mp hQP
  have hQd : ((Q.sdiff R).toSentence : Multiset (NonemptyWord A)) = A₁ := by
    rw [PSentence.coe_sdiff_toSentence, hA₁, add_tsub_cancel_left]
  have hPR : ((P.sdiff R).toSentence : Multiset (NonemptyWord A)) = A₁ + A₂ := by
    rw [PSentence.coe_sdiff_toSentence, hA₂, hA₁, add_assoc, add_tsub_cancel_left]
  refine ⟨by rw [PSentence.submultiset_iff, hQd, hPR]; exact le_self_add, PSentence.ext ?_⟩
  exact (Multiset.coe_eq_coe.mp (by
    rw [PSentence.coe_sdiff_toSentence, hPR, hQd, PSentence.coe_sdiff_toSentence, hA₂,
      add_tsub_cancel_left, add_tsub_cancel_left] :
    (((P.sdiff R).sdiff (Q.sdiff R)).toSentence : Multiset (NonemptyWord A)) =
      ((P.sdiff Q).toSentence : Multiset (NonemptyWord A)))).eq_of_pairwise'
    ((P.sdiff R).sdiff (Q.sdiff R)).sorted (P.sdiff Q).sorted
private lemma sdiff_mulSort_submultiset {Q S P : PSentence A}
    (hQ : Q.Submultiset P) (hS : S.Submultiset (P.sdiff Q)) :
    (Q.mulSort S).Submultiset P ∧ (Q.mulSort S).sdiff Q = S := by
  obtain ⟨A₁, hA₁⟩ := Multiset.le_iff_exists_add.mp hQ
  have hPQ : ((P.sdiff Q).toSentence : Multiset (NonemptyWord A)) = A₁ := by
    rw [PSentence.coe_sdiff_toSentence, hA₁, add_tsub_cancel_left]
  obtain ⟨A₂, hA₂⟩ := Multiset.le_iff_exists_add.mp (hPQ ▸ PSentence.submultiset_iff.mp hS)
  refine ⟨?_, sdiff_mulSort_eq_right⟩
  rw [PSentence.submultiset_iff, PSentence.mulSort_def, Sentence.coe_sort_toSentence,
    ← Multiset.coe_add, hA₁, hA₂, ← add_assoc]; exact le_self_add

/-- `ℚ`-bialgebra structure on `SymA A` (`main.tex` Theorem L2417). -/
noncomputable instance instBialgebraSymA [Fintype A] : Bialgebra ℚ (SymA A) :=
  .ofAlgHom symAComulAlgHom symACounitAlgHom
    (by
      classical apply AlgHom.toLinearMap_injective; refine symABasisM.ext fun P ↦ ?_
      have hcom : ∀ S : PSentence A, symAComulAlgHom (symAM S) =
          ∑ Q ∈ S.submultisetFinset, symAM Q ⊗ₜ[ℚ] symAM (S.sdiff Q) := symAComulAux_symAM
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, symABasisM_apply,
        AlgHom.coe_toLinearMap, AlgEquiv.coe_toAlgHom, hcom, map_sum,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, TensorProduct.sum_tmul,
        TensorProduct.tmul_sum, Algebra.TensorProduct.assoc_tmul]
      rw [← Finset.sum_sigma P.submultisetFinset (fun Q ↦ Q.submultisetFinset)
          (fun t ↦ symAM t.2 ⊗ₜ[ℚ] (symAM (t.1.sdiff t.2) ⊗ₜ[ℚ] symAM (P.sdiff t.1))),
        ← Finset.sum_sigma P.submultisetFinset (fun Q ↦ (P.sdiff Q).submultisetFinset)
          (fun t ↦ symAM t.1 ⊗ₜ[ℚ] (symAM t.2 ⊗ₜ[ℚ] symAM ((P.sdiff t.1).sdiff t.2)))]
      refine Finset.sum_bij (fun t _ ↦ ⟨t.2, t.1.sdiff t.2⟩)
        (fun t ht ↦ by simp only [Finset.mem_sigma, PSentence.mem_submultisetFinset_iff] at ht ⊢
                       exact ⟨ht.2.trans ht.1, (submultiset_trans_sdiff ht.2 ht.1).1⟩)
        (fun t₁ ht₁ t₂ ht₂ heq ↦ by
          simp only [Finset.mem_sigma, PSentence.mem_submultisetFinset_iff] at ht₁ ht₂
          have h2 : t₁.2 = t₂.2 := congrArg Sigma.fst heq
          have hd : t₁.1.sdiff t₁.2 = t₂.1.sdiff t₂.2 := by simpa [h2] using congrArg Sigma.snd heq
          exact Sigma.ext (by rw [← PSentence.mulSort_sdiff_of_submultiset ht₁.2,
            ← PSentence.mulSort_sdiff_of_submultiset ht₂.2, hd, h2]) (heq_of_eq h2))
        (fun s hs ↦ by
          simp only [Finset.mem_sigma, PSentence.mem_submultisetFinset_iff] at hs
          obtain ⟨hsub, hsdiff⟩ := sdiff_mulSort_submultiset hs.1 hs.2
          exact ⟨⟨s.1.mulSort s.2, s.1⟩, by simpa [PSentence.mem_submultisetFinset_iff] using
            ⟨hsub, submultiset_mulSort_left s.1 s.2⟩, Sigma.ext rfl (heq_of_eq hsdiff)⟩)
        (fun t ht ↦ by simp only [Finset.mem_sigma, PSentence.mem_submultisetFinset_iff] at ht
                       rw [(submultiset_trans_sdiff ht.2 ht.1).2]))
    (by
      apply AlgHom.toLinearMap_injective; refine symABasisM.ext fun P ↦ ?_
      rw [AlgHom.comp_toLinearMap, LinearMap.comp_apply, symABasisM_apply]
      change Algebra.TensorProduct.map symACounitAlgHom (AlgHom.id ℚ (SymA A))
          (symAComulAux (symAM P)) = (1 : ℚ) ⊗ₜ[ℚ] symAM P
      rw [symAComulAux_symAM, map_sum, Finset.sum_eq_single PSentence.empty
        (fun Q _ hne ↦ by simp [symACounitAlgHom, symACounitAux, hne]) (fun hnot ↦ absurd
          (PSentence.mem_submultisetFinset_iff.mpr (PSentence.empty_submultiset P)) hnot),
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, PSentence.sdiff_empty]
      exact congrArg (· ⊗ₜ[ℚ] symAM P) (symACoeffM_symAM_self _))
    (by
      apply AlgHom.toLinearMap_injective; refine symABasisM.ext fun P ↦ ?_
      rw [AlgHom.comp_toLinearMap, LinearMap.comp_apply, symABasisM_apply]
      change Algebra.TensorProduct.map (AlgHom.id ℚ (SymA A)) symACounitAlgHom
          (symAComulAux (symAM P)) = symAM P ⊗ₜ[ℚ] (1 : ℚ)
      rw [symAComulAux_symAM, map_sum, Finset.sum_eq_single P (fun Q hQ hne ↦ by
        have hsd : P.sdiff Q ≠ PSentence.empty := fun h0 ↦ hne <| by
          simpa [h0] using PSentence.mulSort_sdiff_of_submultiset
            (PSentence.mem_submultisetFinset_iff.mp hQ)
        simp [symACounitAlgHom, symACounitAux, hsd]) (fun hnot ↦ absurd
          (PSentence.mem_submultisetFinset_iff.mpr (PSentence.submultiset_refl P)) hnot),
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, PSentence.sdiff_self]
      exact congrArg (symAM P ⊗ₜ[ℚ] ·) (symACoeffM_symAM_self _))
/-- Coproduct formula on `m_P` (`main.tex` Thm L2417): `Δ(m_P) = ∑_{Q ⊑ P} m_Q ⊗ m_{P ∖∖ Q}`. -/
@[simp] theorem comul_symAM [Fintype A] (P : PSentence A) :
    Coalgebra.comul (R := ℚ) (symAM P) =
      ∑ Q ∈ P.submultisetFinset, symAM Q ⊗ₜ[ℚ] symAM (P.sdiff Q) := symAComulAux_symAM P
/-- Counit formula on `m_P` (`main.tex` Theorem L2417): `ε(m_P) = δ_{P, ∅}`. -/
@[simp] theorem counit_symAM [Fintype A] (P : PSentence A) :
    Coalgebra.counit (R := ℚ) (symAM P) = if P = PSentence.empty then 1 else 0 := by
  change symACoeffM PSentence.empty (symAM P) = _; rw [symACoeffM_symAM]
/-- `SymA A` is cocommutative, dual to `PSymA A` being commutative. -/
instance instIsCocommSymA [Fintype A] : Coalgebra.IsCocomm ℚ (SymA A) where
  comm_comp_comul := symABasisM.ext fun P ↦ by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, symABasisM_apply, comul_symAM, map_sum,
      TensorProduct.comm_tmul]
    refine Finset.sum_bij (fun Q _ ↦ P.sdiff Q)
      (fun Q _ ↦ PSentence.mem_submultisetFinset_iff.mpr (PSentence.sdiff_submultiset P Q))
      (fun Q₁ hQ₁ Q₂ hQ₂ hEq ↦ by
        rw [← PSentence.sdiff_sdiff_of_submultiset (PSentence.mem_submultisetFinset_iff.mp hQ₁),
          ← PSentence.sdiff_sdiff_of_submultiset (PSentence.mem_submultisetFinset_iff.mp hQ₂), hEq])
      (fun S hS ↦ ⟨P.sdiff S, PSentence.mem_submultisetFinset_iff.mpr
        (PSentence.sdiff_submultiset P S), PSentence.sdiff_sdiff_of_submultiset
          (PSentence.mem_submultisetFinset_iff.mp hS)⟩)
      fun Q hQ ↦ by
        rw [PSentence.sdiff_sdiff_of_submultiset (PSentence.mem_submultisetFinset_iff.mp hQ)]
instance instGradedMonoidSymAGrade : SetLike.GradedMonoid (symAGrade (A := A)) where
  one_mem := by rw [← symAM_empty]; exact symAM_mem_symAGrade PSentence.empty
  mul_mem {_ _ _ _} hf hg := symAGrade_mul_mem hf hg

noncomputable instance instGradedAlgebraSymAGrade [Fintype A] :
    GradedAlgebra (symAGrade (A := A)) :=
  { toGradedMonoid := instGradedMonoidSymAGrade
    toDecomposition := instDecompositionSymAGrade }

/-- `SymA A` is an `ℕ`-graded connected bialgebra with respect to p-sentence size. -/
instance instIsConnectedGradedSymA [Fintype A] :
    Bialgebra.IsConnectedGraded ℚ (symAGrade (A := A)) where
  grade_zero_le_range := by
    rintro f hf; have hf' := eq_sum_psentencesOfSize_symACoeffM_smul_symAM hf
    rw [psentencesOfSize_zero, Finset.sum_singleton, symAM_empty,
      ← Algebra.algebraMap_eq_smul_one] at hf'
    exact ⟨symACoeffM PSentence.empty f, hf'.symm⟩
  counit_eq_zero_of_mem_pos {n} hn {f} hf := by
    rw [eq_sum_psentencesOfSize_symACoeffM_smul_symAM hf, map_sum]
    refine Finset.sum_eq_zero fun P hP ↦ ?_
    have hne : P ≠ PSentence.empty := fun h0 ↦ by
      have hw := mem_psentencesOfSize_iff.mp hP
      rw [h0, PSentence.size_empty] at hw
      omega
    rw [map_smul, counit_symAM, ite_eq_right hne, smul_zero]
  comul_mem_antidiagonal {n f} hf := by
    rw [eq_sum_psentencesOfSize_symACoeffM_smul_symAM hf, map_sum]
    refine Submodule.sum_mem _ fun P hP ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rw [comul_symAM]
    refine Submodule.sum_mem _ fun Q hQ ↦ ?_
    have hsub := PSentence.mem_submultisetFinset_iff.mp hQ
    have hw : Q.size + (P.sdiff Q).size = n := by
      have := hsub.size_le; have := PSentence.size_sdiff_of_submultiset hsub
      have := mem_psentencesOfSize_iff.mp hP; omega
    have hij : (Q.size, (P.sdiff Q).size) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr hw
    exact IsConcreteLE.le_iff.mp (Finset.single_le_sum (f := fun ij : ℕ × ℕ ↦
        LinearMap.range (TensorProduct.map (symAGrade ij.1).subtype (symAGrade ij.2).subtype))
      (fun _ _ ↦ bot_le) hij)
      ⟨⟨symAM Q, symAM_mem_symAGrade Q⟩ ⊗ₜ[ℚ]
        ⟨symAM (P.sdiff Q), symAM_mem_symAGrade (P.sdiff Q)⟩, rfl⟩

/-- Graded `ℚ`-Hopf algebra structure on `SymA A` (`main.tex` Theorem L2417). -/
noncomputable instance instHopfAlgebraSymA [Fintype A] : HopfAlgebra ℚ (SymA A) :=
  Bialgebra.hopfAlgebraOfConnectedGraded symAGrade

/-- Injective Hopf subalgebra inclusion `ι : SymA A →ₐc[ℚ] QSymA A` (`main.tex` Thm L2417). -/
noncomputable def symAInclude [Fintype A] : SymA A →ₐc[ℚ] QSymA A :=
  BialgHom.ofAlgHom symAIncludeAlgHom
    (by
      apply AlgHom.toLinearMap_injective; refine symABasisM.ext fun P ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, symABasisM_apply,
        AlgHom.coe_toLinearMap, Bialgebra.counitAlgHom_apply]
      rw [← isBialgPairing_nsymAQSymAPairing.pairing_one_left]
      have hadj := (isAdjoint_psymAChi_symAIncludeAlgHom (A := A) 1 (symAM P)).symm
      change nsymAQSymAPairing 1 (symAIncludeAlgHom (symAM P)) =
        psymASymAPairing (psymAChi 1) (symAM P) at hadj
      rw [hadj, map_one, psymASymAPairing_one_left]; rfl)
    (by
      apply AlgHom.toLinearMap_injective; refine symABasisM.ext fun P ↦ ?_
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, symABasisM_apply,
        AlgHom.coe_toLinearMap, Bialgebra.comulAlgHom_apply]
      symm; refine ext_tensorPairing_nsymAQSymA_right fun I J ↦ ?_
      rw [← isBialgPairing_nsymAQSymAPairing.pairing_mul_left]
      have hadj := (isAdjoint_psymAChi_symAIncludeAlgHom (A := A)
        (nsymAH I * nsymAH J) (symAM P)).symm
      change nsymAQSymAPairing (nsymAH I * nsymAH J) (symAIncludeAlgHom (symAM P)) =
        psymASymAPairing (psymAChi (nsymAH I * nsymAH J)) (symAM P) at hadj
      rw [hadj, map_mul, psymASymAPairing_mul_left]
      have hcom : Coalgebra.comul (R := ℚ) (symAM P) = symAComulAux (symAM P) := rfl
      rw [← hcom]
      induction Coalgebra.comul (R := ℚ) (symAM P) using TensorProduct.inductionOn with
      | add _ _ h₁ h₂ => simp only [map_add, h₁, h₂]
      | tmul u v =>
        rw [Algebra.TensorProduct.map_tmul, tensorPairing_tmul, tensorPairing_tmul]
        exact congrArg₂ (· * ·) (isAdjoint_psymAChi_symAIncludeAlgHom (nsymAH I) u)
          (isAdjoint_psymAChi_symAIncludeAlgHom (nsymAH J) v))
@[simp] theorem coe_symAInclude_toAlgHom [Fintype A] :
    (symAInclude (A := A) : SymA A →ₐ[ℚ] QSymA A) = symAIncludeAlgHom := rfl
@[simp] theorem symAInclude_symAM [Fintype A] (P : PSentence A) :
    symAInclude (symAM P) = ∑ I ∈ sentencesOfPSentence P, qsymAM I := symAIncludeAlgHom_symAM P
theorem symAInclude_injective [Fintype A] : Function.Injective (symAInclude (A := A)) :=
  symAIncludeAlgHom_injective
/-- Antipode compatibility `ι(S(f)) = S^*(ι(f))` (`main.tex` Theorem L2417). -/
theorem symAInclude_antipode [Fintype A] (f : SymA A) :
    symAInclude (HopfAlgebra.antipode ℚ f) = HopfAlgebra.antipode ℚ (symAInclude f) :=
  BialgHomClass.map_antipode symAInclude f
/-- Subalgebra of colored symmetric series inside `QSymA A` (`main.tex` L2380 & Thm L2417). -/
def symASubalgebraInQSymA : Subalgebra ℚ (QSymA A) where
  carrier := {f | IsSymmSeries f.val}
  one_mem' := IsSymmSeries.one; mul_mem' hf hg := hf.mul hg
  zero_mem' := IsSymmSeries.zero; add_mem' hf hg := hf.add hg
  algebraMap_mem' := IsSymmSeries.algebraMap_mem
theorem isHopfSubbialgebra_rangeBialg_symAInclude [Fintype A] :
    (symAInclude (A := A)).rangeBialg.IsHopfSubbialgebra :=
  BialgHom.isHopfSubbialgebra_rangeBialg (symAInclude (A := A))
/-- The range of `symAInclude` is a Hopf subalgebra of `QSymA A` (`main.tex` Thm L2417). -/
theorem isHopfSubalgebra_range_symAInclude [Fintype A] :
    (symAInclude (A := A)).toAlgHom.range.IsHopfSubalgebra :=
  BialgHom.toSubalgebra_rangeBialg (symAInclude (A := A)) ▸
    (TauCeti.Subbialgebra.isHopfSubbialgebra_iff_isHopfSubalgebra _).mp
      isHopfSubbialgebra_rangeBialg_symAInclude
theorem symAInclude_toAlgHom_range_eq [Fintype A] :
    (symAInclude (A := A)).toAlgHom.range = symASubalgebraInQSymA := by
  ext f; refine ⟨?_, fun hf ↦ ⟨⟨f.val, hf⟩, QSymA.ext rfl⟩⟩
  rintro ⟨g, rfl⟩; exact g.isSymm
/-- `symASubalgebraInQSymA` is a Hopf subalgebra of `QSymA A` (`main.tex` Theorem L2417). -/
theorem isHopfSubalgebra_symASubalgebraInQSymA [Fintype A] :
    (symASubalgebraInQSymA (A := A)).IsHopfSubalgebra :=
  (symAInclude_toAlgHom_range_eq (A := A)) ▸ isHopfSubalgebra_range_symAInclude
/-- `[M_K](S^*(ι(f))) = [M_L](S^*(ι(f)))` whenever `sort(K) = sort(L)` (`main.tex` L2443). -/
theorem qsymACoeffM_antipode_symAInclude_eq [Fintype A] {K L : Sentence A} (hKL : K.sort = L.sort)
    (f : SymA A) : qsymACoeffM K (HopfAlgebra.antipode ℚ (symAInclude f)) =
      qsymACoeffM L (HopfAlgebra.antipode ℚ (symAInclude f)) := by
  rw [← symAInclude_antipode]
  change qsymACoeffM K (symAIncludeAlgHom (HopfAlgebra.antipode ℚ f)) =
    qsymACoeffM L (symAIncludeAlgHom (HopfAlgebra.antipode ℚ f))
  rw [qsymACoeffM_symAIncludeAlgHom, qsymACoeffM_symAIncludeAlgHom, hKL]
/-- `PSymA A` and `SymA A` are dually paired `ℚ`-bialgebras (`main.tex` Theorem L2476). -/
theorem isBialgPairing_psymASymAPairing [Fintype A] : IsBialgPairing (psymASymAPairing (A := A)) :=
  { pairing_mul_left := psymASymAPairing_mul_left, pairing_one_left := psymASymAPairing_one_left,
    pairing_mul_right := psymASymAPairing_mul_right,
    pairing_one_right := psymASymAPairing_one_right }
/-- `PSymA A` and `SymA A` are dual Hopf algebras under `⟨h_P, m_S⟩ = δ_{P, S}`
(`main.tex` Theorem L2476). -/
theorem isHopfPairing_psymASymAPairing [Fintype A] : IsHopfPairing (psymASymAPairing (A := A)) :=
  isBialgPairing_psymASymAPairing.toIsHopfPairing
/-- `χ : NSymA A →ₐc[ℚ] PSymA A` is adjoint to `ι : SymA A →ₐc[ℚ] QSymA A` (`main.tex` L2489). -/
theorem isAdjoint_psymAChi_symAInclude [Fintype A] :
    IsAdjoint nsymAQSymAPairing psymASymAPairing
      (psymAChi (A := A)).toLinearMap (symAInclude (A := A)).toLinearMap :=
  isAdjoint_psymAChi_symAIncludeAlgHom
end DualityProductAndHopf

/-! ### Part 3: Uncoloring Morphism, Unary Isomorphism, and 7-Algebra Diagram -/

section Uncoloring
variable {A : Type*}
/-- Power-series uncoloring `SymA A →ₐ[ℚ] SymA Unit` via `PCSeries.uncolorPCSeries` (L2459). -/
def symAUncolorSeriesAlgHom [Fintype A] : SymA A →ₐ[ℚ] SymA Unit where
  toFun f := ⟨PCSeries.uncolorPCSeries f.val,
    fun σ ↦ by rw [← PCSeries.uncolorPCSeries_renameSeries, f.isSymm σ]⟩
  map_one' := SymA.ext (map_one _); map_mul' f g := SymA.ext (map_mul _ f.val g.val)
  map_zero' := SymA.ext (map_zero _); map_add' f g := SymA.ext (map_add _ f.val g.val)
  commutes' q := SymA.ext (PCSeries.uncolorPCSeries.commutes q)
@[simp] theorem val_symAUncolorSeriesAlgHom [Fintype A] (f : SymA A) :
    (symAUncolorSeriesAlgHom f).val = PCSeries.uncolorPCSeries f.val := rfl
/-- Inclusion of `SymA Unit` into `QSymA Unit` commutes with power-series uncoloring. -/
theorem symAIncludeAlgHom_comp_symAUncolorSeriesAlgHom [LinearOrder A] [Fintype A] :
    (symAIncludeAlgHom (A := Unit)).comp (symAUncolorSeriesAlgHom (A := A)) =
      (qsymAUncolorSeriesAlgHom (A := A)).comp symAIncludeAlgHom := by ext f; rfl
/-- Canonical `ℚ`-linear equivalence `SymA Unit ≃ₗ[ℚ] Sym`. -/
noncomputable def symAUnitLinearEquiv : SymA Unit ≃ₗ[ℚ] Sym :=
  symABasisM.equiv symBasisM psentenceSigmaPartitionEquiv
@[simp] theorem symAUnitLinearEquiv_symAM (P : PSentence Unit) :
    symAUnitLinearEquiv (symAM P) = symM ⟨P.size, P.wlPartition⟩ := by
  rw [← symABasisM_apply P, symAUnitLinearEquiv, Module.Basis.equiv_apply, symBasisM_apply,
    psentenceSigmaPartitionEquiv_apply]
@[simp] theorem symAUnitLinearEquiv_symm_symM (lam : Σ n : ℕ, n.Partition) :
    symAUnitLinearEquiv.symm (symM lam) = symAM (sentenceOfPartition Unit lam.2).sort := by
  rw [← symBasisM_apply lam, symAUnitLinearEquiv, Module.Basis.equiv_symm,
    Module.Basis.equiv_apply, symABasisM_apply, psentenceSigmaPartitionEquiv_symm_apply]
private lemma map_size_compEquivSentenceUnit : ∀ α : List ℕ+,
    (compEquivSentenceUnit α).map NonemptyWord.size = α.map PNat.val
  | [] => rfl | a :: α => by simp [map_size_compEquivSentenceUnit α]
private lemma compEquivSentenceUnit_compPNatOfSentence : ∀ I : Sentence Unit,
    compEquivSentenceUnit (compPNatOfSentence I) = I
  | [] => rfl | w :: I => by
    rw [compPNatOfSentence_cons, compEquivSentenceUnit_cons,
      compEquivSentenceUnit_compPNatOfSentence I]
    exact congrArg (· :: I) (NonemptyWord.size_injective (by simp))
private lemma compEquivSentenceUnit_symm_eq (I : Sentence Unit) :
    compEquivSentenceUnit.symm I = compPNatOfSentence I :=
  compEquivSentenceUnit.symm_apply_eq.mpr (compEquivSentenceUnit_compPNatOfSentence I).symm
private lemma sigma_partition_eq {A : Type*} [LinearOrder A] {α : List ℕ+} {P : PSentence A}
    (hwt : NSym.compWeight α = P.size)
    (hparts : (partitionOfComp α).2.parts = P.wlPartition.parts) :
    partitionOfComp α = ⟨P.size, P.wlPartition⟩ :=
  (show ∀ {a b : ℕ} {p : a.Partition} {q : b.Partition},
      a = b → p.parts = q.parts → (⟨a, p⟩ : Σ n : ℕ, n.Partition) = ⟨b, q⟩ from by
    rintro a _ p q rfl hpq; exact Sigma.ext rfl (heq_of_eq (Nat.Partition.ext hpq))) hwt hparts
private lemma symInclude_comp_symAUnitLinearEquiv_aux :
    (symInclude : Sym →ₐc[ℚ] ClassicalQSym).toLinearMap.comp symAUnitLinearEquiv.toLinearMap =
      qsymAUnitAlgEquiv.toLinearMap.comp (symAInclude (A := Unit)).toLinearMap := by
  refine symABasisM.ext fun P ↦ ?_
  change symInclude (symAUnitLinearEquiv (symABasisM P)) =
    qsymAUnitAlgEquiv (symAInclude (symABasisM P))
  rw [symABasisM_apply, symAUnitLinearEquiv_symAM, symInclude_symM, symAInclude_symAM, map_sum]
  refine Finset.sum_bij (fun α _ ↦ compEquivSentenceUnit α)
    (fun α hα ↦ by
      rw [mem_sentencesOfPSentence_iff, ← P.sort_toSentence, Sentence.sort_eq_sort_iff]
      apply Multiset.map_injective (NonemptyWord.size_injective (A := Unit))
      simpa [map_size_compEquivSentenceUnit, partitionOfComp_parts] using
        congrArg (fun x : Σ n : ℕ, n.Partition ↦ x.2.parts) (mem_compsOfPartition_iff.mp hα))
    (fun _ _ _ _ h ↦ compEquivSentenceUnit.injective h)
    (fun I hI ↦ by
      refine ⟨compEquivSentenceUnit.symm I, mem_compsOfPartition_iff.mpr ?_,
        Equiv.apply_symm_apply _ _⟩
      have hsort := mem_sentencesOfPSentence_iff.mp hI
      have hm := congrArg (fun S : PSentence Unit ↦
        (S.toSentence : Multiset (NonemptyWord Unit)).map NonemptyWord.size) hsort
      rw [Sentence.coe_sort_toSentence, Multiset.map_coe, Multiset.map_coe,
        ← P.wlPartition_parts] at hm
      exact sigma_partition_eq
        (by rw [← compEquivSentenceUnit_size, Equiv.apply_symm_apply, ← PSentence.size_sort, hsort])
        (by rwa [partitionOfComp_parts, ← map_size_compEquivSentenceUnit, Equiv.apply_symm_apply]))
    (fun α _ ↦ by
      change qsymM α = qsymAUnitLinearEquiv (qsymAM (compEquivSentenceUnit α))
      rw [qsymAUnitLinearEquiv_qsymAM, Equiv.symm_apply_apply])
/-- `symAUnitLinearEquiv` is an algebra equivalence `SymA Unit ≃ₐ[ℚ] Sym`. -/
noncomputable def symAUnitAlgEquiv : SymA Unit ≃ₐ[ℚ] Sym :=
  AlgEquiv.ofLinearEquiv symAUnitLinearEquiv
    (by rw [← symAM_empty, symAUnitLinearEquiv_symAM]; exact symM_zero _) fun f g ↦ by
      apply symInclude_injective
      have hc := fun x ↦ DFunLike.congr_fun symInclude_comp_symAUnitLinearEquiv_aux x
      change ∀ x, symInclude (symAUnitLinearEquiv x) = qsymAUnitAlgEquiv (symAInclude x) at hc
      rw [map_mul symInclude, hc (f * g), map_mul symAInclude, map_mul qsymAUnitAlgEquiv, hc f,
        hc g]
@[simp] theorem coe_symAUnitAlgEquiv :
    (symAUnitAlgEquiv : SymA Unit →ₗ[ℚ] Sym) = symAUnitLinearEquiv.toLinearMap := rfl
@[simp] theorem symAUnitAlgEquiv_symAM (P : PSentence Unit) :
    symAUnitAlgEquiv (symAM P) = symM ⟨P.size, P.wlPartition⟩ := symAUnitLinearEquiv_symAM P
private lemma qsymAUnitAlgEquiv_apply_eq_qsymAUncolor (f : QSymA Unit) :
    qsymAUnitAlgEquiv f = qsymAUncolor f :=
  LinearMap.congr_fun (qsymABasisM.ext fun I ↦ by
    change qsymAUnitLinearEquiv (qsymABasisM I) = qsymAUncolor (qsymABasisM I)
    rw [qsymABasisM_apply, qsymAUnitLinearEquiv_qsymAM, qsymAUncolor_qsymAM,
      compEquivSentenceUnit_symm_eq] :
    (qsymAUnitAlgEquiv : QSymA Unit →ₐ[ℚ] ClassicalQSym).toLinearMap =
      (qsymAUncolor (A := Unit) : QSymA Unit →ₐc[ℚ] ClassicalQSym).toLinearMap) f
private lemma tensorMap_symInclude_injective :
    Function.Injective (TensorProduct.map (symInclude : Sym →ₐc[ℚ] ClassicalQSym).toLinearMap
      (symInclude : Sym →ₐc[ℚ] ClassicalQSym).toLinearMap) := by
  classical let g : List ℕ+ → Sym := fun α ↦
    if α = compOfPartition (partitionOfComp α) then symM (partitionOfComp α) else 0
  let r : ClassicalQSym →ₗ[ℚ] Sym := qsymBasisM.constr ℚ g
  have hr : ∀ α : List ℕ+, r (qsymM α) = g α := fun α ↦ by
    rw [← qsymBasisM_apply α]; exact qsymBasisM.constr_basis (S := ℚ) g α
  have hcomp : r.comp (symInclude : Sym →ₐc[ℚ] ClassicalQSym).toLinearMap = LinearMap.id :=
    symBasisM.ext fun lam ↦ by
      change r (symInclude (symBasisM lam)) = symBasisM lam
      rw [symBasisM_apply, symInclude_symM, map_sum, Finset.sum_eq_single (compOfPartition lam)
        (fun α hα hne ↦ by simp [hr, g, mem_compsOfPartition_iff.mp hα, hne])
        (fun hnot ↦ absurd (compOfPartition_mem_compsOfPartition lam) hnot)]
      simp [hr, g, partitionOfComp_compOfPartition]
  exact Function.LeftInverse.injective (g := TensorProduct.map r r) fun T ↦ by
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp, TensorProduct.map_id,
      LinearMap.id_apply]
lemma bialgHom_counit_comul_of_symInclude {B : Type*} [Ring B] [Bialgebra ℚ B]
    (φ : B →ₐ[ℚ] Sym) (ψ : B →ₐc[ℚ] ClassicalQSym) (hcomm : ∀ b : B, symInclude (φ b) = ψ b) :
    ((Bialgebra.counitAlgHom ℚ Sym).comp φ = Bialgebra.counitAlgHom ℚ B) ∧
      ((Algebra.TensorProduct.map φ φ).comp (Bialgebra.comulAlgHom ℚ B) =
        (Bialgebra.comulAlgHom ℚ Sym).comp φ) := by
  refine ⟨by ext b; rw [AlgHom.comp_apply, Bialgebra.counitAlgHom_apply,
    Bialgebra.counitAlgHom_apply, ← CoalgHomClass.counit_comp_apply
      (symInclude : Sym →ₐc[ℚ] ClassicalQSym), hcomm b, CoalgHomClass.counit_comp_apply ψ], ?_⟩
  ext b; apply tensorMap_symInclude_injective
  have hlin : (symInclude : Sym →ₐc[ℚ] ClassicalQSym).toLinearMap.comp φ.toLinearMap =
      ψ.toLinearMap := LinearMap.ext hcomm
  change (TensorProduct.map symInclude.toLinearMap symInclude.toLinearMap)
      ((TensorProduct.map φ.toLinearMap φ.toLinearMap) (Coalgebra.comul (R := ℚ) b)) =
    (TensorProduct.map symInclude.toLinearMap symInclude.toLinearMap)
      (Coalgebra.comul (R := ℚ) (φ b))
  rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hlin]
  have hψ := CoalgHomClass.map_comp_comul_apply ψ b
  have hi := CoalgHomClass.map_comp_comul_apply (symInclude : Sym →ₐc[ℚ] ClassicalQSym) (φ b)
  exact (hψ.symm ▸ hi.symm ▸ congrArg (Coalgebra.comul (R := ℚ)) (hcomm b)).symm
/-- `symAUnitAlgEquiv` as a bialgebra and Hopf isomorphism `SymA Unit ≃ₐc[ℚ] Sym`. -/
noncomputable def symAUnitBialgEquiv : SymA Unit ≃ₐc[ℚ] Sym :=
  let h := bialgHom_counit_comul_of_symInclude symAUnitAlgEquiv.toAlgHom
    ((qsymAUncolor (A := Unit)).comp symAInclude) fun f ↦ by
      have hc := DFunLike.congr_fun symInclude_comp_symAUnitLinearEquiv_aux f
      change symInclude (symAUnitLinearEquiv f) = qsymAUnitAlgEquiv (symAInclude f) at hc
      change symInclude (symAUnitLinearEquiv f) = qsymAUncolor (symAInclude f)
      rw [hc, qsymAUnitAlgEquiv_apply_eq_qsymAUncolor]
  BialgEquiv.ofAlgEquiv symAUnitAlgEquiv h.1 h.2
@[simp] theorem coe_symAUnitBialgEquiv_toAlgHom :
    (symAUnitBialgEquiv : SymA Unit →ₐ[ℚ] Sym) = symAUnitAlgEquiv.toAlgHom := rfl
@[simp] theorem symAUnitBialgEquiv_symAM (P : PSentence Unit) :
    symAUnitBialgEquiv (symAM P) = symM ⟨P.size, P.wlPartition⟩ := symAUnitLinearEquiv_symAM P

section UncolorHopfAndUnary
variable [LinearOrder A]
/-- Variable-uncoloring `ℚ`-algebra homomorphism `υ : SymA A →ₐ[ℚ] Sym` (`x_{a,i} ↦ x_i`, L2459). -/
noncomputable def symAUncolorAlgHom [Fintype A] : SymA A →ₐ[ℚ] Sym :=
  symAUnitAlgEquiv.toAlgHom.comp symAUncolorSeriesAlgHom
/-- Algebra commutativity `i ∘ υ = υ ∘ i` in Figure `fig:alg_diag` (`main.tex` Prop L2583). -/
theorem symInclude_comp_symAUncolorAlgHom [Fintype A] :
    (symInclude : Sym →ₐc[ℚ] ClassicalQSym).toAlgHom.comp (symAUncolorAlgHom (A := A)) =
      (qsymAUncolor (A := A)).toAlgHom.comp symAInclude.toAlgHom := by
  ext1 f
  have h := DFunLike.congr_fun symInclude_comp_symAUnitLinearEquiv_aux (symAUncolorSeriesAlgHom f)
  change symInclude (symAUnitLinearEquiv (symAUncolorSeriesAlgHom f)) =
    qsymAUnitAlgEquiv (symAInclude (symAUncolorSeriesAlgHom f)) at h
  change symInclude (symAUnitLinearEquiv (symAUncolorSeriesAlgHom f)) = qsymAUncolor (symAInclude f)
  rw [h, qsymAUnitAlgEquiv_apply_eq_qsymAUncolor]
  apply qsymAUnitAlgEquiv.symm.injective; apply QSymA.ext
  rw [val_qsymAUnitAlgEquiv_symm_qsymAUncolor, val_qsymAUnitAlgEquiv_symm_qsymAUncolor]
  change PCSeries.uncolorPCSeries (symAUncolorSeriesAlgHom f).val = PCSeries.uncolorPCSeries f.val
  rw [val_symAUncolorSeriesAlgHom]
  have hun : ∀ n : PCMonomial Unit, PCMonomial.uncolorUnit n = n := fun n ↦ PCMonomial.ext_wordAt
    fun i ↦ List.ext_getElem (List.length_map _) fun _ _ _ ↦ rfl
  ext m; rw [PCSeries.uncolorPCSeries_apply_coeff, Finset.sum_eq_single m
    (fun m' hm' hne ↦ absurd ((hun m').symm.trans (PCMonomial.mem_uncolorFibers_iff.mp hm')) hne)
    (fun hnot ↦ absurd (PCMonomial.mem_uncolorFibers_iff.mpr (hun m)) hnot)]
/-- Variable-uncoloring Hopf morphism `υ : SymA A →ₐc[ℚ] Sym` (`x_{a,i} ↦ x_i`, L2459 & L2583). -/
noncomputable def symAUncolor [Fintype A] : SymA A →ₐc[ℚ] Sym :=
  let h := bialgHom_counit_comul_of_symInclude (symAUncolorAlgHom (A := A))
    ((qsymAUncolor (A := A)).comp symAInclude)
    (fun f ↦ DFunLike.congr_fun (symInclude_comp_symAUncolorAlgHom (A := A)) f)
  BialgHom.ofAlgHom symAUncolorAlgHom h.1 h.2
@[simp] theorem coe_symAUncolor_toAlgHom [Fintype A] :
    (symAUncolor (A := A) : SymA A →ₐ[ℚ] Sym) = symAUncolorAlgHom := rfl
/-- Right Hopf-morphism square `i ∘ υ = υ ∘ i` in Figure `fig:alg_diag` (`main.tex` Prop L2583). -/
theorem symInclude_comp_symAUncolor [Fintype A] :
    (symInclude : Sym →ₐc[ℚ] ClassicalQSym).comp (symAUncolor (A := A)) =
      (qsymAUncolor (A := A)).comp symAInclude :=
  BialgHom.ext fun f ↦ DFunLike.congr_fun (symInclude_comp_symAUncolorAlgHom (A := A)) f
/-- Both Hopf squares of `fig:alg_diag` commute (`main.tex` Prop L2583):
`υ ∘ χ = χ ∘ υ` (left) and `i ∘ υ = υ ∘ i` (right). -/
theorem fig_alg_diag_commutes [Fintype A] :
    (psymAUncolor (A := A)).comp psymAChi = nsymChi.comp (nsymAUncolor (A := A)) ∧
      (symInclude : Sym →ₐc[ℚ] ClassicalQSym).comp (symAUncolor (A := A)) =
        (qsymAUncolor (A := A)).comp symAInclude :=
  ⟨psymAUncolor_comp_psymAChi, symInclude_comp_symAUncolor⟩
theorem symAUncolor_antipode [Fintype A] (f : SymA A) :
    symAUncolor (HopfAlgebra.antipode ℚ f) = HopfAlgebra.antipode ℚ (symAUncolor f) :=
  BialgHomClass.map_antipode symAUncolor f
/-- Multiplicity fiber count of `υ(m_P)`: sentences `I` with `sort(I) = P` and
`compPNatOfSentence I = compOfPartition ⟨P.size, P.wlPartition⟩`. -/
def symUncolorFiberCount (P : PSentence A) : ℕ :=
  ((sentencesOfPSentence P).filter fun I ↦
    compPNatOfSentence I = compOfPartition ⟨P.size, P.wlPartition⟩).card
private lemma partitionOfComp_compPNatOfSentence_of_sort {I : Sentence A} {P : PSentence A}
    (h : I.sort = P) : partitionOfComp (compPNatOfSentence I) = ⟨P.size, P.wlPartition⟩ := by
  have hm := congrArg (fun S : PSentence A ↦
    (S.toSentence : Multiset (NonemptyWord A)).map NonemptyWord.size) h
  rw [Sentence.coe_sort_toSentence, Multiset.map_coe] at hm
  exact sigma_partition_eq (by rw [compWeight_compPNatOfSentence, ← PSentence.size_sort, h])
    (by rwa [partitionOfComp_parts, compPNatOfSentence_def, List.map_map,
      PSentence.wlPartition_parts])
private lemma symBasisM_repr_symAUncolor_symAM [Fintype A] (P : PSentence A) (α : List ℕ+) :
    symBasisM.repr (symAUncolor (symAM P)) (partitionOfComp α) =
      (((sentencesOfPSentence P).filter fun I ↦ compPNatOfSentence I = α).card : ℚ) := by
  classical let y := symAUncolor (symAM P)
  have hy_inc : symInclude y = ∑ I ∈ sentencesOfPSentence P, qsymM (compPNatOfSentence I) := by
    have h := congrArg (fun φ : SymA A →ₐc[ℚ] ClassicalQSym ↦ φ (symAM P))
      (symInclude_comp_symAUncolor (A := A))
    change symInclude y = qsymAUncolor (symAInclude (symAM P)) at h
    rw [h, symAInclude_symAM, map_sum]; exact Finset.sum_congr rfl fun I _ ↦ qsymAUncolor_qsymAM I
  have hy_rep : y = ∑ μ ∈ (symBasisM.repr y).support, symBasisM.repr y μ • symM μ := by
    conv_lhs => rw [← symBasisM.linearCombination_repr y]
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun μ _ ↦ by rw [symBasisM_apply]
  have hq := congrArg (qsymCoeffM α) hy_inc; conv_lhs at hq => rw [hy_rep, map_sum]
  simp only [map_sum, map_smul, symInclude_symM, qsymCoeffM_qsymM, smul_eq_mul] at hq
  have hlhs : (∑ μ ∈ (symBasisM.repr y).support,
        symBasisM.repr y μ * ∑ β ∈ compsOfPartition μ, if β = α then (1 : ℚ) else 0) =
      symBasisM.repr y (partitionOfComp α) := by
    by_cases hmem : partitionOfComp α ∈ (symBasisM.repr y).support
    · rw [Finset.sum_eq_single (partitionOfComp α) (fun μ _ hne ↦ by
          rw [Finset.sum_eq_zero fun β hβ ↦ ite_eq_right fun hEq : β = α ↦
            hne ((mem_compsOfPartition_iff.mp hβ).symm.trans (hEq ▸ rfl)), mul_zero])
          (fun hnot ↦ absurd hmem hnot), Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right hne)
          (fun hnot ↦ absurd (mem_compsOfPartition_iff.mpr rfl) hnot), ite_eq_left rfl, mul_one]
    · rw [Finsupp.notMem_support_iff.mp hmem]
      exact Finset.sum_eq_zero fun μ hμ ↦ by rw [Finset.sum_eq_zero fun β hβ ↦ ite_eq_right
        fun hEq : β = α ↦ hmem (hEq ▸ (mem_compsOfPartition_iff.mp hβ) ▸ hμ), mul_zero]
  rw [← hlhs, hq, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
/-- Monomial expansion of `symAUncolor (m_P)` for finite `A`:
`υ(m_P) = symUncolorFiberCount P • m_{wℓ(P)}` (`main.tex` L2459, corrected). -/
theorem symAUncolor_symAM [Fintype A] (P : PSentence A) :
    symAUncolor (symAM P) = (symUncolorFiberCount P : ℚ) • symM ⟨P.size, P.wlPartition⟩ := by
  classical refine symBasisM.ext_elem fun μ ↦ ?_
  rw [map_smul, Finsupp.smul_apply, ← symBasisM_apply, Module.Basis.repr_self, Finsupp.single_apply,
    smul_eq_mul]
  have hrepr := symBasisM_repr_symAUncolor_symAM P (compOfPartition μ)
  rw [partitionOfComp_compOfPartition] at hrepr; rw [hrepr]
  by_cases hμ : (⟨P.size, P.wlPartition⟩ : Σ n : ℕ, n.Partition) = μ
  · subst hμ; rw [ite_eq_left rfl, mul_one]; rfl
  · rw [ite_eq_right hμ, mul_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro I hI hcomp
    have hpart := partitionOfComp_compPNatOfSentence_of_sort (mem_sentencesOfPSentence_iff.mp hI)
    rw [hcomp, partitionOfComp_compOfPartition] at hpart; exact hμ hpart.symm
theorem symUncolorFiberCount_of_unique [Unique A] (P : PSentence A) :
    symUncolorFiberCount P = 1 := by
  classical let I₀ : Sentence A := sentenceOfCompPNat (compOfPartition ⟨P.size, P.wlPartition⟩)
  have hI₀_sort : I₀.sort = P := by
    rw [← P.sort_toSentence, Sentence.sort_eq_sort_iff]
    apply Multiset.map_injective (NonemptyWord.size_injective (A := A))
    have hp := congrArg (fun x : Σ n : ℕ, n.Partition ↦ x.2.parts)
      ((congrArg partitionOfComp (compPNatOfSentence_sentenceOfCompPNat _ :
        compPNatOfSentence I₀ = compOfPartition ⟨P.size, P.wlPartition⟩)).trans
        (partitionOfComp_compOfPartition _))
    rwa [partitionOfComp_parts, compPNatOfSentence_def, List.map_map,
      PSentence.wlPartition_parts, ← Multiset.map_coe] at hp
  have hset : ((sentencesOfPSentence P).filter fun I ↦
      compPNatOfSentence I = compOfPartition ⟨P.size, P.wlPartition⟩) = {I₀} := by
    ext I; simp only [Finset.mem_filter, mem_sentencesOfPSentence_iff, Finset.mem_singleton]
    exact ⟨fun ⟨_, hc⟩ ↦ by rw [← sentenceOfCompPNat_compPNatOfSentence I, hc],
      fun h ↦ h ▸ ⟨hI₀_sort, compPNatOfSentence_sentenceOfCompPNat _⟩⟩
  rw [symUncolorFiberCount, hset, Finset.card_singleton]
/-- When `A` has a unique color, `symAUncolor (m_P) = m_{wℓ(P)}` (`main.tex` Def L2459). -/
@[simp] theorem symAUncolor_symAM_of_unique [Fintype A] [Unique A] (P : PSentence A) :
    symAUncolor (symAM P) = symM ⟨P.size, P.wlPartition⟩ := by
  rw [symAUncolor_symAM, symUncolorFiberCount_of_unique, Nat.cast_one, one_smul]
/-- When `A` has a unique color, `symAUncolor : SymA A →ₐc[ℚ] Sym` is bijective (Prop L2464). -/
theorem symAUncolor_bijective [Fintype A] [Unique A] : Function.Bijective (symAUncolor (A := A)) :=
  let h : (symAUncolor (A := A) : SymA A →ₗ[ℚ] Sym) =
      (symABasisM.equiv symBasisM (psentenceSigmaPartitionEquiv (A := A))).toLinearMap :=
    symABasisM.ext fun P ↦ by
      change symAUncolor (symABasisM P) =
        (symABasisM.equiv symBasisM (psentenceSigmaPartitionEquiv (A := A))) (symABasisM P)
      rw [Module.Basis.equiv_apply, symABasisM_apply, symBasisM_apply,
        psentenceSigmaPartitionEquiv_apply, symAUncolor_symAM_of_unique]
  show Function.Bijective (symAUncolor (A := A) : SymA A →ₗ[ℚ] Sym) from
    h ▸ (symABasisM.equiv symBasisM (psentenceSigmaPartitionEquiv (A := A))).bijective
/-- Bialgebra and Hopf isomorphism `υ : SymA A ≃ₐc[ℚ] Sym` when `[Unique A]` (Prop L2464). -/
noncomputable def symAUncolorEquiv [Fintype A] [Unique A] : SymA A ≃ₐc[ℚ] Sym :=
  BialgEquiv.ofBijective (symAUncolor (A := A)) symAUncolor_bijective
@[simp] theorem coe_symAUncolorEquiv [Fintype A] [Unique A] :
    ⇑(symAUncolorEquiv (A := A)) = symAUncolor := rfl
@[simp] theorem symAUncolorEquiv_apply [Fintype A] [Unique A] (f : SymA A) :
    symAUncolorEquiv f = symAUncolor f := rfl
@[simp] theorem symAUncolorEquiv_symm_symM [Fintype A] [Unique A] (lam : Σ n : ℕ, n.Partition) :
    (symAUncolorEquiv (A := A)).symm (symM lam) = symAM (sentenceOfPartition A lam.2).sort := by
  refine (symAUncolorEquiv (A := A)).symm_apply_eq.mpr ?_
  change symM lam = symAUncolor (symAM (sentenceOfPartition A lam.2).sort)
  rw [symAUncolor_symAM_of_unique, ← psentenceSigmaPartitionEquiv_apply,
    ← psentenceSigmaPartitionEquiv_symm_apply, Equiv.apply_symm_apply]
theorem symAUncolorEquiv_antipode [Fintype A] [Unique A] (f : SymA A) :
    symAUncolorEquiv (HopfAlgebra.antipode ℚ f) = HopfAlgebra.antipode ℚ (symAUncolorEquiv f) :=
  BialgHomClass.map_antipode (symAUncolorEquiv (A := A)) f
/-- Bijectivity of `symAUncolor : SymA A →ₐc[ℚ] Sym` when `Fintype.card A = 1` (Prop L2464). -/
theorem symAUncolor_bijective_of_card_eq_one [Fintype A] (hA : Fintype.card A = 1) :
    Function.Bijective (symAUncolor (A := A)) := by
  obtain ⟨a, ha⟩ := Fintype.card_eq_one_iff.mp hA; exact @symAUncolor_bijective A _ _ ⟨⟨a⟩, ha⟩
/-- Bialgebra and Hopf isomorphism `SymA A ≃ₐc[ℚ] Sym` when `Fintype.card A = 1` (Prop L2464). -/
noncomputable def symAUncolorEquivOfCardEqOne [Fintype A] (hA : Fintype.card A = 1) :
    SymA A ≃ₐc[ℚ] Sym :=
  BialgEquiv.ofBijective (symAUncolor (A := A)) (symAUncolor_bijective_of_card_eq_one hA)
/-- Literal linear map `υ_lit : SymA A →ₗ[ℚ] Sym` sending `m_P ↦ m_{wℓ(P)}` (Def L2459).
For `|A| ≥ 2`, `υ_lit` is NOT multiplicative and does NOT commute with `i` and `qsymAUncolor`. -/
noncomputable def symAUncolorLiteral [Fintype A] : SymA A →ₗ[ℚ] Sym :=
  symABasisM.constr ℚ fun P ↦ symM ⟨P.size, P.wlPartition⟩
@[simp] theorem symAUncolorLiteral_symAM [Fintype A] (P : PSentence A) :
    symAUncolorLiteral (symAM P) = symM ⟨P.size, P.wlPartition⟩ := by
  rw [← symABasisM_apply P, symAUncolorLiteral, Module.Basis.constr_basis]
theorem symAUncolor_eq_symAUncolorLiteral_of_unique [Fintype A] [Unique A] :
    (symAUncolor (A := A)).toLinearMap = symAUncolorLiteral :=
  symABasisM.ext fun P ↦ by
    change symAUncolor (symABasisM P) = symAUncolorLiteral (symABasisM P); simp
end UncolorHopfAndUnary
end Uncoloring

/-! ### Part 4: Counterexamples to Literal Uncoloring and Section 4 Compiled Examples -/

section ExamplesAndCounterexamples
/-- Noncommutativity of `SymA A` whenever `a ≠ b`: `m_{(a)} * m_{(b)} ≠ m_{(b)} * m_{(a)}`. -/
theorem symAM_singleton_mul_ne {A : Type*} [LinearOrder A] {a b : A} (hab : a ≠ b) :
    symAM (PSentence.single (NonemptyWord.singleton a)) *
        symAM (PSentence.single (NonemptyWord.singleton b)) ≠
      symAM (PSentence.single (NonemptyWord.singleton b)) *
        symAM (PSentence.single (NonemptyWord.singleton a)) := fun h ↦ by
  have hinc := congrArg symAIncludeAlgHom h
  rw [map_mul, map_mul, symAIncludeAlgHom_symAM_single, symAIncludeAlgHom_symAM_single] at hinc
  exact qsymAM_singleton_mul_ne hab hinc

private lemma compsOfPartition_single_k {A : Type*} [LinearOrder A] (w : NonemptyWord A) (k : ℕ+)
    (hw : w.size = k.val) :
    compsOfPartition ⟨(PSentence.single w).size, (PSentence.single w).wlPartition⟩ = {[k]} := by
  ext α; rw [mem_compsOfPartition_iff, Finset.mem_singleton]
  refine ⟨fun hα ↦ ?_, fun hα ↦ hα ▸ sigma_partition_eq
    (by simp [NSym.compWeight_def, PSentence.size_single, hw])
    (by rw [partitionOfComp_parts, PSentence.wlPartition_parts]; simp [hw])⟩
  have hm := congrArg (fun x : Σ n : ℕ, n.Partition ↦ x.2.parts) hα
  rw [partitionOfComp_parts, PSentence.wlPartition_parts, PSentence.toSentence_single,
    List.map_singleton, hw] at hm
  have heq := (Multiset.coe_eq_coe.mp hm : (α.map PNat.val).Perm [k.val]).eq_singleton
  rcases α with _ | ⟨x, _ | _⟩
  · simp at heq
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at heq
    exact congrArg (· :: []) (PNat.eq heq)
  · simp at heq

private lemma compsOfPartition_pair_11 {A : Type*} [LinearOrder A] (wa wb : NonemptyWord A)
    (hsort : wb ≤ wa) (h1 : wa.size = 1) (h2 : wb.size = 1) :
    compsOfPartition ⟨(⟨[wa, wb], by simp [hsort]⟩ : PSentence A).size,
        (⟨[wa, wb], by simp [hsort]⟩ : PSentence A).wlPartition⟩ = {[1, 1]} := by
  ext α; rw [mem_compsOfPartition_iff, Finset.mem_singleton]
  refine ⟨fun hα ↦ ?_, fun hα ↦ hα ▸ sigma_partition_eq (by simp [PSentence.size_def, h1, h2])
    (by rw [partitionOfComp_parts, PSentence.wlPartition_parts]; simp [h1, h2])⟩
  have hm := congrArg (fun x : Σ n : ℕ, n.Partition ↦ x.2.parts) hα
  rw [partitionOfComp_parts, PSentence.wlPartition_parts] at hm
  simp only [List.map_cons, List.map_nil, h1, h2] at hm
  have hp : (α.map PNat.val).Perm [1, 1] := Multiset.coe_eq_coe.mp hm
  have hlen : α.length = 2 := by simpa using hp.length_eq
  rcases α with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hlen
  have hx := hp.subset List.mem_cons_self
  have hy := hp.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx hy
  exact congrArg₂ List.cons (PNat.eq hx) (congrArg (· :: []) (PNat.eq hy))

private lemma sentencesOfPSentence_pair {A : Type*} [LinearOrder A] {w₁ w₂ : NonemptyWord A}
    (hw : w₂ ≤ w₁) :
    sentencesOfPSentence (⟨[w₁, w₂], by simp [hw]⟩ : PSentence A) = {[w₁, w₂], [w₂, w₁]} := by
  ext I; rw [mem_sentencesOfPSentence_iff, Finset.mem_insert, Finset.mem_singleton]
  let P : PSentence A := ⟨[w₁, w₂], by simp [hw]⟩
  change I.sort = P ↔ I = [w₁, w₂] ∨ I = [w₂, w₁]
  rw [← P.sort_toSentence, Sentence.sort_eq_iff_perm]; exact List.perm_pair

private lemma sentencesOfPSentence_abb {A : Type*} [LinearOrder A] {w₁ w₂ : NonemptyWord A}
    (hw : w₂ ≤ w₁) (hne : w₁ ≠ w₂) :
    sentencesOfPSentence (⟨[w₁, w₂, w₂], by simp [hw]⟩ : PSentence A) =
      {[w₁, w₂, w₂], [w₂, w₁, w₂], [w₂, w₂, w₁]} := by
  ext I; simp only [mem_sentencesOfPSentence_iff, Finset.mem_insert, Finset.mem_singleton]
  let P : PSentence A := ⟨[w₁, w₂, w₂], by simp [hw]⟩
  change I.sort = P ↔ I = [w₁, w₂, w₂] ∨ I = [w₂, w₁, w₂] ∨ I = [w₂, w₂, w₁]
  rw [← P.sort_toSentence, Sentence.sort_eq_iff_perm]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;>
    first | exact List.Perm.refl _ | exact List.Perm.swap w₁ w₂ [w₂] |
      exact (List.Perm.cons w₂ (List.Perm.swap w₁ w₂ [])).trans (List.Perm.swap w₁ w₂ [w₂])⟩
  have hlen : I.length = 3 := by simpa [P] using h.length_eq
  rcases I with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> try (simp at hlen; done)
  have hc : ∀ u ∈ [x, y, z], u = w₁ ∨ u = w₂ := fun u hu ↦ by simpa [P] using h.subset hu
  have hcnt := h.count_eq w₁
  rcases hc x (by simp) with rfl | rfl <;> rcases hc y (by simp) with rfl | rfl <;>
    rcases hc z (by simp) with rfl | rfl <;>
    first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) |
      (simp only [P, List.count_cons, beq_iff_eq, hne.symm, ↓reduceIte,
        List.count_nil] at hcnt; omega)

private lemma sentencesOfPSentence_triple {A : Type*} [LinearOrder A]
    {w₁ w₂ w₃ : NonemptyWord A} (h12 : w₂ ≤ w₁) (h23 : w₃ ≤ w₂)
    (hn12 : w₁ ≠ w₂) (hn13 : w₁ ≠ w₃) (hn23 : w₂ ≠ w₃) :
    sentencesOfPSentence (⟨[w₁, w₂, w₃], by simp [h12, h23, h23.trans h12]⟩ : PSentence A) =
      {[w₁, w₂, w₃], [w₁, w₃, w₂], [w₂, w₁, w₃], [w₂, w₃, w₁], [w₃, w₁, w₂], [w₃, w₂, w₁]} := by
  ext I; simp only [mem_sentencesOfPSentence_iff, Finset.mem_insert, Finset.mem_singleton]
  let P : PSentence A := ⟨[w₁, w₂, w₃], by simp [h12, h23, h23.trans h12]⟩
  change I.sort = P ↔ I = [w₁, w₂, w₃] ∨ I = [w₁, w₃, w₂] ∨ I = [w₂, w₁, w₃] ∨
    I = [w₂, w₃, w₁] ∨ I = [w₃, w₁, w₂] ∨ I = [w₃, w₂, w₁]
  rw [← P.sort_toSentence, Sentence.sort_eq_iff_perm]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact List.Perm.refl _ | exact List.Perm.cons w₁ (List.Perm.swap w₂ w₃ []) |
      exact List.Perm.swap w₁ w₂ [w₃] |
      exact (List.Perm.cons w₂ (List.Perm.swap w₁ w₃ [])).trans (List.Perm.swap w₁ w₂ [w₃]) |
      exact (List.Perm.swap w₁ w₃ [w₂]).trans (List.Perm.cons w₁ (List.Perm.swap w₂ w₃ [])) |
      exact (List.Perm.swap w₂ w₃ [w₁]).trans
        ((List.Perm.cons w₂ (List.Perm.swap w₁ w₃ [])).trans (List.Perm.swap w₁ w₂ [w₃]))⟩
  have hlen : I.length = 3 := by simpa [P] using h.length_eq
  rcases I with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩ <;> try (simp at hlen; done)
  have hc : ∀ u, u ∈ [x, y, z] ↔ u = w₁ ∨ u = w₂ ∨ u = w₃ := fun u ↦ by rw [h.mem_iff]; simp [P]
  have hnd : ([x, y, z] : List (NonemptyWord A)).Nodup :=
    h.nodup_iff.mpr (by simp [P, hn12, hn13, hn23])
  rcases (hc x).mp (by simp) with rfl | rfl | rfl <;>
    rcases (hc y).mp (by simp) with rfl | rfl | rfl <;>
    rcases (hc z).mp (by simp) with rfl | rfl | rfl <;> simp_all

/-- Counterexample (`main.tex` L2459 & L2588 erratum): on `Fin 2`, `υ_lit` is not multiplicative
(`υ_lit(m_{(1)} m_{(0)}) ≠ υ_lit(m_{(1)})^2`). -/
theorem symAUncolorLiteral_mul_counterexample :
    let wa : NonemptyWord (Fin 2) := NonemptyWord.singleton 1
    let wb : NonemptyWord (Fin 2) := NonemptyWord.singleton 0
    symAUncolorLiteral (symAM (PSentence.single wa) * symAM (PSentence.single wb)) ≠
      symAUncolorLiteral (symAM (PSentence.single wa)) *
        symAUncolorLiteral (symAM (PSentence.single wb)) := by
  intro wa wb h; let wab : NonemptyWord (Fin 2) := ⟨[1, 0], by decide⟩
  let P_a_b : PSentence (Fin 2) := ⟨[wa, wb], by decide⟩
  have hmul : symAM (PSentence.single wa) * symAM (PSentence.single wb) =
      symAM P_a_b + symAM (PSentence.single wab) := by
    apply symAIncludeAlgHom_injective
    rw [map_mul, map_add, symAIncludeAlgHom_symAM_single, symAIncludeAlgHom_symAM_single,
      qsymAM_mul, Sentence.quasishuffle_cons_cons, Sentence.quasishuffle_nil_left,
      Sentence.quasishuffle_nil_right, Sentence.quasishuffle_nil_left, symAIncludeAlgHom_symAM,
      symAIncludeAlgHom_symAM_single, sentencesOfPSentence_pair (by decide),
      Finset.sum_pair (by decide), show wa ++ wb = wab from NonemptyWord.ext rfl]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton]
  have hlhs : symInclude (symAUncolorLiteral (symAM (PSentence.single wa) *
        symAM (PSentence.single wb))) = qsymM [1, 1] + qsymM [2] := by
    rw [hmul, map_add, symAUncolorLiteral_symAM, symAUncolorLiteral_symAM, map_add,
      symInclude_symM, symInclude_symM, compsOfPartition_pair_11 wa wb (by decide) rfl rfl,
      compsOfPartition_single_k wab 2 rfl, Finset.sum_singleton, Finset.sum_singleton]
  have hrhs : symInclude (symAUncolorLiteral (symAM (PSentence.single wa)) *
        symAUncolorLiteral (symAM (PSentence.single wb))) =
      qsymM [1, 1] + qsymM [1, 1] + qsymM [2] := by
    rw [symAUncolorLiteral_symAM, symAUncolorLiteral_symAM, map_mul, symInclude_symM,
      symInclude_symM, compsOfPartition_single_k wa 1 rfl, compsOfPartition_single_k wb 1 rfl,
      Finset.sum_singleton, qsymM_mul]
    have h11 : compEquivSentenceUnit.symm ([NonemptyWord.singleton (),
        NonemptyWord.singleton ()] : Sentence Unit) = [1, 1] :=
      compEquivSentenceUnit.injective (by rw [Equiv.apply_symm_apply]; rfl)
    have h2 : compEquivSentenceUnit.symm ([NonemptyWord.singleton () ++
        NonemptyWord.singleton ()] : Sentence Unit) = [2] :=
      compEquivSentenceUnit.injective (by rw [Equiv.apply_symm_apply]; rfl)
    rw [show compEquivSentenceUnit ([1] : List ℕ+) = [NonemptyWord.singleton ()] from rfl,
      Sentence.quasishuffle_cons_cons, Sentence.quasishuffle_nil_left,
      Sentence.quasishuffle_nil_right, Sentence.quasishuffle_nil_left]
    simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
      h11, h2, add_assoc]
  have hq := congrArg (qsymCoeffM [1, 1]) ((hlhs.symm.trans (congrArg symInclude h)).trans hrhs)
  simp only [map_add, qsymCoeffM_qsymM] at hq; norm_num at hq
/-- Erratum (`main.tex` Prop L2583): on `Fin 2`, `i(υ_lit(m_{(1,0)})) ≠ υ(i(m_{(1,0)}))`. -/
theorem symInclude_comp_symAUncolorLiteral_counterexample :
    let P : PSentence (Fin 2) := ⟨[NonemptyWord.singleton 1, NonemptyWord.singleton 0], by decide⟩
    symInclude (symAUncolorLiteral (symAM P)) ≠ qsymAUncolor (symAInclude (symAM P)) := by
  intro P h; let wa : NonemptyWord (Fin 2) := NonemptyWord.singleton 1
  let wb : NonemptyWord (Fin 2) := NonemptyWord.singleton 0
  rw [symAUncolorLiteral_symAM, symInclude_symM, compsOfPartition_pair_11 wa wb (by decide) rfl rfl,
    Finset.sum_singleton, symAInclude_symAM, sentencesOfPSentence_pair (by decide),
    Finset.sum_pair (by decide), map_add, qsymAUncolor_qsymAM, qsymAUncolor_qsymAM] at h
  have hq := congrArg (qsymCoeffM [1, 1]) h
  rw [show compPNatOfSentence [wa, wb] = [1, 1] from rfl,
    show compPNatOfSentence [wb, wa] = [1, 1] from rfl, map_add, qsymCoeffM_qsymM] at hq
  norm_num at hq
private lemma toSentence_wordVar_mul_wordVar {A : Type*} (w₁ w₂ : NonemptyWord A) {i j : ℕ}
    (hij : i < j) : (PCMonomial.wordVar w₁ i * PCMonomial.wordVar w₂ j).toSentence = [w₁, w₂] := by
  rw [PCMonomial.toSentence_wordVar_mul (fun k hk ↦ by
      rw [PCMonomial.support_wordVar, Finset.mem_singleton] at hk; omega),
    PCMonomial.toSentence_wordVar]
/-- Example (`main.tex` L2383): `m_{(bc, a)}` belongs to `SymA (Fin 3)` and gives coefficient `1`
to every `x_{a, i} x_{bc, j}` with `i ≠ j`. -/
theorem example_L2383_in_symA {i j : ℕ} (hij : i ≠ j) :
    let wa : NonemptyWord (Fin 3) := NonemptyWord.singleton 2
    let wbc : NonemptyWord (Fin 3) := ⟨[1, 0], by decide⟩
    let P : PSentence (Fin 3) := ⟨[wbc, wa], by decide⟩
    IsSymmSeries (symAM P).val ∧
      (symAM P).val.coeff (PCMonomial.wordVar wa i * PCMonomial.wordVar wbc j) = 1 := by
  intro wa wbc P; refine ⟨(symAM P).isSymm, val_symAM_coeff_of_eq ?_⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · rw [toSentence_wordVar_mul_wordVar wa wbc hlt]
    exact Sentence.sort_eq_of_perm (List.Perm.swap wbc wa [])
  · rw [PCMonomial.wordVar_mul_wordVar_comm hij, toSentence_wordVar_mul_wordVar wbc wa hgt]
    exact P.sort_toSentence
/-- Example (`main.tex` L2385): `g = x_{a,1} x_{bc,2} + 3 x_{bc,1} x_{a,2}` is NOT in `Sym_A`. -/
theorem example_L2383_not_in_symA :
    let wa : NonemptyWord (Fin 3) := NonemptyWord.singleton 2
    let wbc : NonemptyWord (Fin 3) := ⟨[1, 0], by decide⟩
    let m₁ : PCMonomial (Fin 3) := PCMonomial.wordVar wa 1 * PCMonomial.wordVar wbc 2
    let m₂ : PCMonomial (Fin 3) := PCMonomial.wordVar wbc 1 * PCMonomial.wordVar wa 2
    ¬ IsSymmSeries (PCSeries.toMonomialSeries m₁ + (3 : ℚ) • PCSeries.toMonomialSeries m₂) := by
  intro wa wbc m₁ m₂ hsym
  have hm₁ : m₁.toSentence = [wa, wbc] := toSentence_wordVar_mul_wordVar wa wbc (by omega)
  have hm₂ : m₂.toSentence = [wbc, wa] := toSentence_wordVar_mul_wordVar wbc wa (by omega)
  have hne : m₁ ≠ m₂ := fun h ↦ by
    have := congrArg PCMonomial.toSentence h; rw [hm₁, hm₂] at this; exact absurd this (by decide)
  have hc := hsym.coeff_eq_of_sort_eq (show m₁.toSentence.sort = m₂.toSentence.sort by
    rw [hm₁, hm₂, Sentence.sort_eq_iff_perm]; exact List.Perm.swap wbc wa [])
  simp only [PCSeries.add_coeff, PCSeries.smul_coeff, PCSeries.toMonomialSeries_coeff_self,
    PCSeries.toMonomialSeries_coeff_of_ne hne,
    PCSeries.toMonomialSeries_coeff_of_ne hne.symm] at hc; norm_num at hc
/-- Example (`main.tex` L2394): `m_{(ab,c,c)} = M_{(ab,c,c)} + M_{(c,ab,c)} + M_{(c,c,ab)}`. -/
theorem example_L2394_m_ab_c_c :
    let wab : NonemptyWord (Fin 3) := ⟨[2, 1], by decide⟩
    let wc : NonemptyWord (Fin 3) := ⟨[0], by decide⟩
    let P : PSentence (Fin 3) := ⟨[wab, wc, wc], by decide⟩
    symAInclude (symAM P) =
      qsymAM [wab, wc, wc] + qsymAM [wc, wab, wc] + qsymAM [wc, wc, wab] := by
  intro wab wc P
  rw [symAInclude_symAM, sentencesOfPSentence_abb (by decide) (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
/-- Example (`main.tex` L2414): `{aaa,ab,ab} ⊑ {aaa,ab,ab,ab,ca,ca}` with sdiff `{ab,ca,ca}`. -/
theorem example_L2414_submultiset_sdiff :
    let waaa : NonemptyWord (Fin 3) := ⟨[2, 2, 2], by decide⟩
    let wab : NonemptyWord (Fin 3) := ⟨[2, 1], by decide⟩
    let wca : NonemptyWord (Fin 3) := ⟨[0, 2], by decide⟩
    let Q : PSentence (Fin 3) := ⟨[waaa, wab, wab], by decide⟩
    let P : PSentence (Fin 3) := ⟨[waaa, wab, wab, wab, wca, wca], by decide⟩
    let R : PSentence (Fin 3) := ⟨[wab, wca, wca], by decide⟩
    Q.Submultiset P ∧ P.sdiff Q = R := by
  intro waaa wab wca Q P R; refine ⟨by decide, PSentence.ext ?_⟩
  exact (Multiset.coe_eq_coe.mp (by rw [PSentence.coe_sdiff_toSentence]; decide :
    ((P.sdiff Q).toSentence : Multiset (NonemptyWord (Fin 3))) =
      (R.toSentence : Multiset (NonemptyWord (Fin 3))))).eq_of_pairwise'
    (P.sdiff Q).sorted R.sorted
/-- Example (L2448): `m_{(bc,a)} * m_{(b)} = m_{(bc,a,b)} + m_{(bcb,a)} + m_{(ab,bc)}`. -/
theorem example_L2448_mul :
    let wa : NonemptyWord (Fin 3) := ⟨[2], by decide⟩
    let wb : NonemptyWord (Fin 3) := ⟨[1], by decide⟩
    let wbc : NonemptyWord (Fin 3) := ⟨[1, 0], by decide⟩
    let wab : NonemptyWord (Fin 3) := ⟨[2, 1], by decide⟩
    let wbcb : NonemptyWord (Fin 3) := ⟨[1, 0, 1], by decide⟩
    let P_bc_a : PSentence (Fin 3) := ⟨[wbc, wa], by decide⟩
    let P_b : PSentence (Fin 3) := PSentence.single wb
    let P_bc_a_b : PSentence (Fin 3) := ⟨[wbc, wa, wb], by decide⟩
    let P_bcb_a : PSentence (Fin 3) := ⟨[wbcb, wa], by decide⟩
    let P_ab_bc : PSentence (Fin 3) := ⟨[wab, wbc], by decide⟩
    symAM P_bc_a * symAM P_b = symAM P_bc_a_b + symAM P_bcb_a + symAM P_ab_bc := by
  intro wa wb wbc wab wbcb P_bc_a P_b P_bc_a_b P_bcb_a P_ab_bc; apply symAIncludeAlgHom_injective
  have hw1 : wbc ++ wb = wbcb := NonemptyWord.ext rfl
  have hw2 : wa ++ wb = wab := NonemptyWord.ext rfl
  rw [map_mul, map_add, map_add, symAIncludeAlgHom_symAM, symAIncludeAlgHom_symAM_single,
    sentencesOfPSentence_pair (by decide), Finset.sum_pair (by decide), add_mul, qsymAM_mul,
    qsymAM_mul]
  simp only [Sentence.quasishuffle_cons_cons, Sentence.quasishuffle_nil_left,
    Sentence.quasishuffle_nil_right, hw1, hw2, Multiset.map_add, Multiset.map_singleton,
    Multiset.sum_add, Multiset.sum_singleton]
  rw [symAIncludeAlgHom_symAM, symAIncludeAlgHom_symAM, symAIncludeAlgHom_symAM,
    sentencesOfPSentence_triple (by decide) (by decide) (by decide) (by decide) (by decide),
    sentencesOfPSentence_pair (by decide), sentencesOfPSentence_pair (by decide)]
  repeat rw [Finset.sum_insert (by decide)]
  repeat rw [Finset.sum_singleton]
  abel_nf

private lemma pSentence_submultiset_subset_of_strict3 {A : Type*} [LinearOrder A]
    {w₁ w₂ w₃ : NonemptyWord A} (h12 : w₂ < w₁) (h13 : w₃ < w₁) (h23 : w₃ < w₂)
    (Q : PSentence A) (hle : (Q.toSentence : Multiset (NonemptyWord A)) ≤ [w₁, w₂, w₃]) :
    Q = PSentence.empty ∨ Q = PSentence.single w₁ ∨ Q = PSentence.single w₂ ∨
      Q = PSentence.single w₃ ∨ Q = ⟨[w₁, w₂], by simp [h12.le]⟩ ∨
      Q = ⟨[w₁, w₃], by simp [h13.le]⟩ ∨ Q = ⟨[w₂, w₃], by simp [h23.le]⟩ ∨
      Q = ⟨[w₁, w₂, w₃], by simp [h12.le, h13.le, h23.le]⟩ := by
  have hmem : ∀ w ∈ Q.toSentence, w = w₁ ∨ w = w₂ ∨ w = w₃ := fun w hw ↦ by
    simpa using Multiset.mem_coe.mp (Multiset.mem_of_le hle (Multiset.mem_coe.mpr hw))
  have hnd : Q.toSentence.Nodup := Multiset.coe_nodup.mp <| Multiset.nodup_of_le hle <|
    Multiset.coe_nodup.mpr <| by simp [h12.ne', h13.ne', h23.ne']
  have hlen : Q.toSentence.length ≤ 3 := by simpa using Multiset.card_le_card hle
  rcases Q with ⟨_ | ⟨x, _ | ⟨y, _ | ⟨z, _ | _⟩⟩⟩, hs⟩
  · exact Or.inl rfl
  · rcases hmem x (by simp) with rfl | rfl | rfl <;> simp [PSentence.ext_iff]
  · have hxy : y ≤ x := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
    have hne : x ≠ y := (List.nodup_cons.mp hnd).1 ∘ (by rintro rfl; exact List.mem_cons_self)
    rcases hmem x (by simp) with rfl | rfl | rfl <;>
      rcases hmem y (by simp) with rfl | rfl | rfl <;>
      first | exact absurd rfl hne | exact absurd hxy (not_le_of_gt h12) |
        exact absurd hxy (not_le_of_gt h13) | exact absurd hxy (not_le_of_gt h23) |
        simp [PSentence.ext_iff]
  · have hxy : y ≤ x := (List.pairwise_cons.mp hs).1 y List.mem_cons_self
    have hyz : z ≤ y := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 z List.mem_cons_self
    have hx : x ∉ [y, z] := (List.nodup_cons.mp hnd).1
    have hyz_ne : y ≠ z := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1
      (h ▸ List.mem_cons_self)
    rcases hmem x (by simp) with rfl | rfl | rfl <;>
      rcases hmem y (by simp) with rfl | rfl | rfl <;>
      rcases hmem z (by simp) with rfl | rfl | rfl <;>
      first | exact absurd List.mem_cons_self hx |
        exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hx | exact absurd rfl hyz_ne |
        exact absurd hxy (not_le_of_gt h12) | exact absurd hxy (not_le_of_gt h13) |
        exact absurd hxy (not_le_of_gt h23) | exact absurd hyz (not_le_of_gt h13) |
        exact absurd hyz (not_le_of_gt h23) | simp [PSentence.ext_iff]
  · exfalso; dsimp at hlen; omega

/-- Example (`main.tex` L2451): 8-term coproduct expansion of `Δ(m_{(aba, bb, ca)})`. -/
theorem example_L2448_comul :
    let waba : NonemptyWord (Fin 3) := ⟨[2, 1, 2], by decide⟩
    let wbb : NonemptyWord (Fin 3) := ⟨[1, 1], by decide⟩
    let wca : NonemptyWord (Fin 3) := ⟨[0, 2], by decide⟩
    let P_all : PSentence (Fin 3) := ⟨[waba, wbb, wca], by decide⟩
    let P_aba_bb : PSentence (Fin 3) := ⟨[waba, wbb], by decide⟩
    let P_aba_ca : PSentence (Fin 3) := ⟨[waba, wca], by decide⟩
    let P_bb_ca : PSentence (Fin 3) := ⟨[wbb, wca], by decide⟩
    let P_aba : PSentence (Fin 3) := PSentence.single waba
    let P_bb : PSentence (Fin 3) := PSentence.single wbb
    let P_ca : PSentence (Fin 3) := PSentence.single wca
    Coalgebra.comul (R := ℚ) (symAM P_all) =
      1 ⊗ₜ[ℚ] symAM P_all + symAM P_aba ⊗ₜ[ℚ] symAM P_bb_ca +
      symAM P_bb ⊗ₜ[ℚ] symAM P_aba_ca + symAM P_ca ⊗ₜ[ℚ] symAM P_aba_bb +
      symAM P_aba_bb ⊗ₜ[ℚ] symAM P_ca + symAM P_aba_ca ⊗ₜ[ℚ] symAM P_bb +
      symAM P_bb_ca ⊗ₜ[ℚ] symAM P_aba + symAM P_all ⊗ₜ[ℚ] 1 := by
  intro waba wbb wca P_all P_aba_bb P_aba_ca P_bb_ca P_aba P_bb P_ca
  let s : Finset (PSentence (Fin 3)) :=
    {PSentence.empty, P_aba, P_bb, P_ca, P_aba_bb, P_aba_ca, P_bb_ca, P_all}
  have hsub : P_all.submultisetFinset = s := by
    ext Q; rw [PSentence.mem_submultisetFinset_iff, PSentence.submultiset_iff]
    refine ⟨fun hle ↦ ?_, fun hQ ↦ by
        rcases (by simpa [s] using hQ : Q = PSentence.empty ∨ Q = P_aba ∨ Q = P_bb ∨ Q = P_ca ∨
          Q = P_aba_bb ∨ Q = P_aba_ca ∨ Q = P_bb_ca ∨ Q = P_all) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Multiset.coe_le.mpr (by decide)⟩
    have h8 := pSentence_submultiset_subset_of_strict3 (by decide : wbb < waba)
      (by decide : wca < waba) (by decide : wca < wbb) Q hle
    simpa [s] using h8
  have hsdiff : ∀ Q R : PSentence (Fin 3),
      (((P_all.toSentence : Multiset (NonemptyWord (Fin 3))) -
        (Q.toSentence : Multiset (NonemptyWord (Fin 3)))) =
        (R.toSentence : Multiset (NonemptyWord (Fin 3)))) → P_all.sdiff Q = R := fun Q R h ↦
    PSentence.ext <| (Multiset.coe_eq_coe.mp
      ((PSentence.coe_sdiff_toSentence P_all Q).trans h)).eq_of_pairwise'
        (P_all.sdiff Q).sorted R.sorted
  rw [comul_symAM, hsub]; dsimp only [s]; repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton, PSentence.sdiff_empty, hsdiff P_aba P_bb_ca (by decide),
    hsdiff P_bb P_aba_ca (by decide), hsdiff P_ca P_aba_bb (by decide),
    hsdiff P_aba_bb P_ca (by decide), hsdiff P_aba_ca P_bb (by decide),
    hsdiff P_bb_ca P_aba (by decide), PSentence.sdiff_self, symAM_empty]; abel_nf
end ExamplesAndCounterexamples
end Papers.arxiv_2412_11013
