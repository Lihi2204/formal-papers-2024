module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.SemisimpleCodes

/-!
# Multivariate Abelian Group Algebras, Fourier Transform, and Semisimple Codes

This module formalizes the general $s$-variate semisimple abelian code infrastructure supporting
the multivariate results in `main.tex` (`arXiv:2402.04295v1`),
along with exact $s = 1$ and $s = 2$ bridges to `CyclicGroupAlg` and `AbelianGroupAlg` via
`AddMonoidAlgebra.domCongr`:

* `MultivariateAbelianGroupAlg`, `MultivariateAbelianCode`, `coeffTensorMD`, `ofCoeffTensorMD`,
  `coeffTensorMDLinearEquiv`.
* `IsMultivariatePrimitiveRoot`, `evalAtRootMD`, `polyDefiningSetMD`, `definingSetMD`,
  `codeOfDefiningSetMD`.
* `qOrbitMD`, `IsQOrbitClosedMD`, `dftMD`, `invDftMD`, `dftAlgEquivMD`.
* `affordedHypermatrixMD`, `exists_evalAtRootMD_eq_of_frobenius`, `idempotentOfOrbitSetMD`,
  `finrank_multivariateAbelianCode`.
* Exact $s = 1, 2$ bridges: `fin1ZModAddEquiv`, `multivariateAlgFin1Equiv`,
  `fin2ZModAddEquiv`, `multivariateAlgFin2Equiv`, and compatibility of evaluation, $q$-orbits,
  and defining sets.

## Source correspondence

* `main.tex` (`arXiv:2402.04295v1`):
  * Sections 2–3: general
    $s$-variate semisimple group-algebra framework specialized in Section 3 and Proposition 4.7.

## Formalization Notes

None.
-/

public section

open Finset

namespace Papers.arxiv_2402_04295

/-! ### Multivariate group algebra, roots, and defining sets -/

section MultivariateGroupAlgebra

/-- The $s$-variate abelian group algebra
$R(\mathbb{Z}_{r_1} \times \dots \times \mathbb{Z}_{r_s})$. -/
abbrev MultivariateAbelianGroupAlg (R : Type*) [CommSemiring R] {s : ℕ} (r : Fin s → ℕ) : Type _ :=
  AddMonoidAlgebra R (∀ j : Fin s, ZMod (r j))

/-- An $s$-variate abelian code is an ideal of `MultivariateAbelianGroupAlg R r`. -/
abbrev MultivariateAbelianCode (R : Type*) [CommSemiring R] {s : ℕ} (r : Fin s → ℕ) : Type _ :=
  Ideal (MultivariateAbelianGroupAlg R r)

variable {R : Type*} [CommSemiring R] {s : ℕ} {r : Fin s → ℕ}

/-- The coefficient hypermatrix $M(f) = (f_{\mathbf{i}})_{\mathbf{i} \in I}$. -/
def coeffTensorMD (f : MultivariateAbelianGroupAlg R r) : (∀ j : Fin s, ZMod (r j)) → R :=
  fun i ↦ f.coeff i

theorem coeffTensorMD_def (f : MultivariateAbelianGroupAlg R r) :
    coeffTensorMD f = fun i ↦ f.coeff i := (rfl)

@[simp, grind =] theorem coeffTensorMD_apply (f : MultivariateAbelianGroupAlg R r)
    (i : ∀ j, ZMod (r j)) : coeffTensorMD f i = f.coeff i := (rfl)
@[simp] theorem coeffTensorMD_zero :
    coeffTensorMD (0 : MultivariateAbelianGroupAlg R r) = 0 := by ext i; simp
@[simp] theorem coeffTensorMD_add (f g : MultivariateAbelianGroupAlg R r) :
    coeffTensorMD (f + g) = coeffTensorMD f + coeffTensorMD g := by ext i; simp
@[simp] theorem coeffTensorMD_smul (c : R) (f : MultivariateAbelianGroupAlg R r) :
    coeffTensorMD (c • f) = c • coeffTensorMD f := by ext i; simp

variable [∀ j, NeZero (r j)]

/-- Construct an element of `MultivariateAbelianGroupAlg R r` from its coefficient hypermatrix. -/
noncomputable def ofCoeffTensorMD (M : (∀ j, ZMod (r j)) → R) : MultivariateAbelianGroupAlg R r :=
  AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm M)

theorem ofCoeffTensorMD_def (M : (∀ j, ZMod (r j)) → R) :
    ofCoeffTensorMD M = AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm M) := (rfl)

@[simp, grind =] theorem coeff_ofCoeffTensorMD (M : (∀ j, ZMod (r j)) → R) (i : ∀ j, ZMod (r j)) :
    (ofCoeffTensorMD M).coeff i = M i := congr_fun (Finsupp.equivFunOnFinite.apply_symm_apply M) i
@[simp] theorem coeffTensorMD_ofCoeffTensorMD (M : (∀ j, ZMod (r j)) → R) :
    coeffTensorMD (ofCoeffTensorMD M) = M := by ext i; exact coeff_ofCoeffTensorMD M i
@[simp] theorem ofCoeffTensorMD_coeffTensorMD (f : MultivariateAbelianGroupAlg R r) :
    ofCoeffTensorMD (coeffTensorMD f) = f := by ext i; simp

/-- Canonical `R`-linear equivalence between `MultivariateAbelianGroupAlg R r` and
`(∀ j : Fin s, ZMod (r j)) → R`. -/
noncomputable def coeffTensorMDLinearEquiv :
    MultivariateAbelianGroupAlg R r ≃ₗ[R] ((∀ j : Fin s, ZMod (r j)) → R) :=
  (AddMonoidAlgebra.coeffLinearEquiv R).trans
    (Finsupp.linearEquivFunOnFinite R R (∀ j : Fin s, ZMod (r j)))

theorem coeffTensorMDLinearEquiv_def :
    coeffTensorMDLinearEquiv (R := R) (r := r) =
      (AddMonoidAlgebra.coeffLinearEquiv R).trans
        (Finsupp.linearEquivFunOnFinite R R (∀ j : Fin s, ZMod (r j))) := (rfl)

@[simp] theorem coeffTensorMDLinearEquiv_apply (f : MultivariateAbelianGroupAlg R r) :
    coeffTensorMDLinearEquiv f = coeffTensorMD f := by ext i; rfl
@[simp] theorem coeffTensorMDLinearEquiv_symm_apply (M : (∀ j, ZMod (r j)) → R) :
    coeffTensorMDLinearEquiv.symm M = ofCoeffTensorMD M := by
  ext i; simp [coeffTensorMDLinearEquiv_def]

end MultivariateGroupAlgebra

section MultivariateRootsAndOrbits

/-- A tuple $\hat\alpha = (\alpha_1, \dots, \alpha_s) \in L^s$ of primitive $r_j$-th roots. -/
def IsMultivariatePrimitiveRoot {L : Type*} [CommMonoid L] {s : ℕ}
    (r : Fin s → ℕ) (α : Fin s → L) : Prop := ∀ j : Fin s, IsPrimitiveRoot (α j) (r j)

theorem isMultivariatePrimitiveRoot_def {L : Type*} [CommMonoid L] {s : ℕ}
    (r : Fin s → ℕ) (α : Fin s → L) :
    IsMultivariatePrimitiveRoot r α ↔ ∀ j : Fin s, IsPrimitiveRoot (α j) (r j) := Iff.rfl

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L]
variable {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]

/-- Multivariate evaluation $f(\alpha_1^{a_1}, \dots, \alpha_s^{a_s})$. -/
def evalAtRootMD (f : MultivariateAbelianGroupAlg F r) (α : Fin s → L) (a : ∀ j, ZMod (r j)) : L :=
  ∑ i : ∀ j, ZMod (r j), algebraMap F L (f.coeff i) * ∏ j, zmodPow (α j) (i j * a j)

theorem evalAtRootMD_def (f : MultivariateAbelianGroupAlg F r)
    (α : Fin s → L) (a : ∀ j, ZMod (r j)) : evalAtRootMD f α a =
      ∑ i : ∀ j, ZMod (r j), algebraMap F L (f.coeff i) * ∏ j, zmodPow (α j) (i j * a j) := (rfl)

@[simp] theorem evalAtRootMD_zero (α : Fin s → L) (a : ∀ j, ZMod (r j)) :
    evalAtRootMD (0 : MultivariateAbelianGroupAlg F r) α a = 0 := by simp [evalAtRootMD_def]

@[simp] theorem evalAtRootMD_add (f g : MultivariateAbelianGroupAlg F r)
    (α : Fin s → L) (a : ∀ j, ZMod (r j)) :
    evalAtRootMD (f + g) α a = evalAtRootMD f α a + evalAtRootMD g α a := by
  simp only [evalAtRootMD_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

@[simp] theorem evalAtRootMD_smul (c : F) (f : MultivariateAbelianGroupAlg F r)
    (α : Fin s → L) (a : ∀ j, ZMod (r j)) :
    evalAtRootMD (c • f) α a = algebraMap F L c * evalAtRootMD f α a := by
  simp only [evalAtRootMD_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    map_mul, mul_assoc, ← Finset.mul_sum]

@[simp] theorem evalAtRootMD_single (i : ∀ j, ZMod (r j)) (c : F)
    (α : Fin s → L) (a : ∀ j, ZMod (r j)) : evalAtRootMD (AddMonoidAlgebra.single i c) α a =
      algebraMap F L c * ∏ j, zmodPow (α j) (i j * a j) := by
  classical
  rw [evalAtRootMD_def, Finset.sum_eq_single i]
  · simp
  · exact fun i' _ hi' ↦ by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hi', map_zero, zero_mul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

theorem evalAtRootMD_mul {α : Fin s → L} (hα : ∀ j, (α j) ^ (r j) = 1)
    (f g : MultivariateAbelianGroupAlg F r) (a : ∀ j, ZMod (r j)) :
    evalAtRootMD (f * g) α a = evalAtRootMD f α a * evalAtRootMD g α a := by
  classical
  let φ : MultivariateAbelianGroupAlg F r →+ L :=
    { toFun := fun h ↦ evalAtRootMD h α a, map_zero' := evalAtRootMD_zero α a
      map_add' := fun h₁ h₂ ↦ evalAtRootMD_add h₁ h₂ α a }
  have hdec (h : MultivariateAbelianGroupAlg F r) :
      h = ∑ i : ∀ j, ZMod (r j), AddMonoidAlgebra.single i (h.coeff i) := by
    ext i; simp [AddMonoidAlgebra.coeff_sum]
  change φ (f * g) = _; conv_lhs => rw [hdec f, hdec g, Finset.sum_mul]
  rw [map_sum, evalAtRootMD_def, evalAtRootMD_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidAlgebra.single_mul_single,
    evalAtRootMD_single, map_mul]
  have hp : (∏ j, zmodPow (α j) ((i + k) j * a j)) =
      (∏ j, zmodPow (α j) (i j * a j)) * ∏ j, zmodPow (α j) (k j * a j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Pi.add_apply, add_mul, zmodPow_add (hα j)]
  rw [hp]; ring

/-- The defining set $\mathcal{D}_{\hat\alpha}(f)$ of $f \in F(r_1, \dots, r_s)$. -/
noncomputable def polyDefiningSetMD (α : Fin s → L) (f : MultivariateAbelianGroupAlg F r) :
    Finset (∀ j, ZMod (r j)) := by
  classical exact Finset.univ.filter (fun a ↦ evalAtRootMD f α a = 0)

theorem polyDefiningSetMD_def (α : Fin s → L) (f : MultivariateAbelianGroupAlg F r) :
    polyDefiningSetMD α f =
      by classical exact Finset.univ.filter (fun a ↦ evalAtRootMD f α a = 0) := (rfl)

@[simp, grind =] theorem mem_polyDefiningSetMD_iff {α : Fin s → L}
    {f : MultivariateAbelianGroupAlg F r} {a : ∀ j, ZMod (r j)} :
    a ∈ polyDefiningSetMD α f ↔ evalAtRootMD f α a = 0 := by
  classical simp [polyDefiningSetMD_def]

/-- The defining set $\mathcal{D}_{\hat\alpha}(C)$ of an $s$-variate abelian code $C$. -/
noncomputable def definingSetMD (α : Fin s → L) (C : MultivariateAbelianCode F r) :
    Finset (∀ j, ZMod (r j)) := by
  classical exact Finset.univ.filter (fun a ↦ ∀ c ∈ C, evalAtRootMD c α a = 0)

theorem definingSetMD_def (α : Fin s → L) (C : MultivariateAbelianCode F r) :
    definingSetMD α C =
      by classical exact Finset.univ.filter (fun a ↦ ∀ c ∈ C, evalAtRootMD c α a = 0) := (rfl)

@[simp, grind =] theorem mem_definingSetMD_iff {α : Fin s → L} {C : MultivariateAbelianCode F r}
    {a : ∀ j, ZMod (r j)} : a ∈ definingSetMD α C ↔ ∀ c ∈ C, evalAtRootMD c α a = 0 := by
  classical simp [definingSetMD_def]

variable (F) in
/-- The $s$-variate abelian code determined by $D \subseteq \prod_j \mathbb{Z}_{r_j}$. -/
noncomputable def codeOfDefiningSetMD (α : Fin s → L) (D : Finset (∀ j, ZMod (r j))) :
    MultivariateAbelianCode F r := by
  classical
  exact if hα : ∀ j, (α j) ^ (r j) = 1 then
    { carrier := {c | ∀ a ∈ D, evalAtRootMD c α a = 0}
      add_mem' := fun {f g} hf hg a ha ↦ by rw [evalAtRootMD_add, hf a ha, hg a ha, add_zero]
      zero_mem' := fun a _ ↦ evalAtRootMD_zero α a
      smul_mem' := fun f {c} hc a ha ↦ by
        change evalAtRootMD (f * c) α a = 0; rw [evalAtRootMD_mul hα, hc a ha, mul_zero] }
  else ⊥

variable (F) in
theorem codeOfDefiningSetMD_def (α : Fin s → L) (D : Finset (∀ j, ZMod (r j))) :
    codeOfDefiningSetMD F α D =
      by classical exact if hα : ∀ j, (α j) ^ (r j) = 1 then
        { carrier := {c | ∀ a ∈ D, evalAtRootMD c α a = 0}
          add_mem' := fun {f g} hf hg a ha ↦ by rw [evalAtRootMD_add, hf a ha, hg a ha, add_zero]
          zero_mem' := fun a _ ↦ evalAtRootMD_zero α a
          smul_mem' := fun f {c} hc a ha ↦ by
            change evalAtRootMD (f * c) α a = 0; rw [evalAtRootMD_mul hα, hc a ha, mul_zero] }
      else ⊥ := (rfl)

theorem mem_codeOfDefiningSetMD_iff {α : Fin s → L} (hα : ∀ j, (α j) ^ (r j) = 1)
    {D : Finset (∀ j, ZMod (r j))} {c : MultivariateAbelianGroupAlg F r} :
    c ∈ codeOfDefiningSetMD F α D ↔ ∀ a ∈ D, evalAtRootMD c α a = 0 := by
  classical
  rw [codeOfDefiningSetMD_def, dite_eq_left_of_eq_true (eq_true hα)]; rfl

end MultivariateRootsAndOrbits

section MultivariateQOrbits

variable {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]

/-- The $s$-variate $q$-orbit $Q(\mathbf{a}) = \{(\overline{a_j q^i})_j \mid i \in \mathbb{N}\}$. -/
noncomputable def qOrbitMD (q : ℕ) (a : ∀ j, ZMod (r j)) : Finset (∀ j, ZMod (r j)) := by
  classical exact Finset.univ.filter (fun x ↦ ∃ i : ℕ, (fun j ↦ a j * (q : ZMod (r j)) ^ i) = x)

theorem qOrbitMD_def (q : ℕ) (a : ∀ j, ZMod (r j)) :
    qOrbitMD q a =
      by classical exact
        Finset.univ.filter (fun x ↦ ∃ i : ℕ, (fun j ↦ a j * (q : ZMod (r j)) ^ i) = x) := (rfl)

@[simp, grind =] theorem mem_qOrbitMD_iff {q : ℕ} {a x : ∀ j, ZMod (r j)} :
    x ∈ qOrbitMD q a ↔ ∃ i : ℕ, (fun j ↦ a j * (q : ZMod (r j)) ^ i) = x := by
  classical simp [qOrbitMD_def]

theorem self_mem_qOrbitMD (q : ℕ) (a : ∀ j, ZMod (r j)) : a ∈ qOrbitMD q a :=
  mem_qOrbitMD_iff.mpr ⟨0, by ext j; simp⟩

/-- A subset $D \subseteq \prod_j \mathbb{Z}_{r_j}$ is $q$-orbit closed if
$Q(\mathbf{a}) \subseteq D$ for all $\mathbf{a} \in D$. -/
def IsQOrbitClosedMD (q : ℕ) (D : Finset (∀ j, ZMod (r j))) : Prop := ∀ a ∈ D, qOrbitMD q a ⊆ D

theorem isQOrbitClosedMD_def (q : ℕ) (D : Finset (∀ j, ZMod (r j))) :
    IsQOrbitClosedMD q D ↔ ∀ a ∈ D, qOrbitMD q a ⊆ D := Iff.rfl

theorem isQOrbitClosedMD_iff_mul_mem (q : ℕ) (D : Finset (∀ j, ZMod (r j))) :
    IsQOrbitClosedMD q D ↔ ∀ a ∈ D, (fun j ↦ a j * (q : ZMod (r j))) ∈ D := by
  refine ⟨fun hD a ha ↦ hD a ha (mem_qOrbitMD_iff.mpr ⟨1, by ext j; simp⟩), fun hmul a ha x hx ↦ ?_⟩
  rcases mem_qOrbitMD_iff.mp hx with ⟨i, rfl⟩; clear hx
  induction i with
  | zero => simpa using ha
  | succ i ih =>
    have heq : (fun j ↦ a j * (q : ZMod (r j)) ^ (i + 1)) =
        (fun j ↦ (a j * (q : ZMod (r j)) ^ i) * (q : ZMod (r j))) := by
      ext j; rw [pow_succ, mul_assoc]
    rw [heq]; exact hmul _ ih

theorem mul_card_mem_iff_of_isQOrbitClosedMD {q : ℕ} (hcop : ∀ j, Nat.Coprime (r j) q)
    {D : Finset (∀ j, ZMod (r j))} (hD : IsQOrbitClosedMD q D) (a : ∀ j, ZMod (r j)) :
    (fun j ↦ a j * (q : ZMod (r j))) ∈ D ↔ a ∈ D := by
  let e : (∀ j, ZMod (r j)) ≃ (∀ j, ZMod (r j)) :=
    Equiv.piCongrRight fun j ↦ (ZMod.unitOfCoprime q (hcop j).symm).mulRight
  have he (x) : e x = fun j ↦ x j * (q : ZMod (r j)) := by ext j; simp [e, ZMod.coe_unitOfCoprime]
  have himg : D.image e = D := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun x hx ↦ he x ▸ (isQOrbitClosedMD_iff_mul_mem q D).mp hD x hx)
    (by rw [Finset.card_image_of_injective _ e.injective])
  conv_lhs => rw [← he a, ← himg, Finset.mem_image]
  exact ⟨fun ⟨x, hx, hxe⟩ ↦ e.injective hxe ▸ hx, fun ha ↦ ⟨a, ha, rfl⟩⟩

theorem isQOrbitClosedMD_compl {q : ℕ} (hcop : ∀ j, Nat.Coprime (r j) q)
    {D : Finset (∀ j, ZMod (r j))} (hD : IsQOrbitClosedMD q D) : IsQOrbitClosedMD q Dᶜ :=
  (isQOrbitClosedMD_iff_mul_mem _ _).mpr fun a ha ↦ Finset.mem_compl.mpr <|
    (mul_card_mem_iff_of_isQOrbitClosedMD hcop hD a).not.mpr (Finset.mem_compl.mp ha)

end MultivariateQOrbits

/-! ### Multivariate DFT, Galois descent, idempotents, and dimension -/

section MultivariateDFT

variable {L : Type*} [Field L] {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]

/-- The $s$-variate discrete Fourier transform $\varphi_{\hat\alpha, f}$. -/
noncomputable def dftMD {F : Type*} [CommRing F] [Algebra F L]
    (α : Fin s → L) (f : MultivariateAbelianGroupAlg F r) : MultivariateAbelianGroupAlg L r :=
  ofCoeffTensorMD (fun a ↦ evalAtRootMD f α a)

theorem dftMD_def {F : Type*} [CommRing F] [Algebra F L]
    (α : Fin s → L) (f : MultivariateAbelianGroupAlg F r) :
    dftMD α f = ofCoeffTensorMD (fun a ↦ evalAtRootMD f α a) := (rfl)

@[simp, grind =] theorem coeff_dftMD {F : Type*} [CommRing F] [Algebra F L]
    (α : Fin s → L) (f : MultivariateAbelianGroupAlg F r) (a : ∀ j, ZMod (r j)) :
    (dftMD α f).coeff a = evalAtRootMD f α a := by simp [dftMD_def]

theorem coeffTensorMD_dftMD {F : Type*} [CommRing F] [Algebra F L]
    (α : Fin s → L) (f : MultivariateAbelianGroupAlg F r) (a : ∀ j, ZMod (r j)) :
    coeffTensorMD (dftMD α f) a = evalAtRootMD f α a := by simp [dftMD_def]

/-- The inverse $s$-variate discrete Fourier transform $\varphi_{\hat\alpha}^{-1}(g)$. -/
noncomputable def invDftMD (α : Fin s → L) (g : (∀ j, ZMod (r j)) → L) :
    MultivariateAbelianGroupAlg L r := ofCoeffTensorMD (fun i ↦
  (∏ j, (r j : L))⁻¹ * ∑ a : ∀ j, ZMod (r j), g a * ∏ j, zmodPow (α j) (-(i j * a j)))

theorem invDftMD_def (α : Fin s → L) (g : (∀ j, ZMod (r j)) → L) :
    invDftMD α g = ofCoeffTensorMD (fun i ↦
      (∏ j, (r j : L))⁻¹ * ∑ a : ∀ j, ZMod (r j), g a * ∏ j, zmodPow (α j) (-(i j * a j))) := (rfl)

@[simp, grind =] theorem coeff_invDftMD (α : Fin s → L) (g : (∀ j, ZMod (r j)) → L)
    (i : ∀ j, ZMod (r j)) : (invDftMD α g).coeff i =
      (∏ j, (r j : L))⁻¹ * ∑ a : ∀ j, ZMod (r j), g a * ∏ j, zmodPow (α j) (-(i j * a j)) := by
  simp [invDftMD_def]

private lemma sum_zmodPow_mul_MD {α : Fin s → L} (hα : IsMultivariatePrimitiveRoot r α)
    (x y : ∀ j, ZMod (r j)) : (∑ a : ∀ j, ZMod (r j), ∏ j, zmodPow (α j) ((x j - y j) * a j)) =
      if x = y then ∏ j, (r j : L) else 0 := by
  rw [← Fintype.prod_sum (fun j (a : ZMod (r j)) ↦ zmodPow (α j) ((x j - y j) * a))]
  simp_rw [sum_zmodPow_mul (hα _), sub_eq_zero]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ j, x j ≠ y j := by by_contra h; push Not at h; exact hxy (_root_.funext h)
    rcases hex with ⟨j, hj⟩; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem coeff_invDftMD_dftMD {F : Type*} [CommRing F] [Algebra F L] {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hr : ∀ j, (r j : L) ≠ 0)
    (f : MultivariateAbelianGroupAlg F r) (i : ∀ j, ZMod (r j)) :
    (invDftMD α (coeffTensorMD (dftMD α f))).coeff i = algebraMap F L (f.coeff i) := by
  rw [coeff_invDftMD]; simp only [coeffTensorMD_dftMD, evalAtRootMD_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (k : ∀ j, ZMod (r j)) :
      (∑ a : ∀ j, ZMod (r j), algebraMap F L (f.coeff k) * (∏ j, zmodPow (α j) (k j * a j)) *
          ∏ j, zmodPow (α j) (-(i j * a j))) =
        algebraMap F L (f.coeff k) * if k = i then ∏ j, (r j : L) else 0 := by
    rw [← sum_zmodPow_mul_MD hα k i, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← zmodPow_add (hα j).pow_eq_one, sub_mul, sub_eq_add_neg]
  simp_rw [hinner]; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [mul_comm _ (∏ j, (r j : L)),
    inv_mul_cancel_left₀ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hr j)]

theorem evalAtRootMD_invDftMD {α : Fin s → L} (hα : IsMultivariatePrimitiveRoot r α)
    (hr : ∀ j, (r j : L) ≠ 0) (g : (∀ j, ZMod (r j)) → L) (a : ∀ j, ZMod (r j)) :
    evalAtRootMD (invDftMD α g) α a = g a := by
  rw [evalAtRootMD_def]
  simp only [coeff_invDftMD, Algebra.algebraMap_self, RingHom.id_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  have hinner (b : ∀ j, ZMod (r j)) :
      (∑ i : ∀ j, ZMod (r j), (∏ j, (r j : L))⁻¹ * (g b * ∏ j, zmodPow (α j) (-(i j * b j))) *
          ∏ j, zmodPow (α j) (i j * a j)) =
        (∏ j, (r j : L))⁻¹ * g b * if a = b then ∏ j, (r j : L) else 0 := by
    rw [← sum_zmodPow_mul_MD hα a b, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, mul_assoc, ← Finset.prod_mul_distrib, ← mul_assoc]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← zmodPow_add (hα j).pow_eq_one]; congr 1; ring
  simp_rw [hinner]; simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [mul_comm _ (g a), mul_assoc, inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hr j),
    mul_one]

/-- The $s$-variate discrete Fourier transform as an $L$-algebra isomorphism. -/
noncomputable def dftAlgEquivMD {α : Fin s → L} (hα : IsMultivariatePrimitiveRoot r α)
    (hr : ∀ j, (r j : L) ≠ 0) :
    MultivariateAbelianGroupAlg L r ≃ₐ[L] ((∀ j : Fin s, ZMod (r j)) → L) :=
  AlgEquiv.ofBijective
    { toFun := fun f a ↦ evalAtRootMD f α a
      map_one' := by ext a; change evalAtRootMD (AddMonoidAlgebra.single 0 1) α a = 1; simp
      map_mul' := fun f g ↦ by ext a; exact evalAtRootMD_mul (fun j ↦ (hα j).pow_eq_one) f g a
      map_zero' := by ext a; exact evalAtRootMD_zero α a
      map_add' := fun f g ↦ by ext a; exact evalAtRootMD_add f g α a
      commutes' := fun c ↦ by
        ext a; change evalAtRootMD (AddMonoidAlgebra.single 0 c) α a = c; simp }
    ⟨fun f g hfg ↦ by
      ext i; have h1 := coeff_invDftMD_dftMD hα hr f i; have h2 := coeff_invDftMD_dftMD hα hr g i
      have heq : coeffTensorMD (dftMD α f) = coeffTensorMD (dftMD α g) := by
        ext a; rw [coeffTensorMD_dftMD, coeffTensorMD_dftMD]; exact congr_fun hfg a
      rw [heq] at h1; simpa using h1.symm.trans h2,
    fun g ↦ ⟨invDftMD α g, _root_.funext fun a ↦ evalAtRootMD_invDftMD hα hr g a⟩⟩

theorem dftAlgEquivMD_def {α : Fin s → L} (hα : IsMultivariatePrimitiveRoot r α)
    (hr : ∀ j, (r j : L) ≠ 0) (f : MultivariateAbelianGroupAlg L r) (a : ∀ j, ZMod (r j)) :
    (dftAlgEquivMD hα hr) f a = evalAtRootMD f α a := (rfl)

@[simp] theorem dftAlgEquivMD_apply {α : Fin s → L} (hα : IsMultivariatePrimitiveRoot r α)
    (hr : ∀ j, (r j : L) ≠ 0) (f : MultivariateAbelianGroupAlg L r) (a : ∀ j, ZMod (r j)) :
    dftAlgEquivMD hα hr f a = evalAtRootMD f α a := (rfl)

@[simp] theorem dftAlgEquivMD_symm_apply {α : Fin s → L} (hα : IsMultivariatePrimitiveRoot r α)
    (hr : ∀ j, (r j : L) ≠ 0) (g : (∀ j, ZMod (r j)) → L) :
    (dftAlgEquivMD hα hr).symm g = invDftMD α g :=
  (dftAlgEquivMD hα hr).injective <| by
    rw [AlgEquiv.apply_symm_apply]; ext a; exact (evalAtRootMD_invDftMD hα hr g a).symm

end MultivariateDFT

section MultivariateSemisimpleCodes

/-- The $s$-dimensional hypermatrix $M(D)$ afforded by $D \subseteq \prod_j \mathbb{Z}_{r_j}$. -/
noncomputable def affordedHypermatrixMD (R : Type*) [Zero R] [One R] {s : ℕ} {r : Fin s → ℕ}
    (D : Finset (∀ j, ZMod (r j))) : (∀ j, ZMod (r j)) → R := by
  classical exact fun a ↦ if a ∈ D then 0 else 1

theorem affordedHypermatrixMD_def (R : Type*) [Zero R] [One R] {s : ℕ} {r : Fin s → ℕ}
    (D : Finset (∀ j, ZMod (r j))) :
    affordedHypermatrixMD R D = by classical exact fun a ↦ if a ∈ D then 0 else 1 := (rfl)

@[simp, grind =] theorem affordedHypermatrixMD_apply {R : Type*} [Zero R] [One R] {s : ℕ}
    {r : Fin s → ℕ} (D : Finset (∀ j, ZMod (r j))) (a : ∀ j, ZMod (r j)) :
    affordedHypermatrixMD R D a = by classical exact if a ∈ D then 0 else 1 := (rfl)

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]
variable {s : ℕ} {r : Fin s → ℕ} [∀ j, NeZero (r j)]

theorem evalAtRootMD_mul_card {α : Fin s → L} (hα : ∀ j, (α j) ^ (r j) = 1)
    (f : MultivariateAbelianGroupAlg F r) (a : ∀ j, ZMod (r j)) :
    evalAtRootMD f α (fun j ↦ a j * (Fintype.card F : ZMod (r j))) =
      (evalAtRootMD f α a) ^ Fintype.card F := by
  rw [← frobeniusCardHom_apply, evalAtRootMD_def, evalAtRootMD_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, frobeniusCardHom_algebraMap, map_prod]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [frobeniusCardHom_apply, zmodPow_pow_nat (hα j) (i j * a j) (Fintype.card F), mul_assoc]

theorem isQOrbitClosedMD_polyDefiningSetMD {α : Fin s → L} (hα : ∀ j, (α j) ^ (r j) = 1)
    (f : MultivariateAbelianGroupAlg F r) :
    IsQOrbitClosedMD (Fintype.card F) (polyDefiningSetMD α f) :=
  (isQOrbitClosedMD_iff_mul_mem _ _).mpr fun a ha ↦ mem_polyDefiningSetMD_iff.mpr <| by
    rw [evalAtRootMD_mul_card hα, mem_polyDefiningSetMD_iff.mp ha, zero_pow Fintype.card_pos.ne']

theorem isQOrbitClosedMD_definingSetMD {α : Fin s → L} (hα : ∀ j, (α j) ^ (r j) = 1)
    (C : MultivariateAbelianCode F r) : IsQOrbitClosedMD (Fintype.card F) (definingSetMD α C) :=
  (isQOrbitClosedMD_iff_mul_mem _ _).mpr fun a ha ↦ mem_definingSetMD_iff.mpr fun c hc ↦ by
    rw [evalAtRootMD_mul_card hα, (mem_definingSetMD_iff.mp ha) c hc, zero_pow Fintype.card_pos.ne']

/-- **$s$-variate Galois descent of Fourier spectra**. -/
theorem exists_evalAtRootMD_eq_of_frobenius {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    (g : (∀ j, ZMod (r j)) → L)
    (hg : ∀ a, g (fun j ↦ a j * (Fintype.card F : ZMod (r j))) = (g a) ^ Fintype.card F) :
    ∃ f : MultivariateAbelianGroupAlg F r,
      (∀ i, algebraMap F L (f.coeff i) = (invDftMD α g).coeff i) ∧
        ∀ a, evalAtRootMD f α a = g a := by
  have hr (j) : (r j : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) (hcop j)
  have hmem (i : ∀ j, ZMod (r j)) : (invDftMD α g).coeff i ∈ Set.range (algebraMap F L) := by
    rw [← pow_card_eq_self_iff_mem_range_algebraMap, ← frobeniusCardHom_apply, coeff_invDftMD,
      map_mul, map_inv₀, map_prod, map_sum, Finset.prod_congr rfl fun j _ ↦ by rw [map_natCast]]
    congr 1; let eqv := Equiv.piCongrRight fun j ↦ mulCardEquiv1D (hcop j)
    refine Fintype.sum_equiv eqv _ _ fun a ↦ ?_
    have heqv : eqv a = fun j ↦ a j * (Fintype.card F : ZMod (r j)) := by ext j; simp [eqv]
    rw [heqv, hg a, map_mul, frobeniusCardHom_apply, map_prod]; congr 1
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [frobeniusCardHom_apply, zmodPow_pow_nat (hα j).pow_eq_one (-(i j * a j)) (Fintype.card F),
        neg_mul, mul_assoc]
  choose M hM using hmem
  exact ⟨ofCoeffTensorMD M, fun i ↦ by rw [coeff_ofCoeffTensorMD, hM], fun a ↦
    (by rw [evalAtRootMD_def, evalAtRootMD_def]; simp_rw [coeff_ofCoeffTensorMD, hM]; simp :
      evalAtRootMD (ofCoeffTensorMD M) α a = evalAtRootMD (invDftMD α g) α a).trans
      (evalAtRootMD_invDftMD hα hr g a)⟩

theorem evalAtRootMD_injective {α : Fin s → L} (hα : IsMultivariatePrimitiveRoot r α)
    (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F)) :
    Function.Injective (fun f : MultivariateAbelianGroupAlg F r ↦ fun a ↦ evalAtRootMD f α a) := by
  have hr (j) : (r j : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) (hcop j)
  intro f g hfg; ext i; apply (algebraMap F L).injective
  have h1 := coeff_invDftMD_dftMD hα hr f i; have h2 := coeff_invDftMD_dftMD hα hr g i
  have heq : coeffTensorMD (dftMD α f) = coeffTensorMD (dftMD α g) := by
    ext a; rw [coeffTensorMD_dftMD, coeffTensorMD_dftMD]; exact congr_fun hfg a
  rw [heq] at h1; exact h1.symm.trans h2

variable (F) in
/-- The generating idempotent $e_D \in F(r_1, \dots, r_s)$ of a $q$-orbit closed set $D$. -/
noncomputable def idempotentOfOrbitSetMD (α : Fin s → L) (D : Finset (∀ j, ZMod (r j))) :
    MultivariateAbelianGroupAlg F r := by
  classical
  exact if h : IsMultivariatePrimitiveRoot r α ∧ (∀ j, Nat.Coprime (r j) (Fintype.card F)) ∧
      IsQOrbitClosedMD (Fintype.card F) D then
    (exists_evalAtRootMD_eq_of_frobenius (F := F) h.1 h.2.1 (affordedHypermatrixMD L D)
      (fun a ↦ by
        simp only [affordedHypermatrixMD_apply, mul_card_mem_iff_of_isQOrbitClosedMD h.2.1 h.2.2]
        split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose
  else 0

variable (F) in
theorem idempotentOfOrbitSetMD_def (α : Fin s → L) (D : Finset (∀ j, ZMod (r j))) :
    idempotentOfOrbitSetMD F α D =
      by classical exact
        if h : IsMultivariatePrimitiveRoot r α ∧ (∀ j, Nat.Coprime (r j) (Fintype.card F)) ∧
            IsQOrbitClosedMD (Fintype.card F) D then
          (exists_evalAtRootMD_eq_of_frobenius (F := F) h.1 h.2.1 (affordedHypermatrixMD L D)
            (fun a ↦ by
              simp only [affordedHypermatrixMD_apply,
                mul_card_mem_iff_of_isQOrbitClosedMD h.2.1 h.2.2]
              split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose
        else 0 := (rfl)

theorem evalAtRootMD_idempotentOfOrbitSetMD {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    {D : Finset (∀ j, ZMod (r j))} (hD : IsQOrbitClosedMD (Fintype.card F) D)
    (a : ∀ j, ZMod (r j)) :
    evalAtRootMD (idempotentOfOrbitSetMD F α D) α a = affordedHypermatrixMD L D a := by
  classical
  have h : IsMultivariatePrimitiveRoot r α ∧ (∀ j, Nat.Coprime (r j) (Fintype.card F)) ∧
      IsQOrbitClosedMD (Fintype.card F) D := ⟨hα, hcop, hD⟩
  have hspec := (exists_evalAtRootMD_eq_of_frobenius (F := F) h.1 h.2.1 (affordedHypermatrixMD L D)
    (fun a ↦ by
      simp only [affordedHypermatrixMD_apply, mul_card_mem_iff_of_isQOrbitClosedMD h.2.1 h.2.2]
      split_ifs <;> simp [zero_pow Fintype.card_pos.ne'])).choose_spec.2 a
  rw [idempotentOfOrbitSetMD_def, dite_eq_left_of_eq_true (eq_true h)]
  exact hspec

theorem dftMD_idempotentOfOrbitSetMD {α : Fin s → L} (hα : IsMultivariatePrimitiveRoot r α)
    (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F)) {D : Finset (∀ j, ZMod (r j))}
    (hD : IsQOrbitClosedMD (Fintype.card F) D) :
    coeffTensorMD (dftMD α (idempotentOfOrbitSetMD F α D)) = affordedHypermatrixMD L D := by
  ext a; rw [coeffTensorMD_dftMD, evalAtRootMD_idempotentOfOrbitSetMD hα hcop hD]

theorem isIdempotentElem_idempotentOfOrbitSetMD {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    {D : Finset (∀ j, ZMod (r j))} (hD : IsQOrbitClosedMD (Fintype.card F) D) :
    IsIdempotentElem (idempotentOfOrbitSetMD F α D) :=
  evalAtRootMD_injective (L := L) hα hcop <| _root_.funext fun a ↦ by
    dsimp only; rw [evalAtRootMD_mul (fun j ↦ (hα j).pow_eq_one),
      evalAtRootMD_idempotentOfOrbitSetMD hα hcop hD]
    classical simp only [affordedHypermatrixMD_apply]; split_ifs <;> simp

private lemma idempotentOfOrbitSetMD_mem_code {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    {D : Finset (∀ j, ZMod (r j))} (hD : IsQOrbitClosedMD (Fintype.card F) D) :
    idempotentOfOrbitSetMD F α D ∈ codeOfDefiningSetMD F α D :=
  (mem_codeOfDefiningSetMD_iff (fun j ↦ (hα j).pow_eq_one)).mpr fun a ha ↦ by
    rw [evalAtRootMD_idempotentOfOrbitSetMD hα hcop hD, affordedHypermatrixMD_apply]; simp [ha]

theorem definingSetMD_codeOfDefiningSetMD {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    {D : Finset (∀ j, ZMod (r j))} (hD : IsQOrbitClosedMD (Fintype.card F) D) :
    definingSetMD α (codeOfDefiningSetMD F α D) = D := by
  ext a; rw [mem_definingSetMD_iff]; refine ⟨fun ha ↦ ?_, fun ha c hc ↦
    ((mem_codeOfDefiningSetMD_iff (fun j ↦ (hα j).pow_eq_one)).mp hc) a ha⟩
  have he := ha (idempotentOfOrbitSetMD F α D) (idempotentOfOrbitSetMD_mem_code hα hcop hD)
  rw [evalAtRootMD_idempotentOfOrbitSetMD hα hcop hD, affordedHypermatrixMD_apply] at he
  by_contra hnot; simp [hnot] at he

theorem codeOfDefiningSetMD_definingSetMD {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    (C : MultivariateAbelianCode F r) : codeOfDefiningSetMD F α (definingSetMD α C) = C := by
  classical
  refine le_antisymm (fun f hf ↦ ?_) (fun c hc ↦
    (mem_codeOfDefiningSetMD_iff (fun j ↦ (hα j).pow_eq_one)).mpr
      fun a ha ↦ (mem_definingSetMD_iff.mp ha) c hc)
  rw [mem_codeOfDefiningSetMD_iff (fun j ↦ (hα j).pow_eq_one)] at hf
  have hex (S : Finset (∀ j, ZMod (r j))) : S ⊆ Finset.univ \ definingSetMD α C →
      ∃ e ∈ C, ∀ a ∈ S, evalAtRootMD e α a = 1 := by
    induction S using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨0, C.zero_mem, fun a ha ↦ absurd ha (Finset.notMem_empty a)⟩
    | @insert a S _ ih =>
      intro hSS
      obtain ⟨e₁, he₁C, he₁⟩ := ih (Finset.Subset.trans (Finset.subset_insert a S) hSS)
      have ha_not := (Finset.mem_sdiff.mp (hSS (Finset.mem_insert_self a S))).2
      rw [mem_definingSetMD_iff] at ha_not; push Not at ha_not; rcases ha_not with ⟨c, hcC, hca⟩
      obtain ⟨h, _, hh⟩ := exists_evalAtRootMD_eq_of_frobenius (F := F) hα hcop
        (fun x ↦ (evalAtRootMD c α x)⁻¹)
        (fun x ↦ by rw [evalAtRootMD_mul_card (fun j ↦ (hα j).pow_eq_one), inv_pow])
      obtain ⟨e₂, he₂C, he₂⟩ : ∃ e₂ ∈ C, evalAtRootMD e₂ α a = 1 :=
        ⟨h * c, C.mul_mem_left h hcC, by
          rw [evalAtRootMD_mul (fun j ↦ (hα j).pow_eq_one), hh a, inv_mul_cancel₀ hca]⟩
      refine ⟨e₁ + e₂ - e₁ * e₂, C.sub_mem (C.add_mem he₁C he₂C) (C.mul_mem_left e₁ he₂C),
        fun b hb ↦ ?_⟩
      rw [sub_eq_add_neg, ← neg_one_smul F (e₁ * e₂), evalAtRootMD_add, evalAtRootMD_add,
        evalAtRootMD_smul, evalAtRootMD_mul (fun j ↦ (hα j).pow_eq_one), map_neg, map_one]
      rcases Finset.mem_insert.mp hb with rfl | hbS
      · rw [he₂]; ring
      · rw [he₁ b hbS]; ring
  obtain ⟨e, heC, he1⟩ := hex (Finset.univ \ definingSetMD α C) (Finset.Subset.refl _)
  have hfe : f * e = f := evalAtRootMD_injective (L := L) hα hcop <| _root_.funext fun a ↦ by
    dsimp only; rw [evalAtRootMD_mul (fun j ↦ (hα j).pow_eq_one)]
    by_cases ha : a ∈ definingSetMD α C
    · rw [hf a ha, zero_mul]
    · rw [he1 a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩), mul_one]
  rw [← hfe]; exact C.mul_mem_left f heC

private lemma finrank_codeOfDefiningSetMD_le {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    (D : Finset (∀ j, ZMod (r j))) : Module.finrank F (codeOfDefiningSetMD F α D) ≤ Dᶜ.card := by
  classical
  have hr (j) : (r j : L) ≠ 0 := natCast_ne_zero_of_coprime_card (F := F) (hcop j)
  set C := codeOfDefiningSetMD F α D; let b := Module.finBasis F C
  let T : C →ₗ[F] ((∀ j, ZMod (r j)) → F) :=
    (coeffTensorMDLinearEquiv (R := F) (r := r)).toLinearMap.comp (C.restrictScalars F).subtype
  have hv : LinearIndependent F (T ∘ b) := b.linearIndependent.map' T (LinearMap.ker_eq_bot.mpr <|
    (coeffTensorMDLinearEquiv (R := F) (r := r)).injective.comp Subtype.val_injective)
  let E :=
    (coeffTensorMDLinearEquiv (R := L) (r := r)).symm.trans (dftAlgEquivMD hα hr).toLinearEquiv
  let w : Fin (Module.finrank F C) → (∀ j, ZMod (r j)) → L := fun j a ↦ evalAtRootMD (b j).1 α a
  have hw : LinearIndependent L w :=
    (by ext j a; change evalAtRootMD (b j).1 α a = dftAlgEquivMD hα hr
          ((coeffTensorMDLinearEquiv (R := L) (r := r)).symm
            (algebraMap F L ∘ coeffTensorMDLinearEquiv (b j).1)) a
        rw [dftAlgEquivMD_apply, coeffTensorMDLinearEquiv_symm_apply,
          coeffTensorMDLinearEquiv_apply, evalAtRootMD_def, evalAtRootMD_def]; simp :
      w = E ∘ (fun j ↦ algebraMap F L ∘ (T ∘ b) j)) ▸
      ((linearIndependent_algebraMap_comp_iff (R := F) (S := L)).mpr hv).map' E.toLinearMap E.ker
  let extL : (↥Dᶜ → L) →ₗ[L] ((∀ j, ZMod (r j)) → L) :=
    { toFun := fun f a ↦ if h : a ∈ Dᶜ then f ⟨a, h⟩ else 0
      map_add' := fun _ _ ↦ by ext a; dsimp; split_ifs <;> simp
      map_smul' := fun _ _ ↦ by ext a; dsimp; split_ifs <;> simp }
  have hcomp : extL ∘ (fun j (x : ↥Dᶜ) ↦ w j x.1) = w := by
    ext j a; change (if h : a ∈ Dᶜ then w j a else 0) = w j a
    split_ifs with h
    · rfl
    · rw [Finset.mem_compl, not_not] at h
      exact (((mem_codeOfDefiningSetMD_iff (fun k ↦ (hα k).pow_eq_one)).mp (b j).2) a h).symm
  have hle := ((hcomp ▸ hw).of_comp extL).fintype_card_le_finrank
  rwa [Fintype.card_fin, Module.finrank_pi, Fintype.card_coe] at hle

/-- Exact dimension formula for a semisimple $s$-variate abelian code:
$\dim_F(C) = |(\mathcal{D}_{\hat\alpha}(C))^c| = \left(\prod_j r_j\right) -
|\mathcal{D}_{\hat\alpha}(C)|$. -/
theorem finrank_multivariateAbelianCode {α : Fin s → L}
    (hα : IsMultivariatePrimitiveRoot r α) (hcop : ∀ j, Nat.Coprime (r j) (Fintype.card F))
    (C : MultivariateAbelianCode F r) :
    Module.finrank F C = (definingSetMD α C)ᶜ.card ∧
      Module.finrank F C = (∏ j : Fin s, r j) - (definingSetMD α C).card := by
  set D := definingSetMD α C
  have hD := isQOrbitClosedMD_definingSetMD (fun j ↦ (hα j).pow_eq_one) C
  have hDc := isQOrbitClosedMD_compl hcop hD
  set C₁ := codeOfDefiningSetMD F α D; set C₂ := codeOfDefiningSetMD F α Dᶜ
  have hle1 : Module.finrank F (C₁.restrictScalars F) ≤ Dᶜ.card :=
    finrank_codeOfDefiningSetMD_le hα hcop D
  have hle2 : Module.finrank F (C₂.restrictScalars F) ≤ D.card := by
    change Module.finrank F (codeOfDefiningSetMD F α Dᶜ) ≤ D.card
    simpa using finrank_codeOfDefiningSetMD_le hα hcop Dᶜ
  have hsup : C₁.restrictScalars F ⊔ C₂.restrictScalars F = ⊤ :=
    Submodule.eq_top_iff'.mpr fun x ↦ by
    let e₁ := idempotentOfOrbitSetMD F α D; let e₂ := idempotentOfOrbitSetMD F α Dᶜ
    have he12 : e₁ + e₂ = 1 := evalAtRootMD_injective (L := L) hα hcop <| _root_.funext fun a ↦ by
      change evalAtRootMD (e₁ + e₂) α a = evalAtRootMD (AddMonoidAlgebra.single 0 1) α a
      rw [evalAtRootMD_add, evalAtRootMD_idempotentOfOrbitSetMD hα hcop hD,
        evalAtRootMD_idempotentOfOrbitSetMD hα hcop hDc]
      simp only [affordedHypermatrixMD_apply, Finset.mem_compl, evalAtRootMD_single, map_one,
        Pi.zero_apply, zero_mul, zmodPow_zero, Finset.prod_const_one, mul_one]
      by_cases ha : a ∈ definingSetMD α C <;> simp [ha]
    have hx : x * e₁ + x * e₂ = x := by rw [← mul_add, he12, mul_one]
    exact hx ▸ Submodule.add_mem_sup
      (C₁.mul_mem_left x (idempotentOfOrbitSetMD_mem_code hα hcop hD))
      (C₂.mul_mem_left x (idempotentOfOrbitSetMD_mem_code hα hcop hDc))
  have hinf : C₁.restrictScalars F ⊓ C₂.restrictScalars F = ⊥ :=
    (Submodule.eq_bot_iff _).mpr fun x hx ↦ evalAtRootMD_injective (L := L) hα hcop <|
      _root_.funext fun a ↦ by
        rcases Submodule.mem_inf.mp hx with ⟨hx1, hx2⟩; dsimp only; rw [evalAtRootMD_zero]
        by_cases ha : a ∈ D
        · exact ((mem_codeOfDefiningSetMD_iff (fun j ↦ (hα j).pow_eq_one)).mp hx1) a ha
        · exact ((mem_codeOfDefiningSetMD_iff (fun j ↦ (hα j).pow_eq_one)).mp hx2) a
            (Finset.mem_compl.mpr ha)
  have hsum :=
    Submodule.finrank_sup_add_finrank_inf_eq (C₁.restrictScalars F) (C₂.restrictScalars F)
  have htop : Module.finrank F (MultivariateAbelianGroupAlg F r) = ∏ j, r j := by
    rw [(coeffTensorMDLinearEquiv (R := F) (r := r)).finrank_eq, Module.finrank_pi, Fintype.card_pi]
    simp [ZMod.card]
  rw [hsup, hinf, finrank_top, finrank_bot, add_zero, htop] at hsum
  have hcard : Dᶜ.card + D.card = ∏ j, r j := by
    rw [Finset.card_compl_add_card, Fintype.card_pi]; simp [ZMod.card]
  have hfin1 : Module.finrank F C = Dᶜ.card := by
    rw [← codeOfDefiningSetMD_definingSetMD hα hcop C]
    change Module.finrank F (C₁.restrictScalars F) = Dᶜ.card; omega
  exact ⟨hfin1, by omega⟩

end MultivariateSemisimpleCodes

/-! ### Exact bridges for $s = 1$ (`CyclicGroupAlg`) and $s = 2$ (`AbelianGroupAlg`) -/

section MultivariateBridges

private theorem coeff_domCongr {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] (e : M ≃+ N) (f : AddMonoidAlgebra R M) (n : N) :
    (AddMonoidAlgebra.domCongr R R e f).coeff n = f.coeff (e.symm n) := by
  classical
  induction f using AddMonoidAlgebra.induction_on with
  | of m =>
    rw [AddMonoidAlgebra.of_apply, toAdd_ofAdd, AddMonoidAlgebra.domCongr_single,
      AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : e m = n
    · simp [e.eq_symm_apply.mpr h]
    · simp [h, show m ≠ e.symm n from fun hm ↦ h (e.eq_symm_apply.mp hm)]
  | add x y ihx ihy => simp [AddMonoidAlgebra.coeff_add, ihx, ihy]
  | smul r x ih => simp [AddMonoidAlgebra.coeff_smul, ih]

/-- Canonical additive equivalence `(∀ j : Fin 1, ZMod (r j)) ≃+ ZMod (r 0)`. -/
def fin1ZModAddEquiv (r : Fin 1 → ℕ) : (∀ j : Fin 1, ZMod (r j)) ≃+ ZMod (r 0) where
  toFun f := f 0
  invFun x j := Fin.cases x (fun k ↦ Fin.elim0 k) j
  left_inv f := by ext j; fin_cases j; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem fin1ZModAddEquiv_def (r : Fin 1 → ℕ) (f : ∀ j : Fin 1, ZMod (r j)) :
    fin1ZModAddEquiv r f = f 0 := (rfl)

@[simp] theorem fin1ZModAddEquiv_symm_apply_zero (r : Fin 1 → ℕ) (x : ZMod (r 0)) :
    (fin1ZModAddEquiv r).symm x 0 = x := (rfl)

/-- Canonical `R`-algebra isomorphism `MultivariateAbelianGroupAlg R r ≃ₐ[R] CyclicGroupAlg R (r 0)`
for `r : Fin 1 → ℕ`. -/
noncomputable def multivariateAlgFin1Equiv (R : Type*) [CommSemiring R] (r : Fin 1 → ℕ) :
    MultivariateAbelianGroupAlg R r ≃ₐ[R] CyclicGroupAlg R (r 0) :=
  AddMonoidAlgebra.domCongr R R (fin1ZModAddEquiv r)

theorem multivariateAlgFin1Equiv_def (R : Type*) [CommSemiring R] (r : Fin 1 → ℕ) :
    multivariateAlgFin1Equiv R r = AddMonoidAlgebra.domCongr R R (fin1ZModAddEquiv r) := (rfl)

theorem coeff_multivariateAlgFin1Equiv {R : Type*} [CommSemiring R] {r : Fin 1 → ℕ}
    (f : MultivariateAbelianGroupAlg R r) (x : ZMod (r 0)) :
    (multivariateAlgFin1Equiv R r f).coeff x = f.coeff ((fin1ZModAddEquiv r).symm x) := by
  rw [multivariateAlgFin1Equiv_def]
  exact coeff_domCongr (fin1ZModAddEquiv r) f x

theorem evalAtRootMD_fin1_eq_evalAtRoot1D {F L : Type*} [CommRing F] [Field L] [Algebra F L]
    {r : Fin 1 → ℕ} [∀ j, NeZero (r j)] (f : MultivariateAbelianGroupAlg F r)
    (α : Fin 1 → L) (a : ∀ j : Fin 1, ZMod (r j)) :
    evalAtRootMD f α a = evalAtRoot1D (multivariateAlgFin1Equiv F r f) (α 0) (a 0) := by
  rw [evalAtRootMD_def, evalAtRoot1D_def]
  refine Fintype.sum_equiv (fin1ZModAddEquiv r).toEquiv _ _ fun i ↦ ?_
  have hcoe : (fin1ZModAddEquiv r).toEquiv i = fin1ZModAddEquiv r i := rfl
  rw [hcoe, coeff_multivariateAlgFin1Equiv, AddEquiv.symm_apply_apply, Fin.prod_univ_one,
    fin1ZModAddEquiv_def]

theorem qOrbitMD_fin1_eq {r : Fin 1 → ℕ} [∀ j, NeZero (r j)] (q : ℕ)
    (a : ∀ j : Fin 1, ZMod (r j)) :
    (qOrbitMD q a).image (fin1ZModAddEquiv r) = qOrbit1D q (a 0) := by
  ext y; rw [Finset.mem_image, mem_qOrbit1D_iff]; constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_qOrbitMD_iff.mp hx with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨fun j ↦ a j * (q : ZMod (r j)) ^ i, mem_qOrbitMD_iff.mpr ⟨i, rfl⟩, rfl⟩

theorem definingSetMD_fin1_eq {F L : Type*} [CommRing F] [Field L] [Algebra F L]
    {r : Fin 1 → ℕ} [∀ j, NeZero (r j)] (α : Fin 1 → L) (C : MultivariateAbelianCode F r) :
    (definingSetMD α C).image (fin1ZModAddEquiv r) =
      definingSet1D (α 0) (C.map (multivariateAlgFin1Equiv F r).toRingHom) := by
  ext y; rw [Finset.mem_image, mem_definingSet1D_iff]; constructor
  · rintro ⟨a, ha, rfl⟩ g hg
    rcases (Ideal.mem_map_iff_of_surjective _ (multivariateAlgFin1Equiv F r).surjective).mp hg with
      ⟨c, hc, rfl⟩
    change evalAtRoot1D (multivariateAlgFin1Equiv F r c) (α 0) (a 0) = 0
    rw [← evalAtRootMD_fin1_eq_evalAtRoot1D]
    exact (mem_definingSetMD_iff.mp ha) c hc
  · intro hy
    refine ⟨(fin1ZModAddEquiv r).symm y, mem_definingSetMD_iff.mpr fun c hc ↦ ?_,
      (fin1ZModAddEquiv r).apply_symm_apply y⟩
    rw [evalAtRootMD_fin1_eq_evalAtRoot1D, fin1ZModAddEquiv_symm_apply_zero]
    exact hy (multivariateAlgFin1Equiv F r c) (Ideal.mem_map_of_mem _ hc)

/-- Canonical additive equivalence `(∀ j : Fin 2, ZMod (r j)) ≃+ ZMod (r 0) × ZMod (r 1)`. -/
def fin2ZModAddEquiv (r : Fin 2 → ℕ) : (∀ j : Fin 2, ZMod (r j)) ≃+ ZMod (r 0) × ZMod (r 1) where
  toFun f := (f 0, f 1)
  invFun p j := Fin.cases p.1 (Fin.cases p.2 (fun k ↦ Fin.elim0 k)) j
  left_inv f := by ext j; fin_cases j <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := by ext <;> rfl

theorem fin2ZModAddEquiv_def (r : Fin 2 → ℕ) (f : ∀ j : Fin 2, ZMod (r j)) :
    fin2ZModAddEquiv r f = (f 0, f 1) := (rfl)

@[simp] theorem fin2ZModAddEquiv_symm_apply_zero (r : Fin 2 → ℕ) (p : ZMod (r 0) × ZMod (r 1)) :
    (fin2ZModAddEquiv r).symm p 0 = p.1 := (rfl)

@[simp] theorem fin2ZModAddEquiv_symm_apply_one (r : Fin 2 → ℕ) (p : ZMod (r 0) × ZMod (r 1)) :
    (fin2ZModAddEquiv r).symm p 1 = p.2 := (rfl)

/-- Canonical `R`-algebra isomorphism
`MultivariateAbelianGroupAlg R r ≃ₐ[R] AbelianGroupAlg R (r 0) (r 1)` for `r : Fin 2 → ℕ`. -/
noncomputable def multivariateAlgFin2Equiv (R : Type*) [CommSemiring R] (r : Fin 2 → ℕ) :
    MultivariateAbelianGroupAlg R r ≃ₐ[R] AbelianGroupAlg R (r 0) (r 1) :=
  AddMonoidAlgebra.domCongr R R (fin2ZModAddEquiv r)

theorem multivariateAlgFin2Equiv_def (R : Type*) [CommSemiring R] (r : Fin 2 → ℕ) :
    multivariateAlgFin2Equiv R r = AddMonoidAlgebra.domCongr R R (fin2ZModAddEquiv r) := (rfl)

theorem coeff_multivariateAlgFin2Equiv {R : Type*} [CommSemiring R] {r : Fin 2 → ℕ}
    (f : MultivariateAbelianGroupAlg R r) (p : ZMod (r 0) × ZMod (r 1)) :
    (multivariateAlgFin2Equiv R r f).coeff p = f.coeff ((fin2ZModAddEquiv r).symm p) := by
  rw [multivariateAlgFin2Equiv_def]
  exact coeff_domCongr (fin2ZModAddEquiv r) f p

theorem evalAtRootMD_fin2_eq_evalAtRoot2D {F L : Type*} [CommRing F] [Field L] [Algebra F L]
    {r : Fin 2 → ℕ} [∀ j, NeZero (r j)] (f : MultivariateAbelianGroupAlg F r)
    (α : Fin 2 → L) (a : ∀ j : Fin 2, ZMod (r j)) :
    evalAtRootMD f α a =
      evalAtRoot2D (multivariateAlgFin2Equiv F r f) (α 0, α 1) (a 0, a 1) := by
  rw [evalAtRootMD_def, evalAtRoot2D_def]
  refine Fintype.sum_equiv (fin2ZModAddEquiv r).toEquiv _ _ fun i ↦ ?_
  have hcoe : (fin2ZModAddEquiv r).toEquiv i = fin2ZModAddEquiv r i := rfl
  rw [hcoe, coeff_multivariateAlgFin2Equiv, AddEquiv.symm_apply_apply, Fin.prod_univ_two,
    fin2ZModAddEquiv_def, mul_assoc]

theorem qOrbitMD_fin2_eq {r : Fin 2 → ℕ} [∀ j, NeZero (r j)] (q : ℕ)
    (a : ∀ j : Fin 2, ZMod (r j)) :
    (qOrbitMD q a).image (fin2ZModAddEquiv r) = qOrbit2D q (a 0, a 1) := by
  ext p; rw [Finset.mem_image, mem_qOrbit2D_iff]; constructor
  · rintro ⟨x, hx, rfl⟩
    rcases mem_qOrbitMD_iff.mp hx with ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    refine ⟨fun j ↦ a j * (q : ZMod (r j)) ^ i, mem_qOrbitMD_iff.mpr ⟨i, rfl⟩, rfl⟩

theorem definingSetMD_fin2_eq {F L : Type*} [CommRing F] [Field L] [Algebra F L]
    {r : Fin 2 → ℕ} [∀ j, NeZero (r j)]
    (α : Fin 2 → L) (C : MultivariateAbelianCode F r) :
    (definingSetMD α C).image (fin2ZModAddEquiv r) =
      definingSet2D (α 0, α 1) (C.map (multivariateAlgFin2Equiv F r).toRingHom) := by
  ext p; rw [Finset.mem_image, mem_definingSet2D_iff]; constructor
  · rintro ⟨a, ha, rfl⟩ g hg
    rcases (Ideal.mem_map_iff_of_surjective _ (multivariateAlgFin2Equiv F r).surjective).mp hg with
      ⟨c, hc, rfl⟩
    change evalAtRoot2D (multivariateAlgFin2Equiv F r c) (α 0, α 1) (a 0, a 1) = 0
    rw [← evalAtRootMD_fin2_eq_evalAtRoot2D]
    exact (mem_definingSetMD_iff.mp ha) c hc
  · intro hp
    refine ⟨(fin2ZModAddEquiv r).symm p, mem_definingSetMD_iff.mpr fun c hc ↦ ?_,
      (fin2ZModAddEquiv r).apply_symm_apply p⟩
    rw [evalAtRootMD_fin2_eq_evalAtRoot2D, fin2ZModAddEquiv_symm_apply_zero,
      fin2ZModAddEquiv_symm_apply_one]
    exact hp (multivariateAlgFin2Equiv F r c) (Ideal.mem_map_of_mem _ hc)

theorem map_codeOfDefiningSetMD_fin2 {F L : Type*} [Field F] [Field L] [Algebra F L]
    {r : Fin 2 → ℕ} [∀ j, NeZero (r j)]
    {α : Fin 2 → L} (hα₀ : (α 0) ^ (r 0) = 1) (hα₁ : (α 1) ^ (r 1) = 1)
    (D : Finset (∀ j : Fin 2, ZMod (r j))) :
    (codeOfDefiningSetMD F α D).map (multivariateAlgFin2Equiv F r).toRingHom =
      codeOfDefiningSet2D F (α 0, α 1) (D.image (fin2ZModAddEquiv r)) := by
  have hα : ∀ j : Fin 2, (α j) ^ (r j) = 1 := fun j ↦ by fin_cases j <;> assumption
  ext g
  rw [Ideal.mem_map_iff_of_surjective (multivariateAlgFin2Equiv F r).toRingHom
    (multivariateAlgFin2Equiv F r).surjective, mem_codeOfDefiningSet2D_iff hα₀ hα₁]
  constructor
  · rintro ⟨c, hc, rfl⟩ p hp
    rcases Finset.mem_image.mp hp with ⟨a, ha, rfl⟩
    change evalAtRoot2D (multivariateAlgFin2Equiv F r c) (α 0, α 1) (a 0, a 1) = 0
    rw [← evalAtRootMD_fin2_eq_evalAtRoot2D]
    exact (mem_codeOfDefiningSetMD_iff hα).mp hc a ha
  · intro hg
    refine ⟨(multivariateAlgFin2Equiv F r).symm g, (mem_codeOfDefiningSetMD_iff hα).mpr ?_,
      by simp⟩
    intro a ha
    rw [evalAtRootMD_fin2_eq_evalAtRoot2D, AlgEquiv.apply_symm_apply]
    exact hg (fin2ZModAddEquiv r a) (Finset.mem_image_of_mem _ ha)

end MultivariateBridges

end Papers.arxiv_2402_04295
