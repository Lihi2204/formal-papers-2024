module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanu Bera, Sugata Mandal, Soumendu Nandy,
   "Quantum Heisenberg Enveloping Algebra", arXiv:2402.03793, https://arxiv.org/abs/2402.03793.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.MinimalDegree
public import PaperLib.Algebra.PolynomialIdentity.Posner
public import PaperLib.Algebra.QuantumGroup.QuantumAffineSpace.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2402_03793.Defs
public import Papers.arxiv_2402_03793.MaxOrder
public import Papers.arxiv_2402_03793.QuotientsAndPI
public import Papers.arxiv_2402_03793.SimpleModuleHelpers
public import Papers.arxiv_2402_03793.SimpleModules

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# PI Degree of $\mathcal{H}_{p,q}$ and Associated Quantum Affine Space $\mathcal{O}_\Lambda(k^3)$

Formalizes Section 3 (Steps 1–3, Eqs. (3.1) and (3.3), Theorem 3.1) of Bera, Mandal, and Nandy
(*Quantum Heisenberg Enveloping Algebras at roots of unity*, `arXiv:2402.03793v1`) under standard
Lean axioms: Step 1 (`qhSecondDeriv_qhSecondTwist`, `qhLambda`, `quantumAffineSpace_qhLambda_*`),
Step 2 (`qhSkewExponentMatrix*`, `qhInvariantFactor*`), and Step 3 (`qaBaseChangeAlgEquiv`,
`qhBaseChangeAlgEquiv`, `quantumAffineSpace_qhLambda_piDegree*`, `qh_piDegree_eq*`).
-/

public noncomputable section
namespace Papers.arxiv_2402_03793
open scoped TensorProduct
open Algebra.TensorProduct (tmul_mul_tmul)
open TensorProduct (smul_tmul smul_tmul' tmul_sub)
open IsPrimeRing (PosnerQuotient centerNonZero)
open OreLocalization (numeratorRingHom)
open MulOpposite (op)
open QuantumAffineSpace (basis gen coeff mulFactor mulFactor_def basis_mul_basis gen_pow
  gen_def gen_mul_gen_of_lt eq_sum_toFinsupp basis_eq_list_prod lift_gen algHom_ext coeff_def
  mul_def)

/-! ### 1. Step 1: $(pq)$-skew derivation condition and $\mathcal{O}_\Lambda(k^3)$ -/
section Step1

/-- On $R = k[z][x; \alpha]$, $\delta(\beta(r)) = p q \, \beta(\delta(r))$ for all $r \in R$. -/
theorem qhSecondDeriv_qhSecondTwist {k : Type*} [Field k] {p q : k} (hp : p ≠ 0) (hq : q ≠ 0)
    (r : qhZXSubalg k p) : qhSecondDeriv hp hq (qhSecondTwist hp hq r) =
      (p * q) • qhSecondTwist hp hq (qhSecondDeriv hp hq r) := by
  induction r using TauCeti.OreExtension.induction_on_mul with
  | C f => simp | add _ _ h₁ h₂ => simp only [map_add, smul_add, h₁, h₂]
  | X => rw [qhSecondTwist_X, map_smul, qhSecondDeriv_X, qhSecondTwist_z, smul_smul,
      show (p * q) * p⁻¹ = q by field_simp [hp]]
  | mul _ _ h₁ h₂ => rw [map_mul, TauCeti.SigmaDerivation.leibniz, h₁, h₂,
      TauCeti.SigmaDerivation.leibniz, map_add, map_mul, map_mul, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc, smul_add]

/-- The $3 \times 3$ parameter matrix $\Lambda$ associated with $\mathcal{H}_{p,q}$ in Step 1. -/
def qhLambda (k : Type*) [Field k] (p q : k) : Matrix (Fin 3) (Fin 3) k :=
  ![![1, p⁻¹, p], ![p, 1, q⁻¹], ![p⁻¹, q, 1]]

/-- Definitional unfolding of `qhLambda`. -/
theorem qhLambda_def (k : Type*) [Field k] (p q : k) :
    qhLambda k p q = ![![1, p⁻¹, p], ![p, 1, q⁻¹], ![p⁻¹, q, 1]] := by rfl

/-- Entrywise evaluation of `qhLambda`. -/
@[simp] theorem qhLambda_apply (k : Type*) [Field k] (p q : k) (i j : Fin 3) :
    qhLambda k p q i j = ![![1, p⁻¹, p], ![p, 1, q⁻¹], ![p⁻¹, q, 1]] i j := by rfl

/-- For $p \ne 0$ and $q \ne 0$, `qhLambda k p q` is multiplicatively antisymmetric. -/
theorem qhLambda_isMultAntisymmetric {k : Type*} [Field k] {p q : k} (hp : p ≠ 0) (hq : q ≠ 0) :
    (qhLambda k p q).IsMultAntisymmetric :=
  ⟨fun i ↦ by fin_cases i <;> simp [qhLambda_apply],
   fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [qhLambda_apply, hp, hq]⟩

private lemma qa_mulFactor_fin3 {R : Type*} [CommSemiring R] (Λ : Matrix (Fin 3) (Fin 3) R)
    (α β : Fin 3 → ℕ) : mulFactor Λ α β =
      Λ 0 1 ^ (α 1 * β 0) * Λ 0 2 ^ (α 2 * β 0) * Λ 1 2 ^ (α 2 * β 1) := by
  rw [mulFactor_def, Fin.prod_univ_three,
    show Finset.univ.filter ((0 : Fin 3) < ·) = {1, 2} by decide,
    show Finset.univ.filter ((1 : Fin 3) < ·) = {2} by decide,
    show Finset.univ.filter ((2 : Fin 3) < ·) = ∅ by decide]
  simp [Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2), mul_assoc]
private lemma qa_basis_eq_prod {R : Type*} [CommSemiring R] {q : Matrix (Fin 3) (Fin 3) R}
    (α : Fin 3 → ℕ) : basis (q := q) α = gen 0 ^ α 0 * gen 1 ^ α 1 * gen 2 ^ α 2 := by
  rw [basis_eq_list_prod, show List.finRange 3 = [0, 1, 2] by decide]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
private lemma qa_isDomain_of_isMultAntisymmetric {k : Type*} [Field k]
    {Λ : Matrix (Fin 3) (Fin 3) k} (hΛ : Λ.IsMultAntisymmetric) :
    IsDomain (QuantumAffineSpace Λ) := by
  classical
  let lex (α : Fin 3 → ℕ) : ℕ ×ₗ ℕ ×ₗ ℕ := toLex (α 0, toLex (α 1, α 2))
  have hlt {α₁ α₂ β₁ β₂ : Fin 3 → ℕ} (hα : lex α₁ ≤ lex α₂) (hβ : lex β₁ ≤ lex β₂)
      (h : α₁ ≠ α₂ ∨ β₁ ≠ β₂) : lex (α₁ + β₁) < lex (α₂ + β₂) := by
    simp only [lex, Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, Pi.add_apply] at hα hβ ⊢
    have hne {u v : Fin 3 → ℕ} (huv : u ≠ v) : ¬(u 0 = v 0 ∧ u 1 = v 1 ∧ u 2 = v 2) :=
      fun ⟨h0, h1, h2⟩ ↦ huv (funext fun i ↦ by fin_cases i <;> assumption)
    rcases eq_or_ne α₁ α₂ with rfl | h1 <;>
      [have := hne (h.resolve_left (not_not.mpr rfl)); have := hne h1] <;> omega
  suffices NoZeroDivisors (QuantumAffineSpace Λ) from NoZeroDivisors.to_isDomain _
  refine ⟨fun {f g} h0 ↦ by_contra fun hfg ↦ ?_⟩; obtain ⟨hf, hg⟩ := not_or.mp hfg
  have hne (u : QuantumAffineSpace Λ) (hu : u ≠ 0) :=
    (Finsupp.support_nonempty_iff.mpr fun h ↦ hu (QuantumAffineSpace.ext h)).image lex
  obtain ⟨α₀, hα₀, hαm⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne f hf))
  obtain ⟨β₀, hβ₀, hβm⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hne g hg))
  have huniq : ∀ α ∈ f.toFinsupp.support, ∀ β ∈ g.toFinsupp.support, α + β = α₀ + β₀ →
      α = α₀ ∧ β = β₀ := fun α hα β hβ heq ↦ by_contra fun hn ↦ ne_of_lt (hlt
    (hαm.symm ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem _ hα)) (hβm.symm ▸
      Finset.le_max' _ _ (Finset.mem_image_of_mem _ hβ)) (not_and_or.mp hn)) (congrArg lex heq)
  have hcoeff : coeff (α₀ + β₀) (f * g) =
      f.toFinsupp α₀ * g.toFinsupp β₀ * mulFactor Λ α₀ β₀ := by
    rw [coeff_def, mul_def]; simp only [Finsupp.sum_apply]; simp only [Finsupp.sum]
    exact (Finset.sum_eq_single α₀ (fun α hα ha ↦ Finset.sum_eq_zero fun β hβ ↦
      Finsupp.single_eq_of_ne (fun h ↦ ha (huniq α hα β hβ h.symm).1)) (absurd hα₀)).trans
      (Finset.sum_eq_single β₀ (fun β _ hb ↦ Finsupp.single_eq_of_ne
        (fun h ↦ hb (add_left_cancel h.symm))) (absurd hβ₀)) |>.trans (by simp)
  exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp hα₀) (Finsupp.mem_support_iff.mp
    hβ₀)) ((qa_mulFactor_fin3 Λ α₀ β₀).symm ▸ mul_ne_zero (mul_ne_zero (pow_ne_zero _
      (hΛ.ne_zero 0 1)) (pow_ne_zero _ (hΛ.ne_zero 0 2))) (pow_ne_zero _ (hΛ.ne_zero 1 2)))
    (by rw [← hcoeff, h0, map_zero])

/-- For $p \ne 0$ and $q \ne 0$, `QuantumAffineSpace (qhLambda k p q)` is a domain. -/
theorem quantumAffineSpace_qhLambda_isDomain {k : Type*} [Field k] {p q : k}
    (hp : p ≠ 0) (hq : q ≠ 0) : IsDomain (QuantumAffineSpace (qhLambda k p q)) :=
  qa_isDomain_of_isMultAntisymmetric (qhLambda_isMultAntisymmetric hp hq)

/-- For $p \ne 0$ and $q \ne 0$, `QuantumAffineSpace (qhLambda k p q)` is a prime ring. -/
theorem quantumAffineSpace_qhLambda_isPrimeRing {k : Type*} [Field k] {p q : k}
    (hp : p ≠ 0) (hq : q ≠ 0) : IsPrimeRing (QuantumAffineSpace (qhLambda k p q)) :=
  @isPrimeRing_of_isDomain _ _ (quantumAffineSpace_qhLambda_isDomain hp hq)

/-- `QuantumAffineSpace (qhLambda k p q)` is a finitely generated $k$-algebra. -/
theorem quantumAffineSpace_qhLambda_finiteType {k : Type*} [Field k] (p q : k) :
    Algebra.FiniteType k (QuantumAffineSpace (qhLambda k p q)) := by
  classical
  refine ⟨⟨Finset.univ.image (gen (q := qhLambda k p q)), eq_top_iff.mpr fun f _ ↦ ?_⟩⟩
  rw [eq_sum_toFinsupp f, Finsupp.sum]
  exact Subalgebra.sum_mem _ fun α _ ↦ Subalgebra.smul_mem _
    ((basis_eq_list_prod (q := qhLambda k p q) α) ▸ Subalgebra.list_prod_mem _ fun u hu ↦
      let ⟨i, _, hi⟩ := List.mem_map.mp hu
      hi ▸ Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _) _

private lemma qa_gen_pow_mem_center {k : Type*} [Field k] {Λ : Matrix (Fin 3) (Fin 3) k} {l : ℕ}
    (hΛ : ∀ i j, Λ i j ^ l = 1) (i : Fin 3) :
    (gen (q := Λ) i) ^ l ∈ Subalgebra.center k (QuantumAffineSpace Λ) := by
  rw [Subalgebra.mem_center_iff]; intro w
  rw [eq_sum_toFinsupp w, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, gen_pow, basis_mul_basis, basis_mul_basis,
    show mulFactor Λ β (Pi.single i l) = 1 by rw [qa_mulFactor_fin3]; fin_cases i <;>
      simp [mul_comm _ l, pow_mul, hΛ], show mulFactor Λ (Pi.single i l) β = 1 by
      rw [qa_mulFactor_fin3]; fin_cases i <;> simp [pow_mul, hΛ], one_smul, one_smul, add_comm]
private lemma qhLambda_pow_eq_one {k : Type*} [Field k] {p q : k} {l : ℕ}
    (hlp : p ^ l = 1) (hlq : q ^ l = 1) (i j : Fin 3) : qhLambda k p q i j ^ l = 1 := by
  fin_cases i <;> fin_cases j <;> simp [qhLambda_apply, hlp, hlq, inv_pow]
private lemma qa_basis_split_mod {k : Type*} [Field k] {p q : k} {l : ℕ}
    (hlp : p ^ l = 1) (hlq : q ^ l = 1) (α : Fin 3 → ℕ) :
    basis (q := qhLambda k p q) α = (gen 0 ^ l) ^ (α 0 / l) * (gen 1 ^ l) ^ (α 1 / l) *
      (gen 2 ^ l) ^ (α 2 / l) * basis ![α 0 % l, α 1 % l, α 2 % l] := by
  rw [show (gen (q := qhLambda k p q) 0 ^ l) ^ (α 0 / l) * (gen 1 ^ l) ^ (α 1 / l) *
      (gen 2 ^ l) ^ (α 2 / l) = basis ![l * (α 0 / l), l * (α 1 / l), l * (α 2 / l)] by
    rw [qa_basis_eq_prod]; simp [pow_mul], basis_mul_basis, qa_mulFactor_fin3]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, pow_mul,
    qhLambda_pow_eq_one hlp hlq, one_pow, mul_one, one_smul]
  congr 1; funext i; fin_cases i <;> simp [Nat.div_add_mod]

/-- When $p, q \in k^\times$ are roots of unity, `QuantumAffineSpace (qhLambda k p q)` is PI. -/
theorem quantumAffineSpace_qhLambda_isPI {k : Type*} [Field k] {p q : k}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpfin : IsOfFinOrder p) (hqfin : IsOfFinOrder q) :
    Algebra.IsPI k (QuantumAffineSpace (qhLambda k p q)) := by
  classical
  let _ := hp; let _ := hq
  obtain ⟨m, hm₀, hpm⟩ := isOfFinOrder_iff_pow_eq_one.mp hpfin
  obtain ⟨n, hn₀, hqn⟩ := isOfFinOrder_iff_pow_eq_one.mp hqfin
  let l := m * n; have hl₀ := Nat.mul_pos hm₀ hn₀
  have hlp : p ^ l = 1 := by rw [pow_mul, hpm, one_pow]
  have hlq : q ^ l = 1 := by rw [pow_mul', hqn, one_pow]
  let A := QuantumAffineSpace (qhLambda k p q)
  let C : Subring A :=
    Subring.closure (Set.range (algebraMap k A) ∪ {gen 0 ^ l, gen 1 ^ l, gen 2 ^ l})
  let xC (i : Fin 3) : C :=
    ⟨gen i ^ l, Subring.subset_closure (Or.inr (by fin_cases i <;> simp))⟩
  have _ : Module.Finite C A := ⟨⟨Finset.image (fun t : Fin l × Fin l × Fin l ↦
      basis ![t.1.1, t.2.1.1, t.2.2.1]) Finset.univ, eq_top_iff.mpr fun w _ ↦ by
    rw [eq_sum_toFinsupp w, Finsupp.sum]; refine Submodule.sum_mem _ fun α _ ↦ ?_
    let cC : C := ⟨algebraMap k A (w.toFinsupp α), Subring.subset_closure (Or.inl ⟨_, rfl⟩)⟩ *
      xC 0 ^ (α 0 / l) * xC 1 ^ (α 1 / l) * xC 2 ^ (α 2 / l)
    refine (show cC • basis ![α 0 % l, α 1 % l, α 2 % l] = w.toFinsupp α •
        basis (q := qhLambda k p q) α by
      change (cC : A) * _ = _; simp only [cC, Subring.coe_mul, SubmonoidClass.coe_pow, xC]
      rw [qa_basis_split_mod hlp hlq α, Algebra.smul_def]; simp only [mul_assoc]; rfl) ▸
      Submodule.smul_mem _ cC (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(⟨_, Nat.mod_lt _ hl₀⟩, ⟨_, Nat.mod_lt _ hl₀⟩, ⟨_, Nat.mod_lt _ hl₀⟩),
          Finset.mem_univ _, rfl⟩)))⟩⟩
  exact Algebra.isPI_of_finite_subring_le_center k C (Subring.closure_le.mpr <| by
    rintro u (⟨a, rfl⟩ | rfl | rfl | rfl)
    · exact Subring.mem_center_iff.mpr fun _ ↦ (Algebra.commutes a _).symm
    all_goals exact qa_gen_pow_mem_center (qhLambda_pow_eq_one hlp hlq) _)

end Step1

/-! ### 2. Step 2: Skew exponent matrix $H$ and first determinantal divisor $h_1$ -/
section Step2

/-- Integral skew-exponent matrix $H$ associated with $p = g^{s_1 k_1}$ and $q = g^{s_2 k_2}$. -/
def qhSkewExponentMatrix (s₁ k₁ s₂ k₂ : ℕ) : Matrix (Fin 3) (Fin 3) ℤ :=
  ![![0, -(s₁ * k₁ : ℤ), (s₁ * k₁ : ℤ)], ![(s₁ * k₁ : ℤ), 0, -(s₂ * k₂ : ℤ)],
    ![-(s₁ * k₁ : ℤ), (s₂ * k₂ : ℤ), 0]]

/-- Definitional unfolding of `qhSkewExponentMatrix`. -/
theorem qhSkewExponentMatrix_def (s₁ k₁ s₂ k₂ : ℕ) : qhSkewExponentMatrix s₁ k₁ s₂ k₂ =
    ![![0, -(s₁ * k₁ : ℤ), (s₁ * k₁ : ℤ)], ![(s₁ * k₁ : ℤ), 0, -(s₂ * k₂ : ℤ)],
      ![-(s₁ * k₁ : ℤ), (s₂ * k₂ : ℤ), 0]] := by rfl

/-- Entrywise evaluation of `qhSkewExponentMatrix`. -/
@[simp] theorem qhSkewExponentMatrix_apply (s₁ k₁ s₂ k₂ : ℕ) (i j : Fin 3) :
    qhSkewExponentMatrix s₁ k₁ s₂ k₂ i j = ![![0, -(s₁ * k₁ : ℤ), (s₁ * k₁ : ℤ)],
      ![(s₁ * k₁ : ℤ), 0, -(s₂ * k₂ : ℤ)], ![-(s₁ * k₁ : ℤ), (s₂ * k₂ : ℤ), 0]] i j := by rfl

/-- The matrix `qhSkewExponentMatrix` is skew-symmetric: $H^{\mathsf{T}} = -H$. -/
theorem qhSkewExponentMatrix_transpose (s₁ k₁ s₂ k₂ : ℕ) :
    (qhSkewExponentMatrix s₁ k₁ s₂ k₂).transpose = -qhSkewExponentMatrix s₁ k₁ s₂ k₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The determinant of `qhSkewExponentMatrix` is zero. -/
theorem qhSkewExponentMatrix_det (s₁ k₁ s₂ k₂ : ℕ) :
    (qhSkewExponentMatrix s₁ k₁ s₂ k₂).det = 0 := by
  rw [Matrix.det_fin_three]; simp [qhSkewExponentMatrix_apply]; ring

/-- First determinantal divisor $h_1 = \gcd(s_1 k_1, s_2 k_2)$ of `qhSkewExponentMatrix`. -/
def qhInvariantFactor (s₁ k₁ s₂ k₂ : ℕ) : ℕ := Nat.gcd (s₁ * k₁) (s₂ * k₂)

/-- Definitional unfolding of `qhInvariantFactor`. -/
theorem qhInvariantFactor_def (s₁ k₁ s₂ k₂ : ℕ) :
    qhInvariantFactor s₁ k₁ s₂ k₂ = Nat.gcd (s₁ * k₁) (s₂ * k₂) := by rfl

/-- When $\gcd(k_1, m) = \gcd(k_2, n) = 1$, $h_1$ is coprime to $\mathrm{lcm}(m, n)$. -/
theorem qhInvariantFactor_coprime_lcm {m n k₁ k₂ : ℕ} (hm : 0 < m)
    (hk₁ : Nat.Coprime k₁ m) (hk₂ : Nat.Coprime k₂ n) :
    Nat.Coprime (qhInvariantFactor (n / Nat.gcd m n) k₁ (m / Nat.gcd m n) k₂) (Nat.lcm m n) :=
  coprime_gcd_mul_lcm hm hk₁ hk₂

end Step2

/-! ### 3. Step 3: Exact PI degrees of $\mathcal{O}_\Lambda(k^3)$ and $\mathcal{H}_{p,q}$ -/
section Step3

private lemma isSimpleModule_of_diag_pair_next {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {d : ℕ} (hd : 0 < d) [Module Aᵐᵒᵖ (Fin d → k)] [IsScalarTower k Aᵐᵒᵖ (Fin d → k)]
    (a b s : A) (α β : Fin d → k)
    (ha : ∀ i, op a • (Pi.single i (1 : k) : Fin d → k) = α i • Pi.single i 1)
    (hb : ∀ i, op b • (Pi.single i (1 : k) : Fin d → k) = β i • Pi.single i 1)
    (hs : ∀ i, op s • (Pi.single i (1 : k) : Fin d → k) = Pi.single (qhFinNext hd i) 1)
    (hsep : ∀ i j : Fin d, α i = α j → β i = β j → i = j) :
    IsSimpleModule Aᵐᵒᵖ (Fin d → k) := by
  classical
  have hrep (w : Fin d → k) : w = ∑ i : Fin d, w i • Pi.single i 1 :=
    funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
  have hdiag (u : A) (γ : Fin d → k)
      (hu : ∀ i, op u • (Pi.single i (1 : k) : Fin d → k) = γ i • Pi.single i 1)
      (w : Fin d → k) (i : Fin d) : (op u • w) i = γ i * w i := by
    have hk (c : k) (v : Fin d → k) : op u • (c • v) = c • (op u • v) := by
      rw [← algebraMap_smul Aᵐᵒᵖ c v, ← mul_smul, ← Algebra.commutes c _, mul_smul,
        algebraMap_smul]
    conv_lhs => rw [hrep w, Finset.smul_sum]
    simp_rw [hk, hu, smul_smul]; simp [Finset.sum_apply, Pi.single_apply, mul_comm]
  have hnt : Nontrivial (Submodule Aᵐᵒᵖ (Fin d → k)) := ⟨⟨⊥, ⊤, fun h ↦ by
    have h0 : Pi.single (⟨0, hd⟩ : Fin d) (1 : k) = 0 :=
      (Submodule.mem_bot (R := Aᵐᵒᵖ)).mp (h ▸ Submodule.mem_top)
    exact (one_ne_zero : (1 : k) ≠ 0) (by simpa using congrFun h0 ⟨0, hd⟩)⟩⟩
  refine { toIsSimpleOrder := { exists_pair_ne := hnt.exists_pair_ne, eq_bot_or_eq_top :=
    fun W ↦ (eq_or_ne W ⊥).imp_right fun hW ↦ Submodule.eq_top_iff'.mpr fun v ↦ ?_ } }
  let supp (w : Fin d → k) := Finset.univ.filter fun t ↦ w t ≠ 0
  obtain ⟨w₀, hw₀W, hw₀0⟩ := (Submodule.ne_bot_iff W).mp hW
  have hex : ∃ n, ∃ w ∈ W, w ≠ 0 ∧ (supp w).card = n := ⟨_, w₀, hw₀W, hw₀0, rfl⟩
  obtain ⟨w, hwW, hw0, hn⟩ := Nat.find_spec hex; obtain ⟨i, hi⟩ := Function.ne_iff.mp hw0
  have hiS : i ∈ supp w := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  have h1 : (supp w).card = 1 := by_contra fun hne ↦ by
    obtain ⟨j, hjS, hji⟩ := Finset.exists_mem_ne
      (Nat.lt_of_le_of_ne (Finset.card_pos.mpr ⟨i, hiS⟩) (Ne.symm hne)) i
    have hstep {u : A} {γ : Fin d → k} (hγ : γ j ≠ γ i)
        (hu : ∀ t, op u • (Pi.single t (1 : k) : Fin d → k) = γ t • Pi.single t 1) : False :=
      let w' := op u • w - γ i • w
      have hc (t) : w' t = (γ t - γ i) * w t := by
        simp only [w', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hdiag u γ hu w t]; ring
      Nat.find_min hex (hn ▸ Finset.card_lt_card ⟨fun t ht' ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ t, fun h0 ↦ (hc t ▸ (Finset.mem_filter.mp ht').2) (by simp [h0])⟩,
        fun hss ↦ (hc i ▸ (Finset.mem_filter.mp (hss hiS)).2) (by simp)⟩)
        ⟨w', W.sub_mem (W.smul_mem _ hwW) (algebraMap_smul Aᵐᵒᵖ (γ i) w ▸ W.smul_mem _ hwW),
          fun h ↦ mul_ne_zero (sub_ne_zero.mpr hγ) (Finset.mem_filter.mp hjS).2
            (by rw [← hc, h, Pi.zero_apply]), rfl⟩
    exact if hα : α j = α i then hstep (fun hβ ↦ hji (hsep j i hα hβ)) hb else hstep hα ha
  obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp h1
  have hiW : Pi.single a₀ (1 : k) ∈ W := by
    have ha₀0 : w a₀ ≠ 0 := (Finset.mem_filter.mp (show a₀ ∈ supp w from ha₀ ▸ by simp)).2
    have hbi : (w a₀)⁻¹ • w = Pi.single a₀ 1 := funext fun j ↦ by
      by_cases hj : j = a₀; · simp [hj, inv_mul_cancel₀ ha₀0]
      simp [Pi.single_eq_of_ne hj, show w j = 0 from by_contra fun h0 ↦ hj
        (Finset.mem_singleton.mp <| ha₀ ▸ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩))]
    exact hbi ▸ algebraMap_smul Aᵐᵒᵖ (w a₀)⁻¹ w ▸ W.smul_mem _ hwW
  have hiter (t : ℕ) : Pi.single (Nat.iterate (qhFinNext hd) t a₀) (1 : k) ∈ W := Nat.rec hiW
    (fun t iht ↦ Function.iterate_succ_apply' (qhFinNext hd) t a₀ ▸ hs _ ▸ W.smul_mem _ iht) t
  rw [hrep v]; exact W.sum_mem fun j _ ↦ by
    obtain ⟨t, rfl⟩ := exists_iterate_qhFinNext hd a₀ j
    rw [← algebraMap_smul Aᵐᵒᵖ]; exact W.smul_mem _ (hiter t)
private lemma qa_le_piDegree_of_isAlgClosed {k : Type*} [Field k] [IsAlgClosed k] {p q : k}
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) :
    Nat.lcm m n ≤ Algebra.piDegree (QuantumAffineSpace (qhLambda k p q)) := by
  have hp₀ := hp.ne_zero hm.ne'; have hq₀ := hq.ne_zero hn.ne'
  let A := QuantumAffineSpace (qhLambda k p q); let l := Nat.lcm m n
  have hl : 0 < l := Nat.lcm_pos hm hn
  have _ := quantumAffineSpace_qhLambda_isDomain hp₀ hq₀
  have _ := quantumAffineSpace_qhLambda_isPrimeRing hp₀ hq₀
  have _ := quantumAffineSpace_qhLambda_finiteType p q; have _ :=
    quantumAffineSpace_qhLambda_isPI hp₀ hq₀ (hp.isOfFinOrder hm.ne') (hq.isOfFinOrder hn.ne')
  let e := LinearEquiv.refl k (Fin l → k)
  let α : Fin l → k := fun i ↦ (p⁻¹) ^ i.val; let β : Fin l → k := fun i ↦ q ^ i.val
  let e0 := qhDiagEnd e α; let e1 := qhNextEnd hl e (fun _ ↦ 1); let e2 := qhPrevEnd hl e β
  have h01 : e0 * e1 = p⁻¹ • (e1 * e0) := show e0 ∘ₗ e1 = p⁻¹ • (e1 ∘ₗ e0) by
    rw [qhNextEnd_comp_qhDiagEnd hl e _ α p fun i ↦ by
      dsimp only [α]; rw [show (p⁻¹) ^ (qhFinNext hl i).val = (p⁻¹) ^ (i.val + 1) from
        inv_pow_mod_eq_of_pow_eq_one (pow_lcm_left_eq_one n hp) _, pow_succ']
      field_simp [hp₀], smul_smul, inv_mul_cancel₀ hp₀, one_smul]
  have h02 : e0 * e2 = p • (e2 * e0) := show e0 ∘ₗ e2 = p • (e2 ∘ₗ e0) by
    rw [qhPrevEnd_comp_qhDiagEnd hl e β α p⁻¹ fun i ↦ by
      have hpi : (p⁻¹) ^ (qhFinNext hl (qhFinPrev hl i)).val =
          (p⁻¹) ^ ((qhFinPrev hl i).val + 1) :=
        inv_pow_mod_eq_of_pow_eq_one (pow_lcm_left_eq_one n hp) _
      rw [qhFinNext_qhFinPrev] at hpi; change β i * α i = p⁻¹ * (α (qhFinPrev hl i) * β i)
      dsimp only [α, β]; rw [hpi, pow_succ']; ring, smul_smul, mul_inv_cancel₀ hp₀, one_smul]
  have h12 : e1 * e2 = q⁻¹ • (e2 * e1) := sub_eq_zero.mp <| (qhNextEnd_comm_qhPrevEnd hl e _ _
    (fun _ ↦ 0) q⁻¹ fun i ↦ by
      dsimp only [β]; rw [show (qhFinNext hl i).val = (i.val + 1) % l from rfl,
        pow_mod_eq_of_pow_eq_one (pow_lcm_right_eq_one m hq) _, pow_succ']
      field_simp [hq₀]; ring).trans (((Pi.basisFun k (Fin l)).map e.symm).ext fun i ↦ by
      simpa using qhDiagEnd_vec e (fun _ ↦ 0) i)
  let phi : A →ₐ[k] (Module.End k (Fin l → k))ᵐᵒᵖ := QuantumAffineSpace.lift
    ![op e0, op e1, op e2] fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> simp at h
      exacts [MulOpposite.unop_injective (by simpa [qhLambda_apply] using h01),
        MulOpposite.unop_injective (by simpa [qhLambda_apply] using h02),
        MulOpposite.unop_injective (by simpa [qhLambda_apply] using h12)]
  let actHom : Aᵐᵒᵖ →ₐ[k] Module.End k (Fin l → k) :=
    { toFun := fun u ↦ (phi u.unop).unop, map_one' := by simp, map_mul' := fun _ _ ↦ by simp
      map_zero' := by simp, map_add' := fun _ _ ↦ by simp, commutes' := fun a ↦ by
        change (phi (algebraMap k _ a)).unop = _; rw [phi.commutes a]; rfl }
  let _ : Module Aᵐᵒᵖ (Fin l → k) := Module.compHom (Fin l → k) actHom.toRingHom
  have _ : IsScalarTower k Aᵐᵒᵖ (Fin l → k) :=
    ⟨fun a u v ↦ by change actHom (a • u) v = a • actHom u v; simp⟩
  have hgen (j : Fin 3) (w : Fin l → k) : op (gen (q := qhLambda k p q) j) • w =
      ![e0, e1, e2] j w := by change (phi (gen j)).unop w = _; rw [lift_gen]; fin_cases j <;> rfl
  have _ : IsSimpleModule Aᵐᵒᵖ (Fin l → k) := isSimpleModule_of_diag_pair_next hl
    (gen 0) (gen 2 * gen 1) (gen 1) α β (fun i ↦ hgen 0 _ ▸ qhDiagEnd_vec e α i) (fun i ↦ by
      rw [MulOpposite.op_mul, mul_smul, hgen 2, hgen 1]
      change e1 (e2 (e.symm (Pi.single i 1))) = _; dsimp only [e1, e2]
      rw [qhPrevEnd_vec, map_smul, qhNextEnd_vec, qhFinNext_qhFinPrev, one_smul]; rfl)
    (fun i ↦ by rw [hgen 1]; exact (qhNextEnd_vec hl e (fun _ ↦ 1) i).trans (one_smul k _))
    (fun i j ↦ sep_pow_pair (inv_ne_zero hp₀) hq₀ fun t h1 h2 ↦ Nat.lcm_dvd
      ((hp.pow_eq_one_iff_dvd t).mp (by simpa [inv_pow] using h1))
      ((hq.pow_eq_one_iff_dvd t).mp h2))
  have hfin := (IsSimpleModule.finrank_le_piDegree_mulOpposite_of_isPrimeRing_of_finiteType k
    (A := A) (V := Fin l → k)).2.2.1
  rwa [Module.finrank_fin_fun] at hfin
private lemma exists_pi_param_bezout {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) :
    ∃ c₁ c₂ a b : ℕ, p ^ c₁ = q ^ c₂ ∧ (a : ZMod (Nat.lcm m n)) * (c₁ : ZMod (Nat.lcm m n)) +
      (b : ZMod (Nat.lcm m n)) * (c₂ : ZMod (Nat.lcm m n)) = 1 := by
  let l := Nat.lcm m n; have : NeZero l := ⟨(Nat.lcm_pos hm hn).ne'⟩
  obtain ⟨g, hg, -, -⟩ :=
    exists_primitiveRoot_lcm_of_orderOf hm hn hp.eq_orderOf.symm hq.eq_orderOf.symm
  obtain ⟨⟨k₁, k₂⟩, ⟨-, -, hk₁, hk₂, hp_eq, hq_eq⟩, -⟩ :=
    existsUnique_param_of_orderOf hm hn hp.eq_orderOf.symm hq.eq_orderOf.symm hg
  let c₁ := (m / Nat.gcd m n) * k₂; let c₂ := (n / Nat.gcd m n) * k₁
  let u : (ZMod l)ˣ := ZMod.unitOfCoprime (Nat.gcd c₂ c₁) (coprime_gcd_mul_lcm hm hk₁ hk₂)
  refine ⟨c₁, c₂, ((u⁻¹ : (ZMod l)ˣ) * (Nat.gcdB c₂ c₁ : ZMod l)).val,
    ((u⁻¹ : (ZMod l)ˣ) * (Nat.gcdA c₂ c₁ : ZMod l)).val,
    by rw [hp_eq, hq_eq, ← pow_mul, ← pow_mul, mul_comm c₂ c₁], ?_⟩
  have hgcd : (Nat.gcd c₂ c₁ : ZMod l) =
      (c₂ : ZMod l) * Nat.gcdA c₂ c₁ + (c₁ : ZMod l) * Nat.gcdB c₂ c₁ := by
    simpa [add_comm] using congrArg (Int.castRingHom (ZMod l)) (Nat.gcd_eq_gcd_ab c₂ c₁)
  have hu : (u⁻¹ : (ZMod l)ˣ).1 * (Nat.gcd c₂ c₁ : ZMod l) = 1 :=
    congrArg Units.val (inv_mul_cancel u)
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  linear_combination -((u⁻¹ : (ZMod l)ˣ).1 * hgcd) + hu
private lemma zmod_add_mul_val {l a b c₁ c₂ x y : ℕ} (hl : 0 < l)
    (hab : (a : ZMod l) * (c₁ : ZMod l) + (b : ZMod l) * (c₂ : ZMod l) = 1) :
    let r := (-((a : ZMod l) * (x : ZMod l) + (b : ZMod l) * (y : ZMod l))).val
    (a : ZMod l) * (((x + r * c₁) % l : ℕ) : ZMod l) +
      (b : ZMod l) * (((y + r * c₂) % l : ℕ) : ZMod l) = 0 := by
  have : NeZero l := ⟨hl.ne'⟩; intro r; rw [ZMod.natCast_mod, ZMod.natCast_mod]; push_cast
  dsimp only [r]; rw [ZMod.natCast_zmod_val]
  linear_combination (-((a : ZMod l) * (x : ZMod l) + (b : ZMod l) * (y : ZMod l))) * hab
private lemma alg_pow_mul_pow_smul_comm {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    {a b : A} {c : k} (hab : a * b = c • (b * a)) (i j : ℕ) :
    a ^ i * b ^ j = c ^ (i * j) • (b ^ j * a ^ i) := by
  have h1 (t : ℕ) : a * b ^ t = c ^ t • (b ^ t * a) := by
    induction t with | zero => simp | succ t iht => rw [pow_succ, ← mul_assoc, iht,
      Algebra.smul_mul_assoc, mul_assoc, hab, Algebra.mul_smul_comm, smul_smul, ← pow_succ,
      mul_assoc]
  induction i with | zero => simp | succ i ihi => rw [pow_succ', mul_assoc, ihi,
    Algebra.mul_smul_comm, ← mul_assoc, h1 j, Algebra.smul_mul_assoc, smul_smul, mul_assoc,
    ← pow_succ', ← pow_add, show i * j + j = (i + 1) * j by ring]
private lemma num_center_ne_zero {A : Type*} [Ring A] [IsPrimeRing A] {c : A}
    (hc : c ∈ Subring.center A) (hc0 : c ≠ 0) : (⟨numeratorRingHom (S := centerNonZero A) c,
      OreLocalization.numeratorRingHom_mem_center hc⟩ : Subring.center (PosnerQuotient A)) ≠ 0 :=
  fun h ↦ hc0 (IsPrimeRing.numeratorRingHom_centerNonZero_injective A
    ((congrArg Subtype.val h).trans (map_zero _).symm))
private lemma piDegree_le_of_zmod_span {A : Type*} [Ring A] [IsPrimeRing A] [Algebra.IsPI ℤ A]
    {l a b c₁ c₂ : ℕ} (hl : 0 < l)
    (hab : (a : ZMod l) * (c₁ : ZMod l) + (b : ZMod l) * (c₂ : ZMod l) = 1)
    (f : Fin l × Fin l × Fin l → A)
    (hgen : ∀ t : A, numeratorRingHom (S := centerNonZero A) t ∈ Submodule.span
      (Subring.center (PosnerQuotient A)) ((numeratorRingHom (S := centerNonZero A)) ''
        { u : A | ∃ x y z : Fin l, (a : ZMod l) * (x.1 : ZMod l) +
          (b : ZMod l) * (y.1 : ZMod l) = 0 ∧ u = f (x, y, z) })) : Algebra.piDegree A ≤ l := by
  classical
  have : NeZero l := ⟨hl.ne'⟩
  let T : Finset (Fin l × Fin l) := Finset.univ.filter fun x ↦
    (a : ZMod l) * (x.1.1 : ZMod l) + (b : ZMod l) * (x.2.1 : ZMod l) = 0
  let φ : Fin l → Fin l × Fin l := fun y ↦ (⟨(-((b : ZMod l) * (y.1 : ZMod l))).val,
    ZMod.val_lt _⟩, ⟨((a : ZMod l) * (y.1 : ZMod l)).val, ZMod.val_lt _⟩)
  have hT_le : T.card ≤ l := (Finset.card_le_card (t := Finset.univ.image φ) fun ⟨x₀, x₁⟩ hx ↦ by
    let y : ZMod l := (c₁ : ZMod l) * (x₁.1 : ZMod l) - (c₂ : ZMod l) * (x₀.1 : ZMod l)
    refine Finset.mem_image.mpr ⟨⟨y.val, ZMod.val_lt y⟩, Finset.mem_univ _, ?_⟩
    have hx2 := (Finset.mem_filter.mp hx).2; ext <;> dsimp [φ] <;> rw [ZMod.natCast_zmod_val]
    · rw [show -((b : ZMod l) * y) = x₀.1 by linear_combination (x₀.1 : ZMod l) * hab - c₁ * hx2,
        ZMod.val_natCast, Nat.mod_eq_of_lt x₀.isLt]
    · rw [show (a : ZMod l) * y = x₁.1 by linear_combination (x₁.1 : ZMod l) * hab - c₂ * hx2,
        ZMod.val_natCast, Nat.mod_eq_of_lt x₁.isLt]).trans (Finset.card_image_le.trans (by simp))
  let s₀ : Finset A := (T ×ˢ Finset.univ).image fun x ↦ f (x.1.1, x.1.2, x.2)
  have hs₀ : s₀.card ≤ l * l := Finset.card_image_le.trans <| by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]; exact Nat.mul_le_mul_right l hT_le
  have hset : (s₀ : Set A) = { u : A | ∃ x y z : Fin l, (a : ZMod l) * (x.1 : ZMod l) +
      (b : ZMod l) * (y.1 : ZMod l) = 0 ∧ u = f (x, y, z) } := by
    ext u; simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, and_true, Set.mem_ofPred_eq, Prod.exists, s₀, T, eq_comm]
  let Q := PosnerQuotient A; let ZQ := Subring.center Q
  let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
  obtain ⟨_, _, _, _, _, hrank⟩ := IsPrimeRing.posner_theorem (A := A)
  let s := s₀.image (numeratorRingHom (S := centerNonZero A))
  have hspan : Submodule.span ZQ (s : Set Q) = ⊤ := eq_top_iff.mpr fun u _ ↦ by
    induction u using OreLocalization.ind with | _ t v =>
    have hv := (IsPrimeRing.mem_centerNonZero_iff A).mp v.2
    rw [← inv_smul_smul₀ (num_center_ne_zero hv.1 hv.2) (t /ₒ v), show (⟨numeratorRingHom (v : A),
        OreLocalization.numeratorRingHom_mem_center hv.1⟩ : ZQ) • (t /ₒ v) =
        numeratorRingHom (S := centerNonZero A) t from
        OreLocalization.numeratorRingHom_coe_mul_oreDiv t v, show (s : Set Q) =
        numeratorRingHom (S := centerNonZero A) '' (s₀ : Set A) by simp [s], hset]
    exact Submodule.smul_mem _ _ (hgen t)
  have hfin := finrank_span_le_card (R := ZQ) (s : Set Q); rw [hspan, finrank_top, hrank] at hfin
  nlinarith [(by simpa using hfin : Algebra.piDegree A ^ 2 ≤ s.card).trans
    (Finset.card_image_le.trans hs₀)]
private lemma num_mem_span_of_center_mul_pow {A : Type*} [Ring A] [IsPrimeRing A]
    [Algebra.IsPI ℤ A] (M : Submodule (Subring.center (PosnerQuotient A)) (PosnerQuotient A))
    {c : A} (hc : c ∈ Subring.center A) (hc0 : c ≠ 0) (r : ℕ) {x : A}
    (hx : numeratorRingHom (S := centerNonZero A) (c ^ r * x) ∈ M) :
    numeratorRingHom (S := centerNonZero A) x ∈ M := by
  let _ : Field (Subring.center (PosnerQuotient A)) :=
    IsPrimeRing.isField_center_posnerQuotient.toField
  let zC : Subring.center (PosnerQuotient A) :=
    ⟨numeratorRingHom c, OreLocalization.numeratorRingHom_mem_center hc⟩
  rw [← inv_smul_smul₀ (pow_ne_zero r (num_center_ne_zero hc hc0))
    (numeratorRingHom (S := centerNonZero A) x), show zC ^ r • numeratorRingHom
      (S := centerNonZero A) x = numeratorRingHom (S := centerNonZero A) (c ^ r * x) by
      change (numeratorRingHom c) ^ r * _ = _; rw [← map_pow, ← map_mul]]
  exact M.smul_mem _ hx
private lemma center_mul_num_mem_span {A : Type*} [Ring A] [IsPrimeRing A]
    (M : Submodule (Subring.center (PosnerQuotient A)) (PosnerQuotient A)) {c x : A}
    (hc : c ∈ Subring.center A) (hx : numeratorRingHom (S := centerNonZero A) x ∈ M) :
    numeratorRingHom (S := centerNonZero A) (c * x) ∈ M :=
  map_mul (numeratorRingHom (S := centerNonZero A)) c x ▸ M.smul_mem
    ⟨numeratorRingHom c, OreLocalization.numeratorRingHom_mem_center hc⟩ hx
private lemma smul_num_mem_span {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
    [IsPrimeRing A] (M : Submodule (Subring.center (PosnerQuotient A)) (PosnerQuotient A))
    (c : k) {x : A} (hx : numeratorRingHom (S := centerNonZero A) x ∈ M) :
    numeratorRingHom (S := centerNonZero A) (c • x) ∈ M :=
  Algebra.smul_def c x ▸ center_mul_num_mem_span M
    (Subring.mem_center_iff.mpr fun _ ↦ (Algebra.commutes _ _).symm) hx
private lemma qa_central_monomial_mem_center {k : Type*} [Field k] {p q : k}
    (hp : p ≠ 0) (hq : q ≠ 0) {c₁ c₂ : ℕ} (hpq_pow : p ^ c₁ = q ^ c₂) :
    basis (q := qhLambda k p q) ![c₁, c₂, c₂] ∈
      Subalgebra.center k (QuantumAffineSpace (qhLambda k p q)) := by
  have hgen (j : Fin 3) : basis (q := qhLambda k p q) ![c₁, c₂, c₂] * gen j =
      gen j * basis ![c₁, c₂, c₂] := by
    rw [gen_def, basis_mul_basis, basis_mul_basis, add_comm ![c₁, c₂, c₂]]; congr 1
    rw [qa_mulFactor_fin3, qa_mulFactor_fin3]; fin_cases j <;> simp [qhLambda_apply, inv_pow,
      hpq_pow, inv_mul_cancel₀ (pow_ne_zero c₂ hp), mul_inv_cancel₀ (pow_ne_zero c₂ hq)]
  rw [Subalgebra.mem_center_iff]; intro w
  rw [eq_sum_toFinsupp w, Finsupp.sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  congr 1; have hc (j : Fin 3) (t : ℕ) := (Commute.pow_right (hgen j) t).eq.symm
  rw [qa_basis_eq_prod, mul_assoc, mul_assoc, hc 2, ← mul_assoc _ (basis _), hc 1,
    mul_assoc (basis _), ← mul_assoc _ (basis _), hc 0]; simp only [mul_assoc]
private lemma qa_qhLambda_piDegree_le {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) :
    Algebra.piDegree (QuantumAffineSpace (qhLambda k p q)) ≤ Nat.lcm m n := by
  classical
  have hp₀ := hp.ne_zero hm.ne'; have hq₀ := hq.ne_zero hn.ne'
  let l := Nat.lcm m n; have hl : 0 < l := Nat.lcm_pos hm hn; have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨c₁, c₂, a, b, hpq_pow, hab⟩ := exists_pi_param_bezout hm hn hp hq
  let A := QuantumAffineSpace (qhLambda k p q)
  have _ := quantumAffineSpace_qhLambda_isDomain hp₀ hq₀
  have _ := quantumAffineSpace_qhLambda_isPrimeRing hp₀ hq₀; have _ :=
    quantumAffineSpace_qhLambda_isPI hp₀ hq₀ (hp.isOfFinOrder hm.ne') (hq.isOfFinOrder hn.ne')
  have _ : Algebra.IsPI ℤ A := (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  refine piDegree_le_of_zmod_span hl hab
    (fun x : Fin l × Fin l × Fin l ↦ basis ![x.1.1, x.2.1.1, x.2.2.1]) fun t ↦ ?_
  let C_qa : A := basis ![c₁, c₂, c₂]
  have hC_cent : C_qa ∈ Subring.center A := qa_central_monomial_mem_center hp₀ hq₀ hpq_pow
  have hC_ne : C_qa ≠ 0 := fun h ↦ by simpa [C_qa] using congrArg (coeff ![c₁, c₂, c₂]) h
  have hpl := pow_lcm_left_eq_one n hp; have hql := pow_lcm_right_eq_one m hq
  have hx_c (i : Fin 3) : gen (q := qhLambda k p q) i ^ l ∈ Subring.center A :=
    qa_gen_pow_mem_center (qhLambda_pow_eq_one hpl hql) i
  have hpow_mul (r : ℕ) (α : Fin 3 → ℕ) : ∃ sc : k, C_qa ^ r * basis α =
      sc • basis ![α 0 + r * c₁, α 1 + r * c₂, α 2 + r * c₂] := by
    induction r with
    | zero => exact ⟨1, by
        rw [pow_zero, one_mul, one_smul]; congr 1; funext i; fin_cases i <;> simp⟩
    | succ r ih => obtain ⟨sc, hsc⟩ := ih; exact ⟨_, by
        rw [pow_succ', mul_assoc, hsc, Algebra.mul_smul_comm, basis_mul_basis, smul_smul]
        congr 2; funext i; fin_cases i <;> simp <;> ring⟩
  rw [eq_sum_toFinsupp t, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun α _ ↦ smul_num_mem_span _ _ ?_
  let r₀ := (-((a : ZMod l) * (α 0 : ZMod l) + (b : ZMod l) * (α 1 : ZMod l))).val
  obtain ⟨_, hsc⟩ := hpow_mul r₀ α; refine num_mem_span_of_center_mul_pow _ hC_cent hC_ne r₀ ?_
  rw [hsc]; refine smul_num_mem_span _ _ ?_; rw [qa_basis_split_mod hpl hql]
  exact center_mul_num_mem_span _ (Subring.mul_mem _ (Subring.mul_mem _
    (Subring.pow_mem _ (hx_c 0) _) (Subring.pow_mem _ (hx_c 1) _))
    (Subring.pow_mem _ (hx_c 2) _)) (Submodule.subset_span ⟨_, ⟨⟨_, Nat.mod_lt _ hl⟩,
      ⟨_, Nat.mod_lt _ hl⟩, ⟨_, Nat.mod_lt _ hl⟩, zmod_add_mul_val hl hab, rfl⟩, rfl⟩)

/-- Base-change isomorphism
$L \otimes_k \mathcal{O}_\Lambda(k^3) \simeq_L \mathcal{O}_{\varphi(\Lambda)}(L^3)$. -/
def qaBaseChangeAlgEquiv (k L : Type*) [Field k] [Field L] [Algebra k L] (p q : k) :
    (L ⊗[k] QuantumAffineSpace (qhLambda k p q)) ≃ₐ[L]
      QuantumAffineSpace (qhLambda L (algebraMap k L p) (algebraMap k L q)) := by
  let pL := algebraMap k L p; let qL := algebraMap k L q
  let B := QuantumAffineSpace (qhLambda L pL qL)
  let _ : Algebra k B :=
    { smul := fun r x ↦ algebraMap k L r • x
      algebraMap := (algebraMap L B).comp (algebraMap k L)
      commutes' := fun r x ↦ Algebra.commutes (algebraMap k L r) x
      smul_def' := fun r x ↦ Algebra.smul_def (algebraMap k L r) x }
  have _ : IsScalarTower k L B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hmap (i j : Fin 3) : qhLambda L pL qL i j = algebraMap k L (qhLambda k p q i j) := by
    fin_cases i <;> fin_cases j <;> simp [qhLambda_apply, pL, qL]
  let toB_k : QuantumAffineSpace (qhLambda k p q) →ₐ[k] B := QuantumAffineSpace.lift
    (gen (q := qhLambda L pL qL)) fun i j hij ↦ by rw [gen_mul_gen_of_lt hij, hmap i j]; rfl
  let fwd := Algebra.TensorProduct.lift (Algebra.ofId L B) toB_k fun r _ ↦ Algebra.commutes r _
  let bwd : B →ₐ[L] L ⊗[k] QuantumAffineSpace (qhLambda k p q) := QuantumAffineSpace.lift
    (fun i ↦ 1 ⊗ₜ[k] gen i) fun i j hij ↦ by
      rw [tmul_mul_tmul, one_mul, gen_mul_gen_of_lt hij, ← smul_tmul, Algebra.smul_def,
        mul_one, tmul_mul_tmul, one_mul, hmap i j, smul_tmul', smul_eq_mul, mul_one]
  have hfwd (r : L) (u) : fwd (r ⊗ₜ[k] u) = algebraMap L B r * toB_k u :=
    (Algebra.TensorProduct.lift_tmul (R := k) (S := L) _ _ _ r u).trans rfl
  exact AlgEquiv.ofAlgHom fwd bwd (algHom_ext fun i ↦ by
    change fwd (bwd (gen i)) = gen i; rw [lift_gen, hfwd, map_one, one_mul, lift_gen])
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _) (algHom_ext fun i ↦ by
      change bwd (fwd (1 ⊗ₜ[k] gen i)) = 1 ⊗ₜ[k] gen i
      rw [hfwd, map_one, one_mul, lift_gen, lift_gen]))

/-- Exact PI degree of $\mathcal{O}_\Lambda(k^3)$:
$\mathrm{PI\text{-}deg}(\mathcal{O}_\Lambda(k^3)) = \mathrm{lcm}(m, n)$. -/
theorem quantumAffineSpace_qhLambda_piDegree_eq {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n) :
    Algebra.piDegree (QuantumAffineSpace (qhLambda k p q)) = Nat.lcm m n := by
  have hp₀ := hp.ne_zero hm.ne'; have hq₀ := hq.ne_zero hn.ne'; let L := AlgebraicClosure k
  have _ := quantumAffineSpace_qhLambda_isDomain hp₀ hq₀
  have _ := quantumAffineSpace_qhLambda_isPrimeRing hp₀ hq₀; have _ :=
    quantumAffineSpace_qhLambda_isPI hp₀ hq₀ (hp.isOfFinOrder hm.ne') (hq.isOfFinOrder hn.ne')
  have _ : Algebra.IsPI ℤ (QuantumAffineSpace (qhLambda k p q)) :=
    (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  have hge := qa_le_piDegree_of_isAlgClosed hm hn
    (hp.map_of_injective (algebraMap k L).injective)
    (hq.map_of_injective (algebraMap k L).injective)
  rw [← (qaBaseChangeAlgEquiv k L p q).toRingEquiv.piDegree_eq,
    IsPrimeRing.piDegree_baseChange k L] at hge
  exact le_antisymm (qa_qhLambda_piDegree_le hm hn hp hq) hge

/-- **Equation (3.3)** of `arXiv:2402.03793v1`:
$\mathrm{PI\text{-}deg}(\mathcal{O}_\Lambda(k^3))^2 =
(l / \gcd(h_1, l)) \times (l / \gcd(h_1, l))$. -/
theorem quantumAffineSpace_qhLambda_piDegree_sq_eq {k : Type*} [Field k] {p q g : k}
    {m n k₁ k₂ : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m)
    (hq : IsPrimitiveRoot q n) (hg : IsPrimitiveRoot g (Nat.lcm m n))
    (hk₁ : Nat.Coprime k₁ m) (hk₂ : Nat.Coprime k₂ n)
    (hp_eq : p = g ^ ((n / Nat.gcd m n) * k₁)) (hq_eq : q = g ^ ((m / Nat.gcd m n) * k₂)) :
    let l := Nat.lcm m n
    let h₁ := qhInvariantFactor (n / Nat.gcd m n) k₁ (m / Nat.gcd m n) k₂
    Algebra.piDegree (QuantumAffineSpace (qhLambda k p q)) ^ 2 =
      (l / Nat.gcd h₁ l) * (l / Nat.gcd h₁ l) := by
  let _ := hg; let _ := hp_eq; let _ := hq_eq; dsimp only
  rw [quantumAffineSpace_qhLambda_piDegree_eq hm hn hp hq,
    (qhInvariantFactor_coprime_lcm hm hk₁ hk₂).gcd_eq_one, Nat.div_one, sq]

private lemma qh_z_pow_mul_x_pow_y_pow_mem_span {k : Type*} [Field k] {p q : k}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p * q ≠ 1) (i r : ℕ) :
    qhZ k p q ^ i * (qhX k p q ^ r * qhY k p q ^ r) ∈
      Submodule.span k { u | ∃ a b : ℕ, u = qhZ k p q ^ a * qhTheta k p q ^ b } := by
  let px := qhX k p q; let pz := qhZ k p q; let pθ := qhTheta k p q
  let M : Submodule k (QuantumHeisenberg k p q) :=
    Submodule.span k { u | ∃ a b : ℕ, u = pz ^ a * pθ ^ b }
  have h1 {a b : QuantumHeisenberg k p q} {s : k} (h : a * b = s • (b * a)) (n : ℕ) :
      a * b ^ n = s ^ n • (b ^ n * a) := by simpa using alg_pow_mul_pow_smul_comm h 1 n
  have hmul {x y} (hx : x ∈ M) (hy : y ∈ M) : x * y ∈ M := by
    refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ M) (by
      rintro _ ⟨a, b, rfl⟩; refine Submodule.span_induction (p := fun v _ ↦
        (pz ^ a * pθ ^ b) * v ∈ M) (by
          rintro _ ⟨c, d, rfl⟩; exact Submodule.subset_span ⟨a + c, b + d, by
            rw [mul_assoc (pz ^ a), ← mul_assoc (pθ ^ b), (Commute.pow_left
              (qhTheta_mul_qhZ hp) b).pow_right c, mul_assoc (pz ^ c), ← mul_assoc (pz ^ a),
              ← pow_add, ← pow_add]⟩) (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add]; exact M.add_mem h₁ h₂)
        (fun c _ _ h ↦ by rw [Algebra.mul_smul_comm c]; exact M.smul_mem c h) hy)
      (by simp) (fun _ _ _ _ h₁ h₂ ↦ by rw [add_mul]; exact M.add_mem h₁ h₂)
      (fun c _ _ h ↦ by rw [Algebra.smul_mul_assoc c]; exact M.smul_mem c h) hx
  have hcomm_x {w} (hw : w ∈ M) : ∃ w' ∈ M, px * w = w' * px := by
    refine Submodule.span_induction (p := fun w _ ↦ ∃ w' ∈ M, px * w = w' * px) (by
      rintro _ ⟨a, b, rfl⟩; refine ⟨(p ^ a * (q⁻¹) ^ b) • (pz ^ a * pθ ^ b),
        M.smul_mem _ (Submodule.subset_span ⟨a, b, rfl⟩), ?_⟩
      rw [Algebra.smul_mul_assoc, ← mul_assoc, h1 (qhX_mul_qhZ hp) a, Algebra.smul_mul_assoc,
        mul_assoc, h1 (qhX_mul_qhTheta hq) b, Algebra.mul_smul_comm, smul_smul, ← mul_assoc])
      ⟨0, M.zero_mem, by simp⟩
      (fun _ _ _ _ ⟨w₁, h₁, e₁⟩ ⟨w₂, h₂, e₂⟩ ↦
        ⟨w₁ + w₂, M.add_mem h₁ h₂, by rw [mul_add, add_mul, e₁, e₂]⟩)
      (fun c _ _ ⟨w₁, h₁, e₁⟩ ↦
        ⟨c • w₁, M.smul_mem c h₁, by rw [Algebra.mul_smul_comm, e₁, Algebra.smul_mul_assoc]⟩) hw
  have hxy : px * qhY k p q ∈ M := (show (q - p⁻¹)⁻¹ • (qhTheta k p q - qhZ k p q) = _ by
    rw [qhTheta_eq_xy_add_z, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ fun h ↦
      hpq (by rw [sub_eq_zero.mp h, mul_inv_cancel₀ hp]), one_smul]) ▸
    M.smul_mem _ (M.sub_mem (Submodule.subset_span ⟨0, 1, by simp [pz, pθ]⟩)
      (Submodule.subset_span ⟨1, 0, by simp [pz, pθ]⟩))
  have hpow (t : ℕ) : px ^ t * qhY k p q ^ t ∈ M := by
    induction t with | zero => exact Submodule.subset_span ⟨0, 0, by simp [pz, pθ]⟩ | succ t ih =>
      obtain ⟨w', hw', heq⟩ := hcomm_x ih
      rw [pow_succ', pow_succ, mul_assoc px, ← mul_assoc (px ^ t), ← mul_assoc px, heq,
        mul_assoc]; exact hmul hw' hxy
  exact hmul (Submodule.subset_span ⟨i, 0, by simp [pz, pθ]⟩) (hpow r)
private lemma qh_central_z_theta_mem_center {k : Type*} [Field k] {p q : k}
    (hp : p ≠ 0) (hq : q ≠ 0) {c₁ c₂ : ℕ} (hpq_pow : p ^ c₁ = q ^ c₂) :
    qhZ k p q ^ c₁ * qhTheta k p q ^ c₂ ∈ Subalgebra.center k (QuantumHeisenberg k p q) := by
  have h1 {a b : QuantumHeisenberg k p q} {s : k} (h : a * b = s • (b * a)) (n : ℕ) :
      a ^ n * b = s ^ n • (b * a ^ n) := by simpa using alg_pow_mul_pow_smul_comm h n 1
  rw [qhMemCenter_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [mul_assoc, h1 qhTheta_mul_qhX c₂, Algebra.mul_smul_comm, ← mul_assoc, h1 qhZ_mul_qhX c₁,
      Algebra.smul_mul_assoc, smul_smul, mul_assoc, ← hpq_pow, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero c₁ hp), one_smul]
  · rw [mul_assoc, h1 (qhTheta_mul_qhY hp hq) c₂, Algebra.mul_smul_comm, ← mul_assoc,
      h1 qhZ_mul_qhY c₁, Algebra.smul_mul_assoc, smul_smul, mul_assoc, hpq_pow, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero c₂ hq), one_smul]
  · rw [mul_assoc, (Commute.pow_left (qhTheta_mul_qhZ hp) c₂).eq, ← mul_assoc, ← pow_succ,
      pow_succ', mul_assoc]
private lemma qh_piDegree_le {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) : Algebra.piDegree (QuantumHeisenberg k p q) ≤ Nat.lcm m n := by
  classical
  have hp₀ := hp.ne_zero hm.ne'; have hq₀ := hq.ne_zero hn.ne'
  let l := Nat.lcm m n; have hl : 0 < l := Nat.lcm_pos hm hn; have : NeZero l := ⟨hl.ne'⟩
  obtain ⟨c₁, c₂, a, b, hpq_pow, hab⟩ := exists_pi_param_bezout hm hn hp hq
  let A := QuantumHeisenberg k p q
  have _ := qh_isDomain hp₀ hq₀; have _ := qh_isPrimeRing hp₀ hq₀
  have _ := (qh_isPI_iff hp₀ hq₀ hpq).mpr ⟨hp.isOfFinOrder hm.ne', hq.isOfFinOrder hn.ne'⟩
  have _ : Algebra.IsPI ℤ A := (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  let px := qhX k p q; let pz := qhZ k p q; let pθ := qhTheta k p q
  let f : Fin l × Fin l × Fin l → A := fun x ↦ px ^ x.2.2.1 * pz ^ x.1.1 * pθ ^ x.2.1.1
  let M := Submodule.span (Subring.center (PosnerQuotient A)) ((numeratorRingHom
    (S := centerNonZero A)) '' { u : A | ∃ x y z : Fin l, (a : ZMod l) * (x.1 : ZMod l) +
    (b : ZMod l) * (y.1 : ZMod l) = 0 ∧ u = f (x, y, z) })
  refine piDegree_le_of_zmod_span hl hab f fun t ↦ ?_
  have hpl := pow_lcm_left_eq_one n hp; have hql := pow_lcm_right_eq_one m hq
  have hx_c := qhX_pow_mem_center hp₀ hpq hpl hql
  have ht_c := qhTheta_pow_mem_center hp₀ hq₀ hql
  have hz_c := qhZ_pow_mem_center (q := q) hp₀ hpl
  have hC_c := qh_central_z_theta_mem_center hp₀ hq₀ hpq_pow
  have hcomm {u : A} (hu : u ∈ Subring.center A) (t₀ : ℕ) (v : A) : v * u ^ t₀ = u ^ t₀ * v :=
    Subring.mem_center_iff.mp (Subring.pow_mem _ hu t₀) v
  have hdiv (u : A) (t₀ : ℕ) : u ^ t₀ = (u ^ l) ^ (t₀ / l) * u ^ (t₀ % l) := by
    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
  have hred (j a' b' : ℕ) :
      numeratorRingHom (S := centerNonZero A) (px ^ j * (pz ^ a' * pθ ^ b')) ∈ M := by
    let r₀ := (-((a : ZMod l) * (a' : ZMod l) + (b : ZMod l) * (b' : ZMod l))).val
    let α := a' + r₀ * c₁; let β := b' + r₀ * c₂
    refine num_mem_span_of_center_mul_pow M hC_c (mul_ne_zero
      (pow_ne_zero c₁ (qhZ_ne_zero hp₀ hq₀)) (pow_ne_zero c₂ (qhTheta_ne_zero hp₀ hq₀))) r₀ ?_
    have htz : Commute pθ pz := qhTheta_mul_qhZ hp₀
    rw [show (pz ^ c₁ * pθ ^ c₂) ^ r₀ * (px ^ j * (pz ^ a' * pθ ^ b')) = ((px ^ l) ^ (j / l) *
        (pz ^ l) ^ (α / l) * (pθ ^ l) ^ (β / l)) * f (⟨_, Nat.mod_lt _ hl⟩, ⟨_, Nat.mod_lt _ hl⟩,
          ⟨_, Nat.mod_lt _ hl⟩) by
      rw [← mul_assoc, ← hcomm hC_c r₀, mul_assoc, ((htz.symm.pow_left c₁).pow_right c₂).mul_pow,
        ← pow_mul, ← pow_mul, mul_assoc (pz ^ (c₁ * r₀)), ← mul_assoc (pθ ^ (c₂ * r₀)),
        (htz.pow_left (c₂ * r₀)).pow_right a', mul_assoc (pz ^ a'), ← mul_assoc (pz ^ (c₁ * r₀)),
        ← pow_add, ← pow_add, add_comm (c₁ * r₀), add_comm (c₂ * r₀), mul_comm c₁, mul_comm c₂,
        hdiv _ j, hdiv _ α, hdiv _ β]; simp only [f, mul_assoc]
      rw [← mul_assoc (px ^ (j % l)), hcomm hz_c (α / l), mul_assoc, ← mul_assoc (pz ^ (α % l)),
        hcomm ht_c (β / l), mul_assoc, ← mul_assoc (px ^ (j % l)), hcomm ht_c (β / l), mul_assoc]]
    exact center_mul_num_mem_span M (Subring.mul_mem _ (Subring.mul_mem _
      (Subring.pow_mem _ hx_c _) (Subring.pow_mem _ hz_c _)) (Subring.pow_mem _ ht_c _))
      (Submodule.subset_span ⟨_, ⟨⟨_, Nat.mod_lt _ hl⟩, ⟨_, Nat.mod_lt _ hl⟩,
        ⟨_, Nat.mod_lt _ hl⟩, zmod_add_mul_val hl hab, rfl⟩, rfl⟩)
  rw [← (qhPBWBasis hp₀ hq₀).linearCombination_repr t, Finsupp.linearCombination_apply,
    Finsupp.sum, map_sum]
  refine Submodule.sum_mem M fun ⟨i, j, r⟩ _ ↦ smul_num_mem_span M _ ?_
  rw [qhPBWBasis_apply]; refine num_mem_span_of_center_mul_pow M hx_c (pow_ne_zero l
    ((show qhPBWBasis hp₀ hq₀ (0, 1, 0) = qhX k p q by simp) ▸
      (qhPBWBasis hp₀ hq₀).ne_zero _)) r ?_
  let t₀ := l * r - r + j
  rw [show (px ^ l) ^ r * (pz ^ i * px ^ j * qhY k p q ^ r) =
      (p⁻¹) ^ (i * t₀) • (px ^ t₀ * (pz ^ i * (px ^ r * qhY k p q ^ r))) by
    rw [← mul_assoc, ← hcomm hx_c r, ← pow_mul, mul_assoc (pz ^ i), ← pow_add, add_comm j,
      ← show t₀ + r = l * r + j by have := Nat.le_mul_of_pos_left r hl; omega, pow_add,
      mul_assoc (pz ^ i), mul_assoc (px ^ t₀), ← mul_assoc (pz ^ i),
      alg_pow_mul_pow_smul_comm qhZ_mul_qhX i t₀, Algebra.smul_mul_assoc, mul_assoc]]
  refine smul_num_mem_span M _ <| Submodule.span_induction (p := fun w _ ↦
    numeratorRingHom (S := centerNonZero A) (px ^ t₀ * w) ∈ M) (by
      rintro _ ⟨a', b', rfl⟩; exact hred t₀ a' b') (by simp)
    (fun _ _ _ _ hw₁ hw₂ ↦ by rw [mul_add, map_add]; exact M.add_mem hw₁ hw₂)
    (fun c _ _ hw ↦ by rw [Algebra.mul_smul_comm c]; exact smul_num_mem_span M c hw)
    (qh_z_pow_mul_x_pow_y_pow_mem_span hp₀ hq₀ hpq i r)

/-- Base-change isomorphism
$L \otimes_k \mathcal{H}_{p,q} \simeq_L \mathcal{H}_{\varphi(p), \varphi(q)}$. -/
def qhBaseChangeAlgEquiv (k L : Type*) [Field k] [Field L] [Algebra k L] (p q : k) :
    (L ⊗[k] QuantumHeisenberg k p q) ≃ₐ[L]
      QuantumHeisenberg L (algebraMap k L p) (algebraMap k L q) := by
  let pL := algebraMap k L p; let qL := algebraMap k L q; let B := QuantumHeisenberg L pL qL
  let _ : Algebra k B :=
    { smul := fun r x ↦ algebraMap k L r • x
      algebraMap := (algebraMap L B).comp (algebraMap k L)
      commutes' := fun r x ↦ Algebra.commutes (algebraMap k L r) x
      smul_def' := fun r x ↦ Algebra.smul_def (algebraMap k L r) x }
  have _ : IsScalarTower k L B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let toB_k : QuantumHeisenberg k p q →ₐ[k] B := qhLiftAlgHom (qhX L pL qL) (qhY L pL qL)
    (qhZ L pL qL) (by rw [qhZ_mul_qhX, ← map_inv₀ (algebraMap k L) p]; rfl)
    (by rw [qhZ_mul_qhY]; rfl) (by change qhY L pL qL * qhX L pL qL -
      qL • (qhX L pL qL * qhY L pL qL) = qhZ L pL qL; rw [qhY_mul_qhX_sub])
  let fwd := Algebra.TensorProduct.lift (Algebra.ofId L B) toB_k fun r _ ↦ Algebra.commutes r _
  have htmul {u v : QuantumHeisenberg k p q} {c : k} (h : u * v = c • (v * u)) :
      ((1 : L) ⊗ₜ[k] u) * ((1 : L) ⊗ₜ[k] v) =
        algebraMap k L c • (((1 : L) ⊗ₜ[k] v) * ((1 : L) ⊗ₜ[k] u)) := by
    rw [tmul_mul_tmul, one_mul, h, ← smul_tmul, Algebra.smul_def, mul_one, tmul_mul_tmul, one_mul,
      smul_tmul', smul_eq_mul, mul_one]
  let bwd : B →ₐ[L] L ⊗[k] QuantumHeisenberg k p q := qhLiftAlgHom (1 ⊗ₜ[k] qhX k p q)
    (1 ⊗ₜ[k] qhY k p q) (1 ⊗ₜ[k] qhZ k p q)
    (by rw [show pL⁻¹ = algebraMap k L p⁻¹ from (map_inv₀ _ p).symm]; exact htmul qhZ_mul_qhX)
    (htmul qhZ_mul_qhY) (by rw [tmul_mul_tmul, tmul_mul_tmul, one_mul, smul_tmul',
      show qL • (1 : L) = q • (1 : L) by simp [qL, Algebra.smul_def], smul_tmul, ← tmul_sub,
      qhY_mul_qhX_sub])
  have hfwd (r : L) (u) : fwd (r ⊗ₜ[k] u) = algebraMap L B r * toB_k u :=
    (Algebra.TensorProduct.lift_tmul (R := k) (S := L) _ _ _ r u).trans rfl
  have h12 {x y} (ht : toB_k y = x) (hb : bwd x = 1 ⊗ₜ[k] y) :
      fwd (bwd x) = x ∧ bwd (fwd (1 ⊗ₜ[k] y)) = 1 ⊗ₜ[k] y :=
    ⟨by rw [hb, hfwd, map_one, one_mul, ht], by rw [hfwd, map_one, one_mul, ht, hb]⟩
  exact AlgEquiv.ofAlgHom fwd bwd (qhAlgHom_ext (h12 (qhLiftAlgHom_qhX ..)
    (qhLiftAlgHom_qhX ..)).1 (h12 (qhLiftAlgHom_qhY ..) (qhLiftAlgHom_qhY ..)).1
    (h12 (qhLiftAlgHom_qhZ ..) (qhLiftAlgHom_qhZ ..)).1) (Algebra.TensorProduct.ext
    (Subsingleton.elim _ _) (qhAlgHom_ext (h12 (qhLiftAlgHom_qhX ..) (qhLiftAlgHom_qhX ..)).2
      (h12 (qhLiftAlgHom_qhY ..) (qhLiftAlgHom_qhY ..)).2
      (h12 (qhLiftAlgHom_qhZ ..) (qhLiftAlgHom_qhZ ..)).2))

/-- **Theorem 3.1** (`arXiv:2402.03793v1`): if $p$ and $q$ are primitive $m$-th and $n$-th roots
of unity ($0 < m, 0 < n$) with $p q \ne 1$, then
$\mathrm{PI\text{-}deg}(\mathcal{H}_{p,q}) = \mathrm{lcm}(m, n)$. -/
theorem qh_piDegree_eq {k : Type*} [Field k] {p q : k} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hp : IsPrimitiveRoot p m) (hq : IsPrimitiveRoot q n)
    (hpq : p * q ≠ 1) : Algebra.piDegree (QuantumHeisenberg k p q) = Nat.lcm m n := by
  have hp₀ := hp.ne_zero hm.ne'; have hq₀ := hq.ne_zero hn.ne'; let L := AlgebraicClosure k
  have _ := qh_isDomain hp₀ hq₀; have _ := qh_isPrimeRing hp₀ hq₀
  have _ := (qh_isPI_iff hp₀ hq₀ hpq).mpr ⟨hp.isOfFinOrder hm.ne', hq.isOfFinOrder hn.ne'⟩
  have _ : Algebra.IsPI ℤ (QuantumHeisenberg k p q) :=
    (IsPrimeRing.isPI_int_iff_isPI_field k).mpr inferInstance
  have hpL := hp.map_of_injective (algebraMap k L).injective
  have hqL := hq.map_of_injective (algebraMap k L).injective
  have hpqL : algebraMap k L p * algebraMap k L q ≠ 1 :=
    fun h ↦ hpq ((algebraMap k L).injective (by simpa using h))
  let _ := qhV1_isSimpleModule hm hn hpL hqL hpqL one_ne_zero one_ne_zero one_ne_zero
  have hge_L := (qh_isSimpleModule_finrank_le_piDegree (hpL.ne_zero hm.ne') (hqL.ne_zero hn.ne')
    hpqL (hpL.isOfFinOrder hm.ne') (hqL.isOfFinOrder hn.ne')
    (V := qhV1 hm hn hpL hqL hpqL (1 : L) 1 1 one_ne_zero)).2.2.1
  rw [qhV1_finrank, ← (qhBaseChangeAlgEquiv k L p q).toRingEquiv.piDegree_eq,
    IsPrimeRing.piDegree_baseChange k L] at hge_L
  exact le_antisymm (qh_piDegree_le hm hn hp hq hpq) hge_L

/-- **Equation (3.1)** of `arXiv:2402.03793v1` (derivation-erasing PI-degree equality):
for roots of unity $p, q \in k^*$ with $p q \ne 1$,
$\mathrm{PI\text{-}deg}(\mathcal{H}_{p,q}) = \mathrm{PI\text{-}deg}(\mathcal{O}_\Lambda(k^3))$. -/
theorem qh_piDegree_eq_quantumAffineSpace {k : Type*} [Field k] {p q : k}
    (hp₀ : p ≠ 0) (hq₀ : q ≠ 0) (hpq : p * q ≠ 1)
    (hpfin : IsOfFinOrder p) (hqfin : IsOfFinOrder q) :
    Algebra.piDegree (QuantumHeisenberg k p q) =
      Algebra.piDegree (QuantumAffineSpace (qhLambda k p q)) := by
  let _ := hp₀; let _ := hq₀
  have hp := (IsPrimitiveRoot.iff_orderOf (ζ := p)).mpr rfl
  have hq := (IsPrimitiveRoot.iff_orderOf (ζ := q)).mpr rfl
  rw [qh_piDegree_eq hpfin.orderOf_pos hqfin.orderOf_pos hp hq hpq,
    quantumAffineSpace_qhLambda_piDegree_eq hpfin.orderOf_pos hqfin.orderOf_pos hp hq]

end Step3
end Papers.arxiv_2402_03793
