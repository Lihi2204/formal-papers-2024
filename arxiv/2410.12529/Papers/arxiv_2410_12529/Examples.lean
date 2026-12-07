module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Eashan Iyer, Kasra
   Mossayebi, Gregor Sanfey, "Hodge Theory for Entanglement Cohomology", arXiv:2410.12529 (v4),
   https://arxiv.org/abs/2410.12529v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12529.HodgeInnerProduct

/-!
# Two-Qubit Examples: Product vs. EPR Entangled State

This module formalizes Section 4 of *Hodge Theory for
Entanglement Cohomology* (`arXiv:2410.12529v4`) under standard Lean axioms, comparing the
two-qubit product state $\ket{\psi^{(P)}} = \ket{0_A 0_B}$ and the EPR entangled state
$\ket{\psi^{(E)}} = \frac{1}{\sqrt{2}}(\ket{0_A 0_B} + \ket{1_A 1_B})$ on
$\mathbb{C}^2 \otimes \mathbb{C}^2$: states, density matrices, support projections, full-system
and single-qubit restrictions, Schmidt ranks and flat spectra, coordinate $1$-form isomorphisms,
coboundary actions, cohomology dimensions ($0$ vs. $6$), explicit Hodge star and Hodge inner
product formulas, and the six harmonic representatives spanning a basis of $H^1(\rho_{AB}^{(E)})$.

## Main declarations

- `Papers.arxiv-2410.12529.TwoQubitSys`, `Papers.arxiv-2410.12529.twoQubitIdx`,
  `Papers.arxiv-2410.12529.twoQubitProductState`, `Papers.arxiv-2410.12529.twoQubitEntangledState`
- `Papers.arxiv-2410.12529.restrictOp_twoQubitProductDensity`,
  `Papers.arxiv-2410.12529.restrictOp_twoQubitEntangledDensity`,
  `Papers.arxiv-2410.12529.schmidtRank_twoQubitProductState`,
  `Papers.arxiv-2410.12529.schmidtRank_twoQubitEntangledState`
- `Papers.arxiv-2410.12529.twoQubitProductOneFormEquiv`,
  `Papers.arxiv-2410.12529.twoQubitEntangledOneFormEquiv`,
  `Papers.arxiv-2410.12529.finrank_entanglementCohomology_twoQubitProduct_one`,
  `Papers.arxiv-2410.12529.finrank_entanglementCohomology_twoQubitEntangled_one`
- `Papers.arxiv-2410.12529.hodgeStar_twoQubitProduct_one`,
  `Papers.arxiv-2410.12529.entanglementInner_twoQubitProduct_one`,
  `Papers.arxiv-2410.12529.hodgeStar_twoQubitEntangled_one`,
  `Papers.arxiv-2410.12529.entanglementInner_twoQubitEntangled_one`
- `Papers.arxiv-2410.12529.twoQubitEntangledRep`,
  `Papers.arxiv-2410.12529.twoQubitEntangledRep_mem_harmonic`,
  `Papers.arxiv-2410.12529.twoQubitEntangledRep_sub_notMem_exact`,
  `Papers.arxiv-2410.12529.twoQubitEntangledCohomologyBasis`

## Source correspondence

Corresponds to `pra_v2.tex` Section 4
(`\label{sec:two_qubit_example}`, lines 1534–1795): Equations (129)–(139); Equations
(140)–(148); and Equations
(149)–(154) (explicit Hodge star and Hodge inner product formulas).

## Formalization Notes

None.
-/

public section
noncomputable section
open Matrix
namespace Papers.arxiv_2410_12529

/-! ### 1. Two-Qubit System, Product State, and Entangled EPR State -/
section TwoQubitStates
/-- Subsystem type family for two qubits $\mathcal{H}_{AB} = \mathbb{C}^2 \otimes \mathbb{C}^2$. -/
abbrev TwoQubitSys : Fin 2 → Type := fun _ ↦ Fin 2
/-- Computational basis index $(a, b) \in \{0, 1\}^2$ of $\mathcal{H}_{AB}$. -/
def twoQubitIdx (a b : Fin 2) : FullIdx TwoQubitSys := fun i ↦ if i = 0 then a else b
theorem twoQubitIdx_def (a b i : Fin 2) : twoQubitIdx a b i = if i = 0 then a else b := by rfl
@[simp, grind =] theorem twoQubitIdx_zero (a b : Fin 2) : twoQubitIdx a b 0 = a := by rfl
@[simp, grind =] theorem twoQubitIdx_one (a b : Fin 2) : twoQubitIdx a b 1 = b := by rfl
@[simp] theorem twoQubitIdx_eta (x : FullIdx TwoQubitSys) : twoQubitIdx (x 0) (x 1) = x := by
  ext i; fin_cases i <;> rfl
@[simp] theorem twoQubitIdx_inj {a₁ b₁ a₂ b₂ : Fin 2} :
    twoQubitIdx a₁ b₁ = twoQubitIdx a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩,
   fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
/-- Canonical bijection between `Fin 2 × Fin 2` and `FullIdx TwoQubitSys`. -/
def twoQubitIdxEquiv : (Fin 2 × Fin 2) ≃ FullIdx TwoQubitSys :=
  { toFun := fun p ↦ twoQubitIdx p.1 p.2, invFun := fun x ↦ (x 0, x 1)
    left_inv := fun p ↦ by simp, right_inv := twoQubitIdx_eta }
@[simp] theorem twoQubitIdxEquiv_apply (p : Fin 2 × Fin 2) :
    twoQubitIdxEquiv p = twoQubitIdx p.1 p.2 := by rfl
@[simp] theorem twoQubitIdxEquiv_symm_apply (x : FullIdx TwoQubitSys) :
    twoQubitIdxEquiv.symm x = (x 0, x 1) := by rfl
theorem sum_twoQubitIdx {M : Type*} [AddCommMonoid M] (f : FullIdx TwoQubitSys → M) : ∑ x : FullIdx
    TwoQubitSys, f x = f (twoQubitIdx 0 0) + f (twoQubitIdx 0 1) + f (twoQubitIdx 1 0) + f
    (twoQubitIdx 1 1) := by
  rw [← Equiv.sum_comp twoQubitIdxEquiv, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, twoQubitIdxEquiv_apply]; abel
/-- Computational basis ket $\ket{a_A b_B} \in \mathcal{H}_{AB}$ for $a, b \in \{0, 1\}$. -/
def twoQubitBasisKet (a b : Fin 2) : FullState TwoQubitSys :=
  fun x ↦ if x = twoQubitIdx a b then 1 else 0
theorem twoQubitBasisKet_def (a b : Fin 2) (x : FullIdx TwoQubitSys) :
    twoQubitBasisKet a b x = if x = twoQubitIdx a b then 1 else 0 := by rfl
@[simp] theorem twoQubitBasisKet_self (a b : Fin 2) :
    twoQubitBasisKet a b (twoQubitIdx a b) = 1 := by simp [twoQubitBasisKet_def]
theorem twoQubitBasisKet_of_ne {a b : Fin 2} {x : FullIdx TwoQubitSys} (h : x ≠ twoQubitIdx a b) :
    twoQubitBasisKet a b x = 0 := by simp [twoQubitBasisKet_def, h]
@[simp] theorem twoQubitBasisKet_idx (a b c d : Fin 2) : twoQubitBasisKet a b (twoQubitIdx c d) =
    if c = a ∧ d = b then 1 else 0 := by simp [twoQubitBasisKet_def]
/-- The two-qubit product state $\ket{\psi^{(P)}} = \ket{0_A 0_B}$. -/
def twoQubitProductState : FullState TwoQubitSys := twoQubitBasisKet 0 0
theorem twoQubitProductState_def : twoQubitProductState = twoQubitBasisKet 0 0 := by rfl
@[simp] theorem twoQubitProductState_idx (a b : Fin 2) : twoQubitProductState (twoQubitIdx a b) =
    if a = 0 ∧ b = 0 then 1 else 0 := by rw [twoQubitProductState_def, twoQubitBasisKet_idx]
theorem twoQubitProductState_apply (x : FullIdx TwoQubitSys) :
    twoQubitProductState x = if x 0 = 0 ∧ x 1 = 0 then 1 else 0 := by
  conv_lhs => rw [← twoQubitIdx_eta x]
  exact twoQubitProductState_idx (x 0) (x 1)
theorem twoQubitProductState_eq_productState :
    twoQubitProductState = productState (fun _ (q : Fin 2) ↦ if q = 0 then 1 else 0) := by
  ext x; rw [twoQubitProductState_apply, productState_apply, Fin.prod_univ_two]
  by_cases h0 : x 0 = 0 <;> by_cases h1 : x 1 = 0 <;> simp [h0, h1]
theorem isProductState_twoQubitProductState : IsProductState twoQubitProductState := by
  rw [twoQubitProductState_eq_productState]; exact isProductState_productState _
theorem isNormalizedState_twoQubitProductState : IsNormalizedState twoQubitProductState := by
  rw [isNormalizedState_def, sum_twoQubitIdx]; simp
/-- The EPR state $\ket{\psi^{(E)}} = \frac{1}{\sqrt{2}}(\ket{0_A 0_B} + \ket{1_A 1_B})$. -/
def twoQubitEntangledState : FullState TwoQubitSys :=
  ((Real.sqrt 2 : ℂ))⁻¹ • (twoQubitBasisKet 0 0 + twoQubitBasisKet 1 1)
theorem twoQubitEntangledState_def : twoQubitEntangledState =
    ((Real.sqrt 2 : ℂ))⁻¹ • (twoQubitBasisKet 0 0 + twoQubitBasisKet 1 1) := by rfl
@[simp] theorem twoQubitEntangledState_idx (a b : Fin 2) : twoQubitEntangledState (twoQubitIdx a b)
    = if a = b then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := by
  rw [twoQubitEntangledState_def, Pi.smul_apply, Pi.add_apply, twoQubitBasisKet_idx,
    twoQubitBasisKet_idx, smul_eq_mul]; fin_cases a <;> fin_cases b <;> simp
theorem twoQubitEntangledState_apply (x : FullIdx TwoQubitSys) :
    twoQubitEntangledState x = if x 0 = x 1 then ((Real.sqrt 2 : ℂ))⁻¹ else 0 := by
  conv_lhs => rw [← twoQubitIdx_eta x]
  exact twoQubitEntangledState_idx (x 0) (x 1)
theorem isNormalizedState_twoQubitEntangledState : IsNormalizedState twoQubitEntangledState := by
  rw [isNormalizedState_def, sum_twoQubitIdx]
  simp only [twoQubitEntangledState_idx, ↓reduceIte, (by decide : ¬ ((0 : Fin 2) = 1)),
    (by decide : ¬ ((1 : Fin 2) = 0)), norm_zero, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
/-- Density matrix $\rho_{AB}^{(P)} = \ket{\psi^{(P)}}\bra{\psi^{(P)}}$ of the product state. -/
abbrev twoQubitProductDensity : FullOp TwoQubitSys := pureDensityMatrix twoQubitProductState
theorem twoQubitProductDensity_def :
    twoQubitProductDensity = pureDensityMatrix twoQubitProductState := by rfl
theorem twoQubitProductDensity_apply (x y : FullIdx TwoQubitSys) : twoQubitProductDensity x y =
    if x = twoQubitIdx 0 0 ∧ y = twoQubitIdx 0 0 then 1 else 0 := by
  rw [twoQubitProductDensity_def, pureDensityMatrix_apply, twoQubitProductState_def,
    twoQubitBasisKet_def, twoQubitBasisKet_def]
  by_cases hx : x = twoQubitIdx 0 0 <;> by_cases hy : y = twoQubitIdx 0 0 <;> simp [hx, hy]
/-- Density matrix $\rho_{AB}^{(E)} = \ket{\psi^{(E)}}\bra{\psi^{(E)}}$ of the EPR state. -/
abbrev twoQubitEntangledDensity : FullOp TwoQubitSys := pureDensityMatrix twoQubitEntangledState
theorem twoQubitEntangledDensity_def :
    twoQubitEntangledDensity = pureDensityMatrix twoQubitEntangledState := by rfl
private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]
theorem twoQubitEntangledDensity_apply (x y : FullIdx TwoQubitSys) : twoQubitEntangledDensity x y =
    if (x = twoQubitIdx 0 0 ∨ x = twoQubitIdx 1 1) ∧ (y = twoQubitIdx 0 0 ∨ y = twoQubitIdx 1 1)
    then (2⁻¹ : ℂ) else 0 := by
  have eq_iff (u : FullIdx TwoQubitSys) :
      (u = twoQubitIdx 0 0 ∨ u = twoQubitIdx 1 1) ↔ u 0 = u 1 := by
    conv_lhs => rw [← twoQubitIdx_eta u]
    simp only [twoQubitIdx_inj]; generalize u 0 = a; generalize u 1 = b
    fin_cases a <;> fin_cases b <;> decide
  simp only [eq_iff]; rw [twoQubitEntangledDensity_def, pureDensityMatrix_apply,
    twoQubitEntangledState_apply, twoQubitEntangledState_apply]
  by_cases hx : x 0 = x 1 <;> by_cases hy : y 0 = y 1 <;> simp [hx, hy, inv_sqrt_two_mul_self]
@[simp] theorem supportProj_twoQubitProductDensity :
    supportProj twoQubitProductDensity = twoQubitProductDensity := by
  rw [twoQubitProductDensity_def,
    supportProj_pureDensityMatrix_of_ne_zero isNormalizedState_twoQubitProductState.ne_zero,
    isNormalizedState_twoQubitProductState, Complex.ofReal_one, inv_one, one_smul]
@[simp] theorem supportProj_twoQubitEntangledDensity :
    supportProj twoQubitEntangledDensity = twoQubitEntangledDensity := by
  rw [twoQubitEntangledDensity_def,
    supportProj_pureDensityMatrix_of_ne_zero isNormalizedState_twoQubitEntangledState.ne_zero,
    isNormalizedState_twoQubitEntangledState, Complex.ofReal_one, inv_one, one_smul]
end TwoQubitStates

/-! ### 2. Full-System Restrictions, Reduced Density Matrices, and Subsystem Restrictions -/
section RestrictionsAndReducedStates
private lemma pureDensityMatrix_mul_mul_pureDensityMatrix {m : Type*} [Fintype m] (ψ : m → ℂ) (O :
    Matrix m m ℂ) : pureDensityMatrix ψ * O * pureDensityMatrix ψ = (∑ u : m, ∑ v : m, star (ψ u) *
    O u v * ψ v) • pureDensityMatrix ψ := by
  ext x y; simp only [Matrix.mul_apply, pureDensityMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- **Full-System Restriction for $\rho_{AB}^{(P)}$**:
$\mathcal{O}_{AB}\big|_{\rho_{AB}^{(P)}} = \mathcal{O}_{00,00} \rho_{AB}^{(P)}$. -/
theorem restrictOp_twoQubitProductDensity (O : FullOp TwoQubitSys) : restrictOp
    twoQubitProductDensity O = O (twoQubitIdx 0 0) (twoQubitIdx 0 0) • twoQubitProductDensity := by
  rw [restrictOp_def, supportProj_twoQubitProductDensity,
    pureDensityMatrix_mul_mul_pureDensityMatrix]
  congr 1; rw [sum_twoQubitIdx]; simp [sum_twoQubitIdx]
/-- **Full-System Restriction for $\rho_{AB}^{(E)}$**: $\mathcal{O}_{AB}\big|_{\rho_{AB}^{(E)}} =
\frac{1}{2}(\mathcal{O}_{00,00} + \mathcal{O}_{00,11} + \mathcal{O}_{11,00} +
\mathcal{O}_{11,11})\,\rho_{AB}^{(E)}$. -/
theorem restrictOp_twoQubitEntangledDensity (O : FullOp TwoQubitSys) : restrictOp
    twoQubitEntangledDensity O = ((O (twoQubitIdx 0 0) (twoQubitIdx 0 0) + O (twoQubitIdx 0 0)
    (twoQubitIdx 1 1) + O (twoQubitIdx 1 1) (twoQubitIdx 0 0) + O (twoQubitIdx 1 1) (twoQubitIdx 1
    1)) / 2) • twoQubitEntangledDensity := by
  rw [restrictOp_def, supportProj_twoQubitEntangledDensity,
    pureDensityMatrix_mul_mul_pureDensityMatrix]
  congr 1; rw [sum_twoQubitIdx]; simp only [sum_twoQubitIdx, twoQubitEntangledState_idx, ↓reduceIte,
    (by decide : ¬ ((0 : Fin 2) = 1)), (by decide : ¬ ((1 : Fin 2) = 0)), star_zero, zero_mul,
    mul_zero, add_zero]
  have h2 : star (((Real.sqrt 2 : ℂ))⁻¹) * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, inv_sqrt_two_mul_self]
  linear_combination
    (O (twoQubitIdx 0 0) (twoQubitIdx 0 0) + O (twoQubitIdx 0 0) (twoQubitIdx 1 1) +
      O (twoQubitIdx 1 1) (twoQubitIdx 0 0) + O (twoQubitIdx 1 1) (twoQubitIdx 1 1)) * h2
/-- Canonical bijection between `Fin 2` and `SubsysIdx TwoQubitSys {i}` for $i \in \{0, 1\}$. -/
def singleQubitSubsysIdxEquiv (i : Fin 2) : Fin 2 ≃ SubsysIdx TwoQubitSys {i} :=
  { toFun := fun q _ ↦ q, invFun := fun u ↦ u ⟨i, Finset.mem_singleton_self i⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun u ↦ by ext ⟨j, hj⟩; obtain rfl := Finset.mem_singleton.mp hj; rfl }
@[simp, grind =] theorem singleQubitSubsysIdxEquiv_apply (i q : Fin 2)
    (j : ({i} : Finset (Fin 2))) : singleQubitSubsysIdxEquiv i q j = q := by rfl
@[simp, grind =] theorem singleQubitSubsysIdxEquiv_symm_apply (i : Fin 2)
    (u : SubsysIdx TwoQubitSys {i}) :
    (singleQubitSubsysIdxEquiv i).symm u = u ⟨i, Finset.mem_singleton_self i⟩ := by rfl
/-- Canonical $\mathbb{C}$-linear isomorphism between $M_2(\mathbb{C})$ and
`SubsysOp TwoQubitSys {i}`. -/
def singleQubitOpEquiv (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ ≃ₗ[ℂ] SubsysOp TwoQubitSys {i} :=
  { toFun := fun M ↦
      M.submatrix (singleQubitSubsysIdxEquiv i).symm (singleQubitSubsysIdxEquiv i).symm
    invFun := fun A ↦ A.submatrix (singleQubitSubsysIdxEquiv i) (singleQubitSubsysIdxEquiv i)
    left_inv := fun _ ↦ by ext; rfl, map_add' := fun _ _ ↦ by ext; rfl
    right_inv := fun _ ↦ by ext; simp only [submatrix_apply, Equiv.apply_symm_apply]
    map_smul' := fun _ _ ↦ by ext; rfl }
@[simp, grind =] theorem singleQubitOpEquiv_apply (i : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (u v : SubsysIdx TwoQubitSys {i}) : singleQubitOpEquiv i M u v =
      M ((singleQubitSubsysIdxEquiv i).symm u) ((singleQubitSubsysIdxEquiv i).symm v) := by rfl
@[simp, grind =] theorem singleQubitOpEquiv_symm_apply (i : Fin 2) (A : SubsysOp TwoQubitSys {i})
    (r c : Fin 2) : (singleQubitOpEquiv i).symm A r c =
      A (singleQubitSubsysIdxEquiv i r) (singleQubitSubsysIdxEquiv i c) := by rfl
@[simp] theorem singleQubitOpEquiv_one (i : Fin 2) : singleQubitOpEquiv i 1 = (1 : SubsysOp
    TwoQubitSys {i}) := by
  ext u v; simp only [singleQubitOpEquiv_apply, Matrix.one_apply]
  exact if_congr (singleQubitSubsysIdxEquiv i).symm.injective.eq_iff rfl rfl
theorem singleQubitOpEquiv_mul (i : Fin 2) (M N : Matrix (Fin 2) (Fin 2) ℂ) : singleQubitOpEquiv i
    (M * N) = singleQubitOpEquiv i M * singleQubitOpEquiv i N := by
  ext u v; simp only [singleQubitOpEquiv_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp (singleQubitSubsysIdxEquiv i).symm _).symm
@[simp] theorem singleQubitOpEquiv_conjTranspose (i : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitOpEquiv i M)ᴴ = singleQubitOpEquiv i Mᴴ := by ext; rfl
@[simp] theorem trace_singleQubitOpEquiv (i : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitOpEquiv i M).trace = M.trace := by
  simp only [Matrix.trace, diag_apply, singleQubitOpEquiv_apply]
  exact Equiv.sum_comp (singleQubitSubsysIdxEquiv i).symm fun r ↦ M r r
/-- Single-qubit ground-state projector $\ket{0}\bra{0} = \mathrm{diag}(1, 0)$. -/
def twoQubitProjZero : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0
theorem twoQubitProjZero_def :
    twoQubitProjZero = Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else 0 := by rfl
@[simp] theorem twoQubitProjZero_apply (r c : Fin 2) :
    twoQubitProjZero r c = if r = 0 ∧ c = 0 then 1 else 0 := by rfl
@[simp] theorem twoQubitProjZero_conjTranspose : twoQubitProjZeroᴴ = twoQubitProjZero := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [twoQubitProjZero_apply]
@[simp] theorem twoQubitProjZero_mul_self : twoQubitProjZero * twoQubitProjZero = twoQubitProjZero
    := by ext r c; rw [Matrix.mul_apply, Fin.sum_univ_two]; fin_cases r <;> fin_cases c <;> simp
@[simp] theorem trace_twoQubitProjZero : twoQubitProjZero.trace = 1 := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp
private def complSingletonIdxEquiv (i : Fin 2) : Fin 2 ≃ SubsysIdx TwoQubitSys ({i}ᶜ) :=
  { toFun := fun q _ ↦ q, invFun := fun z ↦ z ⟨1 - i, by fin_cases i <;> decide⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun z ↦ by
      ext ⟨j, hj⟩; obtain rfl : j = 1 - i := by fin_cases i <;> fin_cases j <;> simp_all
      rfl }
private lemma subsysSplit_symm_singleton (i : Fin 2) (w : SubsysIdx TwoQubitSys {i}) (q : Fin 2) :
    (subsysSplit {i}).symm (w, complSingletonIdxEquiv i q) = if i = 0 then twoQubitIdx
    ((singleQubitSubsysIdxEquiv i).symm w) q else twoQubitIdx q ((singleQubitSubsysIdxEquiv i).symm
    w) := by ext j; rw [subsysSplit_symm_apply]; fin_cases i <;> fin_cases j <;> rfl
private lemma subsysSplit_symm_singleton' (i : Fin 2) (w : SubsysIdx TwoQubitSys {i}) (z :
    SubsysIdx TwoQubitSys ({i}ᶜ)) : (subsysSplit {i}).symm (w, z) = if i = 0 then twoQubitIdx
    ((singleQubitSubsysIdxEquiv i).symm w) ((complSingletonIdxEquiv i).symm z) else twoQubitIdx
    ((complSingletonIdxEquiv i).symm z) ((singleQubitSubsysIdxEquiv i).symm w) := by
  conv_lhs => rw [← (complSingletonIdxEquiv i).apply_symm_apply z]
  exact subsysSplit_symm_singleton i w _
/-- **Single-Qubit Reduced Density Matrices of $\rho_{AB}^{(P)}$**:
$\rho_A^{(P)} = \rho_B^{(P)} = \ket{0}\bra{0}$. -/
theorem reducedDensity_twoQubitProduct_singleton (i : Fin 2) : reducedDensity
    twoQubitProductDensity {i} = singleQubitOpEquiv i twoQubitProjZero := by
  ext u v; rw [reducedDensity_def, partialTraceTo_apply,
    ← Equiv.sum_comp (complSingletonIdxEquiv i), Fin.sum_univ_two, singleQubitOpEquiv_apply,
    twoQubitProjZero_apply, subsysSplit_symm_singleton, subsysSplit_symm_singleton,
    subsysSplit_symm_singleton, subsysSplit_symm_singleton, twoQubitProductDensity_apply,
    twoQubitProductDensity_apply]
  generalize (singleQubitSubsysIdxEquiv i).symm u = ru
  generalize (singleQubitSubsysIdxEquiv i).symm v = rv
  fin_cases i <;> fin_cases ru <;> fin_cases rv <;> simp
theorem reducedSupportProj_twoQubitProduct_singleton (i : Fin 2) : reducedSupportProj
    twoQubitProductDensity {i} = singleQubitOpEquiv i twoQubitProjZero := by
  rw [reducedSupportProj_def, reducedDensity_twoQubitProduct_singleton]
  refine supportProj_eq_self_of_isHermitian_of_mul_self ?_
    (by rw [← singleQubitOpEquiv_mul, twoQubitProjZero_mul_self])
  change (singleQubitOpEquiv i twoQubitProjZero)ᴴ = _
  rw [singleQubitOpEquiv_conjTranspose, twoQubitProjZero_conjTranspose]
/-- **Single-Qubit Reduced Density Matrices of $\rho_{AB}^{(E)}$**:
$\rho_A^{(E)} = \rho_B^{(E)} = \frac{1}{2} I_2$. -/
theorem reducedDensity_twoQubitEntangled_singleton (i : Fin 2) : reducedDensity
    twoQubitEntangledDensity {i} = (2⁻¹ : ℂ) • (1 : SubsysOp TwoQubitSys {i}) := by
  ext u v; rw [reducedDensity_def, partialTraceTo_apply,
    ← Equiv.sum_comp (complSingletonIdxEquiv i), Fin.sum_univ_two, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, subsysSplit_symm_singleton, subsysSplit_symm_singleton,
    subsysSplit_symm_singleton, subsysSplit_symm_singleton, twoQubitEntangledDensity_apply,
    twoQubitEntangledDensity_apply]
  simp only [((singleQubitSubsysIdxEquiv i).symm.injective.eq_iff).symm]
  generalize (singleQubitSubsysIdxEquiv i).symm u = ru
  generalize (singleQubitSubsysIdxEquiv i).symm v = rv
  fin_cases i <;> fin_cases ru <;> fin_cases rv <;> simp
theorem reducedSupportProj_twoQubitEntangled_singleton (i : Fin 2) : reducedSupportProj
    twoQubitEntangledDensity {i} = 1 := by
  have hzero := one_sub_supportProj_mul_self (pureReducedPosSemidef twoQubitEntangledState {i})
  rw [← reducedSupportProj_def twoQubitEntangledDensity {i},
    reducedDensity_twoQubitEntangled_singleton, Matrix.mul_smul, Matrix.mul_one,
    smul_eq_zero] at hzero
  exact (sub_eq_zero.mp (hzero.resolve_left (by norm_num))).symm
theorem schmidtRank_twoQubitProduct_singleton (i : Fin 2) :
    schmidtRank twoQubitProductState {i} = 1 := by
  have htr := trace_supportProj (pureReducedPosSemidef twoQubitProductState {i})
  rw [← reducedSupportProj_def twoQubitProductDensity {i},
    reducedSupportProj_twoQubitProduct_singleton, trace_singleQubitOpEquiv,
    trace_twoQubitProjZero] at htr; exact_mod_cast htr.symm
@[simp] theorem schmidtRank_twoQubitProductState : schmidtRank twoQubitProductState {0} = 1 :=
  schmidtRank_twoQubitProduct_singleton 0
theorem schmidtRank_twoQubitEntangled_singleton (i : Fin 2) :
    schmidtRank twoQubitEntangledState {i} = 2 := by
  have htr := trace_supportProj (pureReducedPosSemidef twoQubitEntangledState {i})
  rw [← reducedSupportProj_def twoQubitEntangledDensity {i},
    reducedSupportProj_twoQubitEntangled_singleton, ← singleQubitOpEquiv_one i,
    trace_singleQubitOpEquiv, Matrix.trace_one, Fintype.card_fin] at htr; exact_mod_cast htr.symm
@[simp] theorem schmidtRank_twoQubitEntangledState : schmidtRank twoQubitEntangledState {0} = 2 :=
  schmidtRank_twoQubitEntangled_singleton 0
/-- $\ket{\psi^{(E)}}$ is an entangled state ($\neg \mathrm{IsProductState}\,\ket{\psi^{(E)}}$). -/
theorem isEntangledState_twoQubitEntangledState : IsEntangledState twoQubitEntangledState := by
  rw [isEntangledState_iff,
    bipartite_isProductState_iff_schmidtRank_eq_one isNormalizedState_twoQubitEntangledState,
    schmidtRank_twoQubitEntangledState]; decide
private lemma schmidtCoeff_eq_of_reducedDensity_eq_smul (ψ : FullState TwoQubitSys)
    (I : Finset (Fin 2)) {c : ℝ} (hc : 0 < c)
    (hρ : reducedDensity (pureDensityMatrix ψ) I =
      ((c ^ 2 : ℝ) : ℂ) • reducedSupportProj (pureDensityMatrix ψ) I)
    (a : SchmidtIdx ψ I) : schmidtCoeff ψ I a = c := by
  let hρI := pureReducedPosSemidef ψ I; let W := Matrix.supportIsometry hρI
  have hWW : Wᴴ * W = 1 := Matrix.conjTranspose_mul_supportIsometry hρI
  have hW_conj : W * Matrix.supportState hρI * Wᴴ = ((c ^ 2 : ℝ) : ℂ) • (W * Wᴴ) :=
    (Matrix.supportIsometry_conj_supportState hρI).trans
      (hρ.trans (congrArg (((c ^ 2 : ℝ) : ℂ) • ·)
        ((reducedSupportProj_def _ I).trans (supportProj_of_posSemidef hρI))))
  have hdiag : Matrix.supportState hρI = ((c ^ 2 : ℝ) : ℂ) • 1 := by
    calc Matrix.supportState hρI
        = (Wᴴ * W) * Matrix.supportState hρI * (Wᴴ * W) := by
          rw [hWW, Matrix.one_mul, Matrix.mul_one]
      _ = Wᴴ * (W * Matrix.supportState hρI * Wᴴ) * W := by simp only [Matrix.mul_assoc]
      _ = ((c ^ 2 : ℝ) : ℂ) • ((Wᴴ * W) * (Wᴴ * W)) := by
          rw [hW_conj, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      _ = ((c ^ 2 : ℝ) : ℂ) • 1 := by rw [hWW, Matrix.mul_one]
  have ha := congr_fun₂ (Matrix.supportState_eq_diagonal hρI ▸ hdiag) a a
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte,
    smul_eq_mul, mul_one] at ha
  have heig : (pureReducedPosSemidef ψ I).1.eigenvalues a = c ^ 2 := Complex.ofReal_inj.mp ha
  rw [schmidtCoeff_def, heig, Real.sqrt_sq hc.le]
theorem hasFlatSpectrumAtDegree_twoQubitProduct_one : HasFlatSpectrumAtDegree twoQubitProductState
    1 1 := by
  rw [hasFlatSpectrumAtDegree_iff]; rintro ⟨I, hI⟩ a; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
  refine schmidtCoeff_eq_of_reducedDensity_eq_smul twoQubitProductState {i} zero_lt_one ?_ a
  rw [reducedDensity_twoQubitProduct_singleton, reducedSupportProj_twoQubitProduct_singleton,
    one_pow, Complex.ofReal_one, one_smul]
theorem hasFlatSpectrumAtDegree_twoQubitEntangled_one : HasFlatSpectrumAtDegree
    twoQubitEntangledState 1 (Real.sqrt 2)⁻¹ := by
  rw [hasFlatSpectrumAtDegree_iff]; rintro ⟨I, hI⟩ a; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI
  have hc : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  refine schmidtCoeff_eq_of_reducedDensity_eq_smul twoQubitEntangledState {i} hc ?_ a
  rw [reducedDensity_twoQubitEntangled_singleton, reducedSupportProj_twoQubitEntangled_singleton,
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_inv, Complex.ofReal_ofNat]
/-- **Single-Qubit Operator Restriction for $\rho_A^{(P)}$ and $\rho_B^{(P)}$**:
$\mathfrak{o}\big|_{\rho_{\{i\}}^{(P)}} = \mathfrak{o}_{00} \ket{0}\bra{0}$. -/
theorem restrictOp_twoQubitProduct_singleton (i : Fin 2) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    restrictOp (reducedDensity twoQubitProductDensity {i}) (singleQubitOpEquiv i M) = M 0 0 •
    singleQubitOpEquiv i twoQubitProjZero := by
  rw [restrictOp_def, ← reducedSupportProj_def twoQubitProductDensity {i},
    reducedSupportProj_twoQubitProduct_singleton, ← singleQubitOpEquiv_mul,
    ← singleQubitOpEquiv_mul, ← map_smul]
  congr 1; ext r c; simp only [Matrix.mul_apply, Fin.sum_univ_two, twoQubitProjZero_apply,
    Matrix.smul_apply, smul_eq_mul]; fin_cases r <;> fin_cases c <;> simp
/-- **Single-Qubit Operator Restriction for $\rho_A^{(E)}$ and $\rho_B^{(E)}$**:
$\mathfrak{o}\big|_{\rho_{\{i\}}^{(E)}} = \mathfrak{o}$. -/
@[simp] theorem restrictOp_twoQubitEntangled_singleton (i : Fin 2) (O : SubsysOp TwoQubitSys {i}) :
    restrictOp (reducedDensity twoQubitEntangledDensity {i}) O = O := by
  rw [restrictOp_def, ← reducedSupportProj_def twoQubitEntangledDensity {i},
    reducedSupportProj_twoQubitEntangled_singleton, Matrix.one_mul, Matrix.mul_one]
end RestrictionsAndReducedStates

/-! ### 3. Coordinate Parameterizations of $\Omega^1$, Coboundaries, and Cohomology $H^1$ -/
section OneFormsAndCohomology
theorem finrank_entanglementForm_twoQubitProduct_two : Module.finrank ℂ (EntanglementForm
  twoQubitProductDensity 2) = 1 := bipartite_finrank_entanglementForm_two
  isNormalizedState_twoQubitProductState
theorem finrank_entanglementForm_twoQubitEntangled_two : Module.finrank ℂ (EntanglementForm
  twoQubitEntangledDensity 2) = 1 := bipartite_finrank_entanglementForm_two
  isNormalizedState_twoQubitEntangledState
theorem finrank_entanglementForm_twoQubitProduct_one : Module.finrank ℂ (EntanglementForm
    twoQubitProductDensity 1) = 2 := by
  rw [bipartite_finrank_entanglementForm_one, schmidtRank_twoQubitProductState]; norm_num
theorem finrank_entanglementForm_twoQubitEntangled_one : Module.finrank ℂ (EntanglementForm
    twoQubitEntangledDensity 1) = 8 := by
  rw [bipartite_finrank_entanglementForm_one, schmidtRank_twoQubitEntangledState]; norm_num
private lemma eq_singleton_zero_or_one_of_card_one (I : {I : Finset (Fin 2) // I.card = 1}) : I =
    ⟨{0}, rfl⟩ ∨ I = ⟨{1}, rfl⟩ := by
  rcases I with ⟨s, hs⟩; obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
  fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma singleton_one_ne_zero : ({1} : Finset (Fin 2)) ≠ {0} := by
  intro h; have := Finset.mem_singleton_self (1 : Fin 2); rw [h] at this; simp at this
private lemma compl_singleton_zero : ({0} : Finset (Fin 2))ᶜ = {1} := by ext j; fin_cases j <;> simp
private lemma compl_singleton_one : ({1} : Finset (Fin 2))ᶜ = {0} := by ext j; fin_cases j <;> simp
private lemma univ_fin_two_eq_pair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
  ext j; fin_cases j <;> simp
private lemma union_singleton_zero_one : ({0} : Finset (Fin 2)) ∪ {1} = Finset.univ := by
  ext j; fin_cases j <;> simp
private lemma disjoint_singleton_zero_one : Disjoint ({0} : Finset (Fin 2)) {1} := by
  rw [Finset.disjoint_singleton]; decide
private lemma sum_card_one_fin_two {M : Type*} [AddCommMonoid M] (f : {I : Finset (Fin 2) // I.card
    = 1} → M) : ∑ I : {I : Finset (Fin 2) // I.card = 1}, f I = f ⟨{0}, rfl⟩ + f ⟨{1}, rfl⟩ := by
  let i₀ : {I : Finset (Fin 2) // I.card = 1} := ⟨{0}, rfl⟩
  let i₁ : {I : Finset (Fin 2) // I.card = 1} := ⟨{1}, rfl⟩
  have hne : i₀ ≠ i₁ := fun h ↦ singleton_one_ne_zero.symm (congrArg Subtype.val h)
  have huniv : (Finset.univ : Finset {I : Finset (Fin 2) // I.card = 1}) = {i₀, i₁} := by
    ext I; rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;> simp [i₀, i₁]
  rw [huniv, Finset.sum_pair hne]
private def twoQubitProductPairRawTuple (a b : ℂ) : RawFormTuple TwoQubitSys 1 :=
  fun I ↦ (if I.1 = {0} then a else b) • reducedSupportProj twoQubitProductDensity I.1
@[simp] private lemma twoQubitProductPairRawTuple_zero (a b : ℂ) :
    twoQubitProductPairRawTuple a b ⟨{0}, rfl⟩ = a • singleQubitOpEquiv 0 twoQubitProjZero := by
  simp [twoQubitProductPairRawTuple, reducedSupportProj_twoQubitProduct_singleton]
@[simp] private lemma twoQubitProductPairRawTuple_one (a b : ℂ) :
    twoQubitProductPairRawTuple a b ⟨{1}, rfl⟩ = b • singleQubitOpEquiv 1 twoQubitProjZero := by
  simp [twoQubitProductPairRawTuple, reducedSupportProj_twoQubitProduct_singleton]
/-- **Coordinate Parameterization of $\Omega^1(\rho_{AB}^{(P)})$**: linear isomorphism
$\mathbb{C}^2 \simeq_{\mathbb{C}} \Omega^1(\rho_{AB}^{(P)})$ sending $(a, b)$ to
$(a \ket{0}\bra{0}, b \ket{0}\bra{0})$. -/
def twoQubitProductOneFormEquiv : (ℂ × ℂ) ≃ₗ[ℂ] EntanglementForm twoQubitProductDensity 1 where
  toFun p := ⟨twoQubitProductPairRawTuple p.1 p.2, fun I ↦ by
    rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;>
      simp [← reducedSupportProj_twoQubitProduct_singleton, restrictOp_smul,
        reducedSupportProj_def, restrictOp_supportProj]⟩
  invFun ω := (ω.1 ⟨{0}, rfl⟩ (singleQubitSubsysIdxEquiv 0 0) (singleQubitSubsysIdxEquiv 0 0),
    ω.1 ⟨{1}, rfl⟩ (singleQubitSubsysIdxEquiv 1 0) (singleQubitSubsysIdxEquiv 1 0))
  left_inv := by rintro ⟨a, b⟩; ext <;> simp
  right_inv ω := EntanglementForm.ext fun I ↦ by
    have h (i : Fin 2) : ω.1 ⟨{i}, Finset.card_singleton i⟩ (singleQubitSubsysIdxEquiv i 0)
        (singleQubitSubsysIdxEquiv i 0) • singleQubitOpEquiv i twoQubitProjZero =
        ω.1 ⟨{i}, Finset.card_singleton i⟩ := by
      let Ii : {I : Finset (Fin 2) // I.card = 1} := ⟨{i}, Finset.card_singleton i⟩
      conv_rhs => rw [← ω.2 Ii, ← (singleQubitOpEquiv i).apply_symm_apply (ω.1 Ii)]
      rw [restrictOp_twoQubitProduct_singleton]; rfl
    rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl
    · exact (twoQubitProductPairRawTuple_zero _ _).trans (h 0)
    · exact (twoQubitProductPairRawTuple_one _ _).trans (h 1)
  map_add' p q := EntanglementForm.ext fun I ↦ by
    rw [Submodule.coe_add, Pi.add_apply]
    rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;> simp [add_smul]
  map_smul' c p := EntanglementForm.ext fun I ↦ by
    rw [SetLike.val_smul, Pi.smul_apply]
    rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;> simp [mul_smul]
@[simp] theorem twoQubitProductOneFormEquiv_coe_zero (a b : ℂ) :
    (twoQubitProductOneFormEquiv (a, b)).1 ⟨{0}, rfl⟩ = a • singleQubitOpEquiv 0 twoQubitProjZero :=
  twoQubitProductPairRawTuple_zero a b
@[simp] theorem twoQubitProductOneFormEquiv_coe_one (a b : ℂ) :
    (twoQubitProductOneFormEquiv (a, b)).1 ⟨{1}, rfl⟩ = b • singleQubitOpEquiv 1 twoQubitProjZero :=
  twoQubitProductPairRawTuple_one a b
private def twoQubitPairRawTuple (A B : Matrix (Fin 2) (Fin 2) ℂ) : RawFormTuple TwoQubitSys 1 :=
  fun I ↦ if h0 : I.1 = {0} then castSubsysOp h0.symm (singleQubitOpEquiv 0 A)
    else if h1 : I.1 = {1} then castSubsysOp h1.symm (singleQubitOpEquiv 1 B) else 0
@[simp] private lemma twoQubitPairRawTuple_zero (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitPairRawTuple A B ⟨{0}, rfl⟩ = singleQubitOpEquiv 0 A := by
  dsimp only [twoQubitPairRawTuple]; rw [dite_eq_left_of_eq_true (eq_true rfl), castSubsysOp_rfl]
@[simp] private lemma twoQubitPairRawTuple_one (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitPairRawTuple A B ⟨{1}, rfl⟩ = singleQubitOpEquiv 1 B := by
  dsimp only [twoQubitPairRawTuple]; rw [dite_eq_right_of_eq_false (eq_false singleton_one_ne_zero),
    dite_eq_left_of_eq_true (eq_true rfl), castSubsysOp_rfl]
/-- **Coordinate Parameterization of $\Omega^1(\rho_{AB}^{(E)})$**: linear isomorphism
$(M_2(\mathbb{C}) \times M_2(\mathbb{C})) \simeq_{\mathbb{C}} \Omega^1(\rho_{AB}^{(E)})$. -/
def twoQubitEntangledOneFormEquiv : (Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ) ≃ₗ[ℂ]
    EntanglementForm twoQubitEntangledDensity 1 where
  toFun p := ⟨twoQubitPairRawTuple p.1 p.2, fun I ↦ by
    rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;> simp⟩
  invFun ω :=
    ((singleQubitOpEquiv 0).symm (ω.1 ⟨{0}, rfl⟩), (singleQubitOpEquiv 1).symm (ω.1 ⟨{1}, rfl⟩))
  left_inv := by rintro ⟨A, B⟩; ext r c <;> simp
  right_inv ω := EntanglementForm.ext fun I ↦ by
    rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;> simp
  map_add' p q := EntanglementForm.ext fun I ↦ by
    rw [Submodule.coe_add, Pi.add_apply]
    rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;> simp [map_add]
  map_smul' c p := EntanglementForm.ext fun I ↦ by
    rw [SetLike.val_smul, Pi.smul_apply]
    rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;> simp [map_smul]
@[simp] theorem twoQubitEntangledOneFormEquiv_coe_zero (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoQubitEntangledOneFormEquiv (A, B)).1 ⟨{0}, rfl⟩ = singleQubitOpEquiv 0 A :=
  twoQubitPairRawTuple_zero A B
@[simp] theorem twoQubitEntangledOneFormEquiv_coe_one (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoQubitEntangledOneFormEquiv (A, B)).1 ⟨{1}, rfl⟩ = singleQubitOpEquiv 1 B :=
  twoQubitPairRawTuple_one A B
@[simp] theorem twoQubitEntangledOneFormEquiv_symm_apply
    (ω : EntanglementForm twoQubitEntangledDensity 1) : twoQubitEntangledOneFormEquiv.symm ω =
      ((singleQubitOpEquiv 0).symm (ω.1 ⟨{0}, rfl⟩),
       (singleQubitOpEquiv 1).symm (ω.1 ⟨{1}, rfl⟩)) := by rfl
/-- **Action of $d^0$ for $\rho_{AB}^{(P)}$**:
$d^{(P)}(\lambda) = (\lambda \ket{0}\bra{0}, \lambda \ket{0}\bra{0})$. -/
theorem coboundaryZero_twoQubitProduct (lam : ℂ) : coboundaryZero twoQubitProductDensity lam =
    twoQubitProductOneFormEquiv (lam, lam) := EntanglementForm.ext fun I ↦ by
  rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;>
    simp [reducedSupportProj_twoQubitProduct_singleton]
/-- **Action of $d^0$ for $\rho_{AB}^{(E)}$**: $d^{(E)}(\lambda) = (\lambda I_2, \lambda I_2)$. -/
theorem coboundaryZero_twoQubitEntangled (lam : ℂ) : coboundaryZero twoQubitEntangledDensity lam =
    twoQubitEntangledOneFormEquiv (lam • 1, lam • 1) := EntanglementForm.ext fun I ↦ by
  rcases eq_singleton_zero_or_one_of_card_one I with rfl | rfl <;>
    simp [reducedSupportProj_twoQubitEntangled_singleton]
private lemma exactFormSubmodule_one_eq_range_coboundaryZero {ψ : FullState TwoQubitSys} (hψ :
    IsNormalizedState ψ) : ExactFormSubmodule (pureDensityMatrix ψ) 1 = LinearMap.range
    (coboundaryZero (pureDensityMatrix ψ)) := by
  rw [exactFormSubmodule_succ,
    ← entanglementDiff_zero_comp_entanglementFormZeroEquiv hψ.isDensityMatrix_pureDensityMatrix,
    LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range _)]
theorem finrank_exactFormSubmodule_twoQubitProduct_one : Module.finrank ℂ (ExactFormSubmodule
    twoQubitProductDensity 1) = 1 := by
  have hinj : Function.Injective (coboundaryZero twoQubitProductDensity) := fun c₁ c₂ hc ↦
    (Prod.mk.inj (twoQubitProductOneFormEquiv.injective ((coboundaryZero_twoQubitProduct
      c₁).symm.trans (hc.trans (coboundaryZero_twoQubitProduct c₂))))).1
  rw [exactFormSubmodule_one_eq_range_coboundaryZero isNormalizedState_twoQubitProductState,
    ← (LinearEquiv.ofInjective _ hinj).finrank_eq, Module.finrank_self]
theorem finrank_exactFormSubmodule_twoQubitEntangled_one : Module.finrank ℂ (ExactFormSubmodule
    twoQubitEntangledDensity 1) = 1 := by
  have hinj : Function.Injective (coboundaryZero twoQubitEntangledDensity) := fun c₁ c₂ hc ↦ by
    have h1 := (coboundaryZero_twoQubitEntangled c₁).symm.trans
      (hc.trans (coboundaryZero_twoQubitEntangled c₂))
    simpa using congr_fun₂ (Prod.mk.inj (twoQubitEntangledOneFormEquiv.injective h1)).1 0 0
  rw [exactFormSubmodule_one_eq_range_coboundaryZero isNormalizedState_twoQubitEntangledState,
    ← (LinearEquiv.ofInjective _ hinj).finrank_eq, Module.finrank_self]
private lemma restrictOp_reducedDensity_univ_pure {ψ : FullState TwoQubitSys} (hψ :
    IsNormalizedState ψ) (O : SubsysOp TwoQubitSys Finset.univ) : restrictOp (reducedDensity
    (pureDensityMatrix ψ) Finset.univ) O = (∑ x : FullIdx TwoQubitSys, ∑ y : FullIdx TwoQubitSys,
    star (ψ x) * O (fullIdxEquivSubsysUniv x) (fullIdxEquivSubsysUniv y) * ψ y) •
    reducedSupportProj (pureDensityMatrix ψ) Finset.univ := by
  let z₀ : SubsysIdx TwoQubitSys (Finset.univ : Finset (Fin 2))ᶜ :=
    fun i ↦ (Finset.mem_compl.mp i.2 (Finset.mem_univ i.1)).elim
  let ψu : SubsysState TwoQubitSys Finset.univ := fun u ↦ ψ (fullIdxEquivSubsysUniv.symm u)
  have hρu : reducedDensity (pureDensityMatrix ψ) Finset.univ = pureDensityMatrix ψu := by
    ext u v; rw [reducedDensity_def, partialTraceTo_apply, Finset.sum_eq_single z₀]
    · have hs (w : SubsysIdx TwoQubitSys Finset.univ) :
          (subsysSplit Finset.univ).symm (w, z₀) = fullIdxEquivSubsysUniv.symm w := by
        ext j; rw [subsysSplit_symm_apply, dite_eq_left_of_eq_true (eq_true (Finset.mem_univ j))]
        rfl
      rw [hs u, hs v]; rfl
    · exact fun z _ hz ↦
        (hz (funext fun i ↦ (Finset.mem_compl.mp i.2 (Finset.mem_univ i.1)).elim)).elim
    · exact fun hm ↦ (hm (Finset.mem_univ z₀)).elim
  have hψu : ψu ≠ 0 := fun h0 ↦
    hψ.ne_zero (funext fun x ↦ by simpa [ψu] using congrFun h0 (fullIdxEquivSubsysUniv x))
  have hs : supportProj (pureDensityMatrix ψu) = pureDensityMatrix ψu := by
    rw [supportProj_pureDensityMatrix_of_ne_zero hψu,
      Equiv.sum_comp fullIdxEquivSubsysUniv.symm fun x ↦ ‖ψ x‖ ^ 2, hψ, Complex.ofReal_one,
      inv_one, one_smul]
  rw [restrictOp_def, reducedSupportProj_def, hρu, hs, pureDensityMatrix_mul_mul_pureDensityMatrix]
  congr 1; rw [← Equiv.sum_comp fullIdxEquivSubsysUniv]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [← Equiv.sum_comp fullIdxEquivSubsysUniv]; simp only [ψu, Equiv.symm_apply_apply]
private lemma entanglementDiff_one_pair_univ_entry (A B : Matrix (Fin 2) (Fin 2) ℂ) (a₁ b₁ a₂ b₂ :
    Fin 2) : (wedgeTensor {0} {1} Finset.univ 1 (singleQubitOpEquiv 1 B) - wedgeTensor {0} {1}
    Finset.univ (singleQubitOpEquiv 0 A) 1) (fullIdxEquivSubsysUniv (twoQubitIdx a₁ b₁))
    (fullIdxEquivSubsysUniv (twoQubitIdx a₂ b₂)) = (if a₁ = a₂ then B b₁ b₂ else 0) - (if b₁ = b₂
    then A a₁ a₂ else 0) := by
  have h0 : ({0} : Finset (Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
  have h1 : ({1} : Finset (Fin 2)) ⊆ Finset.univ := Finset.subset_univ _
  have hlt : (0 : Fin 2) < 1 := by decide
  rw [Matrix.sub_apply, wedgeTensor_apply_of_union_eq_of_disjoint union_singleton_zero_one
      disjoint_singleton_zero_one h0 h1, wedgeTensor_apply_of_union_eq_of_disjoint
      union_singleton_zero_one disjoint_singleton_zero_one h0 h1,
    (shuffleSign_singleton_pair_of_lt hlt).1, Int.cast_one, one_mul, one_mul,
    singleQubitOpEquiv_apply, singleQubitOpEquiv_apply, Matrix.one_apply, Matrix.one_apply]
  have hr0 (a b : Fin 2) : restrictSubsys h0 (fullIdxEquivSubsysUniv (twoQubitIdx a b)) =
      singleQubitSubsysIdxEquiv 0 a := by
    ext ⟨j, hj⟩; obtain rfl : j = 0 := Finset.mem_singleton.mp hj; rfl
  have hr1 (a b : Fin 2) : restrictSubsys h1 (fullIdxEquivSubsysUniv (twoQubitIdx a b)) =
      singleQubitSubsysIdxEquiv 1 b := by
    ext ⟨j, hj⟩; obtain rfl : j = 1 := Finset.mem_singleton.mp hj; rfl
  simp only [hr0, hr1, Equiv.symm_apply_apply, (singleQubitSubsysIdxEquiv 0).injective.eq_iff,
    (singleQubitSubsysIdxEquiv 1).injective.eq_iff]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
private lemma sum_twoQubitProductState_conj_op (M : SubsysOp TwoQubitSys Finset.univ) :
    (∑ x : FullIdx TwoQubitSys, ∑ y : FullIdx TwoQubitSys, star (twoQubitProductState x) *
      M (fullIdxEquivSubsysUniv x) (fullIdxEquivSubsysUniv y) * twoQubitProductState y) =
    M (fullIdxEquivSubsysUniv (twoQubitIdx 0 0)) (fullIdxEquivSubsysUniv (twoQubitIdx 0 0)) := by
  rw [sum_twoQubitIdx]; simp [sum_twoQubitIdx]
/-- **Action of $d^1$ on $\Omega^1(\rho_{AB}^{(P)})$**:
$d^{(P)}(a \ket{0}\bra{0}, b \ket{0}\bra{0}) = (b - a) s_{AB}^{(P)}$. -/
theorem entanglementDiff_one_twoQubitProduct (a b : ℂ) : (entanglementDiff twoQubitProductDensity 1
    (twoQubitProductOneFormEquiv (a, b))).1 ⟨Finset.univ, rfl⟩ = (b - a) • reducedSupportProj
    twoQubitProductDensity Finset.univ := by
  have hlt : (0 : Fin 2) < 1 := by decide
  rw [entanglementDiff_one_pair twoQubitProductDensity _ hlt ⟨Finset.univ, rfl⟩
      univ_fin_two_eq_pair, twoQubitProductOneFormEquiv_coe_zero,
    twoQubitProductOneFormEquiv_coe_one, ← map_smul, ← map_smul,
    restrictOp_reducedDensity_univ_pure isNormalizedState_twoQubitProductState]
  congr 1; rw [sum_twoQubitProductState_conj_op, entanglementDiff_one_pair_univ_entry]; simp
/-- **Action of $d^1$ on $\Omega^1(\rho_{AB}^{(E)})$**:
$d^{(E)}(A, B) = \frac{(B_{00} - A_{00}) + (B_{11} - A_{11})}{2}\,s_{AB}^{(E)}$. -/
theorem entanglementDiff_one_twoQubitEntangled (A B : Matrix (Fin 2) (Fin 2) ℂ) : (entanglementDiff
    twoQubitEntangledDensity 1 (twoQubitEntangledOneFormEquiv (A, B))).1 ⟨Finset.univ, rfl⟩ = (((B
    0 0 - A 0 0) + (B 1 1 - A 1 1)) / 2) • reducedSupportProj twoQubitEntangledDensity Finset.univ
    := by
  have hlt : (0 : Fin 2) < 1 := by decide
  rw [entanglementDiff_one_pair twoQubitEntangledDensity _ hlt ⟨Finset.univ, rfl⟩
      univ_fin_two_eq_pair, twoQubitEntangledOneFormEquiv_coe_zero,
    twoQubitEntangledOneFormEquiv_coe_one,
    restrictOp_reducedDensity_univ_pure isNormalizedState_twoQubitEntangledState]
  congr 1; rw [sum_twoQubitIdx]
  simp only [sum_twoQubitIdx, twoQubitEntangledState_idx, ↓reduceIte,
    (by decide : ¬ ((0 : Fin 2) = 1)), (by decide : ¬ ((1 : Fin 2) = 0)), star_zero, zero_mul,
    mul_zero, add_zero, entanglementDiff_one_pair_univ_entry, sub_zero]
  have h2 : star (((Real.sqrt 2 : ℂ))⁻¹) * ((Real.sqrt 2 : ℂ))⁻¹ = (2⁻¹ : ℂ) := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, inv_sqrt_two_mul_self]
  linear_combination ((B 0 0 - A 0 0) + (B 1 1 - A 1 1)) * h2
theorem twoQubitProductOneForm_mem_closed_iff (a b : ℂ) : twoQubitProductOneFormEquiv (a, b) ∈
    ClosedFormSubmodule twoQubitProductDensity 1 ↔ a = b := by
  rw [mem_closedFormSubmodule_iff]; refine ⟨fun h ↦ ?_, fun hab ↦ ?_⟩
  · have hu := congrFun (congrArg Subtype.val h) ⟨Finset.univ, rfl⟩
    rw [entanglementDiff_one_twoQubitProduct, ZeroMemClass.coe_zero, Pi.zero_apply,
      smul_eq_zero] at hu
    exact (sub_eq_zero.mp (hu.resolve_right
      (isNormalizedState_twoQubitProductState.reducedSupportProj_ne_zero Finset.univ))).symm
  · subst hab; rw [← coboundaryZero_twoQubitProduct a, ← LinearMap.comp_apply,
      ← entanglementDiff_zero_comp_entanglementFormZeroEquiv
        isNormalizedState_twoQubitProductState.isDensityMatrix_pureDensityMatrix,
      LinearMap.comp_apply]
    exact entanglementDiff_entanglementDiff (posSemidef_pureDensityMatrix _) 0 _
theorem closedFormSubmodule_twoQubitProduct_one_eq_exact : ClosedFormSubmodule
    twoQubitProductDensity 1 = ExactFormSubmodule twoQubitProductDensity 1 := by
  apply le_antisymm
  · intro ω hω; obtain ⟨⟨a, b⟩, rfl⟩ := twoQubitProductOneFormEquiv.surjective ω
    obtain rfl := (twoQubitProductOneForm_mem_closed_iff a b).mp hω
    rw [exactFormSubmodule_one_eq_range_coboundaryZero isNormalizedState_twoQubitProductState]
    exact ⟨a, coboundaryZero_twoQubitProduct a⟩
  · exact exact_le_closed (posSemidef_pureDensityMatrix _) 1
theorem instSubsingletonEntanglementCohomologyTwoQubitProductOne : Subsingleton
  (EntanglementCohomology twoQubitProductDensity 1) :=
  (bipartite_subsingleton_entanglementCohomology_one_iff_isProductState
  isNormalizedState_twoQubitProductState).mpr isProductState_twoQubitProductState
/-- $\dim_{\mathbb{C}} H^1(\rho_{AB}^{(P)}) = 0$. -/
@[simp] theorem finrank_entanglementCohomology_twoQubitProduct_one : Module.finrank ℂ
  (EntanglementCohomology twoQubitProductDensity 1) = 0 :=
  (bipartite_finrank_entanglementCohomology_one_eq_zero_iff_isProductState
  isNormalizedState_twoQubitProductState).mpr isProductState_twoQubitProductState
/-- **Closed Condition on $\Omega^1(\rho_{AB}^{(E)})$**: $(A, B)$ is closed under $d^{(E)}$ iff
$\frac{B_{00} - A_{00}}{4} + \frac{B_{11} - A_{11}}{4} = 0$. -/
theorem twoQubitEntangledOneForm_mem_closed_iff (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitEntangledOneFormEquiv (A, B) ∈ ClosedFormSubmodule twoQubitEntangledDensity 1 ↔ (B 0 0
    - A 0 0) / 4 + (B 1 1 - A 1 1) / 4 = 0 := by
  rw [mem_closedFormSubmodule_iff]
  have huniv_all (I : {I : Finset (Fin 2) // I.card = 2}) : I = ⟨Finset.univ, rfl⟩ := by
    rcases I with ⟨s, hs⟩; exact Subtype.ext (Finset.eq_univ_of_card s hs)
  have hiff : entanglementDiff twoQubitEntangledDensity 1 (twoQubitEntangledOneFormEquiv (A, B)) =
      0 ↔ (entanglementDiff twoQubitEntangledDensity 1 (twoQubitEntangledOneFormEquiv (A, B))).1
        ⟨Finset.univ, rfl⟩ = 0 :=
    ⟨fun h ↦ by rw [h]; rfl, fun h ↦ EntanglementForm.ext fun I ↦ by rw [huniv_all I, h]; rfl⟩
  rw [hiff, entanglementDiff_one_twoQubitEntangled, smul_eq_zero]
  simp only [isNormalizedState_twoQubitEntangledState.reducedSupportProj_ne_zero Finset.univ,
    or_false]
  exact ⟨fun h ↦ by linear_combination h / 2, fun h ↦ by linear_combination 2 * h⟩
theorem twoQubitEntangledOneForm_mem_closed_iff_trace_eq (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitEntangledOneFormEquiv (A, B) ∈ ClosedFormSubmodule twoQubitEntangledDensity 1 ↔ B.trace
    = A.trace := by
  rw [twoQubitEntangledOneForm_mem_closed_iff, Matrix.trace, Matrix.trace, Fin.sum_univ_two,
    Fin.sum_univ_two, diag_apply, diag_apply, diag_apply, diag_apply]
  exact ⟨fun h ↦ by linear_combination 4 * h, fun h ↦ by linear_combination h / 4⟩
/-- $\dim_{\mathbb{C}} H^1(\rho_{AB}^{(E)}) = 6$. -/
@[simp] theorem finrank_entanglementCohomology_twoQubitEntangled_one : Module.finrank ℂ
    (EntanglementCohomology twoQubitEntangledDensity 1) = 6 := by
  rw [bipartite_finrank_entanglementCohomology_one isNormalizedState_twoQubitEntangledState,
    schmidtRank_twoQubitEntangledState]; norm_num
open scoped ComplexOrder in
private lemma finrank_closedFormSubmodule_one_eq (ρ : FullOp TwoQubitSys) (hρ : ρ.PosSemidef) :
    Module.finrank ℂ (ClosedFormSubmodule ρ 1) =
      Module.finrank ℂ (EntanglementCohomology ρ 1) + Module.finrank ℂ (ExactFormSubmodule ρ 1) :=
  by
  have hle := exact_le_closed hρ 1
  let p : Submodule ℂ (ClosedFormSubmodule ρ 1) :=
    (ExactFormSubmodule ρ 1).comap (ClosedFormSubmodule ρ 1).subtype
  let e : p ≃ₗ[ℂ] ExactFormSubmodule ρ 1 :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun y ↦ ⟨⟨y.1, hle y.2⟩, y.2⟩, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hquot := Submodule.finrank_quotient_add_finrank (R := ℂ) p
  rw [e.finrank_eq] at hquot; exact hquot.symm
theorem finrank_closedFormSubmodule_twoQubitEntangled_one : Module.finrank ℂ (ClosedFormSubmodule
    twoQubitEntangledDensity 1) = 7 := by
  rw [finrank_closedFormSubmodule_one_eq twoQubitEntangledDensity
      (posSemidef_pureDensityMatrix twoQubitEntangledState),
    finrank_entanglementCohomology_twoQubitEntangled_one,
    finrank_exactFormSubmodule_twoQubitEntangled_one]
end OneFormsAndCohomology

/-! ### 4. Explicit Hodge Star and Hodge Inner Product Formulas on $\Omega^1$ -/
section HodgeStarAndInnerExamples
private lemma hodgeStar_twoQubit_coe_singleton {i j : Fin 2} (h : ({i} : Finset (Fin 2))ᶜ = {j})
    (hc : ({j} : Finset (Fin 2))ᶜ = {i}) (ψ : FullState TwoQubitSys) (ω : EntanglementForm
    (pureDensityMatrix ψ) 1) : (hodgeStar ψ 1 ω).1 ⟨{i}, rfl⟩ = castSubsysOp hc (hodgeStarComp ψ
    {j} (ω.1 ⟨{j}, rfl⟩)) := by
  have hcard : ({i} : Finset (Fin 2))ᶜ.card = 1 := by rw [h]; rfl
  rw [hodgeStar_def]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hcard)]
  have hcongr := castSubsysOp_hodgeStarComp_congr ψ ω h (congrArg compl h) hcard rfl
  ext u v; rw [castSubsysOp_apply, ← hcongr, castSubsysOp_apply, castSubsysOp_apply]; rfl
private lemma hodgeStarComp_reducedSupportProj (ψ : FullState TwoQubitSys) (I : Finset (Fin 2)) :
    hodgeStarComp ψ I (reducedSupportProj (pureDensityMatrix ψ) I) = (shuffleSign I Iᶜ : ℂ) •
    reducedSupportProj (pureDensityMatrix ψ) Iᶜ := by
  rw [hodgeStarComp_def]
  have hmap : (reducedSupportProj (pureDensityMatrix ψ) I).map star =
      (reducedSupportProj (pureDensityMatrix ψ) I)ᵀ := by
    ext x y; change star (reducedSupportProj (pureDensityMatrix ψ) I x y) = _
    simpa only [conjTranspose_apply, transpose_apply] using
      congr_fun₂ (reducedSupportProj_conjTranspose (pureDensityMatrix ψ) I) y x
  rw [hmap, ← transpose_mul, reducedSupportProj_mul_schmidtCutIsometry,
    transpose_schmidtCutIsometry_mul_map_star]
private lemma castSubsysOp_reducedSupportProj (ρ : FullOp TwoQubitSys) {J K : Finset (Fin 2)} (h :
    J = K) : castSubsysOp h (reducedSupportProj ρ J) = reducedSupportProj ρ K := by
  subst h; exact castSubsysOp_rfl _ _
/-- **Hodge Star on $\Omega^1(\rho_{AB}^{(P)})$**:
$\ast(a \ket{0}\bra{0}, b \ket{0}\bra{0}) = (-\overline{b} \ket{0}\bra{0},
\overline{a} \ket{0}\bra{0})$. -/
theorem hodgeStar_twoQubitProduct_one (a b : ℂ) : hodgeStar twoQubitProductState 1
    (twoQubitProductOneFormEquiv (a, b)) = twoQubitProductOneFormEquiv (-star b, star a) := by
  have hlt01 : (0 : Fin 2) < 1 := by decide
  apply EntanglementForm.ext; intro J; rcases eq_singleton_zero_or_one_of_card_one J with rfl | rfl
  · rw [hodgeStar_twoQubit_coe_singleton compl_singleton_zero compl_singleton_one,
      twoQubitProductOneFormEquiv_coe_zero, twoQubitProductOneFormEquiv_coe_one,
      ← reducedSupportProj_twoQubitProduct_singleton 0,
      ← reducedSupportProj_twoQubitProduct_singleton 1, hodgeStarComp_smul,
      hodgeStarComp_reducedSupportProj, castSubsysOp_smul, castSubsysOp_smul,
      castSubsysOp_reducedSupportProj _ compl_singleton_one,
      show shuffleSign ({1} : Finset (Fin 2)) ({1}ᶜ) = -1 from
        compl_singleton_one ▸ (shuffleSign_singleton_pair_of_lt hlt01).2,
      Int.cast_neg, Int.cast_one, neg_one_smul, smul_neg, neg_smul]
  · rw [hodgeStar_twoQubit_coe_singleton compl_singleton_one compl_singleton_zero,
      twoQubitProductOneFormEquiv_coe_one, twoQubitProductOneFormEquiv_coe_zero,
      ← reducedSupportProj_twoQubitProduct_singleton 1,
      ← reducedSupportProj_twoQubitProduct_singleton 0, hodgeStarComp_smul,
      hodgeStarComp_reducedSupportProj, castSubsysOp_smul, castSubsysOp_smul,
      castSubsysOp_reducedSupportProj _ compl_singleton_zero,
      show shuffleSign ({0} : Finset (Fin 2)) ({0}ᶜ) = 1 from
        compl_singleton_zero ▸ (shuffleSign_singleton_pair_of_lt hlt01).1,
      Int.cast_one, one_smul]
/-- **Hodge Inner Product on $\Omega^1(\rho_{AB}^{(P)})$**:
$\langle (a \ket{0}\bra{0}, b \ket{0}\bra{0}), (c \ket{0}\bra{0}, d \ket{0}\bra{0}) \rangle =
a \overline{c} + b \overline{d}$. -/
theorem entanglementInner_twoQubitProduct_one (a b c d : ℂ) : entanglementInner
    twoQubitProductState 1 (twoQubitProductOneFormEquiv (a, b)) (twoQubitProductOneFormEquiv (c,
    d)) = a * star c + b * star d := by
  rw [entanglementInner_of_hasFlatSpectrumAtDegree isNormalizedState_twoQubitProductState
      (by decide : 1 ≤ 2) hasFlatSpectrumAtDegree_twoQubitProduct_one,
    sum_card_one_fin_two, Complex.ofReal_one, one_pow, one_mul, mul_comm a, mul_comm b]
  simp [← singleQubitOpEquiv_mul, smul_eq_mul]
theorem entanglementInner_twoQubitProduct_one_self (a b : ℂ) : entanglementInner
    twoQubitProductState 1 (twoQubitProductOneFormEquiv (a, b)) (twoQubitProductOneFormEquiv (a,
    b)) = ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [entanglementInner_twoQubitProduct_one, Complex.ofReal_add, Complex.star_def,
    Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
private lemma schmidtCutIsometry_twoQubitEntangled_singleton (i : Fin 2)
    (x : SubsysIdx TwoQubitSys {i}) (z : SubsysIdx TwoQubitSys ({i}ᶜ)) :
    schmidtCutIsometry twoQubitEntangledState {i} x z =
      if (singleQubitSubsysIdxEquiv i).symm x = (complSingletonIdxEquiv i).symm z then 1 else 0 :=
  by
  let u : Fin 2 → SubsysState TwoQubitSys {i} :=
    fun q y ↦ if (singleQubitSubsysIdxEquiv i).symm y = q then 1 else 0
  let v : Fin 2 → SubsysState TwoQubitSys ({i}ᶜ) :=
    fun q w ↦ if (complSingletonIdxEquiv i).symm w = q then 1 else 0
  have hc : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h := sum_mul_eq_schmidtCutIsometry_of_schmidt twoQubitEntangledState {i}
    (fun _ : Fin 2 ↦ (Real.sqrt 2)⁻¹) u v (fun _ ↦ hc)
    (fun b₁ b₂ ↦ by
      simp only [dotProduct, Pi.star_apply, u, ← Equiv.sum_comp (singleQubitSubsysIdxEquiv i),
        Fin.sum_univ_two, Equiv.symm_apply_apply]; fin_cases b₁ <;> fin_cases b₂ <;> simp)
    (fun b₁ b₂ ↦ by
      simp only [dotProduct, Pi.star_apply, v, ← Equiv.sum_comp (complSingletonIdxEquiv i),
        Fin.sum_univ_two, Equiv.symm_apply_apply]; fin_cases b₁ <;> fin_cases b₂ <;> simp)
    (fun x' z' ↦ by
      rw [Fin.sum_univ_two, stateCutMatrix_apply, subsysSplit_symm_singleton']; dsimp only [u, v]
      generalize (singleQubitSubsysIdxEquiv i).symm x' = rx
      generalize (complSingletonIdxEquiv i).symm z' = rz
      fin_cases i <;> fin_cases rx <;> fin_cases rz <;> simp [Complex.ofReal_inv]) x z
  rw [← h, Fin.sum_univ_two]; dsimp only [u, v]
  generalize (singleQubitSubsysIdxEquiv i).symm x = rx
  generalize (complSingletonIdxEquiv i).symm z = rz; fin_cases rx <;> fin_cases rz <;> simp
private lemma castSubsysOp_hodgeStarComp_twoQubitEntangled (i j : Fin 2) (h : ({i} : Finset (Fin
    2))ᶜ = {j}) (M : Matrix (Fin 2) (Fin 2) ℂ) : castSubsysOp h (hodgeStarComp
    twoQubitEntangledState {i} (singleQubitOpEquiv i M)) = (shuffleSign {i} ({i}ᶜ) : ℂ) •
    singleQubitOpEquiv j (M.map star) := by
  rw [hodgeStarComp_def, castSubsysOp_smul]; congr 1
  apply submatrix_injective (singleQubitSubsysIdxEquiv j).surjective
    (singleQubitSubsysIdxEquiv j).surjective
  ext r c; simp only [submatrix_apply, castSubsysOp_apply, Matrix.mul_apply, transpose_apply,
    map_apply, schmidtCutIsometry_twoQubitEntangled_singleton, singleQubitOpEquiv_apply,
    Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp (singleQubitSubsysIdxEquiv i), Fin.sum_univ_two]
  simp only [← Equiv.sum_comp (singleQubitSubsysIdxEquiv i), Fin.sum_univ_two,
    Equiv.symm_apply_apply]
  have hq (q : Fin 2) : (complSingletonIdxEquiv i).symm
      (subsysIdxEquivOfEq h.symm (singleQubitSubsysIdxEquiv j q)) = q := rfl
  simp only [hq]; fin_cases r <;> fin_cases c <;> simp
/-- **Hodge Star on $\Omega^1(\rho_{AB}^{(E)})$**: $\ast(A, B) = (-\overline{B}, \overline{A})$. -/
theorem hodgeStar_twoQubitEntangled_one (A B : Matrix (Fin 2) (Fin 2) ℂ) : hodgeStar
    twoQubitEntangledState 1 (twoQubitEntangledOneFormEquiv (A, B)) = twoQubitEntangledOneFormEquiv
    (-B.map star, A.map star) := by
  have hlt01 : (0 : Fin 2) < 1 := by decide
  apply EntanglementForm.ext; intro J; rcases eq_singleton_zero_or_one_of_card_one J with rfl | rfl
  · rw [hodgeStar_twoQubit_coe_singleton compl_singleton_zero compl_singleton_one,
      twoQubitEntangledOneFormEquiv_coe_zero, twoQubitEntangledOneFormEquiv_coe_one,
      castSubsysOp_hodgeStarComp_twoQubitEntangled,
      show shuffleSign ({1} : Finset (Fin 2)) ({1}ᶜ) = -1 from
        compl_singleton_one ▸ (shuffleSign_singleton_pair_of_lt hlt01).2,
      Int.cast_neg, Int.cast_one, neg_one_smul, map_neg]
  · rw [hodgeStar_twoQubit_coe_singleton compl_singleton_one compl_singleton_zero,
      twoQubitEntangledOneFormEquiv_coe_one, twoQubitEntangledOneFormEquiv_coe_zero,
      castSubsysOp_hodgeStarComp_twoQubitEntangled,
      show shuffleSign ({0} : Finset (Fin 2)) ({0}ᶜ) = 1 from
        compl_singleton_zero ▸ (shuffleSign_singleton_pair_of_lt hlt01).1,
      Int.cast_one, one_smul]
/-- **Hodge Inner Product on $\Omega^1(\rho_{AB}^{(E)})$**:
$\langle (A, B), (C, D) \rangle = \frac{1}{2}\,\mathrm{Tr}(A C^\dagger + B D^\dagger)$. -/
theorem entanglementInner_twoQubitEntangled_one (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    entanglementInner twoQubitEntangledState 1 (twoQubitEntangledOneFormEquiv (A, B))
    (twoQubitEntangledOneFormEquiv (C, D)) = (2⁻¹ : ℂ) * (A * Cᴴ + B * Dᴴ).trace := by
  have hlam : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = (2⁻¹ : ℂ) := by
    rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_inv,
      Complex.ofReal_ofNat]
  rw [entanglementInner_of_hasFlatSpectrumAtDegree isNormalizedState_twoQubitEntangledState
      (by decide : 1 ≤ 2) hasFlatSpectrumAtDegree_twoQubitEntangled_one, sum_card_one_fin_two, hlam]
  simp [← singleQubitOpEquiv_mul, trace_add]
theorem entanglementInner_twoQubitEntangled_one_self (A B : Matrix (Fin 2) (Fin 2) ℂ) :
  entanglementInner twoQubitEntangledState 1 (twoQubitEntangledOneFormEquiv (A, B))
  (twoQubitEntangledOneFormEquiv (A, B)) = (2⁻¹ : ℂ) * (A * Aᴴ + B * Bᴴ).trace :=
  entanglementInner_twoQubitEntangled_one A B A B
end HodgeStarAndInnerExamples

/-! ### 5. The Six Harmonic Cohomology Representatives and Basis of $H^1(\rho_{AB}^{(E)})$ -/
section SixHarmonicRepresentatives
theorem twoQubitEntangledOneForm_mem_coclosed_iff (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitEntangledOneFormEquiv (A, B) ∈ CoclosedFormSubmodule twoQubitEntangledState 1 ↔ A.trace
    + B.trace = 0 := by
  let hρ := isNormalizedState_twoQubitEntangledState.isDensityMatrix_pureDensityMatrix
  let ω := twoQubitEntangledOneFormEquiv (A, B); rw [mem_coclosedFormSubmodule_succ_iff]
  have h1 : entanglementCodiff twoQubitEntangledState 0 ω = 0 ↔
      entanglementInner twoQubitEntangledState 1 ω
        (coboundaryZero twoQubitEntangledDensity 1) = 0 := by
    refine ⟨fun h ↦ ?_, fun h ↦ entanglementInner_self_eq_zero_iff.mp ?_⟩
    · rw [← entanglementDiff_zero_comp_entanglementFormZeroEquiv hρ, LinearMap.comp_apply,
        LinearEquiv.coe_coe, entanglementInner_entanglementDiff_right, h,
        entanglementInner_zero_left]
    · obtain ⟨c, hc⟩ := (entanglementFormZeroEquiv hρ).surjective
        (entanglementCodiff twoQubitEntangledState 0 ω)
      nth_rw 2 [← hc]; rw [← entanglementInner_entanglementDiff_right]
      have hd0 : entanglementDiff twoQubitEntangledDensity 0 (entanglementFormZeroEquiv hρ c) =
          coboundaryZero twoQubitEntangledDensity c :=
        LinearMap.congr_fun (entanglementDiff_zero_comp_entanglementFormZeroEquiv hρ) c
      rw [hd0, ← mul_one c, ← smul_eq_mul, map_smul, entanglementInner_smul_right, h, mul_zero]
  rw [h1, coboundaryZero_twoQubitEntangled, one_smul]; dsimp only [ω]
  rw [entanglementInner_twoQubitEntangled_one, conjTranspose_one, Matrix.mul_one, Matrix.mul_one,
    trace_add, mul_eq_zero]
  simp [(by norm_num : (2⁻¹ : ℂ) ≠ 0)]
theorem twoQubitEntangledOneForm_mem_harmonic_iff (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    twoQubitEntangledOneFormEquiv (A, B) ∈ HarmonicFormSubmodule twoQubitEntangledState 1 ↔ A.trace
    = 0 ∧ B.trace = 0 := by
  rw [harmonicFormSubmodule_def, Submodule.mem_inf,
    twoQubitEntangledOneForm_mem_closed_iff_trace_eq, twoQubitEntangledOneForm_mem_coclosed_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨by linear_combination (h2 - h1) / 2,
    by linear_combination (h2 + h1) / 2⟩, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]; simp⟩
/-- Single-qubit Pauli-$Z$ matrix $\mathrm{diag}(1, -1)$. -/
def twoQubitPauliZ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else
  if r = 1 ∧ c = 1 then -1 else 0
theorem twoQubitPauliZ_def : twoQubitPauliZ =
    Matrix.of fun r c ↦ if r = 0 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then -1 else 0 := by rfl
@[simp] theorem twoQubitPauliZ_apply (r c : Fin 2) :
    twoQubitPauliZ r c = if r = 0 ∧ c = 0 then 1 else if r = 1 ∧ c = 1 then -1 else 0 := by rfl
@[simp] theorem trace_twoQubitPauliZ : twoQubitPauliZ.trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp
/-- Single-qubit lowering matrix $E_{10}$. -/
def twoQubitBasisE10 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ if r = 1 ∧ c = 0 then 1 else 0
theorem twoQubitBasisE10_def :
    twoQubitBasisE10 = Matrix.of fun r c ↦ if r = 1 ∧ c = 0 then 1 else 0 := by rfl
@[simp] theorem twoQubitBasisE10_apply (r c : Fin 2) :
    twoQubitBasisE10 r c = if r = 1 ∧ c = 0 then 1 else 0 := by rfl
@[simp] theorem trace_twoQubitBasisE10 : twoQubitBasisE10.trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp
/-- Single-qubit raising matrix $E_{01}$. -/
def twoQubitBasisE01 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then 1 else 0
theorem twoQubitBasisE01_def :
    twoQubitBasisE01 = Matrix.of fun r c ↦ if r = 0 ∧ c = 1 then 1 else 0 := by rfl
@[simp] theorem twoQubitBasisE01_apply (r c : Fin 2) :
    twoQubitBasisE01 r c = if r = 0 ∧ c = 1 then 1 else 0 := by rfl
@[simp] theorem trace_twoQubitBasisE01 : twoQubitBasisE01.trace = 0 := by
  rw [Matrix.trace, Fin.sum_univ_two]; simp
/-- The six explicit traceless $1$-form pairs $(A_r, B_r)$:
`0 => (0, Z)`, `1 => (Z, 0)`, `2 => (0, E_{10})`, `3 => (E_{10}, 0)`, `4 => (0, E_{01})`,
`5 => (E_{01}, 0)`. -/
def twoQubitEntangledRepPair : Fin 6 → Matrix (Fin 2) (Fin 2) ℂ × Matrix (Fin 2) (Fin 2) ℂ
  | 0 => (0, twoQubitPauliZ) | 1 => (twoQubitPauliZ, 0) | 2 => (0, twoQubitBasisE10)
  | 3 => (twoQubitBasisE10, 0) | 4 => (0, twoQubitBasisE01) | 5 => (twoQubitBasisE01, 0)
/-- The six explicit cohomology representative $1$-forms in $\Omega^1(\rho_{AB}^{(E)})$. -/
def twoQubitEntangledRep (r : Fin 6) : EntanglementForm twoQubitEntangledDensity 1 :=
  twoQubitEntangledOneFormEquiv (twoQubitEntangledRepPair r)
theorem twoQubitEntangledRep_def (r : Fin 6) :
    twoQubitEntangledRep r = twoQubitEntangledOneFormEquiv (twoQubitEntangledRepPair r) := by rfl
theorem twoQubitEntangledRep_mem_harmonic (r : Fin 6) : twoQubitEntangledRep r ∈
    HarmonicFormSubmodule twoQubitEntangledState 1 := by
  rw [twoQubitEntangledRep_def, twoQubitEntangledOneForm_mem_harmonic_iff]
  fin_cases r <;> simp [twoQubitEntangledRepPair]
theorem twoQubitEntangledRep_mem_closed (r : Fin 6) : twoQubitEntangledRep r ∈ ClosedFormSubmodule
  twoQubitEntangledDensity 1 := (Submodule.mem_inf.mp (harmonicFormSubmodule_def
  twoQubitEntangledState 1 ▸ twoQubitEntangledRep_mem_harmonic r)).1
private lemma linearIndependent_cohomology_mk_of_sum_mem_exact {ι : Type*} [Fintype ι] (ρ : FullOp
    TwoQubitSys) (v : ι → EntanglementForm ρ 1) (hv : ∀ r, v r ∈ ClosedFormSubmodule ρ 1) (hli : ∀
    g : ι → ℂ, (∑ r : ι, g r • v r) ∈ ExactFormSubmodule ρ 1 → ∀ r, g r = 0) : LinearIndependent ℂ
    (fun r : ι ↦ (Submodule.Quotient.mk ⟨v r, hv r⟩ : EntanglementCohomology ρ 1)) := by
  let p : Submodule ℂ (ClosedFormSubmodule ρ 1) :=
    (ExactFormSubmodule ρ 1).comap (ClosedFormSubmodule ρ 1).subtype
  rw [Fintype.linearIndependent_iff]; intro g hg
  have hmk : (∑ r : ι, g r • (Submodule.Quotient.mk ⟨v r, hv r⟩ : ClosedFormSubmodule ρ 1 ⧸ p)) =
      Submodule.Quotient.mk (p := p) (∑ r : ι, g r • (⟨v r, hv r⟩ : ClosedFormSubmodule ρ 1)) := by
    rw [← Submodule.mkQ_apply, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ (map_smul (Submodule.mkQ p) _ _).symm
  rw [hmk, Submodule.Quotient.mk_eq_zero] at hg
  exact hli g (by simpa only [p, Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_sum,
    SetLike.val_smul] using hg)
private lemma sub_notMem_exact_of_mk_ne (ρ : FullOp TwoQubitSys) {ω₁ ω₂ : EntanglementForm ρ 1} (h₁
    : ω₁ ∈ ClosedFormSubmodule ρ 1) (h₂ : ω₂ ∈ ClosedFormSubmodule ρ 1) (hne :
    (Submodule.Quotient.mk ⟨ω₁, h₁⟩ : EntanglementCohomology ρ 1) ≠ Submodule.Quotient.mk ⟨ω₂, h₂⟩)
    : ω₁ - ω₂ ∉ ExactFormSubmodule ρ 1 := by
  let p : Submodule ℂ (ClosedFormSubmodule ρ 1) :=
    (ExactFormSubmodule ρ 1).comap (ClosedFormSubmodule ρ 1).subtype
  intro hmem; apply hne; rw [← sub_eq_zero]
  change Submodule.mkQ p ⟨ω₁, h₁⟩ - Submodule.mkQ p ⟨ω₂, h₂⟩ = 0
  rw [← map_sub, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hmem
private def cohomologyBasisOfLinearIndependent (ρ : FullOp TwoQubitSys) (b : Fin 6 →
  EntanglementCohomology ρ 1) (hb : LinearIndependent ℂ b) (hfin : Module.finrank ℂ
  (EntanglementCohomology ρ 1) = 6) : Module.Basis (Fin 6) ℂ (EntanglementCohomology ρ 1) :=
  basisOfLinearIndependentOfCardEqFinrank (K := ℂ) hb (by rw [Fintype.card_fin, hfin])
@[simp] private lemma cohomologyBasisOfLinearIndependent_apply (ρ : FullOp TwoQubitSys) (b : Fin 6
    → EntanglementCohomology ρ 1) (hb : LinearIndependent ℂ b) (hfin : Module.finrank ℂ
    (EntanglementCohomology ρ 1) = 6) (r : Fin 6) : cohomologyBasisOfLinearIndependent ρ b hb hfin
    r = b r := by
  rw [cohomologyBasisOfLinearIndependent, coe_basisOfLinearIndependentOfCardEqFinrank]
private lemma linearIndependent_twoQubitEntangledCohomologyVec : LinearIndependent ℂ (fun r : Fin 6
    ↦ (Submodule.Quotient.mk ⟨twoQubitEntangledRep r, twoQubitEntangledRep_mem_closed r⟩ :
    EntanglementCohomology twoQubitEntangledDensity 1)) := by
  refine linearIndependent_cohomology_mk_of_sum_mem_exact twoQubitEntangledDensity
    twoQubitEntangledRep twoQubitEntangledRep_mem_closed fun g hmem_exact ↦ ?_
  rw [exactFormSubmodule_one_eq_range_coboundaryZero isNormalizedState_twoQubitEntangledState,
    LinearMap.mem_range] at hmem_exact
  obtain ⟨lam, hlam⟩ := hmem_exact
  have hpair : ∑ r : Fin 6, g r • twoQubitEntangledRepPair r = (lam • 1, lam • 1) := by
    apply twoQubitEntangledOneFormEquiv.injective
    rw [← coboundaryZero_twoQubitEntangled lam, hlam, map_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, ← twoQubitEntangledRep_def]
  rw [Fin.sum_univ_six] at hpair
  have hA := (Prod.mk.inj hpair).1; have hB := (Prod.mk.inj hpair).2
  have hA00 : g 1 = lam := by simpa [twoQubitEntangledRepPair] using congr_fun₂ hA 0 0
  have hA11 : -g 1 = lam := by simpa [twoQubitEntangledRepPair] using congr_fun₂ hA 1 1
  have hA01 : g 5 = 0 := by simpa [twoQubitEntangledRepPair] using congr_fun₂ hA 0 1
  have hA10 : g 3 = 0 := by simpa [twoQubitEntangledRepPair] using congr_fun₂ hA 1 0
  have hB00 : g 0 = lam := by simpa [twoQubitEntangledRepPair] using congr_fun₂ hB 0 0
  have hB01 : g 4 = 0 := by simpa [twoQubitEntangledRepPair] using congr_fun₂ hB 0 1
  have hB10 : g 2 = 0 := by simpa [twoQubitEntangledRepPair] using congr_fun₂ hB 1 0
  have hlam0 : lam = 0 := by linear_combination -(hA00 + hA11) / 2
  intro r; fin_cases r <;> [exact hB00.trans hlam0; exact hA00.trans hlam0;
    exact hB10; exact hA10; exact hB01; exact hA01]
/-- **Pairwise Gauge-Inequivalence**: no two distinct representatives in `twoQubitEntangledRep`
differ by an exact $1$-form. -/
theorem twoQubitEntangledRep_sub_notMem_exact {r₁ r₂ : Fin 6} (h : r₁ ≠ r₂) : twoQubitEntangledRep
  r₁ - twoQubitEntangledRep r₂ ∉ ExactFormSubmodule twoQubitEntangledDensity 1 :=
  sub_notMem_exact_of_mk_ne twoQubitEntangledDensity (twoQubitEntangledRep_mem_closed r₁)
  (twoQubitEntangledRep_mem_closed r₂)
  (linearIndependent_twoQubitEntangledCohomologyVec.injective.ne h)
/-- **Explicit $\mathbb{C}$-Basis of $H^1(\rho_{AB}^{(E)})$**: the cohomology classes of the six
harmonic forms `twoQubitEntangledRep` form a basis of $H^1(\rho_{AB}^{(E)})$. -/
def twoQubitEntangledCohomologyBasis : Module.Basis (Fin 6) ℂ (EntanglementCohomology
  twoQubitEntangledDensity 1) := cohomologyBasisOfLinearIndependent twoQubitEntangledDensity (fun r
  ↦ Submodule.Quotient.mk ⟨twoQubitEntangledRep r, twoQubitEntangledRep_mem_closed r⟩)
  linearIndependent_twoQubitEntangledCohomologyVec
  finrank_entanglementCohomology_twoQubitEntangled_one
@[simp] theorem twoQubitEntangledCohomologyBasis_apply (r : Fin 6) :
  twoQubitEntangledCohomologyBasis r = Submodule.Quotient.mk ⟨twoQubitEntangledRep r,
  twoQubitEntangledRep_mem_closed r⟩ := cohomologyBasisOfLinearIndependent_apply _ _ _ _ r
end SixHarmonicRepresentatives

end Papers.arxiv_2410_12529
