module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrés Rubiano, Armando Reyes, "Smooth
   geometry of skew PBW extensions over commutative polynomial rings I", arXiv:2409.18947,
   https://arxiv.org/abs/2409.18947v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import Papers.arxiv_2409_18947.ExamplesSmooth
public import Papers.arxiv_2409_18947.SingleVar2
public import Papers.arxiv_2409_18947.SingleVarHighDim
public import Papers.arxiv_2409_18947.TwoVar2

/-!
# Formalization Notes Counterexamples: Characteristic Zero and Single-Variable Cases (Sections 2–3)

Formalizes compiling counterexamples and inconsistencies for the characteristic-zero omissions and
Section 3 single-variable printed statements in `arXiv:2409.18947v1`:

1. **Characteristic-zero omission** (Example 2.11(i), Theorems 3.3, 3.5, 3.7, 4.2, 4.5, 4.7,
   connectedness steps, and Remark 4.3):
   - `not_isDifferentiallySmooth_mvPolynomial_finOne_zmod2`: `MvPolynomial (Fin 1) (ZMod 2)` is not
     differentially smooth.
   - `singleVar_zmod2_calculus_not_isConnected` and `twoVar_zmod2_calculus_not_isConnected`: over
     `ZMod 2`, the paper's `TwistedMultiDerivation` calculus on genuine commutative skew PBW
     extensions `(ZMod 2)[t][x₁, x₂]` and `(ZMod 2)[t₁, t₂][x₁, x₂]` fails connectedness
     (`d(t^2) = 0`).
   - `remark43_zmod2_nonconst`: `derivative (X ^ 2 : Polynomial (ZMod 2)) = 0` despite
     non-constancy.
2. **Proposition 3.2(1) omitted `q_{1,2}^{(k)} ≠ 0` cases**:
   - `IsSingleVar2Table1Printed`: verbatim printed Table 1 (`L605–630`).
   - `singleVar2_n2Lie_auto_smooth_not_table1`: `ℚ[t] ⊗[ℚ] U(n₂)` satisfies `IsSingleVarSkewPBW`,
     has commuting automorphism extensions `ν_t, ν_{x₁}, ν_{x₂}`, and is differentially smooth,
     yet lies outside `IsSingleVar2Table1Printed` (`q_{1,2}^{(1)} = 1 ≠ 0`).
3. **Table 1 `(g₂)` typo `c_{1,2} = a₁⁻¹` (`L624`)**:
   - `singleVar2_printed_g2_no_nuX`: any parameters satisfying printed `(g₂)` with `p₂ ≠ 0` and
     `a₁^2 ≠ 1` fail `SingleVarNuXConds`.
   - `singleVar2_g2_repaired_witness`: explicit two-step Ore extension over `ℚ[t]` realizing
     repaired `(g₂)` (`x₁ t = 2 t x₁`, `x₂ t = t x₂ + 1`, `x₂ x₁ = 2 x₁ x₂`) that satisfies
     `IsSingleVar2Table1Valid`, admits commuting automorphisms, is differentially smooth, and
     refutes `IsSingleVar2Table1Printed`.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus Polynomial SkewPBW TauCeti
open scoped TensorProduct

section TensorUEAHelpers

private lemma finsupp_finset_sum_apply_eo {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ c ∈ s, f c) a = ∑ c ∈ s, f c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih => rw [Finset.sum_insert hc, Finset.sum_insert hc, Finsupp.add_apply, ih]

private lemma list_ofFn_eq_map_finRange_eo {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.finRange_succ, List.map_cons, List.map_map]
    exact congrArg (f 0 :: ·) (ih fun i ↦ f i.succ)

private lemma tmul_one_list_prod {k R U : Type*} [CommRing k] [CommRing R] [Algebra k R]
    [Ring U] [Algebra k U] {n : ℕ} (l : List (Fin n)) (g : Fin n → U) :
    (l.map fun i ↦ ((1 : R) ⊗ₜ[k] g i)).prod = (1 : R) ⊗ₜ[k] (l.map g).prod := by
  induction l with
  | nil => simp [Algebra.TensorProduct.one_def]
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- The base-extended universal enveloping algebra `R ⊗[k] UniversalEnvelopingAlgebra k L` over a
nontrivial commutative `k`-algebra `R` is a skew PBW extension over `R` in any finite ordered
`k`-basis of `L`. -/
theorem tensor_uea_isSkewPBW {k R L : Type*} [CommRing k] [CommRing R]
    [Nontrivial R] [Algebra k R] [LieRing L] [LieAlgebra k L] {n : ℕ}
    (b : Module.Basis (Fin n) k L) :
    IsSkewPBWExtension
      (Algebra.TensorProduct.includeLeft :
        R →ₐ[k] R ⊗[k] UniversalEnvelopingAlgebra k L).toRingHom
      n (fun i ↦ (1 : R) ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k (b i)) := by
  let A := R ⊗[k] UniversalEnvelopingAlgebra k L
  let ι : R →ₐ[k] A := Algebra.TensorProduct.includeLeft
  let x : Fin n → A := fun i ↦ (1 : R) ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k (b i)
  let B : Module.Basis (Fin n →₀ ℕ) R A := b.pbwBasis.baseChange R
  have hB : ∀ α : Fin n →₀ ℕ, B α = monomial x α := fun α ↦ by
    have heq : Finsupp.equivFunOnFinite.symm (α : Fin n → ℕ) = α := by ext i; rfl
    rw [Module.Basis.baseChange_apply, ← heq, b.pbwBasis_eq_prod_pow_fin α,
      monomial_def, list_ofFn_eq_map_finRange_eo]
    have hm : (fun i : Fin n ↦ x i ^ α i) =
        fun i : Fin n ↦ (1 : R) ⊗ₜ[k] (UniversalEnvelopingAlgebra.ι k (b i) ^ α i) := by
      funext i
      induction α i with
      | zero => rw [pow_zero, pow_zero, Algebra.TensorProduct.one_def]
      | succ m ih =>
        rw [pow_succ, pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    change (1 : R) ⊗ₜ[k] ((List.finRange n).map
        (fun i ↦ UniversalEnvelopingAlgebra.ι k (b i) ^ α i)).prod =
      ((List.finRange n).map fun i ↦ x i ^ α i).prod
    rw [hm, tmul_one_list_prod]
  have hsmul : ∀ (r : R) (a : A), ι r * a = r • a := fun r a ↦ by
    rw [Algebra.smul_def]; rfl
  have hB0 : B 0 = 1 := by rw [hB 0, monomial_zero]
  have hlin_sum : ∀ c' : (Fin n →₀ ℕ) →₀ R,
      Finsupp.linearCombination R B c' = c'.sum fun α r ↦ ι.toRingHom r * monomial x α :=
    fun c' ↦ by
      rw [Finsupp.linearCombination_apply]
      refine Finsupp.sum_congr fun α _ ↦ ?_
      rw [hB, ← hsmul]; rfl
  refine
    { injective := fun r s hrs ↦ ?_
      notMem_range := fun i ⟨r, hr⟩ ↦ ?_
      basis_unique := fun a ↦ ?_
      mul_coeff := fun i r hr ↦ ⟨r, 0, hr, ?_⟩
      mul_var := fun i j ↦ ⟨1, one_ne_zero, 0, fun l ↦ algebraMap k R (b.repr ⁅b j, b i⁆ l), ?_⟩ }
  · have h0 : r • B 0 = s • B 0 := by
      calc r • B 0 = ι r * B 0 := (hsmul r _).symm
        _ = ι.toRingHom r := by rw [hB0, mul_one]; rfl
        _ = ι.toRingHom s := hrs
        _ = ι s * B 0 := by rw [hB0, mul_one]; rfl
        _ = s • B 0 := hsmul s _
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] using congrArg (fun u : A ↦ B.repr u 0) h0
  · have hne : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 := fun h0 ↦ by
      have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h0; simp at hi
    have hEq : r • B 0 = B (Finsupp.single i 1) := by
      calc r • B 0 = ι r * B 0 := (hsmul r _).symm
        _ = ι.toRingHom r := by rw [hB0, mul_one]; rfl
        _ = x i := hr
        _ = monomial x (Finsupp.single i 1) := (monomial_single_one x i).symm
        _ = B (Finsupp.single i 1) := (hB _).symm
    have hc := congrArg (fun u : A ↦ B.repr u (Finsupp.single i 1)) hEq
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hc
    exact zero_ne_one hc
  · refine ⟨B.repr a, ?_, fun c' hc' ↦ ?_⟩
    · dsimp only
      rw [← hlin_sum (B.repr a), B.linearCombination_repr a]
    · have hlin : Finsupp.linearCombination R B c' = a := (hlin_sum c').trans hc'.symm
      simpa only [Module.Basis.repr_linearCombination] using congrArg B.repr hlin
  · change x i * (r ⊗ₜ[k] 1) = (r ⊗ₜ[k] 1) * x i + ((0 : R) ⊗ₜ[k] 1)
    dsimp only [x]
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, mul_one, one_mul, TensorProduct.zero_tmul, add_zero]
  · have hlie := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
      (RingHom.id (UniversalEnvelopingAlgebra k L)) (b j) (b i)
    have hrep : ⁅b j, b i⁆ = ∑ l : Fin n, b.repr ⁅b j, b i⁆ l • b l := (b.sum_repr ⁅b j, b i⁆).symm
    simp only [RingHom.id_apply] at hlie
    rw [hrep, map_sum] at hlie
    change ((1 : R) ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k (b j)) *
        ((1 : R) ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k (b i)) -
        ((1 : R) ⊗ₜ[k] 1) * (((1 : R) ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k (b i)) *
          ((1 : R) ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k (b j))) =
      ((0 : R) ⊗ₜ[k] 1) + ∑ l : Fin n,
        ((algebraMap k R (b.repr ⁅b j, b i⁆ l) : R) ⊗ₜ[k] 1) *
          ((1 : R) ⊗ₜ[k] UniversalEnvelopingAlgebra.ι k (b l))
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, one_mul, ← TensorProduct.tmul_sub,
      hlie, TensorProduct.tmul_sum, TensorProduct.zero_tmul, zero_add]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, map_smul,
      ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]

/-- Two-dimensional abelian Lie algebra over `k`. -/
@[ext] structure Abelian2Lie (k : Type*) where
  /-- First coordinate. -/
  x1 : k
  /-- Second coordinate. -/
  x2 : k

section
variable {k : Type*} [CommRing k]

instance instAddCommGroupAbelian2Lie : AddCommGroup (Abelian2Lie k) where
  zero := ⟨0, 0⟩; add a b := ⟨a.1 + b.1, a.2 + b.2⟩; neg a := ⟨-a.1, -a.2⟩
  sub a b := ⟨a.1 - b.1, a.2 - b.2⟩; nsmul n a := ⟨n • a.1, n • a.2⟩
  zsmul n a := ⟨n • a.1, n • a.2⟩
  add_assoc _ _ _ := Abelian2Lie.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := Abelian2Lie.ext (zero_add _) (zero_add _)
  add_zero _ := Abelian2Lie.ext (add_zero _) (add_zero _)
  add_comm _ _ := Abelian2Lie.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := Abelian2Lie.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := Abelian2Lie.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := Abelian2Lie.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := Abelian2Lie.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' _ := Abelian2Lie.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' _ _ := Abelian2Lie.ext (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := Abelian2Lie.ext (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)

instance instModuleAbelian2Lie : Module k (Abelian2Lie k) where
  smul c a := ⟨c * a.1, c * a.2⟩
  one_smul _ := Abelian2Lie.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := Abelian2Lie.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := Abelian2Lie.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := Abelian2Lie.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := Abelian2Lie.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := Abelian2Lie.ext (zero_mul _) (zero_mul _)

instance instLieRingAbelian2Lie : LieRing (Abelian2Lie k) where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

instance instLieAlgebraAbelian2Lie : LieAlgebra k (Abelian2Lie k) where
  lie_smul _ _ _ := by simp [Bracket.bracket]

end

/-- Ordered `k`-basis of `Abelian2Lie k`. -/
noncomputable def abelian2Basis (k : Type*) [CommRing k] : Module.Basis (Fin 2) k (Abelian2Lie k) :=
  Module.Basis.ofEquivFun
    { toFun := fun a i ↦ if i = 0 then a.x1 else a.x2
      invFun := fun f ↦ ⟨f 0, f 1⟩
      left_inv := fun _ ↦ Abelian2Lie.ext rfl rfl
      right_inv := fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl }

end TensorUEAHelpers

section Erratum1_CharZero

/-- Over `ZMod 2`, `MvPolynomial (Fin 1) (ZMod 2)` is not differentially smooth, refuting
Example 2.11(i) (`L488`) at `n = 1` when `char(k) = 2` is not excluded. -/
theorem not_isDifferentiallySmooth_mvPolynomial_finOne_zmod2 :
    ¬ IsDifferentiallySmooth (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2)) := by
  let e : MvPolynomial (Fin 1) (ZMod 2) ≃ₐ[ZMod 2] Polynomial (ZMod 2) :=
    { toFun := MvPolynomial.aeval fun _ ↦ Polynomial.X
      invFun := Polynomial.aeval (MvPolynomial.X 0)
      left_inv := fun f ↦ by
        induction f using MvPolynomial.induction_on with
        | C a => simp [MvPolynomial.algebraMap_eq]
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp =>
          obtain rfl := Fin.eq_zero i
          simp only [map_mul, MvPolynomial.aeval_X, Polynomial.aeval_X, hp]
      right_inv := fun f ↦ by
        induction f using Polynomial.induction_on' with
        | add p q hp hq => simp only [map_add, hp, hq]
        | monomial m a =>
          simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C,
            MvPolynomial.aeval_X, Polynomial.algebraMap_eq]
      map_mul' := map_mul _
      map_add' := map_add _
      commutes' := fun r ↦ by simp }
  exact fun hsm ↦ not_isDifferentiallySmooth_polynomial_zmod_two
    (isDifferentiallySmooth_of_algEquiv e hsm)

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

/-- Over `ZMod 2`, the genuine single-variable skew PBW extension `(ZMod 2)[t][x₁, x₂]`
(`Abelian2Lie`) satisfies Table 1 `(a)`, yet the paper's `TwistedMultiDerivation` calculus fails
connectedness (`d(t^2) = 0`), refuting `L904–909`, `L1182–1188`, and `L1381`. -/
theorem singleVar_zmod2_calculus_not_isConnected :
    let A := Polynomial (ZMod 2) ⊗[ZMod 2]
      UniversalEnvelopingAlgebra (ZMod 2) (Abelian2Lie (ZMod 2))
    let ι : Polynomial (ZMod 2) →ₐ[ZMod 2] A := Algebra.TensorProduct.includeLeft
    let x : Fin 2 → A := fun i ↦ (1 : Polynomial (ZMod 2)) ⊗ₜ[ZMod 2]
      UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) i)
    let h := tensor_uea_isSkewPBW (R := Polynomial (ZMod 2)) (abelian2Basis (ZMod 2))
    ∃ (_hs : IsSingleVarSkewPBW h 1 0 0 1 0 0),
      IsSingleVar2Table1Valid (k := ZMod 2) 1 0 0 1 0 0 ∧
      ∃ data : TwistedMultiDerivation (ZMod 2) A 3,
        (∀ r, data.ν r = AlgEquiv.refl) ∧
        (∀ f, data.partialDeriv 0 (ι f) = ι (Polynomial.derivative f)) ∧
        (∀ i : Fin 2, data.partialDeriv 0 (x i) = 0) ∧
        (∀ s : Fin 2, ∀ f, data.partialDeriv s.succ (ι f) = 0) ∧
        (∀ s i : Fin 2, data.partialDeriv s.succ (x i) = if i = s then 1 else 0) ∧
        ¬ IsConnected (TwistedExteriorForm.iota data) (TwistedExteriorForm.dLinearMap data) := by
  dsimp only
  let A := Polynomial (ZMod 2) ⊗[ZMod 2] UniversalEnvelopingAlgebra (ZMod 2) (Abelian2Lie (ZMod 2))
  let ι : Polynomial (ZMod 2) →ₐ[ZMod 2] A := Algebra.TensorProduct.includeLeft
  let x : Fin 2 → A := fun i ↦ (1 : Polynomial (ZMod 2)) ⊗ₜ[ZMod 2]
    UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) i)
  let h := tensor_uea_isSkewPBW (R := Polynomial (ZMod 2)) (abelian2Basis (ZMod 2))
  have hs : IsSingleVarSkewPBW h 1 0 0 1 0 0 :=
    isSingleVarSkewPBW_of_generators h 1 0 0 1 0 0
      (fun i ↦ by
        simp only [Pi.one_apply, Units.val_one, one_smul, Pi.zero_apply, zero_smul, add_zero,
          map_zero]
        change x i * (Polynomial.X ⊗ₜ[ZMod 2] 1) = (Polynomial.X ⊗ₜ[ZMod 2] 1) * x i
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, mul_one, one_mul])
      (fun i j hij ↦ by
        change x j * x i = 1 • (x i * x j) + algebraMap (ZMod 2) A 0 + ∑ _ : Fin 2, (0 : ZMod 2) • _
        simp only [one_smul, map_zero, zero_smul, Finset.sum_const_zero, add_zero]
        have hlie := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
          (RingHom.id (UniversalEnvelopingAlgebra (ZMod 2) (Abelian2Lie (ZMod 2))))
          (abelian2Basis (ZMod 2) j) (abelian2Basis (ZMod 2) i)
        have h0 : ⁅abelian2Basis (ZMod 2) j, abelian2Basis (ZMod 2) i⁆ = 0 := rfl
        rw [h0, map_zero, RingHom.id_apply] at hlie
        have hcomm : UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) j) *
            UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) i) =
            UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) i) *
            UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) j) :=
          sub_eq_zero.mp hlie
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          hcomm])
  have htab : IsSingleVar2Table1Valid (k := ZMod 2) 1 0 0 1 0 0 := by
    rw [isSingleVar2Table1Valid_iff]
    exact ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr rfl⟩⟩
  let dt : A →ₗ[ZMod 2] A := singleVarTwistedDeriv hs (AlgHom.id (ZMod 2) A)
    (ι.toLinearMap.comp Polynomial.derivative) (by simp)
    (fun r s ↦ by
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Polynomial.derivative_mul,
        map_add, map_mul, map_mul, AlgHom.id_apply]
      rfl)
    (fun _ ↦ 0) (fun i ↦ by simp) (fun i j _ ↦ by simp)
  let dx : Fin 2 → (A →ₗ[ZMod 2] A) := fun s ↦ singleVarTwistedDeriv hs (AlgHom.id (ZMod 2) A)
    0 rfl (fun _ _ ↦ by simp) (fun i ↦ if i = s then 1 else 0)
    (fun i ↦ by by_cases his : i = s <;> simp [his])
    (fun i j hij ↦ by
      by_cases his : i = s <;> by_cases hjs : j = s
      · exact absurd (his.trans hjs.symm) hij.ne
      · simp [his, hjs]
      · simp [his, hjs]
      · simp [his, hjs])
  have hdt_leib : ∀ u v : A, dt (u * v) = dt u * v + u * dt v :=
    singleVarTwistedDeriv_leibniz hs _ _ _ _ _ _ _
  have hdx_leib : ∀ (s : Fin 2) (u v : A), dx s (u * v) = dx s u * v + u * dx s v :=
    fun s ↦ singleVarTwistedDeriv_leibniz hs _ _ _ _ _ _ _
  have hdt_ι : ∀ f : Polynomial (ZMod 2), dt (ι f) = ι (Polynomial.derivative f) := fun f ↦
    singleVarTwistedDeriv_ι hs _ _ _ _ _ _ _ f
  have hdt_x : ∀ i : Fin 2, dt (x i) = 0 := fun i ↦ singleVarTwistedDeriv_var hs _ _ _ _ _ _ _ i
  have hdx_ι : ∀ (s : Fin 2) (f : Polynomial (ZMod 2)), dx s (ι f) = 0 := fun s f ↦
    singleVarTwistedDeriv_ι hs _ _ _ _ _ _ _ f
  have hdx_x : ∀ s i : Fin 2, dx s (x i) = if i = s then 1 else 0 := fun s i ↦
    singleVarTwistedDeriv_var hs _ _ _ _ _ _ _ i
  have hdt_one : dt 1 = 0 := by
    have h1 : (1 : A) = ι 1 := (map_one ι).symm
    rw [h1, hdt_ι, Polynomial.derivative_one, map_zero]
  have hdx_one : ∀ s : Fin 2, dx s 1 = 0 := fun s ↦ by
    have h1 : (1 : A) = ι 1 := (map_one ι).symm
    rw [h1, hdx_ι]
  have hcomm_dt_dx : ∀ (s : Fin 2) (y : A), dx s (dt y) = dt (dx s y) := fun s y ↦ by
    simpa only [one_smul] using
      spbw_twistedDeriv_comm h (AlgHom.id (ZMod 2) A) (AlgHom.id (ZMod 2) A) (dx s) dt 1 1 rfl
        (fun _ ↦ rfl) (hdx_leib s) hdt_leib (fun _ ↦ (one_smul _ _).symm)
        (fun _ ↦ (one_smul _ _).symm)
        (fun r ↦ by rw [hdt_ι, hdx_ι, hdx_ι, map_zero, smul_zero])
        (fun l ↦ by
          rw [hdt_x l, hdx_x s l, map_zero]
          split_ifs <;> simp [hdt_one]) y
  have hcomm_dx_dx : ∀ {r s : Fin 2}, r < s → ∀ y : A, dx s (dx r y) = dx r (dx s y) :=
    fun {r s} _ y ↦ by
      simpa only [one_smul] using
        spbw_twistedDeriv_comm h (AlgHom.id (ZMod 2) A) (AlgHom.id (ZMod 2) A) (dx s) (dx r) 1 1
          rfl (fun _ ↦ rfl) (hdx_leib s) (hdx_leib r) (fun _ ↦ (one_smul _ _).symm)
          (fun _ ↦ (one_smul _ _).symm)
          (fun q ↦ by rw [hdx_ι, hdx_ι, map_zero, map_zero, smul_zero])
          (fun l ↦ by
            rw [hdx_x r l, hdx_x s l]
            split_ifs <;> simp [hdx_one]) y
  let data : TwistedMultiDerivation (ZMod 2) A 3 :=
    { ν := fun _ ↦ AlgEquiv.refl
      partialDeriv := Fin.cases dt dx
      lam := 1
      ν_comm := fun _ _ _ ↦ rfl
      partialDeriv_leibniz := fun i u v ↦ by
        induction i using Fin.cases with
        | zero => exact hdt_leib u v
        | succ s => exact hdx_leib s u v
      partialDeriv_ν := fun {i j} hij _ ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · simp [skewQ_lt _ hlt]
        · simp [skewQ_gt _ hgt]
      partialDeriv_comm := fun {i j} hij y ↦ by
        induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd hij (lt_irrefl 0)
          | succ s => simpa using hcomm_dt_dx s y
        | succ r =>
          induction j using Fin.cases with
          | zero => exact absurd hij (Fin.zero_le _).not_gt
          | succ s => simpa using hcomm_dx_dx (Fin.succ_lt_succ_iff.mp hij) y }
  refine ⟨hs, htab, data, fun _ ↦ rfl, fun f ↦ hdt_ι f, fun i ↦ hdt_x i,
    fun s f ↦ hdx_ι s f, fun s i ↦ hdx_x s i, fun hconn ↦ ?_⟩
  rw [TwistedExteriorForm.isConnected_iff] at hconn
  have hkill : ∀ r : Fin 3, data.partialDeriv r (ι (Polynomial.X ^ 2)) = 0 := fun r ↦ by
    induction r using Fin.cases with
    | zero =>
      change dt (ι (Polynomial.X ^ 2)) = 0
      rw [hdt_ι, Polynomial.derivative_X_pow, Nat.cast_ofNat, pow_one, zmod2_two_eq_zero,
        map_zero, zero_mul, map_zero]
    | succ s => exact hdx_ι s (Polynomial.X ^ 2)
  obtain ⟨c, hc⟩ := hconn (ι (Polynomial.X ^ 2)) hkill
  have hXc : (Polynomial.X ^ 2 : Polynomial (ZMod 2)) = Polynomial.C c := by
    apply h.injective
    have hc' : algebraMap (ZMod 2) A c = ι (Polynomial.C c) := by
      rw [← Polynomial.algebraMap_eq, ι.commutes]
    exact hc.symm.trans hc'
  have hcoeff2 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 2) hXc
  simp at hcoeff2

/-- Over `ZMod 2`, the genuine two-variable skew PBW extension `(ZMod 2)[t₁, t₂][x₁, x₂]`
(`Abelian2Lie`) satisfies Table 4 `(a)` and `TwoVarNRepairedConds`, yet the paper's
`TwistedMultiDerivation` calculus fails connectedness (`d(t₁^2) = 0`), refuting `L1899–1905`,
`L2273–2282`, and `L2566–2572`. -/
theorem twoVar_zmod2_calculus_not_isConnected :
    let A := MvPolynomial (Fin 2) (ZMod 2) ⊗[ZMod 2]
      UniversalEnvelopingAlgebra (ZMod 2) (Abelian2Lie (ZMod 2))
    let ι : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] A := Algebra.TensorProduct.includeLeft
    let x : Fin 2 → A := fun i ↦ (1 : MvPolynomial (Fin 2) (ZMod 2)) ⊗ₜ[ZMod 2]
      UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) i)
    let h := tensor_uea_isSkewPBW (R := MvPolynomial (Fin 2) (ZMod 2)) (abelian2Basis (ZMod 2))
    ∃ (_hs : IsTwoVarSkewPBW h 1 0 0 1 0 0),
      IsTwoVar2Table4Valid (k := ZMod 2) 1 0 0 1 0 0 ∧
      ∃ data : TwistedMultiDerivation (ZMod 2) A 4,
        (∀ r, data.ν r = AlgEquiv.refl) ∧
        (∀ (l : Fin 2) (f : MvPolynomial (Fin 2) (ZMod 2)),
          data.partialDeriv (l.castAdd 2) (ι f) = ι (MvPolynomial.pderiv l f)) ∧
        (∀ l i : Fin 2, data.partialDeriv (l.castAdd 2) (x i) = 0) ∧
        (∀ s : Fin 2, ∀ f, data.partialDeriv (Fin.natAdd 2 s) (ι f) = 0) ∧
        (∀ s i : Fin 2, data.partialDeriv (Fin.natAdd 2 s) (x i) = if i = s then 1 else 0) ∧
        ¬ IsConnected (TwistedExteriorForm.iota data) (TwistedExteriorForm.dLinearMap data) := by
  dsimp only
  let A := MvPolynomial (Fin 2) (ZMod 2) ⊗[ZMod 2]
    UniversalEnvelopingAlgebra (ZMod 2) (Abelian2Lie (ZMod 2))
  let ι : MvPolynomial (Fin 2) (ZMod 2) →ₐ[ZMod 2] A := Algebra.TensorProduct.includeLeft
  let x : Fin 2 → A := fun i ↦ (1 : MvPolynomial (Fin 2) (ZMod 2)) ⊗ₜ[ZMod 2]
    UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) i)
  let h := tensor_uea_isSkewPBW (R := MvPolynomial (Fin 2) (ZMod 2)) (abelian2Basis (ZMod 2))
  have hs : IsTwoVarSkewPBW h 1 0 0 1 0 0 :=
    isTwoVarSkewPBW_of_generators h 1 0 0 1 0 0
      (fun i j ↦ by
        simp only [Pi.one_apply, Units.val_one, one_smul, Pi.zero_apply, zero_smul, add_zero,
          map_zero]
        change x i * (MvPolynomial.X j ⊗ₜ[ZMod 2] 1) = (MvPolynomial.X j ⊗ₜ[ZMod 2] 1) * x i
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, mul_one, one_mul])
      (fun i j hij ↦ by
        change x j * x i = 1 • (x i * x j) + algebraMap (ZMod 2) A 0 + ∑ _ : Fin 2, (0 : ZMod 2) • _
        simp only [one_smul, map_zero, zero_smul, Finset.sum_const_zero, add_zero]
        have hlie := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
          (RingHom.id (UniversalEnvelopingAlgebra (ZMod 2) (Abelian2Lie (ZMod 2))))
          (abelian2Basis (ZMod 2) j) (abelian2Basis (ZMod 2) i)
        have h0 : ⁅abelian2Basis (ZMod 2) j, abelian2Basis (ZMod 2) i⁆ = 0 := rfl
        rw [h0, map_zero, RingHom.id_apply] at hlie
        have hcomm : UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) j) *
            UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) i) =
            UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) i) *
            UniversalEnvelopingAlgebra.ι (ZMod 2) (abelian2Basis (ZMod 2) j) :=
          sub_eq_zero.mp hlie
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, hcomm])
  have htab : IsTwoVar2Table4Valid (k := ZMod 2) 1 0 0 1 0 0 := by
    rw [isTwoVar2Table4Valid_iff]
    exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  let dt : Fin 2 → (A →ₗ[ZMod 2] A) := fun l ↦ twoVarTwistedDeriv hs (AlgHom.id (ZMod 2) A)
    (ι.toLinearMap.comp (MvPolynomial.pderiv l).toLinearMap) (by simp)
    (fun r s ↦ by
      have hl := (MvPolynomial.pderiv l).leibniz r s
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      change ι ((MvPolynomial.pderiv l) (r * s)) = _
      rw [hl, smul_eq_mul, smul_eq_mul, mul_comm s, map_add, map_mul, map_mul,
        AlgHom.id_apply, add_comm]
      rfl)
    (fun _ ↦ 0)
    (fun i j ↦ by
      have hpX : (ι.toLinearMap.comp (MvPolynomial.pderiv l).toLinearMap) (MvPolynomial.X j) =
          ι (MvPolynomial.pderiv l (MvPolynomial.X j)) := rfl
      rw [hpX, MvPolynomial.pderiv_X]
      by_cases hlj : j = l
      · subst hlj; simp [Pi.single_eq_same]
      · simp [Pi.single_eq_of_ne hlj])
    (fun i j _ ↦ by simp)
  let dx : Fin 2 → (A →ₗ[ZMod 2] A) := fun s ↦ twoVarTwistedDeriv hs (AlgHom.id (ZMod 2) A)
    0 rfl (fun _ _ ↦ by simp) (fun i ↦ if i = s then 1 else 0)
    (fun i j ↦ by by_cases his : i = s <;> simp [his])
    (fun i j hij ↦ by
      by_cases his : i = s <;> by_cases hjs : j = s
      · exact absurd (his.trans hjs.symm) hij.ne
      · simp [his, hjs]
      · simp [his, hjs]
      · simp [his, hjs])
  have hdt_leib : ∀ (l : Fin 2) (u v : A), dt l (u * v) = dt l u * v + u * dt l v :=
    fun l ↦ twoVarTwistedDeriv_leibniz hs _ _ _ _ _ _ _
  have hdx_leib : ∀ (s : Fin 2) (u v : A), dx s (u * v) = dx s u * v + u * dx s v :=
    fun s ↦ twoVarTwistedDeriv_leibniz hs _ _ _ _ _ _ _
  have hdt_ι : ∀ (l : Fin 2) (f : MvPolynomial (Fin 2) (ZMod 2)),
      dt l (ι f) = ι (MvPolynomial.pderiv l f) := fun l f ↦
    twoVarTwistedDeriv_ι hs _ _ _ _ _ _ _ f
  have hdt_x : ∀ l i : Fin 2, dt l (x i) = 0 := fun l i ↦
    twoVarTwistedDeriv_var hs _ _ _ _ _ _ _ i
  have hdx_ι : ∀ (s : Fin 2) (f : MvPolynomial (Fin 2) (ZMod 2)), dx s (ι f) = 0 := fun s f ↦
    twoVarTwistedDeriv_ι hs _ _ _ _ _ _ _ f
  have hdx_x : ∀ s i : Fin 2, dx s (x i) = if i = s then 1 else 0 := fun s i ↦
    twoVarTwistedDeriv_var hs _ _ _ _ _ _ _ i
  have hdt_one : ∀ l : Fin 2, dt l 1 = 0 := fun l ↦ by
    have h1 : (1 : A) = ι 1 := (map_one ι).symm
    have hp1 : (1 : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.C 1 :=
      (map_one MvPolynomial.C).symm
    rw [h1, hdt_ι, hp1, MvPolynomial.pderiv_C, map_zero]
  have hdx_one : ∀ s : Fin 2, dx s 1 = 0 := fun s ↦ by
    have h1 : (1 : A) = ι 1 := (map_one ι).symm
    rw [h1, hdx_ι]
  have hcomm_tt : ∀ y : A, dt 1 (dt 0 y) = dt 0 (dt 1 y) := fun y ↦ by
    simpa only [one_smul] using
      spbw_twistedDeriv_comm h (AlgHom.id (ZMod 2) A) (AlgHom.id (ZMod 2) A) (dt 1) (dt 0) 1 1 rfl
        (fun _ ↦ rfl) (hdt_leib 1) (hdt_leib 0) (fun _ ↦ (one_smul _ _).symm)
        (fun _ ↦ (one_smul _ _).symm)
        (fun r ↦ by rw [hdt_ι, hdt_ι, hdt_ι, hdt_ι, MvPolynomial.pderiv_comm, one_smul])
        (fun l ↦ by rw [hdt_x, hdt_x, map_zero, map_zero, smul_zero]) y
  have hcomm_tx : ∀ (l s : Fin 2) (y : A), dx s (dt l y) = dt l (dx s y) := fun l s y ↦ by
    simpa only [one_smul] using
      spbw_twistedDeriv_comm h (AlgHom.id (ZMod 2) A) (AlgHom.id (ZMod 2) A) (dx s) (dt l) 1 1 rfl
        (fun _ ↦ rfl) (hdx_leib s) (hdt_leib l) (fun _ ↦ (one_smul _ _).symm)
        (fun _ ↦ (one_smul _ _).symm)
        (fun r ↦ by rw [hdt_ι, hdx_ι, hdx_ι, map_zero, smul_zero])
        (fun i ↦ by
          rw [hdt_x l i, hdx_x s i, map_zero]
          split_ifs <;> simp [hdt_one]) y
  have hcomm_xx : ∀ {r s : Fin 2}, r < s → ∀ y : A, dx s (dx r y) = dx r (dx s y) :=
    fun {r s} _ y ↦ by
      simpa only [one_smul] using
        spbw_twistedDeriv_comm h (AlgHom.id (ZMod 2) A) (AlgHom.id (ZMod 2) A) (dx s) (dx r) 1 1
          rfl (fun _ ↦ rfl) (hdx_leib s) (hdx_leib r) (fun _ ↦ (one_smul _ _).symm)
          (fun _ ↦ (one_smul _ _).symm)
          (fun q ↦ by rw [hdx_ι, hdx_ι, map_zero, map_zero, smul_zero])
          (fun l ↦ by
            rw [hdx_x r l, hdx_x s l]
            split_ifs <;> simp [hdx_one]) y
  let pd : Fin 4 → (A →ₗ[ZMod 2] A) := fun idx ↦
    if h2 : idx.1 < 2 then dt ⟨idx.1, h2⟩ else dx ⟨idx.1 - 2, by omega⟩
  have hpd_t : ∀ l : Fin 2, pd (l.castAdd 2) = dt l := fun l ↦ by
    fin_cases l <;> simp [pd]
  have hpd_x : ∀ s : Fin 2, pd (Fin.natAdd 2 s) = dx s := fun s ↦ by
    fin_cases s <;> simp [pd]
  let data : TwistedMultiDerivation (ZMod 2) A 4 :=
    { ν := fun _ ↦ AlgEquiv.refl
      partialDeriv := pd
      lam := 1
      ν_comm := fun _ _ _ ↦ rfl
      partialDeriv_leibniz := fun i u v ↦ by
        fin_cases i
        · exact hdt_leib 0 u v
        · exact hdt_leib 1 u v
        · exact hdx_leib 0 u v
        · exact hdx_leib 1 u v
      partialDeriv_ν := fun {i j} hij _ ↦ by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · simp [skewQ_lt _ hlt]
        · simp [skewQ_gt _ hgt]
      partialDeriv_comm := fun {i j} hij y ↦ by
        have hfin : (i : ℕ) < (j : ℕ) := hij
        fin_cases i <;> fin_cases j <;> try exact absurd hfin (by decide)
        · simpa [pd] using hcomm_tt y
        · simpa [pd] using hcomm_tx 0 0 y
        · simpa [pd] using hcomm_tx 0 1 y
        · simpa [pd] using hcomm_tx 1 0 y
        · simpa [pd] using hcomm_tx 1 1 y
        · simpa [pd] using hcomm_xx (by decide : (0 : Fin 2) < 1) y }
  refine ⟨hs, htab, data, fun _ ↦ rfl,
    fun l f ↦ by simp only [data, hpd_t]; exact hdt_ι l f,
    fun l i ↦ by simp only [data, hpd_t]; exact hdt_x l i,
    fun s f ↦ by simp only [data, hpd_x]; exact hdx_ι s f,
    fun s i ↦ by simp only [data, hpd_x]; exact hdx_x s i,
    fun hconn ↦ ?_⟩
  rw [TwistedExteriorForm.isConnected_iff] at hconn
  have hkill : ∀ r : Fin 4, data.partialDeriv r (ι (MvPolynomial.X 0 ^ 2)) = 0 := fun r ↦ by
    fin_cases r
    · change dt 0 (ι (MvPolynomial.X 0 ^ 2)) = 0
      rw [hdt_ι, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
        ← Nat.cast_smul_eq_nsmul (ZMod 2), Nat.cast_ofNat, zmod2_two_eq_zero, zero_smul, map_zero]
    · change dt 1 (ι (MvPolynomial.X 0 ^ 2)) = 0
      rw [hdt_ι, Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_zero, smul_zero, map_zero]
    · exact hdx_ι 0 (MvPolynomial.X 0 ^ 2)
    · exact hdx_ι 1 (MvPolynomial.X 0 ^ 2)
  obtain ⟨c, hc⟩ := hconn (ι (MvPolynomial.X 0 ^ 2)) hkill
  have hXc : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) (ZMod 2)) = MvPolynomial.C c := by
    apply h.injective
    have hc' : algebraMap (ZMod 2) A c = ι (MvPolynomial.C c) := by
      rw [← MvPolynomial.algebraMap_eq, ι.commutes]
    exact hc.symm.trans hc'
  have hev0 : (0 : ZMod 2) = c := by
    simpa using congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (0 : ZMod 2))) hXc
  have hev1 : (1 : ZMod 2) = c := by
    simpa using congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ZMod 2))) hXc
  exact one_ne_zero (hev1.trans hev0.symm)

/-- Remark 4.3 (`L2033`) characteristic-zero failure: over `ZMod 2`, `h(t₁) = t₁^2` satisfies
`derivative h = 0` without being constant. -/
theorem remark43_zmod2_nonconst :
    Polynomial.derivative (Polynomial.X ^ 2 : Polynomial (ZMod 2)) = 0 ∧
      ¬ ∃ h0 : ZMod 2, (Polynomial.X ^ 2 : Polynomial (ZMod 2)) = Polynomial.C h0 := by
  refine ⟨?_, fun ⟨h0, heq⟩ ↦ ?_⟩
  · rw [Polynomial.derivative_X_pow, Nat.cast_ofNat, pow_one, zmod2_two_eq_zero, map_zero,
      zero_mul]
  · have h2 := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 2) heq
    simp at h2

end Erratum1_CharZero

section Erratum2_Table1OmittedQ

/-- Verbatim printed Table 1 (`L605–630`) in Proposition 3.2, including
the printed typo `c_{1,2} = a₁⁻¹` in `(g₂)`/`(g₃)` (`L624–625`) and excluding all cases with
`q_{1,2}^{(1)} ≠ 0` or `q_{1,2}^{(2)} ≠ 0`. -/
def IsSingleVar2Table1Printed {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) : Prop :=
  qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
  ( ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
      ((p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0) ∨ c 0 1 = 1))
  ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
      (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
  ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
      (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
  ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
      (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
  ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧
      ((p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1 * (X + C (b 1 / ((a 1 : k) - 1)))) ∧ c 0 1 = 1) ∨
        ((∃ c0 : k, p 0 = C c0) ∧ p 1 = 0 ∧ c 0 1 = (a 1)⁻¹) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 1)⁻¹)))
  ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧
      (((∃ c0 : k, p 0 = C c0 * (X + C (b 0 / ((a 0 : k) - 1)))) ∧ p 1 = 0 ∧ c 0 1 = 1) ∨
        (p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1) ∧ c 0 1 = (a 0)⁻¹) ∨
        (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 0)⁻¹)))
  ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) ≠ 1 ∧ b 0 = 0 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧ c 0 1 = 1 ∧
      ∃ c0 c1 : k, p 0 = C c0 * X ∧ p 1 = C c1 * X) )

theorem isSingleVar2Table1Printed_def {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsSingleVar2Table1Printed a b p c q0 qk =
      (qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
      ( ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
          ((p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0) ∨ c 0 1 = 1))
      ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧
          ((p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1 * (X + C (b 1 / ((a 1 : k) - 1)))) ∧ c 0 1 = 1) ∨
            ((∃ c0 : k, p 0 = C c0) ∧ p 1 = 0 ∧ c 0 1 = (a 1)⁻¹) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 1)⁻¹)))
      ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧
          (((∃ c0 : k, p 0 = C c0 * (X + C (b 0 / ((a 0 : k) - 1)))) ∧ p 1 = 0 ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1) ∧ c 0 1 = (a 0)⁻¹) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 0)⁻¹)))
      ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) ≠ 1 ∧ b 0 = 0 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧ c 0 1 = 1 ∧
          ∃ c0 c1 : k, p 0 = C c0 * X ∧ p 1 = C c1 * X) )) := by
  rfl

theorem isSingleVar2Table1Printed_iff {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k) :
    IsSingleVar2Table1Printed a b p c q0 qk ↔
      qk 0 1 0 = 0 ∧ qk 0 1 1 = 0 ∧
      ( ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
          ((p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0) ∨ c 0 1 = 1))
      ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 ≠ 0 ∧ (a 1 : k) = 1 ∧ b 1 ≠ 0 ∧
          (((∃ c0 c1 : k, p 0 = C c0 ∧ p 1 = C c1) ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ q0 0 1 = 0)))
      ∨ ((a 0 : k) = 1 ∧ b 0 = 0 ∧ (a 1 : k) ≠ 1 ∧ q0 0 1 = 0 ∧
          ((p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1 * (X + C (b 1 / ((a 1 : k) - 1)))) ∧ c 0 1 = 1) ∨
            ((∃ c0 : k, p 0 = C c0) ∧ p 1 = 0 ∧ c 0 1 = (a 1)⁻¹) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 1)⁻¹)))
      ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) = 1 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧
          (((∃ c0 : k, p 0 = C c0 * (X + C (b 0 / ((a 0 : k) - 1)))) ∧ p 1 = 0 ∧ c 0 1 = 1) ∨
            (p 0 = 0 ∧ (∃ c1 : k, p 1 = C c1) ∧ c 0 1 = (a 0)⁻¹) ∨
            (p 0 = 0 ∧ p 1 = 0 ∧ c 0 1 ≠ 1 ∧ c 0 1 ≠ (a 0)⁻¹)))
      ∨ ((a 0 : k) ≠ 1 ∧ (a 1 : k) ≠ 1 ∧ b 0 = 0 ∧ b 1 = 0 ∧ q0 0 1 = 0 ∧ c 0 1 = 1 ∧
          ∃ c0 c1 : k, p 0 = C c0 * X ∧ p 1 = C c1 * X) ) := by
  exact Iff.rfl

/-- Counterexample to Proposition 3.2(1) (`L592`) "only in cases" of Table 1:
`ℚ[t] ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (N2Lie ℚ)` (`x₂ x₁ = x₁ x₂ + x₁`, `q_{1,2}^{(1)} = 1 ≠ 0`)
is a genuine single-variable skew PBW extension admitting simultaneous commuting extensions of
`ν_t, ν_{x₁}, ν_{x₂}` and differential smoothness, yet lies outside `IsSingleVar2Table1Printed`. -/
theorem singleVar2_n2Lie_auto_smooth_not_table1 :
    let A := Polynomial ℚ ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (N2Lie ℚ)
    let ι : Polynomial ℚ →ₐ[ℚ] A := Algebra.TensorProduct.includeLeft
    let x : Fin 2 → A := fun i ↦ (1 : Polynomial ℚ) ⊗ₜ[ℚ]
      UniversalEnvelopingAlgebra.ι ℚ (n2LieBasis ℚ i)
    let h := tensor_uea_isSkewPBW (R := Polynomial ℚ) (n2LieBasis ℚ)
    let qk : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 0 then 1 else 0
    ∃ (_hs : IsSingleVarSkewPBW h 1 0 0 1 0 qk),
      (∃ (νt : A ≃ₐ[ℚ] A) (νx : Fin 2 → (A ≃ₐ[ℚ] A)),
        (∀ f : Polynomial ℚ, νt (ι f) = ι f) ∧
        (∀ i : Fin 2, νt (x i) = x i) ∧
        (∀ (s : Fin 2) (f : Polynomial ℚ), νx s (ι f) = ι f) ∧
        (∀ s : Fin 2, νx s (x s) = x s) ∧
        (∀ s j : Fin 2, s < j → νx s (x j) = x j + algebraMap ℚ A (qk s j s)) ∧
        (∀ s i : Fin 2, i < s → νx s (x i) = x i) ∧
        (∀ (s : Fin 2) (y : A), νt (νx s y) = νx s (νt y)) ∧
        (∀ (r s : Fin 2) (y : A), νx r (νx s y) = νx s (νx r y))) ∧
      IsDifferentiallySmooth ℚ A ∧
      ¬ IsSingleVar2Table1Printed (k := ℚ) 1 0 0 1 0 qk ∧
      ¬ IsSingleVar2Table1Valid (k := ℚ) 1 0 0 1 0 qk := by
  dsimp only
  let A := Polynomial ℚ ⊗[ℚ] UniversalEnvelopingAlgebra ℚ (N2Lie ℚ)
  let ι : Polynomial ℚ →ₐ[ℚ] A := Algebra.TensorProduct.includeLeft
  let x : Fin 2 → A := fun i ↦ (1 : Polynomial ℚ) ⊗ₜ[ℚ]
    UniversalEnvelopingAlgebra.ι ℚ (n2LieBasis ℚ i)
  let h := tensor_uea_isSkewPBW (R := Polynomial ℚ) (n2LieBasis ℚ)
  let qk : Fin 2 → Fin 2 → Fin 2 → ℚ := fun i j r ↦ if i = 0 ∧ j = 1 ∧ r = 0 then 1 else 0
  have hs : IsSingleVarSkewPBW h 1 0 0 1 0 qk :=
    isSingleVarSkewPBW_of_generators h 1 0 0 1 0 qk
      (fun i ↦ by
        simp only [Pi.one_apply, Units.val_one, one_smul, Pi.zero_apply, zero_smul, add_zero,
          map_zero]
        change x i * (Polynomial.X ⊗ₜ[ℚ] 1) = (Polynomial.X ⊗ₜ[ℚ] 1) * x i
        dsimp only [x]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
          one_mul, mul_one, mul_one, one_mul])
      (fun i j hij ↦ by
        have hij' : i = 0 ∧ j = 1 := by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
        rcases hij' with ⟨rfl, rfl⟩
        have hlie := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
          (RingHom.id (UniversalEnvelopingAlgebra ℚ (N2Lie ℚ)))
          (n2LieBasis ℚ 1) (n2LieBasis ℚ 0)
        simp only [RingHom.id_apply, n2LieBasis_one, n2LieBasis_zero, n2X2_lie_n2X1] at hlie
        have hrel : UniversalEnvelopingAlgebra.ι ℚ (n2X2 ℚ) *
            UniversalEnvelopingAlgebra.ι ℚ (n2X1 ℚ) =
            UniversalEnvelopingAlgebra.ι ℚ (n2X1 ℚ) *
              UniversalEnvelopingAlgebra.ι ℚ (n2X2 ℚ) +
            UniversalEnvelopingAlgebra.ι ℚ (n2X1 ℚ) := sub_eq_iff_eq_add'.mp hlie
        change x 1 * x 0 =
          1 • (x 0 * x 1) + algebraMap ℚ A 0 + ∑ r : Fin 2, qk 0 1 r • x r
        have hq0 : qk 0 1 0 = 1 := rfl
        have hq1 : qk 0 1 1 = 0 := by simp [qk]
        rw [Fin.sum_univ_two, hq0, hq1, one_smul, one_smul, zero_smul, add_zero, map_zero,
          add_zero]
        dsimp only [x]
        simp only [n2LieBasis_zero, n2LieBasis_one]
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hrel,
          TensorProduct.tmul_add])
  have hT : SingleVarNuTConds (k := ℚ) 1 0 0 1 0 qk := by
    rw [singleVarNuTConds_iff]
    refine ⟨fun i ↦ by simp, fun i j hij ↦ ?_⟩
    have hij' : i = 0 ∧ j = 1 := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rcases hij' with ⟨rfl, rfl⟩
    refine ⟨fun r h0 h1 ↦ by fin_cases r <;> contradiction, ?_, ?_, ?_⟩ <;> simp [qk]
  have hX : SingleVarNuXConds (k := ℚ) 1 0 0 1 0 qk := by
    rw [singleVarNuXConds_iff]
    refine ⟨fun _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp, ?_⟩
    rw [skewPBWVarAutoConds_iff]
    intro s i j hij
    have hij' : i = 0 ∧ j = 1 := by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
    rcases hij' with ⟨rfl, rfl⟩
    rw [skewPBWVarAutoSlice_iff]
    refine ⟨fun hsi hsj ↦ by fin_cases s <;> contradiction, ?_, ?_,
      fun r hrs h0 h1 ↦ by fin_cases r <;> contradiction, ?_⟩
    · fin_cases s <;> simp [spbwVarU_self, spbwVarU_of_lt]
    · simp [qk]
    · fin_cases s <;> simp [spbwVarW_self, spbwVarW_of_lt, spbwVarW_of_gt, qk]
  obtain ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self, hνx_lt, hνx_gt, htx, hxx⟩ :=
    singleVar_auto_of_conds hs hT hX
  have hsmooth : IsDifferentiallySmooth ℚ A :=
    singleVar_isDifferentiallySmooth_of_conds hs hT hX
      (fun i j s hij hsi hsj ↦ by
        fin_cases i <;> fin_cases j <;> fin_cases s <;> simp at hij hsi hsj ⊢)
  have hAff10 : ∀ f : Polynomial ℚ, (polyAffineEquiv (1 : ℚˣ) (0 : ℚ)).symm f = f := fun f ↦ by
    refine (polyAffineEquiv (1 : ℚˣ) (0 : ℚ)).symm_apply_eq.mpr ?_
    change f = (polyAffineEquiv (1 : ℚˣ) (0 : ℚ)).toAlgHom f
    rw [polyAffineEquiv_toAlgHom, Units.val_one, polyAffineEndo_one_zero]
    rfl
  refine ⟨hs, ⟨νt, νx, hνt_C, fun i ↦ by simpa using hνt_x i,
    fun s f ↦ (hνx_C s f).trans (congrArg (fun g ↦ ι g) (hAff10 f)), hνx_self,
    fun s j hsj ↦ by simpa [qk] using hνx_lt s j hsj,
    fun s i his ↦ by
      have hsi' : i = 0 ∧ s = 1 := by fin_cases i <;> fin_cases s <;> simp at his ⊢
      rcases hsi' with ⟨rfl, rfl⟩
      simpa [qk] using hνx_gt 1 0 his,
    htx, hxx⟩, hsmooth, ?_, ?_⟩
  · intro hprt
    have hq0 := (isSingleVar2Table1Printed_iff 1 0 0 1 0 qk).mp hprt |>.1
    norm_num [qk] at hq0
  · intro hval
    have hq0 := (isSingleVar2Table1Valid_iff 1 0 0 1 0 qk).mp hval |>.1
    norm_num [qk] at hq0

end Erratum2_Table1OmittedQ

section Erratum3_Table1G2

/-- Disproof of Table 1 `(g₂)` (`L624`): any parameters satisfying printed `(g₂)` with `p₂ ≠ 0`
and `a₁^2 ≠ 1` fail `SingleVarNuXConds`, so `ν_{x₁}` cannot extend. -/
theorem singleVar2_printed_g2_no_nuX {k : Type*} [Field k] (a : Fin 2 → kˣ) (b : Fin 2 → k)
    (p : Fin 2 → Polynomial k) (c : Fin 2 → Fin 2 → kˣ) (q0 : Fin 2 → Fin 2 → k)
    (qk : Fin 2 → Fin 2 → Fin 2 → k)
    (ha1 : (a 1 : k) = 1) (hb1 : b 1 = 0)
    (hgsq : (a 0 : k) ^ 2 ≠ 1) (hc1 : ∃ c1 : k, c1 ≠ 0 ∧ p 1 = Polynomial.C c1)
    (hc_g2 : c 0 1 = (a 0)⁻¹) :
    ¬ SingleVarNuXConds a b p c q0 qk := by
  intro hX
  obtain ⟨c1, hc1_ne, hp1⟩ := hc1
  have hcond := (singleVarNuXConds_iff a b p c q0 qk).mp hX |>.2.2.1 0 1 (by decide)
  rw [spbwVarU_of_lt (by decide : (0 : Fin 2) < 1), hc_g2, hp1, ha1, hb1, sub_self, map_zero,
    zero_mul, add_zero, mul_zero, Units.smul_def, Algebra.smul_def, Algebra.smul_def,
    ← Polynomial.algebraMap_eq, ← map_mul] at hcond
  rw [AlgEquiv.commutes, ← map_mul, ← map_sub, Polynomial.algebraMap_eq] at hcond
  have hc0 := congrArg (fun f : Polynomial k ↦ f.coeff 0) hcond
  rw [Polynomial.coeff_C_zero, Polynomial.coeff_zero, Units.val_inv_eq_inv_val] at hc0
  have hsq_inv : ((a 0 : k)⁻¹ * (a 0 : k)⁻¹ - 1) * c1 = 0 := by linear_combination hc0
  rcases mul_eq_zero.mp hsq_inv with hinv | hc1_z
  · have hsq1 : (a 0 : k) ^ 2 = 1 := by
      have ha0 : (a 0 : k) ≠ 0 := (a 0).ne_zero
      field_simp [ha0] at hinv
      linear_combination -hinv
    exact hgsq hsq1
  · exact hc1_ne hc1_z

private lemma mat2_ext_eo {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Scaling automorphism `x₁ ↦ 2 x₁`, `t ↦ t` on `ℚ[t][x₁; σ₀]` for the repaired `(g₂)` witness. -/
noncomputable def g2ScaleAlgHom :
    OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0)) →ₐ[ℚ]
    OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0)) :=
  OreExtension.liftAlgHom OreExtension.CAlgHom ((2 : ℚ) • OreExtension.X) fun f ↦ by
    simp only [OreExtension.CAlgHom_eq_C, smul_mul_assoc, OreExtension.X_mul_C,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, mul_smul_comm]

private lemma g2ScaleAlgHom_C (f : Polynomial ℚ) :
    g2ScaleAlgHom (OreExtension.C f) = OreExtension.C f := by
  simp only [g2ScaleAlgHom, OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C]

private lemma g2ScaleAlgHom_X :
    g2ScaleAlgHom OreExtension.X = (2 : ℚ) • OreExtension.X :=
  OreExtension.liftAlgHom_X _ _ _

private noncomputable def g2ScaleInvAlgHom :
    OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0)) →ₐ[ℚ]
    OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0)) :=
  OreExtension.liftAlgHom OreExtension.CAlgHom ((2⁻¹ : ℚ) • OreExtension.X) fun f ↦ by
    simp only [OreExtension.CAlgHom_eq_C, smul_mul_assoc, OreExtension.X_mul_C,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, mul_smul_comm]

private lemma g2ScaleAlgHom_injective : Function.Injective g2ScaleAlgHom := by
  have hcomp : g2ScaleInvAlgHom.comp g2ScaleAlgHom = AlgHom.id ℚ _ := by
    apply OreExtension.algHom_ext
    · intro f
      simp only [AlgHom.comp_apply, g2ScaleAlgHom_C, g2ScaleInvAlgHom, OreExtension.liftAlgHom_C,
        OreExtension.CAlgHom_eq_C, AlgHom.id_apply]
    · simp only [AlgHom.comp_apply, g2ScaleAlgHom_X, map_smul, g2ScaleInvAlgHom,
        OreExtension.liftAlgHom_X, smul_smul, AlgHom.id_apply]
      norm_num
  exact Function.LeftInverse.injective (AlgHom.congr_fun hcomp)

private noncomputable def g2MatrixΦ0 :
    Polynomial ℚ →ₐ[ℚ]
      Matrix (Fin 2) (Fin 2)
        (OreExtension (polyAffineEndo (2 : ℚ) 0)
          (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0))) where
  toFun f := !![OreExtension.C f, OreExtension.C (Polynomial.derivative f); 0, OreExtension.C f]
  map_one' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' f g := by
    refine mat2_ext_eo ?_ ?_ ?_ ?_
    · simp [Matrix.mul_apply, Fin.sum_univ_two, OreExtension.C_mul]
    · have h01 :
          (!![(OreExtension.C f : OreExtension (polyAffineEndo (2 : ℚ) 0) 0),
              OreExtension.C (Polynomial.derivative f); 0, OreExtension.C f] *
            !![(OreExtension.C g : OreExtension (polyAffineEndo (2 : ℚ) 0) 0),
              OreExtension.C (Polynomial.derivative g); 0, OreExtension.C g]) 0 1 =
          OreExtension.C f * OreExtension.C (Polynomial.derivative g) +
            OreExtension.C (Polynomial.derivative f) * OreExtension.C g := by
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      change OreExtension.C (Polynomial.derivative (f * g)) = _
      rw [h01, Polynomial.derivative_mul, map_add, OreExtension.C_mul, OreExtension.C_mul,
        add_comm]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, OreExtension.C_mul]
  map_zero' := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp
  map_add' f g := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> simp [map_add]
  commutes' r := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.algebraMap_matrix_apply, ← Polynomial.algebraMap_eq]

/-- `2 × 2` matrix representation constructing the `g2ScaleAlgHom`-derivation with `δ₁(t) = 1`
and `δ₁(x₁) = 0` for the repaired `(g₂)` witness. -/
noncomputable def g2MatrixAlgHom :
    OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0)) →ₐ[ℚ]
    Matrix (Fin 2) (Fin 2)
      (OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0))) :=
  let R1 := OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0))
  let ΦX : Matrix (Fin 2) (Fin 2) R1 := !![(2 : ℚ) • OreExtension.X, 0; 0, OreExtension.X]
  OreExtension.liftAlgHom g2MatrixΦ0 ΦX fun f ↦ by
    have hchain : Polynomial.derivative (polyAffineEndo (2 : ℚ) 0 f) =
        Polynomial.C 2 * polyAffineEndo (2 : ℚ) 0 (Polynomial.derivative f) := by
      rw [polyAffineEndo_apply, Polynomial.derivative_comp, polyAffineEndo_apply]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, zero_add, Polynomial.derivative_X, mul_one, add_zero]
    rw [SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
    refine mat2_ext_eo ?_ ?_ ?_ ?_
    · have h00l : (ΦX * g2MatrixΦ0 f) 0 0 = (2 : ℚ) • OreExtension.X * OreExtension.C f := by
        simp [ΦX, g2MatrixΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      have h00r : (g2MatrixΦ0 (polyAffineEndo 2 0 f) * ΦX) 0 0 =
          OreExtension.C (polyAffineEndo 2 0 f) * ((2 : ℚ) • OreExtension.X) := by
        simp [ΦX, g2MatrixΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h00l, h00r, smul_mul_assoc, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
        Pi.zero_apply, map_zero, add_zero, mul_smul_comm]
    · have h01l : (ΦX * g2MatrixΦ0 f) 0 1 =
          (2 : ℚ) • OreExtension.X * OreExtension.C (Polynomial.derivative f) := by
        simp [ΦX, g2MatrixΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      have h01r : (g2MatrixΦ0 (polyAffineEndo 2 0 f) * ΦX) 0 1 =
          OreExtension.C (Polynomial.derivative (polyAffineEndo 2 0 f)) * OreExtension.X := by
        simp [ΦX, g2MatrixΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h01l, h01r, smul_mul_assoc, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
        Pi.zero_apply, map_zero, add_zero, hchain, OreExtension.C_mul,
        ← Polynomial.algebraMap_eq, ← OreExtension.algebraMap_apply, ← Algebra.smul_def,
        smul_mul_assoc]
    · simp [ΦX, g2MatrixΦ0, Matrix.mul_apply, Fin.sum_univ_two]
    · have h11l : (ΦX * g2MatrixΦ0 f) 1 1 = OreExtension.X * OreExtension.C f := by
        simp [ΦX, g2MatrixΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      have h11r : (g2MatrixΦ0 (polyAffineEndo 2 0 f) * ΦX) 1 1 =
          OreExtension.C (polyAffineEndo 2 0 f) * OreExtension.X := by
        simp [ΦX, g2MatrixΦ0, Matrix.mul_apply, Fin.sum_univ_two]
      rw [h11l, h11r, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply,
        map_zero, add_zero]

private lemma g2MatrixAlgHom_C (f : Polynomial ℚ) :
    g2MatrixAlgHom (OreExtension.C f) = g2MatrixΦ0 f := by
  simp only [g2MatrixAlgHom, OreExtension.liftAlgHom_C]

private lemma g2MatrixAlgHom_X :
    g2MatrixAlgHom OreExtension.X = !![(2 : ℚ) • OreExtension.X, 0; 0, OreExtension.X] := by
  simp only [g2MatrixAlgHom, OreExtension.liftAlgHom_X]

private lemma g2MatrixAlgHom_10 (u :
    OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0))) :
    g2MatrixAlgHom u 1 0 = 0 := by
  induction u using OreExtension.induction_on_mul with
  | C f => simp [g2MatrixAlgHom_C, g2MatrixΦ0]
  | X => simp [g2MatrixAlgHom_X]
  | add _ _ ha hb => simp [ha, hb]
  | mul _ _ ha hb => simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]

/-- Top-left entry `(0, 0)` of `g2MatrixAlgHom` equals `g2ScaleAlgHom`. -/
theorem g2MatrixAlgHom_00 (r :
    OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0))) :
    g2MatrixAlgHom r 0 0 = g2ScaleAlgHom r := by
  induction r using OreExtension.induction_on_mul with
  | C f => simp [g2MatrixAlgHom_C, g2MatrixΦ0, g2ScaleAlgHom_C]
  | X => simp [g2MatrixAlgHom_X, g2ScaleAlgHom_X]
  | add _ _ hp hq => simp [hp, hq]
  | mul a b hp hq => simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hq, g2MatrixAlgHom_10 b]

/-- Bottom-right entry `(1, 1)` of `g2MatrixAlgHom` equals the identity. -/
theorem g2MatrixAlgHom_11 (r :
    OreExtension (polyAffineEndo (2 : ℚ) 0) (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0))) :
    g2MatrixAlgHom r 1 1 = r := by
  induction r using OreExtension.induction_on_mul with
  | C f => simp [g2MatrixAlgHom_C, g2MatrixΦ0]
  | X => simp [g2MatrixAlgHom_X]
  | add _ _ hp hq => simp [hp, hq]
  | mul a b hp hq => simp [Matrix.mul_apply, Fin.sum_univ_two, hp, hq, g2MatrixAlgHom_10 a]

/-- Repaired Table 1 `(g₂)` witness: explicit two-step Ore extension over `ℚ[t]` with
`x₁ t = 2 t x₁`, `x₂ t = t x₂ + 1`, and `x₂ x₁ = 2 x₁ x₂` (`c_{1,2} = a₁ = 2 ≠ a₁⁻¹`). It is a
genuine single-variable skew PBW extension satisfying `IsSingleVar2Table1Valid`, admits
simultaneous commuting extensions of `ν_t, ν_{x₁}, ν_{x₂}`, is differentially smooth, and refutes
`IsSingleVar2Table1Printed`. -/
theorem singleVar2_g2_repaired_witness :
    let δ1 : SigmaDerivation g2ScaleAlgHom :=
      TauCeti.SigmaDerivation.ofMatrix g2MatrixAlgHom g2MatrixAlgHom_00 g2MatrixAlgHom_11
    let A := OreExtension g2ScaleAlgHom δ1
    let ι : Polynomial ℚ →ₐ[ℚ] A :=
      (OreExtension.CAlgHom (σ := g2ScaleAlgHom) (δ := δ1)).comp
        (OreExtension.CAlgHom (σ := polyAffineEndo (2 : ℚ) 0) (δ := 0))
    let x : Fin 2 → A := ![OreExtension.C OreExtension.X, OreExtension.X]
    let a : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), 1]
    let p : Fin 2 → Polynomial ℚ := ![0, Polynomial.C 1]
    let c : Fin 2 → Fin 2 → ℚˣ := fun _ _ ↦ Units.mk0 2 (by norm_num)
    ∃ (h : IsSkewPBWExtension ι.toRingHom 2 x) (_hs : IsSingleVarSkewPBW h a 0 p c 0 0),
      IsSingleVar2Table1Valid a 0 p c 0 0 ∧
      (∃ (νt : A ≃ₐ[ℚ] A) (νx : Fin 2 → (A ≃ₐ[ℚ] A)),
        (∀ f : Polynomial ℚ, νt (ι f) = ι f) ∧
        (∀ i : Fin 2, νt (x i) = (a i : ℚ) • x i + ι (Polynomial.derivative (p i))) ∧
        (∀ (s : Fin 2) (f : Polynomial ℚ),
          νx s (ι f) = ι ((polyAffineEquiv (a s) (0 : ℚ)).symm f)) ∧
        (∀ s : Fin 2, νx s (x s) = x s) ∧
        (∀ s j : Fin 2, s < j → νx s (x j) = (c s j : ℚ) • x j) ∧
        (∀ s i : Fin 2, i < s → νx s (x i) = ((c i s)⁻¹ : ℚˣ) • x i) ∧
        (∀ (s : Fin 2) (y : A), νt (νx s y) = νx s (νt y)) ∧
        (∀ (r s : Fin 2) (y : A), νx r (νx s y) = νx s (νx r y))) ∧
      IsDifferentiallySmooth ℚ A ∧
      ¬ IsSingleVar2Table1Printed a 0 p c 0 0 := by
  dsimp only
  let δ1 : SigmaDerivation g2ScaleAlgHom :=
    TauCeti.SigmaDerivation.ofMatrix g2MatrixAlgHom g2MatrixAlgHom_00 g2MatrixAlgHom_11
  let A := OreExtension g2ScaleAlgHom δ1
  let ι1 := OreExtension.CAlgHom (σ := polyAffineEndo (2 : ℚ) 0)
    (δ := (0 : SigmaDerivation (polyAffineEndo (2 : ℚ) 0)))
  let ι : Polynomial ℚ →ₐ[ℚ] A := (OreExtension.CAlgHom (σ := g2ScaleAlgHom) (δ := δ1)).comp ι1
  let h0 : IsSkewPBWExtension ι1.toRingHom 1 (fun _ ↦ OreExtension.X) :=
    oreExtension_isSkewPBWExtension (polyAffineEndo (2 : ℚ) 0)
      (polyAffineEndo_injective (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)) 0) 0
  have hσ_base : ∀ f : Polynomial ℚ, g2ScaleAlgHom (ι1 f) ∈ Set.range ι1 := fun f ↦
    ⟨f, by rw [OreExtension.CAlgHom_eq_C, g2ScaleAlgHom_C]⟩
  have hδ_base : ∀ f : Polynomial ℚ, δ1 (ι1 f) ∈ Set.range ι1 := fun f ↦
    ⟨Polynomial.derivative f, by
      dsimp only [δ1]
      rw [TauCeti.SigmaDerivation.ofMatrix_apply, OreExtension.CAlgHom_eq_C,
        OreExtension.CAlgHom_eq_C, g2MatrixAlgHom_C]
      rfl⟩
  let u2p : (Polynomial ℚ)ˣ :=
    ⟨Polynomial.C 2, Polynomial.C (2⁻¹ : ℚ),
      by rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one],
      by rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]⟩
  have hσ_var : ∀ i : Fin 1, ∃ (d : (Polynomial ℚ)ˣ) (s₀ : Polynomial ℚ),
      g2ScaleAlgHom OreExtension.X = ι1 (d : Polynomial ℚ) * OreExtension.X + ι1 s₀ := fun _ ↦
    ⟨u2p, 0, by
      rw [g2ScaleAlgHom_X, OreExtension.CAlgHom_eq_C, OreExtension.CAlgHom_eq_C, map_zero,
        add_zero, Algebra.smul_def, OreExtension.algebraMap_apply, Polynomial.algebraMap_eq]⟩
  have hδ_var : ∀ i : Fin 1, ∃ (r₀ : Polynomial ℚ) (rk : Fin 1 → Polynomial ℚ),
      δ1 OreExtension.X = ι1 r₀ + ∑ j : Fin 1, ι1 (rk j) * OreExtension.X := fun _ ↦
    ⟨0, 0, by simp [δ1, g2MatrixAlgHom_X]⟩
  let hsnoc := oreExtension_isSkewPBWExtension_step h0 g2ScaleAlgHom g2ScaleAlgHom_injective δ1
    hσ_base hδ_base hσ_var hδ_var
  let x : Fin 2 → A := ![OreExtension.C OreExtension.X, OreExtension.X]
  have hx :
      Fin.snoc (fun (_ : Fin 1) ↦ (OreExtension.C OreExtension.X : A)) OreExtension.X = x := by
    ext i; fin_cases i <;> rfl
  let h : IsSkewPBWExtension ι.toRingHom 2 x := hx ▸ hsnoc
  let a : Fin 2 → ℚˣ := ![Units.mk0 2 (by norm_num), 1]
  let p : Fin 2 → Polynomial ℚ := ![0, Polynomial.C 1]
  let c : Fin 2 → Fin 2 → ℚˣ := fun _ _ ↦ Units.mk0 2 (by norm_num)
  have hC : ∀ f : Polynomial ℚ, ι f = OreExtension.C (OreExtension.C f) := fun f ↦ by
    simp [ι, ι1, OreExtension.CAlgHom_eq_C]
  have hs : IsSingleVarSkewPBW h a 0 p c 0 0 :=
    isSingleVarSkewPBW_of_generators h a 0 p c 0 0
      (fun i ↦ by
        fin_cases i
        · change OreExtension.C OreExtension.X * ι Polynomial.X =
            (Units.mk0 (2 : ℚ) (by norm_num) : ℚ) •
              (ι Polynomial.X * OreExtension.C OreExtension.X) +
              (0 : ℚ) • OreExtension.C OreExtension.X + ι 0
          have h2X : (OreExtension.C (Polynomial.C (2 : ℚ) * Polynomial.X) :
              OreExtension (polyAffineEndo (2 : ℚ) 0) 0) =
              (2 : ℚ) • OreExtension.C Polynomial.X := by
            rw [OreExtension.C_mul, ← Polynomial.algebraMap_eq, ← OreExtension.algebraMap_apply,
              ← Algebra.smul_def]
          have hsmC : ∀ u : OreExtension (polyAffineEndo (2 : ℚ) 0) 0,
              (OreExtension.C ((2 : ℚ) • u) : A) = (2 : ℚ) • OreExtension.C u := fun u ↦ by
            simp only [← OreExtension.CAlgHom_eq_C, map_smul]
          rw [hC, map_zero, zero_smul, add_zero, add_zero, ← OreExtension.C_mul,
            ← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply,
            map_zero, add_zero, polyAffineEndo_X, map_zero, add_zero, h2X, smul_mul_assoc,
            hsmC, Units.val_mk0]
        · change OreExtension.X * ι Polynomial.X =
            ((1 : ℚˣ) : ℚ) • (ι Polynomial.X * OreExtension.X) +
              (0 : ℚ) • OreExtension.X + ι (Polynomial.C 1)
          rw [hC, Units.val_one, one_smul, zero_smul, add_zero, OreExtension.X_mul_C]
          have hσ1 : g2ScaleAlgHom (OreExtension.C Polynomial.X) = OreExtension.C Polynomial.X :=
            g2ScaleAlgHom_C Polynomial.X
          have hδ1 : δ1 (OreExtension.C Polynomial.X) = 1 := by
            simp [δ1, g2MatrixAlgHom_C, g2MatrixΦ0]
          have hC1 : (OreExtension.C (OreExtension.C (Polynomial.C (1 : ℚ))) : A) = 1 := by
            simp [OreExtension.C_one]
          rw [hσ1, hδ1, OreExtension.C_one, hC, hC1])
      (fun i j hij ↦ by
        have hij' : i = 0 ∧ j = 1 := by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
        rcases hij' with ⟨rfl, rfl⟩
        change OreExtension.X * OreExtension.C OreExtension.X =
          (Units.mk0 (2 : ℚ) (by norm_num) : ℚ) •
            (OreExtension.C OreExtension.X * OreExtension.X) +
            algebraMap ℚ A 0 + ∑ _ : Fin 2, (0 : ℚ) • _
        simp_rw [zero_smul]
        rw [map_zero, add_zero, Finset.sum_const_zero, add_zero, OreExtension.X_mul_C]
        have hσx : g2ScaleAlgHom OreExtension.X = (2 : ℚ) • OreExtension.X := g2ScaleAlgHom_X
        have hδx : δ1 OreExtension.X = 0 := by simp [δ1, g2MatrixAlgHom_X]
        rw [hσx, hδx, ← OreExtension.CAlgHom_eq_C (σ := g2ScaleAlgHom) (δ := δ1) 0, map_zero,
          add_zero, ← OreExtension.CAlgHom_eq_C (σ := g2ScaleAlgHom) (δ := δ1), map_smul,
          OreExtension.CAlgHom_eq_C, smul_mul_assoc, Units.val_mk0])
  have hval : IsSingleVar2Table1Valid a 0 p c 0 0 := by
    rw [isSingleVar2Table1Valid_iff]
    refine ⟨rfl, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))⟩
    refine ⟨by norm_num [a], rfl, rfl, rfl, Or.inr (Or.inl ⟨rfl, ⟨1, rfl⟩, by ext; simp [c, a]⟩)⟩
  obtain ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self, hνx_lt, hνx_gt, htx, hxx⟩ :=
    singleVar2_table1_auto_and_comm hs hval
  have hsm := singleVar2_table1_isDifferentiallySmooth hs hval
  refine ⟨h, hs, hval, ⟨νt, νx, hνt_C, hνt_x, hνx_C, hνx_self,
    fun s j hsj ↦ by simpa [c] using hνx_lt s j hsj,
    fun s i his ↦ by simpa [c] using hνx_gt s i his, htx, hxx⟩, hsm, ?_⟩
  intro hprt
  rw [isSingleVar2Table1Printed_iff] at hprt
  rcases hprt.2.2 with ⟨ha0, _⟩ | ⟨ha0, _⟩ | ⟨ha0, _⟩ | ⟨ha0, _⟩ | ⟨ha0, _⟩ |
      ⟨_, _, _, _, hcases⟩ | ⟨ha0, ha1, _⟩
  · norm_num [a] at ha0
  · norm_num [a] at ha0
  · norm_num [a] at ha0
  · norm_num [a] at ha0
  · norm_num [a] at ha0
  · rcases hcases with ⟨_, hp1, _⟩ | ⟨_, _, hca⟩ | ⟨_, hp1, _⟩
    · have hp1' := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hp1
      norm_num [p] at hp1'
    · have hca' := congrArg Units.val hca
      norm_num [c, a] at hca'
    · have hp1' := congrArg (fun f : Polynomial ℚ ↦ f.coeff 0) hp1
      norm_num [p] at hp1'
  · norm_num [a] at ha1

/-- Algebra-level refutation of printed Table 1 `(g₂)` (`L624`): for any `IsSingleVarSkewPBW`
extension satisfying printed `(g₂)` with `p₂ ≠ 0` and `a₁^2 ≠ 1`, the maps `ν_{x_s}` do not extend
to algebra automorphisms. -/
theorem singleVar2_printed_g2_no_auto {k A : Type*} [Field k] [Ring A] [Algebra k A]
    {ι : Polynomial k →ₐ[k] A} {x : Fin 2 → A}
    {h : IsSkewPBWExtension ι.toRingHom 2 x} {a : Fin 2 → kˣ} {b : Fin 2 → k}
    {p : Fin 2 → Polynomial k} {c : Fin 2 → Fin 2 → kˣ} {q0 : Fin 2 → Fin 2 → k}
    {qk : Fin 2 → Fin 2 → Fin 2 → k} (hs : IsSingleVarSkewPBW h a b p c q0 qk)
    (ha1 : (a 1 : k) = 1) (hb1 : b 1 = 0)
    (hgsq : (a 0 : k) ^ 2 ≠ 1) (hc1 : ∃ c1 : k, c1 ≠ 0 ∧ p 1 = Polynomial.C c1)
    (hc_g2 : c 0 1 = (a 0)⁻¹) :
    ¬ (∀ s : Fin 2, ∃ νx : A ≃ₐ[k] A,
      (∀ f : Polynomial k, νx (ι f) = ι ((polyAffineEquiv (a s) (b s)).symm f)) ∧
      νx (x s) = x s ∧
      (∀ j : Fin 2, s < j → νx (x j) = (c s j : k) • x j + algebraMap k A (qk s j s)) ∧
      (∀ i : Fin 2, i < s →
        νx (x i) = ((c i s)⁻¹ : kˣ) • x i +
          algebraMap k A (-(((c i s)⁻¹ : kˣ) : k) * qk i s s))) := by
  intro hauto
  exact singleVar2_printed_g2_no_nuX a b p c q0 qk ha1 hb1 hgsq hc1 hc_g2
    ((singleVar_nuX_extends_iff hs).mp hauto)

private abbrev SingleVar3Step1 :=
  OreExtension (AlgHom.id ℚ (Polynomial ℚ)) (0 : SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ)))

private noncomputable def sv3Scale1 : SingleVar3Step1 →ₐ[ℚ] SingleVar3Step1 :=
  OreExtension.liftAlgHom OreExtension.CAlgHom ((2 : ℚ) • OreExtension.X) fun f ↦ by
    simp only [OreExtension.CAlgHom_eq_C, smul_mul_assoc, OreExtension.X_mul_C,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply, mul_smul_comm]

private lemma sv3Scale1_C (f : Polynomial ℚ) :
    sv3Scale1 (OreExtension.C f) = OreExtension.C f := by
  simp only [sv3Scale1, OreExtension.liftAlgHom_C, OreExtension.CAlgHom_eq_C]

private lemma sv3Scale1_X : sv3Scale1 OreExtension.X = (2 : ℚ) • OreExtension.X :=
  OreExtension.liftAlgHom_X _ _ _

private noncomputable def sv3Scale1Inv : SingleVar3Step1 →ₐ[ℚ] SingleVar3Step1 :=
  OreExtension.liftAlgHom OreExtension.CAlgHom ((2⁻¹ : ℚ) • OreExtension.X) fun f ↦ by
    simp only [OreExtension.CAlgHom_eq_C, smul_mul_assoc, OreExtension.X_mul_C,
      SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply, mul_smul_comm]

private lemma sv3Scale1_injective : Function.Injective sv3Scale1 := by
  have hcomp : sv3Scale1Inv.comp sv3Scale1 = AlgHom.id ℚ SingleVar3Step1 := by
    apply OreExtension.algHom_ext
    · intro f
      simp only [AlgHom.comp_apply, sv3Scale1_C, sv3Scale1Inv, OreExtension.liftAlgHom_C,
        OreExtension.CAlgHom_eq_C, AlgHom.id_apply]
    · simp only [AlgHom.comp_apply, sv3Scale1_X, map_smul, sv3Scale1Inv,
        OreExtension.liftAlgHom_X, smul_smul, AlgHom.id_apply]
      norm_num
  exact Function.LeftInverse.injective (AlgHom.congr_fun hcomp)

private abbrev SingleVar3Step2 :=
  OreExtension sv3Scale1 (0 : SigmaDerivation sv3Scale1)

private abbrev SingleVar3Alg :=
  OreExtension (AlgHom.id ℚ SingleVar3Step2) (0 : SigmaDerivation (AlgHom.id ℚ SingleVar3Step2))

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems 3.5
and 3.7: explicit non-commutative 3-step Ore extension over `ℚ[t]`
(`x₁ x₀ = 2 x₀ x₁`, `t` and `x₂` central) realizing Table 2/3 case `(a)` with `c₀₁ = 2 ≠ 1`. -/
theorem singleVar3_table2_nonvacuity :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra ℚ A)
      (ι : Polynomial ℚ →ₐ[ℚ] A) (x : Fin 3 → A)
      (c : Fin 3 → Fin 3 → ℚˣ)
      (h : IsSkewPBWExtension ι.toRingHom 3 x) (_hs : IsSingleVarSkewPBW h 1 0 0 c 0 0),
      IsSingleVarTableNValid 3 ∅ 1 0 0 c 0 0 ∧ IsDifferentiallySmooth ℚ A := by
  let ι1 := OreExtension.CAlgHom (σ := AlgHom.id ℚ (Polynomial ℚ))
    (δ := (0 : SigmaDerivation (AlgHom.id ℚ (Polynomial ℚ))))
  let ι2 := (OreExtension.CAlgHom (σ := sv3Scale1) (δ := 0)).comp ι1
  let ι : Polynomial ℚ →ₐ[ℚ] SingleVar3Alg :=
    (OreExtension.CAlgHom (σ := AlgHom.id ℚ SingleVar3Step2) (δ := 0)).comp ι2
  let u2p : (Polynomial ℚ)ˣ :=
    ⟨Polynomial.C 2, Polynomial.C (2⁻¹ : ℚ),
      by rw [← map_mul, mul_inv_cancel₀ (by norm_num), map_one],
      by rw [← map_mul, inv_mul_cancel₀ (by norm_num), map_one]⟩
  have h1 := oreExtension_isSkewPBWExtension (AlgHom.id ℚ (Polynomial ℚ)) Function.injective_id 0
  have h2 := oreExtension_isSkewPBWExtension_step h1 sv3Scale1 sv3Scale1_injective 0
    (fun f ↦ ⟨f, by simp [OreExtension.CAlgHom_eq_C, sv3Scale1_C]⟩)
    (fun _ ↦ ⟨0, by simp⟩)
    (fun _ ↦ ⟨u2p, 0, by
      rw [sv3Scale1_X, OreExtension.CAlgHom_eq_C, OreExtension.CAlgHom_eq_C, map_zero,
        add_zero, Algebra.smul_def, OreExtension.algebraMap_apply, Polynomial.algebraMap_eq]⟩)
    (fun _ ↦ ⟨0, fun _ ↦ 0, by simp⟩)
  have h3 := oreExtension_isSkewPBWExtension_step h2 (AlgHom.id ℚ SingleVar3Step2)
    Function.injective_id 0
    (fun f ↦ ⟨f, by simp [OreExtension.CAlgHom_eq_C]⟩)
    (fun _ ↦ ⟨0, by simp⟩) (fun _ ↦ ⟨1, 0, by simp⟩) (fun _ ↦ ⟨0, fun _ ↦ 0, by simp⟩)
  let x : Fin 3 → SingleVar3Alg := ![OreExtension.C (OreExtension.C OreExtension.X),
    OreExtension.C OreExtension.X, OreExtension.X]
  have hx : Fin.snoc (α := fun _ ↦ SingleVar3Alg)
      (fun i : Fin 2 ↦ OreExtension.C (Fin.snoc (α := fun _ ↦ SingleVar3Step2)
        (fun _ : Fin 1 ↦ OreExtension.C OreExtension.X) OreExtension.X i))
      OreExtension.X = x := by
    ext i; fin_cases i <;> rfl
  have h : IsSkewPBWExtension ι.toRingHom 3 x := hx ▸ h3
  let u2 : ℚˣ := Units.mk0 2 (by norm_num)
  let c : Fin 3 → Fin 3 → ℚˣ := fun i j ↦ if i = 0 ∧ j = 1 then u2 else 1
  have hC : ∀ f : Polynomial ℚ, ι f = OreExtension.C (OreExtension.C (OreExtension.C f)) :=
    fun f ↦ by simp [ι, ι2, ι1, OreExtension.CAlgHom_eq_C]
  have hs : IsSingleVarSkewPBW h 1 0 0 c 0 0 :=
    isSingleVarSkewPBW_of_generators h 1 0 0 c 0 0
      (fun i ↦ by
        simp only [Pi.one_apply, Units.val_one, one_smul, Pi.zero_apply, zero_smul, map_zero,
          add_zero]
        rw [hC]
        fin_cases i
        · change OreExtension.C (OreExtension.C OreExtension.X) *
              OreExtension.C (OreExtension.C (OreExtension.C Polynomial.X)) =
            OreExtension.C (OreExtension.C (OreExtension.C Polynomial.X)) *
              OreExtension.C (OreExtension.C OreExtension.X)
          simp only [← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
            Pi.zero_apply, map_zero, add_zero, AlgHom.id_apply]
        · change OreExtension.C OreExtension.X *
              OreExtension.C (OreExtension.C (OreExtension.C Polynomial.X)) =
            OreExtension.C (OreExtension.C (OreExtension.C Polynomial.X)) *
              OreExtension.C OreExtension.X
          rw [← OreExtension.C_mul, ← OreExtension.C_mul, OreExtension.X_mul_C,
            SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero, sv3Scale1_C]
        · change OreExtension.X *
              OreExtension.C (OreExtension.C (OreExtension.C Polynomial.X)) =
            OreExtension.C (OreExtension.C (OreExtension.C Polynomial.X)) * OreExtension.X
          rw [OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
            AlgHom.id_apply])
      (fun i j hij ↦ by
        simp only [Pi.zero_apply, map_zero, add_zero, zero_smul, Finset.sum_const_zero]
        have hij' : (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) := by
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
        rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · change OreExtension.C OreExtension.X * OreExtension.C (OreExtension.C OreExtension.X) =
            (c 0 1 : ℚ) • (OreExtension.C (OreExtension.C OreExtension.X) *
              OreExtension.C OreExtension.X)
          have hc01 : (c 0 1 : ℚ) = 2 := by simp [c, u2]
          have hsm : (2 : ℚ) • (OreExtension.C (OreExtension.C OreExtension.X) *
                OreExtension.C OreExtension.X : SingleVar3Alg) =
              OreExtension.C ((2 : ℚ) • (OreExtension.C OreExtension.X * OreExtension.X)) := by
            simp only [← OreExtension.CAlgHom_eq_C, map_smul, map_mul]
          rw [hc01, hsm, ← OreExtension.C_mul, OreExtension.X_mul_C, SigmaDerivation.coe_zero,
            Pi.zero_apply, map_zero, add_zero, sv3Scale1_X,
            ← OreExtension.CAlgHom_eq_C (σ := AlgHom.id ℚ SingleVar3Step2), map_mul,
            OreExtension.CAlgHom_eq_C, OreExtension.CAlgHom_eq_C, map_smul, ← OreExtension.C_mul,
            smul_mul_assoc]
        · change OreExtension.X * OreExtension.C (OreExtension.C OreExtension.X) =
            (c 0 2 : ℚ) • (OreExtension.C (OreExtension.C OreExtension.X) * OreExtension.X)
          have hc02 : (c 0 2 : ℚ) = 1 := by simp [c]
          rw [hc02, one_smul, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply,
            map_zero, add_zero, AlgHom.id_apply]
        · change OreExtension.X * OreExtension.C OreExtension.X =
            (c 1 2 : ℚ) • (OreExtension.C OreExtension.X * OreExtension.X)
          have hc12 : (c 1 2 : ℚ) = 1 := by simp [c]
          rw [hc12, one_smul, OreExtension.X_mul_C, SigmaDerivation.coe_zero, Pi.zero_apply,
            map_zero, add_zero, AlgHom.id_apply])
  have hval : IsSingleVarTableNValid 3 ∅ 1 0 0 c 0 0 := by
    rw [isSingleVarTableNValid_iff]
    exact ⟨fun _ _ _ _ ↦ rfl, Or.inl ⟨fun _ ↦ ⟨rfl, rfl⟩, Or.inl ⟨fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩⟩
  exact ⟨SingleVar3Alg, inferInstance, inferInstance, ι, x, c, h, hs, hval,
    singleVar3_table2_isDifferentiallySmooth hs hval⟩

end Erratum3_Table1G2

end Papers.arxiv_2409_18947
