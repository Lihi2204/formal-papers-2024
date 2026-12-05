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

public import PaperLib.Algebra.OreExtension.QuasiCommutativePBW
public import PaperLib.Algebra.Algebra.SmithAlgebra.PBW
public import PaperLib.RingTheory.WeylAlgebra.UniversalPBW
public import Papers.arxiv_2409_18947.Defs
public import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis
public import TauCeti.QuantumGroups.QuantumPlane.Basic

/-!
# Examples of Skew PBW Extensions (Section 2.1)

Formalizes Section 2.1 Examples 2.3 (`L176-245`) of Andrés Rubiano and Armando Reyes,
*Smooth geometry of skew PBW extensions over commutative polynomial rings I* (`arXiv:2409.18947v1`):
iterated Ore extensions vs. `WeylAlgebra ℚ (Fin 1)`, Lezama–Reyes (2014) Thm 2.3 and
`UniversalEnvelopingAlgebra`, `IsBellGoodearlPBW`, `Is3DSkewPolyAlgebra` (`SmithAlgebra`),
`IsDiffusionAlgebra` (`TwoSpeciesDiffusion`), and `IsSkewBiQuadraticAlgebra` /
`IsBiQuadraticAlgebra` (`TauCeti.QuantumPlane`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_18947

open DifferentialCalculus PaperLib Polynomial SkewPBW TauCeti

section PBWHelpers

private noncomputable def fin2PairEquiv : (ℕ × ℕ) ≃ (Fin 2 →₀ ℕ) where
  toFun p := Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  invFun α := (α 0, α 1)
  left_inv _ := Prod.ext (by simp [Finsupp.single_eq_of_ne]) (by simp [Finsupp.single_eq_of_ne])
  right_inv _ := Finsupp.ext fun i ↦ by fin_cases i <;> simp [Finsupp.single_eq_of_ne]

private lemma isSkewPBWExtension_of_algebraBasis {k A : Type*} [CommRing k] [Nontrivial k]
    [Ring A] [Algebra k A] {n : ℕ} (x : Fin n → A) (b : Module.Basis (Fin n →₀ ℕ) k A)
    (hb : ∀ α : Fin n →₀ ℕ, b α = SkewPBW.monomial x α)
    (hmul : ∀ i j : Fin n, ∃ d : k, d ≠ 0 ∧ ∃ (r0 : k) (rk : Fin n → k),
      x j * x i - algebraMap k A d * (x i * x j) =
        algebraMap k A r0 + ∑ l : Fin n, algebraMap k A (rk l) * x l) :
    IsSkewPBWExtension (algebraMap k A) n x where
  injective r s hrs := by
    have h0 : r • b 0 = s • b 0 := by
      simpa only [hb 0, SkewPBW.monomial_zero, Algebra.algebraMap_eq_smul_one] using hrs
    simpa only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same] using congrArg (fun u : A ↦ b.repr u 0) h0
  notMem_range i := by
    rintro ⟨r, hr⟩
    have hne : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 := fun h0 ↦ by
      have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h0; simp at hi
    have hEq : r • b 0 = b (Finsupp.single i 1) := by
      rw [hb 0, SkewPBW.monomial_zero, ← Algebra.algebraMap_eq_smul_one, hr, hb,
        SkewPBW.monomial_single_one]
    have hc := congrArg (fun u : A ↦ b.repr u (Finsupp.single i 1)) hEq
    simp only [map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hc
    exact zero_ne_one hc
  basis_unique a := by
    refine ⟨b.repr a, ?_, fun c' hc' ↦ ?_⟩
    · simpa only [Finsupp.linearCombination_apply, hb, Algebra.smul_def] using
        (b.linearCombination_repr a).symm
    · have hlin : Finsupp.linearCombination k b c' = a := by
        simpa only [Finsupp.linearCombination_apply, hb, Algebra.smul_def] using hc'.symm
      simpa only [Module.Basis.repr_linearCombination] using congrArg b.repr hlin
  mul_coeff i r hr := ⟨r, 0, hr, by rw [Algebra.commutes, map_zero, add_zero]⟩
  mul_var := hmul

private lemma list_ofFn_eq_map_finRange {α : Type*} {n : ℕ} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.finRange_succ, List.map_cons, List.map_map]
    exact congrArg (f 0 :: ·) (ih fun i ↦ f i.succ)

end PBWHelpers

section Example23_i

open TauCeti.OreExtension

/-- Any two-step iterated injective Ore extension of endomorphism type over a nontrivial ring `R`
is a skew PBW extension of endomorphism type in `2` generators. -/
theorem oreExtension_twoStep_isSkewPBWExtension {k R : Type*} [CommRing k] [Ring R] [Nontrivial R]
    [Algebra k R] (σ₁ : R →ₐ[k] R) (hσ₁ : Function.Injective σ₁)
    (σ₂ : OreExtension σ₁ 0 →ₐ[k] OreExtension σ₁ 0) (hσ₂ : Function.Injective σ₂)
    (hσ_base : ∀ r : R,
      σ₂ (OreExtension.C r) ∈ Set.range (OreExtension.CAlgHom (σ := σ₁) (δ := 0)))
    (hσ_var : ∃ (d : Rˣ) (s₀ : R),
      σ₂ OreExtension.X = OreExtension.C (d : R) * OreExtension.X + OreExtension.C s₀) :
    ∃ (h : IsSkewPBWExtension
      ((OreExtension.CAlgHom (σ := σ₂) (δ := 0)).comp
        (OreExtension.CAlgHom (σ := σ₁) (δ := 0))).toRingHom
      2 ![OreExtension.C OreExtension.X, OreExtension.X]), h.IsEndomorphismType := by
  let ι₂ := ((OreExtension.CAlgHom (σ := σ₂) (δ := 0)).comp
    (OreExtension.CAlgHom (σ := σ₁) (δ := 0))).toRingHom
  have hstep : IsSkewPBWExtension ι₂ 2
      (Fin.snoc (fun (_ : Fin 1) ↦ (OreExtension.C OreExtension.X : OreExtension σ₂ 0))
        OreExtension.X) :=
    oreExtension_isSkewPBWExtension_step (oreExtension_isSkewPBWExtension σ₁ hσ₁ 0) σ₂ hσ₂ 0
      (fun r ↦ let ⟨r', hr'⟩ := hσ_base r; ⟨r', by simpa [OreExtension.CAlgHom_eq_C] using hr'⟩)
      (fun _ ↦ ⟨0, by simp⟩) (fun i ↦ by
        obtain rfl := Fin.eq_zero i; obtain ⟨d, s₀, hds⟩ := hσ_var
        exact ⟨d, s₀, by simpa [OreExtension.CAlgHom_eq_C] using hds⟩)
      (fun _ ↦ ⟨0, fun _ ↦ 0, by simp⟩)
  have hx : Fin.snoc (fun (_ : Fin 1) ↦ (OreExtension.C OreExtension.X : OreExtension σ₂ 0))
      OreExtension.X = ![OreExtension.C OreExtension.X, OreExtension.X] := by
    ext i; fin_cases i <;> rfl
  rw [hx] at hstep; refine ⟨hstep, hstep.isEndomorphismType_iff.mpr fun i r ↦ ?_⟩
  have hι : ∀ a : R, ι₂ a = OreExtension.C (OreExtension.C a) := fun _ ↦ by
    simp [ι₂, OreExtension.CAlgHom_eq_C]
  fin_cases i
  · have hmul : (OreExtension.C (OreExtension.X : OreExtension σ₁ 0) : OreExtension σ₂ 0) *
        ι₂ r = ι₂ (σ₁ r) * OreExtension.C OreExtension.X + ι₂ 0 := by
      rw [hι, hι, hι, ← OreExtension.C_mul, OreExtension.X_mul_C]; simp [SigmaDerivation.coe_zero]
    simpa [← (hstep.mul_coeff_unique 0 hmul).1, map_zero, add_zero] using hmul
  · obtain ⟨r', hr'⟩ := hσ_base r
    have hcr : σ₂ (OreExtension.C r) = OreExtension.C r' := by
      simpa [OreExtension.CAlgHom_eq_C] using hr'.symm
    have hmul : (OreExtension.X : OreExtension σ₂ 0) * ι₂ r = ι₂ r' * OreExtension.X + ι₂ 0 := by
      rw [hι, hι, hι, OreExtension.X_mul_C, hcr]; simp [SigmaDerivation.coe_zero]
    simpa [← (hstep.mul_coeff_unique 1 hmul).1, map_zero, add_zero] using hmul

private noncomputable def weylFin1Basis :
    Module.Basis (Fin 2 →₀ ℕ) ℚ (WeylAlgebra ℚ (Fin 1)) :=
  (WeylAlgebra.universalPbwBasis ℚ (Fin 1)).reindex
    { toFun := fun p ↦ fin2PairEquiv (p.1 0, p.2 0)
      invFun := fun α ↦ (Finsupp.single 0 (α 0), Finsupp.single 0 (α 1))
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext
        (Finsupp.ext fun i ↦ by obtain rfl := Fin.eq_zero i; simp [fin2PairEquiv])
        (Finsupp.ext fun i ↦ by obtain rfl := Fin.eq_zero i; simp [fin2PairEquiv])
      right_inv := fun α ↦ Finsupp.ext fun i ↦ by fin_cases i <;> simp [fin2PairEquiv] }

/-- The first Weyl algebra over `ℚ` is a skew PBW extension of `ℚ` in `[X₀, D₀]`. -/
theorem weylAlgebra_fin1_isSkewPBWExtension :
    IsSkewPBWExtension (algebraMap ℚ (WeylAlgebra ℚ (Fin 1))) 2
      ![WeylAlgebra.X ℚ 0, WeylAlgebra.D ℚ 0] := by
  refine isSkewPBWExtension_of_algebraBasis _ weylFin1Basis (fun α ↦ ?_) (fun i j ↦ ?_)
  · rw [weylFin1Basis, Module.Basis.reindex_apply, WeylAlgebra.universalPbwBasis_apply]
    change WeylAlgebra.XMonomial ℚ (Finsupp.single 0 (α 0)) *
        WeylAlgebra.DMonomial ℚ (Finsupp.single 0 (α 1)) =
      SkewPBW.monomial ![WeylAlgebra.X ℚ 0, WeylAlgebra.D ℚ 0] α
    rw [WeylAlgebra.XMonomial_single, WeylAlgebra.DMonomial_single, SkewPBW.monomial_def,
      List.ofFn_succ, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_cons,
      List.prod_nil, mul_one]; rfl
  · fin_cases i <;> fin_cases j
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
    · exact ⟨1, one_ne_zero, 1, fun _ ↦ 0, by
        simpa using WeylAlgebra.D_mul_X_sub_X_mul_D_self (R := ℚ) (0 : Fin 1)⟩
    · refine ⟨1, one_ne_zero, -1, fun _ ↦ 0, ?_⟩
      have hsub : WeylAlgebra.X ℚ (0 : Fin 1) * WeylAlgebra.D ℚ (0 : Fin 1) -
          WeylAlgebra.D ℚ (0 : Fin 1) * WeylAlgebra.X ℚ (0 : Fin 1) = -1 := by
        rw [← WeylAlgebra.D_mul_X_sub_X_mul_D_self (R := ℚ) (0 : Fin 1)]; abel
      simpa [map_neg] using hsub
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩

/-- The first Weyl algebra over `ℚ` is a skew PBW extension of endomorphism type over `ℚ`. -/
theorem weylAlgebra_fin1_isEndomorphismType :
    weylAlgebra_fin1_isSkewPBWExtension.IsEndomorphismType :=
  weylAlgebra_fin1_isSkewPBWExtension.isEndomorphismType_iff.mpr fun i r ↦ by
    have hsig := (weylAlgebra_fin1_isSkewPBWExtension.mul_coeff_unique i (by
      rw [Algebra.commutes, map_zero, add_zero] :
        (![WeylAlgebra.X ℚ 0, WeylAlgebra.D ℚ 0] : Fin 2 → WeylAlgebra ℚ (Fin 1)) i *
          algebraMap ℚ _ r = algebraMap ℚ _ r *
          (![WeylAlgebra.X ℚ 0, WeylAlgebra.D ℚ 0] : Fin 2 → WeylAlgebra ℚ (Fin 1)) i +
          algebraMap ℚ _ 0)).1
    rw [← hsig, Algebra.commutes]

private lemma weylFin1_mulVarCoeff : weylAlgebra_fin1_isSkewPBWExtension.mulVarCoeff 0 1 = 1 :=
  (weylAlgebra_fin1_isSkewPBWExtension.eq_mulVarCoeff_of_le (by decide : (0 : Fin 2) ≤ 1)
    (r0 := 1) (rk := fun _ ↦ 0)
    (by simpa using WeylAlgebra.D_mul_X_sub_X_mul_D_self (R := ℚ) (0 : Fin 1))).symm

private lemma finsupp_finset_sum_apply {α β κ : Type*} [AddCommMonoid β] (s : Finset κ)
    (f : κ → α →₀ β) (a : α) : (∑ k ∈ s, f k) a = ∑ k ∈ s, f k a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, Finsupp.add_apply, ih]

/-- In `WeylAlgebra ℚ (Fin 1)` viewed as a skew PBW extension over `ℚ`, `r₀^{(0,1)} = 1`. -/
theorem weylAlgebra_fin1_mulVarR0_eq_one :
    weylAlgebra_fin1_isSkewPBWExtension.mulVarR0 0 1 = 1 := by
  let h := weylAlgebra_fin1_isSkewPBWExtension
  have hrel := h.mul_var_eq 0 1
  rw [weylFin1_mulVarCoeff, map_one, one_mul] at hrel
  change WeylAlgebra.D ℚ 0 * WeylAlgebra.X ℚ 0 - WeylAlgebra.X ℚ 0 * WeylAlgebra.D ℚ 0 = _ at hrel
  rw [WeylAlgebra.D_mul_X_sub_X_mul_D_self (R := ℚ) (0 : Fin 1),
    ← map_one (algebraMap ℚ (WeylAlgebra ℚ (Fin 1)))] at hrel
  have hc := congrArg (fun a ↦ h.coords a 0) hrel
  rw [h.coords_ι, Finsupp.single_eq_same, h.coords_add, h.coords_ι, h.coords_finset_sum,
    Finsupp.add_apply, Finsupp.single_eq_same, finsupp_finset_sum_apply] at hc
  have hsum : ∑ k : Fin 2, h.coords (algebraMap ℚ (WeylAlgebra ℚ (Fin 1))
      (h.mulVarRk 0 1 k) * ![WeylAlgebra.X ℚ 0, WeylAlgebra.D ℚ 0] k) 0 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [← SkewPBW.monomial_single_one ![WeylAlgebra.X ℚ 0, WeylAlgebra.D ℚ 0] k,
        h.coords_ι_mul_monomial, Finsupp.single_eq_of_ne]
      intro h0; have hk := congrArg (fun f : Fin 2 →₀ ℕ ↦ f k) h0; simp at hk
  rw [hsum, add_zero] at hc; exact hc.symm

/-- Hence `WeylAlgebra ℚ (Fin 1)` is an endomorphism-type skew PBW extension over `ℚ` that is not
quasi-commutative. -/
theorem weylAlgebra_fin1_not_isQuasiCommutative :
    ¬ weylAlgebra_fin1_isSkewPBWExtension.IsQuasiCommutative := fun hq ↦ by
  have hqc := hq.mul_var_eq 0 1
  rw [weylFin1_mulVarCoeff, map_one, one_mul] at hqc
  change WeylAlgebra.D ℚ (0 : Fin 1) * WeylAlgebra.X ℚ (0 : Fin 1) =
    WeylAlgebra.X ℚ (0 : Fin 1) * WeylAlgebra.D ℚ (0 : Fin 1) at hqc
  exact one_ne_zero (WeylAlgebra.D_mul_X_sub_X_mul_D_self (R := ℚ) (0 : Fin 1) ▸
    sub_eq_zero.mpr hqc)

end Example23_i

section Example23_ii

namespace TauCeti.OreExtension
export PaperLib.OreExtension (IsIteratedInjOreExtension)
end TauCeti.OreExtension

universe u

/-- Lezama–Reyes (2014, Theorem 2.3): every quasi-commutative skew PBW extension over a
Dedekind-finite base ring `R` is isomorphic to an iterated injective Ore extension of
endomorphism type. -/
theorem quasiCommutative_isIteratedInjOreExtension {k : Type*} {R A : Type u} [CommSemiring k]
    [Ring R] [Algebra k R] [IsDedekindFiniteMonoid R] [Ring A] [Algebra k A] {ι : R →ₐ[k] A}
    {n : ℕ} {x : Fin n → A} {h : IsSkewPBWExtension ι.toRingHom n x}
    (hq : h.IsQuasiCommutative) : TauCeti.OreExtension.IsIteratedInjOreExtension k R n A :=
  hq.isIteratedInjOreExtension

private lemma uea_comm_eq_sum_basis {k L : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]
    {n : ℕ} (b : Module.Basis (Fin n) k L) (i j : Fin n) :
    UniversalEnvelopingAlgebra.ι k (b j) * UniversalEnvelopingAlgebra.ι k (b i) -
      UniversalEnvelopingAlgebra.ι k (b i) * UniversalEnvelopingAlgebra.ι k (b j) =
      ∑ l : Fin n,
        algebraMap k _ (b.repr ⁅b j, b i⁆ l) * UniversalEnvelopingAlgebra.ι k (b l) := by
  have hlie := TauCeti.UniversalEnvelopingAlgebra.mul_sub_mul_eq_map_ι_lie
    (RingHom.id (UniversalEnvelopingAlgebra k L)) (b j) (b i)
  have hrep : ⁅b j, b i⁆ = ∑ l : Fin n, b.repr ⁅b j, b i⁆ l • b l := (b.sum_repr ⁅b j, b i⁆).symm
  simp only [RingHom.id_apply] at hlie; rw [hlie]; conv_lhs => rw [hrep, map_sum]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [map_smul (UniversalEnvelopingAlgebra.ι k), Algebra.smul_def]

/-- The universal enveloping algebra of any Lie algebra with a finite ordered `k`-basis is a skew
PBW extension over `k`. -/
theorem universalEnvelopingAlgebra_isSkewPBWExtension {k L : Type*} [CommRing k] [Nontrivial k]
    [LieRing L] [LieAlgebra k L] {n : ℕ} (b : Module.Basis (Fin n) k L) :
    IsSkewPBWExtension (algebraMap k (UniversalEnvelopingAlgebra k L)) n
      (fun i ↦ UniversalEnvelopingAlgebra.ι k (b i)) :=
  isSkewPBWExtension_of_algebraBasis _ b.pbwBasis
    (fun α ↦ by
      have heq : Finsupp.equivFunOnFinite.symm (α : Fin n → ℕ) = α := by ext i; rfl
      rw [← heq, b.pbwBasis_eq_prod_pow_fin α, SkewPBW.monomial_def, list_ofFn_eq_map_finRange]
      rfl)
    fun i j ↦ ⟨1, one_ne_zero, 0, fun l ↦ b.repr ⁅b j, b i⁆ l, by
      simpa [map_one, one_mul, map_zero, zero_add] using uea_comm_eq_sum_basis b i j⟩

/-- The universal enveloping algebra skew PBW extension is of derivation type over `k`. -/
theorem universalEnvelopingAlgebra_isDerivationType {k L : Type*} [CommRing k] [Nontrivial k]
    [LieRing L] [LieAlgebra k L] {n : ℕ} (b : Module.Basis (Fin n) k L) :
    (universalEnvelopingAlgebra_isSkewPBWExtension b).IsDerivationType :=
  (universalEnvelopingAlgebra_isSkewPBWExtension b).isDerivationType_iff.mpr fun i r ↦ by
    have hsig := ((universalEnvelopingAlgebra_isSkewPBWExtension b).mul_coeff_unique i
      (by rw [Algebra.commutes, map_zero, add_zero] :
        UniversalEnvelopingAlgebra.ι k (b i) * algebraMap k _ r =
          algebraMap k _ r * UniversalEnvelopingAlgebra.ι k (b i) + algebraMap k _ 0)).2
    rw [← hsig, map_zero, add_zero, Algebra.commutes]

end Example23_ii

section Example23_iii

/-- A Bell–Goodearl PBW extension of `R` in `n` generators `x` satisfies `x_i r = r x_i + δ_i(r)`
and `x_j x_i - x_i x_j = r₀ + ∑ r_k x_k` (`σ_i = id`, `d_{i,j} = 1`), with PBW basis
`monomial x α`. -/
structure IsBellGoodearlPBW {R A : Type*} [Ring R] [Ring A] (ι : R →+* A)
    (n : ℕ) (x : Fin n → A) : Prop where
  /-- Injectivity of the coefficient embedding `ι : R →+* A`. -/
  injective : Function.Injective ι
  /-- Each PBW generator lies outside the coefficient ring `ι(R)`. -/
  notMem_range : ∀ i : Fin n, x i ∉ Set.range ι
  /-- Unique left `R`-linear expansion in ordered monomials `monomial x α`. -/
  basis_unique : ∀ a : A, ∃! c : (Fin n →₀ ℕ) →₀ R, a = c.sum fun α r ↦ ι r * monomial x α
  /-- Derivation-type scalar commutation `x_i r = r x_i + δ_i(r)`. -/
  mul_coeff_id : ∀ (i : Fin n) (r : R), ∃ b : R, x i * ι r = ι r * x i + ι b
  /-- Unitary variable commutation `x_j x_i - x_i x_j = r₀ + ∑ r_k x_k`. -/
  mul_var_one : ∀ i j : Fin n, ∃ (r0 : R) (rk : Fin n → R),
    x j * x i - x i * x j = ι r0 + ∑ k : Fin n, ι (rk k) * x k

/-- Unfolding equivalence for `IsBellGoodearlPBW`. -/
theorem isBellGoodearlPBW_iff {R A : Type*} [Ring R] [Ring A] (ι : R →+* A)
    (n : ℕ) (x : Fin n → A) :
    IsBellGoodearlPBW ι n x ↔
      Function.Injective ι ∧ (∀ i : Fin n, x i ∉ Set.range ι) ∧
      (∀ a : A, ∃! c : (Fin n →₀ ℕ) →₀ R, a = c.sum fun α r ↦ ι r * monomial x α) ∧
      (∀ (i : Fin n) (r : R), ∃ b : R, x i * ι r = ι r * x i + ι b) ∧
      (∀ i j : Fin n, ∃ (r0 : R) (rk : Fin n → R),
        x j * x i - x i * x j = ι r0 + ∑ k : Fin n, ι (rk k) * x k) :=
  ⟨fun h ↦ ⟨h.injective, h.notMem_range, h.basis_unique, h.mul_coeff_id, h.mul_var_one⟩,
   fun ⟨hi, hn, hb, hm, hv⟩ ↦ ⟨hi, hn, hb, hm, hv⟩⟩

section
variable {R A : Type*} [Ring R] [Ring A] {ι : R →+* A} {n : ℕ} {x : Fin n → A}

/-- Every Bell–Goodearl PBW extension is a skew PBW extension. -/
theorem IsBellGoodearlPBW.toIsSkewPBWExtension (h : IsBellGoodearlPBW ι n x) :
    IsSkewPBWExtension ι n x where
  injective := h.injective; notMem_range := h.notMem_range; basis_unique := h.basis_unique
  mul_coeff i r hr := let ⟨b, hb⟩ := h.mul_coeff_id i r; ⟨r, b, hr, hb⟩
  mul_var i j := by
    have h10 : (1 : R) ≠ 0 := fun h0 ↦ h.notMem_range i ⟨0, by
      have ha : (1 : A) = 0 := by rw [← map_one ι, h0, map_zero]
      rw [← one_mul (x i), ha, zero_mul, map_zero]⟩
    obtain ⟨r0, rk, hr⟩ := h.mul_var_one i j
    exact ⟨1, h10, r0, rk, by simpa only [map_one, one_mul] using hr⟩

/-- A Bell–Goodearl PBW extension is of derivation type. -/
theorem IsBellGoodearlPBW.isDerivationType (h : IsBellGoodearlPBW ι n x) :
    h.toIsSkewPBWExtension.IsDerivationType :=
  h.toIsSkewPBWExtension.isDerivationType_iff.mpr fun i r ↦ by
    obtain ⟨b, hb⟩ := h.mul_coeff_id i r; rwa [← (h.toIsSkewPBWExtension.mul_coeff_unique i hb).2]

/-- In every Bell–Goodearl PBW extension over an arbitrary ring `R`, `d_{i,j} = 1`. -/
theorem IsBellGoodearlPBW.mulVarCoeff_eq_one (h : IsBellGoodearlPBW ι n x) (i j : Fin n) :
    h.toIsSkewPBWExtension.mulVarCoeff i j = 1 := by
  have hle : ∀ a b : Fin n, a ≤ b → h.toIsSkewPBWExtension.mulVarCoeff a b = 1 := fun a b hab ↦ by
    obtain ⟨r0, rk, hr⟩ := h.mul_var_one a b
    exact (h.toIsSkewPBWExtension.eq_mulVarCoeff_of_le hab (d := 1)
      (by simpa only [map_one, one_mul] using hr)).symm
  rcases le_or_gt i j with hij | hji
  · exact hle i j hij
  · have hmul := h.toIsSkewPBWExtension.mulVarCoeff_mul_eq_one_of_lt hji
    rwa [hle j i hji.le, mul_one] at hmul

end

/-- The universal enveloping algebra of any Lie algebra with a finite ordered `k`-basis is a
Bell–Goodearl PBW extension of `k`. -/
theorem universalEnvelopingAlgebra_isBellGoodearlPBW {k L : Type*} [CommRing k] [Nontrivial k]
    [LieRing L] [LieAlgebra k L] {n : ℕ} (b : Module.Basis (Fin n) k L) :
    IsBellGoodearlPBW (algebraMap k (UniversalEnvelopingAlgebra k L)) n
      (fun i ↦ UniversalEnvelopingAlgebra.ι k (b i)) := by
  let hs := universalEnvelopingAlgebra_isSkewPBWExtension b
  refine ⟨hs.injective, hs.notMem_range, hs.basis_unique, fun i r ↦ ⟨0, by
    rw [Algebra.commutes, map_zero, add_zero]⟩, fun i j ↦ ⟨0, fun l ↦ b.repr ⁅b j, b i⁆ l, ?_⟩⟩
  rw [map_zero, zero_add]; exact uea_comm_eq_sum_basis b i j

end Example23_iii

section Example23_iv

/-- A 3-dimensional skew polynomial `k`-algebra (Bell–Smith 1990) generated by `x, y, z` with
`yz - α zy = λ`, `zx - β xz = μ`, `xy - γ yx = ν` (`α, β, γ ∈ kˣ`, `λ, μ, ν ∈ span {1, x, y, z}`)
and ordered PBW `k`-basis `{x^i y^j z^l}`. -/
structure Is3DSkewPolyAlgebra (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A]
    (x y z : A) : Prop where
  /-- Existence of skew-commutation units `α, β, γ` and linear-affine remainders `λ, μ, ν`. -/
  exists_relations : ∃ (α β γ : kˣ) (lam mu nu : A),
    lam ∈ Submodule.span k ({1, x, y, z} : Set A) ∧
    mu ∈ Submodule.span k ({1, x, y, z} : Set A) ∧
    nu ∈ Submodule.span k ({1, x, y, z} : Set A) ∧
    y * z - (α : k) • (z * y) = lam ∧ z * x - (β : k) • (x * z) = mu ∧
    x * y - (γ : k) • (y * x) = nu
  /-- Linear independence of the ordered monomials `{x^i y^j z^l}`. -/
  linearIndependent : LinearIndependent k (fun p : ℕ × ℕ × ℕ ↦ x ^ p.1 * y ^ p.2.1 * z ^ p.2.2)
  /-- The ordered monomials `{x^i y^j z^l}` span `A` over `k`. -/
  span_eq : Submodule.span k (Set.range fun p : ℕ × ℕ × ℕ ↦ x ^ p.1 * y ^ p.2.1 * z ^ p.2.2) = ⊤

/-- Unfolding equivalence for `Is3DSkewPolyAlgebra`. -/
theorem is3DSkewPolyAlgebra_iff (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k A]
    (x y z : A) :
    Is3DSkewPolyAlgebra k x y z ↔
      (∃ (α β γ : kˣ) (lam mu nu : A),
        lam ∈ Submodule.span k ({1, x, y, z} : Set A) ∧
        mu ∈ Submodule.span k ({1, x, y, z} : Set A) ∧
        nu ∈ Submodule.span k ({1, x, y, z} : Set A) ∧
        y * z - (α : k) • (z * y) = lam ∧ z * x - (β : k) • (x * z) = mu ∧
        x * y - (γ : k) • (y * x) = nu) ∧
      LinearIndependent k (fun p : ℕ × ℕ × ℕ ↦ x ^ p.1 * y ^ p.2.1 * z ^ p.2.2) ∧
      Submodule.span k (Set.range fun p : ℕ × ℕ × ℕ ↦ x ^ p.1 * y ^ p.2.1 * z ^ p.2.2) = ⊤ :=
  ⟨fun h ↦ ⟨h.exists_relations, h.linearIndependent, h.span_eq⟩, fun ⟨hr, hl, hs⟩ ↦ ⟨hr, hl, hs⟩⟩

section
variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

private lemma exists_coeff_of_mem_span_four {x y z w : A}
    (hw : w ∈ Submodule.span k ({1, x, y, z} : Set A)) :
    ∃ (r0 : k) (rk : Fin 3 → k),
      w = algebraMap k A r0 + ∑ l : Fin 3, algebraMap k A (rk l) * ![x, y, z] l := by
  induction hw using Submodule.span_induction with
  | mem _ hu =>
    rcases hu with rfl | rfl | rfl | rfl
    · exact ⟨1, fun _ ↦ 0, by simp⟩
    · exact ⟨0, ![1, 0, 0], by simp [Fin.sum_univ_three]⟩
    · exact ⟨0, ![0, 1, 0], by simp [Fin.sum_univ_three]⟩
    · exact ⟨0, ![0, 0, 1], by simp [Fin.sum_univ_three]⟩
  | zero => exact ⟨0, fun _ ↦ 0, by simp⟩
  | add _ _ _ _ ihu ihv =>
    obtain ⟨r0₁, rk₁, hu⟩ := ihu; obtain ⟨r0₂, rk₂, hv⟩ := ihv
    exact ⟨r0₁ + r0₂, fun l ↦ rk₁ l + rk₂ l, by
      rw [hu, hv]; simp only [map_add, add_mul, Finset.sum_add_distrib]; abel⟩
  | smul c _ _ ihu =>
    obtain ⟨r0, rk, hu⟩ := ihu; refine ⟨c * r0, fun l ↦ c * rk l, ?_⟩
    rw [hu, smul_add, Finset.smul_sum, Algebra.smul_def, ← map_mul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun l _ ↦ by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul])

private lemma skew3d_swap {x y z u v r : A} {c : kˣ} (hrel : u * v - (c : k) • (v * u) = r)
    (hr : r ∈ Submodule.span k ({1, x, y, z} : Set A)) :
    ∃ d : k, d ≠ 0 ∧ ∃ (r0 : k) (rk : Fin 3 → k),
      v * u - algebraMap k A d * (u * v) =
        algebraMap k A r0 + ∑ l : Fin 3, algebraMap k A (rk l) * ![x, y, z] l := by
  obtain ⟨r0, rk, hrk⟩ := exists_coeff_of_mem_span_four
    ((Submodule.span k {1, x, y, z}).smul_mem (-(c⁻¹ : kˣ) : k) hr)
  refine ⟨((c⁻¹ : kˣ) : k), c⁻¹.ne_zero, r0, rk, ?_⟩
  calc v * u - algebraMap k A ((c⁻¹ : kˣ) : k) * (u * v)
      = -(((c⁻¹ : kˣ) : k) • (u * v - (c : k) • (v * u))) := by
          rw [← Algebra.smul_def, smul_sub, smul_smul, Units.inv_mul, one_smul]; abel
    _ = (-((c⁻¹ : kˣ) : k)) • r := by rw [hrel, neg_smul]
    _ = _ := hrk

/-- Every 3-dimensional skew polynomial `k`-algebra is a skew PBW extension over `k` in
`![x, y, z]`. -/
theorem Is3DSkewPolyAlgebra.toIsSkewPBWExtension {x y z : A} (h : Is3DSkewPolyAlgebra k x y z) :
    IsSkewPBWExtension (algebraMap k A) 3 ![x, y, z] := by
  let e : (Fin 3 →₀ ℕ) ≃ (ℕ × ℕ × ℕ) :=
    { toFun := fun α ↦ (α 0, α 1, α 2)
      invFun := fun p ↦ Finsupp.single 0 p.1 + Finsupp.single 1 p.2.1 + Finsupp.single 2 p.2.2
      left_inv := fun α ↦ Finsupp.ext fun i ↦ by fin_cases i <;> simp [Finsupp.single_eq_of_ne]
      right_inv := fun ⟨_, _, _⟩ ↦ by simp [Finsupp.single_eq_of_ne] }
  have hmon : ∀ α : Fin 3 →₀ ℕ,
      SkewPBW.monomial ![x, y, z] α = x ^ α 0 * y ^ α 1 * z ^ α 2 := fun α ↦ by
    rw [SkewPBW.monomial_def, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_cons, List.prod_cons, List.prod_nil, mul_one, ← mul_assoc]; rfl
  have hli : LinearIndependent k (fun α : Fin 3 →₀ ℕ ↦ SkewPBW.monomial ![x, y, z] α) := by
    convert h.linearIndependent.comp e e.injective using 1; ext α; exact hmon α
  have hspan :
      Submodule.span k (Set.range fun α : Fin 3 →₀ ℕ ↦ SkewPBW.monomial ![x, y, z] α) = ⊤ := by
    have hr : (Set.range fun α : Fin 3 →₀ ℕ ↦ SkewPBW.monomial ![x, y, z] α) =
        Set.range (fun p : ℕ × ℕ × ℕ ↦ x ^ p.1 * y ^ p.2.1 * z ^ p.2.2) := by
      ext w; refine ⟨fun ⟨α, hα⟩ ↦ ⟨e α, hα ▸ (hmon α).symm⟩, fun ⟨p, hp⟩ ↦ ⟨e.symm p, ?_⟩⟩
      dsimp only; rw [hmon]; simpa [e, Finsupp.single_eq_of_ne] using hp
    rw [hr, h.span_eq]
  obtain ⟨α, β, γ, lam, mu, nu, hlam, hmu, hnu, hyz, hzx, hxy⟩ := h.exists_relations
  refine isSkewPBWExtension_of_algebraBasis ![x, y, z] (Module.Basis.mk hli hspan.ge)
    (fun δ ↦ Module.Basis.mk_apply hli hspan.ge δ) fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
  · exact skew3d_swap hxy hnu
  · obtain ⟨r0, rk, hrk⟩ := exists_coeff_of_mem_span_four hmu
    exact ⟨(β : k), β.ne_zero, r0, rk, by simpa [Algebra.smul_def] using hzx.trans hrk⟩
  · obtain ⟨r0, rk, hrk⟩ := exists_coeff_of_mem_span_four hnu
    exact ⟨(γ : k), γ.ne_zero, r0, rk, by simpa [Algebra.smul_def] using hxy.trans hrk⟩
  · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
  · exact skew3d_swap hyz hlam
  · exact skew3d_swap hzx hmu
  · obtain ⟨r0, rk, hrk⟩ := exists_coeff_of_mem_span_four hlam
    exact ⟨(α : k), α.ne_zero, r0, rk, by simpa [Algebra.smul_def] using hyz.trans hrk⟩
  · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩

end

/-- Over any field `k`, `SmithAlgebra k (C a * X + C b)` is a 3-dimensional skew polynomial
algebra with generators `(y, x, h)`. -/
theorem smithAlgebra_linear_is3DSkewPolyAlgebra {k : Type*} [Field k] (a b : k) :
    Is3DSkewPolyAlgebra k
      (Algebra.SmithAlgebra.y k (C a * X + C b))
      (Algebra.SmithAlgebra.x k (C a * X + C b))
      (Algebra.SmithAlgebra.h k (C a * X + C b)) := by
  let g := C a * X + C b
  let yS := Algebra.SmithAlgebra.y k g
  let xS := Algebra.SmithAlgebra.x k g
  let hS := Algebra.SmithAlgebra.h k g
  let S := Submodule.span k ({1, yS, xS, hS} : Set (Algebra.SmithAlgebra k g))
  have hfn : (fun p : ℕ × ℕ × ℕ ↦ yS ^ p.1 * xS ^ p.2.1 * hS ^ p.2.2) =
      ⇑(Algebra.SmithAlgebra.pbwBasis k g) :=
    funext fun p ↦ (Algebra.SmithAlgebra.pbwBasis_apply k g p).symm
  have hli := (Algebra.SmithAlgebra.pbwBasis k g).linearIndependent
  have hsp := (Algebra.SmithAlgebra.pbwBasis k g).span_eq
  rw [← hfn] at hli hsp
  refine ⟨⟨1, 1, 1, xS, yS, a • hS + b • 1,
    Submodule.subset_span (Or.inr (Or.inr (Or.inl rfl))),
    Submodule.subset_span (Or.inr (Or.inl rfl)),
    S.add_mem (S.smul_mem a (Submodule.subset_span (Or.inr (Or.inr (Or.inr rfl)))))
      (S.smul_mem b (Submodule.subset_span (Or.inl rfl))), ?_, ?_, ?_⟩, hli, hsp⟩
  · rw [Units.val_one, one_smul]
    calc xS * hS - hS * xS = -(hS * xS - xS * hS) := by abel
      _ = xS := by rw [Algebra.SmithAlgebra.h_mul_x_sub_x_mul_h, neg_neg]
  · rw [Units.val_one, one_smul]; exact Algebra.SmithAlgebra.h_mul_y_sub_y_mul_h k g
  · rw [Units.val_one, one_smul, Algebra.SmithAlgebra.y_mul_x_sub_x_mul_y]
    simp only [g, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.smul_def, mul_one]; rfl

/-- Hence `SmithAlgebra k (C a * X + C b)` is a skew PBW extension over `k` in `![y, x, h]`. -/
theorem smithAlgebra_linear_isSkewPBWExtension {k : Type*} [Field k] (a b : k) :
    IsSkewPBWExtension (algebraMap k (Algebra.SmithAlgebra k (C a * X + C b))) 3
      ![Algebra.SmithAlgebra.y k (C a * X + C b),
        Algebra.SmithAlgebra.x k (C a * X + C b),
        Algebra.SmithAlgebra.h k (C a * X + C b)] :=
  (smithAlgebra_linear_is3DSkewPolyAlgebra a b).toIsSkewPBWExtension

end Example23_iv

section Example23_v

section
variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- A diffusion algebra over `ℂ` (Isaev–Pyatov–Rittenberg 2001, Pyatov–Twarock 2002) generated by
`D : Fin n → A` with `g_{α,β} D_α D_β - g_{β,α} D_β D_α = x_β D_α - x_α D_β` (`α < β`,
`g_{α,β} ∈ ℝ \ {0}`) and descending PBW basis `D_{n-1}^{k_0} ⋯ D_0^{k_{n-1}}`. -/
structure IsDiffusionAlgebra (n : ℕ) (D : Fin n → A) (g : Fin n → Fin n → ℝ)
    (x : Fin n → ℂ) : Prop where
  /-- The forward hopping rates `g_{α,β}` (`α < β`) are nonzero real numbers. -/
  g_ne_zero : ∀ ⦃α β : Fin n⦄, α < β → g α β ≠ 0
  /-- Quadratic diffusion relations `g_{α,β} D_α D_β - g_{β,α} D_β D_α = x_β D_α - x_α D_β`. -/
  mul_rel : ∀ ⦃α β : Fin n⦄, α < β →
    (g α β : ℂ) • (D α * D β) - (g β α : ℂ) • (D β * D α) = x β • D α - x α • D β
  /-- Linear independence of the descending PBW monomials `D_{n-1}^{k_0} ⋯ D_0^{k_{n-1}}`. -/
  linearIndependent : LinearIndependent ℂ
    (fun k : Fin n →₀ ℕ ↦ SkewPBW.monomial (fun i : Fin n ↦ D i.rev) k)
  /-- The descending PBW monomials span `A` over `ℂ`. -/
  span_eq : Submodule.span ℂ
    (Set.range fun k : Fin n →₀ ℕ ↦ SkewPBW.monomial (fun i : Fin n ↦ D i.rev) k) = ⊤

/-- Unfolding equivalence for `IsDiffusionAlgebra`. -/
theorem isDiffusionAlgebra_iff (n : ℕ) (D : Fin n → A) (g : Fin n → Fin n → ℝ)
    (x : Fin n → ℂ) :
    IsDiffusionAlgebra n D g x ↔
      (∀ ⦃α β : Fin n⦄, α < β → g α β ≠ 0) ∧
      (∀ ⦃α β : Fin n⦄, α < β →
        (g α β : ℂ) • (D α * D β) - (g β α : ℂ) • (D β * D α) = x β • D α - x α • D β) ∧
      LinearIndependent ℂ
        (fun k : Fin n →₀ ℕ ↦ SkewPBW.monomial (fun i : Fin n ↦ D i.rev) k) ∧
      Submodule.span ℂ
        (Set.range fun k : Fin n →₀ ℕ ↦ SkewPBW.monomial (fun i : Fin n ↦ D i.rev) k) = ⊤ :=
  ⟨fun h ↦ ⟨h.g_ne_zero, h.mul_rel, h.linearIndependent, h.span_eq⟩,
   fun ⟨hg, hm, hl, hs⟩ ↦ ⟨hg, hm, hl, hs⟩⟩

private lemma diffusion_pair_reduce {n : ℕ} (y : Fin n → A) {i j : Fin n} (hij : i ≠ j)
    {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) {c d : ℂ}
    (hrel : (a : ℂ) • (y j * y i) - (b : ℂ) • (y i * y j) = c • y j - d • y i) :
    ∃ q : ℂ, q ≠ 0 ∧ ∃ (r0 : ℂ) (rk : Fin n → ℂ),
      y j * y i - algebraMap ℂ A q * (y i * y j) =
        algebraMap ℂ A r0 + ∑ l : Fin n, algebraMap ℂ A (rk l) * y l := by
  let s : ℂ := (a : ℂ)⁻¹
  have hsa : s * (a : ℂ) = 1 := inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha)
  let rk : Fin n → ℂ := fun l ↦ if l = j then s * c else if l = i then -(s * d) else 0
  have hsum : ∑ l : Fin n, algebraMap ℂ A (rk l) * y l = (s * c) • y j - (s * d) • y i := by
    have hite : ∀ l : Fin n, algebraMap ℂ A (rk l) * y l =
        (if l = j then (s * c) • y j else 0) + (if l = i then -((s * d) • y i) else 0) :=
      fun l ↦ by
        by_cases hlj : l = j
        · subst hlj; simp [rk, hij.symm, Algebra.smul_def]
        · by_cases hli : l = i <;> [subst hli; skip] <;> simp [rk, *, Algebra.smul_def]
    simp only [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      ← sub_eq_add_neg]
  refine ⟨((b / a : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (div_ne_zero hb ha), 0, rk, ?_⟩
  rw [map_zero, zero_add, hsum, Complex.ofReal_div, div_eq_inv_mul, ← Algebra.smul_def]
  calc y j * y i - (s * (b : ℂ)) • (y i * y j)
      = s • ((a : ℂ) • (y j * y i) - (b : ℂ) • (y i * y j)) := by
          rw [smul_sub, smul_smul, hsa, one_smul, smul_smul]
    _ = (s * c) • y j - (s * d) • y i := by rw [hrel, smul_sub, smul_smul, smul_smul]

/-- Every diffusion algebra with nonzero reverse hopping rates `g_{β,α} ≠ 0` (`α < β`) is a skew
PBW extension over `ℂ` in reverse-ordered generators `i ↦ D i.rev`. -/
theorem IsDiffusionAlgebra.toIsSkewPBWExtension {n : ℕ} {D : Fin n → A}
    {g : Fin n → Fin n → ℝ} {x : Fin n → ℂ} (h : IsDiffusionAlgebra n D g x)
    (hg_opp : ∀ ⦃α β : Fin n⦄, α < β → g β α ≠ 0) :
    IsSkewPBWExtension (algebraMap ℂ A) n (fun i : Fin n ↦ D i.rev) := by
  refine isSkewPBWExtension_of_algebraBasis (fun i : Fin n ↦ D i.rev)
    (Module.Basis.mk h.linearIndependent h.span_eq.ge)
    (fun k ↦ Module.Basis.mk_apply h.linearIndependent h.span_eq.ge k) fun i j ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hαβ : j.rev < i.rev := by simp only [Fin.lt_def, Fin.val_rev] at hij ⊢; omega
    exact diffusion_pair_reduce (fun m ↦ D m.rev) hij.ne (h.g_ne_zero hαβ) (hg_opp hαβ)
      (h.mul_rel hαβ)
  · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
  · have hαβ : i.rev < j.rev := by simp only [Fin.lt_def, Fin.val_rev] at hji ⊢; omega
    have hneg : (g j.rev i.rev : ℂ) • (D j.rev * D i.rev) -
        (g i.rev j.rev : ℂ) • (D i.rev * D j.rev) = x i.rev • D j.rev - x j.rev • D i.rev := by
      have hm := congrArg (-·) (h.mul_rel hαβ); rw [neg_sub, neg_sub] at hm; exact hm
    exact diffusion_pair_reduce (fun m ↦ D m.rev) hji.ne' (hg_opp hαβ) (h.g_ne_zero hαβ) hneg

end

/-- Concrete 2-species diffusion algebra over `ℂ` with positive hopping rates `g₀₁ = 1`, `g₁₀ = 2`
and spectral parameters `x₀ = 1`, `x₁ = I`, realized as an Ore extension over `ℂ[D₁]`. -/
noncomputable abbrev TwoSpeciesDiffusion : Type :=
  TauCeti.OreExtension (polyAffineEndo (2 : ℂ) Complex.I)
    (polyDividedDiff (2 : ℂ) Complex.I (-Polynomial.X))

/-- The generators `D₀ = X` and `D₁ = C Polynomial.X` of `TwoSpeciesDiffusion`. -/
noncomputable def twoSpeciesDiffusionGen : Fin 2 → TwoSpeciesDiffusion :=
  ![TauCeti.OreExtension.X, TauCeti.OreExtension.C Polynomial.X]
theorem twoSpeciesDiffusionGen_def :
    twoSpeciesDiffusionGen = ![TauCeti.OreExtension.X, TauCeti.OreExtension.C Polynomial.X] :=
  by rfl
@[simp] theorem twoSpeciesDiffusionGen_zero :
    twoSpeciesDiffusionGen 0 = TauCeti.OreExtension.X := by rfl
@[simp] theorem twoSpeciesDiffusionGen_one :
    twoSpeciesDiffusionGen 1 = TauCeti.OreExtension.C Polynomial.X := by rfl

/-- Hopping rate matrix `g₀₁ = 1`, `g₁₀ = 2` for `TwoSpeciesDiffusion`. -/
def twoSpeciesRates : Fin 2 → Fin 2 → ℝ := ![![0, 1], ![2, 0]]
theorem twoSpeciesRates_def : twoSpeciesRates = ![![0, 1], ![2, 0]] := by rfl
@[simp] theorem twoSpeciesRates_zero_one : twoSpeciesRates 0 1 = 1 := by rfl
@[simp] theorem twoSpeciesRates_one_zero : twoSpeciesRates 1 0 = 2 := by rfl

/-- Spectral weight parameters `x₀ = 1`, `x₁ = I` for `TwoSpeciesDiffusion`. -/
noncomputable def twoSpeciesWeights : Fin 2 → ℂ := ![1, Complex.I]
theorem twoSpeciesWeights_def : twoSpeciesWeights = ![1, Complex.I] := by rfl
@[simp] theorem twoSpeciesWeights_zero : twoSpeciesWeights 0 = 1 := by rfl
@[simp] theorem twoSpeciesWeights_one : twoSpeciesWeights 1 = Complex.I := by rfl

/-- `TwoSpeciesDiffusion` is a genuine 2-generator diffusion algebra with positive hopping rates. -/
theorem twoSpeciesDiffusion_isDiffusionAlgebra :
    IsDiffusionAlgebra 2 twoSpeciesDiffusionGen twoSpeciesRates twoSpeciesWeights := by
  let b : Module.Basis (Fin 2 →₀ ℕ) ℂ TwoSpeciesDiffusion :=
    ((Polynomial.basisMonomials ℂ).smulTower (TauCeti.OreExtension.monomialBasis
      (σ := polyAffineEndo (2 : ℂ) Complex.I)
      (δ := polyDividedDiff (2 : ℂ) Complex.I (-Polynomial.X)))).reindex fin2PairEquiv
  have hb : ∀ k : Fin 2 →₀ ℕ,
      b k = SkewPBW.monomial (fun i : Fin 2 ↦ twoSpeciesDiffusionGen i.rev) k := fun k ↦ by
    have hr : b k = (Polynomial.basisMonomials ℂ (k 0)) • (TauCeti.OreExtension.monomialBasis
        (σ := polyAffineEndo (2 : ℂ) Complex.I)
        (δ := polyDividedDiff (2 : ℂ) Complex.I (-Polynomial.X)) (k 1)) := by
      simp [b, fin2PairEquiv, Module.Basis.smulTower_apply]
    rw [hr, Polynomial.coe_basisMonomials]; dsimp only
    rw [Polynomial.monomial_one_right_eq_X_pow, TauCeti.OreExtension.monomialBasis_apply,
      TauCeti.OreExtension.smul_eq_C_mul, ← TauCeti.OreExtension.C_mul_X_pow_eq_monomial,
      TauCeti.OreExtension.C_one, one_mul, ← TauCeti.OreExtension.CAlgHom_eq_C, map_pow,
      TauCeti.OreExtension.CAlgHom_eq_C, SkewPBW.monomial_def, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]; rfl
  have hli : LinearIndependent ℂ (fun k ↦ SkewPBW.monomial
      (fun i : Fin 2 ↦ twoSpeciesDiffusionGen i.rev) k) := by
    rw [show (fun k ↦ SkewPBW.monomial (fun i : Fin 2 ↦ twoSpeciesDiffusionGen i.rev) k) =
      ⇑b from funext fun k ↦ (hb k).symm]
    exact b.linearIndependent
  refine ⟨fun α β hαβ ↦ by fin_cases α <;> fin_cases β <;> simp_all, fun α β hαβ ↦ ?_, hli, ?_⟩
  · fin_cases α <;> fin_cases β <;> try contradiction
    have hCc : ∀ r : ℂ, TauCeti.OreExtension.C (σ := polyAffineEndo (2 : ℂ) Complex.I)
        (δ := polyDividedDiff (2 : ℂ) Complex.I (-Polynomial.X)) (Polynomial.C r) =
        algebraMap ℂ TwoSpeciesDiffusion r := fun r ↦ by
      rw [← TauCeti.OreExtension.CAlgHom_eq_C, ← Polynomial.algebraMap_eq (R := ℂ),
        AlgHom.commutes]
    have hrel : (TauCeti.OreExtension.X : TwoSpeciesDiffusion) * TauCeti.OreExtension.C X =
        (2 : ℂ) • (TauCeti.OreExtension.C X * TauCeti.OreExtension.X) +
          Complex.I • TauCeti.OreExtension.X - TauCeti.OreExtension.C X := by
      rw [TauCeti.OreExtension.X_mul_C, polyAffineEndo_X, polyDividedDiff_X,
        ← TauCeti.OreExtension.CAlgHom_eq_C, ← TauCeti.OreExtension.CAlgHom_eq_C,
        map_add, map_mul, map_neg, TauCeti.OreExtension.CAlgHom_eq_C,
        TauCeti.OreExtension.CAlgHom_eq_C, TauCeti.OreExtension.CAlgHom_eq_C, hCc, hCc,
        add_mul, Algebra.smul_def, Algebra.smul_def, mul_assoc]; abel
    change ((1 : ℝ) : ℂ) • (TauCeti.OreExtension.X * TauCeti.OreExtension.C Polynomial.X) -
        ((2 : ℝ) : ℂ) • (TauCeti.OreExtension.C Polynomial.X * TauCeti.OreExtension.X) =
      Complex.I • TauCeti.OreExtension.X - (1 : ℂ) • TauCeti.OreExtension.C Polynomial.X
    rw [Complex.ofReal_one, Complex.ofReal_ofNat, one_smul, one_smul, hrel]; abel
  · have hr : (Set.range fun k : Fin 2 →₀ ℕ ↦
        SkewPBW.monomial (fun i : Fin 2 ↦ twoSpeciesDiffusionGen i.rev) k) = Set.range b := by
      ext u; simp [hb]
    rw [hr, b.span_eq]

/-- `TwoSpeciesDiffusion` is a skew PBW extension over `ℂ` in `[C X, X]`. -/
theorem twoSpeciesDiffusion_isSkewPBWExtension :
    IsSkewPBWExtension (algebraMap ℂ TwoSpeciesDiffusion) 2
      (fun i : Fin 2 ↦ twoSpeciesDiffusionGen i.rev) :=
  twoSpeciesDiffusion_isDiffusionAlgebra.toIsSkewPBWExtension fun α β hαβ ↦ by
    fin_cases α <;> fin_cases β <;> simp_all

end Example23_v

section Example23_vi

/-- A skew bi-quadratic algebra `R[x₁, …, xₙ; σ, δ, Q, A, B]` (Bavula 2023) admitting a PBW
basis `monomial x α`. -/
structure IsSkewBiQuadraticAlgebra {R A : Type*} [Ring R] [Ring A] (ι : R →+* A) (n : ℕ)
    (x : Fin n → A) (σ : Fin n → (R →+* R)) (δ : ∀ _ : Fin n, R →+ R)
    (q : Fin n → Fin n → R) (a : Fin n → Fin n → Fin n → R) (b : Fin n → Fin n → R) : Prop where
  /-- Twisting endomorphisms pairwise commute. -/
  sigma_comm : ∀ i j : Fin n, ∀ r : R, σ i (σ j r) = σ j (σ i r)
  /-- Each `δ_i` is a `σ_i`-derivation of `R`. -/
  delta_mul : ∀ (i : Fin n) (r s : R), δ i (r * s) = σ i r * δ i s + δ i r * s
  /-- Commutation parameters `q_{i,j}` (`j < i`) lie in the center of `R`. -/
  q_mem_center : ∀ ⦃i j : Fin n⦄, j < i → q i j ∈ Subring.center R
  /-- Scalar commutation relations `x_i r = σ_i(r) x_i + δ_i(r)`. -/
  mul_coeff : ∀ (i : Fin n) (r : R), x i * ι r = ι (σ i r) * x i + ι (δ i r)
  /-- Quadratic variable relations `x_i x_j - q_{i,j} x_j x_i = ∑_k a_{i,j,k} x_k + b_{i,j}`. -/
  mul_var : ∀ ⦃i j : Fin n⦄, j < i →
    x i * x j - ι (q i j) * (x j * x i) = ∑ k : Fin n, ι (a i j k) * x k + ι (b i j)
  /-- Unique left `R`-linear expansion in ordered PBW monomials `monomial x α`. -/
  basis_unique : ∀ u : A, ∃! c : (Fin n →₀ ℕ) →₀ R, u = c.sum fun α r ↦ ι r * monomial x α

/-- Unfolding equivalence for `IsSkewBiQuadraticAlgebra`. -/
theorem isSkewBiQuadraticAlgebra_iff {R A : Type*} [Ring R] [Ring A] (ι : R →+* A) (n : ℕ)
    (x : Fin n → A) (σ : Fin n → (R →+* R)) (δ : ∀ _ : Fin n, R →+ R)
    (q : Fin n → Fin n → R) (a : Fin n → Fin n → Fin n → R) (b : Fin n → Fin n → R) :
    IsSkewBiQuadraticAlgebra ι n x σ δ q a b ↔
      (∀ i j : Fin n, ∀ r : R, σ i (σ j r) = σ j (σ i r)) ∧
      (∀ (i : Fin n) (r s : R), δ i (r * s) = σ i r * δ i s + δ i r * s) ∧
      (∀ ⦃i j : Fin n⦄, j < i → q i j ∈ Subring.center R) ∧
      (∀ (i : Fin n) (r : R), x i * ι r = ι (σ i r) * x i + ι (δ i r)) ∧
      (∀ ⦃i j : Fin n⦄, j < i →
        x i * x j - ι (q i j) * (x j * x i) = ∑ k : Fin n, ι (a i j k) * x k + ι (b i j)) ∧
      (∀ u : A, ∃! c : (Fin n →₀ ℕ) →₀ R, u = c.sum fun α r ↦ ι r * monomial x α) :=
  ⟨fun h ↦ ⟨h.sigma_comm, h.delta_mul, h.q_mem_center, h.mul_coeff, h.mul_var, h.basis_unique⟩,
   fun ⟨hs, hd, hq, hmc, hmv, hb⟩ ↦ ⟨hs, hd, hq, hmc, hmv, hb⟩⟩

/-- The coefficient embedding `ι` of a skew bi-quadratic algebra with PBW basis is injective. -/
theorem IsSkewBiQuadraticAlgebra.injective {R A : Type*} [Ring R] [Ring A] {ι : R →+* A}
    {n : ℕ} {x : Fin n → A} {σ : Fin n → (R →+* R)} {δ : ∀ _ : Fin n, R →+ R}
    {q : Fin n → Fin n → R} {a : Fin n → Fin n → Fin n → R} {b : Fin n → Fin n → R}
    (h : IsSkewBiQuadraticAlgebra ι n x σ δ q a b) : Function.Injective ι := fun r s hrs ↦ by
  have hr : ι r = (Finsupp.single (0 : Fin n →₀ ℕ) r).sum fun α t ↦ ι t * monomial x α := by
    rw [Finsupp.sum_single_index (by simp), monomial_zero, mul_one]
  have hs : ι r = (Finsupp.single (0 : Fin n →₀ ℕ) s).sum fun α t ↦ ι t * monomial x α := by
    rw [hrs, Finsupp.sum_single_index (by simp), monomial_zero, mul_one]
  simpa using congrArg (fun f : (Fin n →₀ ℕ) →₀ R ↦ f 0) ((h.basis_unique (ι r)).unique hr hs)

section
variable {R A : Type*} [Ring R] [Nontrivial R] [Ring A] {ι : R →+* A} {n : ℕ} {x : Fin n → A}
  {σ : Fin n → (R →+* R)} {δ : ∀ _ : Fin n, R →+ R} {q : Fin n → Fin n → R}
  {a : Fin n → Fin n → Fin n → R} {b : Fin n → Fin n → R}

/-- Over a nontrivial ring `R`, generators of a skew bi-quadratic algebra lie outside `range ι`. -/
theorem IsSkewBiQuadraticAlgebra.notMem_range
    (h : IsSkewBiQuadraticAlgebra ι n x σ δ q a b) (i : Fin n) : x i ∉ Set.range ι := by
  rintro ⟨r, hr⟩
  have h1 : x i = (Finsupp.single (Finsupp.single i 1) (1 : R)).sum
      fun α t ↦ ι t * monomial x α := by
    rw [Finsupp.sum_single_index (by simp), map_one, one_mul, monomial_single_one]
  have h2 : x i = (Finsupp.single (0 : Fin n →₀ ℕ) r).sum fun α t ↦ ι t * monomial x α := by
    rw [← hr, Finsupp.sum_single_index (by simp), monomial_zero, mul_one]
  have hne : (Finsupp.single i 1 : Fin n →₀ ℕ) ≠ 0 := fun h0 ↦ by
    have hi := congrArg (fun f : Fin n →₀ ℕ ↦ f i) h0; simp at hi
  simpa [Finsupp.single_eq_of_ne hne.symm] using
    congrArg (fun f : (Fin n →₀ ℕ) →₀ R ↦ f (Finsupp.single i 1))
      ((h.basis_unique (x i)).unique h1 h2)

/-- Every skew bi-quadratic algebra over a nontrivial ring `R` with injective twists `σ_i` and
unit parameters `q_{i,j}` (`j < i`) is a skew PBW extension. -/
theorem IsSkewBiQuadraticAlgebra.toIsSkewPBWExtension
    (h : IsSkewBiQuadraticAlgebra ι n x σ δ q a b) (hσ : ∀ i : Fin n, Function.Injective (σ i))
    (hq : ∀ ⦃i j : Fin n⦄, j < i → IsUnit (q i j)) : IsSkewPBWExtension ι n x where
  injective := h.injective; notMem_range := h.notMem_range; basis_unique := h.basis_unique
  mul_coeff i r hr :=
    ⟨σ i r, δ i r, fun h0 ↦ hr (hσ i (h0.trans (map_zero (σ i)).symm)), h.mul_coeff i r⟩
  mul_var i j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact ⟨q j i, (hq hij).ne_zero, b j i, a j i, by rw [h.mul_var hij, add_comm]⟩
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
    · obtain ⟨u, hu⟩ := hq hji
      let d : R := ((u⁻¹ : Rˣ) : R)
      have hdq : d * q i j = 1 := by rw [← hu]; simp [d]
      refine ⟨d, u⁻¹.ne_zero, -(d * b i j), fun k ↦ -(d * a i j k), ?_⟩
      have hmul : ι d * (x i * x j) - x j * x i =
          ι d * (∑ k : Fin n, ι (a i j k) * x k + ι (b i j)) := by
        have hm := congrArg (ι d * ·) (h.mul_var hji)
        rwa [mul_sub, ← mul_assoc (ι d) (ι (q i j)), ← map_mul, hdq, map_one, one_mul] at hm
      have hsum : -(∑ k : Fin n, ι d * (ι (a i j k) * x k)) =
          ∑ k : Fin n, ι (-(d * a i j k)) * x k := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [← mul_assoc, ← map_mul, ← neg_mul, ← map_neg]
      calc x j * x i - ι d * (x i * x j)
          = -(ι d * (x i * x j) - x j * x i) := (neg_sub _ _).symm
        _ = -(ι d * (∑ k : Fin n, ι (a i j k) * x k + ι (b i j))) := congrArg (-·) hmul
        _ = ι (-(d * b i j)) + ∑ k : Fin n, ι (-(d * a i j k)) * x k := by
              rw [mul_add, Finset.mul_sum, ← map_mul, neg_add, add_comm, map_neg, hsum]

end

/-- Division-ring specialization: nonzero parameters `q_{i,j} ≠ 0` (`j < i`) suffice. -/
theorem IsSkewBiQuadraticAlgebra.toIsSkewPBWExtension_of_divisionRing {R A : Type*}
    [DivisionRing R] [Ring A] {ι : R →+* A} {n : ℕ} {x : Fin n → A}
    {σ : Fin n → (R →+* R)} {δ : ∀ _ : Fin n, R →+ R} {q : Fin n → Fin n → R}
    {a : Fin n → Fin n → Fin n → R} {b : Fin n → Fin n → R}
    (h : IsSkewBiQuadraticAlgebra ι n x σ δ q a b)
    (hσ : ∀ i : Fin n, Function.Injective (σ i)) (hq : ∀ ⦃i j : Fin n⦄, j < i → q i j ≠ 0) :
    IsSkewPBWExtension ι n x :=
  h.toIsSkewPBWExtension hσ fun _ _ hij ↦ (hq hij).isUnit

/-- A bi-quadratic algebra `R[x₁, …, xₙ; Q, A, B]` with PBW basis (`σ_i = id`, `δ_i = 0`). -/
def IsBiQuadraticAlgebra {R A : Type*} [Ring R] [Ring A] (ι : R →+* A) (n : ℕ)
    (x : Fin n → A) (q : Fin n → Fin n → R) (a : Fin n → Fin n → Fin n → R)
    (b : Fin n → Fin n → R) : Prop :=
  IsSkewBiQuadraticAlgebra ι n x (fun _ ↦ RingHom.id R) (fun _ ↦ 0) q a b

theorem isBiQuadraticAlgebra_def {R A : Type*} [Ring R] [Ring A] (ι : R →+* A) (n : ℕ)
    (x : Fin n → A) (q : Fin n → Fin n → R) (a : Fin n → Fin n → Fin n → R)
    (b : Fin n → Fin n → R) :
    IsBiQuadraticAlgebra ι n x q a b =
      IsSkewBiQuadraticAlgebra ι n x (fun _ ↦ RingHom.id R) (fun _ ↦ 0) q a b := by rfl

theorem isBiQuadraticAlgebra_iff {R A : Type*} [Ring R] [Ring A] (ι : R →+* A) (n : ℕ)
    (x : Fin n → A) (q : Fin n → Fin n → R) (a : Fin n → Fin n → Fin n → R)
    (b : Fin n → Fin n → R) :
    IsBiQuadraticAlgebra ι n x q a b ↔
      (∀ ⦃i j : Fin n⦄, j < i → q i j ∈ Subring.center R) ∧
      (∀ (i : Fin n) (r : R), x i * ι r = ι r * x i) ∧
      (∀ ⦃i j : Fin n⦄, j < i →
        x i * x j - ι (q i j) * (x j * x i) = ∑ k : Fin n, ι (a i j k) * x k + ι (b i j)) ∧
      (∀ u : A, ∃! c : (Fin n →₀ ℕ) →₀ R, u = c.sum fun α r ↦ ι r * monomial x α) :=
  ⟨fun h ↦ ⟨h.q_mem_center, fun i r ↦ by simpa using h.mul_coeff i r, h.mul_var, h.basis_unique⟩,
   fun ⟨hq, hc, hv, hb⟩ ↦
    ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, hq, fun i r ↦ by simpa using hc i r, hv, hb⟩⟩

/-- Every bi-quadratic algebra over a nontrivial ring `R` with unit `q_{i,j}` is a skew PBW
extension. -/
theorem IsBiQuadraticAlgebra.toIsSkewPBWExtension {R A : Type*} [Ring R] [Nontrivial R] [Ring A]
    {ι : R →+* A} {n : ℕ} {x : Fin n → A} {q : Fin n → Fin n → R}
    {a : Fin n → Fin n → Fin n → R} {b : Fin n → Fin n → R}
    (h : IsBiQuadraticAlgebra ι n x q a b) (hq : ∀ ⦃i j : Fin n⦄, j < i → IsUnit (q i j)) :
    IsSkewPBWExtension ι n x :=
  IsSkewBiQuadraticAlgebra.toIsSkewPBWExtension h (fun _ ↦ Function.injective_id) hq

/-- Division-ring specialization for bi-quadratic algebras. -/
theorem IsBiQuadraticAlgebra.toIsSkewPBWExtension_of_divisionRing {R A : Type*} [DivisionRing R]
    [Ring A] {ι : R →+* A} {n : ℕ} {x : Fin n → A} {q : Fin n → Fin n → R}
    {a : Fin n → Fin n → Fin n → R} {b : Fin n → Fin n → R}
    (h : IsBiQuadraticAlgebra ι n x q a b) (hq : ∀ ⦃i j : Fin n⦄, j < i → q i j ≠ 0) :
    IsSkewPBWExtension ι n x :=
  h.toIsSkewPBWExtension fun _ _ hij ↦ (hq hij).isUnit

/-- The quantum plane `TauCeti.QuantumPlane (q : k)` (`q : kˣ`) is a bi-quadratic algebra over
`k` in `![y, x]`. -/
theorem quantumPlane_isBiQuadraticAlgebra {k : Type*} [Field k] (q : kˣ) :
    IsBiQuadraticAlgebra (algebraMap k (TauCeti.QuantumPlane (q : k))) 2
      ![TauCeti.QuantumPlane.y (q : k), TauCeti.QuantumPlane.x (q : k)]
      ![![0, 0], ![(q : k), 0]] 0 0 := by
  let qpBasis := (TauCeti.QuantumPlane.basis (q : k)).reindex fin2PairEquiv
  have hqp : ∀ α : Fin 2 →₀ ℕ, qpBasis α = SkewPBW.monomial
      ![TauCeti.QuantumPlane.y (q : k), TauCeti.QuantumPlane.x (q : k)] α := fun α ↦ by
    rw [Module.Basis.reindex_apply]; dsimp only [fin2PairEquiv]
    rw [TauCeti.QuantumPlane.basis_apply, SkewPBW.monomial_def, List.ofFn_succ, List.ofFn_succ,
      List.ofFn_zero, List.prod_cons, List.prod_cons, List.prod_nil, mul_one]; rfl
  have hsp := isSkewPBWExtension_of_algebraBasis _ qpBasis hqp fun i j ↦ ?_
  · exact (isBiQuadraticAlgebra_iff _ _ _ _ _ _).mpr ⟨fun i j _ ↦ Subring.mem_center_iff.mpr
        fun _ ↦ mul_comm _ _, fun _ r ↦ (Algebra.commutes r _).symm, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> try contradiction
        simp [TauCeti.QuantumPlane.x_mul_y, Algebra.smul_def], hsp.basis_unique⟩
  · fin_cases i <;> fin_cases j
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩
    · exact ⟨(q : k), q.ne_zero, 0, fun _ ↦ 0, by
        simp [TauCeti.QuantumPlane.x_mul_y, Algebra.smul_def]⟩
    · refine ⟨((q⁻¹ : kˣ) : k), q⁻¹.ne_zero, 0, fun _ ↦ 0, ?_⟩
      have hrel : TauCeti.QuantumPlane.y (q : k) * TauCeti.QuantumPlane.x (q : k) -
          algebraMap k _ ((q⁻¹ : kˣ) : k) *
            (TauCeti.QuantumPlane.x (q : k) * TauCeti.QuantumPlane.y (q : k)) = 0 := by
        rw [TauCeti.QuantumPlane.x_mul_y, ← Algebra.smul_def, smul_smul, ← Units.val_mul,
          inv_mul_cancel, Units.val_one, one_smul, sub_self]
      simpa using hrel
    · exact ⟨1, one_ne_zero, 0, fun _ ↦ 0, by simp⟩

/-- Hence `TauCeti.QuantumPlane (q : k)` (`q : kˣ`) is a skew PBW extension over `k` in `![y, x]`.
-/
theorem quantumPlane_isSkewPBWExtension {k : Type*} [Field k] (q : kˣ) :
    IsSkewPBWExtension (algebraMap k (TauCeti.QuantumPlane (q : k))) 2
      ![TauCeti.QuantumPlane.y (q : k), TauCeti.QuantumPlane.x (q : k)] :=
  (quantumPlane_isBiQuadraticAlgebra q).toIsSkewPBWExtension fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | contradiction | exact q.isUnit

end Example23_vi

end Papers.arxiv_2409_18947
