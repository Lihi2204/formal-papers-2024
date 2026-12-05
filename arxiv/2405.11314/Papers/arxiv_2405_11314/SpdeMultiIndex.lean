module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Multi-indices
   coproducts from ODEs to singular SPDEs", arXiv:2405.11314, https://arxiv.org/abs/2405.11314,
   DOI: https://doi.org/10.1090/tran/9411. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MvPolynomial.WeightedBilin
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Papers.arxiv_2405_11314.SpdeWordAlgebra

/-!
# SPDE Multi-Indices, Derivations, SPDE Forests, Symmetry Factors, and Pairings

Formalization of Section 4.2 (`\label{Sec::4}`, lines 3195–3338) of Y. Bruned and Y. Hou,
*Multi-indices coproducts from ODEs to singular SPDEs* (`arXiv:2405.11314`,
`Explicit_formulae_coproduct_Main.tex`):

1. **SPDE population, fertility, and norms (`\eqref{populated_SPDE}`)**: `spdeFertility`,
`IsSpdePopulated`, `SpdePopulated`, `spdeNorm`,
   `spdeTotalN`, `spdeTotalB`, `isSpdePopulated_exMultiIndex`, and `isSpdePopulated_exSpde1`.
2. **Derivations `\partial_i`, `D^{(\mathbf{n})}`, `\partial^k`, and `D^w`
   (`\eqref{derivations_reg}`, `\eqref{non-commutation_2}`)**:
   `spdePartial`, `spdePartialPow`, `multiBinom`, `shiftSet`, `spdeDeriv`,
   `genN_mul_canonElem_eq_sum`, `spdeDeriv_spdeVar`, `spdeDeriv_comm`, `spdeDeriv_spdePartial`,
   `spdeNovikovMul`, and `spdeWordOp`.
3. **SPDE forests, symmetry factors, and orthogonal pairings (`\eqref{SPDE_forest}`,
   `\eqref{symmetry_SPDE}`, `\eqref{symmetry_SPDE_forest}`, `\eqref{inner_product_SPDE}`)**:
   `SpdeForestVar`, `spdeForestK`, `spdeForestTrees`, `mkSpdeForest`, `spdeForestSum`,
   `spdeForestLength`, `spdeForestNorm`, `spdeForestBasis`, `multiFactorial`, `wordSym`,
   `spdeSym`, `spdeForestExtSym`, `spdeForestSym`, `spdePair`, and `spdeForestPair`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2405_11314.Spde

/-! ### 1. SPDE Population, Fertility, and Norms -/

section PopulationAndNorms

/-- Fertility `[\beta] = \sum_{(\mathfrak{l}, w)} (1 - |w|) \beta(\mathfrak{l}, w)`. -/
def spdeFertility {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : ℤ :=
  β.sum fun x m ↦ (1 - (canonLength x.2 : ℤ)) * (m : ℤ)

theorem spdeFertility_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdeFertility β = β.sum fun x m ↦ (1 - (canonLength x.2 : ℤ)) * (m : ℤ) := rfl

@[simp, grind =] theorem spdeFertility_zero {L : Type*} {d : ℕ} :
    spdeFertility (0 : (L × CanonWord d) →₀ ℕ) = 0 := Finsupp.sum_zero_index

@[simp, grind =] theorem spdeFertility_single {L : Type*} {d : ℕ} (x : L × CanonWord d)
    (m : ℕ) : spdeFertility (Finsupp.single x m) = (1 - (canonLength x.2 : ℤ)) * (m : ℤ) := by
  rw [spdeFertility_def, Finsupp.sum_single_index]; simp

@[simp, grind =] theorem spdeFertility_add {L : Type*} {d : ℕ}
    (α β : (L × CanonWord d) →₀ ℕ) :
    spdeFertility (α + β) = spdeFertility α + spdeFertility β :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring)

theorem spdeFertility_sum {L ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → (L × CanonWord d) →₀ ℕ) :
    spdeFertility (∑ i ∈ s, f i) = ∑ i ∈ s, spdeFertility (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, spdeFertility_add, Finset.sum_insert hi, ih]

/-- Population predicate `[\beta] = 1` selecting admissible SPDE multi-indices. -/
def IsSpdePopulated {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : Prop :=
  spdeFertility β = 1

@[simp, grind =] theorem isSpdePopulated_iff {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    IsSpdePopulated β ↔ spdeFertility β = 1 := Iff.rfl

/-- Subtype of populated SPDE multi-indices. -/
abbrev SpdePopulated (L : Type*) (d : ℕ) := {β : (L × CanonWord d) →₀ ℕ // IsSpdePopulated β}

/-- Total degree norm `|\beta| = \sum_x \beta(x)` of an SPDE multi-index. -/
def spdeNorm {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : ℕ := β.degree

theorem spdeNorm_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdeNorm β = β.degree := rfl

@[simp, grind =] theorem spdeNorm_zero {L : Type*} {d : ℕ} :
    spdeNorm (0 : (L × CanonWord d) →₀ ℕ) = 0 := by simp [spdeNorm_def]

@[simp, grind =] theorem spdeNorm_single {L : Type*} {d : ℕ} (x : L × CanonWord d) (m : ℕ) :
    spdeNorm (Finsupp.single x m) = m := by simp [spdeNorm_def]

@[simp, grind =] theorem spdeNorm_add {L : Type*} {d : ℕ} (α β : (L × CanonWord d) →₀ ℕ) :
    spdeNorm (α + β) = spdeNorm α + spdeNorm β := by simp [spdeNorm_def]

theorem spdeNorm_sum {L ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → (L × CanonWord d) →₀ ℕ) :
    spdeNorm (∑ i ∈ s, f i) = ∑ i ∈ s, spdeNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, spdeNorm_add, Finset.sum_insert hi, ih]

@[simp, grind =] theorem spdeNorm_eq_zero_iff {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdeNorm β = 0 ↔ β = 0 := Finsupp.degree_eq_zero_iff β

/-- Total count of `\mathbf{n}`-letters weighted by multiplicity. -/
def spdeTotalN {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : ℕ :=
  β.sum fun x m ↦ m * canonLength x.2

theorem spdeTotalN_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdeTotalN β = β.sum fun x m ↦ m * canonLength x.2 := rfl

@[simp, grind =] theorem spdeTotalN_zero {L : Type*} {d : ℕ} :
    spdeTotalN (0 : (L × CanonWord d) →₀ ℕ) = 0 := Finsupp.sum_zero_index

@[simp, grind =] theorem spdeTotalN_single {L : Type*} {d : ℕ} (x : L × CanonWord d) (m : ℕ) :
    spdeTotalN (Finsupp.single x m) = m * canonLength x.2 :=
  Finsupp.sum_single_index (zero_mul _)

@[simp, grind =] theorem spdeTotalN_add {L : Type*} {d : ℕ} (α β : (L × CanonWord d) →₀ ℕ) :
    spdeTotalN (α + β) = spdeTotalN α + spdeTotalN β :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Total count of `b_i`-letters weighted by multiplicity. -/
def spdeTotalB {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : ℕ :=
  β.sum fun x m ↦ m * (∑ i : Fin (d + 1), x.2.1 i)

theorem spdeTotalB_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdeTotalB β = β.sum fun x m ↦ m * (∑ i : Fin (d + 1), x.2.1 i) := rfl

@[simp, grind =] theorem spdeTotalB_zero {L : Type*} {d : ℕ} :
    spdeTotalB (0 : (L × CanonWord d) →₀ ℕ) = 0 := Finsupp.sum_zero_index

@[simp, grind =] theorem spdeTotalB_single {L : Type*} {d : ℕ} (x : L × CanonWord d) (m : ℕ) :
    spdeTotalB (Finsupp.single x m) = m * (∑ i : Fin (d + 1), x.2.1 i) :=
  Finsupp.sum_single_index (zero_mul _)

@[simp, grind =] theorem spdeTotalB_add {L : Type*} {d : ℕ} (α β : (L × CanonWord d) →₀ ℕ) :
    spdeTotalB (α + β) = spdeTotalB α + spdeTotalB β :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

theorem spdeFertility_eq_spdeNorm_sub_spdeTotalN {L : Type*} {d : ℕ}
    (β : (L × CanonWord d) →₀ ℕ) :
    spdeFertility β = (spdeNorm β : ℤ) - (spdeTotalN β : ℤ) := by
  simp only [spdeFertility_def, spdeNorm_def, spdeTotalN_def, Finsupp.degree_apply, Finsupp.sum,
    Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ ↦ by push_cast; ring

theorem IsSpdePopulated.spdeTotalN_add_one {L : Type*} {d : ℕ}
    {β : (L × CanonWord d) →₀ ℕ} (hβ : IsSpdePopulated β) :
    spdeNorm β = spdeTotalN β + 1 := by
  have h := spdeFertility_eq_spdeNorm_sub_spdeTotalN β; rw [isSpdePopulated_iff] at hβ; omega

theorem IsSpdePopulated.exists_canonLength_zero {L : Type*} {d : ℕ}
    {β : (L × CanonWord d) →₀ ℕ} (hβ : IsSpdePopulated β) :
    ∃ x ∈ β.support, canonLength x.2 = 0 := by
  by_contra hnone; push Not at hnone
  have hle : spdeFertility β ≤ 0 := by
    rw [spdeFertility_def, Finsupp.sum]
    exact Finset.sum_nonpos fun x hx ↦
      mul_nonpos_of_nonpos_of_nonneg (by have := Nat.pos_of_ne_zero (hnone x hx); omega)
        (Int.natCast_nonneg _)
  rw [isSpdePopulated_iff] at hβ; omega

theorem IsSpdePopulated.spdeNorm_pos {L : Type*} {d : ℕ}
    {β : (L × CanonWord d) →₀ ℕ} (hβ : IsSpdePopulated β) : 0 < spdeNorm β := by
  rw [hβ.spdeTotalN_add_one]; exact Nat.succ_pos _

theorem IsSpdePopulated.ne_zero {L : Type*} {d : ℕ}
    {β : (L × CanonWord d) →₀ ℕ} (hβ : IsSpdePopulated β) : β ≠ 0 := fun h ↦ by
  have := hβ.spdeNorm_pos; simp [h] at this

theorem not_isSpdePopulated_zero {L : Type*} {d : ℕ} :
    ¬ IsSpdePopulated (0 : (L × CanonWord d) →₀ ℕ) := by simp [isSpdePopulated_iff]

private lemma canonLength_eq_degree {d : ℕ} (c : CanonWord d) : canonLength c = c.2.degree := rfl

theorem isSpdePopulated_single_b {L : Type*} {d : ℕ} (l : L) (u : Fin (d + 1) → ℕ) :
    IsSpdePopulated (Finsupp.single (l, (u, 0)) 1) := by
  simp [isSpdePopulated_iff, canonLength_eq_degree]

instance instNonemptySpdePopulated {L : Type*} [Nonempty L] {d : ℕ} :
    Nonempty (SpdePopulated L d) :=
  let ⟨l⟩ := ‹Nonempty L›
  ⟨⟨Finsupp.single (l, (0, 0)) 1, isSpdePopulated_single_b l 0⟩⟩

/-- Population witness for a multi-index with six `\mathbf{n}`-letters and three
`\mathbf{n}`-letters on two variables alongside seventeen `b`-only variables. -/
theorem isSpdePopulated_exMultiIndex {L : Type*} (l : L) :
    let u₁ : Fin 6 → ℕ := Pi.single 2 1 + Pi.single 5 1
    let n₁ : Fin 6 → ℕ := Pi.single 0 1
    let n₂ : Fin 6 → ℕ := Pi.single 1 1
    let n₃ : Fin 6 → ℕ := Pi.single 2 1
    let n₄ : Fin 6 → ℕ := Pi.single 3 1
    let w₁ : CanonWord 5 := (u₁, 2 • Finsupp.single n₁ 1 + 3 • Finsupp.single n₂ 1 +
      Finsupp.single n₃ 1)
    let w₂ : CanonWord 5 := (0, Finsupp.single n₁ 1 + 2 • Finsupp.single n₄ 1)
    let w₃ : CanonWord 5 := (0, 0)
    IsSpdePopulated (2 • Finsupp.single (l, w₁) 1 + 3 • Finsupp.single (l, w₂) 1 +
        17 • Finsupp.single (l, w₃) 1) := by
  intro u₁ n₁ n₂ n₃ n₄ w₁ w₂ w₃
  have hw1 : canonLength w₁ = 6 := by simp [w₁, canonLength_eq_degree]
  have hw2 : canonLength w₂ = 3 := by simp [w₂, canonLength_eq_degree]
  have hw3 : canonLength w₃ = 0 := by simp [w₃, canonLength_eq_degree]
  simp [isSpdePopulated_iff, Finsupp.smul_single, hw1, hw2, hw3]

/-- Population witness for `z_{b_0}^2 z_{[1,0]} z_{b_1 [0,1]^2}` in dimension `d = 1`. -/
theorem isSpdePopulated_exSpde1 {L : Type*} (l : L) :
    let n : Fin 2 → ℕ := Pi.single 0 1
    let m : Fin 2 → ℕ := Pi.single 1 1
    let w₁ : CanonWord 1 := (Pi.single 0 1, 0)
    let w₂ : CanonWord 1 := (0, Finsupp.single n 1)
    let w₃ : CanonWord 1 := (Pi.single 1 1, 2 • Finsupp.single m 1)
    IsSpdePopulated (2 • Finsupp.single (l, w₁) 1 + Finsupp.single (l, w₂) 1 +
        Finsupp.single (l, w₃) 1) := by
  intro n m w₁ w₂ w₃
  have hw1 : canonLength w₁ = 0 := by simp [w₁, canonLength_eq_degree]
  have hw2 : canonLength w₂ = 1 := by simp [w₂, canonLength_eq_degree]
  have hw3 : canonLength w₃ = 2 := by simp [w₃, canonLength_eq_degree]
  simp [isSpdePopulated_iff, Finsupp.smul_single, hw1, hw2, hw3]

end PopulationAndNorms

/-! ### 2. Derivations `\partial_i`, `D^{(\mathbf{n})}`, `\partial^k`, and `D^w` -/

section Derivations

private lemma derivation_comm_of_X {σ R : Type*} [CommSemiring R]
    (D₁ D₂ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (hX : ∀ x : σ, D₁ (D₂ (MvPolynomial.X x)) = D₂ (D₁ (MvPolynomial.X x)))
    (p : MvPolynomial σ R) : D₁ (D₂ p) = D₂ (D₁ p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [MvPolynomial.derivation_C]
  | add _ _ ihp ihq => simp [map_add, ihp, ihq]
  | mul_X _ x ihp => simp only [Derivation.leibniz, map_add, smul_eq_mul, ihp, hX x]; ring

private lemma derivation_comm_add_of_X {σ R : Type*} [CommSemiring R]
    (D₁ D₂ D₃ : Derivation R (MvPolynomial σ R) (MvPolynomial σ R))
    (hX : ∀ x : σ, D₁ (D₂ (MvPolynomial.X x)) =
      D₂ (D₁ (MvPolynomial.X x)) + D₃ (MvPolynomial.X x))
    (p : MvPolynomial σ R) : D₁ (D₂ p) = D₂ (D₁ p) + D₃ p := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [MvPolynomial.derivation_C]
  | add _ _ ihp ihq => simp only [map_add, ihp, ihq]; abel
  | mul_X _ x ihp => simp only [Derivation.leibniz, map_add, smul_eq_mul, ihp, hX x]; ring

private lemma mem_support_linearMap_comp {σ R : Type*} [CommSemiring R]
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) {p : MvPolynomial σ R} {γ : σ →₀ ℕ}
    (hγ : γ ∈ (T p).support) :
    ∃ δ ∈ p.support, γ ∈ (T (MvPolynomial.monomial δ (p.coeff δ))).support := by
  classical
  have hp : T p = ∑ δ ∈ p.support, T (MvPolynomial.monomial δ (p.coeff δ)) := by
    conv_lhs => rw [p.as_sum, map_sum]
  rw [hp] at hγ
  exact Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)

private lemma spdeFertility_sub_single_add_of_eq {L : Type*} {d : ℕ}
    {β : (L × CanonWord d) →₀ ℕ} {x y : L × CanonWord d} (hx : 0 < β x) {δ : ℤ}
    (hlen : (canonLength y.2 : ℤ) = (canonLength x.2 : ℤ) + δ) :
    spdeFertility (β - Finsupp.single x 1 + Finsupp.single y 1) = spdeFertility β - δ := by
  have hle : Finsupp.single x 1 ≤ β := Finsupp.single_le_iff.mpr hx
  have hsplit : spdeFertility β =
      spdeFertility (β - Finsupp.single x 1) + (1 - (canonLength x.2 : ℤ)) := by
    conv_lhs => rw [← tsub_add_cancel_of_le hle, spdeFertility_add, spdeFertility_single]
    simp
  rw [spdeFertility_add, spdeFertility_single, hsplit, hlen]; push_cast; ring

private lemma spdeNorm_sub_single_add {L : Type*} {d : ℕ}
    {β : (L × CanonWord d) →₀ ℕ} {x y : L × CanonWord d} (hx : 0 < β x) :
    spdeNorm (β - Finsupp.single x 1 + Finsupp.single y 1) = spdeNorm β := by
  have hle : Finsupp.single x 1 ≤ β := Finsupp.single_le_iff.mpr hx
  rw [spdeNorm_add, spdeNorm_single]
  conv_rhs => rw [← tsub_add_cancel_of_le hle, spdeNorm_add, spdeNorm_single]

private lemma support_pow_invariant {σ R : Type*} [CommSemiring R]
    (T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (P : (σ →₀ ℕ) → ℤ) (Δ : ℤ)
    (hT : ∀ β γ a, γ ∈ (T (MvPolynomial.monomial β a)).support → P γ = P β - Δ) :
    ∀ (r : ℕ) (β γ : σ →₀ ℕ) (a : R),
      γ ∈ ((T ^ r) (MvPolynomial.monomial β a)).support → P γ = P β - (r : ℤ) * Δ
  | 0, β, γ, a, hγ => by
    rw [pow_zero, one_apply_eq_self] at hγ
    simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)]
  | r + 1, β, γ, a, hγ => by
    rw [pow_succ', mul_apply_eq_comp] at hγ
    obtain ⟨δ, hδ, hγδ⟩ := mem_support_linearMap_comp T hγ
    rw [hT δ γ _ hγδ, support_pow_invariant T P Δ hT r β δ a hδ]; push_cast; ring

private lemma support_noncommProd_pow_invariant {σ R ι : Type*} [CommSemiring R]
    (T : ι → MvPolynomial σ R →ₗ[R] MvPolynomial σ R) (e : ι → ℕ)
    (P : (σ →₀ ℕ) → ℤ) (Δ : ℤ)
    (hT : ∀ i β γ a, γ ∈ (T i (MvPolynomial.monomial β a)).support → P γ = P β - Δ)
    (s : Finset ι) (hs : Set.Pairwise ↑s (Function.onFun Commute fun i ↦ T i ^ e i))
    {β γ : σ →₀ ℕ} {a : R}
    (hγ : γ ∈ ((s.noncommProd (fun i ↦ T i ^ e i) hs) (MvPolynomial.monomial β a)).support) :
    P γ = P β - ((∑ i ∈ s, e i : ℕ) : ℤ) * Δ := by
  classical
  induction s using Finset.cons_induction_on generalizing β γ a with
  | empty =>
    rw [Finset.noncommProd_empty, one_apply_eq_self] at hγ
    simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγ)]
  | cons i s hi ih =>
    rw [Finset.noncommProd_cons, mul_apply_eq_comp] at hγ
    obtain ⟨δ, hδ, hγδ⟩ := mem_support_linearMap_comp (T i ^ e i) hγ
    rw [support_pow_invariant (T i) P Δ (hT i) (e i) δ γ _ hγδ, ih _ hδ, Finset.sum_cons]
    push_cast; ring

/-- Spatial derivation `\partial_i` mapping `z_{(l, u v)}` to `z_{(l, (u + e_i) v)}`. -/
noncomputable def spdePartial (L R : Type*) [CommSemiring R] {d : ℕ} (i : Fin (d + 1)) :
    Derivation R (MvPolynomial (L × CanonWord d) R) (MvPolynomial (L × CanonWord d) R) :=
  MvPolynomial.mkDerivation R fun x ↦ MvPolynomial.X (x.1, (x.2.1 + Pi.single i 1, x.2.2))

theorem spdePartial_def (L R : Type*) [CommSemiring R] {d : ℕ} (i : Fin (d + 1)) :
    spdePartial L R i = MvPolynomial.mkDerivation R
      fun x ↦ MvPolynomial.X (x.1, (x.2.1 + Pi.single i 1, x.2.2)) := rfl

@[simp, grind =] theorem spdePartial_X (L R : Type*) [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) (x : L × CanonWord d) :
    spdePartial L R i (MvPolynomial.X x) =
      MvPolynomial.X (x.1, (x.2.1 + Pi.single i 1, x.2.2)) := by
  rw [spdePartial_def, MvPolynomial.mkDerivation_X]

theorem spdePartial_monomial_eq_sum_elementaryShift (L R : Type*) [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) (β : (L × CanonWord d) →₀ ℕ) (a : R) :
    spdePartial L R i (MvPolynomial.monomial β a) =
      ∑ x ∈ β.support, MvPolynomial.elementaryShift x
        (x.1, (x.2.1 + Pi.single i 1, x.2.2)) (MvPolynomial.monomial β a) := by
  rw [spdePartial_def, MvPolynomial.mkDerivation_monomial, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxpos : 0 < β x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [MvPolynomial.elementaryShift_monomial]
  simp only [hxpos, ↓reduceIte, MvPolynomial.smul_eq_C_mul, smul_eq_mul,
    MvPolynomial.C_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
    mul_comm a]

theorem spdePartial_comm (L R : Type*) [CommSemiring R] {d : ℕ} (i j : Fin (d + 1))
    (p : MvPolynomial (L × CanonWord d) R) :
    spdePartial L R i (spdePartial L R j p) = spdePartial L R j (spdePartial L R i p) :=
  derivation_comm_of_X (spdePartial L R i) (spdePartial L R j)
    (fun x ↦ by simp only [spdePartial_X, add_right_comm]) p

private lemma commute_spdePartial {L R : Type*} [CommSemiring R] {d : ℕ}
    (i j : Fin (d + 1)) :
    Commute (spdePartial L R i).toLinearMap (spdePartial L R j).toLinearMap :=
  LinearMap.ext fun p ↦ spdePartial_comm L R i j p

theorem spdePartial_spdeVar {L R : Type*} [CommRing R] {d : ℕ} (i : Fin (d + 1)) (l : L)
    (w : SpdeAlg R d) :
    spdePartial L R i (spdeVar l w) = spdeVar l ((genB i : SpdeAlg R d) * w) := by
  have hL : ((spdePartial L R i).toLinearMap.comp (spdeVar l : SpdeAlg R d →ₗ[R] _)) =
      (spdeVar l).comp (LinearMap.mulLeft R (genB i : SpdeAlg R d)) := by
    apply (spdeBasis R d).ext; intro ⟨u, v⟩; simp [spdeBasis_apply]
  exact LinearMap.congr_fun hL w

theorem spdeNorm_of_mem_support_spdePartial {L R : Type*} [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdePartial L R i (MvPolynomial.monomial β a)).support) :
    spdeNorm γ = spdeNorm β := by
  classical
  rw [spdePartial_monomial_eq_sum_elementaryShift] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  have hxpos : 0 < β x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [MvPolynomial.elementaryShift_monomial] at hγx; simp only [hxpos, ↓reduceIte] at hγx
  exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγx)) ▸
    spdeNorm_sub_single_add hxpos

theorem spdeFertility_of_mem_support_spdePartial {L R : Type*} [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdePartial L R i (MvPolynomial.monomial β a)).support) :
    spdeFertility γ = spdeFertility β := by
  classical
  rw [spdePartial_monomial_eq_sum_elementaryShift] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  have hxpos : 0 < β x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [MvPolynomial.elementaryShift_monomial] at hγx; simp only [hxpos, ↓reduceIte] at hγx
  have hEq := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγx)
  simpa [hEq] using spdeFertility_sub_single_add_of_eq hxpos (δ := 0)
    (by simp [canonLength_eq_degree])

/-- Multi-index spatial operator `\partial^k = \prod_{i=0}^d \partial_i^{k_i}`. -/
noncomputable def spdePartialPow (L R : Type*) [CommSemiring R] {d : ℕ} (k : Fin (d + 1) → ℕ) :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  ((List.finRange (d + 1)).map fun i ↦ (spdePartial L R i).toLinearMap ^ k i).prod

theorem spdePartialPow_def (L R : Type*) [CommSemiring R] {d : ℕ} (k : Fin (d + 1) → ℕ) :
    spdePartialPow L R k =
      ((List.finRange (d + 1)).map fun i ↦ (spdePartial L R i).toLinearMap ^ k i).prod := rfl

private theorem spdePartialPow_eq_noncommProd (L R : Type*) [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) :
    spdePartialPow L R k =
      Finset.univ.noncommProd (fun i ↦ (spdePartial L R i).toLinearMap ^ k i)
        (fun i _ j _ _ ↦ Commute.pow_pow (commute_spdePartial i j) _ _) := by
  have hcomm : Set.Pairwise ↑(List.finRange (d + 1)).toFinset
      (Function.onFun Commute fun i : Fin (d + 1) ↦ (spdePartial L R i).toLinearMap ^ k i) :=
    fun i _ j _ _ ↦ Commute.pow_pow (commute_spdePartial i j) _ _
  refine (Finset.noncommProd_toFinset _ _ hcomm (List.nodup_finRange _)).symm.trans ?_
  exact Finset.noncommProd_congr (by ext; simp) (fun _ _ ↦ rfl) _

@[simp, grind =] theorem spdePartialPow_zero (L R : Type*) [CommSemiring R] {d : ℕ}
    (p : MvPolynomial (L × CanonWord d) R) : spdePartialPow L R 0 p = p := by
  rw [spdePartialPow_eq_noncommProd]
  have hcomm : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1)))
      (Function.onFun Commute fun i ↦
        (spdePartial L R i).toLinearMap ^ (0 : Fin (d + 1) → ℕ) i) :=
    fun i _ j _ _ ↦ Commute.pow_pow (commute_spdePartial i j) _ _
  have h1 := (Finset.noncommProd_eq_pow_card Finset.univ
    (fun i : Fin (d + 1) ↦ (spdePartial L R i).toLinearMap ^ (0 : Fin (d + 1) → ℕ) i)
    hcomm 1 fun _ _ ↦ by simp).trans (one_pow _)
  change (Finset.univ.noncommProd _ hcomm) p = p; rw [h1, one_apply_eq_self]

@[simp, grind =] theorem spdePartialPow_single (L R : Type*) [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) (n : ℕ) (p : MvPolynomial (L × CanonWord d) R) :
    spdePartialPow L R (Pi.single i n) p = (spdePartial L R i)^[n] p := by
  rw [spdePartialPow_eq_noncommProd]
  have hcomm : Set.Pairwise ↑(Finset.univ : Finset (Fin (d + 1)))
      (Function.onFun Commute fun j ↦ (spdePartial L R j).toLinearMap ^ Pi.single i n j) :=
    fun a _ b _ _ ↦ Commute.pow_pow (commute_spdePartial a b) _ _
  have hcomm_erase : Set.Pairwise ↑(Finset.univ.erase i)
      (Function.onFun Commute fun j ↦ (spdePartial L R j).toLinearMap ^ Pi.single i n j) :=
    fun a _ b _ _ ↦ Commute.pow_pow (commute_spdePartial a b) _ _
  have herase : (Finset.univ.erase i).noncommProd
      (fun j ↦ (spdePartial L R j).toLinearMap ^ Pi.single i n j) hcomm_erase = 1 :=
    (Finset.noncommProd_eq_pow_card _ _ _ 1 fun j hj ↦ by
      simp [(Finset.mem_erase.mp hj).1]).trans (one_pow _)
  have hprod : Finset.univ.noncommProd
      (fun j ↦ (spdePartial L R j).toLinearMap ^ Pi.single i n j) hcomm =
      (spdePartial L R i).toLinearMap ^ n := by
    rw [← Finset.mul_noncommProd_erase Finset.univ (Finset.mem_univ i) _ hcomm,
      herase, mul_one, Pi.single_eq_same]
  change (Finset.univ.noncommProd _ hcomm) p = _
  rw [hprod, pow_apply_eq_iterate]; rfl

theorem spdePartialPow_add (L R : Type*) [CommSemiring R] {d : ℕ}
    (k₁ k₂ : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) R) :
    spdePartialPow L R (k₁ + k₂) p = spdePartialPow L R k₁ (spdePartialPow L R k₂ p) := by
  have hcomp : spdePartialPow L R (k₁ + k₂) = spdePartialPow L R k₁ * spdePartialPow L R k₂ := by
    simp only [spdePartialPow_eq_noncommProd]
    refine (Finset.noncommProd_congr rfl (fun i _ ↦ by simp [Pi.add_apply, pow_add]) _).trans
      (Finset.noncommProd_mul_distrib _ _ _ _
        (fun i _ j _ _ ↦ Commute.pow_pow (commute_spdePartial i j) _ _))
  exact LinearMap.congr_fun hcomp p

theorem spdePartialPow_spdePartial (L R : Type*) [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) (i : Fin (d + 1)) (p : MvPolynomial (L × CanonWord d) R) :
    spdePartialPow L R k (spdePartial L R i p) = spdePartial L R i (spdePartialPow L R k p) := by
  have h1 := spdePartialPow_add L R k (Pi.single i 1) p
  have h2 := spdePartialPow_add L R (Pi.single i 1) k p
  rw [add_comm k (Pi.single i 1)] at h1
  rw [spdePartialPow_single, Function.iterate_one] at h1 h2
  exact h1.symm.trans h2

theorem spdeNorm_of_mem_support_spdePartialPow {L R : Type*} [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdePartialPow L R k (MvPolynomial.monomial β a)).support) :
    spdeNorm γ = spdeNorm β := by
  rw [spdePartialPow_eq_noncommProd] at hγ
  exact Int.ofNat.inj <| by
    simpa using support_noncommProd_pow_invariant (fun i ↦ (spdePartial L R i).toLinearMap) k
      (fun δ ↦ (spdeNorm δ : ℤ)) 0
      (fun i _ _ _ h ↦ by
        simp only [sub_zero]; exact congrArg (Nat.cast : ℕ → ℤ)
          (spdeNorm_of_mem_support_spdePartial i h))
      Finset.univ _ hγ

theorem spdeFertility_of_mem_support_spdePartialPow {L R : Type*} [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdePartialPow L R k (MvPolynomial.monomial β a)).support) :
    spdeFertility γ = spdeFertility β := by
  rw [spdePartialPow_eq_noncommProd] at hγ
  simpa using support_noncommProd_pow_invariant (fun i ↦ (spdePartial L R i).toLinearMap) k
    spdeFertility 0
    (fun i _ _ _ h ↦ by simpa using spdeFertility_of_mem_support_spdePartial i h)
    Finset.univ _ hγ

/-- Multi-index binomial coefficient `\binom{u}{l} = \prod_{i=0}^d \binom{u_i}{l_i}`. -/
def multiBinom {d : ℕ} (u l : Fin (d + 1) → ℕ) : ℕ :=
  ∏ i : Fin (d + 1), (u i).choose (l i)

theorem multiBinom_def {d : ℕ} (u l : Fin (d + 1) → ℕ) :
    multiBinom u l = ∏ i : Fin (d + 1), (u i).choose (l i) := rfl

@[simp, grind =] theorem multiBinom_zero_right {d : ℕ} (u : Fin (d + 1) → ℕ) :
    multiBinom u 0 = 1 := by simp [multiBinom_def]

theorem multiBinom_eq_zero_of_not_le {d : ℕ} {u l : Fin (d + 1) → ℕ} (h : ¬ l ≤ u) :
    multiBinom u l = 0 := by
  rw [Pi.le_def] at h; push Not at h; obtain ⟨i, hi⟩ := h
  rw [multiBinom_def]; exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt hi)

/-- Finite coordinate box `{l | l ≤ u ∧ l ≤ n}` indexing Leibniz shifts in `D^{(\mathbf{n})}`. -/
def shiftSet {d : ℕ} (u n : Fin (d + 1) → ℕ) : Finset (Fin (d + 1) → ℕ) :=
  Fintype.piFinset fun i ↦ Finset.range (min (u i) (n i) + 1)

theorem shiftSet_def {d : ℕ} (u n : Fin (d + 1) → ℕ) :
    shiftSet u n = Fintype.piFinset fun i ↦ Finset.range (min (u i) (n i) + 1) := rfl

@[simp, grind =] theorem mem_shiftSet_iff {d : ℕ} {u n l : Fin (d + 1) → ℕ} :
    l ∈ shiftSet u n ↔ l ≤ u ∧ l ≤ n := by
  simp only [shiftSet_def, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff, le_min_iff,
    Pi.le_def]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩, fun h i ↦ ⟨h.1 i, h.2 i⟩⟩

@[simp, grind =] theorem shiftSet_zero_left {d : ℕ} (n : Fin (d + 1) → ℕ) :
    shiftSet 0 n = {0} := by
  ext l; simp only [mem_shiftSet_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ le_antisymm h.1 fun _ ↦ Nat.zero_le _,
    fun h ↦ ⟨h ▸ le_rfl, h ▸ fun _ ↦ Nat.zero_le _⟩⟩

/-- Value of `D^{(\mathbf{n})}` on a single canonical generator `z_{(l, u v)}`. -/
noncomputable def spdeDerivVar (L R : Type*) [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (x : L × CanonWord d) : MvPolynomial (L × CanonWord d) R :=
  ∑ l ∈ shiftSet x.2.1 n, (multiBinom x.2.1 l : R) •
    MvPolynomial.X (x.1, (x.2.1 - l, x.2.2 + Finsupp.single (n - l) 1))

theorem spdeDerivVar_def (L R : Type*) [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (x : L × CanonWord d) :
    spdeDerivVar L R n x = ∑ l ∈ shiftSet x.2.1 n, (multiBinom x.2.1 l : R) •
      MvPolynomial.X (x.1, (x.2.1 - l, x.2.2 + Finsupp.single (n - l) 1)) := rfl

/-- Multi-index derivation `D^{(\mathbf{n})}` on `MvPolynomial (L × CanonWord d) R`. -/
noncomputable def spdeDeriv (L R : Type*) [CommSemiring R] {d : ℕ} (n : Fin (d + 1) → ℕ) :
    Derivation R (MvPolynomial (L × CanonWord d) R) (MvPolynomial (L × CanonWord d) R) :=
  MvPolynomial.mkDerivation R (spdeDerivVar L R n)

theorem spdeDeriv_def (L R : Type*) [CommSemiring R] {d : ℕ} (n : Fin (d + 1) → ℕ) :
    spdeDeriv L R n = MvPolynomial.mkDerivation R (spdeDerivVar L R n) := rfl

@[simp, grind =] theorem spdeDeriv_X (L R : Type*) [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (x : L × CanonWord d) :
    spdeDeriv L R n (MvPolynomial.X x) = ∑ l ∈ shiftSet x.2.1 n, (multiBinom x.2.1 l : R) •
      MvPolynomial.X (x.1, (x.2.1 - l, x.2.2 + Finsupp.single (n - l) 1)) := by
  rw [spdeDeriv_def, MvPolynomial.mkDerivation_X, spdeDerivVar_def]

private lemma multiBinom_add_single {d : ℕ} (u k : Fin (d + 1) → ℕ) (i : Fin (d + 1)) :
    multiBinom (u + Pi.single i 1) k =
      multiBinom u k + if 0 < k i then multiBinom u (k - Pi.single i 1) else 0 := by
  classical
  let e : Fin (d + 1) → ℕ := Pi.single i 1
  have her : ∏ j ∈ Finset.univ.erase i, ((u + e) j).choose (k j) =
      ∏ j ∈ Finset.univ.erase i, (u j).choose (k j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  have hers : ∏ j ∈ Finset.univ.erase i, (u j).choose ((k - e) j) =
      ∏ j ∈ Finset.univ.erase i, (u j).choose (k j) :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  have hL : multiBinom (u + e) k = ((u + e) i).choose (k i) *
      ∏ j ∈ Finset.univ.erase i, ((u + e) j).choose (k j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ((u + e) j).choose (k j))
      (Finset.mem_univ i)).symm
  have hR : multiBinom u k = (u i).choose (k i) * ∏ j ∈ Finset.univ.erase i, (u j).choose (k j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (u j).choose (k j)) (Finset.mem_univ i)).symm
  change multiBinom (u + e) k = _
  rw [hL, hR, her]
  simp only [e, Pi.add_apply, Pi.single_eq_same]
  rcases Nat.eq_zero_or_pos (k i) with hki0 | hkipos
  · simp [hki0]
  · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hkipos.ne'
    have hRs : multiBinom u (k - e) = (u i).choose ((k - e) i) *
        ∏ j ∈ Finset.univ.erase i, (u j).choose ((k - e) j) :=
      (Finset.mul_prod_erase Finset.univ (fun j ↦ (u j).choose ((k - e) j))
        (Finset.mem_univ i)).symm
    simp only [hkipos, ↓reduceIte]; change _ = _ + multiBinom u (k - e)
    rw [hRs, hers]
    simp only [e, Pi.sub_apply, Pi.single_eq_same, hr, Nat.succ_sub_one, Nat.choose_succ_succ,
      add_mul, add_comm]

/-- Commutation expansion of `n_{\mathbf{n}} \cdot \mathrm{canonElem}\, u\, v` in
`SpdeAlg R d`. -/
theorem genN_mul_canonElem_eq_sum {R : Type*} [CommRing R] {d : ℕ}
    (n u : Fin (d + 1) → ℕ) (v : (Fin (d + 1) → ℕ) →₀ ℕ) :
    (genN n : SpdeAlg R d) * canonElem u v =
      ∑ l ∈ shiftSet u n,
        (multiBinom u l : R) • canonElem (u - l) (v + Finsupp.single (n - l) 1) := by
  classical
  have hind : ∀ s : ℕ, ∀ m u : Fin (d + 1) → ℕ, (∑ i : Fin (d + 1), u i) = s →
      (genN m : SpdeAlg R d) * canonElem u v =
        ∑ l ∈ shiftSet u m,
          (multiBinom u l : R) • canonElem (u - l) (v + Finsupp.single (m - l) 1) := by
    intro s; induction s with
    | zero =>
      intro m u hu
      have hu0 : u = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
        (hu ▸ Finset.single_le_sum (f := u) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      subst hu0
      have hcomm : (genN m : SpdeAlg R d) * prodN v = prodN v * genN m :=
        (Finset.noncommProd_commute _ _ _ _ fun m' _ ↦
          Commute.pow_right (genN_comm m m') (v m')).eq
      have hpb : (prodB (0 : Fin (d + 1) → ℕ) : SpdeAlg R d) = 1 :=
        (Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ ↦ by simp).trans (one_pow _)
      rw [canonElem_eq_noncommProd, hpb, one_mul, hcomm, ← one_mul (prodN v), ← hpb,
        ← canonElem_eq_noncommProd, canonElem_mul_genN]
      simp only [shiftSet_zero_left, Finset.sum_singleton, multiBinom_zero_right, Nat.cast_one,
        one_smul]
      congr 1
    | succ s ih =>
      intro m u hu
      obtain ⟨i, hi⟩ : ∃ i : Fin (d + 1), 0 < u i := by
        by_contra hnone; push Not at hnone
        have := Finset.sum_eq_zero (s := Finset.univ) (f := u) fun i _ ↦
          Nat.eq_zero_of_le_zero (hnone i)
        omega
      let u' : Fin (d + 1) → ℕ := u - Pi.single i 1
      have hu'_add : u' + Pi.single i 1 = u := by
        ext j; by_cases hj : j = i
        · subst hj; simp only [u', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [u', hj]
      have hsum_u' : (∑ j : Fin (d + 1), u' j) = s := by
        have h1 := Finset.add_sum_erase Finset.univ u' (Finset.mem_univ i)
        have h2 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ i)
        have h3 : ∑ j ∈ Finset.univ.erase i, u' j = ∑ j ∈ Finset.univ.erase i, u j :=
          Finset.sum_congr rfl fun j hj ↦ by simp [u', Finset.ne_of_mem_erase hj]
        have hi' : u' i + 1 = u i := by simp only [u', Pi.sub_apply, Pi.single_eq_same]; omega
        omega
      rw [show (canonElem u v : SpdeAlg R d) = genB i * canonElem u' v from by
        rw [genB_mul_canonElem, hu'_add], ← mul_assoc, genN_mul_genB, add_mul, mul_assoc]
      have hterm1 : (genB i : SpdeAlg R d) * ((genN m : SpdeAlg R d) * canonElem u' v) =
          ∑ k ∈ shiftSet u m,
            (multiBinom u' k : R) • canonElem (u - k) (v + Finsupp.single (m - k) 1) := by
        rw [ih m u' hsum_u', Finset.mul_sum]
        have hcongr : (∑ l ∈ shiftSet u' m, (genB i : SpdeAlg R d) *
              ((multiBinom u' l : R) • canonElem (u' - l) (v + Finsupp.single (m - l) 1))) =
            ∑ l ∈ shiftSet u' m,
              (multiBinom u' l : R) • canonElem (u - l) (v + Finsupp.single (m - l) 1) := by
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [mul_smul_comm, genB_mul_canonElem, show u' - l + Pi.single i 1 = u - l from by
            ext j; by_cases hj : j = i
            · rw [hj]; have hli := (mem_shiftSet_iff.mp hl).1 i
              simp only [u', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hli ⊢; omega
            · simp [u', hj]]
        rw [hcongr]
        refine Finset.sum_subset (fun k hk ↦ mem_shiftSet_iff.mpr
            ⟨(mem_shiftSet_iff.mp hk).1.trans (hu'_add ▸ le_self_add),
              (mem_shiftSet_iff.mp hk).2⟩) fun k hk hkn ↦ ?_
        rw [multiBinom_eq_zero_of_not_le fun h ↦ hkn (mem_shiftSet_iff.mpr
          ⟨h, (mem_shiftSet_iff.mp hk).2⟩), Nat.cast_zero, zero_smul]
      have hterm2 :
          ((if 0 < m i then (genN (m - Pi.single i 1) : SpdeAlg R d) else 0) * canonElem u' v) =
            ∑ k ∈ shiftSet u m,
              (if 0 < k i then (multiBinom u' (k - Pi.single i 1) : R) else 0) •
                canonElem (u - k) (v + Finsupp.single (m - k) 1) := by
        by_cases hmi : 0 < m i
        · simp only [hmi, ↓reduceIte]; rw [ih (m - Pi.single i 1) u' hsum_u']
          rw [show (∑ k ∈ shiftSet u m,
                (if 0 < k i then (multiBinom u' (k - Pi.single i 1) : R) else 0) •
                  canonElem (u - k) (v + Finsupp.single (m - k) 1)) =
              ∑ k ∈ (shiftSet u m).filter fun k ↦ 0 < k i,
                (multiBinom u' (k - Pi.single i 1) : R) •
                  canonElem (u - k) (v + Finsupp.single (m - k) 1) from by
            rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _ ↦ by
              by_cases hki : 0 < k i <;> simp [hki]]
          refine Finset.sum_nbij (fun l ↦ l + Pi.single i 1) (fun l hl ↦ ?_)
            (fun _ _ _ _ h ↦ add_right_cancel h) (fun k hk ↦ ?_) (fun l _ ↦ ?_)
          · rw [mem_shiftSet_iff] at hl
            simp only [Finset.mem_filter, mem_shiftSet_iff, Pi.add_apply, Pi.single_eq_same]
            refine ⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, by omega⟩
            · by_cases hj : j = i
              · rw [hj]; have hli := hl.1 i
                simp only [u', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hli ⊢; omega
              · have := hl.1 j; simpa [u', hj] using this
            · by_cases hj : j = i
              · rw [hj]; have hli := hl.2 i
                simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hli ⊢; omega
              · have := hl.2 j; simpa [hj] using this
          · simp only [Finset.mem_coe, Finset.mem_filter, mem_shiftSet_iff] at hk
            refine ⟨k - Pi.single i 1, mem_shiftSet_iff.mpr ⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
            · by_cases hj : j = i
              · rw [hj]; have hki := hk.1.1 i
                simp only [u', Pi.sub_apply, Pi.single_eq_same] at hki ⊢; omega
              · simpa [u', hj] using hk.1.1 j
            · by_cases hj : j = i
              · rw [hj]; have hki := hk.1.2 i
                simp only [Pi.sub_apply, Pi.single_eq_same] at hki ⊢; omega
              · simpa [hj] using hk.1.2 j
            · ext j; by_cases hj : j = i
              · rw [hj]; have hki := hk.2
                simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
              · simp [hj]
          · rw [show (l + Pi.single i 1) - Pi.single i 1 = l from funext fun j ↦ by simp,
              show u' - l = u - (l + Pi.single i 1) from by
                ext j; by_cases hj : j = i
                · rw [hj]; simp only [u', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
                · simp [u', hj],
              show m - Pi.single i 1 - l = m - (l + Pi.single i 1) from by
                ext j; by_cases hj : j = i
                · rw [hj]; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
                · simp [hj]]
        · simp only [hmi, ↓reduceIte, zero_mul]; symm
          exact Finset.sum_eq_zero fun k hk ↦ by
            have hk0 : k i = 0 := Nat.eq_zero_of_le_zero
              ((mem_shiftSet_iff.mp hk).2 i |>.trans (Nat.eq_zero_of_not_pos hmi).le)
            simp [hk0]
      rw [hterm1, hterm2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← add_smul, ← hu'_add, multiBinom_add_single]
      by_cases hki : 0 < k i <;> simp [hki]
  exact hind (∑ i : Fin (d + 1), u i) n u rfl

theorem spdeDeriv_spdeVar {L R : Type*} [CommRing R] {d : ℕ} (n : Fin (d + 1) → ℕ) (l : L)
    (w : SpdeAlg R d) :
    spdeDeriv L R n (spdeVar l w) = spdeVar l ((genN n : SpdeAlg R d) * w) := by
  have hL : ((spdeDeriv L R n).toLinearMap.comp (spdeVar l : SpdeAlg R d →ₗ[R] _)) =
      (spdeVar l).comp (LinearMap.mulLeft R (genN n : SpdeAlg R d)) := by
    apply (spdeBasis R d).ext; intro ⟨u, v⟩
    simp only [LinearMap.comp_apply, Derivation.coeFn_coe, spdeBasis_apply, spdeVar_canonElem,
      spdeDeriv_X, LinearMap.mulLeft_apply, genN_mul_canonElem_eq_sum, map_sum, map_smul]
  exact LinearMap.congr_fun hL w

private lemma map_spdePartial {L R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] {d : ℕ}
    (φ : R₁ →+* R₂) (i : Fin (d + 1)) (p : MvPolynomial (L × CanonWord d) R₁) :
    spdePartial L R₂ i (MvPolynomial.map φ p) = MvPolynomial.map φ (spdePartial L R₁ i p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [MvPolynomial.derivation_C]
  | add _ _ ihp ihq => simp [map_add, ihp, ihq]
  | mul_X _ _ ihp => simp [Derivation.leibniz, ihp, spdePartial_X]

private lemma map_spdeDeriv {L R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂] {d : ℕ}
    (φ : R₁ →+* R₂) (n : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) R₁) :
    spdeDeriv L R₂ n (MvPolynomial.map φ p) = MvPolynomial.map φ (spdeDeriv L R₁ n p) := by
  induction p using MvPolynomial.induction_on with
  | C _ => simp [MvPolynomial.derivation_C]
  | add _ _ ihp ihq => simp [map_add, ihp, ihq]
  | mul_X _ _ ihp =>
    simp only [map_mul, MvPolynomial.map_X, Derivation.leibniz, smul_eq_mul, ihp, map_add]
    congr 1; simp only [spdeDeriv_X, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, map_natCast,
      MvPolynomial.map_X]

theorem spdeDeriv_comm (L R : Type*) [CommSemiring R] {d : ℕ}
    (m n : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) R) :
    spdeDeriv L R m (spdeDeriv L R n p) = spdeDeriv L R n (spdeDeriv L R m p) := by
  refine derivation_comm_of_X (spdeDeriv L R m) (spdeDeriv L R n) (fun x ↦ ?_) p
  have hZ : spdeDeriv L ℤ m (spdeDeriv L ℤ n (MvPolynomial.X x)) =
      spdeDeriv L ℤ n (spdeDeriv L ℤ m (MvPolynomial.X x)) := by
    rw [← spdeVar_canonElem (R := ℤ) x.1 x.2.1 x.2.2,
      spdeDeriv_spdeVar, spdeDeriv_spdeVar, spdeDeriv_spdeVar, spdeDeriv_spdeVar,
      ← mul_assoc, genN_comm m n, mul_assoc]
  have hN : spdeDeriv L ℕ m (spdeDeriv L ℕ n (MvPolynomial.X x)) =
      spdeDeriv L ℕ n (spdeDeriv L ℕ m (MvPolynomial.X x)) := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa only [← map_spdeDeriv, MvPolynomial.map_X] using hZ
  simpa only [← map_spdeDeriv, MvPolynomial.map_X] using
    congrArg (MvPolynomial.map (Nat.castRingHom R)) hN

theorem spdeDeriv_spdePartial (L R : Type*) [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (i : Fin (d + 1)) (p : MvPolynomial (L × CanonWord d) R) :
    spdeDeriv L R n (spdePartial L R i p) =
      spdePartial L R i (spdeDeriv L R n p) +
        if 0 < n i then spdeDeriv L R (n - Pi.single i 1) p else 0 := by
  have hX : ∀ x : L × CanonWord d,
      spdeDeriv L R n (spdePartial L R i (MvPolynomial.X x)) =
        spdePartial L R i (spdeDeriv L R n (MvPolynomial.X x)) +
          if 0 < n i then spdeDeriv L R (n - Pi.single i 1) (MvPolynomial.X x) else 0 := by
    intro x
    have hZ : spdeDeriv L ℤ n (spdePartial L ℤ i (MvPolynomial.X x)) =
        spdePartial L ℤ i (spdeDeriv L ℤ n (MvPolynomial.X x)) +
          if 0 < n i then spdeDeriv L ℤ (n - Pi.single i 1) (MvPolynomial.X x) else 0 := by
      rw [← spdeVar_canonElem (R := ℤ) x.1 x.2.1 x.2.2, spdePartial_spdeVar, spdeDeriv_spdeVar,
        spdeDeriv_spdeVar, spdePartial_spdeVar, ← mul_assoc, genN_mul_genB]
      by_cases hni : 0 < n i
      · simp only [hni, ↓reduceIte, add_mul, map_add, mul_assoc, spdeDeriv_spdeVar]
      · simp [hni, mul_assoc]
    have hN : spdeDeriv L ℕ n (spdePartial L ℕ i (MvPolynomial.X x)) =
        spdePartial L ℕ i (spdeDeriv L ℕ n (MvPolynomial.X x)) +
          if 0 < n i then spdeDeriv L ℕ (n - Pi.single i 1) (MvPolynomial.X x) else 0 := by
      apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
      simpa only [← map_spdeDeriv, ← map_spdePartial, map_add, apply_ite (MvPolynomial.map _),
        map_zero, MvPolynomial.map_X] using hZ
    simpa only [← map_spdeDeriv, ← map_spdePartial, map_add, apply_ite (MvPolynomial.map _),
      map_zero, MvPolynomial.map_X] using congrArg (MvPolynomial.map (Nat.castRingHom R)) hN
  by_cases hni : 0 < n i
  · simp only [hni, ↓reduceIte]
    exact derivation_comm_add_of_X _ _ _ (fun x ↦ by simpa [hni] using hX x) p
  · simp only [hni, ↓reduceIte, add_zero]
    exact derivation_comm_of_X _ _ (fun x ↦ by simpa [hni] using hX x) p

theorem spdeDeriv_monomial_eq_sum_elementaryShift (L R : Type*) [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (β : (L × CanonWord d) →₀ ℕ) (a : R) :
    spdeDeriv L R n (MvPolynomial.monomial β a) =
      ∑ x ∈ β.support, ∑ l ∈ shiftSet x.2.1 n,
        (multiBinom x.2.1 l : R) • MvPolynomial.elementaryShift x
          (x.1, (x.2.1 - l, x.2.2 + Finsupp.single (n - l) 1)) (MvPolynomial.monomial β a) := by
  rw [spdeDeriv_def, MvPolynomial.mkDerivation_monomial, Finsupp.sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxpos : 0 < β x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [spdeDerivVar_def, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [MvPolynomial.elementaryShift_monomial]
  simp only [hxpos, ↓reduceIte, MvPolynomial.smul_eq_C_mul, smul_eq_mul,
    MvPolynomial.C_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  congr 1; ring

theorem spdeNorm_of_mem_support_spdeDeriv {L R : Type*} [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeDeriv L R n (MvPolynomial.monomial β a)).support) :
    spdeNorm γ = spdeNorm β := by
  classical
  rw [spdeDeriv_monomial_eq_sum_elementaryShift] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  obtain ⟨l, _, hγl⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγx)
  have hxpos : 0 < β x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.elementaryShift_monomial] at hγl
  simp only [hxpos, ↓reduceIte, MvPolynomial.C_mul_monomial] at hγl
  exact (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγl)) ▸
    spdeNorm_sub_single_add hxpos

theorem spdeFertility_of_mem_support_spdeDeriv {L R : Type*} [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeDeriv L R n (MvPolynomial.monomial β a)).support) :
    spdeFertility γ = spdeFertility β - 1 := by
  classical
  rw [spdeDeriv_monomial_eq_sum_elementaryShift] at hγ
  obtain ⟨x, hx, hγx⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγ)
  obtain ⟨l, _, hγl⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hγx)
  have hxpos : 0 < β x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.elementaryShift_monomial] at hγl
  simp only [hxpos, ↓reduceIte, MvPolynomial.C_mul_monomial] at hγl
  rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hγl)]
  exact spdeFertility_sub_single_add_of_eq hxpos (δ := 1) (by
    change (canonLength (x.2.1 - l, x.2.2 + Finsupp.single (n - l) 1) : ℤ) =
      (canonLength x.2 : ℤ) + 1
    rw [canonLength_add_single_n]; push_cast; rfl)

/-- Grafting product `p \triangleright_{\mathbf{n}} q = p \cdot D^{(\mathbf{n})}(q)`. -/
noncomputable def spdeNovikovMul {L R : Type*} [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (p q : MvPolynomial (L × CanonWord d) R) :
    MvPolynomial (L × CanonWord d) R := p * spdeDeriv L R n q

theorem spdeNovikovMul_def {L R : Type*} [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (p q : MvPolynomial (L × CanonWord d) R) :
    spdeNovikovMul n p q = p * spdeDeriv L R n q := rfl

@[simp, grind =] theorem spdeNovikovMul_zero_left {L R : Type*} [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (q : MvPolynomial (L × CanonWord d) R) :
    spdeNovikovMul n 0 q = 0 := by simp [spdeNovikovMul_def]

@[simp, grind =] theorem spdeNovikovMul_zero_right {L R : Type*} [CommSemiring R] {d : ℕ}
    (n : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) R) :
    spdeNovikovMul n p 0 = 0 := by simp [spdeNovikovMul_def]

theorem commute_spdeDeriv {L R : Type*} [CommSemiring R] {d : ℕ} (m₁ m₂ : Fin (d + 1) → ℕ) :
    Commute (spdeDeriv L R m₁).toLinearMap (spdeDeriv L R m₂).toLinearMap :=
  LinearMap.ext fun p ↦ spdeDeriv_comm L R m₁ m₂ p

/-- Differential operator `D^w = \partial^{w.1} \circ \prod_{m} (D^{(m)})^{w.2(m)}`. -/
noncomputable def spdeWordOp (L R : Type*) [CommSemiring R] {d : ℕ} (w : CanonWord d) :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R :=
  (spdePartialPow L R w.1).comp
    (w.2.support.noncommProd (fun m ↦ (spdeDeriv L R m).toLinearMap ^ w.2 m)
      fun m₁ _ m₂ _ _ ↦ Commute.pow_pow (commute_spdeDeriv m₁ m₂) _ _)

theorem spdeWordOp_def (L R : Type*) [CommSemiring R] {d : ℕ} (w : CanonWord d) :
    spdeWordOp L R w = (spdePartialPow L R w.1).comp
      (w.2.support.noncommProd (fun m ↦ (spdeDeriv L R m).toLinearMap ^ w.2 m)
        fun m₁ _ m₂ _ _ ↦ Commute.pow_pow (commute_spdeDeriv m₁ m₂) _ _) := rfl

@[simp, grind =] theorem spdeWordOp_zero (L R : Type*) [CommSemiring R] {d : ℕ}
    (p : MvPolynomial (L × CanonWord d) R) : spdeWordOp L R 0 p = p := by
  rw [spdeWordOp_def]; simp

@[simp, grind =] theorem spdeWordOp_single_b (L R : Type*) [CommSemiring R] {d : ℕ}
    (i : Fin (d + 1)) (p : MvPolynomial (L × CanonWord d) R) :
    spdeWordOp L R (Pi.single i 1, 0) p = spdePartial L R i p := by
  rw [spdeWordOp_def]; simp

@[simp, grind =] theorem spdeWordOp_single_n (L R : Type*) [CommSemiring R] {d : ℕ}
    (m : Fin (d + 1) → ℕ) (p : MvPolynomial (L × CanonWord d) R) :
    spdeWordOp L R (0, Finsupp.single m 1) p = spdeDeriv L R m p := by
  rw [spdeWordOp_def, LinearMap.comp_apply, spdePartialPow_zero]
  have hs : (Finsupp.single m (1 : ℕ)).support = {m} := Finsupp.support_single m one_ne_zero
  have hc : Set.Pairwise ↑(Finsupp.single m (1 : ℕ)).support
      (Function.onFun Commute
        fun m' ↦ (spdeDeriv L R m').toLinearMap ^ (Finsupp.single m (1 : ℕ)) m') :=
    fun m₁ _ m₂ _ _ ↦ Commute.pow_pow (commute_spdeDeriv m₁ m₂) _ _
  have hprod := (Finset.noncommProd_congr hs (fun _ _ ↦ rfl) hc).trans
    (Finset.noncommProd_singleton m
      fun m' ↦ (spdeDeriv L R m').toLinearMap ^ (Finsupp.single m (1 : ℕ)) m')
  change ((Finsupp.single m (1 : ℕ)).support.noncommProd _ hc) p = _
  rw [hprod, Finsupp.single_eq_same, pow_one]; rfl

theorem spdeNorm_of_mem_support_spdeWordOp {L R : Type*} [CommSemiring R] {d : ℕ}
    (w : CanonWord d) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeWordOp L R w (MvPolynomial.monomial β a)).support) :
    spdeNorm γ = spdeNorm β := by
  rw [spdeWordOp_def, LinearMap.comp_apply] at hγ
  obtain ⟨δ, hδ, hγδ⟩ := mem_support_linearMap_comp (spdePartialPow L R w.1) hγ
  exact (spdeNorm_of_mem_support_spdePartialPow w.1 hγδ).trans <| Int.ofNat.inj <| by
    simpa using support_noncommProd_pow_invariant (fun m ↦ (spdeDeriv L R m).toLinearMap) w.2
      (fun ε ↦ (spdeNorm ε : ℤ)) 0
      (fun m _ _ _ h ↦ by
        simp only [sub_zero]; exact congrArg (Nat.cast : ℕ → ℤ)
          (spdeNorm_of_mem_support_spdeDeriv m h))
      w.2.support _ hδ

theorem spdeFertility_of_mem_support_spdeWordOp {L R : Type*} [CommSemiring R] {d : ℕ}
    (w : CanonWord d) {β γ : (L × CanonWord d) →₀ ℕ} {a : R}
    (hγ : γ ∈ (spdeWordOp L R w (MvPolynomial.monomial β a)).support) :
    spdeFertility γ = spdeFertility β - (canonLength w : ℤ) := by
  rw [spdeWordOp_def, LinearMap.comp_apply] at hγ
  obtain ⟨δ, hδ, hγδ⟩ := mem_support_linearMap_comp (spdePartialPow L R w.1) hγ
  rw [spdeFertility_of_mem_support_spdePartialPow w.1 hγδ, support_noncommProd_pow_invariant
    (fun m ↦ (spdeDeriv L R m).toLinearMap) w.2 spdeFertility 1
    (fun m _ _ _ h ↦ spdeFertility_of_mem_support_spdeDeriv m h) w.2.support _ hδ,
    canonLength_eq_degree, Finsupp.degree_apply, mul_one]

end Derivations

/-! ### 3. SPDE Forests, Symmetry Factors, and Inner Products -/

section ForestsAndPairings

/-- Variable type for SPDE forests
`\partial^k \tilde{\prod}_j (z^{\beta_j} D^{(\mathbf{n}_j)})^{r_j}`. -/
abbrev SpdeForestVar (L : Type*) (d : ℕ) :=
  Fin (d + 1) ⊕ (SpdePopulated L d × (Fin (d + 1) → ℕ))

/-- Exponent tuple `k : Fin (d + 1) → ℕ` of spatial derivatives `\partial^k` in a forest `f`. -/
def spdeForestK {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) : Fin (d + 1) → ℕ :=
  fun i ↦ f (.inl i)
theorem spdeForestK_def {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestK f = fun i ↦ f (.inl i) := rfl
@[simp, grind =] theorem spdeForestK_zero {L : Type*} {d : ℕ} :
    spdeForestK (0 : SpdeForestVar L d →₀ ℕ) = 0 := rfl
@[simp, grind =] theorem spdeForestK_add {L : Type*} {d : ℕ} (f g : SpdeForestVar L d →₀ ℕ) :
    spdeForestK (f + g) = spdeForestK f + spdeForestK g := rfl

/-- Multiplicity vector of decorated trees `(z^\beta, \mathbf{n})` in a forest `f`. -/
noncomputable def spdeForestTrees {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ :=
  f.comapDomain Sum.inr Sum.inr_injective.injOn
theorem spdeForestTrees_def {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestTrees f = f.comapDomain Sum.inr Sum.inr_injective.injOn := rfl
@[simp, grind =] theorem spdeForestTrees_zero {L : Type*} {d : ℕ} :
    spdeForestTrees (0 : SpdeForestVar L d →₀ ℕ) = 0 := by simp [spdeForestTrees_def]
@[simp, grind =] theorem spdeForestTrees_add {L : Type*} {d : ℕ} (f g : SpdeForestVar L d →₀ ℕ) :
    spdeForestTrees (f + g) = spdeForestTrees f + spdeForestTrees g :=
  Finsupp.comapDomain_add_of_injective Sum.inr_injective f g

/-- Construct an SPDE forest vector from spatial exponents `k` and tree multiplicities `t`. -/
noncomputable def mkSpdeForest {L : Type*} {d : ℕ} (k : Fin (d + 1) → ℕ)
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) : SpdeForestVar L d →₀ ℕ :=
  (Finsupp.equivFunOnFinite.symm k).mapDomain Sum.inl + t.mapDomain Sum.inr
theorem mkSpdeForest_def {L : Type*} {d : ℕ} (k : Fin (d + 1) → ℕ)
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    mkSpdeForest k t =
      (Finsupp.equivFunOnFinite.symm k).mapDomain Sum.inl + t.mapDomain Sum.inr := rfl

@[simp, grind =] theorem mkSpdeForest_zero {L : Type*} {d : ℕ} :
    mkSpdeForest (L := L) (d := d) 0 0 = 0 := by
  have h0 : Finsupp.equivFunOnFinite.symm (0 : Fin (d + 1) → ℕ) = 0 := by ext; simp
  simp [mkSpdeForest_def, h0]

@[simp, grind =] theorem spdeForestK_mkSpdeForest {L : Type*} {d : ℕ} (k : Fin (d + 1) → ℕ)
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    spdeForestK (mkSpdeForest k t) = k := by
  ext i; rw [spdeForestK_def, mkSpdeForest_def]; dsimp only
  rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply k) i

@[simp, grind =] theorem spdeForestTrees_mkSpdeForest {L : Type*} {d : ℕ} (k : Fin (d + 1) → ℕ)
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    spdeForestTrees (mkSpdeForest k t) = t := by
  ext p
  rw [spdeForestTrees_def, Finsupp.comapDomain_apply, mkSpdeForest_def, Finsupp.add_apply,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp),
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective, zero_add]

@[simp, grind =] theorem mkSpdeForest_spdeForestK_spdeForestTrees {L : Type*} {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) : mkSpdeForest (spdeForestK f) (spdeForestTrees f) = f := by
  ext x; rw [mkSpdeForest_def, Finsupp.add_apply]
  rcases x with i | p
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
      Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]
    exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (spdeForestK f)) i
  · rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective, spdeForestTrees_def,
      Finsupp.comapDomain_apply]

theorem mkSpdeForest_add {L : Type*} {d : ℕ} (k₁ k₂ : Fin (d + 1) → ℕ)
    (t₁ t₂ : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    mkSpdeForest (k₁ + k₂) (t₁ + t₂) = mkSpdeForest k₁ t₁ + mkSpdeForest k₂ t₂ := by
  have hk : Finsupp.equivFunOnFinite.symm (k₁ + k₂) =
      Finsupp.equivFunOnFinite.symm k₁ + Finsupp.equivFunOnFinite.symm k₂ := by ext; simp
  rw [mkSpdeForest_def, mkSpdeForest_def, mkSpdeForest_def, hk, Finsupp.mapDomain_add,
    Finsupp.mapDomain_add, add_add_add_comm]

/-- Sum `\sum_j r_j \beta_j` of the populated multi-indices occurring in a forest `f`. -/
noncomputable def spdeForestSum {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    (L × CanonWord d) →₀ ℕ := (spdeForestTrees f).sum fun p r ↦ r • p.1.1
theorem spdeForestSum_def {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestSum f = (spdeForestTrees f).sum fun p r ↦ r • p.1.1 := rfl
@[simp, grind =] theorem spdeForestSum_zero {L : Type*} {d : ℕ} :
    spdeForestSum (0 : SpdeForestVar L d →₀ ℕ) = 0 := by simp [spdeForestSum_def]
@[simp, grind =] theorem spdeForestSum_add {L : Type*} {d : ℕ} (f g : SpdeForestVar L d →₀ ℕ) :
    spdeForestSum (f + g) = spdeForestSum f + spdeForestSum g := by
  rw [spdeForestSum_def, spdeForestSum_def, spdeForestSum_def, spdeForestTrees_add]
  exact Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Number of decorated trees in an SPDE forest `f`. -/
noncomputable def spdeForestLength {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) : ℕ :=
  (spdeForestTrees f).degree
theorem spdeForestLength_def {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestLength f = (spdeForestTrees f).degree := rfl

/-- Total multi-index norm `\sum_j r_j |\beta_j|` of an SPDE forest `f`. -/
noncomputable def spdeForestNorm {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) : ℕ :=
  (spdeForestTrees f).sum fun p r ↦ r * spdeNorm p.1.1
theorem spdeForestNorm_def {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestNorm f = (spdeForestTrees f).sum fun p r ↦ r * spdeNorm p.1.1 := rfl

@[simp, grind =] theorem spdeNorm_spdeForestSum {L : Type*} {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) : spdeNorm (spdeForestSum f) = spdeForestNorm f := by
  rw [spdeForestSum_def, spdeForestNorm_def, Finsupp.sum, Finsupp.sum, spdeNorm_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  generalize (spdeForestTrees f) p = r
  induction r with
  | zero => simp
  | succ r ih => rw [succ_nsmul, spdeNorm_add, ih]; ring

@[simp, grind =] theorem spdeFertility_spdeForestSum {L : Type*} {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) :
    spdeFertility (spdeForestSum f) = (spdeForestLength f : ℤ) := by
  rw [spdeForestSum_def, spdeForestLength_def, Finsupp.degree_apply, Finsupp.sum,
    spdeFertility_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  generalize (spdeForestTrees f) p = r
  induction r with
  | zero => simp
  | succ r ih =>
    rw [succ_nsmul, spdeFertility_add, ih, (isSpdePopulated_iff p.1.1).mp p.1.2]; push_cast; ring

/-- Canonical monic basis monomial `monomial f 1` in `MvPolynomial (SpdeForestVar L d) R`. -/
noncomputable def spdeForestBasis {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) : MvPolynomial (SpdeForestVar L d) R :=
  MvPolynomial.monomial f 1
theorem spdeForestBasis_def {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) :
    (spdeForestBasis f : MvPolynomial (SpdeForestVar L d) R) = MvPolynomial.monomial f 1 := rfl
@[simp, grind =] theorem spdeForestBasis_zero {L R : Type*} [CommSemiring R] {d : ℕ} :
    (spdeForestBasis 0 : MvPolynomial (SpdeForestVar L d) R) = 1 := by
  rw [spdeForestBasis_def, MvPolynomial.monomial_zero']; rfl
@[simp, grind =] theorem spdeForestBasis_mul {L R : Type*} [CommSemiring R] {d : ℕ}
    (f g : SpdeForestVar L d →₀ ℕ) :
    (spdeForestBasis f : MvPolynomial (SpdeForestVar L d) R) * spdeForestBasis g =
      spdeForestBasis (f + g) := by
  rw [spdeForestBasis_def, spdeForestBasis_def, spdeForestBasis_def,
    MvPolynomial.monomial_mul_monomial, one_mul]

/-- Multi-index factorial `k! = \prod_{i=0}^d k_i!`. -/
def multiFactorial {d : ℕ} (k : Fin (d + 1) → ℕ) : ℕ := ∏ i : Fin (d + 1), (k i).factorial
theorem multiFactorial_def {d : ℕ} (k : Fin (d + 1) → ℕ) :
    multiFactorial k = ∏ i : Fin (d + 1), (k i).factorial := rfl
@[simp, grind =] theorem multiFactorial_zero {d : ℕ} :
    multiFactorial (0 : Fin (d + 1) → ℕ) = 1 := by simp [multiFactorial_def]
theorem multiFactorial_pos {d : ℕ} (k : Fin (d + 1) → ℕ) : 0 < multiFactorial k :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
theorem multiFactorial_ne_zero {d : ℕ} (k : Fin (d + 1) → ℕ) : multiFactorial k ≠ 0 :=
  (multiFactorial_pos k).ne'

@[simp, grind =] theorem multiFactorial_add_single {d : ℕ} (k : Fin (d + 1) → ℕ)
    (i : Fin (d + 1)) :
    multiFactorial (k + Pi.single i 1) = (k i + 1) * multiFactorial k := by
  let e : Fin (d + 1) → ℕ := Pi.single i 1
  have her : ∏ j ∈ Finset.univ.erase i, ((k + e) j).factorial =
      ∏ j ∈ Finset.univ.erase i, (k j).factorial :=
    Finset.prod_congr rfl fun j hj ↦ by
      simp [e, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  have hL : multiFactorial (k + e) = ((k + e) i).factorial *
      ∏ j ∈ Finset.univ.erase i, ((k + e) j).factorial :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ ((k + e) j).factorial) (Finset.mem_univ i)).symm
  have hR : multiFactorial k = (k i).factorial * ∏ j ∈ Finset.univ.erase i, (k j).factorial :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (k j).factorial) (Finset.mem_univ i)).symm
  change multiFactorial (k + e) = _
  rw [hL, hR, her]
  simp [e, Nat.factorial_succ, mul_assoc]

/-- Symmetry factor `w! = u! \prod_{\mathbf{n}} v(\mathbf{n})!` of `w = (u, v) : CanonWord d`. -/
def wordSym {d : ℕ} (c : CanonWord d) : ℕ :=
  multiFactorial c.1 * MvPolynomial.degreeFactorialProd c.2
theorem wordSym_def {d : ℕ} (c : CanonWord d) :
    wordSym c = multiFactorial c.1 * MvPolynomial.degreeFactorialProd c.2 := rfl
@[simp, grind =] theorem wordSym_zero {d : ℕ} : wordSym (0 : CanonWord d) = 1 := by
  simp [wordSym_def]
theorem wordSym_pos {d : ℕ} (c : CanonWord d) : 0 < wordSym c :=
  mul_pos (multiFactorial_pos c.1) (MvPolynomial.degreeFactorialProd_pos c.2)
theorem wordSym_ne_zero {d : ℕ} (c : CanonWord d) : wordSym c ≠ 0 := (wordSym_pos c).ne'
@[simp, grind =] theorem wordSym_add_single_b {d : ℕ} (u : Fin (d + 1) → ℕ)
    (v : (Fin (d + 1) → ℕ) →₀ ℕ) (i : Fin (d + 1)) :
    wordSym (u + Pi.single i 1, v) = (u i + 1) * wordSym (u, v) := by
  rw [wordSym_def, wordSym_def, multiFactorial_add_single, mul_assoc]
@[simp, grind =] theorem wordSym_add_single_n {d : ℕ} (u : Fin (d + 1) → ℕ)
    (v : (Fin (d + 1) → ℕ) →₀ ℕ) (m : Fin (d + 1) → ℕ) :
    wordSym (u, v + Finsupp.single m 1) = (v m + 1) * wordSym (u, v) := by
  rw [wordSym_def, wordSym_def, MvPolynomial.degreeFactorialProd_add_single, mul_left_comm]

/-- Symmetry factor `S(z^\beta) = \prod_{(\mathfrak{l}, w)} (w!)^{\beta(\mathfrak{l}, w)}`. -/
def spdeSym {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : ℕ :=
  MvPolynomial.monomialProdWeight (fun x : L × CanonWord d ↦ wordSym x.2) β
theorem spdeSym_def {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) :
    spdeSym β = MvPolynomial.monomialProdWeight (fun x : L × CanonWord d ↦ wordSym x.2) β := rfl
@[simp, grind =] theorem spdeSym_zero {L : Type*} {d : ℕ} :
    spdeSym (0 : (L × CanonWord d) →₀ ℕ) = 1 := MvPolynomial.monomialProdWeight_zero _
@[simp, grind =] theorem spdeSym_single {L : Type*} {d : ℕ} (x : L × CanonWord d) (c : ℕ) :
    spdeSym (Finsupp.single x c) = wordSym x.2 ^ c := MvPolynomial.monomialProdWeight_single _ x c
@[simp, grind =] theorem spdeSym_add_single {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ)
    (x : L × CanonWord d) : spdeSym (β + Finsupp.single x 1) = spdeSym β * wordSym x.2 :=
  MvPolynomial.monomialProdWeight_add_single _ β x
theorem spdeSym_add {L : Type*} {d : ℕ} (α β : (L × CanonWord d) →₀ ℕ) :
    spdeSym (α + β) = spdeSym α * spdeSym β := MvPolynomial.monomialProdWeight_add _ α β
theorem spdeSym_sum {L ι : Type*} {d : ℕ} (s : Finset ι) (f : ι → (L × CanonWord d) →₀ ℕ) :
    spdeSym (∑ i ∈ s, f i) = ∏ i ∈ s, spdeSym (f i) :=
  MvPolynomial.monomialProdWeight_sum _ s f
theorem spdeSym_pos {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : 0 < spdeSym β :=
  Nat.pos_of_ne_zero (MvPolynomial.monomialProdWeight_ne_zero fun x _ ↦ wordSym_ne_zero x.2)
theorem spdeSym_ne_zero {L : Type*} {d : ℕ} (β : (L × CanonWord d) →₀ ℕ) : spdeSym β ≠ 0 :=
  (spdeSym_pos β).ne'

/-- External symmetry factor `S_{\mathrm{ext}}(f) = k! \prod_j r_j!` of an SPDE forest. -/
def spdeForestExtSym {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) : ℕ :=
  MvPolynomial.degreeFactorialProd f
theorem spdeForestExtSym_def {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestExtSym f = MvPolynomial.degreeFactorialProd f := rfl
@[simp, grind =] theorem spdeForestExtSym_zero {L : Type*} {d : ℕ} :
    spdeForestExtSym (0 : SpdeForestVar L d →₀ ℕ) = 1 := MvPolynomial.degreeFactorialProd_zero
theorem spdeForestExtSym_pos {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    0 < spdeForestExtSym f := MvPolynomial.degreeFactorialProd_pos f
theorem spdeForestExtSym_ne_zero {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestExtSym f ≠ 0 := (spdeForestExtSym_pos f).ne'

private lemma degreeFactorialProd_add_of_disjoint {α : Type*} (f g : α →₀ ℕ)
    (hd : Disjoint f.support g.support) :
    MvPolynomial.degreeFactorialProd (f + g) =
      MvPolynomial.degreeFactorialProd f * MvPolynomial.degreeFactorialProd g := by
  classical
  have hs : (f + g).support = f.support ∪ g.support := Finsupp.support_add_eq hd
  simp only [MvPolynomial.degreeFactorialProd_def, Finsupp.prod, hs]
  rw [Finset.prod_union hd]; congr 1
  · exact Finset.prod_congr rfl fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd hx)]
  · exact Finset.prod_congr rfl fun x hx ↦ by
      simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd hx)]

private lemma degreeFactorialProd_mapDomain {α β : Type*} (e : α → β)
    (he : Function.Injective e) (f : α →₀ ℕ) :
    MvPolynomial.degreeFactorialProd (f.mapDomain e) = MvPolynomial.degreeFactorialProd f := by
  let emb : α ↪ β := ⟨e, he⟩
  rw [MvPolynomial.degreeFactorialProd_def, MvPolynomial.degreeFactorialProd_def, Finsupp.prod,
    Finsupp.prod, show f.mapDomain e = f.mapDomain emb from rfl,
    Finsupp.support_mapDomain_embedding, Finset.prod_map]
  exact Finset.prod_congr rfl fun a _ ↦ by
    change ((f.mapDomain e) (e a)).factorial = (f a).factorial
    rw [Finsupp.mapDomain_apply_of_injective he]

theorem spdeForestExtSym_mkSpdeForest {L : Type*} {d : ℕ} (k : Fin (d + 1) → ℕ)
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    spdeForestExtSym (mkSpdeForest k t) =
      multiFactorial k * MvPolynomial.degreeFactorialProd t := by
  classical
  rw [spdeForestExtSym_def, mkSpdeForest_def, degreeFactorialProd_add_of_disjoint,
    degreeFactorialProd_mapDomain Sum.inl Sum.inl_injective,
    degreeFactorialProd_mapDomain Sum.inr Sum.inr_injective]
  · congr 1
    rw [MvPolynomial.degreeFactorialProd_def, Finsupp.prod_of_support_subset _
      (Finset.subset_univ _) _ (fun _ _ ↦ Nat.factorial_zero), multiFactorial_def]
    exact Finset.prod_congr rfl fun i _ ↦ by simp
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨_, _, hi⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx1)
    obtain ⟨_, _, hp⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hx2)
    exact Sum.inl_ne_inr (hi.trans hp.symm)

/-- Total symmetry factor `S(f) = k! \prod_{j} r_j! S(z^{\beta_j})^{r_j}` of an SPDE forest. -/
noncomputable def spdeForestSym {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) : ℕ :=
  spdeForestExtSym f * spdeSym (spdeForestSum f)
theorem spdeForestSym_def {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestSym f = spdeForestExtSym f * spdeSym (spdeForestSum f) := rfl
@[simp, grind =] theorem spdeForestSym_zero {L : Type*} {d : ℕ} :
    spdeForestSym (0 : SpdeForestVar L d →₀ ℕ) = 1 := by simp [spdeForestSym_def]
theorem spdeForestSym_pos {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    0 < spdeForestSym f := mul_pos (spdeForestExtSym_pos f) (spdeSym_pos _)
theorem spdeForestSym_ne_zero {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestSym f ≠ 0 := (spdeForestSym_pos f).ne'

theorem spdeForestSym_eq_prod {L : Type*} {d : ℕ} (f : SpdeForestVar L d →₀ ℕ) :
    spdeForestSym f = multiFactorial (spdeForestK f) *
      ∏ p ∈ (spdeForestTrees f).support,
        (spdeForestTrees f p).factorial * (spdeSym p.1.1) ^ (spdeForestTrees f p) := by
  have hext : spdeForestExtSym f = multiFactorial (spdeForestK f) *
      ∏ p ∈ (spdeForestTrees f).support, (spdeForestTrees f p).factorial := by
    conv_lhs => rw [← mkSpdeForest_spdeForestK_spdeForestTrees f, spdeForestExtSym_mkSpdeForest]
    rfl
  have hsym : spdeSym (spdeForestSum f) =
      ∏ p ∈ (spdeForestTrees f).support, (spdeSym p.1.1) ^ (spdeForestTrees f p) := by
    rw [spdeForestSum_def, Finsupp.sum, spdeSym_sum]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    generalize (spdeForestTrees f) p = r
    induction r with
    | zero => simp
    | succ r ih => rw [succ_nsmul, spdeSym_add, pow_succ, ← ih]
  rw [spdeForestSym_def, hext, hsym, mul_assoc, ← Finset.prod_mul_distrib]

theorem spdeForestSym_mkSpdeForest {L : Type*} {d : ℕ} (k : Fin (d + 1) → ℕ)
    (t : (SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) :
    spdeForestSym (mkSpdeForest k t) =
      multiFactorial k * ∏ p ∈ t.support, (t p).factorial * (spdeSym p.1.1) ^ (t p) := by
  rw [spdeForestSym_eq_prod, spdeForestK_mkSpdeForest, spdeForestTrees_mkSpdeForest]

private lemma monomialProdWeight_wordSym_eq_spdeSym {L R : Type*} [CommSemiring R] {d : ℕ}
    (β : (L × CanonWord d) →₀ ℕ) :
    MvPolynomial.monomialProdWeight (fun x : L × CanonWord d ↦ (wordSym x.2 : R)) β =
      (spdeSym β : R) := by
  rw [MvPolynomial.monomialProdWeight_def, spdeSym_def, MvPolynomial.monomialProdWeight_def,
    Finsupp.prod, Finsupp.prod, Nat.cast_prod]
  exact Finset.prod_congr rfl fun x _ ↦ by push_cast; rfl

/-- Diagonal orthogonal pairing on SPDE multi-index polynomials with weight `S(z^\beta)`. -/
noncomputable def spdePair {L R : Type*} [CommSemiring R] {d : ℕ} :
    MvPolynomial (L × CanonWord d) R →ₗ[R] MvPolynomial (L × CanonWord d) R →ₗ[R] R :=
  MvPolynomial.weightedBilin fun x : L × CanonWord d ↦ (wordSym x.2 : R)
theorem spdePair_def {L R : Type*} [CommSemiring R] {d : ℕ} :
    (spdePair : MvPolynomial (L × CanonWord d) R →ₗ[R]
        MvPolynomial (L × CanonWord d) R →ₗ[R] R) =
      MvPolynomial.weightedBilin fun x : L × CanonWord d ↦ (wordSym x.2 : R) := rfl
theorem spdePair_comm {L R : Type*} [CommSemiring R] {d : ℕ}
    (p q : MvPolynomial (L × CanonWord d) R) : spdePair p q = spdePair q p :=
  MvPolynomial.weightedBilin_comm _ p q
@[simp, grind =] theorem spdePair_monomial_left {L R : Type*} [CommSemiring R] {d : ℕ}
    (β : (L × CanonWord d) →₀ ℕ) (a : R) (q : MvPolynomial (L × CanonWord d) R) :
    spdePair (MvPolynomial.monomial β a) q = (spdeSym β : R) * a * q.coeff β := by
  rw [spdePair_def, MvPolynomial.weightedBilin_monomial_left,
    monomialProdWeight_wordSym_eq_spdeSym]
@[simp, grind =] theorem spdePair_monomial_right {L R : Type*} [CommSemiring R] {d : ℕ}
    (p : MvPolynomial (L × CanonWord d) R) (β : (L × CanonWord d) →₀ ℕ) (b : R) :
    spdePair p (MvPolynomial.monomial β b) = (spdeSym β : R) * p.coeff β * b := by
  rw [spdePair_def, MvPolynomial.weightedBilin_monomial_right,
    monomialProdWeight_wordSym_eq_spdeSym]

theorem spdePair_monomial {L R : Type*} [CommSemiring R] {d : ℕ}
    (α β : (L × CanonWord d) →₀ ℕ) (a b : R) [Decidable (α = β)] :
    spdePair (MvPolynomial.monomial α a) (MvPolynomial.monomial β b) =
      if α = β then (spdeSym α : R) * a * b else 0 := by
  classical
  rw [spdePair_def, MvPolynomial.weightedBilin_monomial, monomialProdWeight_wordSym_eq_spdeSym]
  by_cases h : α = β <;> simp [h]

theorem spdePair_monomial_mul_monomial {L R : Type*} [CommSemiring R] {d : ℕ}
    (γ : (L × CanonWord d) →₀ ℕ) (a : R) (p : MvPolynomial (L × CanonWord d) R)
    (β : (L × CanonWord d) →₀ ℕ) (b : R) [Decidable (γ ≤ β)] :
    spdePair (MvPolynomial.monomial γ a * p) (MvPolynomial.monomial β b) =
      if γ ≤ β then a * (spdeSym γ : R) * spdePair p (MvPolynomial.monomial (β - γ) b)
      else 0 := by
  rw [spdePair_def, MvPolynomial.weightedBilin_monomial_mul_monomial,
    monomialProdWeight_wordSym_eq_spdeSym]

theorem eq_sum_spdePair_div_monomial {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (p : MvPolynomial (L × CanonWord d) 𝕜) :
    p = ∑ α ∈ p.support,
      (spdePair p (MvPolynomial.monomial α 1) / (spdeSym α : 𝕜)) •
        MvPolynomial.monomial α 1 := by
  rw [spdePair_def]
  have hs : ∀ α ∈ p.support,
      MvPolynomial.monomialProdWeight (fun x : L × CanonWord d ↦ (wordSym x.2 : 𝕜)) α ≠ 0 := by
    intro α _; rw [monomialProdWeight_wordSym_eq_spdeSym]
    exact Nat.cast_ne_zero.mpr (spdeSym_ne_zero α)
  refine (MvPolynomial.eq_sum_weightedBilin_div_monomial _ p hs).trans
    (Finset.sum_congr rfl fun α _ ↦ ?_)
  rw [monomialProdWeight_wordSym_eq_spdeSym]

private lemma sum_spdeForestSym_coeff_eq_of_subset {L R : Type*} [CommSemiring R] {d : ℕ}
    {u : Finset (SpdeForestVar L d →₀ ℕ)} (P Q : MvPolynomial (SpdeForestVar L d) R)
    (hu : P.support ⊆ u) :
    (∑ f ∈ P.support, (spdeForestSym f : R) * P.coeff f * Q.coeff f) =
      ∑ f ∈ u, (spdeForestSym f : R) * P.coeff f * Q.coeff f :=
  Finset.sum_subset hu fun f _ hf ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hf, mul_zero, zero_mul]

/-- Diagonal orthogonal pairing on SPDE forest polynomials with weight `S(f)`. -/
noncomputable def spdeForestPair {L R : Type*} [CommSemiring R] {d : ℕ} :
    MvPolynomial (SpdeForestVar L d) R →ₗ[R] MvPolynomial (SpdeForestVar L d) R →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun P Q ↦ ∑ f ∈ P.support, (spdeForestSym f : R) * P.coeff f * Q.coeff f)
    (fun P₁ P₂ Q ↦ by
      classical
      rw [sum_spdeForestSym_coeff_eq_of_subset (P₁ + P₂) Q MvPolynomial.support_add,
        sum_spdeForestSym_coeff_eq_of_subset P₁ Q Finset.subset_union_left,
        sum_spdeForestSym_coeff_eq_of_subset P₂ Q Finset.subset_union_right,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by
        change (spdeForestSym f : R) * (P₁.coeff f + P₂.coeff f) * Q.coeff f = _; ring)
    (fun r P Q ↦ by
      classical
      rw [sum_spdeForestSym_coeff_eq_of_subset (r • P) Q MvPolynomial.support_smul, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)
    (fun P Q₁ Q₂ ↦ by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun f _ ↦ by
        change (spdeForestSym f : R) * P.coeff f * (Q₁.coeff f + Q₂.coeff f) = _; ring)
    (fun r P Q ↦ by
      rw [smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [MvPolynomial.coeff_smul, smul_eq_mul]; ring)

theorem spdeForestPair_def {L R : Type*} [CommSemiring R] {d : ℕ}
    (P Q : MvPolynomial (SpdeForestVar L d) R) :
    spdeForestPair P Q = ∑ f ∈ P.support, (spdeForestSym f : R) * P.coeff f * Q.coeff f := rfl

theorem spdeForestPair_comm {L R : Type*} [CommSemiring R] {d : ℕ}
    (P Q : MvPolynomial (SpdeForestVar L d) R) : spdeForestPair P Q = spdeForestPair Q P := by
  classical
  rw [spdeForestPair_def, spdeForestPair_def,
    sum_spdeForestSym_coeff_eq_of_subset P Q Finset.subset_union_left,
    sum_spdeForestSym_coeff_eq_of_subset Q P Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem spdeForestPair_monomial_left {L R : Type*} [CommSemiring R] {d : ℕ}
    (f : SpdeForestVar L d →₀ ℕ) (a : R) (Q : MvPolynomial (SpdeForestVar L d) R) :
    spdeForestPair (MvPolynomial.monomial f a) Q = (spdeForestSym f : R) * a * Q.coeff f := by
  classical
  rw [spdeForestPair_def, sum_spdeForestSym_coeff_eq_of_subset (MvPolynomial.monomial f a) Q
      MvPolynomial.support_monomial_subset, Finset.sum_singleton, MvPolynomial.coeff_monomial]
  simp

@[simp, grind =] theorem spdeForestPair_monomial_right {L R : Type*} [CommSemiring R] {d : ℕ}
    (P : MvPolynomial (SpdeForestVar L d) R) (g : SpdeForestVar L d →₀ ℕ) (b : R) :
    spdeForestPair P (MvPolynomial.monomial g b) = (spdeForestSym g : R) * P.coeff g * b := by
  rw [spdeForestPair_comm, spdeForestPair_monomial_left]; ring

theorem spdeForestPair_monomial {L R : Type*} [CommSemiring R] {d : ℕ}
    (f g : SpdeForestVar L d →₀ ℕ) (a b : R) [Decidable (f = g)] :
    spdeForestPair (MvPolynomial.monomial f a) (MvPolynomial.monomial g b) =
      if f = g then (spdeForestSym f : R) * a * b else 0 := by
  classical
  rw [spdeForestPair_monomial_left, MvPolynomial.coeff_monomial]
  by_cases h : f = g <;> simp [h, eq_comm]

theorem spdeForestPair_spdeForestBasis {L R : Type*} [CommSemiring R] {d : ℕ}
    (f g : SpdeForestVar L d →₀ ℕ) [Decidable (f = g)] :
    spdeForestPair (spdeForestBasis f : MvPolynomial (SpdeForestVar L d) R)
        (spdeForestBasis g) = if f = g then (spdeForestSym f : R) else 0 := by
  rw [spdeForestBasis_def, spdeForestBasis_def, spdeForestPair_monomial, mul_one, mul_one]

theorem eq_sum_spdeForestPair_div_monomial {L 𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {d : ℕ}
    (P : MvPolynomial (SpdeForestVar L d) 𝕜) :
    P = ∑ f ∈ P.support,
      (spdeForestPair P (MvPolynomial.monomial f 1) / (spdeForestSym f : 𝕜)) •
        MvPolynomial.monomial f 1 := by
  conv_lhs => rw [P.as_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [spdeForestPair_monomial_right, mul_one, mul_comm (spdeForestSym f : 𝕜),
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (spdeForestSym_ne_zero f)),
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

end ForestsAndPairings

/-! ### 4. Concrete Witnesses -/

section Witnesses

theorem spdePair_witness {R : Type*} [CommSemiring R] [Nontrivial R] :
    let n : Fin 2 → ℕ := Pi.single 0 1
    let m : Fin 2 → ℕ := Pi.single 1 1
    let w₁ : CanonWord 1 := (Pi.single 0 1, 0)
    let w₂ : CanonWord 1 := (0, Finsupp.single n 1)
    let w₃ : CanonWord 1 := (Pi.single 1 1, 2 • Finsupp.single m 1)
    let β : (Unit × CanonWord 1) →₀ ℕ :=
      2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₃) 1
    let α : (Unit × CanonWord 1) →₀ ℕ := Finsupp.single ((), w₁) 1
    spdePair (MvPolynomial.monomial α (1 : R)) (MvPolynomial.monomial α 1) = 1 ∧
      spdePair (MvPolynomial.monomial α (1 : R)) (MvPolynomial.monomial α 1) ≠ 0 ∧
      spdePair (MvPolynomial.monomial β (1 : R)) (MvPolynomial.monomial β 1) = 2 ∧
      spdePair (MvPolynomial.monomial α (1 : R)) (MvPolynomial.monomial β 1) = 0 := by
  classical
  intro n m w₁ w₂ w₃ β α
  have hw1 : wordSym w₁ = 1 := by simp [w₁, wordSym_def, multiFactorial_def, Fin.prod_univ_two]
  have hw2 : wordSym w₂ = 1 := by simp [w₂, wordSym_def]
  have hw3 : wordSym w₃ = 2 := by
    simp [w₃, wordSym_def, multiFactorial_def, Fin.prod_univ_two, Finsupp.smul_single]
  have hα : spdePair (MvPolynomial.monomial α (1 : R)) (MvPolynomial.monomial α 1) = 1 := by
    rw [spdePair_monomial]; simp [α, hw1]
  have hβ : spdePair (MvPolynomial.monomial β (1 : R)) (MvPolynomial.monomial β 1) = 2 := by
    rw [spdePair_monomial]; simp [β, spdeSym_add, Finsupp.smul_single, hw1, hw2, hw3]
  have horth : spdePair (MvPolynomial.monomial α (1 : R)) (MvPolynomial.monomial β 1) = 0 := by
    rw [spdePair_monomial]
    have hne : α ≠ β := fun h ↦ by
      have hc := congrArg (fun γ : (Unit × CanonWord 1) →₀ ℕ ↦ γ ((), w₂)) h
      have h12 : w₁ ≠ w₂ := fun e ↦ by
        have h0 := congrFun (congrArg Prod.fst e) 0; simp [w₁, w₂] at h0
      have h32 : w₃ ≠ w₂ := fun e ↦ by
        have h1 := congrFun (congrArg Prod.fst e) 1; simp [w₃, w₂] at h1
      simp [α, β, Finsupp.smul_single, h12, h32] at hc
    simp [hne]
  exact ⟨hα, by rw [hα]; exact one_ne_zero, hβ, horth⟩

theorem spdeForestPair_witness {R : Type*} [CommSemiring R] [Nontrivial R] :
    let z0 : SpdePopulated Unit 1 :=
      ⟨Finsupp.single ((), (0, 0)) 1, isSpdePopulated_single_b () 0⟩
    let f₁ := mkSpdeForest 0 (Finsupp.single (z0, (0 : Fin 2 → ℕ)) 1)
    let f₂ := mkSpdeForest (Pi.single 0 2) (2 • Finsupp.single (z0, (0 : Fin 2 → ℕ)) 1)
    spdeForestPair (spdeForestBasis f₁ : MvPolynomial (SpdeForestVar Unit 1) R)
        (spdeForestBasis f₁) = 1 ∧
      spdeForestPair (spdeForestBasis f₁ : MvPolynomial (SpdeForestVar Unit 1) R)
        (spdeForestBasis f₁) ≠ 0 ∧
      spdeForestPair (spdeForestBasis f₂ : MvPolynomial (SpdeForestVar Unit 1) R)
        (spdeForestBasis f₂) = 4 ∧
      spdeForestPair (spdeForestBasis f₁ : MvPolynomial (SpdeForestVar Unit 1) R)
        (spdeForestBasis f₂) = 0 := by
  classical
  intro z0 f₁ f₂
  have hz0 : spdeSym z0.1 = 1 := by simp [z0, wordSym_def]
  have hf1 : spdeForestPair (spdeForestBasis f₁ : MvPolynomial (SpdeForestVar Unit 1) R)
      (spdeForestBasis f₁) = 1 := by
    rw [spdeForestPair_spdeForestBasis]; simp [f₁, spdeForestSym_mkSpdeForest, hz0]
  have hf2 : spdeForestPair (spdeForestBasis f₂ : MvPolynomial (SpdeForestVar Unit 1) R)
      (spdeForestBasis f₂) = 4 := by
    rw [spdeForestPair_spdeForestBasis]
    have hm : multiFactorial (Pi.single (0 : Fin 2) 2) = 2 := by
      simp [multiFactorial_def, Fin.prod_univ_two]
    simp only [↓reduceIte, f₂, spdeForestSym_mkSpdeForest, hm, Finsupp.smul_single, smul_eq_mul,
      mul_one]
    norm_num [Finsupp.support_single, hz0]
  have horth : spdeForestPair (spdeForestBasis f₁ : MvPolynomial (SpdeForestVar Unit 1) R)
      (spdeForestBasis f₂) = 0 := by
    rw [spdeForestPair_spdeForestBasis]
    have hne : f₁ ≠ f₂ := fun h ↦ by
      have hk := congrFun (congrArg spdeForestK h) 0; simp [f₁, f₂] at hk
    simp [hne]
  exact ⟨hf1, by rw [hf1]; exact one_ne_zero, hf2, horth⟩

theorem spdeDeriv_spdePartial_witness {L R : Type*} [CommSemiring R] [Nontrivial R]
    {d : ℕ} (l : L) :
    let e₀ : Fin (d + 1) → ℕ := Pi.single 0 1
    let x : L × CanonWord d := (l, (0, 0))
    spdeDeriv L R e₀ (spdePartial L R 0 (MvPolynomial.X x)) =
      MvPolynomial.X (l, (e₀, Finsupp.single e₀ 1)) +
        MvPolynomial.X (l, (0, Finsupp.single 0 1)) ∧
      spdePartial L R 0 (spdeDeriv L R e₀ (MvPolynomial.X x)) =
        MvPolynomial.X (l, (e₀, Finsupp.single e₀ 1)) ∧
      spdeDeriv L R e₀ (spdePartial L R 0 (MvPolynomial.X x)) ≠
        spdePartial L R 0 (spdeDeriv L R e₀ (MvPolynomial.X x)) := by
  classical
  intro e₀ x
  have h0e : 0 < e₀ 0 := by simp [e₀]
  have he0_0 : e₀ - 0 = e₀ := funext fun _ ↦ Nat.sub_zero _
  have he0_self : e₀ - e₀ = 0 := funext fun _ ↦ Nat.sub_self _
  have h0_0 : (0 : Fin (d + 1) → ℕ) - 0 = 0 := funext fun _ ↦ rfl
  have hlhs : spdeDeriv L R e₀ (spdePartial L R 0 (MvPolynomial.X x)) =
      MvPolynomial.X (l, (e₀, Finsupp.single e₀ 1)) +
        MvPolynomial.X (l, (0, Finsupp.single 0 1)) := by
    rw [spdeDeriv_spdePartial]
    simp only [h0e, ↓reduceIte, spdeDeriv_X, x, shiftSet_zero_left, Finset.sum_singleton,
      multiBinom_zero_right, Nat.cast_one, one_smul, zero_add, spdePartial_X, he0_0, he0_self,
      h0_0, e₀]
  have hrhs : spdePartial L R 0 (spdeDeriv L R e₀ (MvPolynomial.X x)) =
      MvPolynomial.X (l, (e₀, Finsupp.single e₀ 1)) := by
    rw [spdeDeriv_X]
    simp only [x, shiftSet_zero_left, Finset.sum_singleton, multiBinom_zero_right, Nat.cast_one,
      one_smul, zero_add, spdePartial_X, he0_0, h0_0, e₀]
  have hne : spdeDeriv L R e₀ (spdePartial L R 0 (MvPolynomial.X x)) ≠
      spdePartial L R 0 (spdeDeriv L R e₀ (MvPolynomial.X x)) := by
    intro h; rw [hlhs, hrhs] at h
    have hc := congrArg (fun p : MvPolynomial (L × CanonWord d) R ↦
      p.coeff (Finsupp.single (l, (0, Finsupp.single 0 1)) 1)) h
    have hne1 : (e₀, Finsupp.single e₀ 1) ≠ (0, Finsupp.single 0 1) := fun heq ↦ by
      have h0 := congrFun (congrArg Prod.fst heq) 0; simp [e₀] at h0
    have hne2 : Finsupp.single (l, (e₀, Finsupp.single e₀ 1)) 1 ≠
        Finsupp.single (l, (0, Finsupp.single 0 1)) 1 := fun heq ↦ hne1
      (Prod.ext_iff.mp ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp heq)).2
    change (MvPolynomial.monomial (Finsupp.single (l, (e₀, Finsupp.single e₀ 1)) 1) (1 : R) +
        MvPolynomial.monomial (Finsupp.single (l, (0, Finsupp.single 0 1)) 1) 1).coeff
          (Finsupp.single (l, (0, Finsupp.single 0 1)) 1) =
      (MvPolynomial.monomial (Finsupp.single (l, (e₀, Finsupp.single e₀ 1)) 1) (1 : R)).coeff
        (Finsupp.single (l, (0, Finsupp.single 0 1)) 1) at hc
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      hne2, ↓reduceIte, zero_add] at hc
    exact one_ne_zero hc
  exact ⟨hlhs, hrhs, hne⟩

end Witnesses

end Papers.arxiv_2405_11314.Spde
