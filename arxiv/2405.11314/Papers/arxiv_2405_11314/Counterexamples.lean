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

public import Papers.arxiv_2405_11314.OdeEcCoproduct
public import Papers.arxiv_2405_11314.SpdeAdjoints

/-!
# Formalization Notes Counterexamples for Bruned–Hou (arXiv:2405.11314)

Formal verification, on the canonical `MvPolynomial`, `Ode`, and `Spde` carriers under standard
Lean axioms, of five discrepancies between printed equations/examples in the source preprint
`Explicit_formulae_coproduct_Main.tex` (`arXiv:2405.11314`) and the corrected mathematical
constructions:

1. **Example `example_EC` (`z_0^2 z_1` vs `z_0^2 z_2`)**:
   `example_EC_printed_unpopulated` and `example_EC_printed_rhs_ne`.
2. **Spatial operator `\partial^k` (sum `\sum_{i=0}^d \partial_i^{k_i}` vs product
   `\prod_{i=0}^d \partial_i^{k_i}`)**:
   `spdePartialSumPow`, `spdePartialSumPow_zero_ne`, and `spdePartialSumPow_fails_duality`.
3. **Fertility condition in adjoint formulas (`[\hat{\beta}] = r + 1` / `[\beta] = n + 1` vs
   `1 - r`)**:
   `spdePair_derivOfTrees_wrong_fertility_eq_zero` and `spdeFertility_exSpde1_witnesses`.
4. **Example `SPDE_1` calculation (omitted `\ell = [0,1]` contribution at `\mathbf{n}_1 = [1,1]`
   and `z_\ell` vs `z_{b^\ell}`)**:
   `exSpde1_one_one_omitted_term_ne` and `exSpde1_z_ell_vs_z_b_ell`.
5. **Space `\mathcal{M}_0` (missing exponents `\alpha(0, w)`)**:
   `squareFree_canonLength_ge_two_not_isSpdePopulated` and `exBaseZero_multiplicity_two`.
-/

public section

namespace Papers.arxiv_2405_11314

open scoped TensorProduct

private lemma canonLength_b_zero {d : ℕ} (u : Fin (d + 1) → ℕ) :
    Spde.canonLength (u, 0) = 0 := by
  rw [← zero_add u, Spde.canonLength_add_b]
  exact Spde.canonLength_zero

private lemma canonLength_single_n {d : ℕ} (u m : Fin (d + 1) → ℕ) :
    Spde.canonLength (u, Finsupp.single m 1) = 1 := by
  rw [← zero_add (Finsupp.single m 1), Spde.canonLength_add_single_n, canonLength_b_zero]

private lemma canonLength_two_single_n {d : ℕ} (u m : Fin (d + 1) → ℕ) :
    Spde.canonLength (u, 2 • Finsupp.single m 1) = 2 := by
  rw [two_smul, Spde.canonLength_add_single_n, canonLength_single_n]

/-! ### 1. Erratum 1: Example `example_EC` (`z_0^2 z_1` vs `z_0^2 z_2`) -/

section Erratum1

/-- The multi-index `z_0^2 z_1` appearing in the printed right-hand side of `example_EC` has
fertility `2 ≠ 1` and is not populated. -/
theorem example_EC_printed_unpopulated :
    ¬ Ode.IsPopulated (2 • Finsupp.single 0 1 + Finsupp.single 1 1) :=
  Ode.not_isPopulated_z0sq_z1

/-- Lifting the first tensor factor of `Ode.ecCoprod z0sq_z2` via `MvPolynomial.rename Subtype.val`
produces a tensor that does not equal the printed right-hand side
`z_0^2 z_1 ⊗ z_0 + 2 (z_0 ⊙ z_0 z_1) ⊗ z_0 z_1 + (z_0 ⊙ z_0 ⊙ z_0) ⊗ z_0^2 z_1`; moreover,
`Ode.ecCoprod z0sq_z2` pairs to `0` against `(z_0 ⊙ z_0 ⊙ z_0) ⊗ z_0^2 z_1` and to `12` against
`(z_0 ⊙ z_0 ⊙ z_0) ⊗ z_0^2 z_2`. -/
theorem example_EC_printed_rhs_ne {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let z0 : Ode.Populated := ⟨Finsupp.single 0 1, Ode.isPopulated_single_zero⟩
    let z0z1 : ℕ →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let z0sq_z1 : ℕ →₀ ℕ := 2 • Finsupp.single 0 1 + Finsupp.single 1 1
    let z0sq_z2 : Ode.Populated :=
      ⟨2 • Finsupp.single 0 1 + Finsupp.single 2 1, Ode.isPopulated_exEC⟩
    let lift :
        (MvPolynomial Ode.Populated 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜) →ₗ[𝕜]
          (MvPolynomial (ℕ →₀ ℕ) 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜) :=
      (MvPolynomial.rename (Subtype.val : Ode.Populated → ℕ →₀ ℕ)).toLinearMap.rTensor
        (MvPolynomial ℕ 𝕜)
    let printedRhs : MvPolynomial (ℕ →₀ ℕ) 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜 :=
      MvPolynomial.monomial (Finsupp.single z0sq_z1 1) 1 ⊗ₜ[𝕜] MvPolynomial.monomial z0.1 1 +
        (2 : 𝕜) • (MvPolynomial.monomial (Finsupp.single z0.1 1 + Finsupp.single z0z1 1) 1 ⊗ₜ[𝕜]
          MvPolynomial.monomial z0z1 1) +
        MvPolynomial.monomial (3 • Finsupp.single z0.1 1) 1 ⊗ₜ[𝕜] MvPolynomial.monomial z0sq_z1 1
    lift (Ode.ecCoprod (𝕜 := 𝕜) z0sq_z2) ≠ printedRhs ∧
      Ode.tensorPair
        (Ode.forestBasis (3 • Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0sq_z1 1)
        (Ode.ecCoprod (𝕜 := 𝕜) z0sq_z2) = 0 ∧
      Ode.tensorPair
        (Ode.forestBasis (3 • Finsupp.single z0 1) ⊗ₜ[𝕜] MvPolynomial.monomial z0sq_z2.1 1)
        (Ode.ecCoprod (𝕜 := 𝕜) z0sq_z2) = 12 := by
  intro z0 z0z1 z0sq_z1 z0sq_z2 lift printedRhs
  have h12 : Finsupp.single 0 1 ≠ z0sq_z1 := fun h ↦ by
    have hc := congrArg (fun α : ℕ →₀ ℕ ↦ α 1) h
    simp [z0sq_z1, Finsupp.smul_single] at hc
  have h1z1 : Finsupp.single 0 1 + Finsupp.single 1 1 ≠ z0sq_z1 := fun h ↦ by
    have hc := congrArg (fun α : ℕ →₀ ℕ ↦ α 0) h
    simp [z0sq_z1, Finsupp.smul_single] at hc
  have h21 : 2 • Finsupp.single 0 1 + Finsupp.single 2 1 ≠ z0sq_z1 := fun h ↦ by
    have hc := congrArg (fun α : ℕ →₀ ℕ ↦ α 1) h
    simp [z0sq_z1, Finsupp.smul_single] at hc
  have hz20 : 2 • Finsupp.single 0 1 + Finsupp.single 2 1 ≠ Finsupp.single 0 1 := fun h ↦ by
    have hc := congrArg (fun α : ℕ →₀ ℕ ↦ α 2) h
    simp [Finsupp.smul_single] at hc
  have hz21 :
      2 • Finsupp.single 0 1 + Finsupp.single 2 1 ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h ↦ by
      have hc := congrArg (fun α : ℕ →₀ ℕ ↦ α 2) h
      simp [Finsupp.smul_single] at hc
  have hec := Ode.ecCoprod_exEC (𝕜 := 𝕜)
  dsimp only at hec
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    let φ : (MvPolynomial (ℕ →₀ ℕ) 𝕜 ⊗[𝕜] MvPolynomial ℕ 𝕜) →ₗ[𝕜] 𝕜 :=
      TensorProduct.lift <| LinearMap.mk₂ 𝕜
        (fun P q ↦ P.coeff (3 • Finsupp.single z0.1 1) * q.coeff z0sq_z1)
        (fun _ _ _ ↦ by simp [add_mul]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc])
        (fun _ _ _ ↦ by simp [mul_add]) (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm])
    have hL : φ (lift (Ode.ecCoprod (𝕜 := 𝕜) z0sq_z2)) = 0 := by
      rw [hec]
      simp only [lift, map_add, map_smul, LinearMap.rTensor_tmul, φ, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply, MvPolynomial.coeff_monomial, h12, h1z1, h21, ↓reduceIte, mul_zero,
        smul_zero, add_zero]
    have hR : φ printedRhs = 1 := by
      dsimp only [printedRhs, φ, z0, z0z1]
      simp only [map_add, map_smul, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
        MvPolynomial.coeff_monomial, h12, h1z1, ↓reduceIte, mul_zero, smul_zero, add_zero,
        zero_add, mul_one]
    exact one_ne_zero (hR.symm.trans ((congrArg φ heq).symm.trans hL))
  · rw [hec]
    simp only [map_add, map_smul, Ode.tensorPair_tmul, Ode.pair_monomial, h12.symm, h1z1.symm,
      h21.symm, ↓reduceIte, mul_zero, smul_zero, add_zero]
  · rw [hec]
    dsimp only [z0, z0sq_z2]
    simp only [map_add, map_smul, Ode.tensorPair_tmul, Ode.forestPair_forestBasis,
      Ode.pair_monomial, hz20, hz21, ↓reduceIte, mul_zero, smul_zero, zero_add]
    have hfs :
        Ode.forestSym (3 • Finsupp.single ⟨Finsupp.single 0 1, Ode.isPopulated_single_zero⟩ 1) =
          6 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one, Ode.forestSym_single]
      simp [show Nat.factorial 3 = 6 by decide]
    have hsym : Ode.symFactor (2 • Finsupp.single 0 1 + Finsupp.single 2 1) = 2 := by
      simp [Ode.symFactor_add, Finsupp.smul_single]
    rw [hfs, hsym]
    norm_num

end Erratum1

/-! ### 2. Erratum 2: `\partial^k` as Sum vs Product -/

section Erratum2

/-- The printed sum-of-powers operator `\sum_{i=0}^d \partial_i^{k_i}` from the shorthand definition
in the source text, as opposed to the product operator `Spde.spdePartialPow`. -/
noncomputable def spdePartialSumPow (L R : Type*) [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) :
    MvPolynomial (L × Spde.CanonWord d) R →ₗ[R] MvPolynomial (L × Spde.CanonWord d) R :=
  ∑ i : Fin (d + 1), (Spde.spdePartial L R i).toLinearMap ^ k i

/-- Definitional expansion of `spdePartialSumPow`. -/
theorem spdePartialSumPow_def (L R : Type*) [CommSemiring R] {d : ℕ} (k : Fin (d + 1) → ℕ) :
    spdePartialSumPow L R k = ∑ i : Fin (d + 1), (Spde.spdePartial L R i).toLinearMap ^ k i := by
  rfl

/-- Pointwise evaluation of `spdePartialSumPow`. -/
@[simp, grind =]
theorem spdePartialSumPow_apply (L R : Type*) [CommSemiring R] {d : ℕ}
    (k : Fin (d + 1) → ℕ) (p : MvPolynomial (L × Spde.CanonWord d) R) :
    spdePartialSumPow L R k p = ∑ i : Fin (d + 1), (Spde.spdePartial L R i)^[k i] p := by
  rw [spdePartialSumPow_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_apply_eq_iterate]
  rfl

/-- At `d = 1` and `k = ![0, 0]`, the sum operator evaluates to `(2 : R) • X x`, whereas the
product operator `Spde.spdePartialPow` is the identity `X x`. Over any nontrivial commutative
ring `R`, `(2 : R) • X x ≠ X x`. -/
theorem spdePartialSumPow_zero_ne {L R : Type*} [CommRing R] [Nontrivial R]
    (x : L × Spde.CanonWord 1) :
    spdePartialSumPow L R ![0, 0] (MvPolynomial.X x) = (2 : R) • MvPolynomial.X x ∧
      Spde.spdePartialPow L R ![0, 0] (MvPolynomial.X x) = MvPolynomial.X x ∧
      spdePartialSumPow L R ![0, 0] (MvPolynomial.X x) ≠
        Spde.spdePartialPow L R ![0, 0] (MvPolynomial.X x) := by
  classical
  have hsum : spdePartialSumPow L R ![0, 0] (MvPolynomial.X x) = (2 : R) • MvPolynomial.X x := by
    rw [spdePartialSumPow_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_zero, id_eq]
    rw [← two_smul R]
  have hprod : Spde.spdePartialPow L R ![0, 0] (MvPolynomial.X x) = MvPolynomial.X x := by
    rw [show (![0, 0] : Fin 2 → ℕ) = 0 by ext i; fin_cases i <;> rfl, Spde.spdePartialPow_zero]
  refine ⟨hsum, hprod, fun hne ↦ ?_⟩
  rw [hsum, hprod] at hne
  have hc := congrArg (fun p : MvPolynomial (L × Spde.CanonWord 1) R ↦ p.coeff (Finsupp.single x 1))
    hne
  simp only [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X, ↓reduceIte, mul_one] at hc
  have h10 : (1 : R) = 0 := by
    calc (1 : R) = (2 : R) - 1 := by ring
      _ = 1 - 1 := by rw [hc]
      _ = 0 := sub_self 1
  exact one_ne_zero h10

/-- The sum operator `spdePartialSumPow` fails duality against `Spde.spdePartialAdjPow`: at
`d = 1`, `k = ![1, 1]`, `p = z_{b_0}`, `q = z_{b_0^2 b_1}`, we have
`⟨spdePartialSumPow ![1, 1] p, q⟩ = 0`, whereas `⟨p, spdePartialAdjPow ![1, 1] q⟩ = 2 ≠ 0`. -/
theorem spdePartialSumPow_fails_duality {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let p : MvPolynomial (Unit × Spde.CanonWord 1) 𝕜 :=
      MvPolynomial.monomial (Finsupp.single ((), (![1, 0], 0)) 1) 1
    let q : MvPolynomial (Unit × Spde.CanonWord 1) 𝕜 :=
      MvPolynomial.monomial (Finsupp.single ((), (![2, 1], 0)) 1) 1
    Spde.spdePair (spdePartialSumPow Unit 𝕜 ![1, 1] p) q = 0 ∧
      Spde.spdePair p (Spde.spdePartialAdjPow Unit 𝕜 ![1, 1] q) = 2 ∧
      Spde.spdePair (Spde.spdePartialPow Unit 𝕜 ![1, 1] p) q = 2 ∧
      Spde.spdePair (spdePartialSumPow Unit 𝕜 ![1, 1] p) q ≠
        Spde.spdePair p (Spde.spdePartialAdjPow Unit 𝕜 ![1, 1] q) := by
  intro p q
  have hp_X : p = MvPolynomial.X ((), (![1, 0], 0)) := rfl
  have hq_X : q = MvPolynomial.X ((), (![2, 1], 0)) := rfl
  have hne20 : Finsupp.single ((), ((![2, 0] : Fin 2 → ℕ), (0 : (Fin 2 → ℕ) →₀ ℕ))) 1 ≠
      Finsupp.single ((), (![2, 1], 0)) 1 := by
    intro h
    have h1 := congrFun (congrArg Prod.fst (Prod.ext_iff.mp
      ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h)).2) 1
    simp at h1
  have hne11 : Finsupp.single ((), ((![1, 1] : Fin 2 → ℕ), (0 : (Fin 2 → ℕ) →₀ ℕ))) 1 ≠
      Finsupp.single ((), (![2, 1], 0)) 1 := by
    intro h
    have h0 := congrFun (congrArg Prod.fst (Prod.ext_iff.mp
      ((Finsupp.single_left_inj (one_ne_zero : (1 : ℕ) ≠ 0)).mp h)).2) 0
    simp at h0
  have hsum : Spde.spdePair (spdePartialSumPow Unit 𝕜 ![1, 1] p) q = 0 := by
    rw [spdePartialSumPow_apply, Fin.sum_univ_two, hp_X]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Function.iterate_one, Spde.spdePartial_X]
    have h0 : (![1, 0] : Fin 2 → ℕ) + Pi.single 0 1 = ![2, 0] := by
      ext i; fin_cases i <;> decide
    have h1 : (![1, 0] : Fin 2 → ℕ) + Pi.single 1 1 = ![1, 1] := by
      ext i; fin_cases i <;> decide
    rw [h0, h1, map_add, LinearMap.add_apply]
    change Spde.spdePair (MvPolynomial.monomial (Finsupp.single ((), (![2, 0], 0)) 1) (1 : 𝕜)) q +
      Spde.spdePair (MvPolynomial.monomial (Finsupp.single ((), (![1, 1], 0)) 1) (1 : 𝕜)) q = 0
    rw [Spde.spdePair_monomial, Spde.spdePair_monomial, ite_eq_right hne20, ite_eq_right hne11,
      add_zero]
  have hprod : Spde.spdePair (Spde.spdePartialPow Unit 𝕜 ![1, 1] p) q = 2 := by
    have hpow : Spde.spdePartialPow Unit 𝕜 ![1, 1] p = q := by
      rw [show (![1, 1] : Fin 2 → ℕ) = Pi.single 0 1 + Pi.single 1 1 by
          ext i; fin_cases i <;> decide,
        Spde.spdePartialPow_add, Spde.spdePartialPow_single, Spde.spdePartialPow_single,
        Function.iterate_one, Function.iterate_one, hp_X, Spde.spdePartial_X]
      have h0 : (![1, 0] : Fin 2 → ℕ) + Pi.single 1 1 = ![1, 1] := by
        ext i; fin_cases i <;> decide
      have h1 : (![1, 1] : Fin 2 → ℕ) + Pi.single 0 1 = ![2, 1] := by
        ext i; fin_cases i <;> decide
      rw [h0]
      change (Spde.spdePartial Unit 𝕜 0) (MvPolynomial.X ((), (![1, 1], 0))) = q
      rw [Spde.spdePartial_X, h1, hq_X]
    rw [hpow, Spde.spdePair_monomial, ite_eq_left rfl, Spde.spdeSym_single, Spde.wordSym_def]
    simp [Spde.multiFactorial_def, Fin.prod_univ_two]
  have hadj : Spde.spdePair p (Spde.spdePartialAdjPow Unit 𝕜 ![1, 1] q) = 2 := by
    rw [← Spde.spdePair_spdePartialPow_eq, hprod]
  refine ⟨hsum, hadj, hprod, ?_⟩
  rw [hsum, hadj]
  exact two_ne_zero.symm

end Erratum2

/-! ### 3. Erratum 3: Fertility Condition `[\hat{\beta}] = r + 1` vs `1 - r` -/

section Erratum3

/-- When `t.degree ≠ 0` and `βbar` is populated (`spdeFertility βbar = 1`), any multi-index `γ`
satisfying the printed fertility condition `spdeFertility γ = (t.degree : ℤ) + 1` pairs to `0`
with `Spde.spdeDerivOfTrees L 𝕜 t (MvPolynomial.monomial βbar 1)`. -/
theorem spdePair_derivOfTrees_wrong_fertility_eq_zero {L 𝕜 : Type*} [Field 𝕜] {d : ℕ}
    (t : (Spde.SpdePopulated L d × (Fin (d + 1) → ℕ)) →₀ ℕ) (ht : t.degree ≠ 0)
    {βbar γ : (L × Spde.CanonWord d) →₀ ℕ} (hpop : Spde.IsSpdePopulated βbar)
    (hfert : Spde.spdeFertility γ = (t.degree : ℤ) + 1) :
    Spde.spdePair (Spde.spdeDerivOfTrees L 𝕜 t (MvPolynomial.monomial βbar 1))
      (MvPolynomial.monomial γ 1) = 0 := by
  rw [Spde.spdePair_monomial_right, mul_one]
  have hnot : γ ∉ (Spde.spdeDerivOfTrees L 𝕜 t (MvPolynomial.monomial βbar (1 : 𝕜))).support := by
    intro hmem
    have hfer := Spde.spdeFertility_of_mem_support_spdeDerivOfTrees t hmem
    rw [(Spde.isSpdePopulated_iff βbar).mp hpop] at hfer
    omega
  rw [MvPolynomial.notMem_support_iff.mp hnot, mul_zero]

/-- Concrete witnesses from `exSpde1` showing nonzero pairings at fertility `1 - r` (rather than
`r + 1`) for both `r = 1` and `r = 2`. -/
theorem spdeFertility_exSpde1_witnesses {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let w₁ : Spde.CanonWord 1 := (![1, 0], 0)
    let w₂ : Spde.CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w₃ : Spde.CanonWord 1 := (![0, 1], 2 • Finsupp.single ![0, 1] 1)
    let w_mm : Spde.CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    let z_b0 : Spde.SpdePopulated Unit 1 :=
      ⟨Finsupp.single ((), w₁) 1, Spde.isSpdePopulated_single_b () ![1, 0]⟩
    let βbar : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      2 • Finsupp.single ((), w₁) 1 + Finsupp.single ((), w_mm) 1
    let γ₁ : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w_mm) 1
    let βhat₁ : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₃) 1
    let γ₂ : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      2 • Finsupp.single ((), w₂) 1 + Finsupp.single ((), w_mm) 1
    let t₁ : (Spde.SpdePopulated Unit 1 × (Fin 2 → ℕ)) →₀ ℕ := Finsupp.single (z_b0, ![2, 0]) 1
    let t₂ : (Spde.SpdePopulated Unit 1 × (Fin 2 → ℕ)) →₀ ℕ := Finsupp.single (z_b0, ![2, 0]) 2
    Spde.IsSpdePopulated βbar ∧
      (t₁.degree = 1 ∧ Spde.spdeFertility γ₁ = 1 - (t₁.degree : ℤ) ∧
        Spde.spdeFertility γ₁ ≠ (t₁.degree : ℤ) + 1 ∧
        Spde.spdePair (Spde.spdeDerivOfTrees Unit 𝕜 t₁ (MvPolynomial.monomial βbar 1))
          (MvPolynomial.monomial γ₁ 1) = 4 ∧
        Spde.spdePair (Spde.spdeDerivOfTrees Unit 𝕜 t₁ (MvPolynomial.monomial βbar 1))
          (MvPolynomial.monomial γ₁ 1) ≠ 0) ∧
      (Spde.spdeFertility βhat₁ = 1 - (t₁.degree : ℤ) ∧
        Spde.spdeFertility βhat₁ ≠ (t₁.degree : ℤ) + 1 ∧
        Spde.spdePair
          (Spde.spdeForestDerivOp Unit 𝕜 (Spde.mkSpdeForest ![0, 1] t₁)
            (MvPolynomial.monomial βbar 1))
          (MvPolynomial.monomial βhat₁ 1) = 4 ∧
        Spde.spdePair
          (Spde.spdeForestDerivOp Unit 𝕜 (Spde.mkSpdeForest ![0, 1] t₁)
            (MvPolynomial.monomial βbar 1))
          (MvPolynomial.monomial βhat₁ 1) ≠ 0) ∧
      (t₂.degree = 2 ∧ Spde.spdeFertility γ₂ = 1 - (t₂.degree : ℤ) ∧
        Spde.spdeFertility γ₂ ≠ (t₂.degree : ℤ) + 1 ∧
        Spde.spdePair (Spde.spdeDerivOfTrees Unit 𝕜 t₂ (MvPolynomial.monomial βbar 1))
          (MvPolynomial.monomial γ₂ 1) = 4 ∧
        Spde.spdePair (Spde.spdeDerivOfTrees Unit 𝕜 t₂ (MvPolynomial.monomial βbar 1))
          (MvPolynomial.monomial γ₂ 1) ≠ 0) := by
  intro w₁ w₂ w₃ w_mm z_b0 βbar γ₁ βhat₁ γ₂ t₁ t₂
  have hw₁ : Spde.canonLength w₁ = 0 := canonLength_b_zero ![1, 0]
  have hw₂ : Spde.canonLength w₂ = 1 := canonLength_single_n 0 ![1, 0]
  have hw₃ : Spde.canonLength w₃ = 2 := canonLength_two_single_n ![0, 1] ![0, 1]
  have hw_mm : Spde.canonLength w_mm = 2 := canonLength_two_single_n 0 ![0, 1]
  have hβbar_pop : Spde.IsSpdePopulated βbar := by
    simp [βbar, Spde.isSpdePopulated_iff, Finsupp.smul_single, hw₁, hw_mm]
  have hsym_βbar : Spde.spdeSym βbar = 2 := by
    have hw1_sym : Spde.wordSym w₁ = 1 := by
      simp [w₁, Spde.wordSym_def, Spde.multiFactorial_def, Fin.prod_univ_two]
    have hwmm_sym : Spde.wordSym w_mm = 2 := by
      simp [w_mm, Spde.wordSym_def, Finsupp.smul_single]
    simp [βbar, Spde.spdeSym_add, Finsupp.smul_single, hw1_sym, hwmm_sym]
  have hself_βbar :
      Spde.spdePair (MvPolynomial.monomial βbar (1 : 𝕜)) (MvPolynomial.monomial βbar 2) = 4 := by
    rw [Spde.spdePair_monomial, ite_eq_left rfl, hsym_βbar]
    norm_num
  have ht1_deg : t₁.degree = 1 := by simp [t₁]
  have hγ₁_fert : Spde.spdeFertility γ₁ = 0 := by simp [γ₁, hw₁, hw₂, hw_mm]
  have hp1 :
      Spde.spdePair (Spde.spdeDerivOfTrees Unit 𝕜 t₁ (MvPolynomial.monomial βbar 1))
        (MvPolynomial.monomial γ₁ 1) = 4 := by
    rw [Spde.spdeDerivOfTrees_single, Function.iterate_one, Spde.spdePair_spdeDeriv_eq]
    have hstep := Spde.spdeDerivAdj_exSpde1_two_zero (𝕜 := 𝕜)
    dsimp only at hstep
    change Spde.spdePair (MvPolynomial.monomial βbar 1)
      (Spde.spdeDerivAdj Unit 𝕜 ![2, 0] (MvPolynomial.monomial γ₁ 1)) = 4
    rw [hstep, hself_βbar]
  have hβhat₁_fert : Spde.spdeFertility βhat₁ = 0 := by simp [βhat₁, hw₁, hw₂, hw₃]
  have hpf1 :
      Spde.spdePair
        (Spde.spdeForestDerivOp Unit 𝕜 (Spde.mkSpdeForest ![0, 1] t₁)
          (MvPolynomial.monomial βbar 1))
        (MvPolynomial.monomial βhat₁ 1) = 4 := by
    rw [Spde.spdeForestDerivOp_def, LinearMap.comp_apply, Spde.spdeForestK_mkSpdeForest,
      Spde.spdeForestTrees_mkSpdeForest, Spde.spdePair_spdePartialPow_eq]
    have hpart := Spde.spdePartialAdjPow_exSpde1 (R := 𝕜)
    dsimp only at hpart
    change Spde.spdePair (Spde.spdeDerivOfTrees Unit 𝕜 t₁ (MvPolynomial.monomial βbar 1))
      (Spde.spdePartialAdjPow Unit 𝕜 ![0, 1] (MvPolynomial.monomial βhat₁ 1)) = 4
    rw [hpart]
    exact hp1
  have ht2_deg : t₂.degree = 2 := by simp [t₂]
  have hγ₂_fert : Spde.spdeFertility γ₂ = -1 := by
    simp [γ₂, Finsupp.smul_single, hw₂, hw_mm]
  have hstep2 :
      Spde.spdeDerivAdj Unit 𝕜 ![2, 0] (MvPolynomial.monomial γ₂ (1 : 𝕜)) =
        MvPolynomial.monomial γ₁ 1 := by
    classical
    have h2m : ((), w₂) ≠ ((), w_mm) := fun h ↦ by
      have hc := congrArg (fun x : Unit × Spde.CanonWord 1 ↦ Spde.canonLength x.2) h
      rw [hw₂, hw_mm] at hc
      omega
    have hsupp : γ₂.support = {((), w₂), ((), w_mm)} := by
      rw [show γ₂ = Finsupp.single ((), w₂) 2 + Finsupp.single ((), w_mm) 1 by
        simp [γ₂, Finsupp.smul_single]]
      rw [Finsupp.support_add_eq (by simp [h2m]), Finsupp.support_single _ (by decide),
        Finsupp.support_single _ one_ne_zero]
      rfl
    have hf1 : w₂.2.support.filter (· ≤ ![2, 0]) = {![1, 0]} := by
      ext m
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.mem_singleton, w₂, ne_eq]
      constructor
      · rintro ⟨hm, _⟩
        by_contra hne
        simp [hne] at hm
      · rintro rfl
        exact ⟨by simp, fun i ↦ by fin_cases i <;> decide⟩
    have hf2 : w_mm.2.support.filter (· ≤ ![2, 0]) = ∅ := by
      ext m
      simp only [Finset.mem_filter, Finsupp.mem_support_iff, Finset.notMem_empty, iff_false,
        not_and, w_mm, Finsupp.smul_single, smul_eq_mul, mul_one]
      intro hm hle
      have hm_eq : m = ![0, 1] := by
        by_contra hne
        simp [hne] at hm
      subst hm_eq
      have h1 := hle 1
      simp at h1
    have hγ₁_w1 : γ₁ ((), w₁) = 1 := by
      have h12 : ((), w₁) ≠ ((), w₂) := fun h ↦ by
        have hc := congrArg (fun x : Unit × Spde.CanonWord 1 ↦ Spde.canonLength x.2) h
        rw [hw₁, hw₂] at hc
        omega
      have h1m : ((), w₁) ≠ ((), w_mm) := fun h ↦ by
        have hc := congrArg (fun x : Unit × Spde.CanonWord 1 ↦ Spde.canonLength x.2) h
        rw [hw₁, hw_mm] at hc
        omega
      simp [γ₁, h12, h1m]
    rw [Spde.spdeDerivAdj_monomial, hsupp, Finset.sum_pair h2m, hf2, Finset.sum_empty, add_zero,
      hf1, Finset.sum_singleton, MvPolynomial.elementaryShiftAdjoint_monomial]
    have hγ₂_w2 : 0 < γ₂ ((), w₂) := by simp [γ₂, Finsupp.smul_single, h2m]
    rw [ite_eq_left hγ₂_w2]
    have hw_sub : ((), (w₂.1 + (![2, 0] - ![1, 0]), w₂.2 - Finsupp.single ![1, 0] 1)) =
        ((), w₁) := by
      refine Prod.ext rfl (Prod.ext ?_ ?_)
      · ext i; fin_cases i <;> simp [w₂, w₁]
      · simp [w₂, w₁]
    have hsub_γ : γ₂ - Finsupp.single ((), w₂) 1 + Finsupp.single ((), w₁) 1 = γ₁ := by
      ext x
      simp only [γ₂, γ₁, two_smul, Finsupp.add_apply, Finsupp.tsub_apply]
      omega
    have hmf : Spde.multiFactorial (![2, 0] - ![1, 0]) = 1 := by
      rw [show (![2, 0] : Fin 2 → ℕ) - ![1, 0] = ![1, 0] by ext i; fin_cases i <;> rfl]
      simp [Spde.multiFactorial_def, Fin.prod_univ_two]
    rw [hw_sub, hsub_γ, hγ₁_w1, show w₂.2 ![1, 0] = 1 by simp [w₂], hmf]
    norm_num
  have hp2 :
      Spde.spdePair (Spde.spdeDerivOfTrees Unit 𝕜 t₂ (MvPolynomial.monomial βbar 1))
        (MvPolynomial.monomial γ₂ 1) = 4 := by
    rw [Spde.spdeDerivOfTrees_single, Function.iterate_succ_apply', Function.iterate_one,
      Spde.spdePair_spdeDeriv_eq, Spde.spdePair_spdeDeriv_eq, hstep2]
    have hstep1 := Spde.spdeDerivAdj_exSpde1_two_zero (𝕜 := 𝕜)
    dsimp only at hstep1
    change Spde.spdePair (MvPolynomial.monomial βbar 1)
      (Spde.spdeDerivAdj Unit 𝕜 ![2, 0] (MvPolynomial.monomial γ₁ 1)) = 4
    rw [hstep1, hself_βbar]
  refine ⟨hβbar_pop,
    ⟨ht1_deg, by rw [hγ₁_fert, ht1_deg]; norm_num, by rw [hγ₁_fert, ht1_deg]; norm_num, hp1,
      by rw [hp1]; norm_num⟩,
    ⟨by rw [hβhat₁_fert, ht1_deg]; norm_num, by rw [hβhat₁_fert, ht1_deg]; norm_num, hpf1,
      by rw [hpf1]; norm_num⟩,
    ⟨ht2_deg, by rw [hγ₂_fert, ht2_deg]; norm_num, by rw [hγ₂_fert, ht2_deg]; norm_num, hp2,
      by rw [hp2]; norm_num⟩⟩

end Erratum3

/-! ### 4. Erratum 4: Example `SPDE_1` Omitted `[0,1]` Term and `z_\ell` vs `z_{b^\ell}` -/

section Erratum4

/-- In `SPDE_1` at `\mathbf{n}_1 = [1, 0] + [0, 1] = [1, 1]`, the adjoint
`\bar{D}^{([1,1])}(z_{b_0} z_{[1,0]} z_{[0,1]^2})` contains the nonzero term
`2 z_{b_0 [0,1]} z_{b_0} z_{[1,0]}`, so it does not equal `z_{b_1} z_{b_0} z_{[0,1]^2}`. -/
theorem exSpde1_one_one_omitted_term_ne {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] :
    let w₁ : Spde.CanonWord 1 := (![1, 0], 0)
    let w₂ : Spde.CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w_mm : Spde.CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    let w_b1 : Spde.CanonWord 1 := (![0, 1], 0)
    let w_b0m : Spde.CanonWord 1 := (![1, 0], Finsupp.single ![0, 1] 1)
    let βbar0 : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w_mm) 1
    let γ_b1 : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), w_b1) 1 + Finsupp.single ((), w₁) 1 + Finsupp.single ((), w_mm) 1
    let γ_omit : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), w_b0m) 1 + Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1
    (Spde.spdeDerivAdj Unit 𝕜 ![1, 1] (MvPolynomial.monomial βbar0 1)).coeff γ_omit = 2 ∧
      (Spde.spdeDerivAdj Unit 𝕜 ![1, 1] (MvPolynomial.monomial βbar0 1)).coeff γ_omit ≠ 0 ∧
      (MvPolynomial.monomial γ_b1 (1 : 𝕜)).coeff γ_omit = 0 ∧
      Spde.spdeDerivAdj Unit 𝕜 ![1, 1] (MvPolynomial.monomial βbar0 1) ≠
        MvPolynomial.monomial γ_b1 1 := by
  intro w₁ w₂ w_mm w_b1 w_b0m βbar0 γ_b1 γ_omit
  have hne : γ_b1 ≠ γ_omit := by
    intro h
    have hc := congrArg (fun δ : (Unit × Spde.CanonWord 1) →₀ ℕ ↦ δ ((), w_b0m)) h
    have hne1 : w_b1 ≠ w_b0m := fun e ↦ by
      have hf := congrFun (congrArg Prod.fst e) 0
      simp [w_b1, w_b0m] at hf
    have hne2 : w₁ ≠ w_b0m := fun e ↦ by
      have hd := congrArg (fun w : Spde.CanonWord 1 ↦ w.2.degree) e
      simp [w₁, w_b0m] at hd
    have hne3 : w_mm ≠ w_b0m := fun e ↦ by
      have hf := congrFun (congrArg Prod.fst e) 0
      simp [w_mm, w_b0m] at hf
    have hne4 : w₂ ≠ w_b0m := fun e ↦ by
      have hf := congrFun (congrArg Prod.fst e) 0
      simp [w₂, w_b0m] at hf
    simp [γ_b1, γ_omit, hne1, hne2, hne3, hne4] at hc
  have hval := Spde.spdeDerivAdj_exSpde1_one_one (𝕜 := 𝕜)
  dsimp only at hval
  have hcoeff :
      (Spde.spdeDerivAdj Unit 𝕜 ![1, 1] (MvPolynomial.monomial βbar0 (1 : 𝕜))).coeff γ_omit =
        2 := by
    rw [hval, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_monomial,
      MvPolynomial.coeff_monomial, ite_eq_right hne, ite_eq_left rfl, zero_add]
  have hcoeff_b1 : (MvPolynomial.monomial γ_b1 (1 : 𝕜)).coeff γ_omit = 0 := by
    rw [MvPolynomial.coeff_monomial, ite_eq_right hne]
  refine ⟨hcoeff, by rw [hcoeff]; exact two_ne_zero, hcoeff_b1, fun heq ↦ ?_⟩
  have hc := congrArg (fun p : MvPolynomial (Unit × Spde.CanonWord 1) 𝕜 ↦ p.coeff γ_omit) heq
  rw [hcoeff, hcoeff_b1] at hc
  exact two_ne_zero hc

/-- In `SPDE_1`, the series expansion of `\bar{D}^{(\mathbf{n}+\ell)}(z_{b_0} z_{[1,0]}
z_{[0,1]^2})` puts nonzero coefficient (`2` for `\ell = [1,0]` and `1 / \ell!` otherwise) on the
populated multi-index `z_{b^\ell} z_{b_0} z_{[0,1]^2}`, whereas the unpopulated multi-index
`z_\ell z_{b_0} z_{[0,1]^2}` printed in the source has fertility `0 ≠ 1` and series coefficient `0`.
-/
theorem exSpde1_z_ell_vs_z_b_ell {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] (l : Fin 2 → ℕ) :
    let w₁ : Spde.CanonWord 1 := (![1, 0], 0)
    let w₂ : Spde.CanonWord 1 := (0, Finsupp.single ![1, 0] 1)
    let w_mm : Spde.CanonWord 1 := (0, 2 • Finsupp.single ![0, 1] 1)
    let βbar0 : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), w₁) 1 + Finsupp.single ((), w₂) 1 + Finsupp.single ((), w_mm) 1
    let γ_bl : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), (l, 0)) 1 + Finsupp.single ((), w₁) 1 + Finsupp.single ((), w_mm) 1
    let γ_l : (Unit × Spde.CanonWord 1) →₀ ℕ :=
      Finsupp.single ((), (0, Finsupp.single l 1)) 1 + Finsupp.single ((), w₁) 1 +
        Finsupp.single ((), w_mm) 1
    Spde.IsSpdePopulated γ_bl ∧
      ¬ Spde.IsSpdePopulated γ_l ∧
      Spde.spdeFertility γ_l = 0 ∧
      MvPowerSeries.coeff γ_bl
          (Spde.spdeDerivAdjFamilySeries Unit 𝕜 ![1, 0] (MvPolynomial.monomial βbar0 1)) =
        (if l = ![1, 0] then 2 else 1 / (Spde.multiFactorial l : 𝕜)) ∧
      MvPowerSeries.coeff γ_bl
          (Spde.spdeDerivAdjFamilySeries Unit 𝕜 ![1, 0] (MvPolynomial.monomial βbar0 1)) ≠ 0 ∧
      MvPowerSeries.coeff γ_l
          (Spde.spdeDerivAdjFamilySeries Unit 𝕜 ![1, 0] (MvPolynomial.monomial βbar0 1)) = 0 ∧
      γ_bl ≠ γ_l := by
  intro w₁ w₂ w_mm βbar0 γ_bl γ_l
  have hw₁ : Spde.canonLength w₁ = 0 := canonLength_b_zero ![1, 0]
  have hw₂ : Spde.canonLength w₂ = 1 := canonLength_single_n 0 ![1, 0]
  have hw_mm : Spde.canonLength w_mm = 2 := canonLength_two_single_n 0 ![0, 1]
  have hbl_pop : Spde.IsSpdePopulated γ_bl := by
    simp [γ_bl, Spde.isSpdePopulated_iff, hw₁, hw_mm, canonLength_b_zero l]
  have hl_fert : Spde.spdeFertility γ_l = 0 := by
    simp [γ_l, hw₁, hw_mm, canonLength_single_n 0 l]
  have hl_npop : ¬ Spde.IsSpdePopulated γ_l := by
    rw [Spde.isSpdePopulated_iff, hl_fert]
    decide
  have hβbar_fert : Spde.spdeFertility βbar0 = 0 := by
    simp [βbar0, hw₁, hw₂, hw_mm]
  have hc_bl := Spde.coeff_spdeDerivAdjFamilySeries_exSpde1 (𝕜 := 𝕜) l
  dsimp only at hc_bl
  have hc_bl_ne :
      MvPowerSeries.coeff γ_bl
          (Spde.spdeDerivAdjFamilySeries Unit 𝕜 ![1, 0] (MvPolynomial.monomial βbar0 1)) ≠ 0 := by
    rw [hc_bl]
    split_ifs
    · exact two_ne_zero
    · exact one_div_ne_zero (Nat.cast_ne_zero.mpr (Spde.multiFactorial_ne_zero l))
  have hc_l :
      MvPowerSeries.coeff γ_l
          (Spde.spdeDerivAdjFamilySeries Unit 𝕜 ![1, 0] (MvPolynomial.monomial βbar0 1)) = 0 := by
    rw [Spde.coeff_spdeDerivAdjFamilySeries]
    refine Finset.sum_eq_zero fun l' _ ↦ ?_
    change (Spde.spdeDerivAdj Unit 𝕜 (![1, 0] + l') (MvPolynomial.monomial βbar0 1)).coeff γ_l = 0
    refine MvPolynomial.notMem_support_iff.mp fun hmem ↦ ?_
    have hfer := Spde.spdeFertility_of_mem_support_spdeDerivAdj (![1, 0] + l') hmem
    rw [hβbar_fert, hl_fert] at hfer
    omega
  have hne : γ_bl ≠ γ_l := fun h ↦ by
    have hf := congrArg Spde.spdeFertility h
    rw [(Spde.isSpdePopulated_iff γ_bl).mp hbl_pop, hl_fert] at hf
    exact one_ne_zero hf
  exact ⟨hbl_pop, hl_npop, hl_fert, hc_bl, hc_bl_ne, hc_l, hne⟩

end Erratum4

/-! ### 5. Erratum 5: `\mathcal{M}_0` Missing Exponents `\alpha(0, w)` -/

section Erratum5

/-- Any square-free multi-index `α` (`∀ x, α x ≤ 1`) whose only `canonLength = 0` variable in
`α.support` is `(0, (0, 0))` and which contains at least one variable `x₀ ∈ α.support` with
`2 ≤ Spde.canonLength x₀.2` has `Spde.spdeFertility α ≤ 0`, hence cannot be populated. -/
theorem squareFree_canonLength_ge_two_not_isSpdePopulated {L : Type*} [Zero L] {d : ℕ}
    (α : (L × Spde.CanonWord d) →₀ ℕ) (hsq : ∀ x, α x ≤ 1)
    (hsupp : ∀ x ∈ α.support, x = (0, (0, 0)) ∨ 1 ≤ Spde.canonLength x.2)
    (hx₀ : ∃ x₀ ∈ α.support, 2 ≤ Spde.canonLength x₀.2) :
    Spde.spdeFertility α ≤ 0 ∧ ¬ Spde.IsSpdePopulated α := by
  classical
  obtain ⟨x₀, hx₀_supp, hx₀_len⟩ := hx₀
  let z0 : L × Spde.CanonWord d := (0, (0, 0))
  have hz0_len : Spde.canonLength z0.2 = 0 := Spde.canonLength_zero
  have hx₀_ne : x₀ ≠ z0 := fun h ↦ by
    have := congrArg (fun x : L × Spde.CanonWord d ↦ Spde.canonLength x.2) h
    rw [hz0_len] at this
    omega
  have hx₀_erase : x₀ ∈ α.support.erase z0 := Finset.mem_erase.mpr ⟨hx₀_ne, hx₀_supp⟩
  have hnonpos : ∀ x ∈ α.support.erase z0, (1 - (Spde.canonLength x.2 : ℤ)) * (α x : ℤ) ≤ 0 := by
    intro x hx
    have hxne : x ≠ z0 := Finset.ne_of_mem_erase hx
    have hlen : 1 ≤ Spde.canonLength x.2 :=
      (hsupp x (Finset.mem_of_mem_erase hx)).elim (fun h ↦ (hxne h).elim) id
    exact mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
  have hx₀_le : (1 - (Spde.canonLength x₀.2 : ℤ)) * (α x₀ : ℤ) ≤ -1 := by
    have hαx₀ : 1 ≤ α x₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx₀_supp)
    nlinarith
  have herase_le :
      ∑ x ∈ α.support.erase z0, (1 - (Spde.canonLength x.2 : ℤ)) * (α x : ℤ) ≤ -1 := by
    rw [← Finset.add_sum_erase _ _ hx₀_erase]
    have hrest :
        ∑ x ∈ (α.support.erase z0).erase x₀,
          (1 - (Spde.canonLength x.2 : ℤ)) * (α x : ℤ) ≤ 0 :=
      Finset.sum_nonpos fun x hx ↦ hnonpos x (Finset.mem_of_mem_erase hx)
    omega
  have hfert_le : Spde.spdeFertility α ≤ 0 := by
    rw [Spde.spdeFertility_def, Finsupp.sum]
    by_cases hz0_mem : z0 ∈ α.support
    · rw [← Finset.add_sum_erase _ _ hz0_mem, hz0_len]
      have hz0_sq : (α z0 : ℤ) ≤ 1 := Int.ofNat_le.mpr (hsq z0)
      omega
    · have hsub : α.support.erase z0 = α.support := Finset.erase_eq_of_notMem hz0_mem
      rw [← hsub]
      omega
  refine ⟨hfert_le, fun hpop ↦ ?_⟩
  rw [Spde.isSpdePopulated_iff] at hpop
  omega

/-- The populated `\mathcal{M}_0` multi-index
`α₀ = z_{(0, 0)}^2 z_{(0, [0]^2)}` has all support variables with first coordinate `0`,
yet has multiplicity `α₀ (0, (0, 0)) = 2 ≠ 1` and factorial `α₀! = 2 ≠ 1`. -/
theorem exBaseZero_multiplicity_two {L : Type*} [Zero L] {d : ℕ} :
    let z0 : L × Spde.CanonWord d := (0, (0, 0))
    let z_m2 : L × Spde.CanonWord d := (0, (0, 2 • Finsupp.single 0 1))
    let α₀ : (L × Spde.CanonWord d) →₀ ℕ :=
      2 • Finsupp.single z0 1 + Finsupp.single z_m2 1
    (∀ x ∈ α₀.support, x.1 = 0) ∧
      Spde.IsSpdePopulated α₀ ∧
      α₀ z0 = 2 ∧
      α₀ z0 ≠ 1 ∧
      MvPolynomial.degreeFactorialProd α₀ = 2 ∧
      MvPolynomial.degreeFactorialProd α₀ ≠ 1 := by
  classical
  intro z0 z_m2 α₀
  have hz0_len : Spde.canonLength z0.2 = 0 := Spde.canonLength_zero
  have hzm2_len : Spde.canonLength z_m2.2 = 2 := canonLength_two_single_n 0 0
  have hne : z0 ≠ z_m2 := fun h ↦ by
    have hc := congrArg (fun x : L × Spde.CanonWord d ↦ Spde.canonLength x.2) h
    rw [hz0_len, hzm2_len] at hc
    omega
  have hsupp : α₀.support = {z0, z_m2} := by
    rw [show α₀ = Finsupp.single z0 2 + Finsupp.single z_m2 1 by simp [α₀, Finsupp.smul_single]]
    rw [Finsupp.support_add_eq (by simp [hne]), Finsupp.support_single _ (by decide),
      Finsupp.support_single _ one_ne_zero]
    rfl
  have hfirst : ∀ x ∈ α₀.support, x.1 = 0 := by
    intro x hx
    rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> rfl
  have hpop : Spde.IsSpdePopulated α₀ := by
    simp [α₀, Spde.isSpdePopulated_iff, Finsupp.smul_single, hz0_len, hzm2_len]
  have hval : α₀ z0 = 2 := by simp [α₀, Finsupp.smul_single, hne]
  have hval_m2 : α₀ z_m2 = 1 := by simp [α₀, Finsupp.smul_single, hne.symm]
  have hfac : MvPolynomial.degreeFactorialProd α₀ = 2 := by
    rw [MvPolynomial.degreeFactorialProd_def, Finsupp.prod, hsupp, Finset.prod_pair hne,
      hval, hval_m2]
    decide
  exact ⟨hfirst, hpop, hval, by omega, hfac, by omega⟩

end Erratum5

end Papers.arxiv_2405_11314
