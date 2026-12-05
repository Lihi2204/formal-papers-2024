module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Soumitra Ghara, Surjit Kumar, and Shailesh
Trivedi, "A short note on similarity of operator-valued multishifts", arXiv:2401.12144 (v1),
https://arxiv.org/abs/2401.12144. Original paper copyright (c) 2024 Soumitra Ghara, Surjit Kumar,
and Shailesh Trivedi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_12144/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Papers.arxiv_2401_12144.Multishift

/-!
# Similarity and Unitary Equivalence of Operator-Valued Multishifts

Complete operator-weight criteria for similarity and unitary equivalence of coordinate
multiplication tuples on $\mathcal{H}^2(\mathscr{B})$ and operator-valued multishifts on
$\ell^2_H(\mathbb{N}^d)$, corresponding to Section 1 (Theorem 1.1) and Section 2 of
Ghara–Kumar–Trivedi (`arXiv:2401.12144v1`).

## Main declarations

* **Multi-index coordinate multiplication powers (`InnerProductSpace`)**:
  - `InnerProductSpace.coordMulPow`, `InnerProductSpace.coordMulPow_monomial`,
    `InnerProductSpace.coordMulPow_coeff_self`: multi-index powers $\mathscr{M}_z^\alpha$ on
    `WeightedFormalSeries B` and their action on monomials and degree-$\alpha$ coefficients.
* **Similarity criteria (`InnerProductSpace`)**:
  - `InnerProductSpace.coordMulTuple_areSimilar_iff`,
    `InnerProductSpace.coordMulTuple_areSimilar_iff_gramOp`: necessary and sufficient Loewner
    sandwich inequality $m_1 C^* B_\alpha^* B_\alpha C \le \tilde{B}_\alpha^* \tilde{B}_\alpha
    \le m_2 C^* B_\alpha^* B_\alpha C$ for similarity of $\mathscr{M}_z$ on
    $\mathcal{H}^2(\mathscr{B})$ and $\mathcal{H}^2(\tilde{\mathscr{B}})$.
  - `InnerProductSpace.multishiftTuple_areSimilar_iff`: moment-weight characterization of
    similarity between operator-valued multishifts on $\ell^2_H(\mathbb{N}^d)$ and
    $\ell^2_{\tilde{H}}(\mathbb{N}^d)$.
  - `InnerProductSpace.coordMulTuple_areSimilar_iff_diagonal`: characterization of similarity via
    an invertible coefficientwise diagonal operator $(X f)(z) = C^{-1} f(z)$.
* **Unitary equivalence, normalization analysis, and infinite-dimensional witness
  (`InnerProductSpace`)**:
  - `InnerProductSpace.unitary_gram_conj_iff_diagonal_unitary`,
    `InnerProductSpace.areUnitarilyEquivalent_of_diagonal_unitary`,
    `InnerProductSpace.areUnitarilyEquivalent_of_unitary_gram_conj`: unconditional equivalences and
    implications among unitary Gram conjugation, diagonal unitary intertwiners, and unitary
    equivalence of $\mathscr{M}_z$.
  - `InnerProductSpace.coordMulTuple_areUnitarilyEquivalent_iff`: exact unnormalized unitary
    equivalence characterization via an invertible operator $C : \tilde{H} \to H$ satisfying
    $\tilde{B}_\alpha^* \tilde{B}_\alpha = C^* B_\alpha^* B_\alpha C$.
  - `InnerProductSpace.cor23CounterexampleB`, `InnerProductSpace.cor23CounterexampleB'`,
    `InnerProductSpace.cor23Counterexample_areUnitarilyEquivalent`,
    `InnerProductSpace.cor23Counterexample_not_unitary_gram_conj`,
    `InnerProductSpace.cor23Counterexample_not_diagonal_unitary`: scalar counterexample ($d = 1$,
    $H = \tilde{H} = \mathbb{C}$, $B_\alpha = 2 I$, $\tilde{B}_\alpha = I$) showing that unitary
    equivalence of $\mathscr{M}_z$ does not force $C$ to be unitary without a degree-$0$
    normalization.
  - `InnerProductSpace.coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_unitary`,
    `InnerProductSpace.coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_eq_refl`,
    `InnerProductSpace.multishiftTuple_areUnitarilyEquivalent_iff`: normalized three-way `TFAE`
    equivalence under $B_0^* B_0 = I$ and $\tilde{B}_0^* \tilde{B}_0 = I$ (or $B_0 = I$ and
    $\tilde{B}_0 = I$), together with the resulting moment criterion for multishifts.
  - `InnerProductSpace.not_finiteDimensional_ell2Nat`,
    `InnerProductSpace.ell2NatBaseWeights`, `InnerProductSpace.ell2NatPerturbedWeights`,
    `InnerProductSpace.ell2NatWeights_areSimilar_and_not_unitarilyEquivalent`: explicit
    $2$-variable families on the infinite-dimensional Hilbert space $\ell^2(\mathbb{N})$ that are
    similar (with $B_0 = \tilde{B}_0 = I$) yet not unitarily equivalent.

## Source correspondence

* `main.tex` (`arXiv:2401.12144v1`):
  - Theorem 1.1 and equations (1), (6)–(8), (10)–(11):
    `InnerProductSpace.coordMulPow`, `InnerProductSpace.coordMulTuple_areSimilar_iff`,
    `InnerProductSpace.coordMulTuple_areSimilar_iff_gramOp`,
    `InnerProductSpace.multishiftTuple_areSimilar_iff`.
  - Corollary 2.2 (lines 285–287):
    `InnerProductSpace.coordMulTuple_areSimilar_iff_diagonal`.
  - Corollary 2.3 (lines 295–305; see `Papers/arxiv_2401_12144/README.md` under
    `## Formalization Notes` for the degree-0 normalization note and counterexample):
    `InnerProductSpace.unitary_gram_conj_iff_diagonal_unitary`,
    `InnerProductSpace.areUnitarilyEquivalent_of_unitary_gram_conj`,
    `InnerProductSpace.coordMulTuple_areUnitarilyEquivalent_iff`,
    `InnerProductSpace.coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_unitary`,
    `InnerProductSpace.coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_eq_refl`,
    `InnerProductSpace.multishiftTuple_areUnitarilyEquivalent_iff`.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal InnerProduct InnerProductSpace Topology

namespace Papers.arxiv_2401_12144

namespace InnerProductSpace

/-! ### Loewner order helpers for Gram operators -/

section OperatorOrderHelpers

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

private lemma inner_adjoint_comp_self_eq (S : H →L[ℂ] H₁) (x : H) :
    ⟪(S.adjoint ∘L S) x, x⟫_ℂ = ((‖S x‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K]
  norm_cast

private lemma smul_adjoint_comp_self_le_iff (S : H →L[ℂ] H₁) (T : H →L[ℂ] H₂) (c : ℝ) :
    c • (S.adjoint ∘L S) ≤ T.adjoint ∘L T ↔ ∀ x : H, c * ‖S x‖ ^ 2 ≤ ‖T x‖ ^ 2 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  have hre : ∀ r : ℝ, RCLike.re (r : ℂ) = r := Complex.ofReal_re
  have hinner : ∀ x : H,
      ⟪(T.adjoint ∘L T - c • (S.adjoint ∘L S)) x, x⟫_ℂ =
        ((‖T x‖ ^ 2 - c * ‖S x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [sub_apply, smul_apply, inner_sub_left, ← algebraMap_smul ℂ c ((S.adjoint ∘L S) x),
      RCLike.algebraMap_eq_ofReal, inner_smul_left, inner_adjoint_comp_self_eq,
      inner_adjoint_comp_self_eq]
    simp [Complex.conj_ofReal]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := (h x).2
    rw [hinner x, hre] at hx
    linarith
  · rw [hinner x, hre]
    exact ⟨rfl, sub_nonneg.mpr (h x)⟩

private lemma adjoint_comp_self_le_smul_iff (S : H →L[ℂ] H₁) (T : H →L[ℂ] H₂) (c : ℝ) :
    T.adjoint ∘L T ≤ c • (S.adjoint ∘L S) ↔ ∀ x : H, ‖T x‖ ^ 2 ≤ c * ‖S x‖ ^ 2 := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff_complex]
  have hre : ∀ r : ℝ, RCLike.re (r : ℂ) = r := Complex.ofReal_re
  have hinner : ∀ x : H,
      ⟪(c • (S.adjoint ∘L S) - T.adjoint ∘L T) x, x⟫_ℂ =
        ((c * ‖S x‖ ^ 2 - ‖T x‖ ^ 2 : ℝ) : ℂ) := fun x ↦ by
    rw [sub_apply, smul_apply, inner_sub_left, ← algebraMap_smul ℂ c ((S.adjoint ∘L S) x),
      RCLike.algebraMap_eq_ofReal, inner_smul_left, inner_adjoint_comp_self_eq,
      inner_adjoint_comp_self_eq]
    simp [Complex.conj_ofReal]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · have hx := (h x).2
    rw [hinner x, hre] at hx
    linarith
  · rw [hinner x, hre]
    exact ⟨rfl, sub_nonneg.mpr (h x)⟩

private lemma adjoint_comp_self_eq_iff_norm_eq (S : H →L[ℂ] H₁) (T : H →L[ℂ] H₂) :
    T.adjoint ∘L T = S.adjoint ∘L S ↔ ∀ x : H, ‖T x‖ = ‖S x‖ := by
  rw [le_antisymm_iff]
  have h1 := adjoint_comp_self_le_smul_iff S T 1
  have h2 := smul_adjoint_comp_self_le_iff S T 1
  rw [one_smul] at h1 h2
  rw [h1, h2]
  refine ⟨fun ⟨hle, hge⟩ x ↦ ?_, fun h ↦ ⟨fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · have hsq : ‖T x‖ ^ 2 = ‖S x‖ ^ 2 := le_antisymm (by simpa using hle x) (by simpa using hge x)
    have habs := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at habs
  · simp [h x]
  · simp [h x]

private lemma conj_gram_eq_comp_adjoint_comp (B₀ : H₁ →L[ℂ] H₁) (C : H →L[ℂ] H₁) :
    C.adjoint ∘L B₀.adjoint ∘L B₀ ∘L C = (B₀ ∘L C).adjoint ∘L (B₀ ∘L C) := by
  rw [ContinuousLinearMap.adjoint_comp]
  rfl

end OperatorOrderHelpers

/-! ### Multi-index powers $\mathscr{M}_z^\alpha$ and intertwiner structure -/

section CoordMulPow

variable {d : ℕ} {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Multi-index power $\mathscr{M}_z^\alpha = \mathscr{M}_{z_1}^{\alpha_1} \cdots
\mathscr{M}_{z_d}^{\alpha_d}$ of coordinate multiplication on `WeightedFormalSeries B`. -/
@[expose]
def coordMulPow (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (α : Fin d → ℕ) : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B :=
  ((List.finRange d).map fun j ↦ (coordMulTuple B hB j) ^ (α j)).prod

/-- Definitional unfolding of `InnerProductSpace.coordMulPow`. -/
theorem coordMulPow_def (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (α : Fin d → ℕ) :
    coordMulPow B hB α =
      ((List.finRange d).map fun j ↦ (coordMulTuple B hB j) ^ (α j)).prod :=
  rfl

@[simp]
theorem coordMulPow_zero (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B) :
    coordMulPow B hB 0 = ContinuousLinearMap.id ℂ (WeightedFormalSeries B) := by
  rw [coordMulPow_def]
  have h : (List.map (fun j ↦ coordMulTuple B hB j ^ (0 : Fin d → ℕ) j) (List.finRange d)) =
      List.replicate d (1 : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B) := by
    simp [List.map_const']
  rw [h, List.prod_replicate, one_pow]
  rfl

private lemma coordMulTuple_pow_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (hB : IsBoundedCoordMul B) (j : Fin d) (n : ℕ) (β : Fin d → ℕ) (x : H) :
    ((coordMulTuple B hB j) ^ n) (WeightedFormalSeries.monomial B β x) =
      WeightedFormalSeries.monomial B (β + n • (Pi.single j 1 : Fin d → ℕ)) x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, coordMulTuple_monomial, add_smul, one_smul, add_assoc]

private lemma list_prod_coordMulTuple_pow_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H))
    (hB : IsBoundedCoordMul B) (α : Fin d → ℕ) (l : List (Fin d)) (β : Fin d → ℕ) (x : H) :
    ((l.map fun j ↦ (coordMulTuple B hB j) ^ (α j)).prod) (WeightedFormalSeries.monomial B β x) =
      WeightedFormalSeries.monomial B
        (β + (l.map fun j ↦ α j • (Pi.single j 1 : Fin d → ℕ)).sum) x := by
  induction l generalizing β with
  | nil => simp
  | cons j tl ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih,
      coordMulTuple_pow_monomial, List.map_cons, List.sum_cons, add_assoc,
      add_comm ((tl.map _).sum)]

/-- Action of $\mathscr{M}_z^\alpha$ on a monomial $x z^\beta$. -/
@[simp]
theorem coordMulPow_monomial (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (α β : Fin d → ℕ) (x : H) :
    coordMulPow B hB α (WeightedFormalSeries.monomial B β x) =
      WeightedFormalSeries.monomial B (β + α) x := by
  rw [coordMulPow_def, list_prod_coordMulTuple_pow_monomial]
  have hsum : ((List.finRange d).map fun j ↦ α j • (Pi.single j 1 : Fin d → ℕ)).sum = α := by
    rw [← Fin.sum_univ_def]
    ext k
    simp [Pi.single_apply]
  rw [hsum]

theorem coordMulPow_monomial_zero (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (α : Fin d → ℕ) (x : H) :
    coordMulPow B hB α (WeightedFormalSeries.monomial B 0 x) =
      WeightedFormalSeries.monomial B α x := by
  rw [coordMulPow_monomial, zero_add]

/-- The $\alpha$-th coefficient of $\mathscr{M}_z^\alpha f$ equals the constant coefficient
`f.coeff 0`. -/
@[simp]
theorem coordMulPow_coeff_self (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (hB : IsBoundedCoordMul B)
    (α : Fin d → ℕ) (f : WeightedFormalSeries B) :
    (coordMulPow B hB α f).coeff α = f.coeff 0 := by
  classical
  let L : WeightedFormalSeries B →L[ℂ] H :=
    (WeightedFormalSeries.evalCoeff B α).comp (coordMulPow B hB α)
  have h1 : HasSum (fun γ ↦ L (WeightedFormalSeries.monomial B γ (f.coeff γ))) (L f) :=
    (WeightedFormalSeries.hasSum_monomial_coeff f).map L.toLinearMap L.continuous
  have hterm : (fun γ : Fin d → ℕ ↦ L (WeightedFormalSeries.monomial B γ (f.coeff γ))) =
      fun γ : Fin d → ℕ ↦ if γ = 0 then f.coeff 0 else 0 := by
    funext γ
    change (coordMulPow B hB α (WeightedFormalSeries.monomial B γ (f.coeff γ))).coeff α = _
    rw [coordMulPow_monomial, WeightedFormalSeries.monomial_coeff]
    by_cases hγ : γ = 0
    · subst hγ; simp
    · have hne : α ≠ γ + α := fun heq ↦ hγ <| funext fun i ↦ by
        have hi : α i = γ i + α i := congrArg (· i) heq
        change γ i = 0
        omega
      simp [hγ, hne]
  rw [hterm] at h1
  exact h1.unique (hasSum_ite_eq 0 (f.coeff 0))

private lemma intertwiner_comp_pow
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    {hB : IsBoundedCoordMul B} {hB' : IsBoundedCoordMul B'}
    {Y : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B'}
    (hY : ∀ j : Fin d, Y ∘L coordMulTuple B hB j = coordMulTuple B' hB' j ∘L Y)
    (j : Fin d) (n : ℕ) :
    Y ∘L ((coordMulTuple B hB j) ^ n) = ((coordMulTuple B' hB' j) ^ n) ∘L Y := by
  induction n with
  | zero => ext f; simp
  | succ n ih =>
    calc Y ∘L ((coordMulTuple B hB j) ^ (n + 1))
        = (Y ∘L coordMulTuple B hB j) ∘L ((coordMulTuple B hB j) ^ n) := by
          rw [pow_succ']; rfl
      _ = (coordMulTuple B' hB' j ∘L Y) ∘L ((coordMulTuple B hB j) ^ n) := by rw [hY j]
      _ = coordMulTuple B' hB' j ∘L (Y ∘L ((coordMulTuple B hB j) ^ n)) := rfl
      _ = coordMulTuple B' hB' j ∘L (((coordMulTuple B' hB' j) ^ n) ∘L Y) := by rw [ih]
      _ = ((coordMulTuple B' hB' j) ^ (n + 1)) ∘L Y := by rw [pow_succ']; rfl

private lemma intertwiner_comp_coordMulPow
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    {hB : IsBoundedCoordMul B} {hB' : IsBoundedCoordMul B'}
    {Y : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B'}
    (hY : ∀ j : Fin d, Y ∘L coordMulTuple B hB j = coordMulTuple B' hB' j ∘L Y)
    (α : Fin d → ℕ) :
    Y ∘L coordMulPow B hB α = coordMulPow B' hB' α ∘L Y := by
  rw [coordMulPow_def, coordMulPow_def]
  suffices ∀ l : List (Fin d),
      Y ∘L ((l.map fun j ↦ (coordMulTuple B hB j) ^ (α j)).prod) =
        ((l.map fun j ↦ (coordMulTuple B' hB' j) ^ (α j)).prod) ∘L Y from
    this (List.finRange d)
  intro l
  induction l with
  | nil => ext f; simp
  | cons j tl ih =>
    simp only [List.map_cons, List.prod_cons]
    calc Y ∘L (((coordMulTuple B hB j) ^ (α j)) *
            (tl.map fun i ↦ (coordMulTuple B hB i) ^ (α i)).prod)
        = (Y ∘L ((coordMulTuple B hB j) ^ (α j))) ∘L
            (tl.map fun i ↦ (coordMulTuple B hB i) ^ (α i)).prod := rfl
      _ = (((coordMulTuple B' hB' j) ^ (α j)) ∘L Y) ∘L
            (tl.map fun i ↦ (coordMulTuple B hB i) ^ (α i)).prod := by
          rw [intertwiner_comp_pow hY j (α j)]
      _ = ((coordMulTuple B' hB' j) ^ (α j)) ∘L
            (Y ∘L (tl.map fun i ↦ (coordMulTuple B hB i) ^ (α i)).prod) := rfl
      _ = ((coordMulTuple B' hB' j) ^ (α j)) ∘L
            (((tl.map fun i ↦ (coordMulTuple B' hB' i) ^ (α i)).prod) ∘L Y) := by rw [ih]
      _ = (((coordMulTuple B' hB' j) ^ (α j)) *
            (tl.map fun i ↦ (coordMulTuple B' hB' i) ^ (α i)).prod) ∘L Y := rfl

private lemma intertwiner_monomial_coeff_zero_of_ne_zero
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    {hB : IsBoundedCoordMul B} {hB' : IsBoundedCoordMul B'}
    {Y : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B'}
    (hY : ∀ j : Fin d, Y ∘L coordMulTuple B hB j = coordMulTuple B' hB' j ∘L Y)
    {β : Fin d → ℕ} (hβ : β ≠ 0) (x : H) :
    (Y (WeightedFormalSeries.monomial B β x)).coeff 0 = 0 := by
  have ⟨j, hj⟩ : ∃ j : Fin d, β j ≠ 0 := by
    by_contra! hall
    exact hβ (funext hall)
  have hβ_eq : (β - Pi.single j 1) + Pi.single j 1 = β := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)
    · simp [hij]
  have hmon : WeightedFormalSeries.monomial B β x =
      coordMulTuple B hB j (WeightedFormalSeries.monomial B (β - Pi.single j 1) x) := by
    rw [coordMulTuple_monomial, hβ_eq]
  rw [hmon]
  have hinter := DFunLike.congr_fun (hY j)
    (WeightedFormalSeries.monomial B (β - Pi.single j 1) x)
  simp only [ContinuousLinearMap.comp_apply] at hinter
  rw [hinter, coordMulTuple_coeff, formalCoordMul_apply_zero j _ rfl]

private lemma intertwiner_coeff_zero_eq
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    {hB : IsBoundedCoordMul B} {hB' : IsBoundedCoordMul B'}
    {Y : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B'}
    (hY : ∀ j : Fin d, Y ∘L coordMulTuple B hB j = coordMulTuple B' hB' j ∘L Y)
    (f : WeightedFormalSeries B) :
    (Y f).coeff 0 = (Y (WeightedFormalSeries.monomial B 0 (f.coeff 0))).coeff 0 := by
  classical
  let L : WeightedFormalSeries B →L[ℂ] H' := (WeightedFormalSeries.evalCoeff B' 0).comp Y
  have h1 : HasSum (fun β ↦ L (WeightedFormalSeries.monomial B β (f.coeff β))) (L f) :=
    (WeightedFormalSeries.hasSum_monomial_coeff f).map L.toLinearMap L.continuous
  have hterm : (fun β : Fin d → ℕ ↦ L (WeightedFormalSeries.monomial B β (f.coeff β))) =
      fun β : Fin d → ℕ ↦
        if β = 0 then (Y (WeightedFormalSeries.monomial B 0 (f.coeff 0))).coeff 0 else 0 := by
    funext β
    by_cases hβ : β = 0
    · subst hβ; simp [L]
    · simp only [hβ, ↓reduceIte, L, ContinuousLinearMap.comp_apply,
        WeightedFormalSeries.evalCoeff_apply]
      exact intertwiner_monomial_coeff_zero_of_ne_zero hY hβ (f.coeff β)
  rw [hterm] at h1
  exact h1.unique (hasSum_ite_eq 0 _)

private lemma intertwiner_monomial_coeff_self_eq
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    {hB : IsBoundedCoordMul B} {hB' : IsBoundedCoordMul B'}
    {Y : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B'}
    (hY : ∀ j : Fin d, Y ∘L coordMulTuple B hB j = coordMulTuple B' hB' j ∘L Y)
    (α : Fin d → ℕ) (x : H) :
    (Y (WeightedFormalSeries.monomial B α x)).coeff α =
      (Y (WeightedFormalSeries.monomial B 0 x)).coeff 0 := by
  rw [← coordMulPow_monomial_zero B hB α x]
  have hinter := DFunLike.congr_fun (intertwiner_comp_coordMulPow hY α)
    (WeightedFormalSeries.monomial B 0 x)
  simp only [ContinuousLinearMap.comp_apply] at hinter
  rw [hinter, coordMulPow_coeff_self]

private lemma symm_intertwines
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    {hB : IsBoundedCoordMul B} {hB' : IsBoundedCoordMul B'}
    (X : WeightedFormalSeries B ≃L[ℂ] WeightedFormalSeries B')
    (hX : ∀ j : Fin d, (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B') ∘L
      coordMulTuple B hB j = coordMulTuple B' hB' j ∘L
        (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B')) :
    ∀ j : Fin d, (X.symm : WeightedFormalSeries B' →L[ℂ] WeightedFormalSeries B) ∘L
      coordMulTuple B' hB' j = coordMulTuple B hB j ∘L
        (X.symm : WeightedFormalSeries B' →L[ℂ] WeightedFormalSeries B) := by
  intro j
  refine ContinuousLinearMap.ext fun g ↦ X.injective ?_
  have hg := DFunLike.congr_fun (hX j) (X.symm g)
  simpa [ContinuousLinearMap.comp_apply] using hg.symm

/-- Extract the constant-term invertible operator $C : \tilde{H} \simeq_L H$ from a bounded
invertible intertwiner $X : \mathcal{H}^2(\mathscr{B}) \simeq_L \mathcal{H}^2(\tilde{\mathscr{B}})$,
together with its norm-comparison bounds against `‖X‖` and `‖X.symm‖`. -/
private lemma exists_constantTermEquiv_of_intertwiner
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    {hB : IsBoundedCoordMul B} {hB' : IsBoundedCoordMul B'}
    (X : WeightedFormalSeries B ≃L[ℂ] WeightedFormalSeries B')
    (hX : ∀ j : Fin d, (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B') ∘L
      coordMulTuple B hB j = coordMulTuple B' hB' j ∘L
        (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B')) :
    ∃ C : H' ≃L[ℂ] H, ∀ (α : Fin d → ℕ) (y : H'),
      ‖B' α y‖ ≤ ‖(X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B')‖ * ‖B α (C y)‖ ∧
      ‖B α (C y)‖ ≤
        ‖(X.symm : WeightedFormalSeries B' →L[ℂ] WeightedFormalSeries B)‖ * ‖B' α y‖ := by
  let Y₁ : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B' := X
  let Y₂ : WeightedFormalSeries B' →L[ℂ] WeightedFormalSeries B := X.symm
  have hY₂ := symm_intertwines X hX
  let C_map : H' →L[ℂ] H :=
    (WeightedFormalSeries.evalCoeff B 0).comp (Y₂.comp (WeightedFormalSeries.monomial B' 0))
  let D_map : H →L[ℂ] H' :=
    (WeightedFormalSeries.evalCoeff B' 0).comp (Y₁.comp (WeightedFormalSeries.monomial B 0))
  have hCD : C_map.comp D_map = ContinuousLinearMap.id ℂ H := by
    ext x
    change (Y₂ (WeightedFormalSeries.monomial B' 0
      ((Y₁ (WeightedFormalSeries.monomial B 0 x)).coeff 0))).coeff 0 = x
    rw [← intertwiner_coeff_zero_eq hY₂ (Y₁ (WeightedFormalSeries.monomial B 0 x))]
    change (X.symm (X (WeightedFormalSeries.monomial B 0 x))).coeff 0 = x
    rw [ContinuousLinearEquiv.symm_apply_apply, WeightedFormalSeries.monomial_coeff_self]
  have hDC : D_map.comp C_map = ContinuousLinearMap.id ℂ H' := by
    ext y
    change (Y₁ (WeightedFormalSeries.monomial B 0
      ((Y₂ (WeightedFormalSeries.monomial B' 0 y)).coeff 0))).coeff 0 = y
    rw [← intertwiner_coeff_zero_eq hX (Y₂ (WeightedFormalSeries.monomial B' 0 y))]
    change (X (X.symm (WeightedFormalSeries.monomial B' 0 y))).coeff 0 = y
    rw [ContinuousLinearEquiv.apply_symm_apply, WeightedFormalSeries.monomial_coeff_self]
  let C : H' ≃L[ℂ] H := ContinuousLinearEquiv.equivOfInverse' C_map D_map hCD hDC
  have hC_apply : ∀ y : H', C y = C_map y := fun _ ↦ rfl
  refine ⟨C, fun α y ↦ ⟨?_, ?_⟩⟩
  · have hcoeff : (Y₁ (WeightedFormalSeries.monomial B α (C y))).coeff α = y := by
      rw [intertwiner_monomial_coeff_self_eq hX α (C y), hC_apply]
      exact DFunLike.congr_fun hDC y
    calc ‖B' α y‖
        = ‖B' α ((Y₁ (WeightedFormalSeries.monomial B α (C y))).coeff α)‖ := by rw [hcoeff]
      _ ≤ ‖Y₁ (WeightedFormalSeries.monomial B α (C y))‖ :=
          WeightedFormalSeries.norm_evalCoeff_apply_le B' α _
      _ ≤ ‖Y₁‖ * ‖WeightedFormalSeries.monomial B α (C y)‖ := Y₁.le_opNorm _
      _ = ‖Y₁‖ * ‖B α (C y)‖ := by rw [WeightedFormalSeries.norm_monomial]
  · have hcoeff : (Y₂ (WeightedFormalSeries.monomial B' α y)).coeff α = C y := by
      rw [intertwiner_monomial_coeff_self_eq hY₂ α y, hC_apply]
      rfl
    calc ‖B α (C y)‖
        = ‖B α ((Y₂ (WeightedFormalSeries.monomial B' α y)).coeff α)‖ := by rw [hcoeff]
      _ ≤ ‖Y₂ (WeightedFormalSeries.monomial B' α y)‖ :=
          WeightedFormalSeries.norm_evalCoeff_apply_le B α _
      _ ≤ ‖Y₂‖ * ‖WeightedFormalSeries.monomial B' α y‖ := Y₂.le_opNorm _
      _ = ‖Y₂‖ * ‖B' α y‖ := by rw [WeightedFormalSeries.norm_monomial]

private lemma diagonal_intertwines
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B')
    (L : H →ₗ[ℂ] H') (Y : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B')
    (hY : ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ), (Y f).coeff α = L (f.coeff α))
    (j : Fin d) :
    Y ∘L coordMulTuple B hB j = coordMulTuple B' hB' j ∘L Y := by
  ext f α
  simp only [ContinuousLinearMap.comp_apply, hY, coordMulTuple_coeff]
  by_cases hα : α j = 0
  · simp [hα]
  · simp [hα, hY]

private def mkDiagonalCLM
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    (L : H →L[ℂ] H') {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ (α : Fin d → ℕ) (x : H), ‖B' α (L x)‖ ≤ M * ‖B α x‖) :
    WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B' :=
  have hmem : ∀ f : WeightedFormalSeries B,
      ∃ hf : Memℓp (fun α ↦ B' α (L (f.coeff α))) 2,
        ‖(⟨fun α ↦ L (f.coeff α), hf⟩ : WeightedFormalSeries B')‖ ≤ M * ‖f‖ := by
    intro f
    let u : lp (fun _ : Fin d → ℕ ↦ H) 2 := WeightedFormalSeries.toLp B f
    have hpt : ∀ α : Fin d → ℕ, ‖B' α (L (f.coeff α))‖ ≤ ‖((M : ℂ) • u) α‖ := fun α ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_of_nonneg hM]
      exact hnorm α (f.coeff α)
    have hf : Memℓp (fun α ↦ B' α (L (f.coeff α))) 2 :=
      Memℓp.mono' (lp.memℓp ((M : ℂ) • u)) hpt
    refine ⟨hf, ?_⟩
    let g : WeightedFormalSeries B' := ⟨fun α ↦ L (f.coeff α), hf⟩
    calc ‖g‖
        = ‖WeightedFormalSeries.toLp B' g‖ := (WeightedFormalSeries.norm_toLp g).symm
      _ ≤ ‖(M : ℂ) • u‖ := lp.norm_mono (by norm_num) hpt
      _ ≤ ‖(M : ℂ)‖ * ‖u‖ := lp.norm_const_smul_le (by norm_num) (M : ℂ) u
      _ = M * ‖f‖ := by rw [Complex.norm_of_nonneg hM, WeightedFormalSeries.norm_toLp]
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun α ↦ L (f.coeff α), (hmem f).1⟩
      map_add' := fun f₁ f₂ ↦ by ext α; simp [map_add]
      map_smul' := fun c f ↦ by ext α; simp [map_smul] }
    M fun f ↦ (hmem f).2

private lemma mkDiagonalCLM_coeff
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    (L : H →L[ℂ] H') {M : ℝ} (hM : 0 ≤ M)
    (hnorm : ∀ (α : Fin d → ℕ) (x : H), ‖B' α (L x)‖ ≤ M * ‖B α x‖)
    (f : WeightedFormalSeries B) (α : Fin d → ℕ) :
    (mkDiagonalCLM L hM hnorm f).coeff α = L (f.coeff α) :=
  rfl

private def mkDiagonalEquiv
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    (C : H' ≃L[ℂ] H) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hlower : ∀ (α : Fin d → ℕ) (y : H'), m₁ * ‖B α (C y)‖ ^ 2 ≤ ‖B' α y‖ ^ 2)
    (hupper : ∀ (α : Fin d → ℕ) (y : H'), ‖B' α y‖ ^ 2 ≤ m₂ * ‖B α (C y)‖ ^ 2) :
    WeightedFormalSeries B ≃L[ℂ] WeightedFormalSeries B' := by
  have hfwd_bound : ∀ (α : Fin d → ℕ) (x : H),
      ‖B' α (C.symm x)‖ ≤ Real.sqrt m₂ * ‖B α x‖ := fun α x ↦ by
    have h := hupper α (C.symm x)
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    have hsq : ‖B' α (C.symm x)‖ ^ 2 ≤ (Real.sqrt m₂ * ‖B α x‖) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt hm₂.le]
    have habs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at habs
  have hinv_bound : ∀ (α : Fin d → ℕ) (y : H'),
      ‖B α (C y)‖ ≤ Real.sqrt m₁⁻¹ * ‖B' α y‖ := fun α y ↦ by
    have h : ‖B α (C y)‖ ^ 2 ≤ m₁⁻¹ * ‖B' α y‖ ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀' hm₁]
      exact hlower α y
    have hsq : ‖B α (C y)‖ ^ 2 ≤ (Real.sqrt m₁⁻¹ * ‖B' α y‖) ^ 2 := by
      rwa [mul_pow, Real.sq_sqrt (inv_nonneg.mpr hm₁.le)]
    have habs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at habs
  let X_fwd := mkDiagonalCLM (B := B) (B' := B') (C.symm : H →L[ℂ] H')
    (Real.sqrt_nonneg m₂) hfwd_bound
  let X_inv := mkDiagonalCLM (B := B') (B' := B) (C : H' →L[ℂ] H)
    (Real.sqrt_nonneg m₁⁻¹) hinv_bound
  exact ContinuousLinearEquiv.equivOfInverse' X_fwd X_inv
    (ContinuousLinearMap.ext fun g ↦ WeightedFormalSeries.ext <| funext fun α ↦ by
      change C.symm (C (g.coeff α)) = g.coeff α
      exact C.symm_apply_apply (g.coeff α))
    (ContinuousLinearMap.ext fun f ↦ WeightedFormalSeries.ext <| funext fun α ↦ by
      change C (C.symm (f.coeff α)) = f.coeff α
      exact C.apply_symm_apply (f.coeff α))

private lemma mkDiagonalEquiv_coeff
    {B : (Fin d → ℕ) → (H ≃L[ℂ] H)} {B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')}
    (C : H' ≃L[ℂ] H) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hlower : ∀ (α : Fin d → ℕ) (y : H'), m₁ * ‖B α (C y)‖ ^ 2 ≤ ‖B' α y‖ ^ 2)
    (hupper : ∀ (α : Fin d → ℕ) (y : H'), ‖B' α y‖ ^ 2 ≤ m₂ * ‖B α (C y)‖ ^ 2)
    (f : WeightedFormalSeries B) (α : Fin d → ℕ) :
    (mkDiagonalEquiv C hm₁ hm₂ hlower hupper f).coeff α = C.symm (f.coeff α) :=
  rfl

end CoordMulPow

/-! ### Similarity criteria for $\mathscr{M}_z$ and operator-valued multishifts -/

section SimilarityTheorem

variable {d : ℕ} {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Two bounded coordinate multiplication tuples $\mathscr{M}_z$ on $\mathcal{H}^2(\mathscr{B})$
and $\mathcal{H}^2(\tilde{\mathscr{B}})$ are similar if and only if there exist a bounded
invertible operator $C : \tilde{H} \simeq_L H$ and positive constants $m_1, m_2 > 0$ such that
$m_1 C^* B_\alpha^* B_\alpha C \le \tilde{B}_\alpha^* \tilde{B}_\alpha \le
m_2 C^* B_\alpha^* B_\alpha C$ for every multi-index $\alpha \in \mathbb{N}^d$. -/
theorem coordMulTuple_areSimilar_iff
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H'))
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B') :
    ContinuousLinearMap.AreSimilarTuple (coordMulTuple B hB) (coordMulTuple B' hB') ↔
      ∃ C : H' ≃L[ℂ] H, ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ α : Fin d → ℕ,
        m₁ • ((C : H' →L[ℂ] H).adjoint ∘L (B α : H →L[ℂ] H).adjoint ∘L
            (B α : H →L[ℂ] H) ∘L (C : H' →L[ℂ] H)) ≤
          (B' α : H' →L[ℂ] H').adjoint ∘L (B' α : H' →L[ℂ] H') ∧
        (B' α : H' →L[ℂ] H').adjoint ∘L (B' α : H' →L[ℂ] H') ≤
          m₂ • ((C : H' →L[ℂ] H).adjoint ∘L (B α : H →L[ℂ] H).adjoint ∘L
            (B α : H →L[ℂ] H) ∘L (C : H' →L[ℂ] H)) := by
  constructor
  · rintro ⟨X, hX⟩
    obtain ⟨C, hC⟩ := exists_constantTermEquiv_of_intertwiner X hX
    rcases subsingleton_or_nontrivial H' with hsub | hnt
    · refine ⟨C, 1, one_pos, 1, one_pos, fun α ↦ ⟨?_, ?_⟩⟩ <;>
      · rw [conj_gram_eq_comp_adjoint_comp]
        try rw [smul_adjoint_comp_self_le_iff]
        try rw [adjoint_comp_self_le_smul_iff]
        intro y
        rw [Subsingleton.elim y 0]
        simp
    · obtain ⟨y₀, hy₀⟩ := exists_ne (0 : H')
      let Y₁ : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B' := X
      let Y₂ : WeightedFormalSeries B' →L[ℂ] WeightedFormalSeries B := X.symm
      have hf₀_ne : WeightedFormalSeries.monomial B 0 (C y₀) ≠ 0 := by
        intro h0
        have hcy : C y₀ = 0 := by
          simpa using congrArg (fun f ↦ f.coeff 0) h0
        exact hy₀ (C.injective (hcy.trans C.map_zero.symm))
      have hg₀_ne : WeightedFormalSeries.monomial B' 0 y₀ ≠ 0 := by
        intro h0
        have hy : y₀ = 0 := by
          simpa using congrArg (fun g ↦ g.coeff 0) h0
        exact hy₀ hy
      have hY₁_pos : 0 < ‖Y₁‖ := by
        have hne : Y₁ (WeightedFormalSeries.monomial B 0 (C y₀)) ≠ 0 :=
          fun h ↦ hf₀_ne (X.injective (h.trans X.map_zero.symm))
        have hpos : 0 < ‖Y₁ (WeightedFormalSeries.monomial B 0 (C y₀))‖ :=
          norm_pos_iff.mpr hne
        have hle := Y₁.le_opNorm (WeightedFormalSeries.monomial B 0 (C y₀))
        nlinarith [norm_nonneg (WeightedFormalSeries.monomial B 0 (C y₀))]
      have hY₂_pos : 0 < ‖Y₂‖ := by
        have hne : Y₂ (WeightedFormalSeries.monomial B' 0 y₀) ≠ 0 :=
          fun h ↦ hg₀_ne (X.symm.injective (h.trans X.symm.map_zero.symm))
        have hpos : 0 < ‖Y₂ (WeightedFormalSeries.monomial B' 0 y₀)‖ :=
          norm_pos_iff.mpr hne
        have hle := Y₂.le_opNorm (WeightedFormalSeries.monomial B' 0 y₀)
        nlinarith [norm_nonneg (WeightedFormalSeries.monomial B' 0 y₀)]
      refine ⟨C, (‖Y₂‖ ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_pos hY₂_pos),
        ‖Y₁‖ ^ 2, sq_pos_of_pos hY₁_pos, fun α ↦ ?_⟩
      rw [conj_gram_eq_comp_adjoint_comp, smul_adjoint_comp_self_le_iff,
        adjoint_comp_self_le_smul_iff]
      refine ⟨fun y ↦ ?_, fun y ↦ ?_⟩
      · have h2 := (hC α y).2
        have hsq : ‖B α (C y)‖ ^ 2 ≤ ‖Y₂‖ ^ 2 * ‖B' α y‖ ^ 2 := by
          calc ‖B α (C y)‖ ^ 2
              ≤ (‖Y₂‖ * ‖B' α y‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h2 2
            _ = ‖Y₂‖ ^ 2 * ‖B' α y‖ ^ 2 := mul_pow _ _ 2
        rw [inv_mul_eq_div, div_le_iff₀' (sq_pos_of_pos hY₂_pos)]
        exact hsq
      · have h1 := (hC α y).1
        calc ‖B' α y‖ ^ 2
            ≤ (‖Y₁‖ * ‖B α (C y)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = ‖Y₁‖ ^ 2 * ‖B α (C y)‖ ^ 2 := mul_pow _ _ 2
  · rintro ⟨C, m₁, hm₁, m₂, hm₂, hBounds⟩
    have hlower : ∀ (α : Fin d → ℕ) (y : H'), m₁ * ‖B α (C y)‖ ^ 2 ≤ ‖B' α y‖ ^ 2 := by
      intro α
      have h := (hBounds α).1
      rwa [conj_gram_eq_comp_adjoint_comp, smul_adjoint_comp_self_le_iff] at h
    have hupper : ∀ (α : Fin d → ℕ) (y : H'), ‖B' α y‖ ^ 2 ≤ m₂ * ‖B α (C y)‖ ^ 2 := by
      intro α
      have h := (hBounds α).2
      rwa [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_le_smul_iff] at h
    let X := mkDiagonalEquiv C hm₁ hm₂ hlower hupper
    refine ⟨X, fun j ↦ ?_⟩
    exact diagonal_intertwines hB hB' C.symm.toLinearMap
      (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B')
      (mkDiagonalEquiv_coeff C hm₁ hm₂ hlower hupper) j

/-- Reformulation of `coordMulTuple_areSimilar_iff` in terms of `InnerProductSpace.gramOp`. -/
theorem coordMulTuple_areSimilar_iff_gramOp
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H'))
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B') :
    ContinuousLinearMap.AreSimilarTuple (coordMulTuple B hB) (coordMulTuple B' hB') ↔
      ∃ C : H' ≃L[ℂ] H, ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ α : Fin d → ℕ,
        m₁ • ((C : H' →L[ℂ] H).adjoint ∘L (gramOp (B α) : H →L[ℂ] H) ∘L (C : H' →L[ℂ] H)) ≤
          (gramOp (B' α) : H' →L[ℂ] H') ∧
        (gramOp (B' α) : H' →L[ℂ] H') ≤
          m₂ • ((C : H' →L[ℂ] H).adjoint ∘L (gramOp (B α) : H →L[ℂ] H) ∘L (C : H' →L[ℂ] H)) := by
  rw [coordMulTuple_areSimilar_iff]
  simp only [gramOp_coe, ContinuousLinearMap.comp_assoc]

/-- Two operator-valued multishifts on $\ell^2_H(\mathbb{N}^d)$ and
$\ell^2_{\tilde{H}}(\mathbb{N}^d)$ with invertible operator weights are similar if and only if
their associated moment weights satisfy the uniform Loewner sandwich inequality. -/
theorem multishiftTuple_areSimilar_iff
    (A : OperatorMultishiftWeights d H) (A' : OperatorMultishiftWeights d H') :
    ContinuousLinearMap.AreSimilarTuple (multishiftTuple A) (multishiftTuple A') ↔
      ∃ C : H' ≃L[ℂ] H, ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ α : Fin d → ℕ,
        m₁ • ((C : H' →L[ℂ] H).adjoint ∘L (momentWeights A α : H →L[ℂ] H).adjoint ∘L
            (momentWeights A α : H →L[ℂ] H) ∘L (C : H' →L[ℂ] H)) ≤
          (momentWeights A' α : H' →L[ℂ] H').adjoint ∘L (momentWeights A' α : H' →L[ℂ] H') ∧
        (momentWeights A' α : H' →L[ℂ] H').adjoint ∘L (momentWeights A' α : H' →L[ℂ] H') ≤
          m₂ • ((C : H' →L[ℂ] H).adjoint ∘L (momentWeights A α : H →L[ℂ] H).adjoint ∘L
            (momentWeights A α : H →L[ℂ] H) ∘L (C : H' →L[ℂ] H)) := by
  rw [(areUnitarilyEquivalentTuple_multishiftTuple A).areSimilarTuple_iff
    (areUnitarilyEquivalentTuple_multishiftTuple A'),
    coordMulTuple_areSimilar_iff]

/-- Bounded coordinate multiplication tuples $\mathscr{M}_z$ on $\mathcal{H}^2(\mathscr{B})$ and
$\mathcal{H}^2(\tilde{\mathscr{B}})$ are similar if and only if there exists a bounded invertible
operator $C : \tilde{H} \simeq_L H$ such that the coefficientwise map $(X f)(z) = C^{-1} f(z)$
defines a bounded invertible linear equivalence $\mathcal{H}^2(\mathscr{B}) \simeq_L
\mathcal{H}^2(\tilde{\mathscr{B}})$. -/
theorem coordMulTuple_areSimilar_iff_diagonal
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H'))
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B') :
    ContinuousLinearMap.AreSimilarTuple (coordMulTuple B hB) (coordMulTuple B' hB') ↔
      ∃ (C : H' ≃L[ℂ] H) (X : WeightedFormalSeries B ≃L[ℂ] WeightedFormalSeries B'),
        ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
          (X f).coeff α = C.symm (f.coeff α) := by
  constructor
  · intro hsim
    rw [coordMulTuple_areSimilar_iff] at hsim
    obtain ⟨C, m₁, hm₁, m₂, hm₂, hBounds⟩ := hsim
    have hlower : ∀ (α : Fin d → ℕ) (y : H'), m₁ * ‖B α (C y)‖ ^ 2 ≤ ‖B' α y‖ ^ 2 := by
      intro α
      have h := (hBounds α).1
      rwa [conj_gram_eq_comp_adjoint_comp, smul_adjoint_comp_self_le_iff] at h
    have hupper : ∀ (α : Fin d → ℕ) (y : H'), ‖B' α y‖ ^ 2 ≤ m₂ * ‖B α (C y)‖ ^ 2 := by
      intro α
      have h := (hBounds α).2
      rwa [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_le_smul_iff] at h
    exact ⟨C, mkDiagonalEquiv C hm₁ hm₂ hlower hupper,
      mkDiagonalEquiv_coeff C hm₁ hm₂ hlower hupper⟩
  · rintro ⟨C, X, hX⟩
    refine ⟨X, fun j ↦ ?_⟩
    exact diagonal_intertwines hB hB' C.symm.toLinearMap
      (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B') hX j

end SimilarityTheorem

/-! ### Unitary equivalence, degree-$0$ normalization, and sharp characterizations -/

section UnitaryEquivalence

variable {d : ℕ} {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- Unconditional equivalence between unitary Gram conjugation
$\tilde{B}_\alpha^* \tilde{B}_\alpha = V^* B_\alpha^* B_\alpha V$ and the existence of a unitary
coefficientwise diagonal operator $(X f)(z) = V^* f(z)$ from $\mathcal{H}^2(\mathscr{B})$ onto
$\mathcal{H}^2(\tilde{\mathscr{B}})$. -/
theorem unitary_gram_conj_iff_diagonal_unitary
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H')) :
    (∃ V : H' ≃ₗᵢ[ℂ] H, ∀ α : Fin d → ℕ,
        (B' α : H' →L[ℂ] H').adjoint ∘L (B' α : H' →L[ℂ] H') =
          (V : H' →L[ℂ] H).adjoint ∘L (B α : H →L[ℂ] H).adjoint ∘L
            (B α : H →L[ℂ] H) ∘L (V : H' →L[ℂ] H)) ↔
      ∃ (V : H' ≃ₗᵢ[ℂ] H) (X : WeightedFormalSeries B ≃ₗᵢ[ℂ] WeightedFormalSeries B'),
        ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
          (X f).coeff α = (V : H' →L[ℂ] H).adjoint (f.coeff α) := by
  constructor
  · rintro ⟨V, hV⟩
    have hnorm : ∀ (α : Fin d → ℕ) (y : H'), ‖B' α y‖ = ‖B α (V y)‖ := fun α ↦ by
      have h := hV α
      rwa [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_eq_iff_norm_eq] at h
    have hnorm_symm : ∀ (α : Fin d → ℕ) (x : H), ‖B' α (V.symm x)‖ = ‖B α x‖ := fun α x ↦ by
      simpa using hnorm α (V.symm x)
    have hmem_fwd : ∀ f : WeightedFormalSeries B,
        Memℓp (fun α ↦ B' α ((V : H' →L[ℂ] H).adjoint (f.coeff α))) 2 := fun f ↦ by
      refine Memℓp.mono' f.mem_ell2 fun α ↦ ?_
      rw [LinearIsometryEquiv.adjoint_eq_symm]
      exact (hnorm_symm α (f.coeff α)).le
    have hmem_inv : ∀ g : WeightedFormalSeries B',
        Memℓp (fun α ↦ B α (V (g.coeff α))) 2 := fun g ↦
      Memℓp.mono' g.mem_ell2 fun α ↦ (hnorm α (g.coeff α)).symm.le
    let X_lin : WeightedFormalSeries B ≃ₗ[ℂ] WeightedFormalSeries B' :=
      { toFun := fun f ↦ ⟨fun α ↦ (V : H' →L[ℂ] H).adjoint (f.coeff α), hmem_fwd f⟩
        invFun := fun g ↦ ⟨fun α ↦ V (g.coeff α), hmem_inv g⟩
        map_add' := fun f₁ f₂ ↦ by ext α; simp [map_add]
        map_smul' := fun c f ↦ by ext α; simp [map_smul]
        left_inv := fun f ↦ by ext α; simp [LinearIsometryEquiv.adjoint_eq_symm]
        right_inv := fun g ↦ by ext α; simp [LinearIsometryEquiv.adjoint_eq_symm] }
    let X : WeightedFormalSeries B ≃ₗᵢ[ℂ] WeightedFormalSeries B' :=
      { __ := X_lin
        norm_map' := fun f ↦ by
          have hsq : ‖X_lin f‖ ^ 2 = ‖f‖ ^ 2 := by
            rw [WeightedFormalSeries.norm_sq_eq_tsum, WeightedFormalSeries.norm_sq_eq_tsum]
            congr 1
            funext α
            change ‖B' α ((V : H' →L[ℂ] H).adjoint (f.coeff α))‖ ^ 2 = _
            rw [LinearIsometryEquiv.adjoint_eq_symm]
            exact congrArg (· ^ 2) (hnorm_symm α (f.coeff α))
          have habs := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at habs }
    exact ⟨V, X, fun _ _ ↦ rfl⟩
  · rintro ⟨V, X, hX⟩
    refine ⟨V, fun α ↦ ?_⟩
    rw [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_eq_iff_norm_eq]
    intro y
    have hX_mon : X (WeightedFormalSeries.monomial B α (V y)) =
        WeightedFormalSeries.monomial B' α y := by
      ext β
      rw [hX, LinearIsometryEquiv.adjoint_eq_symm, WeightedFormalSeries.monomial_coeff,
        WeightedFormalSeries.monomial_coeff]
      by_cases hβα : β = α
      · subst hβα; simp
      · simp [hβα]
    calc ‖B' α y‖
        = ‖WeightedFormalSeries.monomial B' α y‖ := (WeightedFormalSeries.norm_monomial B' α y).symm
      _ = ‖X (WeightedFormalSeries.monomial B α (V y))‖ := by rw [← hX_mon]
      _ = ‖WeightedFormalSeries.monomial B α (V y)‖ := X.norm_map _
      _ = ‖B α (V y)‖ := WeightedFormalSeries.norm_monomial B α (V y)

/-- A unitary coefficientwise diagonal operator $(X f)(z) = V^* f(z)$ intertwines coordinate
multiplication and therefore witnesses unitary equivalence of $\mathscr{M}_z$ on
$\mathcal{H}^2(\mathscr{B})$ and $\mathcal{H}^2(\tilde{\mathscr{B}})$. -/
theorem areUnitarilyEquivalent_of_diagonal_unitary
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H'))
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B')
    (h : ∃ (V : H' ≃ₗᵢ[ℂ] H) (X : WeightedFormalSeries B ≃ₗᵢ[ℂ] WeightedFormalSeries B'),
      ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
        (X f).coeff α = (V : H' →L[ℂ] H).adjoint (f.coeff α)) :
    ContinuousLinearMap.AreUnitarilyEquivalentTuple
      (coordMulTuple B hB) (coordMulTuple B' hB') := by
  obtain ⟨V, X, hX⟩ := h
  exact ⟨X, fun j ↦ diagonal_intertwines hB hB' (V : H' →L[ℂ] H).adjoint.toLinearMap
    (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B') hX j⟩

/-- Unitary Gram conjugation $\tilde{B}_\alpha^* \tilde{B}_\alpha = V^* B_\alpha^* B_\alpha V$
unconditionally implies unitary equivalence of $\mathscr{M}_z$ on $\mathcal{H}^2(\mathscr{B})$
and $\mathcal{H}^2(\tilde{\mathscr{B}})$. -/
theorem areUnitarilyEquivalent_of_unitary_gram_conj
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H'))
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B')
    (h : ∃ V : H' ≃ₗᵢ[ℂ] H, ∀ α : Fin d → ℕ,
      (B' α : H' →L[ℂ] H').adjoint ∘L (B' α : H' →L[ℂ] H') =
        (V : H' →L[ℂ] H).adjoint ∘L (B α : H →L[ℂ] H).adjoint ∘L
          (B α : H →L[ℂ] H) ∘L (V : H' →L[ℂ] H)) :
    ContinuousLinearMap.AreUnitarilyEquivalentTuple (coordMulTuple B hB) (coordMulTuple B' hB') :=
  areUnitarilyEquivalent_of_diagonal_unitary B B' hB hB'
    ((unitary_gram_conj_iff_diagonal_unitary B B').mp h)

/-- Unnormalized unitary equivalence characterization: bounded coordinate multiplication tuples
$\mathscr{M}_z$ on $\mathcal{H}^2(\mathscr{B})$ and $\mathcal{H}^2(\tilde{\mathscr{B}})$ are
unitarily equivalent if and only if there exists a bounded invertible operator
$C : \tilde{H} \simeq_L H$ satisfying $\tilde{B}_\alpha^* \tilde{B}_\alpha =
C^* B_\alpha^* B_\alpha C$ for every $\alpha \in \mathbb{N}^d$. -/
theorem coordMulTuple_areUnitarilyEquivalent_iff
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H'))
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B') :
    ContinuousLinearMap.AreUnitarilyEquivalentTuple (coordMulTuple B hB) (coordMulTuple B' hB') ↔
      ∃ C : H' ≃L[ℂ] H, ∀ α : Fin d → ℕ,
        (B' α : H' →L[ℂ] H').adjoint ∘L (B' α : H' →L[ℂ] H') =
          (C : H' →L[ℂ] H).adjoint ∘L (B α : H →L[ℂ] H).adjoint ∘L
            (B α : H →L[ℂ] H) ∘L (C : H' →L[ℂ] H) := by
  constructor
  · rintro ⟨U, hU⟩
    let X : WeightedFormalSeries B ≃L[ℂ] WeightedFormalSeries B' := U.toContinuousLinearEquiv
    have hX : ∀ j : Fin d, (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B') ∘L
        coordMulTuple B hB j = coordMulTuple B' hB' j ∘L
          (X : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B') := hU
    let Y₁ : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B' := X
    let Y₂ : WeightedFormalSeries B' →L[ℂ] WeightedFormalSeries B := X.symm
    have hY₂ := symm_intertwines X hX
    let C_map : H' →L[ℂ] H :=
      (WeightedFormalSeries.evalCoeff B 0).comp (Y₂.comp (WeightedFormalSeries.monomial B' 0))
    let D_map : H →L[ℂ] H' :=
      (WeightedFormalSeries.evalCoeff B' 0).comp (Y₁.comp (WeightedFormalSeries.monomial B 0))
    have hCD : C_map.comp D_map = ContinuousLinearMap.id ℂ H := by
      ext x
      change (Y₂ (WeightedFormalSeries.monomial B' 0
        ((Y₁ (WeightedFormalSeries.monomial B 0 x)).coeff 0))).coeff 0 = x
      rw [← intertwiner_coeff_zero_eq hY₂ (Y₁ (WeightedFormalSeries.monomial B 0 x))]
      change (U.symm (U (WeightedFormalSeries.monomial B 0 x))).coeff 0 = x
      rw [LinearIsometryEquiv.symm_apply_apply, WeightedFormalSeries.monomial_coeff_self]
    have hDC : D_map.comp C_map = ContinuousLinearMap.id ℂ H' := by
      ext y
      change (Y₁ (WeightedFormalSeries.monomial B 0
        ((Y₂ (WeightedFormalSeries.monomial B' 0 y)).coeff 0))).coeff 0 = y
      rw [← intertwiner_coeff_zero_eq hX (Y₂ (WeightedFormalSeries.monomial B' 0 y))]
      change (U (U.symm (WeightedFormalSeries.monomial B' 0 y))).coeff 0 = y
      rw [LinearIsometryEquiv.apply_symm_apply, WeightedFormalSeries.monomial_coeff_self]
    let C : H' ≃L[ℂ] H := ContinuousLinearEquiv.equivOfInverse' C_map D_map hCD hDC
    refine ⟨C, fun α ↦ ?_⟩
    rw [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_eq_iff_norm_eq]
    intro y
    have hC_apply : C y = C_map y := rfl
    have hcoeff₁ : (U (WeightedFormalSeries.monomial B α (C y))).coeff α = y := by
      change (Y₁ (WeightedFormalSeries.monomial B α (C y))).coeff α = y
      rw [intertwiner_monomial_coeff_self_eq hX α (C y), hC_apply]
      exact DFunLike.congr_fun hDC y
    have hcoeff₂ : (U.symm (WeightedFormalSeries.monomial B' α y)).coeff α = C y := by
      change (Y₂ (WeightedFormalSeries.monomial B' α y)).coeff α = C y
      rw [intertwiner_monomial_coeff_self_eq hY₂ α y, hC_apply]
      rfl
    have hle₁ : ‖B' α y‖ ≤ ‖B α (C y)‖ := by
      calc ‖B' α y‖
          = ‖B' α ((U (WeightedFormalSeries.monomial B α (C y))).coeff α)‖ := by rw [hcoeff₁]
        _ ≤ ‖U (WeightedFormalSeries.monomial B α (C y))‖ :=
            WeightedFormalSeries.norm_evalCoeff_apply_le B' α _
        _ = ‖WeightedFormalSeries.monomial B α (C y)‖ := U.norm_map _
        _ = ‖B α (C y)‖ := WeightedFormalSeries.norm_monomial B α (C y)
    have hle₂ : ‖B α (C y)‖ ≤ ‖B' α y‖ := by
      calc ‖B α (C y)‖
          = ‖B α ((U.symm (WeightedFormalSeries.monomial B' α y)).coeff α)‖ := by rw [hcoeff₂]
        _ ≤ ‖U.symm (WeightedFormalSeries.monomial B' α y)‖ :=
            WeightedFormalSeries.norm_evalCoeff_apply_le B α _
        _ = ‖WeightedFormalSeries.monomial B' α y‖ := U.symm.norm_map _
        _ = ‖B' α y‖ := WeightedFormalSeries.norm_monomial B' α y
    exact le_antisymm hle₁ hle₂
  · rintro ⟨C, hC⟩
    have hnorm : ∀ (α : Fin d → ℕ) (y : H'), ‖B' α y‖ = ‖B α (C y)‖ := fun α ↦ by
      have h := hC α
      rwa [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_eq_iff_norm_eq] at h
    have hnorm_symm : ∀ (α : Fin d → ℕ) (x : H), ‖B' α (C.symm x)‖ = ‖B α x‖ := fun α x ↦ by
      simpa using hnorm α (C.symm x)
    have hmem_fwd : ∀ f : WeightedFormalSeries B,
        Memℓp (fun α ↦ B' α (C.symm (f.coeff α))) 2 := fun f ↦
      Memℓp.mono' f.mem_ell2 fun α ↦ (hnorm_symm α (f.coeff α)).le
    have hmem_inv : ∀ g : WeightedFormalSeries B',
        Memℓp (fun α ↦ B α (C (g.coeff α))) 2 := fun g ↦
      Memℓp.mono' g.mem_ell2 fun α ↦ (hnorm α (g.coeff α)).symm.le
    let U_lin : WeightedFormalSeries B ≃ₗ[ℂ] WeightedFormalSeries B' :=
      { toFun := fun f ↦ ⟨fun α ↦ C.symm (f.coeff α), hmem_fwd f⟩
        invFun := fun g ↦ ⟨fun α ↦ C (g.coeff α), hmem_inv g⟩
        map_add' := fun f₁ f₂ ↦ by ext α; simp [map_add]
        map_smul' := fun c f ↦ by ext α; simp [map_smul]
        left_inv := fun f ↦ by ext α; simp
        right_inv := fun g ↦ by ext α; simp }
    let U : WeightedFormalSeries B ≃ₗᵢ[ℂ] WeightedFormalSeries B' :=
      { __ := U_lin
        norm_map' := fun f ↦ by
          have hsq : ‖U_lin f‖ ^ 2 = ‖f‖ ^ 2 := by
            rw [WeightedFormalSeries.norm_sq_eq_tsum, WeightedFormalSeries.norm_sq_eq_tsum]
            congr 1
            funext α
            exact congrArg (· ^ 2) (hnorm_symm α (f.coeff α))
          have habs := congrArg Real.sqrt hsq
          rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at habs }
    exact ⟨U, fun j ↦ diagonal_intertwines hB hB' C.symm.toLinearMap
      (U : WeightedFormalSeries B →L[ℂ] WeightedFormalSeries B') (fun _ _ ↦ rfl) j⟩

/-- Scalar weight sequence $B_\alpha = 2 I$ on $\mathbb{C}$ ($d = 1$) demonstrating the necessity
of degree-$0$ normalization for unitary Gram conjugation. -/
@[expose]
def cor23CounterexampleB : (Fin 1 → ℕ) → (ℂ ≃L[ℂ] ℂ) :=
  fun _ ↦ Units.mk0 (2 : ℂ) two_ne_zero • ContinuousLinearEquiv.refl ℂ ℂ

/-- Identity weight sequence $\tilde{B}_\alpha = I$ on $\mathbb{C}$ ($d = 1$) paired with
`cor23CounterexampleB`. -/
@[expose]
def cor23CounterexampleB' : (Fin 1 → ℕ) → (ℂ ≃L[ℂ] ℂ) :=
  fun _ ↦ ContinuousLinearEquiv.refl ℂ ℂ

/-- Coordinate multiplication is bounded on `WeightedFormalSeries cor23CounterexampleB`. -/
theorem cor23Counterexample_isBounded : IsBoundedCoordMul cor23CounterexampleB := by
  rw [isBoundedCoordMul_iff_bddAbove]
  intro j
  refine ⟨1, ?_⟩
  rintro _ ⟨α, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  have hz : ((cor23CounterexampleB (α + Pi.single j 1) : ℂ →L[ℂ] ℂ) ∘L
      ((cor23CounterexampleB α).symm : ℂ →L[ℂ] ℂ)) z = z := by
    change cor23CounterexampleB (α + Pi.single j 1) ((cor23CounterexampleB α).symm z) = z
    simp [cor23CounterexampleB]
  rw [hz, one_mul]

/-- Coordinate multiplication is bounded on `WeightedFormalSeries cor23CounterexampleB'`. -/
theorem cor23Counterexample_isBounded' : IsBoundedCoordMul cor23CounterexampleB' := by
  rw [isBoundedCoordMul_iff_bddAbove]
  intro j
  refine ⟨1, ?_⟩
  rintro _ ⟨α, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  simp [cor23CounterexampleB']

/-- The coordinate shifts associated with $B_\alpha = 2 I$ and $\tilde{B}_\alpha = I$ on
$\mathbb{C}$ are unitarily equivalent. -/
theorem cor23Counterexample_areUnitarilyEquivalent :
    ContinuousLinearMap.AreUnitarilyEquivalentTuple
      (coordMulTuple cor23CounterexampleB cor23Counterexample_isBounded)
      (coordMulTuple cor23CounterexampleB' cor23Counterexample_isBounded') := by
  rw [coordMulTuple_areUnitarilyEquivalent_iff]
  refine ⟨Units.mk0 (2⁻¹ : ℂ) (inv_ne_zero two_ne_zero) • ContinuousLinearEquiv.refl ℂ ℂ,
    fun α ↦ ?_⟩
  rw [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_eq_iff_norm_eq]
  intro z
  change ‖cor23CounterexampleB' α z‖ =
    ‖cor23CounterexampleB α
      ((Units.mk0 (2⁻¹ : ℂ) (inv_ne_zero two_ne_zero) • ContinuousLinearEquiv.refl ℂ ℂ) z)‖
  simp [cor23CounterexampleB, cor23CounterexampleB']

/-- No unitary operator $V : \mathbb{C} \simeq_{\ell i} \mathbb{C}$ satisfies
$\tilde{B}_\alpha^* \tilde{B}_\alpha = V^* B_\alpha^* B_\alpha V$ for `cor23CounterexampleB` and
`cor23CounterexampleB'`. -/
theorem cor23Counterexample_not_unitary_gram_conj :
    ¬ ∃ V : ℂ ≃ₗᵢ[ℂ] ℂ, ∀ α : Fin 1 → ℕ,
        (cor23CounterexampleB' α : ℂ →L[ℂ] ℂ).adjoint ∘L
            (cor23CounterexampleB' α : ℂ →L[ℂ] ℂ) =
          (V : ℂ →L[ℂ] ℂ).adjoint ∘L (cor23CounterexampleB α : ℂ →L[ℂ] ℂ).adjoint ∘L
            (cor23CounterexampleB α : ℂ →L[ℂ] ℂ) ∘L (V : ℂ →L[ℂ] ℂ) := by
  rintro ⟨V, hV⟩
  have h0 := hV 0
  rw [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_eq_iff_norm_eq] at h0
  have h1 := h0 (1 : ℂ)
  change ‖cor23CounterexampleB' 0 (1 : ℂ)‖ = ‖cor23CounterexampleB 0 (V (1 : ℂ))‖ at h1
  simp only [cor23CounterexampleB', ContinuousLinearEquiv.refl_apply, norm_one,
    cor23CounterexampleB, ContinuousLinearEquiv.smul_apply, Units.val_mk0, norm_smul,
    LinearIsometryEquiv.norm_map] at h1
  norm_num at h1

/-- No unitary operator $V : \mathbb{C} \simeq_{\ell i} \mathbb{C}$ induces a unitary
coefficientwise map $(X f)(z) = V^* f(z)$ between `WeightedFormalSeries cor23CounterexampleB` and
`WeightedFormalSeries cor23CounterexampleB'`. -/
theorem cor23Counterexample_not_diagonal_unitary :
    ¬ ∃ (V : ℂ ≃ₗᵢ[ℂ] ℂ)
        (X : WeightedFormalSeries cor23CounterexampleB ≃ₗᵢ[ℂ]
          WeightedFormalSeries cor23CounterexampleB'),
      ∀ (f : WeightedFormalSeries cor23CounterexampleB) (α : Fin 1 → ℕ),
        (X f).coeff α = (V : ℂ →L[ℂ] ℂ).adjoint (f.coeff α) :=
  mt (unitary_gram_conj_iff_diagonal_unitary cor23CounterexampleB cor23CounterexampleB').mpr
    cor23Counterexample_not_unitary_gram_conj

/-- Under the isometric degree-$0$ normalization $B_0^* B_0 = I$ and
$\tilde{B}_0^* \tilde{B}_0 = I$, unitary equivalence of $\mathscr{M}_z$, unitary Gram conjugation
$\tilde{B}_\alpha^* \tilde{B}_\alpha = V^* B_\alpha^* B_\alpha V$, and unitary diagonal
equivalence $(X f)(z) = V^* f(z)$ are mutually equivalent. -/
theorem coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_unitary
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H'))
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B')
    (hB0 : (B 0 : H →L[ℂ] H).adjoint ∘L (B 0 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H)
    (hB'0 : (B' 0 : H' →L[ℂ] H').adjoint ∘L (B' 0 : H' →L[ℂ] H') = ContinuousLinearMap.id ℂ H') :
    List.TFAE
      [ContinuousLinearMap.AreUnitarilyEquivalentTuple (coordMulTuple B hB) (coordMulTuple B' hB'),
       ∃ V : H' ≃ₗᵢ[ℂ] H, ∀ α : Fin d → ℕ,
         (B' α : H' →L[ℂ] H').adjoint ∘L (B' α : H' →L[ℂ] H') =
           (V : H' →L[ℂ] H).adjoint ∘L (B α : H →L[ℂ] H).adjoint ∘L
             (B α : H →L[ℂ] H) ∘L (V : H' →L[ℂ] H),
       ∃ (V : H' ≃ₗᵢ[ℂ] H) (X : WeightedFormalSeries B ≃ₗᵢ[ℂ] WeightedFormalSeries B'),
         ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
           (X f).coeff α = (V : H' →L[ℂ] H).adjoint (f.coeff α)] := by
  tfae_have 1 → 2 := by
    intro hu
    obtain ⟨C, hC⟩ := (coordMulTuple_areUnitarilyEquivalent_iff B B' hB hB').mp hu
    have hnormB0 : ∀ x : H, ‖B 0 x‖ = ‖x‖ :=
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (B 0 : H →L[ℂ] H)).mpr hB0
    have hnormB'0 : ∀ y : H', ‖B' 0 y‖ = ‖y‖ :=
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self (B' 0 : H' →L[ℂ] H')).mpr hB'0
    have hC0 := hC 0
    rw [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_eq_iff_norm_eq] at hC0
    have hnormC : ∀ y : H', ‖C y‖ = ‖y‖ := fun y ↦ by
      have hy := hC0 y
      change ‖B' 0 y‖ = ‖B 0 (C y)‖ at hy
      rw [hnormB'0 y, hnormB0 (C y)] at hy
      exact hy.symm
    let V : H' ≃ₗᵢ[ℂ] H :=
      { __ := C.toLinearEquiv
        norm_map' := hnormC }
    have hVC : (V : H' →L[ℂ] H) = (C : H' →L[ℂ] H) := rfl
    exact ⟨V, fun α ↦ by rw [hVC]; exact hC α⟩
  tfae_have 2 ↔ 3 := unitary_gram_conj_iff_diagonal_unitary B B'
  tfae_have 2 → 1 := areUnitarilyEquivalent_of_unitary_gram_conj B B' hB hB'
  tfae_finish

/-- Specialization of `coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_unitary` to normalized
weight sequences satisfying $B_0 = I$ and $\tilde{B}_0 = I$. -/
theorem coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_eq_refl
    (B : (Fin d → ℕ) → (H ≃L[ℂ] H)) (B' : (Fin d → ℕ) → (H' ≃L[ℂ] H'))
    (hB : IsBoundedCoordMul B) (hB' : IsBoundedCoordMul B')
    (hB0 : B 0 = ContinuousLinearEquiv.refl ℂ H)
    (hB'0 : B' 0 = ContinuousLinearEquiv.refl ℂ H') :
    List.TFAE
      [ContinuousLinearMap.AreUnitarilyEquivalentTuple (coordMulTuple B hB) (coordMulTuple B' hB'),
       ∃ V : H' ≃ₗᵢ[ℂ] H, ∀ α : Fin d → ℕ,
         (B' α : H' →L[ℂ] H').adjoint ∘L (B' α : H' →L[ℂ] H') =
           (V : H' →L[ℂ] H).adjoint ∘L (B α : H →L[ℂ] H).adjoint ∘L
             (B α : H →L[ℂ] H) ∘L (V : H' →L[ℂ] H),
       ∃ (V : H' ≃ₗᵢ[ℂ] H) (X : WeightedFormalSeries B ≃ₗᵢ[ℂ] WeightedFormalSeries B'),
         ∀ (f : WeightedFormalSeries B) (α : Fin d → ℕ),
           (X f).coeff α = (V : H' →L[ℂ] H).adjoint (f.coeff α)] := by
  refine coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_unitary B B' hB hB' ?_ ?_
  · rw [hB0]; exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp fun _ ↦ rfl
  · rw [hB'0]; exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).mp fun _ ↦ rfl

/-- Two operator-valued multishifts on $\ell^2_H(\mathbb{N}^d)$ and
$\ell^2_{\tilde{H}}(\mathbb{N}^d)$ with invertible operator weights are unitarily equivalent if
and only if there exists a unitary operator $V : \tilde{H} \simeq_{\ell i} H$ conjugating the Gram
operators of their moment weights. -/
theorem multishiftTuple_areUnitarilyEquivalent_iff
    (A : OperatorMultishiftWeights d H) (A' : OperatorMultishiftWeights d H') :
    ContinuousLinearMap.AreUnitarilyEquivalentTuple (multishiftTuple A) (multishiftTuple A') ↔
      ∃ V : H' ≃ₗᵢ[ℂ] H, ∀ α : Fin d → ℕ,
        (momentWeights A' α : H' →L[ℂ] H').adjoint ∘L (momentWeights A' α : H' →L[ℂ] H') =
          (V : H' →L[ℂ] H).adjoint ∘L (momentWeights A α : H →L[ℂ] H).adjoint ∘L
            (momentWeights A α : H →L[ℂ] H) ∘L (V : H' →L[ℂ] H) := by
  have hu₁ := areUnitarilyEquivalentTuple_multishiftTuple A
  have hu₂ := areUnitarilyEquivalentTuple_multishiftTuple A'
  have htrans :
      ContinuousLinearMap.AreUnitarilyEquivalentTuple (multishiftTuple A) (multishiftTuple A') ↔
        ContinuousLinearMap.AreUnitarilyEquivalentTuple
          (coordMulTuple (momentWeights A) (isBoundedCoordMul_momentWeights A))
          (coordMulTuple (momentWeights A') (isBoundedCoordMul_momentWeights A')) :=
    ⟨fun h ↦ hu₁.symm.trans (h.trans hu₂), fun h ↦ hu₁.trans (h.trans hu₂.symm)⟩
  rw [htrans]
  exact (coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_eq_refl
    (momentWeights A) (momentWeights A')
    (isBoundedCoordMul_momentWeights A) (isBoundedCoordMul_momentWeights A')
    (momentWeights_zero A) (momentWeights_zero A')).out 1 2

end UnitaryEquivalence

/-! ### Infinite-dimensional non-vacuity witness on $\ell^2(\mathbb{N})$ -/

section InfiniteDimensionalWitness

/-- The complex sequence space $\ell^2(\mathbb{N})$ (`lp (fun _ : ℕ ↦ ℂ) 2`) is infinite-dimensional
over $\mathbb{C}$. -/
theorem not_finiteDimensional_ell2Nat :
    ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  have hortho : Orthonormal ℂ (fun n : ℕ ↦ (lp.single 2 n (1 : ℂ) : lp (fun _ : ℕ ↦ ℂ) 2)) := by
    refine ⟨fun n ↦ ?_, fun m n hmn ↦ ?_⟩
    · rw [lp.norm_single (by norm_num), norm_one]
    · dsimp only
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hmn, inner_zero_right]
  intro hfin
  exact Infinite.not_finite hortho.linearIndependent.finite

/-- Identity $2$-variable weight family $B_\alpha = I$ on $\ell^2(\mathbb{N})$. -/
@[expose]
def ell2NatBaseWeights :
    (Fin 2 → ℕ) → (lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun _ ↦ ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)

/-- Perturbed $2$-variable weight family $\tilde{B}_\alpha$ on $\ell^2(\mathbb{N})$ satisfying
$\tilde{B}_0 = I$, $\tilde{B}_\alpha = 2 I$ when $\alpha_0 + \alpha_1 = 1$, and
$\tilde{B}_\alpha = I$ otherwise. -/
@[expose]
def ell2NatPerturbedWeights :
    (Fin 2 → ℕ) → (lp (fun _ : ℕ ↦ ℂ) 2 ≃L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :=
  fun α ↦
    if α 0 + α 1 = 1 then
      Units.mk0 (2 : ℂ) two_ne_zero • ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
    else
      ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)

private lemma norm_two_smul_refl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) :
    ‖(Units.mk0 (2 : ℂ) two_ne_zero • ContinuousLinearEquiv.refl ℂ E) x‖ = 2 * ‖x‖ := by
  change ‖(2 : ℂ) • x‖ = 2 * ‖x‖
  rw [norm_smul]
  norm_num

private lemma norm_two_smul_refl_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (x : E) :
    ‖(Units.mk0 (2 : ℂ) two_ne_zero • ContinuousLinearEquiv.refl ℂ E).symm x‖ = 2⁻¹ * ‖x‖ := by
  change ‖((Units.mk0 (2 : ℂ) two_ne_zero)⁻¹ : ℂˣ).val • x‖ = 2⁻¹ * ‖x‖
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, norm_smul]
  norm_num

private lemma norm_ell2NatPerturbedWeights_le (α : Fin 2 → ℕ) (y : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖ell2NatPerturbedWeights α y‖ ≤ 2 * ‖y‖ := by
  rw [ell2NatPerturbedWeights]
  by_cases h : α 0 + α 1 = 1
  · simp only [h, ↓reduceIte, norm_two_smul_refl, le_refl]
  · simp only [h, ↓reduceIte, ContinuousLinearEquiv.refl_apply]
    linarith [norm_nonneg y]

private lemma norm_ell2NatPerturbedWeights_symm_le (α : Fin 2 → ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ‖(ell2NatPerturbedWeights α).symm x‖ ≤ ‖x‖ := by
  rw [ell2NatPerturbedWeights]
  by_cases h : α 0 + α 1 = 1
  · simp only [h, ↓reduceIte, norm_two_smul_refl_symm]
    linarith [norm_nonneg x]
  · simp only [h, ↓reduceIte, ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply,
      le_refl]

/-- Coordinate multiplication is bounded on `WeightedFormalSeries ell2NatBaseWeights`. -/
theorem isBoundedCoordMul_ell2NatBaseWeights : IsBoundedCoordMul ell2NatBaseWeights := by
  rw [isBoundedCoordMul_iff_bddAbove]
  intro j
  refine ⟨1, ?_⟩
  rintro _ ⟨α, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  change ‖x‖ ≤ 1 * ‖x‖
  rw [one_mul]

/-- Coordinate multiplication is bounded on `WeightedFormalSeries ell2NatPerturbedWeights`. -/
theorem isBoundedCoordMul_ell2NatPerturbedWeights : IsBoundedCoordMul ell2NatPerturbedWeights := by
  rw [isBoundedCoordMul_iff_bddAbove]
  intro j
  refine ⟨2, ?_⟩
  rintro _ ⟨α, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe]
  exact (norm_ell2NatPerturbedWeights_le (α + Pi.single j 1) _).trans
    (mul_le_mul_of_nonneg_left (norm_ell2NatPerturbedWeights_symm_le α x) (by norm_num))

/-- On the infinite-dimensional Hilbert space $\ell^2(\mathbb{N})$ with $d = 2$, the normalized
weight families `ell2NatBaseWeights` and `ell2NatPerturbedWeights` satisfy $B_0 = I$ and
$\tilde{B}_0 = I$, yield similar coordinate multiplication $2$-tuples, and are not unitarily
equivalent. -/
theorem ell2NatWeights_areSimilar_and_not_unitarilyEquivalent :
    ell2NatBaseWeights 0 = ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ell2NatPerturbedWeights 0 = ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) ∧
    ContinuousLinearMap.AreSimilarTuple
      (coordMulTuple ell2NatBaseWeights isBoundedCoordMul_ell2NatBaseWeights)
      (coordMulTuple ell2NatPerturbedWeights isBoundedCoordMul_ell2NatPerturbedWeights) ∧
    ¬ ContinuousLinearMap.AreUnitarilyEquivalentTuple
      (coordMulTuple ell2NatBaseWeights isBoundedCoordMul_ell2NatBaseWeights)
      (coordMulTuple ell2NatPerturbedWeights isBoundedCoordMul_ell2NatPerturbedWeights) := by
  have hpert0 : ell2NatPerturbedWeights 0 =
      ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
    rw [ell2NatPerturbedWeights]
    simp only [Pi.zero_apply, add_zero, zero_ne_one, ↓reduceIte]
  refine ⟨rfl, hpert0, ?_, ?_⟩
  · rw [coordMulTuple_areSimilar_iff]
    refine ⟨ContinuousLinearEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2), 1, one_pos, 4, by norm_num,
      fun α ↦ ?_⟩
    rw [conj_gram_eq_comp_adjoint_comp, smul_adjoint_comp_self_le_iff,
      adjoint_comp_self_le_smul_iff]
    refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
    · change 1 * ‖x‖ ^ 2 ≤ ‖ell2NatPerturbedWeights α x‖ ^ 2
      rw [ell2NatPerturbedWeights]
      by_cases h : α 0 + α 1 = 1
      · simp only [h, ↓reduceIte, norm_two_smul_refl]
        nlinarith [sq_nonneg ‖x‖]
      · simp only [h, ↓reduceIte, ContinuousLinearEquiv.refl_apply, one_mul, le_refl]
    · change ‖ell2NatPerturbedWeights α x‖ ^ 2 ≤ 4 * ‖x‖ ^ 2
      have hle := norm_ell2NatPerturbedWeights_le α x
      calc ‖ell2NatPerturbedWeights α x‖ ^ 2
          ≤ (2 * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        _ = 4 * ‖x‖ ^ 2 := by ring
  · intro hu
    have htfae := coordMulTuple_areUnitarilyEquivalent_tfae_of_zero_eq_refl
      ell2NatBaseWeights ell2NatPerturbedWeights
      isBoundedCoordMul_ell2NatBaseWeights isBoundedCoordMul_ell2NatPerturbedWeights
      rfl hpert0
    obtain ⟨V, hV⟩ := (htfae.out 1 2).mp hu
    let α₁ : Fin 2 → ℕ := Pi.single 0 1
    have hα₁ := hV α₁
    rw [conj_gram_eq_comp_adjoint_comp, adjoint_comp_self_eq_iff_norm_eq] at hα₁
    let e₀ : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 (0 : ℕ) (1 : ℂ)
    have he₀_norm : ‖e₀‖ = 1 := by
      dsimp only [e₀]
      rw [lp.norm_single (by norm_num), norm_one]
    have heq := hα₁ e₀
    change ‖ell2NatPerturbedWeights α₁ e₀‖ = ‖V e₀‖ at heq
    have hsum : α₁ 0 + α₁ 1 = 1 := by simp [α₁]
    rw [ell2NatPerturbedWeights] at heq
    simp only [hsum, ↓reduceIte, norm_two_smul_refl, LinearIsometryEquiv.norm_map,
      he₀_norm] at heq
    norm_num at heq

end InfiniteDimensionalWitness

end InnerProductSpace

end Papers.arxiv_2401_12144
