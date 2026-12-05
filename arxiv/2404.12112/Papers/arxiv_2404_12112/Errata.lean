module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nil Mansuroglu, Bouzid Mosbahi,
   "Generalized derivations of BiHom-supertrialgebras", arXiv:2404.12112 (v1),
   https://arxiv.org/abs/2404.12112v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2404_12112.Constructions
public import Papers.arxiv_2404_12112.Derivations

/-!
# Counterexamples for Literal Source Statement Discrepancies

Explicit counterexamples on non-degenerate `BiHomSuperTrialgebra` and `BiHomSuperAlgebra`
carriers over `ℚ` under standard Lean axioms, illustrating why the canonical definitions and
hypotheses formalized in `Structures.lean`, `Morphisms.lean`, `Constructions.lean`,
`Derivations.lean`, and `DerivationsProps.lean` are required where the compiled `main.tex` text
contains typographical discrepancies.

## Main declarations

- `not_isLiteralDef2_twistDualNumTrialgebra`, `literalDef2_clause_iii_iv_counterexample`,
  `conj_literal_xi_inv_not_bihomAssoc`, `directSum_literal_snd_not_additive`,
  `isRotaBaxterOp_neg_id_not_isLiteralRotaBaxterOp`,
  `rotaBaxterTridendriform_not_trialgebra_axiom`: counterexamples for literal axioms, conjugation
  twists, direct-sum coordinates, and Rota–Baxter constructions.
- `swapProdTrialgebra`, `swapProdTrialgebra_swapped_twists_not_trialgebra`,
  `ratUnitAssocTrialgebra`, `rightFolding_not_trialgebra_axiom`,
  `totalMul_not_bihomAssoc_nonCommAssocTrialgebra`: counterexamples for twist-swapping without
  `γ ∘ ξ = id` and tridendriform foldings on general trialgebras.
- `splitComplexBiHomTrialgebra`, `rightLeibnizOp_not_assoc_nonCommAssocTrialgebra`,
  `bihomBracket_star_literal_compat_counterexample`: non-associativity of `rightLeibnizOp` and
  failure of the literal BiHom bracket-star identity when `γ ≠ ξ`.
- `oddUnsignedLeibniz_supercommutator_counterexample`, `IsLiteralGenBiHomDer`,
  `isLiteralGenBiHomDer_not_mem_gderSubmodule`, `nilpotentStepTwoTrialgebra`,
  `literalCentralDer_not_mem_der_or_centroid`, `two_smul_id_mem_centroid_not_literal_quad`,
  `id_mem_centroid_not_mem_derSubmodule`, `fstProjMulBiHomTrialgebra`,
  `literalQuasiCentroid_not_mem_qcentroid_or_gder`, `halfTwistRatTrialgebra`,
  `center_eq_bot_and_der_inf_centroid_ne_bot`, `zeroTwistDotTrialgebra`,
  `zeroTwistDotTrialgebra_not_disjoint_derFixed_centroidFixed`: Section 3 counterexamples.

## Source correspondence

- `main.tex` (`arXiv:2404.12112v1`):
  Section 2 (Definition 2.2 `\label{def2}` L166–178, Proposition 2.4 `\label{p1}` L214–221,
  Proposition 2.6 L296–315, Definition 2.7 L353–362, Propositions 2.8–2.12 L372–469) and
  Section 3 (Definition 3.1 & prose L506–526, Definition 3.2 L527–540, Definition 3.4 L560–569,
  Definition 3.6 L590–601, Lemma 3.9 L635–666, Definition 3.10 L668–673, Proposition 3.12
  L723–733).

## Formalization Notes

- Verifies on concrete rational `BiHomSuperTrialgebra` and `BiHomSuperAlgebra` witnesses why each
  literal typographical discrepancy in `main.tex` (`arXiv:2404.12112v1`) fails without the
  canonical formulation.
-/

public section

namespace Papers.arxiv_2404_12112

open Superalgebra

private def mkDiagAssocTrialgebra {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (mul : S →ₗ[R] S →ₗ[R] S)
    (heven : IsHomogeneousBilinearMap 𝒮 0 mul)
    (hassoc : ∀ d q y : S, mul (mul d q) y = mul d (mul q y)) : AssocSuperTrialgebra R 𝒮 where
  dashv := mul; vdash := mul; botOp := mul
  even_dashv := heven; even_vdash := heven; even_botOp := heven
  dashv_dashv_eq_dashv_dashv := hassoc; dashv_dashv_eq_dashv_vdash := hassoc
  dashv_dashv_eq_dashv_botOp := hassoc; vdash_dashv_eq_vdash_dashv := hassoc
  botOp_dashv_eq_botOp_dashv := hassoc; dashv_vdash_eq_vdash_vdash := hassoc
  vdash_vdash_eq_vdash_vdash := hassoc; botOp_vdash_eq_vdash_vdash := hassoc
  dashv_botOp_eq_botOp_vdash := hassoc; vdash_botOp_eq_vdash_botOp := hassoc
  botOp_botOp_eq_botOp_botOp := hassoc

private lemma even_on_purelyEven {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (mul : S →ₗ[R] S →ₗ[R] S) : IsHomogeneousBilinearMap (purelyEvenGrading R S) 0 mul := by
  intro i j _ _ hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl <;>
    simp_all

private lemma isHomogeneous_on_purelyEven {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    (f : S →ₗ[R] S) :
    TauCeti.LinearMap.IsHomogeneous f (purelyEvenGrading R S) (purelyEvenGrading R S) 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp
    · rw [mem_purelyEvenGrading_one_iff] at hx; simp [hx]

private lemma twistPow_toBiHomSuperTrialgebra {R S : Type*} [CommRing R] [AddCommGroup S]
    [Module R S] {𝒮 : ZMod 2 → Submodule R S} (A : AssocSuperTrialgebra R 𝒮) (s r : ℕ) :
    twistPow A.toBiHomSuperTrialgebra s r = LinearMap.id := by
  rw [twistPow_def, A.toBiHomSuperTrialgebra_gamma, A.toBiHomSuperTrialgebra_xi,
    ← Module.End.one_eq_id, one_pow, one_pow, one_mul]

private lemma vanish_on_sup_biSup {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] {P : ℕ → ℕ → ZMod 2 → Submodule R M} (L : M →ₗ[R] N)
    (hP : ∀ s r k, ∀ f ∈ P s r k, L f = 0) {f : M} (hf : f ∈ sup_biSup P) : L f = 0 :=
  (sup_biSup_le_iff (N := LinearMap.ker L)).mpr hP hf

/-! ### Section 2: `\label{def2}`, conjugation twist, and Rota–Baxter identities -/

section Def2AndConjugation

/-- The multiplicative Yau-twisted dual-number supertrialgebra `twistDualNumTrialgebra ℚ 2 3`
does not satisfy the literal seven-clause predicate `IsLiteralDef2`. -/
theorem not_isLiteralDef2_twistDualNumTrialgebra :
    let T := twistDualNumTrialgebra ℚ 2 3
    ¬ IsLiteralDef2 T.dashv T.vdash T.botOp T.gamma T.xi := by
  dsimp only; intro h
  have h2 := (isLiteralDef2_iff.mp h).2.1 (((1 : ℚ), 0), (0, 0)) ((1, 0), (0, 0))
    ((1, 0), (0, 0)) ((0, 0), (0, 0))
  have hfst := congrArg (fun z ↦ z.1.1) h2.1
  simp at hfst

/-- Even without the unbound variable in clause `(ii)`, both the literal operation swap in
clause `(iii)` and the `(γ, ξ)` swap in clause `(iv)` fail on `twistDualNumTrialgebra ℚ 2 3`. -/
theorem literalDef2_clause_iii_iv_counterexample :
    let T := twistDualNumTrialgebra ℚ 2 3
    (¬ ∀ d q y, T.dashv (T.dashv d q) (T.xi y) = T.vdash (T.gamma d) (T.dashv q y)) ∧
      (¬ ∀ d q y, T.vdash (T.dashv d q) (T.gamma y) = T.vdash (T.xi d) (T.vdash q y)) := by
  dsimp only; refine ⟨fun h3 ↦ ?_, fun h4 ↦ ?_⟩
  · have h := congrArg (fun z ↦ z.2.1)
      (h3 (((0 : ℚ), 0), (1, 0)) ((1, 0), (0, 0)) ((1, 0), (0, 0)))
    simp at h
  · have h := congrArg (fun z ↦ z.1.2)
      (h4 (((0 : ℚ), 1), (0, 0)) ((1, 0), (0, 0)) ((1, 0), (0, 0)))
    norm_num [twistDualNumTrialgebra_dashv_apply, twistDualNumTrialgebra_vdash_apply,
      twistDualNumTrialgebra_gamma, twistDualNumTrialgebra_xi, stdDualNumTrialgebra_dashv_apply,
      stdDualNumTrialgebra_vdash_apply, dualNumScale_apply, dualNumMul_apply] at h

/-- On `twistDualNumTrialgebra ℚ 2 3` with `l = LinearEquiv.refl ℚ _`, `T.xi` has two-sided
linear inverse `xiInv = dualNumScale ℚ (1 / 3)`, yet replacing `l ∘ γ ∘ l⁻¹` by `l ∘ γ ∘ ξ⁻¹`
violates the first `BiHomSuperTrialgebra` associativity identity and fails to intertwine `γ`. -/
theorem conj_literal_xi_inv_not_bihomAssoc :
    let T := twistDualNumTrialgebra ℚ 2 3
    let l := LinearEquiv.refl ℚ ((ℚ × ℚ) × (ℚ × ℚ))
    let xiInv := dualNumScale ℚ (1 / 3 : ℚ)
    let gamma' := l.toLinearMap.comp (T.gamma.comp xiInv)
    let xi' := l.toLinearMap.comp (T.xi.comp l.symm.toLinearMap)
    T.xi.comp xiInv = LinearMap.id ∧ xiInv.comp T.xi = LinearMap.id ∧
      (¬ ∀ d q y, (T.conj l).dashv ((T.conj l).dashv d q) (xi' y) =
        (T.conj l).dashv (gamma' d) ((T.conj l).dashv q y)) ∧
      (¬ ∀ x, l (T.gamma x) = gamma' (l x)) := by
  dsimp only
  refine ⟨LinearMap.ext fun x ↦ by ext <;> simp,
    LinearMap.ext fun x ↦ by ext <;> simp, fun ha ↦ ?_, fun hi ↦ ?_⟩
  · have h := congrArg (fun z ↦ z.1.2)
      (ha (((0 : ℚ), 1), (0, 0)) ((1, 0), (0, 0)) ((1, 0), (0, 0)))
    norm_num [BiHomSuperTrialgebra.conj_dashv_apply, twistDualNumTrialgebra_dashv_apply,
      twistDualNumTrialgebra_gamma, twistDualNumTrialgebra_xi, stdDualNumTrialgebra_dashv_apply,
      dualNumScale_apply, dualNumMul_apply] at h
  · have h := congrArg (fun z ↦ z.1.2) (hi (((0 : ℚ), 1), (0, 0)))
    norm_num [twistDualNumTrialgebra_gamma, dualNumScale_apply] at h

/-- On `(nonCommAssocTrialgebra ℚ).toBiHomSuperTrialgebra`, `-LinearMap.id` is a weight-`1`
Rota–Baxter operator (`IsRotaBaxterOp`), yet fails `IsLiteralRotaBaxterOp`. -/
theorem isRotaBaxterOp_neg_id_not_isLiteralRotaBaxterOp :
    let T := (nonCommAssocTrialgebra ℚ).toBiHomSuperTrialgebra
    let lam : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) := -LinearMap.id
    T.IsMultiplicative ∧ T.IsRotaBaxterOp 1 lam ∧ ¬ IsLiteralRotaBaxterOp T 1 lam := by
  dsimp only
  refine ⟨(nonCommAssocTrialgebra ℚ).isMultiplicative_toBiHomSuperTrialgebra, ?_, fun hlit ↦ ?_⟩
  · rw [BiHomSuperTrialgebra.isRotaBaxterOp_iff]
    refine ⟨(TauCeti.LinearMap.isHomogeneous_id _).neg, by simp, by simp,
      fun d v ↦ ?_, fun d v ↦ ?_, fun d v ↦ ?_⟩ <;> simp
  · have hval := congrArg (fun z ↦ z.1.2)
      ((isLiteralRotaBaxterOp_iff.mp hlit).2.2.1 (((0 : ℚ), 1), 0) ((1, 0), 0))
    simp at hval

/-- For the weight-`-1` Rota–Baxter operator `RotaBaxter.fstProjProd ℚ` on
`prodBiHomSuperAlgebra ℚ`, the induced `BiHomSuperTridendriform` operations fail the
`BiHomSuperTrialgebra` identity `(d ⊣ q) ⊣ ξ y = γ d ⊣ (q ⊥ y)`. -/
theorem rotaBaxterTridendriform_not_trialgebra_axiom :
    let T := (isRotaBaxterOp_fstProjProd ℚ).toBiHomSuperTridendriform
    (prodBiHomSuperAlgebra ℚ).IsMultiplicative ∧
      ¬ ∀ d q y, T.dashv (T.dashv d q) (T.xi y) = T.dashv (T.gamma d) (T.botOp q y) := by
  dsimp only
  refine ⟨BiHomSuperAlgebra.isMultiplicative_iff.mpr ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩,
    fun h ↦ ?_⟩
  have h1 : (1 : ℚ) = -1 := by
    simpa [RotaBaxter.fstProjProd_apply] using congrArg Prod.fst (h (1, 1) (1, 1) (1, 1))
  norm_num at h1

end Def2AndConjugation

/-! ### Section 2: Direct-sum coordinate typo, involution twist-swapping, and foldings -/

section TwistSwapAndFoldings

private def prodComponentAssocTrialgebra :
    AssocSuperTrialgebra ℚ (purelyEvenGrading ℚ (ℚ × ℚ)) :=
  mkDiagAssocTrialgebra
    (LinearMap.mk₂ ℚ (fun x y ↦ x * y) add_mul smul_mul_assoc mul_add mul_smul_comm)
    (even_on_purelyEven _) mul_assoc

/-- Multiplicative `BiHomSuperTrialgebra` on `ℚ × ℚ` obtained by Yau-twisting componentwise
multiplication with `γ = id` and `ξ = prodComm`, satisfying `γ² = id` and `ξ² = id` without
`γ ∘ ξ = id`. -/
def swapProdTrialgebra : BiHomSuperTrialgebra ℚ (purelyEvenGrading ℚ (ℚ × ℚ)) :=
  prodComponentAssocTrialgebra.yauTwist
    (TauCeti.LinearMap.isHomogeneous_id _)
    (isHomogeneous_on_purelyEven (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap) rfl
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem swapProdTrialgebra_dashv_apply (d q : ℚ × ℚ) :
    swapProdTrialgebra.dashv d q = d * (q.2, q.1) := by
  exact prodComponentAssocTrialgebra.yauTwist_dashv_apply _ _ _ _ _ _ _ _ _ d q
@[simp, grind =] theorem swapProdTrialgebra_vdash_apply (d q : ℚ × ℚ) :
    swapProdTrialgebra.vdash d q = d * (q.2, q.1) := by
  exact prodComponentAssocTrialgebra.yauTwist_vdash_apply _ _ _ _ _ _ _ _ _ d q
@[simp, grind =] theorem swapProdTrialgebra_botOp_apply (d q : ℚ × ℚ) :
    swapProdTrialgebra.botOp d q = d * (q.2, q.1) := by
  exact prodComponentAssocTrialgebra.yauTwist_botOp_apply _ _ _ _ _ _ _ _ _ d q
@[simp, grind =] theorem swapProdTrialgebra_gamma : swapProdTrialgebra.gamma = LinearMap.id := by
  exact prodComponentAssocTrialgebra.yauTwist_gamma _ _ _ _ _ _ _ _ _
@[simp, grind =] theorem swapProdTrialgebra_xi :
    swapProdTrialgebra.xi = (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap := by
  exact prodComponentAssocTrialgebra.yauTwist_xi _ _ _ _ _ _ _ _ _

/-- `swapProdTrialgebra` is multiplicative with commuting involutions `γ² = id` and `ξ² = id`,
yet swapping `(γ, ξ)` to `(ξ, γ)` violates `(d ⊣ q) ⊣ γ y = ξ d ⊣ (q ⊣ y)`, showing `γ ∘ ξ = id`
is essential. -/
theorem swapProdTrialgebra_swapped_twists_not_trialgebra :
    let T := swapProdTrialgebra
    T.IsMultiplicative ∧ T.gamma.comp T.gamma = LinearMap.id ∧
      T.xi.comp T.xi = LinearMap.id ∧ T.gamma.comp T.xi = T.xi.comp T.gamma ∧
      ¬ ∀ d q y, T.dashv (T.dashv d q) (T.gamma y) = T.dashv (T.xi d) (T.dashv q y) := by
  dsimp only
  refine ⟨prodComponentAssocTrialgebra.isMultiplicative_yauTwist _ _ _ _ _ _ _ _ _,
    by simp, LinearMap.ext fun x ↦ by ext <;> simp, swapProdTrialgebra.gamma_comp_xi,
    fun h ↦ ?_⟩
  have hval := congrArg Prod.snd (h (1, 0) (1, 0) (0, 1))
  simp at hval

/-- One-dimensional unital associative supertrialgebra on `(ℚ, purelyEvenGrading ℚ ℚ)` with all
three operations equal to multiplication. -/
def ratUnitAssocTrialgebra : AssocSuperTrialgebra ℚ (purelyEvenGrading ℚ ℚ) :=
  mkDiagAssocTrialgebra (LinearMap.mul ℚ ℚ) (even_on_purelyEven _) mul_assoc

@[simp, grind =] theorem ratUnitAssocTrialgebra_dashv_apply (x y : ℚ) :
    ratUnitAssocTrialgebra.dashv x y = x * y := by rfl
@[simp, grind =] theorem ratUnitAssocTrialgebra_vdash_apply (x y : ℚ) :
    ratUnitAssocTrialgebra.vdash x y = x * y := by rfl
@[simp, grind =] theorem ratUnitAssocTrialgebra_botOp_apply (x y : ℚ) :
    ratUnitAssocTrialgebra.botOp x y = x * y := by rfl

/-- On `ratUnitAssocTrialgebra.toBiHomSuperTrialgebra`, the literal direct-sum formula
`(n₁, m₁), (n₂, m₂) ↦ (n₁ ⊣ n₂, m₂ ⊣ m₂)` fails left additivity in its first argument. -/
theorem directSum_literal_snd_not_additive :
    let T := ratUnitAssocTrialgebra.toBiHomSuperTrialgebra
    let litDashv : (ℚ × ℚ) → (ℚ × ℚ) → (ℚ × ℚ) :=
      fun p q ↦ (T.dashv p.1 q.1, T.dashv q.2 q.2)
    ¬ ∀ x y z : ℚ × ℚ, litDashv (x + y) z = litDashv x z + litDashv y z := by
  dsimp only; intro h
  have h1 := congrArg Prod.snd (h (0, 1) (0, 1) (0, 1))
  norm_num [AssocSuperTrialgebra.toBiHomSuperTrialgebra_dashv] at h1

/-- On `ratUnitAssocTrialgebra.toBiHomSuperTrialgebra`, the folded binary operation
`d * v = d ⊢ v + d ⊥ v` violates `(d ⊣ q) ⊣ ξ y = γ d ⊣ (q * y)` (and even the dendriform law
`(d ⊣ q) ⊣ ξ y = γ d ⊣ (q ⊣ y + q * y)`). -/
theorem rightFolding_not_trialgebra_axiom :
    let T := ratUnitAssocTrialgebra.toBiHomSuperTrialgebra
    let starOp := T.vdash + T.botOp
    T.IsMultiplicative ∧
      (¬ ∀ d q y, T.dashv (T.dashv d q) (T.xi y) = T.dashv (T.gamma d) (starOp q y)) ∧
      (¬ ∀ d q y, T.dashv (T.dashv d q) (T.xi y) =
        T.dashv (T.gamma d) (T.dashv q y + starOp q y)) := by
  dsimp only
  refine ⟨ratUnitAssocTrialgebra.isMultiplicative_toBiHomSuperTrialgebra,
    fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have h := h1 1 1 1; norm_num at h
  · have h := h2 1 1 1; norm_num at h

/-- On `(nonCommAssocTrialgebra ℚ).toBiHomSuperTrialgebra`, the sum product
`d * v = d ⊢ v + d ⊣ v + d ⊥ v` fails BiHom-associativity `(d * q) * ξ y = γ d * (q * y)`. -/
theorem totalMul_not_bihomAssoc_nonCommAssocTrialgebra :
    let T := (nonCommAssocTrialgebra ℚ).toBiHomSuperTrialgebra
    let totalMul := T.vdash + T.dashv + T.botOp
    T.IsMultiplicative ∧
      ¬ ∀ d q y, totalMul (totalMul d q) (T.xi y) = totalMul (T.gamma d) (totalMul q y) := by
  dsimp only
  refine ⟨(nonCommAssocTrialgebra ℚ).isMultiplicative_toBiHomSuperTrialgebra, fun h ↦ ?_⟩
  have hval := congrArg (fun z ↦ z.1.2) (h (((0 : ℚ), 1), 0) ((1, 0), 0) ((1, 0), 0))
  norm_num [AssocSuperTrialgebra.toBiHomSuperTrialgebra_dashv,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_vdash,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_botOp,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_gamma,
    AssocSuperTrialgebra.toBiHomSuperTrialgebra_xi] at hval

end TwistSwapAndFoldings

/-! ### Section 2: Graded Leibniz and commutator operations on `BiHomSuperTrialgebra` -/

section BiHomLeibnizAndBracket

/-- Even for `γ = ξ = id` (`nonCommAssocTrialgebra ℚ`), `rightLeibnizOp` is non-associative. -/
theorem rightLeibnizOp_not_assoc_nonCommAssocTrialgebra :
    let op := (nonCommAssocTrialgebra ℚ).toHomSuperTrialgebra.rightLeibnizOp
    ¬ ∀ x y z, op (op x y) z = op x (op y z) := by
  dsimp only; intro h
  let op := (nonCommAssocTrialgebra ℚ).toHomSuperTrialgebra.rightLeibnizOp
  let x : (ℚ × ℚ) × ℚ := ((0, 1), 0)
  let y : (ℚ × ℚ) × ℚ := ((1, 0), 0)
  have hx : x ∈ prodGrading ℚ (ℚ × ℚ) ℚ 0 := by simp [x]
  have hy : y ∈ prodGrading ℚ (ℚ × ℚ) ℚ 0 := by simp [y]
  have hxy : op x y = x := by
    rw [HomSuperTrialgebra.rightLeibnizOp_apply_of_mem _ hx hy]; ext <;> simp [x, y]
  have hyy : op y y = 0 := by
    rw [HomSuperTrialgebra.rightLeibnizOp_apply_of_mem _ hy hy]; ext <;> simp [y]
  have heq : op (op x y) y = op x (op y y) := h x y y
  rw [hxy, hxy, hyy, map_zero] at heq
  have h1 := congrArg (fun z ↦ z.1.2) heq; simp [x] at h1

private def splitComplexMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun a b ↦ (a.1 * b.1 + a.2 * b.2, a.1 * b.2 + a.2 * b.1))
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring)
      (by simp only [Prod.fst_add, Prod.snd_add]; ring))
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring))

private lemma splitComplexMul_even :
    IsHomogeneousBilinearMap (prodGrading ℚ ℚ ℚ) 0 splitComplexMul := by
  intro i j a b ha hb
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [mem_prodGrading_zero_iff] at ha hb; simp [splitComplexMul, ha, hb]
  · rw [mem_prodGrading_zero_iff] at ha; rw [mem_prodGrading_one_iff] at hb
    simp [splitComplexMul, ha, hb]
  · rw [mem_prodGrading_one_iff] at ha; rw [mem_prodGrading_zero_iff] at hb
    simp [splitComplexMul, ha, hb]
  · rw [mem_prodGrading_one_iff] at ha hb
    rw [show (1 : ZMod 2) + 1 + 0 = 0 by decide, mem_prodGrading_zero_iff]
    simp [splitComplexMul, ha, hb]

private def splitComplexAssocTrialgebra : AssocSuperTrialgebra ℚ (prodGrading ℚ ℚ ℚ) :=
  mkDiagAssocTrialgebra splitComplexMul splitComplexMul_even fun _ _ _ ↦
    Prod.ext (by simp only [splitComplexMul, LinearMap.mk₂_apply]; ring)
      (by simp only [splitComplexMul, LinearMap.mk₂_apply]; ring)

private def splitConj : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (x.1, -x.2)
  map_add' _ _ := Prod.ext rfl (neg_add _ _)
  map_smul' _ _ := Prod.ext rfl (by simp only [RingHom.id_apply, Prod.smul_snd, smul_eq_mul]; ring)

private lemma splitConj_apply (x : ℚ × ℚ) : splitConj x = (x.1, -x.2) := rfl

private lemma splitConj_even :
    TauCeti.LinearMap.IsHomogeneous splitConj (prodGrading ℚ ℚ ℚ) (prodGrading ℚ ℚ ℚ) 0 :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> simp_all [splitConj_apply]

private lemma splitConj_mul (a b : ℚ × ℚ) :
    splitConj (splitComplexMul a b) = splitComplexMul (splitConj a) (splitConj b) :=
  Prod.ext (by simp only [splitConj_apply, splitComplexMul, LinearMap.mk₂_apply]; ring)
    (by simp only [splitConj_apply, splitComplexMul, LinearMap.mk₂_apply]; ring)

/-- Multiplicative `BiHomSuperTrialgebra` on `(ℚ × ℚ, prodGrading ℚ ℚ ℚ)` obtained by Yau-twisting
`ℚ[ε]/(ε² - 1)` by `γ(a, b) = (a, -b)` and `ξ = id` (`γ ≠ ξ`). -/
def splitComplexBiHomTrialgebra : BiHomSuperTrialgebra ℚ (prodGrading ℚ ℚ ℚ) :=
  splitComplexAssocTrialgebra.yauTwist splitConj_even
    (TauCeti.LinearMap.isHomogeneous_id _) rfl
    (fun d q ↦ splitConj_mul d q) (fun d q ↦ splitConj_mul d q) (fun d q ↦ splitConj_mul d q)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem splitComplexBiHomTrialgebra_dashv_apply (a b : ℚ × ℚ) :
    splitComplexBiHomTrialgebra.dashv a b = (a.1 * b.1 - a.2 * b.2, a.1 * b.2 - a.2 * b.1) :=
  (splitComplexAssocTrialgebra.yauTwist_dashv_apply _ _ _ _ _ _ _ _ _ a b).trans
    (Prod.ext (by simp [splitComplexAssocTrialgebra, mkDiagAssocTrialgebra, splitComplexMul,
      splitConj_apply]; ring)
      (by simp [splitComplexAssocTrialgebra, mkDiagAssocTrialgebra, splitComplexMul,
        splitConj_apply]; ring))
@[simp, grind =] theorem splitComplexBiHomTrialgebra_vdash_apply (a b : ℚ × ℚ) :
    splitComplexBiHomTrialgebra.vdash a b = (a.1 * b.1 - a.2 * b.2, a.1 * b.2 - a.2 * b.1) :=
  (splitComplexAssocTrialgebra.yauTwist_vdash_apply _ _ _ _ _ _ _ _ _ a b).trans
    (Prod.ext (by simp [splitComplexAssocTrialgebra, mkDiagAssocTrialgebra, splitComplexMul,
      splitConj_apply]; ring)
      (by simp [splitComplexAssocTrialgebra, mkDiagAssocTrialgebra, splitComplexMul,
        splitConj_apply]; ring))
@[simp, grind =] theorem splitComplexBiHomTrialgebra_botOp_apply (a b : ℚ × ℚ) :
    splitComplexBiHomTrialgebra.botOp a b = (a.1 * b.1 - a.2 * b.2, a.1 * b.2 - a.2 * b.1) :=
  (splitComplexAssocTrialgebra.yauTwist_botOp_apply _ _ _ _ _ _ _ _ _ a b).trans
    (Prod.ext (by simp [splitComplexAssocTrialgebra, mkDiagAssocTrialgebra, splitComplexMul,
      splitConj_apply]; ring)
      (by simp [splitComplexAssocTrialgebra, mkDiagAssocTrialgebra, splitComplexMul,
        splitConj_apply]; ring))
@[simp, grind =] theorem splitComplexBiHomTrialgebra_gamma_apply (a : ℚ × ℚ) :
    splitComplexBiHomTrialgebra.gamma a = (a.1, -a.2) := by
  exact congrArg (fun f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ↦ f a)
    (splitComplexAssocTrialgebra.yauTwist_gamma _ _ _ _ _ _ _ _ _)
@[simp, grind =] theorem splitComplexBiHomTrialgebra_xi_apply (a : ℚ × ℚ) :
    splitComplexBiHomTrialgebra.xi a = a := by
  exact congrArg (fun f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ↦ f a)
    (splitComplexAssocTrialgebra.yauTwist_xi _ _ _ _ _ _ _ _ _)

/-- On `splitComplexBiHomTrialgebra` (multiplicative with bijective `γ ≠ ξ`), the literal BiHom
compatibility `[d, v] * γ(ξ r) = [d * r, ξ v] + [γ d, v * r]` fails (`(-4, 0) ≠ (4, 0)`). -/
theorem bihomBracket_star_literal_compat_counterexample :
    let T := splitComplexBiHomTrialgebra
    T.IsMultiplicative ∧ T.gamma ≠ T.xi ∧
      ¬ ∀ d v r, T.bihomStarOp (T.bihomBracketOp d v) (T.gamma (T.xi r)) =
        T.bihomBracketOp (T.bihomStarOp d r) (T.xi v) +
          T.bihomBracketOp (T.gamma d) (T.bihomStarOp v r) := by
  dsimp only
  refine ⟨splitComplexAssocTrialgebra.isMultiplicative_yauTwist _ _ _ _ _ _ _ _ _,
    fun h ↦ ?_, fun hcompat ↦ ?_⟩
  · have h1 := congrArg Prod.snd (LinearMap.congr_fun h (0, 1)); norm_num at h1
  · let d : ℚ × ℚ := (0, 1)
    let v : ℚ × ℚ := (1, 0)
    have hd : d ∈ prodGrading ℚ ℚ ℚ 1 := by simp [d]
    have hv : v ∈ prodGrading ℚ ℚ ℚ 0 := by simp [v]
    have hdv : splitComplexBiHomTrialgebra.bihomBracketOp d v = (0, -2) := by
      rw [splitComplexBiHomTrialgebra.bihomBracketOp_apply_of_mem hd hv]; ext <;> norm_num [d, v]
    have hdr : splitComplexBiHomTrialgebra.bihomStarOp d d = (-2, 0) := by
      rw [splitComplexBiHomTrialgebra.bihomStarOp_apply_of_mem hd hd]; ext <;> norm_num [d]
    have hvr : splitComplexBiHomTrialgebra.bihomStarOp v d = (0, 2) := by
      rw [splitComplexBiHomTrialgebra.bihomStarOp_apply_of_mem hv hd]; ext <;> norm_num [d, v]
    have hEq := hcompat d v d
    rw [hdv, hdr, hvr] at hEq
    have hg1 : (0, (-2 : ℚ)) ∈ prodGrading ℚ ℚ ℚ 1 := by simp
    have hg2 : splitComplexBiHomTrialgebra.gamma (splitComplexBiHomTrialgebra.xi d) ∈
        prodGrading ℚ ℚ ℚ 1 := by simp [d]
    have hg3 : ((-2 : ℚ), 0) ∈ prodGrading ℚ ℚ ℚ 0 := by simp
    have hg4 : splitComplexBiHomTrialgebra.xi v ∈ prodGrading ℚ ℚ ℚ 0 := by simp [v]
    have hg5 : splitComplexBiHomTrialgebra.gamma d ∈ prodGrading ℚ ℚ ℚ 1 := by simp [d]
    have hg6 : (0, (2 : ℚ)) ∈ prodGrading ℚ ℚ ℚ 1 := by simp
    rw [splitComplexBiHomTrialgebra.bihomStarOp_apply_of_mem hg1 hg2,
      splitComplexBiHomTrialgebra.bihomBracketOp_apply_of_mem hg3 hg4,
      splitComplexBiHomTrialgebra.bihomBracketOp_apply_of_mem hg5 hg6] at hEq
    have hfst := congrArg Prod.fst hEq; norm_num [d, v] at hfst

end BiHomLeibnizAndBracket

/-! ### Section 3: Generalized derivations, central derivations, centroids, and `D(S) ∩ C(S)` -/

section Section3Discrepancies

private def oddUnsignedMul :
    (((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] (((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) →ₗ[ℚ]
      (((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) :=
  LinearMap.mk₂ ℚ
    (fun x y ↦ (((0, x.2.1 * y.2.1), 2 * x.1.1.1 * y.1.1.1),
      (0, x.1.1.1 * y.2.1 + x.2.1 * y.1.1.1)))
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring)
    (fun _ _ _ ↦ by ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring)

private lemma oddUnsignedMul_even :
    IsHomogeneousBilinearMap (prodGrading ℚ ((ℚ × ℚ) × ℚ) (ℚ × ℚ)) 0 oddUnsignedMul := by
  intro i j x y hx hy
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · rw [mem_prodGrading_zero_iff] at hx hy; simp [oddUnsignedMul, hx, hy]
  · rw [mem_prodGrading_zero_iff] at hx; rw [mem_prodGrading_one_iff] at hy
    have hy1 : y.1.1.1 = 0 := by simp [hy]
    simp [oddUnsignedMul, hx, hy1]
  · rw [mem_prodGrading_one_iff] at hx; rw [mem_prodGrading_zero_iff] at hy
    have hx1 : x.1.1.1 = 0 := by simp [hx]
    simp [oddUnsignedMul, hx1, hy]
  · rw [mem_prodGrading_one_iff] at hx hy
    have hx1 : x.1.1.1 = 0 := by simp [hx]
    have hy1 : y.1.1.1 = 0 := by simp [hy]
    rw [show (1 : ZMod 2) + 1 + 0 = 0 by decide, mem_prodGrading_zero_iff]
    simp [oddUnsignedMul, hx1, hy1]

/-- Two-step nilpotent `AssocSuperTrialgebra` on `(ℚ³) × (ℚ²)` supporting a nonzero odd
endomorphism satisfying the unsigned Leibniz equations. -/
def oddUnsignedAssocTrialgebra :
    AssocSuperTrialgebra ℚ (prodGrading ℚ ((ℚ × ℚ) × ℚ) (ℚ × ℚ)) :=
  mkDiagAssocTrialgebra oddUnsignedMul oddUnsignedMul_even
    fun _ _ _ ↦ by ext <;> simp [oddUnsignedMul]

/-- Odd homogeneous endomorphism `((a₁, a₂, a₃), (b₁, b₂)) ↦ ((0, b₂, 0), (a₁, a₃))`. -/
def oddUnsignedEndo : (((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] (((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) where
  toFun x := (((0, x.2.2), 0), (x.1.1.1, x.1.2))
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem oddUnsignedEndo_apply (x : ((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) :
    oddUnsignedEndo x = (((0, x.2.2), 0), (x.1.1.1, x.1.2)) := by rfl

/-- On `oddUnsignedAssocTrialgebra.toBiHomSuperTrialgebra`, `oddUnsignedEndo` has odd degree `1`,
commutes with `γ` and `ξ`, and satisfies all three literal unsigned `(γ^0 ξ^0)`-Leibniz equations,
yet `supercommutator 1 1 oddUnsignedEndo oddUnsignedEndo` violates the Leibniz rule and is not in
`derSubmodule`. -/
theorem oddUnsignedLeibniz_supercommutator_counterexample :
    let T := oddUnsignedAssocTrialgebra.toBiHomSuperTrialgebra
    let δ := oddUnsignedEndo
    let br := Superalgebra.supercommutator 1 1 δ δ
    TauCeti.LinearMap.IsHomogeneous δ
      (prodGrading ℚ ((ℚ × ℚ) × ℚ) (ℚ × ℚ))
      (prodGrading ℚ ((ℚ × ℚ) × ℚ) (ℚ × ℚ)) 1 ∧
      CommutesTwists T δ ∧
      (∀ d v, δ (T.dashv d v) =
          T.dashv (δ d) (twistPow T 0 0 v) + T.dashv (twistPow T 0 0 d) (δ v) ∧
        δ (T.vdash d v) =
          T.vdash (δ d) (twistPow T 0 0 v) + T.vdash (twistPow T 0 0 d) (δ v) ∧
        δ (T.botOp d v) =
          T.botOp (δ d) (twistPow T 0 0 v) + T.botOp (twistPow T 0 0 d) (δ v)) ∧
      (¬ ∀ d v, br (T.dashv d v) =
          T.dashv (br d) (twistPow T 0 0 v) + T.dashv (twistPow T 0 0 d) (br v)) ∧
      br ∉ derSubmodule T := by
  dsimp only
  have hhom : TauCeti.LinearMap.IsHomogeneous oddUnsignedEndo
      (prodGrading ℚ ((ℚ × ℚ) × ℚ) (ℚ × ℚ))
      (prodGrading ℚ ((ℚ × ℚ) × ℚ) (ℚ × ℚ)) 1 :=
    TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ by
      rcases eq_zero_or_eq_one i with rfl | rfl
      · rw [mem_prodGrading_zero_iff] at hx; simp [hx]
      · rw [mem_prodGrading_one_iff] at hx
        have hx1 : x.1.1.1 = 0 := by simp [hx]
        have hx3 : x.1.2 = 0 := by simp [hx]
        rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]
        simp [hx1, hx3]
  have hleib : ∀ d v : ((ℚ × ℚ) × ℚ) × (ℚ × ℚ),
      oddUnsignedEndo (oddUnsignedMul d v) =
        oddUnsignedMul (oddUnsignedEndo d) v + oddUnsignedMul d (oddUnsignedEndo v) :=
    fun d v ↦ by
      ext <;> simp only [oddUnsignedEndo_apply, oddUnsignedMul, LinearMap.mk₂_apply,
        Prod.fst_add, Prod.snd_add] <;> ring
  let e₁ : ((ℚ × ℚ) × ℚ) × (ℚ × ℚ) := (((1, 0), 0), (0, 0))
  refine ⟨hhom, commutesTwists_iff.mpr ⟨by simp, by simp⟩, fun d v ↦ ?_, fun hbr ↦ ?_,
    fun hmem ↦ ?_⟩
  · simp only [twistPow_zero_zero, LinearMap.id_apply,
      AssocSuperTrialgebra.toBiHomSuperTrialgebra_dashv,
      AssocSuperTrialgebra.toBiHomSuperTrialgebra_vdash,
      AssocSuperTrialgebra.toBiHomSuperTrialgebra_botOp,
      oddUnsignedAssocTrialgebra, mkDiagAssocTrialgebra]
    exact ⟨hleib d v, hleib d v, hleib d v⟩
  · have h := congrArg (fun z : ((ℚ × ℚ) × ℚ) × (ℚ × ℚ) ↦ z.1.1.2) (hbr e₁ e₁)
    simp only [twistPow_zero_zero, LinearMap.id_apply, supercommutator_linearMap_apply,
      koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add,
      AssocSuperTrialgebra.toBiHomSuperTrialgebra_dashv, oddUnsignedAssocTrialgebra,
      mkDiagAssocTrialgebra, oddUnsignedMul, LinearMap.mk₂_apply, oddUnsignedEndo_apply, e₁] at h
    norm_num at h
  · rw [derSubmodule_eq_sup_biSup] at hmem
    let L : ((((ℚ × ℚ) × ℚ) × (ℚ × ℚ)) →ₗ[ℚ] (((ℚ × ℚ) × ℚ) × (ℚ × ℚ))) →ₗ[ℚ] ℚ :=
      ((LinearMap.snd ℚ ℚ ℚ).comp ((LinearMap.fst ℚ (ℚ × ℚ) ℚ).comp
        (LinearMap.fst ℚ ((ℚ × ℚ) × ℚ) (ℚ × ℚ)))).comp
        (LinearMap.applyₗ (((0, 0), 2), (0, 0)))
    have he₁ : e₁ ∈ prodGrading ℚ ((ℚ × ℚ) × ℚ) (ℚ × ℚ) 0 := by simp [e₁]
    have h0 := vanish_on_sup_biSup L (fun s r k f hf ↦ by
      have h1 := ((isBiHomDer_iff.mp (mem_derPiece_iff.mp hf)).2.2.2 0 e₁ he₁ e₁).1
      rw [twistPow_toBiHomSuperTrialgebra oddUnsignedAssocTrialgebra s r,
        koszulSign_zero_right, one_smul] at h1
      have h2 := congrArg (fun z : ((ℚ × ℚ) × ℚ) × (ℚ × ℚ) ↦ z.1.1.2) h1
      simpa [L, oddUnsignedAssocTrialgebra, mkDiagAssocTrialgebra, oddUnsignedMul, e₁] using h2)
      hmem
    simp only [L, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, supercommutator_linearMap_apply, koszulSign_one_one, Units.neg_smul,
      one_smul, sub_neg_eq_add, oddUnsignedEndo_apply, Prod.fst_add] at h0
    norm_num at h0

/-- Literal generalized `(γ^s ξ^r)`-derivation predicate matching the uncoupled `δ^{(i)}` equations
in the compiled source text. -/
def IsLiteralGenBiHomDer {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (T : BiHomSuperTrialgebra R 𝒮) (s r : ℕ) (δ : S →ₗ[R] S) :
    Prop :=
  CommutesTwists T δ ∧ ∃ δf : Fin 3 → S →ₗ[R] S, (∀ j, CommutesTwists T (δf j)) ∧
    ∀ j u v, δf j (T.dashv u v) =
        T.dashv (δf j u) (twistPow T s r v) + T.dashv (twistPow T s r u) (δf j v) ∧
      δf j (T.vdash u v) =
        T.vdash (δf j u) (twistPow T s r v) + T.vdash (twistPow T s r u) (δf j v) ∧
      δf j (T.botOp u v) =
        T.botOp (δf j u) (twistPow T s r v) + T.botOp (twistPow T s r u) (δf j v)

/-- Definitional unfolding of `IsLiteralGenBiHomDer`. -/
theorem isLiteralGenBiHomDer_def {R S : Type*} [CommRing R] [AddCommGroup S] [Module R S]
    {𝒮 : ZMod 2 → Submodule R S} (T : BiHomSuperTrialgebra R 𝒮) (s r : ℕ) (δ : S →ₗ[R] S) :
    IsLiteralGenBiHomDer T s r δ =
      (CommutesTwists T δ ∧ ∃ δf : Fin 3 → S →ₗ[R] S, (∀ j, CommutesTwists T (δf j)) ∧
        ∀ j u v, δf j (T.dashv u v) =
            T.dashv (δf j u) (twistPow T s r v) + T.dashv (twistPow T s r u) (δf j v) ∧
          δf j (T.vdash u v) =
            T.vdash (δf j u) (twistPow T s r v) + T.vdash (twistPow T s r u) (δf j v) ∧
          δf j (T.botOp u v) =
            T.botOp (δf j u) (twistPow T s r v) + T.botOp (twistPow T s r u) (δf j v)) := by rfl

@[simp, grind =] theorem isLiteralGenBiHomDer_iff {R S : Type*} [CommRing R] [AddCommGroup S]
    [Module R S] {𝒮 : ZMod 2 → Submodule R S} {T : BiHomSuperTrialgebra R 𝒮} {s r : ℕ}
    {δ : S →ₗ[R] S} :
    IsLiteralGenBiHomDer T s r δ ↔
      CommutesTwists T δ ∧ ∃ δf : Fin 3 → S →ₗ[R] S, (∀ j, CommutesTwists T (δf j)) ∧
        ∀ j u v, δf j (T.dashv u v) =
            T.dashv (δf j u) (twistPow T s r v) + T.dashv (twistPow T s r u) (δf j v) ∧
          δf j (T.vdash u v) =
            T.vdash (δf j u) (twistPow T s r v) + T.vdash (twistPow T s r u) (δf j v) ∧
          δf j (T.botOp u v) =
            T.botOp (δf j u) (twistPow T s r v) + T.botOp (twistPow T s r u) (δf j v) := by rfl

/-- Even linear endomorphism `((a, b), c) ↦ ((b, 0), 0)` on `((ℚ × ℚ) × ℚ)`. -/
def ncatSwapToFstEndo : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) where
  toFun x := ((x.1.2, 0), 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem ncatSwapToFstEndo_apply (x : (ℚ × ℚ) × ℚ) :
    ncatSwapToFstEndo x = ((x.1.2, 0), 0) := by rfl

/-- On `(nonCommAssocTrialgebra ℚ).toBiHomSuperTrialgebra`, `ncatSwapToFstEndo` is homogeneous of
degree `0` and satisfies `IsLiteralGenBiHomDer`, yet does not belong to `gderSubmodule`. -/
theorem isLiteralGenBiHomDer_not_mem_gderSubmodule :
    let T := (nonCommAssocTrialgebra ℚ).toBiHomSuperTrialgebra
    TauCeti.LinearMap.IsHomogeneous ncatSwapToFstEndo
      (prodGrading ℚ (ℚ × ℚ) ℚ) (prodGrading ℚ (ℚ × ℚ) ℚ) 0 ∧
      IsLiteralGenBiHomDer T 0 0 ncatSwapToFstEndo ∧
      ncatSwapToFstEndo ∉ gderSubmodule T := by
  dsimp only
  refine ⟨TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_,
    isLiteralGenBiHomDer_iff.mpr
      ⟨commutesTwists_iff.mpr ⟨by simp, by simp⟩, fun _ ↦ 0,
        fun _ ↦ commutesTwists_zero _, fun _ _ _ ↦ by
          simp only [LinearMap.zero_apply, map_zero, add_zero, and_self]⟩,
    fun hmem ↦ ?_⟩
  · rcases eq_zero_or_eq_one i with rfl | rfl
    · simp
    · rw [mem_prodGrading_one_iff] at hx; have h1 : x.1 = (0, 0) := hx; simp [h1]
  · rw [gderSubmodule_eq_sup_biSup] at hmem
    let L : (((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ)) →ₗ[ℚ] ℚ :=
      (LinearMap.fst ℚ ℚ ℚ).comp ((LinearMap.fst ℚ (ℚ × ℚ) ℚ).comp
        (LinearMap.applyₗ (((0 : ℚ), 1), 0)))
    have hzero := vanish_on_sup_biSup L (fun s r k f hf ↦ by
      rcases (isGenBiHomDer_iff.mp (mem_gderPiece_iff.mp hf)).2.2.2 with
        ⟨δ', δ'', _, _, _, _, _, _, hrule⟩
      have hd : (((0 : ℚ), 1), (0 : ℚ)) ∈ prodGrading ℚ (ℚ × ℚ) ℚ 0 := by simp
      have hv := (hrule 0 (((0 : ℚ), 1), 0) hd (((1 : ℚ), 0), 0)).2.1
      rw [twistPow_toBiHomSuperTrialgebra (nonCommAssocTrialgebra ℚ) s r] at hv
      have hv0 : (nonCommAssocTrialgebra ℚ).toBiHomSuperTrialgebra.vdash
          (((0 : ℚ), 1), 0) (((1 : ℚ), 0), 0) = 0 := by ext <;> simp
      rw [hv0, map_zero] at hv
      have hfst := congrArg (fun z ↦ z.1.1) hv; simpa [L] using hfst.symm) hmem
    simp [L] at hzero

private def stepTwoMul : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y ↦ ((0, 0), x.1.1 * y.1.2))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

/-- Two-step nilpotent associative supertrialgebra on `(ℚ × ℚ) × ℚ` (`purelyEvenGrading`) with
`x ∘ y = ((0, 0), x.1.1 * y.1.2)` for all three operations. -/
def nilpotentStepTwoTrialgebra : AssocSuperTrialgebra ℚ (purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ)) :=
  mkDiagAssocTrialgebra stepTwoMul (even_on_purelyEven _) fun _ _ _ ↦ by ext <;> simp [stepTwoMul]

@[simp, grind =] theorem nilpotentStepTwoTrialgebra_dashv_apply (x y : (ℚ × ℚ) × ℚ) :
    nilpotentStepTwoTrialgebra.dashv x y = ((0, 0), x.1.1 * y.1.2) := by rfl
@[simp, grind =] theorem nilpotentStepTwoTrialgebra_vdash_apply (x y : (ℚ × ℚ) × ℚ) :
    nilpotentStepTwoTrialgebra.vdash x y = ((0, 0), x.1.1 * y.1.2) := by rfl
@[simp, grind =] theorem nilpotentStepTwoTrialgebra_botOp_apply (x y : (ℚ × ℚ) × ℚ) :
    nilpotentStepTwoTrialgebra.botOp x y = ((0, 0), x.1.1 * y.1.2) := by rfl

/-- Linear endomorphism `((a, b), c) ↦ ((0, a), 0)` on `(ℚ × ℚ) × ℚ`. -/
def nilpotentShiftEndo : ((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ) where
  toFun x := ((0, x.1.1), 0)
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

@[simp, grind =] theorem nilpotentShiftEndo_apply (x : (ℚ × ℚ) × ℚ) :
    nilpotentShiftEndo x = ((0, x.1.1), 0) := by rfl

/-- On `nilpotentStepTwoTrialgebra.toBiHomSuperTrialgebra`, `nilpotentShiftEndo` satisfies all
literal equations `δ(d ∘ v) = 0` and `δ(d) ∘ v = 0`, yet fails `d ∘ δ(v) = 0` and belongs to
neither `derSubmodule`, `centroidSubmodule`, nor `zderSubmodule`. -/
theorem literalCentralDer_not_mem_der_or_centroid :
    let T := nilpotentStepTwoTrialgebra.toBiHomSuperTrialgebra
    let δ := nilpotentShiftEndo
    T.IsMultiplicative ∧ CommutesTwists T δ ∧
      (∀ d v, δ (T.dashv d v) = 0 ∧ T.dashv (δ d) v = 0 ∧
        δ (T.vdash d v) = 0 ∧ T.vdash (δ d) v = 0 ∧
        δ (T.botOp d v) = 0 ∧ T.botOp (δ d) v = 0) ∧
      δ ∉ derSubmodule T ∧ δ ∉ centroidSubmodule T ∧ δ ∉ zderSubmodule T := by
  dsimp only
  have hd0 : nilpotentStepTwoTrialgebra.toBiHomSuperTrialgebra.dashv
      (((1 : ℚ), 0), 0) (((1 : ℚ), 0), 0) = 0 := by ext <;> simp
  let L : (((ℚ × ℚ) × ℚ) →ₗ[ℚ] ((ℚ × ℚ) × ℚ)) →ₗ[ℚ] ℚ :=
    (LinearMap.snd ℚ ℚ ℚ).comp ((LinearMap.fst ℚ (ℚ × ℚ) ℚ).comp
      (LinearMap.applyₗ (((1 : ℚ), 0), 0)))
  have hd : (((1 : ℚ), 0), (0 : ℚ)) ∈ purelyEvenGrading ℚ ((ℚ × ℚ) × ℚ) 0 := by simp
  refine ⟨nilpotentStepTwoTrialgebra.isMultiplicative_toBiHomSuperTrialgebra,
    commutesTwists_iff.mpr ⟨by simp, by simp⟩,
    fun d v ↦ ⟨by ext <;> simp, by ext <;> simp, by ext <;> simp,
      by ext <;> simp, by ext <;> simp, by ext <;> simp⟩,
    fun hder ↦ ?_, fun hcent ↦ ?_, fun hzder ↦ ?_⟩
  · rw [derSubmodule_eq_sup_biSup] at hder
    have h0 := vanish_on_sup_biSup L (fun s r k f hf ↦ by
      have h1 := ((isBiHomDer_iff.mp (mem_derPiece_iff.mp hf)).2.2.2 0 _ hd (((1 : ℚ), 0), 0)).1
      rw [twistPow_toBiHomSuperTrialgebra nilpotentStepTwoTrialgebra s r, hd0, map_zero] at h1
      have hsnd := congrArg Prod.snd h1; simpa [L] using hsnd.symm) hder
    simp [L] at h0
  · rw [centroidSubmodule_eq_sup_biSup] at hcent
    have h0 := vanish_on_sup_biSup L (fun s r k f hf ↦ by
      have h1 := ((isBiHomCentroid_iff.mp (mem_centroidPiece_iff.mp hf)).2.2.2
        0 _ hd (((1 : ℚ), 0), 0)).1.2
      rw [twistPow_toBiHomSuperTrialgebra nilpotentStepTwoTrialgebra s r, hd0, map_zero] at h1
      have hsnd := congrArg Prod.snd h1; simpa [L] using hsnd.symm) hcent
    simp [L] at h0
  · rw [zderSubmodule_eq_sup_biSup] at hzder
    have h0 := vanish_on_sup_biSup L (fun s r k f hf ↦ by
      have h1 := ((isCentralBiHomDer_iff.mp (mem_zderPiece_iff.mp hf)).2.2.2
        (((1 : ℚ), 0), 0) (((1 : ℚ), 0), 0)).1.2.2
      rw [twistPow_toBiHomSuperTrialgebra nilpotentStepTwoTrialgebra s r] at h1
      have hsnd := congrArg Prod.snd h1; simpa [L] using hsnd) hzder
    simp [L] at h0

/-- On `ratUnitAssocTrialgebra.toBiHomSuperTrialgebra`, `(2 : ℚ) • LinearMap.id` belongs to
`centroidPiece _ 0 0 0` (and `centroidSubmodule`), yet violates the literal quadratic equation
`δ(d) ⊣ γ(ξ(v)) = δ(d) ⊣ δ(v)`. -/
theorem two_smul_id_mem_centroid_not_literal_quad :
    let T := ratUnitAssocTrialgebra.toBiHomSuperTrialgebra
    let δ : ℚ →ₗ[ℚ] ℚ := (2 : ℚ) • LinearMap.id
    δ ∈ centroidPiece T 0 0 0 ∧ δ ∈ centroidSubmodule T ∧
      ¬ ∀ d v, T.dashv (δ d) (T.gamma (T.xi v)) = T.dashv (δ d) (δ v) := by
  dsimp only
  have hmem : ((2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ∈
      centroidPiece ratUnitAssocTrialgebra.toBiHomSuperTrialgebra 0 0 0 := by
    rw [mem_centroidPiece_iff, isBiHomCentroid_iff]
    refine ⟨(TauCeti.LinearMap.isHomogeneous_id _).smul 2, by simp, by simp, fun i d hd v ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [twistPow_zero_zero, LinearMap.id_apply, koszulSign_zero_left, one_smul,
        AssocSuperTrialgebra.toBiHomSuperTrialgebra_dashv,
        AssocSuperTrialgebra.toBiHomSuperTrialgebra_vdash,
        AssocSuperTrialgebra.toBiHomSuperTrialgebra_botOp, ratUnitAssocTrialgebra_dashv_apply,
        ratUnitAssocTrialgebra_vdash_apply, ratUnitAssocTrialgebra_botOp_apply,
        LinearMap.smul_apply, smul_eq_mul]
      exact ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
    · rw [mem_purelyEvenGrading_one_iff] at hd; subst hd; simp
  refine ⟨hmem, centroidPiece_le_centroidSubmodule _ 0 0 0 hmem, fun hquad ↦ ?_⟩
  have h1 := hquad 1 1; norm_num at h1

/-- On `ratUnitAssocTrialgebra.toBiHomSuperTrialgebra`, `LinearMap.id ∈ centroidSubmodule` while
`LinearMap.id ∉ derSubmodule`, refuting the literal sum inclusion `C(S) + D(S) ⊆ D(S)`. -/
theorem id_mem_centroid_not_mem_derSubmodule :
    let T := ratUnitAssocTrialgebra.toBiHomSuperTrialgebra
    (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ centroidSubmodule T ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∉ derSubmodule T ∧
      ¬ (centroidSubmodule T ⊔ derSubmodule T ≤ derSubmodule T) := by
  dsimp only
  have hid_cent : (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈
      centroidSubmodule ratUnitAssocTrialgebra.toBiHomSuperTrialgebra := by
    refine centroidPiece_le_centroidSubmodule _ 0 0 0 ?_
    rw [mem_centroidPiece_iff, isBiHomCentroid_iff]
    refine ⟨TauCeti.LinearMap.isHomogeneous_id _, by simp, by simp, fun i d hd v ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp
    · rw [mem_purelyEvenGrading_one_iff] at hd; subst hd; simp
  have hid_not_der : (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∉
      derSubmodule ratUnitAssocTrialgebra.toBiHomSuperTrialgebra := fun hmem ↦ by
    rw [derSubmodule_eq_sup_biSup] at hmem
    have h0 := vanish_on_sup_biSup (LinearMap.applyₗ (1 : ℚ)) (fun s r k f hf ↦ by
      have hd : (1 : ℚ) ∈ purelyEvenGrading ℚ ℚ 0 := by simp
      have h1 := ((isBiHomDer_iff.mp (mem_derPiece_iff.mp hf)).2.2.2 0 1 hd 1).1
      rw [twistPow_toBiHomSuperTrialgebra ratUnitAssocTrialgebra s r] at h1
      simp only [LinearMap.id_apply, koszulSign_zero_right, one_smul,
        AssocSuperTrialgebra.toBiHomSuperTrialgebra_dashv, ratUnitAssocTrialgebra_dashv_apply,
        mul_one, one_mul] at h1
      change f 1 = 0; linarith) hmem
    simp at h0
  exact ⟨hid_cent, hid_not_der, fun hle ↦ hid_not_der (hle (Submodule.mem_sup_left hid_cent))⟩

private def fstCoordMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y ↦ (x.1 * y.1, 0))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])

private def sndDoubleEndo : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (x.1, 2 * x.2)
  map_add' _ _ := Prod.ext rfl (mul_add 2 _ _)
  map_smul' _ _ := Prod.ext rfl (by simp only [RingHom.id_apply, Prod.smul_snd, smul_eq_mul]; ring)

private lemma sndDoubleEndo_map_fstCoordMul (d q : ℚ × ℚ) :
    sndDoubleEndo (fstCoordMul d q) = fstCoordMul (sndDoubleEndo d) (sndDoubleEndo q) := by
  ext <;> simp [sndDoubleEndo, fstCoordMul]

private def fstProjMulAssocTrialgebra : AssocSuperTrialgebra ℚ (purelyEvenGrading ℚ (ℚ × ℚ)) :=
  mkDiagAssocTrialgebra fstCoordMul (even_on_purelyEven _)
    fun _ _ _ ↦ by ext <;> simp [fstCoordMul, mul_assoc]

/-- Multiplicative `BiHomSuperTrialgebra` on `ℚ × ℚ` obtained by Yau-twisting
`(a₁, b₁) ∘ (a₂, b₂) = (a₁ a₂, 0)` by `γ(a, b) = (a, 2b)` and `ξ = id`. -/
def fstProjMulBiHomTrialgebra : BiHomSuperTrialgebra ℚ (purelyEvenGrading ℚ (ℚ × ℚ)) :=
  fstProjMulAssocTrialgebra.yauTwist (isHomogeneous_on_purelyEven sndDoubleEndo)
    (TauCeti.LinearMap.isHomogeneous_id _) rfl
    (fun d q ↦ sndDoubleEndo_map_fstCoordMul d q)
    (fun d q ↦ sndDoubleEndo_map_fstCoordMul d q)
    (fun d q ↦ sndDoubleEndo_map_fstCoordMul d q)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem fstProjMulBiHomTrialgebra_dashv_apply (x y : ℚ × ℚ) :
    fstProjMulBiHomTrialgebra.dashv x y = (x.1 * y.1, 0) := by
  exact fstProjMulAssocTrialgebra.yauTwist_dashv_apply _ _ _ _ _ _ _ _ _ x y
@[simp, grind =] theorem fstProjMulBiHomTrialgebra_vdash_apply (x y : ℚ × ℚ) :
    fstProjMulBiHomTrialgebra.vdash x y = (x.1 * y.1, 0) := by
  exact fstProjMulAssocTrialgebra.yauTwist_vdash_apply _ _ _ _ _ _ _ _ _ x y
@[simp, grind =] theorem fstProjMulBiHomTrialgebra_botOp_apply (x y : ℚ × ℚ) :
    fstProjMulBiHomTrialgebra.botOp x y = (x.1 * y.1, 0) := by
  exact fstProjMulAssocTrialgebra.yauTwist_botOp_apply _ _ _ _ _ _ _ _ _ x y
@[simp, grind =] theorem fstProjMulBiHomTrialgebra_gamma_apply (x : ℚ × ℚ) :
    fstProjMulBiHomTrialgebra.gamma x = (x.1, 2 * x.2) := by
  exact congrArg (fun f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ↦ f x)
    (fstProjMulAssocTrialgebra.yauTwist_gamma _ _ _ _ _ _ _ _ _)
@[simp, grind =] theorem fstProjMulBiHomTrialgebra_xi_apply (x : ℚ × ℚ) :
    fstProjMulBiHomTrialgebra.xi x = x := by
  exact congrArg (fun f : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) ↦ f x)
    (fstProjMulAssocTrialgebra.yauTwist_xi _ _ _ _ _ _ _ _ _)

/-- Shear endomorphism `(a, b) ↦ (a, a + b)` on `ℚ × ℚ`. -/
def shearEndoRat : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) where
  toFun x := (x.1, x.1 + x.2)
  map_add' _ _ := Prod.ext rfl (add_add_add_comm _ _ _ _)
  map_smul' _ _ := Prod.ext rfl
    (by simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp, grind =] theorem shearEndoRat_apply (x : ℚ × ℚ) :
    shearEndoRat x = (x.1, x.1 + x.2) := by rfl

/-- On `fstProjMulBiHomTrialgebra`, `shearEndoRat` satisfies the literal untwisted quasicentroid
equations `d ∘ δ(v) = δ(d) ∘ v` for all three operations, yet does not commute with `γ` and
belongs to neither `qcentroidSubmodule` nor `gderSubmodule`. -/
theorem literalQuasiCentroid_not_mem_qcentroid_or_gder :
    let T := fstProjMulBiHomTrialgebra
    let δ := shearEndoRat
    T.IsMultiplicative ∧
      (∀ d v, T.dashv d (δ v) = T.dashv (δ d) v ∧ T.vdash d (δ v) = T.vdash (δ d) v ∧
        T.botOp d (δ v) = T.botOp (δ d) v) ∧
      ¬ CommutesTwists T δ ∧ δ ∉ qcentroidSubmodule T ∧ δ ∉ gderSubmodule T := by
  dsimp only
  have hnc : ¬ CommutesTwists fstProjMulBiHomTrialgebra shearEndoRat := fun hc ↦ by
    have h1 := congrArg Prod.snd (LinearMap.congr_fun (commutesTwists_iff.mp hc).1 (1, 0))
    norm_num at h1
  refine ⟨fstProjMulAssocTrialgebra.isMultiplicative_yauTwist _ _ _ _ _ _ _ _ _,
    fun d v ↦ by simp, hnc, fun hqc ↦ hnc ?_, fun hgd ↦ hnc ?_⟩
  · rw [qcentroidSubmodule_eq_sup_biSup] at hqc
    exact sup_biSup_induction (commutesTwists_zero _) (fun _ _ ↦ CommutesTwists.add)
      (fun c _ h ↦ h.smul c) (fun _ _ _ _ hf ↦ (mem_qcentroidPiece_iff.mp hf).commutesTwists) hqc
  · rw [gderSubmodule_eq_sup_biSup] at hgd
    exact sup_biSup_induction (commutesTwists_zero _) (fun _ _ ↦ CommutesTwists.add)
      (fun c _ h ↦ h.smul c) (fun _ _ _ _ hf ↦ (mem_gderPiece_iff.mp hf).commutesTwists) hgd

private lemma half_smul_mul_assoc (d q y : ℚ) :
    LinearMap.mul ℚ ℚ (LinearMap.mul ℚ ℚ d q) (((1 / 2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) y) =
      LinearMap.mul ℚ ℚ (((1 / 2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) d)
        (LinearMap.mul ℚ ℚ q y) := by
  simp only [LinearMap.mul_apply', LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]; ring

/-- One-dimensional `BiHomSuperTrialgebra` on `(ℚ, purelyEvenGrading ℚ ℚ)` with multiplication and
bijective twists `γ = ξ = (1 / 2 : ℚ) • LinearMap.id`. -/
def halfTwistRatTrialgebra : BiHomSuperTrialgebra ℚ (purelyEvenGrading ℚ ℚ) where
  dashv := LinearMap.mul ℚ ℚ; vdash := LinearMap.mul ℚ ℚ; botOp := LinearMap.mul ℚ ℚ
  even_dashv := even_on_purelyEven _; even_vdash := even_on_purelyEven _
  even_botOp := even_on_purelyEven _
  gamma := (1 / 2 : ℚ) • LinearMap.id; xi := (1 / 2 : ℚ) • LinearMap.id
  even_gamma := (TauCeti.LinearMap.isHomogeneous_id _).smul (1 / 2 : ℚ)
  even_xi := (TauCeti.LinearMap.isHomogeneous_id _).smul (1 / 2 : ℚ)
  gamma_comp_xi := rfl
  dashv_dashv_eq_dashv_dashv := half_smul_mul_assoc
  dashv_dashv_eq_dashv_vdash := half_smul_mul_assoc
  dashv_dashv_eq_dashv_botOp := half_smul_mul_assoc
  vdash_dashv_eq_vdash_dashv := half_smul_mul_assoc
  botOp_dashv_eq_botOp_dashv := half_smul_mul_assoc
  dashv_vdash_eq_vdash_vdash := half_smul_mul_assoc
  vdash_vdash_eq_vdash_vdash := half_smul_mul_assoc
  botOp_vdash_eq_vdash_vdash := half_smul_mul_assoc
  dashv_botOp_eq_botOp_vdash := half_smul_mul_assoc
  vdash_botOp_eq_vdash_botOp := half_smul_mul_assoc
  botOp_botOp_eq_botOp_botOp := half_smul_mul_assoc

@[simp, grind =] theorem halfTwistRatTrialgebra_dashv_apply (x y : ℚ) :
    halfTwistRatTrialgebra.dashv x y = x * y := by rfl
@[simp, grind =] theorem halfTwistRatTrialgebra_vdash_apply (x y : ℚ) :
    halfTwistRatTrialgebra.vdash x y = x * y := by rfl
@[simp, grind =] theorem halfTwistRatTrialgebra_botOp_apply (x y : ℚ) :
    halfTwistRatTrialgebra.botOp x y = x * y := by rfl
@[simp, grind =] theorem halfTwistRatTrialgebra_gamma_apply (x : ℚ) :
    halfTwistRatTrialgebra.gamma x = (1 / 2 : ℚ) * x := by
  change ((1 / 2 : ℚ) • LinearMap.id) x = _; simp [smul_eq_mul]
@[simp, grind =] theorem halfTwistRatTrialgebra_xi_apply (x : ℚ) :
    halfTwistRatTrialgebra.xi x = (1 / 2 : ℚ) * x := by
  change ((1 / 2 : ℚ) • LinearMap.id) x = _; simp [smul_eq_mul]

/-- `halfTwistRatTrialgebra` has bijective twists and trivial `centerSubmodule` and
`bihomCenterSubmodule`, yet `LinearMap.id` lies in both `derPiece _ 1 0 0` and
`centroidPiece _ 0 0 0`, so `derSubmodule _ ⊓ centroidSubmodule _ ≠ ⊥`. -/
theorem center_eq_bot_and_der_inf_centroid_ne_bot :
    let T := halfTwistRatTrialgebra
    Function.Bijective T.gamma ∧ Function.Bijective T.xi ∧
      centerSubmodule T = ⊥ ∧ bihomCenterSubmodule T = ⊥ ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ derPiece T 1 0 0 ∧
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ centroidPiece T 0 0 0 ∧
      derSubmodule T ⊓ centroidSubmodule T ≠ ⊥ := by
  dsimp only
  have hbij : Function.Bijective halfTwistRatTrialgebra.gamma :=
    ⟨fun x y h ↦ by simp only [halfTwistRatTrialgebra_gamma_apply] at h; linarith,
      fun y ↦ ⟨2 * y, by simp⟩⟩
  have hbij_xi : Function.Bijective halfTwistRatTrialgebra.xi :=
    ⟨fun x y h ↦ by simp only [halfTwistRatTrialgebra_xi_apply] at h; linarith,
      fun y ↦ ⟨2 * y, by simp⟩⟩
  have hcent : centerSubmodule halfTwistRatTrialgebra = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    simpa using (mem_centerSubmodule_iff.mp hu 1).1
  have hbcent : bihomCenterSubmodule halfTwistRatTrialgebra = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have h1 := (mem_bihomCenterSubmodule_iff.mp hu 1).1
    simp only [halfTwistRatTrialgebra_dashv_apply, halfTwistRatTrialgebra_gamma_apply,
      halfTwistRatTrialgebra_xi_apply, mul_one] at h1
    linarith
  have hid_der : (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ derPiece halfTwistRatTrialgebra 1 0 0 := by
    rw [mem_derPiece_iff, isBiHomDer_iff]
    have htw : ∀ x : ℚ, twistPow halfTwistRatTrialgebra 1 0 x = (1 / 2 : ℚ) * x := fun x ↦ by
      rw [twistPow_def, pow_one, pow_zero, mul_one]; exact halfTwistRatTrialgebra_gamma_apply x
    refine ⟨TauCeti.LinearMap.isHomogeneous_id _, by simp, by simp, fun i d hd v ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp only [LinearMap.id_apply, htw, koszulSign_zero_left, one_smul,
        halfTwistRatTrialgebra_dashv_apply, halfTwistRatTrialgebra_vdash_apply,
        halfTwistRatTrialgebra_botOp_apply]
      exact ⟨by ring, by ring, by ring⟩
    · rw [mem_purelyEvenGrading_one_iff] at hd; subst hd; simp
  have hid_cent : (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈ centroidPiece halfTwistRatTrialgebra 0 0 0 := by
    rw [mem_centroidPiece_iff, isBiHomCentroid_iff]
    refine ⟨TauCeti.LinearMap.isHomogeneous_id _, by simp, by simp, fun i d hd v ↦ ?_⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · simp
    · rw [mem_purelyEvenGrading_one_iff] at hd; subst hd; simp
  refine ⟨hbij, hbij_xi, hcent, hbcent, hid_der, hid_cent, fun hbot ↦ ?_⟩
  have hmem : (LinearMap.id : ℚ →ₗ[ℚ] ℚ) ∈
      derSubmodule halfTwistRatTrialgebra ⊓ centroidSubmodule halfTwistRatTrialgebra :=
    ⟨derPiece_le_derSubmodule _ 1 0 0 hid_der, centroidPiece_le_centroidSubmodule _ 0 0 0 hid_cent⟩
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 := LinearMap.congr_fun hmem 1; norm_num at h1

private def dotFstMul : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
  LinearMap.mk₂ ℚ (fun x y ↦ (x.1 * y.1 + x.2 * y.2, 0))
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (add_zero 0).symm)
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (smul_zero _).symm)
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.fst_add, Prod.snd_add]; ring) (add_zero 0).symm)
    (fun _ _ _ ↦ Prod.ext (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
      (smul_zero _).symm)

/-- Multiplicative `BiHomSuperTrialgebra` on `(ℚ × ℚ, purelyEvenGrading ℚ (ℚ × ℚ))` with
`(a₁, a₂) ∘ (b₁, b₂) = (a₁ b₁ + a₂ b₂, 0)` and zero twists `γ = ξ = 0`. -/
def zeroTwistDotTrialgebra : BiHomSuperTrialgebra ℚ (purelyEvenGrading ℚ (ℚ × ℚ)) where
  dashv := dotFstMul; vdash := dotFstMul; botOp := dotFstMul
  even_dashv := even_on_purelyEven _; even_vdash := even_on_purelyEven _
  even_botOp := even_on_purelyEven _
  gamma := 0; xi := 0
  even_gamma := TauCeti.LinearMap.isHomogeneous_zero _ _ 0
  even_xi := TauCeti.LinearMap.isHomogeneous_zero _ _ 0
  gamma_comp_xi := rfl
  dashv_dashv_eq_dashv_dashv _ _ _ := by simp [dotFstMul]
  dashv_dashv_eq_dashv_vdash _ _ _ := by simp [dotFstMul]
  dashv_dashv_eq_dashv_botOp _ _ _ := by simp [dotFstMul]
  vdash_dashv_eq_vdash_dashv _ _ _ := by simp [dotFstMul]
  botOp_dashv_eq_botOp_dashv _ _ _ := by simp [dotFstMul]
  dashv_vdash_eq_vdash_vdash _ _ _ := by simp [dotFstMul]
  vdash_vdash_eq_vdash_vdash _ _ _ := by simp [dotFstMul]
  botOp_vdash_eq_vdash_vdash _ _ _ := by simp [dotFstMul]
  dashv_botOp_eq_botOp_vdash _ _ _ := by simp [dotFstMul]
  vdash_botOp_eq_vdash_botOp _ _ _ := by simp [dotFstMul]
  botOp_botOp_eq_botOp_botOp _ _ _ := by simp [dotFstMul]

/-- Without surjectivity of `γ` and `ξ`, `zeroTwistDotTrialgebra` is multiplicative with trivial
untwisted center `centerSubmodule = ⊥`, yet `derFixed _ 1 0` and `centroidFixed _ 1 0` have a
nonzero intersection (`zderPiece _ 1 0 0 ≠ ⊥`). -/
theorem zeroTwistDotTrialgebra_not_disjoint_derFixed_centroidFixed :
    let T := zeroTwistDotTrialgebra
    T.IsMultiplicative ∧ centerSubmodule T = ⊥ ∧
      ¬ Disjoint (derFixed T 1 0) (centroidFixed T 1 0) := by
  let T := zeroTwistDotTrialgebra
  let δ : (ℚ × ℚ) →ₗ[ℚ] (ℚ × ℚ) :=
    { toFun := fun x ↦ (0, x.2)
      map_add' := fun _ _ ↦ Prod.ext (add_zero 0).symm rfl
      map_smul' := fun r _ ↦ Prod.ext (smul_zero r).symm rfl }
  have hmult : T.IsMultiplicative :=
    BiHomSuperTrialgebra.isMultiplicative_iff.mpr
      ⟨fun _ _ ↦ by simp [T, zeroTwistDotTrialgebra, dotFstMul],
        fun _ _ ↦ by simp [T, zeroTwistDotTrialgebra, dotFstMul],
        fun _ _ ↦ by simp [T, zeroTwistDotTrialgebra, dotFstMul],
        fun _ _ ↦ by simp [T, zeroTwistDotTrialgebra, dotFstMul],
        fun _ _ ↦ by simp [T, zeroTwistDotTrialgebra, dotFstMul],
        fun _ _ ↦ by simp [T, zeroTwistDotTrialgebra, dotFstMul]⟩
  have hcent : centerSubmodule T = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu
    have h1 := congrArg Prod.fst ((mem_centerSubmodule_iff.mp hu (1, 0)).1)
    have h2 := congrArg Prod.fst ((mem_centerSubmodule_iff.mp hu (0, 1)).1)
    simp only [T, zeroTwistDotTrialgebra, dotFstMul, LinearMap.mk₂_apply, Prod.fst_zero,
      mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact Prod.ext h1 h2
  have htw : twistPow T 1 0 = 0 := by
    rw [twistPow_def, pow_one, pow_zero, mul_one]; rfl
  have hder : δ ∈ derPiece T 1 0 0 := by
    rw [mem_derPiece_iff, isBiHomDer_iff]
    refine ⟨isHomogeneous_on_purelyEven δ,
      by simp [T, zeroTwistDotTrialgebra], by simp [T, zeroTwistDotTrialgebra], fun _ d _ v ↦ ?_⟩
    rw [htw]; simp only [koszulSign_zero_left, one_smul, LinearMap.zero_apply, map_zero, add_zero]
    exact ⟨by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ],
      by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ],
      by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ]⟩
  have hcp : δ ∈ centroidPiece T 1 0 0 := by
    rw [mem_centroidPiece_iff, isBiHomCentroid_iff]
    refine ⟨isHomogeneous_on_purelyEven δ,
      by simp [T, zeroTwistDotTrialgebra], by simp [T, zeroTwistDotTrialgebra], fun _ d _ v ↦ ?_⟩
    rw [htw]; simp only [koszulSign_zero_left, one_smul, LinearMap.zero_apply, map_zero]
    exact ⟨⟨by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ],
        by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ]⟩,
      ⟨by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ],
        by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ]⟩,
      ⟨by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ],
        by ext <;> simp [T, zeroTwistDotTrialgebra, dotFstMul, δ]⟩⟩
  refine ⟨hmult, hcent, fun hdisj ↦ ?_⟩
  rw [disjoint_iff] at hdisj
  have hbot : δ ∈ (⊥ : Submodule ℚ _) := hdisj ▸
    ⟨derPiece_le_derFixed T 1 0 0 hder, centroidPiece_le_centroidFixed T 1 0 0 hcp⟩
  rw [Submodule.mem_bot] at hbot
  have h0 := congrArg Prod.snd (LinearMap.congr_fun hbot (0, 1))
  norm_num [δ] at h0

end Section3Discrepancies

end Papers.arxiv_2404_12112
