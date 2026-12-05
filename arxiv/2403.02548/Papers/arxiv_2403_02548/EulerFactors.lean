module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg Martin, Chau Nguyen, "The least
   primary factor of the multiplicative group", arXiv:2403.02548v1,
   https://arxiv.org/abs/2403.02548v1. Copyright © 2024 Greg Martin, Chau Nguyen (retained under
   CC BY 4.0: https://creativecommons.org/licenses/by/4.0/), provided as-is without warranties
   (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PaperLib.NumberTheory.SelbergDelange.ResidueClassEuler
public import Papers.arxiv_2403_02548.CharacterSums

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent

/-!
# Explicit Euler Factors and the Leading Constant $C_3$

Formalization of Definition 3.13 (the leading constant $C_q$) and Sections 4 and 5 of
Greg Martin and Chau Nguyen, *The least primary factor of the multiplicative group*,
`arXiv:2403.02548v1`. Sections 7 ($q = 4$) and 8 ($q = 5$) are formalized in
`Papers.arxiv_2403_02548.EulerFactorsQ4` and `Papers.arxiv_2403_02548.EulerFactorsQ5`.
All results are proved under standard Lean axioms.

## Main declarations

* **Leading constant $C_q$ and Section 4 identities (`Definition 3.13`, eqs. `(4.1)`–`(4.2)`)**:
  `Papers.arxiv_2403_02548.leadingConst`,
  `Papers.arxiv_2403_02548.leadingConst_pos`,
  `Papers.arxiv_2403_02548.residueCharSum_allowedResidues_eq_int`,
  `Papers.arxiv_2403_02548.residuePrimeCorrection_allowedResidues_eq_of_one_lt_re`,
  `Papers.arxiv_2403_02548.residuePrimeCofactor_allowedResidues_pow_totient_of_one_lt_re`,
  `Papers.arxiv_2403_02548.residuePrimeCofactorOne_allowedResidues_pow_totient`.
* **Shared Euler-product and $L(1, \chi)$ helpers**:
  `Papers.arxiv_2403_02548.prod_LFunction_one_pos_real`,
  `Papers.arxiv_2403_02548.hasProd_of_ofReal`,
  `Papers.arxiv_2403_02548.hasProd_rpow_of_pos`,
  `Papers.arxiv_2403_02548.prod_dirichletChar_one_sub_cpow`,
  `Papers.arxiv_2403_02548.prod_range_changeLevel_one_sub_cpow`.
* **Section 5 ($q = 3$, eq. `(5.1)`, $g_4$, $G_{\mathcal{B}_3}(1)$, $C_3$)**:
  `Papers.arxiv_2403_02548.oddThreeModFourProd`,
  `Papers.arxiv_2403_02548.hasProd_residuePrimeCorrection_three`,
  `Papers.arxiv_2403_02548.residuePrimeCorrection_three_eq`,
  `Papers.arxiv_2403_02548.LFunction_one_of_ne_one_mod_four`,
  `Papers.arxiv_2403_02548.eulerProdModFourOne`,
  `Papers.arxiv_2403_02548.hasProd_eulerProdModFourOne`,
  `Papers.arxiv_2403_02548.eulerProdModFourOne_pos`,
  `Papers.arxiv_2403_02548.ofReal_eulerProdModFourOne`,
  `Papers.arxiv_2403_02548.residuePrimeCofactorOne_three_eq`,
  `Papers.arxiv_2403_02548.leadingConst_three_eq`.

## Source correspondence

* `\label{leading constant definition}` (`Definition 3.13`) — `leadingConst`, `leadingConst_pos`.
* `\label{GBqs formula}` (eq. `(4.1)`) —
  `residuePrimeCofactor_allowedResidues_pow_totient_of_one_lt_re`,
  `residuePrimeCofactorOne_allowedResidues_pow_totient`.
* `\label{ABqs formula}` (eq. `(4.2)`) — `residuePrimeCorrection_allowedResidues_eq_of_one_lt_re`.
* `\label{Euler example}` (eq. `(5.1)`), `\label{C3}` (eq. `(1.1)`), `\label{ABs0}` (eq. `(5.2)`),
  `\label{convergent Euler}` — `oddThreeModFourProd`, `residuePrimeCorrection_three_eq`,
  `eulerProdModFourOne`, `residuePrimeCofactorOne_three_eq`, `leadingConst_three_eq`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2403_02548

/-! ### 1. Leading constant `C_q`, Section 4 identities, and shared infrastructure -/

/-- **Definition 3.13**: the leading constant
$C_q = \frac{3 G_{\mathcal{B}_q}(1)}{2 \Gamma(\beta_q)}$. -/
noncomputable def leadingConst (q : ℕ) : ℝ :=
  3 * DirichletCharacter.residuePrimeCofactorOne (modulusQ q) (allowedResidues q) /
    (2 * Real.Gamma (exponentBeta q))

/-- Definitional unfolding of `leadingConst`. -/
theorem leadingConst_def (q : ℕ) :
    leadingConst q =
      3 * DirichletCharacter.residuePrimeCofactorOne (modulusQ q) (allowedResidues q) /
        (2 * Real.Gamma (exponentBeta q)) := by
  rfl

/-- $C_q > 0$ for every $q \in \mathbb{N}$ (in particular for every $q \ge 3$). -/
theorem leadingConst_pos (q : ℕ) : 0 < leadingConst q := by
  rw [leadingConst_def]
  exact div_pos
    (mul_pos (by norm_num) (DirichletCharacter.residuePrimeCofactorOne_pos _ _))
    (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (exponentBeta_pos q)))

/-- Bridge between `DirichletCharacter.residueCharSum` on `(modulusQ q, allowedResidues q)` and
the integer formula `allowedResiduesCharSumInt q χ`. -/
theorem residueCharSum_allowedResidues_eq_int (q : ℕ)
    (χ : DirichletCharacter ℂ (modulusQ q)) :
    DirichletCharacter.residueCharSum (modulusQ q) (allowedResidues q) χ =
      (allowedResiduesCharSumInt q χ : ℂ) := by
  rw [DirichletCharacter.residueCharSum_def, sum_allowedResidues_conj_char_eq_int]

/-- **Equation `(4.2)`**: for $\mathrm{Re}(s) > 1$,
$A_{\mathcal{B}_q}(s) = F_{\mathcal{B}_q}(s)^{\phi(Q_q)}
\prod_{\chi \bmod Q_q} L(s, \chi)^{-\sum_{b \in \mathcal{B}_q} \overline{\chi}(b)}$. -/
theorem residuePrimeCorrection_allowedResidues_eq_of_one_lt_re (q : ℕ) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.residuePrimeCorrection (modulusQ q) (allowedResidues q) s =
      DirichletCharacter.residuePrimeLSeries (modulusQ q) (allowedResidues q) s ^
          (modulusQ q).totient *
        ∏ χ : DirichletCharacter ℂ (modulusQ q),
          (χ.LFunction s) ^ (-allowedResiduesCharSumInt q χ) :=
  DirichletCharacter.residuePrimeCorrection_eq_zpow_of_one_lt_re
    (allowedResidues q) (allowedResiduesCharSumInt q) (residueCharSum_allowedResidues_eq_int q) hs

/-- **Equation `(4.1)`**: for $\mathrm{Re}(s) > 1$,
$G_{\mathcal{B}_q}(s)^{\phi(Q_q)} = A_{\mathcal{B}_q}(s)
\prod_{p \mid Q_q} (1 - p^{-s})^{B_q}
\prod_{\chi \neq 1} L(s, \chi)^{\sum_{b \in \mathcal{B}_q} \overline{\chi}(b)}$. -/
theorem residuePrimeCofactor_allowedResidues_pow_totient_of_one_lt_re (q : ℕ)
    [DecidableEq (DirichletCharacter ℂ (modulusQ q))] {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.residuePrimeCofactor (modulusQ q) (allowedResidues q) s ^
        (modulusQ q).totient =
      DirichletCharacter.residuePrimeCorrection (modulusQ q) (allowedResidues q) s *
        (∏ p ∈ (modulusQ q).primeFactors, (1 - (p : ℂ) ^ (-s)) ^ residueCountB q) *
        ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ q)),
          (χ.LFunction s) ^ (allowedResiduesCharSumInt q χ) := by
  simpa only [card_allowedResidues_eq] using
    DirichletCharacter.residuePrimeCofactor_pow_totient_eq_of_one_lt_re
      (allowedResidues q) (allowedResiduesCharSumInt q)
      (residueCharSum_allowedResidues_eq_int q) hs

/-- **Equation `(4.1)` at $s = 1$**:
$G_{\mathcal{B}_q}(1)^{\phi(Q_q)} = A_{\mathcal{B}_q}(1)
\prod_{p \mid Q_q} (1 - p^{-1})^{B_q}
\prod_{\chi \neq 1} L(1, \chi)^{\sum_{b \in \mathcal{B}_q} \overline{\chi}(b)}$. -/
theorem residuePrimeCofactorOne_allowedResidues_pow_totient (q : ℕ)
    [DecidableEq (DirichletCharacter ℂ (modulusQ q))] :
    (DirichletCharacter.residuePrimeCofactorOne (modulusQ q) (allowedResidues q) : ℂ) ^
        (modulusQ q).totient =
      DirichletCharacter.residuePrimeCorrection (modulusQ q) (allowedResidues q) 1 *
        (∏ p ∈ (modulusQ q).primeFactors, (1 - (p : ℂ)⁻¹) ^ residueCountB q) *
        ∏ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ q)),
          (χ.LFunction 1) ^ (allowedResiduesCharSumInt q χ) := by
  simpa only [card_allowedResidues_eq] using
    DirichletCharacter.residuePrimeCofactorOne_pow_totient_eq
      (allowedResidues q) (allowedResiduesCharSumInt q)
      (residueCharSum_allowedResidues_eq_int q)

/-- Every product of $L(1, \chi)$ over an inversion-closed set of nonprincipal characters modulo $Q$
is a strictly positive real number. -/
theorem prod_LFunction_one_pos_real {Q : ℕ} [NeZero Q]
    (S : Finset (DirichletCharacter ℂ Q)) (h1 : (1 : DirichletCharacter ℂ Q) ∉ S)
    (hinv : ∀ χ ∈ S, χ⁻¹ ∈ S) :
    0 < (∏ χ ∈ S, χ.LFunction 1).re ∧ (∏ χ ∈ S, χ.LFunction 1).im = 0 := by
  have hprod : ∏ χ ∈ S, χ.LFunction 1 =
      Complex.exp (∑ χ ∈ S, DirichletCharacter.eulerLogAtOne χ) := by
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun χ hχ ↦ ?_
    exact (DirichletCharacter.exp_eulerLogAtOne (fun h ↦ h1 (h ▸ hχ))).symm
  have hconj : starRingEnd ℂ (∑ χ ∈ S, DirichletCharacter.eulerLogAtOne χ) =
      ∑ χ ∈ S, DirichletCharacter.eulerLogAtOne χ := by
    rw [map_sum]
    refine Finset.sum_bij (fun χ _ ↦ χ⁻¹) (fun χ hχ ↦ hinv χ hχ)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun χ hχ ↦ ⟨χ⁻¹, hinv χ hχ, inv_inv χ⟩) fun χ hχ ↦ ?_
    exact (DirichletCharacter.eulerLogAtOne_inv (fun h ↦ h1 (h ▸ hχ))).symm
  have him : (∑ χ ∈ S, DirichletCharacter.eulerLogAtOne χ).im = 0 :=
    Complex.conj_eq_iff_im.mp hconj
  rw [hprod, Complex.exp_re, Complex.exp_im, him, Real.cos_zero, Real.sin_zero, mul_one, mul_zero]
  exact ⟨Real.exp_pos _, rfl⟩

/-- If a complex product of real numbers converges to a real number, then the real product
converges to that real number. -/
theorem hasProd_of_ofReal {ι : Type*} {f : ι → ℝ} {a : ℝ}
    (h : HasProd (fun i ↦ (f i : ℂ)) (a : ℂ)) : HasProd f a := by
  rw [HasProd] at h ⊢
  have hre := (Complex.continuous_re.tendsto (a : ℂ)).comp h
  refine hre.congr fun s ↦ ?_
  simp only [Function.comp_apply, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- Raising a convergent positive real infinite product to any real power `r` yields a convergent
infinite product of the `r`-th powers. -/
theorem hasProd_rpow_of_pos {ι : Type*} {f : ι → ℝ} {a : ℝ}
    (h : HasProd f a) (ha : 0 < a) (hf : ∀ i, 0 ≤ f i) (r : ℝ) :
    HasProd (fun i ↦ f i ^ r) (a ^ r) := by
  rw [HasProd] at h ⊢
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ r) a :=
    Real.continuousAt_rpow_const a r (Or.inl ha.ne')
  refine (hcont.tendsto.comp h).congr fun s ↦ ?_
  simp only [Function.comp_apply]
  exact (Real.finsetProd_rpow s f (fun i _ ↦ hf i) r).symm

/-- For any positive modulus $N$ and $p$ coprime to $N$, the number of distinct values
$\{\chi(p) \mid \chi \bmod N\}$ equals the multiplicative order of $p$ in
$(\mathbb{Z}/N\mathbb{Z})^\times$. -/
private lemma card_image_dirichletChar_eq_orderOf {N : ℕ} [NeZero N] [DecidableEq ℂ]
    {p : ℕ} (hp : p.Coprime N) :
    (Finset.image (fun χ : DirichletCharacter ℂ N ↦ χ p) Finset.univ).card =
      orderOf (ZMod.unitOfCoprime p hp) := by
  classical
  let u : (ZMod N)ˣ := ZMod.unitOfCoprime p hp
  have hu : (u : ZMod N) = (p : ZMod N) := ZMod.coe_unitOfCoprime p hp
  set S : Finset ℂ := Finset.image (fun χ : DirichletCharacter ℂ N ↦ χ p) Finset.univ
  set k : ℕ := S.card
  set d : ℕ := orderOf u
  have hd_pos : 0 < d := orderOf_pos u
  have hk_pos : 0 < k :=
    Finset.card_pos.mpr
      ⟨(1 : DirichletCharacter ℂ N) p, Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩⟩
  have hS_sub : S ⊆ Polynomial.nthRootsFinset d (1 : ℂ) := fun ζ hζ ↦ by
    rcases Finset.mem_image.mp hζ with ⟨χ, _, rfl⟩
    rw [Polynomial.mem_nthRootsFinset hd_pos, ← hu, ← map_pow, ← Units.val_pow_eq_pow_val,
      pow_orderOf_eq_one, Units.val_one, map_one]
  have hζ_prim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / d)) d :=
    Complex.isPrimitiveRoot_exp d hd_pos.ne'
  have hk_le : k ≤ d :=
    (Finset.card_le_card hS_sub).trans (by rw [hζ_prim.card_nthRootsFinset])
  let φ : DirichletCharacter ℂ N →* ℂˣ :=
    { toFun := fun χ ↦ χ.toUnitHom u
      map_one' := Units.ext (by simp)
      map_mul' := fun _ _ ↦ Units.ext (by simp) }
  have hφ_val (χ : DirichletCharacter ℂ N) : (φ χ : ℂ) = χ p := by
    change (χ.toUnitHom u : ℂ) = χ (p : ZMod N); rw [MulChar.coe_toUnitHom, hu]
  have hcard_range : Fintype.card φ.range = k := by
    refine Finset.card_bij (fun w _ ↦ (w.1 : ℂ))
      (fun w _ ↦ by
        rcases w.2 with ⟨χ, hχ⟩
        exact Finset.mem_image.mpr ⟨χ, Finset.mem_univ _, by rw [← hφ_val, hχ]⟩)
      (fun _ _ _ _ h ↦ Subtype.ext (Units.ext h))
      (fun ζ hζ ↦ by
        rcases Finset.mem_image.mp hζ with ⟨χ, _, rfl⟩
        exact ⟨⟨φ χ, ⟨χ, rfl⟩⟩, Finset.mem_univ _, hφ_val χ⟩)
  have hpow_k : ∀ χ : DirichletCharacter ℂ N, χ ((u ^ k : (ZMod N)ˣ) : ZMod N) = 1 := fun χ ↦ by
    rw [Units.val_pow_eq_pow_val, map_pow, hu, ← hφ_val χ]
    have hp1 := pow_card_eq_one (x := (⟨φ χ, ⟨χ, rfl⟩⟩ : φ.range))
    rw [hcard_range] at hp1
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (congrArg Subtype.val hp1)
  have huk : u ^ k = 1 := by
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (1 : (ZMod N)ˣ).isUnit
      ((u ^ k : (ZMod N)ˣ) : ZMod N)
    rw [Units.val_one] at horth
    have hlhs : ∑ χ : DirichletCharacter ℂ N,
        χ (1 : ZMod N)⁻¹ * χ ((u ^ k : (ZMod N)ˣ) : ZMod N) = (N.totient : ℂ) := by
      have h1inv : (1 : ZMod N)⁻¹ = 1 := by simp
      have hterm : ∀ χ : DirichletCharacter ℂ N,
          χ (1 : ZMod N)⁻¹ * χ ((u ^ k : (ZMod N)ˣ) : ZMod N) = 1 := fun χ ↦ by
        rw [h1inv, map_one, one_mul, hpow_k]
      rw [Finset.sum_congr rfl fun χ _ ↦ hterm χ, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      exact_mod_cast (Nat.card_eq_fintype_card (α := DirichletCharacter ℂ N)).symm.trans
        (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N)
    rw [hlhs] at horth
    have hφ_ne : (N.totient : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos N)).ne'
    split_ifs at horth with heq
    · exact Units.ext heq.symm
    · exact absurd horth hφ_ne
  have hd_le : d ≤ k := Nat.le_of_dvd hk_pos (orderOf_dvd_of_pow_eq_one huk)
  exact le_antisymm hk_le hd_le

/-- Full character product formula for a prime $p \nmid N$:
$\prod_{\chi \bmod N} (1 - \chi(p) p^{-s}) = (1 - p^{-k s})^{\phi(N) / k}$,
where $k = \mathrm{ord}_N(p)$. -/
theorem prod_dirichletChar_one_sub_cpow {N : ℕ} [NeZero N] {p : ℕ}
    (hp : p.Prime) (hpN : ¬(p ∣ N)) (s : ℂ) :
    let k := orderOf (ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr hpN))
    ∏ χ : DirichletCharacter ℂ N, (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) =
      (1 - (p : ℂ) ^ (-(k : ℂ) * s)) ^ (N.totient / k) := by
  classical
  have h := prod_subgroup_one_sub_char_cpow (⊤ : Subgroup (DirichletCharacter ℂ N)) hp hpN s
  dsimp only at h ⊢
  have hprod : ∏ χ : (⊤ : Subgroup (DirichletCharacter ℂ N)),
      (1 - χ.1 (p : ℕ) * (p : ℂ) ^ (-s)) =
      ∏ χ : DirichletCharacter ℂ N, (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) :=
    Fintype.prod_equiv Subgroup.topEquiv.toEquiv _ _ fun _ ↦ rfl
  have himg : (Finset.image (fun χ : (⊤ : Subgroup (DirichletCharacter ℂ N)) ↦ χ.1 p)
        Finset.univ).card =
      (Finset.image (fun χ : DirichletCharacter ℂ N ↦ χ p) Finset.univ).card := by
    congr 1; ext ζ
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨χ, _⟩, hχ⟩ ↦ ⟨χ, hχ⟩, fun ⟨χ, hχ⟩ ↦ ⟨⟨χ, trivial⟩, hχ⟩⟩
  have hcard : Fintype.card (⊤ : Subgroup (DirichletCharacter ℂ N)) = N.totient := by
    rw [Fintype.card_congr Subgroup.topEquiv.toEquiv,
      ← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N]
  rw [hprod, himg, card_image_dirichletChar_eq_orderOf (hp.coprime_iff_not_dvd.mpr hpN),
    hcard] at h
  exact h

/-- Lifting character products along `DirichletCharacter.changeLevel`: for $d \mid Q$ and
$p \nmid Q$, the product over characters in the image of `changeLevel` equals the full product
modulo $d$. -/
theorem prod_range_changeLevel_one_sub_cpow {d Q : ℕ} [NeZero Q]
    (hdQ : d ∣ Q) [DecidablePred (· ∈ (DirichletCharacter.changeLevel (R := ℂ) hdQ).range)]
    {p : ℕ} (hp : p.Prime) (hpQ : ¬(p ∣ Q)) (s : ℂ) :
    ∏ χ ∈ Finset.univ.filter (· ∈ (DirichletCharacter.changeLevel (R := ℂ) hdQ).range),
        (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) =
      ∏ ψ : DirichletCharacter ℂ d, (1 - ψ (p : ℕ) * (p : ℂ) ^ (-s)) := by
  symm
  refine Finset.prod_bij (fun ψ _ ↦ DirichletCharacter.changeLevel hdQ ψ)
    (fun ψ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ψ, rfl⟩⟩)
    (fun _ _ _ _ h ↦ DirichletCharacter.changeLevel_injective hdQ h)
    (fun χ hχ ↦ by
      rcases (Finset.mem_filter.mp hχ).2 with ⟨ψ, rfl⟩
      exact ⟨ψ, Finset.mem_univ _, rfl⟩)
    fun ψ _ ↦ ?_
  have hpQ_unit : IsUnit ((p : ℕ) : ZMod Q) := (ZMod.isUnit_prime_iff_not_dvd hp).mpr hpQ
  have hcl : DirichletCharacter.changeLevel hdQ ψ (p : ℕ) = ψ (p : ℕ) := by
    rw [← hpQ_unit.unit_spec, DirichletCharacter.changeLevel_def, MulChar.ofUnitHom_coe,
      MonoidHom.comp_apply, MulChar.coe_toUnitHom, ZMod.unitsMap_val, hpQ_unit.unit_spec,
      ZMod.cast_natCast hdQ]
  rw [hcl]

/-! ### 2. Section 5 (`q = 3`): eq. `(5.1)`, `L(1, χ_{-4}) = π / 4`, `G_{B_3}(1)`, and `C_3` -/

/-- The Euler product $\prod_{p \equiv 3 \pmod 4} (1 - p^{-2s})$ from eq. `(5.1)`. -/
noncomputable def oddThreeModFourProd (s : ℂ) : ℂ :=
  ∏' p : Nat.Primes, if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s)) else 1

/-- Definitional unfolding of `oddThreeModFourProd`. -/
theorem oddThreeModFourProd_def (s : ℂ) :
    oddThreeModFourProd s =
      ∏' p : Nat.Primes, if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s)) else 1 := by
  rfl

/-- For every prime $p$ and $\mathrm{Re}(s) > 0$, the local Euler factor of
$A_{\mathcal{B}_3}(s)$ equals $1 - p^{-2s}$ when $p \equiv 3 \pmod 4$ and $1$ otherwise. -/
private lemma exp_residuePrimeCorrectionLogTerm_three {s : ℂ} (hs : 0 < s.re) (p : Nat.Primes) :
    Complex.exp
        (DirichletCharacter.residuePrimeCorrectionLogTerm (modulusQ 3) (allowedResidues 3) s p) =
      if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s)) else 1 := by
  have hc : ∀ χ : DirichletCharacter ℂ (modulusQ 3),
      DirichletCharacter.residueCharSum (modulusQ 3) (allowedResidues 3) χ = ((1 : ℤ) : ℂ) := by
    intro χ
    rw [DirichletCharacter.residueCharSum_def]
    have hB3 : allowedResidues 3 = {1} := by
      ext u
      rw [mem_allowedResidues_three_iff, Finset.mem_singleton, Units.ext_iff, Units.val_one]
      exact ⟨fun h ↦ (ZMod.ringEquivCongr modulusQ_three).injective (by simpa using h),
        fun h ↦ by simp [h]⟩
    simp [hB3]
  rw [DirichletCharacter.exp_residuePrimeCorrectionLogTerm_of_int _ (fun _ ↦ 1) hc hs p]
  simp only [zpow_one]
  by_cases hp4 : (p : ℕ) ∣ modulusQ 3
  · rw [modulusQ_three] at hp4
    have hp2 : (p : ℕ) = 2 := by
      have hdvd2 : (p : ℕ) ∣ 2 :=
        p.prop.dvd_of_dvd_pow (n := 2) (by simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using hp4)
      exact (Nat.prime_dvd_prime_iff_eq p.prop Nat.prime_two).mp hdvd2
    have hmod : (p : ℕ) % 4 ≠ 3 := by omega
    have hnotB :
        ¬∃ u ∈ allowedResidues 3, (u : ZMod (modulusQ 3)) = ((p : ℕ) : ZMod (modulusQ 3)) := by
      rintro ⟨u, _, hu⟩
      have hcop : (p : ℕ).Coprime 4 := by
        rw [← modulusQ_three, ← ZMod.isUnit_iff_coprime, ← hu]; exact u.isUnit
      rw [hp2] at hcop; exact absurd hcop (by decide)
    have hnu : ¬IsUnit ((p : ℕ) : ZMod (modulusQ 3)) :=
      (ZMod.isUnit_prime_iff_not_dvd p.prop).not.mpr
        (not_not.mpr (by rw [modulusQ_three]; exact hp4))
    have hprod1 : ∏ χ : DirichletCharacter ℂ (modulusQ 3),
        (1 - χ (p : ℕ) * (p : ℂ) ^ (-s)) = 1 :=
      Finset.prod_eq_one fun χ _ ↦ by rw [MulChar.map_nonunit χ hnu, zero_mul, sub_zero]
    rw [ite_eq_right hnotB, ite_eq_right hmod, hprod1, one_mul]
  · have htot : (modulusQ 3).totient = 2 := by rw [modulusQ_three]; decide
    have hprod := prod_dirichletChar_one_sub_cpow p.prop hp4 s
    dsimp only at hprod
    rw [hprod, htot]
    have hp_odd : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3 := by
      have h2 : ¬(2 ∣ (p : ℕ)) := fun h ↦ by
        have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two p.prop).mp h
        exact hp4 (by rw [modulusQ_three, ← heq]; decide)
      rw [Nat.dvd_iff_mod_eq_zero] at h2
      omega
    rcases hp_odd with h1 | h3
    · have hu1 : ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp4) = 1 := by
        apply Units.ext; rw [ZMod.coe_unitOfCoprime, Units.val_one]
        apply (ZMod.ringEquivCongr modulusQ_three).injective
        rw [map_natCast, map_one, ← Nat.cast_one (R := ZMod 4), ZMod.natCast_eq_natCast_iff]
        change (p : ℕ) % 4 = 1 % 4; omega
      have hord :
          orderOf (ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp4)) = 1 := by
        rw [hu1, orderOf_one]
      have hinB :
          ∃ u ∈ allowedResidues 3, (u : ZMod (modulusQ 3)) = ((p : ℕ) : ZMod (modulusQ 3)) :=
        ⟨1, one_mem_allowedResidues 3, by
          rw [← ZMod.coe_unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp4), hu1]⟩
      have hne : 1 - (p : ℂ) ^ (-s) ≠ 0 := by
        intro h
        have hnorm : ‖((p : ℕ) : ℂ) ^ (-s)‖ = 1 := by rw [← sub_eq_zero.mp h, norm_one]
        rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re] at hnorm
        have hlt : ((p : ℕ) : ℝ) ^ (-s.re) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (neg_lt_zero.mpr hs)
        linarith
      rw [ite_eq_left hinB, ite_eq_right (by omega : (p : ℕ) % 4 ≠ 3), hord]
      norm_num [zpow_neg, zpow_two, hne]
    · have hu_ne1 : ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp4) ≠ 1 := by
        intro heq
        have hval := congrArg (fun u : (ZMod (modulusQ 3))ˣ ↦
          ZMod.ringEquivCongr modulusQ_three (u : ZMod (modulusQ 3))) heq
        rw [ZMod.coe_unitOfCoprime, Units.val_one, map_natCast, map_one,
          ← Nat.cast_one (R := ZMod 4), ZMod.natCast_eq_natCast_iff] at hval
        change (p : ℕ) % 4 = 1 % 4 at hval; omega
      have hu_sq : ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp4) ^ 2 = 1 := by
        apply Units.ext; rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one]
        apply (ZMod.ringEquivCongr modulusQ_three).injective
        rw [map_pow, map_natCast, map_one, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod 4),
          ZMod.natCast_eq_natCast_iff]
        change (p : ℕ) ^ 2 % 4 = 1 % 4
        have hrepr : (p : ℕ) = 4 * ((p : ℕ) / 4) + 3 := by omega
        have hsq : (4 * ((p : ℕ) / 4) + 3) ^ 2 =
            4 * (4 * ((p : ℕ) / 4) ^ 2 + 6 * ((p : ℕ) / 4) + 2) + 1 := by ring
        rw [hrepr, hsq]; omega
      have hord :
          orderOf (ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp4)) = 2 := by
        have hdvd := orderOf_dvd_of_pow_eq_one hu_sq
        have hne1 :
            orderOf (ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp4)) ≠ 1 :=
          fun h ↦ hu_ne1 (orderOf_eq_one_iff.mp h)
        have hle := Nat.le_of_dvd (by decide) hdvd
        have hpos := orderOf_pos (ZMod.unitOfCoprime (p : ℕ) (p.prop.coprime_iff_not_dvd.mpr hp4))
        omega
      have hnotB :
          ¬∃ u ∈ allowedResidues 3, (u : ZMod (modulusQ 3)) = ((p : ℕ) : ZMod (modulusQ 3)) := by
        rintro ⟨u, huB, hu⟩
        rw [mem_allowedResidues_three_iff] at huB
        have : (ZMod.ringEquivCongr modulusQ_three) ((p : ℕ) : ZMod (modulusQ 3)) = 1 := by
          rw [← hu]; exact huB
        rw [map_natCast, ← Nat.cast_one (R := ZMod 4), ZMod.natCast_eq_natCast_iff] at this
        change (p : ℕ) % 4 = 1 % 4 at this; omega
      rw [ite_eq_right hnotB, ite_eq_left h3, hord]
      norm_num

/-- **Equation `(5.1)`**, `HasProd` form: for $\mathrm{Re}(s) > 1/2$,
$A_{\mathcal{B}_3}(s)$ is given by the convergent Euler product
$\prod_{p \equiv 3 \pmod 4} (1 - p^{-2s})$. -/
theorem hasProd_residuePrimeCorrection_three {s : ℂ} (hs : 1 / 2 < s.re) :
    HasProd (fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 3 then (1 - (p : ℂ) ^ (-2 * s)) else 1)
      (DirichletCharacter.residuePrimeCorrection (modulusQ 3) (allowedResidues 3) s) :=
  (DirichletCharacter.hasProd_residuePrimeCorrection (allowedResidues 3) hs).congr_fun
    fun p ↦ (exp_residuePrimeCorrectionLogTerm_three (by linarith) p).symm

/-- **Equation `(5.1)`**: for $\mathrm{Re}(s) > 1/2$,
$A_{\mathcal{B}_3}(s) = \prod_{p \equiv 3 \pmod 4} (1 - p^{-2s})$. -/
theorem residuePrimeCorrection_three_eq {s : ℂ} (hs : 1 / 2 < s.re) :
    DirichletCharacter.residuePrimeCorrection (modulusQ 3) (allowedResidues 3) s =
      oddThreeModFourProd s :=
  (hasProd_residuePrimeCorrection_three hs).tprod_eq.symm

/-- Leibniz evaluation $L(1, \chi_{-4}) = \pi / 4$ for the unique nonprincipal Dirichlet character
modulo $4$. -/
theorem LFunction_one_of_ne_one_mod_four {χ : DirichletCharacter ℂ 4} (hχ : χ ≠ 1) :
    χ.LFunction 1 = (Real.pi / 4 : ℂ) := by
  have hχ3 : χ 3 = -1 := by
    have hsq : χ 3 ^ 2 = 1 := by
      rw [← map_pow, show (3 : ZMod 4) ^ 2 = 1 by decide, map_one]
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exfalso; apply hχ; ext u
      have hu : u = 1 ∨ (u : ZMod 4) = 3 := by
        revert u; decide
      rcases hu with rfl | h3
      · simp
      · rw [MulChar.one_apply_coe, h3]; exact h1
    · exact hm1
  have hodd : χ.Odd := by
    change χ (-1 : ZMod 4) = -1
    rw [show (-1 : ZMod 4) = 3 by decide]; exact hχ3
  have hcot := DirichletCharacter.two_mul_LFunction_one_eq_sum_mul_cot χ hodd
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at hcot
  have h0 : χ (0 : ZMod 4) = 0 := χ.map_nonunit (by decide)
  have h2 : χ (2 : ZMod 4) = 0 := χ.map_nonunit (by decide)
  have hcot1 : Complex.cot ((Real.pi : ℂ) * ((1 : ℂ) / 4)) = 1 := by
    rw [show (Real.pi : ℂ) * ((1 : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_div_four, Real.sin_pi_div_four,
      div_self (by positivity), Complex.ofReal_one]
  have hcot3 : Complex.cot ((Real.pi : ℂ) * ((3 : ℂ) / 4)) = -1 := by
    rw [show (Real.pi : ℂ) * ((3 : ℂ) / 4) = ((Real.pi - Real.pi / 4 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cot, Real.cot_eq_cos_div_sin, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four, neg_div, div_self (by positivity),
      Complex.ofReal_neg, Complex.ofReal_one]
  simp only [ZMod.val_zero, show (1 : ZMod 4).val = 1 by decide,
    show (2 : ZMod 4).val = 2 by decide, show (3 : ZMod 4).val = 3 by decide, h0, h2, map_one,
    hχ3, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_div, zero_mul, zero_add,
    hcot1, hcot3] at hcot
  linear_combination hcot / 2

/-- The convergent real Euler product $\prod_{p \equiv 3 \pmod 4} (1 - p^{-2})$. -/
noncomputable def eulerProdModFourOne : ℝ :=
  ∏' p : Nat.Primes, if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) else 1

/-- Definitional unfolding of `eulerProdModFourOne`. -/
theorem eulerProdModFourOne_def :
    eulerProdModFourOne =
      ∏' p : Nat.Primes, if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) else 1 := by
  rfl

private lemma hasProd_eulerProdModFourOne_re :
    HasProd (fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) else 1)
      (DirichletCharacter.residuePrimeCorrection (modulusQ 3) (allowedResidues 3) 1).re := by
  have hC := hasProd_residuePrimeCorrection_three (s := 1) (by norm_num)
  have hreal := DirichletCharacter.residuePrimeCorrection_ofReal_eq (allowedResidues 3)
    (σ := 1) (by norm_num)
  simp only [Complex.ofReal_one] at hreal
  refine hasProd_of_ofReal ?_
  rw [← hreal]
  refine hC.congr_fun fun p ↦ ?_
  split_ifs
  · push_cast
    rw [show (-2 : ℂ) * 1 = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast,
      zpow_neg, zpow_two]
    ring
  · simp

/-- `HasProd` convergence of `eulerProdModFourOne`. -/
theorem hasProd_eulerProdModFourOne :
    HasProd (fun p : Nat.Primes ↦ if (p : ℕ) % 4 = 3 then (1 - ((p : ℝ) ^ 2)⁻¹) else 1)
      eulerProdModFourOne := by
  have hR := hasProd_eulerProdModFourOne_re
  rwa [eulerProdModFourOne_def, hR.tprod_eq]

/-- `eulerProdModFourOne` is strictly positive. -/
theorem eulerProdModFourOne_pos : 0 < eulerProdModFourOne := by
  rw [eulerProdModFourOne_def, hasProd_eulerProdModFourOne_re.tprod_eq]
  simpa only [Complex.ofReal_one] using
    DirichletCharacter.re_residuePrimeCorrection_ofReal_pos (allowedResidues 3)
      (σ := 1) (by norm_num)

/-- Coercion identity relating `eulerProdModFourOne` to $A_{\mathcal{B}_3}(1)$. -/
theorem ofReal_eulerProdModFourOne :
    (eulerProdModFourOne : ℂ) =
      DirichletCharacter.residuePrimeCorrection (modulusQ 3) (allowedResidues 3) 1 := by
  rw [eulerProdModFourOne_def, hasProd_eulerProdModFourOne_re.tprod_eq]
  simpa only [Complex.ofReal_one] using
    (DirichletCharacter.residuePrimeCorrection_ofReal_eq (allowedResidues 3)
      (σ := 1) (by norm_num)).symm

/-- **Section 5** evaluation of $G_{\mathcal{B}_3}(1)$:
$G_{\mathcal{B}_3}(1) = \sqrt{\pi / 8} \sqrt{\prod_{p \equiv 3 \pmod 4} (1 - p^{-2})}$. -/
theorem residuePrimeCofactorOne_three_eq :
    DirichletCharacter.residuePrimeCofactorOne (modulusQ 3) (allowedResidues 3) =
      Real.sqrt (Real.pi / 8) * Real.sqrt eulerProdModFourOne := by
  classical
  have hpow := residuePrimeCofactorOne_allowedResidues_pow_totient 3
  have htot : (modulusQ 3).totient = 2 := by rw [modulusQ_three]; decide
  have hpf4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, Nat.primeFactors_prime_pow (by decide) Nat.prime_two]
  have hpf : (modulusQ 3).primeFactors = {2} := by rw [modulusQ_three, hpf4]
  have hcard_erase : (Finset.univ.erase (1 : DirichletCharacter ℂ (modulusQ 3))).card = 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ← Nat.card_eq_fintype_card,
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ (modulusQ 3), htot]
  obtain ⟨χ₁, hχ₁_eq⟩ := Finset.card_eq_one.mp hcard_erase
  have hχ₁_ne : χ₁ ≠ 1 := (Finset.mem_erase.mp (hχ₁_eq ▸ Finset.mem_singleton_self χ₁)).1
  have hL1 : χ₁.LFunction 1 = (Real.pi / 4 : ℂ) := by
    have hdvd : modulusQ 3 ∣ 4 := by rw [modulusQ_three]
    let χ' : DirichletCharacter ℂ 4 := DirichletCharacter.changeLevel hdvd χ₁
    have hχ'_ne : χ' ≠ 1 := fun h ↦ hχ₁_ne ((DirichletCharacter.changeLevel_eq_one_iff hdvd).mp h)
    have hL' := LFunction_one_of_ne_one_mod_four hχ'_ne
    have hcl := DirichletCharacter.LFunction_changeLevel hdvd χ₁ (s := 1) (Or.inl hχ₁_ne)
    have h2 : χ₁ (2 : ℕ) = 0 := χ₁.map_nonunit (by
      rw [ZMod.isUnit_prime_iff_not_dvd Nat.prime_two, not_not, modulusQ_three]; decide)
    rw [hpf4, Finset.prod_singleton, h2, zero_mul, sub_zero, mul_one] at hcl
    exact hcl.symm.trans hL'
  have hc1 : allowedResiduesCharSumInt 3 χ₁ = 1 := by
    have hsum := residueCharSum_allowedResidues_eq_int 3 χ₁
    have hB3 : allowedResidues 3 = {1} := by
      ext u; rw [mem_allowedResidues_three_iff, Finset.mem_singleton, Units.ext_iff, Units.val_one]
      exact ⟨fun h ↦ (ZMod.ringEquivCongr modulusQ_three).injective (by simpa using h),
        fun h ↦ by simp [h]⟩
    rw [DirichletCharacter.residueCharSum_def, hB3, Finset.sum_singleton, Units.val_one, map_one,
      map_one] at hsum
    exact_mod_cast hsum.symm
  rw [htot, hpf, residueCountB_three, Finset.prod_singleton, pow_one, hχ₁_eq, Finset.prod_singleton,
    hc1, zpow_one, hL1, ← ofReal_eulerProdModFourOne] at hpow
  have hsq : (DirichletCharacter.residuePrimeCofactorOne (modulusQ 3) (allowedResidues 3)) ^ 2 =
      (Real.pi / 8) * eulerProdModFourOne := by
    have hre := congrArg Complex.re hpow
    norm_num [← Complex.ofReal_pow, ← Complex.ofReal_mul] at hre
    linarith
  have hG_pos := DirichletCharacter.residuePrimeCofactorOne_pos (modulusQ 3) (allowedResidues 3)
  rw [← Real.sqrt_sq hG_pos.le, hsq, Real.sqrt_mul (by positivity)]

/-- **Equations `(1.1)` and `(5.2)`** (`\eqref{C3}`):
$C_3 = \frac{3}{4 \sqrt{2}} \sqrt{\prod_{p \equiv 3 \pmod 4} (1 - p^{-2})}$. -/
theorem leadingConst_three_eq :
    leadingConst 3 = 3 / (4 * Real.sqrt 2) * Real.sqrt eulerProdModFourOne := by
  rw [leadingConst_def, residuePrimeCofactorOne_three_eq, exponentBeta_three,
    Real.Gamma_one_half_eq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h8 : Real.sqrt (Real.pi / 8) = Real.sqrt Real.pi / (2 * Real.sqrt 2) := by
    rw [Real.sqrt_div hpi.le, show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [h8]
  have hspi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hspi, hs2]; ring


end Papers.arxiv_2403_02548

end
