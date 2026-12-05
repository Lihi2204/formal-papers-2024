module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Martinić-Bilać, S. Meljanac, S. Mignemi,
   "Realizations and star-product of doubly $\kappa$-deformed Yang models", arXiv:2404.01792
   (v1), https://arxiv.org/abs/2404.01792v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01792.WeylOrderExpansions
public import Papers.arxiv_2404_01792.Coproduct4D

import Mathlib.Tactic.Ring

/-!
# Twist Operator, First-Order Conjugation, 4D Realization, and Similarity Pushforward

Formalization of Section 5 (lines 489–522) and the similarity pushforward (line 422) of
Martinić-Bilać, Meljanac, and Mignemi, "Realizations and star-product of doubly $\kappa$-deformed
Yang models" (`arXiv:2404.01792v1`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2404_01792

open Matrix
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. First-order twist exponent `twistF` (eqs. 500, 504) -/

section TwistExponent
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]

/-- Undeformed bilinear exponent $\frac{i}{2} K^{\mu\nu} \otimes X_{\mu\nu}$ (eq. 496). -/
def twistBaseA (i : R) (X K : Fin 6 → Fin 6 → A) : A ⊗[R] A :=
  (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] X μ ν
theorem twistBaseA_def (i : R) (X : Fin 6 → Fin 6 → A) : twistBaseA (R := R) i X = fun K =>
    (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] X μ ν := by funext K; rw [twistBaseA]
@[simp] theorem twistBaseA_apply (i : R) (X K : Fin 6 → Fin 6 → A) : twistBaseA (R := R) i X K =
    (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] X μ ν := by rw [twistBaseA]

/-- Realized bilinear exponent $\frac{i}{2} K^{\mu\nu} \otimes \tilde{M}_{\mu\nu}$
(eq. 496). -/
def twistBaseB (i : R) (K M : Fin 6 → Fin 6 → A) : A ⊗[R] A :=
  (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] M μ ν
theorem twistBaseB_def (i : R) (K : Fin 6 → Fin 6 → A) : twistBaseB (R := R) i K = fun M =>
    (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] M μ ν := by funext M; rw [twistBaseB]
@[simp] theorem twistBaseB_apply (i : R) (K M : Fin 6 → Fin 6 → A) : twistBaseB (R := R) i K M =
    (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] M μ ν := by rw [twistBaseB]

/-- First-order twist exponent
$F = \frac{i}{2} K^{\mu\nu} \otimes (\tilde{M}_{\mu\nu}^{(1)} - X_{\mu\nu})$ (eq. 500). -/
def twistF (g : Matrix (Fin 6) (Fin 6) R) (i : R) (X K : Fin 6 → Fin 6 → A) : A ⊗[R] A :=
  (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] (weylOrder1M g X K μ ν - X μ ν)
theorem twistF_def (g : Matrix (Fin 6) (Fin 6) R) (i : R) (X : Fin 6 → Fin 6 → A) :
    twistF g i X = fun K => (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6,
      K μ ν ⊗ₜ[R] (weylOrder1M g X K μ ν - X μ ν) := by funext K; rw [twistF]
@[simp] theorem twistF_apply (g : Matrix (Fin 6) (Fin 6) R) (i : R) (X K : Fin 6 → Fin 6 → A) :
    twistF g i X K = (i * ⅟(2 : R)) • ∑ μ : Fin 6, ∑ ν : Fin 6,
      K μ ν ⊗ₜ[R] (weylOrder1M g X K μ ν - X μ ν) := by rw [twistF]

/-- Parametric first-order twist exponent $\lambda F$ with scalar coupling `lam`. -/
def twistFParam (g : Matrix (Fin 6) (Fin 6) R) (i lam : R) (X K : Fin 6 → Fin 6 → A) :
    A ⊗[R] A := lam • twistF g i X K
theorem twistFParam_def (g : Matrix (Fin 6) (Fin 6) R) (i lam : R) (X : Fin 6 → Fin 6 → A) :
    twistFParam g i lam X = fun K => lam • twistF g i X K := by funext K; rw [twistFParam]
@[simp] theorem twistFParam_apply (g : Matrix (Fin 6) (Fin 6) R) (i lam : R)
    (X K : Fin 6 → Fin 6 → A) : twistFParam g i lam X K = lam • twistF g i X K := by
  rw [twistFParam]

/-- Subtraction identity relating realized and undeformed exponents to `twistF` (eq. 500). -/
theorem twistBaseB_sub_twistBaseA (g : Matrix (Fin 6) (Fin 6) R) (i : R)
    (X K : Fin 6 → Fin 6 → A) :
    twistBaseB i K (weylOrder1M g X K) - twistBaseA i X K = twistF g i X K := by
  simp only [twistBaseB_apply, twistBaseA_apply, twistF_apply, ← smul_sub,
    ← Finset.sum_sub_distrib, ← TensorProduct.tmul_sub]

/-- Double-sum contracted form $F = \frac{i}{2} K^{\alpha\gamma} \otimes X_{\alpha\beta}
K_\gamma^{\ \beta}$ for antisymmetric `K` (eq. 504). -/
theorem twistF_eq_doubleSum (g : Matrix (Fin 6) (Fin 6) R) (i : R) (X : Fin 6 → Fin 6 → A)
    {K : Fin 6 → Fin 6 → A} (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) :
    twistF g i X K = (i * ⅟(2 : R)) • ∑ α : Fin 6, ∑ γ : Fin 6, ∑ β : Fin 6,
      K α γ ⊗ₜ[R] (X α β * lowerFirstIndex g K γ β) := by
  rw [twistF_apply]; congr 1
  simp_rw [show ∀ α γ : Fin 6, K α γ ⊗ₜ[R] (weylOrder1M g X K α γ - X α γ) = ⅟(2 : R) •
      ∑ β : Fin 6, (K α γ ⊗ₜ[R] (X α β * lowerFirstIndex g K γ β) - K α γ ⊗ₜ[R]
        (X γ β * lowerFirstIndex g K α β)) from fun α γ => by
      rw [weylOrder1M_apply, add_sub_cancel_left, TensorProduct.tmul_smul, TensorProduct.tmul_sum]
      exact congrArg (⅟(2 : R) • ·) (Finset.sum_congr rfl fun β _ => TensorProduct.tmul_sub ..),
    ← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [show (∑ α : Fin 6, ∑ γ : Fin 6, ∑ β : Fin 6, K α γ ⊗ₜ[R]
        (X γ β * lowerFirstIndex g K α β)) = -∑ α : Fin 6, ∑ γ : Fin 6, ∑ β : Fin 6,
        K α γ ⊗ₜ[R] (X α β * lowerFirstIndex g K γ β) by
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl
        fun β _ => by rw [hK γ α, TensorProduct.neg_tmul],
    sub_neg_eq_add, ← two_smul R, smul_smul, invOf_mul_self, one_smul]
end TwistExponent

/-! ### 2. Commutation of `twistBaseA` and `twistF` & BCH derivation (eqs. 496–500) -/

section BCHDerivation
private theorem finset_sum_lie' {ι B : Type*} [Ring B] (s : Finset ι) (f : ι → B) (z : B) :
    ⁅∑ x ∈ s, f x, z⁆ = ∑ x ∈ s, ⁅f x, z⁆ :=
  map_sum (AddMonoidHom.mk' (fun u : B => ⁅u, z⁆) fun _ _ => add_lie _ _ _) f s
private theorem finset_lie_sum' {ι B : Type*} [Ring B] (s : Finset ι) (z : B) (f : ι → B) :
    ⁅z, ∑ y ∈ s, f y⁆ = ∑ y ∈ s, ⁅z, f y⁆ :=
  map_sum (AddMonoidHom.mk' (fun u : B => ⁅z, u⁆) fun _ _ => lie_add _ _ _) f s
private theorem assoc_mul_lie_t {B : Type*} [Ring B] (x y z : B) :
    ⁅x * y, z⁆ = x * ⁅y, z⁆ + ⁅x, z⁆ * y := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel
private theorem assoc_lie_mul_t {B : Type*} [Ring B] (x y z : B) :
    ⁅x, y * z⁆ = ⁅x, y⁆ * z + y * ⁅x, z⁆ := by
  simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc]; abel
private theorem tmul_lie_tmul_of_commute_left {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {a₁ a₂ : A} (ha : Commute a₁ a₂) (b₁ b₂ : A) :
    ⁅a₁ ⊗ₜ[R] b₁, a₂ ⊗ₜ[R] b₂⁆ = (a₁ * a₂) ⊗ₜ[R] ⁅b₁, b₂⁆ := by
  rw [Ring.lie_def, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    ha.eq, Ring.lie_def, TensorProduct.tmul_sub]
private theorem lie_X_lowerFirstIndex {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {i0 : R} {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i0 X K)
    (g : Matrix (Fin 6) (Fin 6) R) (μ ν γ β : Fin 6) :
    ⁅X μ ν, lowerFirstIndex g K γ β⁆ = i0 •
      ((if ν = β then g γ μ • (1 : A) else 0) - (if μ = β then g γ ν • (1 : A) else 0)) := by
  rw [lowerFirstIndex_apply, finset_lie_sum']
  simp_rw [show ∀ τ : Fin 6, ⁅X μ ν, g γ τ • K τ β⁆ = i0 • ((if μ = τ ∧ ν = β then
      g γ τ • (1 : A) else 0) - (if μ = β ∧ ν = τ then g γ τ • (1 : A) else 0)) from fun τ =>
    by rw [lie_smul, hXK.xk_comm, smul_comm, smul_sub]; congr 2 <;> split_ifs <;> simp,
    ← Finset.smul_sum, Finset.sum_sub_distrib]
  congr 2
  · by_cases h : ν = β <;> simp [h]
  · by_cases h : μ = β <;> simp [h]

/-- The undeformed exponent `twistBaseA i X K` and `twistF g i X K` Lie-commute whenever
`gᵀ = g` (eqs. 496–500). -/
theorem twistBaseA_comm_twistF {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {i0 : R} {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i0 X K)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (i : R) :
    ⁅twistBaseA i X K, twistF g i X K⁆ = 0 := by
  rw [twistBaseA_apply, twistF_eq_doubleSum g i X hXK.k_antisymm, smul_lie, lie_smul]
  suffices hzero : ⁅∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] X μ ν, ∑ α : Fin 6, ∑ γ : Fin 6,
      ∑ β : Fin 6, K α γ ⊗ₜ[R] (X α β * lowerFirstIndex g K γ β)⁆ = 0 by
    rw [hzero, smul_zero, smul_zero]
  have hkc (a b c d : Fin 6) : Commute (K a b) (K c d) :=
    sub_eq_zero.mp (by simpa [Ring.lie_def] using hXK.k_comm a b c d)
  simp_rw [finset_lie_sum', finset_sum_lie', tmul_lie_tmul_of_commute_left (hkc _ _ _ _),
    assoc_lie_mul_t, hXK.x_comm, zero_mul, zero_add, lie_X_lowerFirstIndex hXK g]
  have hμν (α γ β : Fin 6) : (∑ μ : Fin 6, ∑ ν : Fin 6, (K μ ν * K α γ) ⊗ₜ[R] (X α β * (i0 •
      ((if ν = β then g γ μ • (1 : A) else 0) - (if μ = β then g γ ν • (1 : A) else 0))))) =
      (2 * i0) • ((lowerFirstIndex g K γ β * K α γ) ⊗ₜ[R] X α β) := by
    let t (μ ν : Fin 6) := (K μ ν * K α γ) ⊗ₜ[R] X α β
    simp_rw [show ∀ μ ν : Fin 6, (K μ ν * K α γ) ⊗ₜ[R] (X α β * (i0 • ((if ν = β then g γ μ •
        (1 : A) else 0) - (if μ = β then g γ ν • (1 : A) else 0)))) = i0 • ((if ν = β then
        g γ μ • t μ ν else 0) - (if μ = β then g γ ν • t μ ν else 0)) from fun μ ν => by
      rw [Algebra.mul_smul_comm, mul_sub, TensorProduct.tmul_smul, TensorProduct.tmul_sub]
      congr 1; split_ifs <;> simp [t, Algebra.mul_smul_comm, TensorProduct.tmul_smul],
      ← Finset.smul_sum, Finset.sum_sub_distrib]
    rw [show (∑ μ : Fin 6, ∑ ν : Fin 6, if ν = β then g γ μ • t μ ν else 0) =
        (lowerFirstIndex g K γ β * K α γ) ⊗ₜ[R] X α β by
      simp [t, lowerFirstIndex_apply, Finset.sum_mul, TensorProduct.sum_tmul,
        TensorProduct.smul_tmul', Algebra.smul_mul_assoc],
      show (∑ μ : Fin 6, ∑ ν : Fin 6, if μ = β then g γ ν • t μ ν else 0) =
        -((lowerFirstIndex g K γ β * K α γ) ⊗ₜ[R] X α β) by
      rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        lowerFirstIndex_apply, Finset.sum_mul, TensorProduct.sum_tmul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun ν _ => by dsimp only [t]; rw [hXK.k_antisymm β ν, neg_mul,
        TensorProduct.neg_tmul, smul_neg, TensorProduct.smul_tmul', Algebra.smul_mul_assoc],
      sub_neg_eq_add, ← two_smul R, smul_smul, mul_comm i0 2]
  simp_rw [hμν, ← Finset.smul_sum]
  rw [show (∑ α : Fin 6, ∑ γ : Fin 6, ∑ β : Fin 6, (lowerFirstIndex g K γ β * K α γ) ⊗ₜ[R]
      X α β) = ∑ α : Fin 6, ∑ β : Fin 6, (∑ γ : Fin 6, lowerFirstIndex g K γ β * K α γ) ⊗ₜ[R]
      X α β from Finset.sum_congr rfl fun α _ => by
    rw [Finset.sum_comm]; simp_rw [TensorProduct.sum_tmul]]
  have hsym (α β : Fin 6) : (∑ γ : Fin 6, lowerFirstIndex g K γ β * K α γ) =
      ∑ γ : Fin 6, lowerFirstIndex g K γ α * K β γ := by
    simp only [lowerFirstIndex_apply, Finset.sum_mul, Algebra.smul_mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun γ _ => by
      rw [show g γ τ = g τ γ by simpa using congrFun (congrFun hg τ) γ,
        hXK.k_antisymm τ β, hXK.k_antisymm α γ, neg_mul_neg, (hkc β τ γ α).eq]
  rw [fin_sum_skew_zero (fun α β => (∑ γ : Fin 6, lowerFirstIndex g K γ β * K α γ) ⊗ₜ[R] X α β)
    (fun α β => by rw [hsym α β, hXK.x_antisymm α β, TensorProduct.tmul_neg])
    (fun α => by rw [hXK.x_diag α, TensorProduct.tmul_zero]), smul_zero]

/-- Multiplicative commutation `Commute (twistBaseA i X K) (twistF g i X K)`. -/
theorem commute_twistBaseA_twistF {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] {i0 : R} {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i0 X K)
    {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (i : R) :
    Commute (twistBaseA i X K) (twistF g i X K) :=
  sub_eq_zero.mp (by simpa [Ring.lie_def] using twistBaseA_comm_twistF hXK hg i)

private theorem cauchy_binom_eq {B : Type*} [Ring B] [Module ℚ B] {a b : B}
    (hcomm : Commute a b) (N : ℕ) : ∑ j ∈ Finset.range (N + 1),
      ((j.factorial : ℚ)⁻¹ • (-a) ^ j) * (((N - j).factorial : ℚ)⁻¹ • (a + b) ^ (N - j)) =
      (N.factorial : ℚ)⁻¹ • b ^ N := by
  have hbinom := (((Commute.refl a).add_right hcomm).neg_left.add_pow N).symm
  rw [neg_add_cancel_left] at hbinom
  have hterm : ∀ j ∈ Finset.range (N + 1), ((j.factorial : ℚ)⁻¹ • (-a) ^ j) *
      (((N - j).factorial : ℚ)⁻¹ • (a + b) ^ (N - j)) =
      (N.factorial : ℚ)⁻¹ • (((-a) ^ j * (a + b) ^ (N - j)) * N.choose j) := fun j hj => by
    have hjN := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hq : (j.factorial : ℚ)⁻¹ * ((N - j).factorial : ℚ)⁻¹ =
        (N.factorial : ℚ)⁻¹ * (N.choose j : ℚ) := by
      rw [Nat.choose_eq_factorial_div_factorial hjN, Nat.cast_div
        (Nat.factorial_mul_factorial_dvd_factorial hjN) (by positivity), Nat.cast_mul]; field_simp
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, hq, ← smul_smul,
      ← Nat.cast_commute (N.choose j), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, ← hbinom]

/-- Order-$N$ Cauchy product identity $e^{-A} e^{A + \lambda F} = e^{\lambda F}$ (eq. 496 →
500). -/
theorem twist_bch_cauchy_eq {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] [Algebra ℚ A] {i0 : R} {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i0 X K) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (i lam : R)
    (N : ℕ) : let A₀ := twistBaseA i X K; let F := twistF g i X K
    ∑ j ∈ Finset.range (N + 1), ((j.factorial : ℚ)⁻¹ • (-A₀) ^ j) *
      (((N - j).factorial : ℚ)⁻¹ • (A₀ + lam • F) ^ (N - j)) =
      (N.factorial : ℚ)⁻¹ • (lam • F) ^ N :=
  cauchy_binom_eq ((commute_twistBaseA_twistF hXK hg i).smul_right lam) N

/-- Formal `PowerSeries` BCH identity $e^{-A} e^{A + \lambda F} = e^{\lambda F}$ without
nilpotency hypotheses on `twistBaseA` (eqs. 496–500). -/
theorem twist_bch_powerSeries_eq {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A]
    [Algebra R A] [Algebra ℚ A] {i0 : R} {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i0 X K) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (i lam : R) :
    let A₀ := twistBaseA i X K; let F := twistF g i X K
    PowerSeries.mk (fun n => (n.factorial : ℚ)⁻¹ • (-A₀) ^ n) *
        PowerSeries.mk (fun n => (n.factorial : ℚ)⁻¹ • (A₀ + lam • F) ^ n) =
      PowerSeries.mk (fun n => (n.factorial : ℚ)⁻¹ • (lam • F) ^ n) := by
  intro A₀ F; ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j k => PowerSeries.coeff j (PowerSeries.mk fun m => (m.factorial : ℚ)⁻¹ • (-A₀) ^ m) *
      PowerSeries.coeff k (PowerSeries.mk fun m => (m.factorial : ℚ)⁻¹ • (A₀ + lam • F) ^ m)) n]
  simp_rw [PowerSeries.coeff_mk]
  exact twist_bch_cauchy_eq hXK hg i lam n

/-- Nilpotent BCH identity $e^{-A} e^{A + f} = e^f$ for commuting nilpotent elements. -/
theorem twist_bch_nilpotent_eq {B : Type*} [Ring B] [Module ℚ B] {a f : B}
    (hcomm : Commute a f) (ha : IsNilpotent a) (hf : IsNilpotent f) :
    IsNilpotent.exp (-a) * IsNilpotent.exp (a + f) = IsNilpotent.exp f := by
  rw [← IsNilpotent.exp_add_of_commute (((Commute.refl a).add_right hcomm).neg_left) ha.neg
    (hcomm.isNilpotent_add ha hf), neg_add_cancel_left]

section DualBCH
attribute [local instance 100] invertibleTwoDual
variable {R A_D : Type*} [CommRing R] [Invertible (2 : R)] [Ring A_D]
  [Algebra (DualNumber R) A_D]

/-- Over `DualNumber R` at $\lambda = \varepsilon$, `twistFParam` squares to zero. -/
theorem twistFParam_dual_sq (gD : Matrix (Fin 6) (Fin 6) (DualNumber R)) (iD : DualNumber R)
    (X_D K_D : Fin 6 → Fin 6 → A_D) :
    twistFParam gD iD (DualNumber.eps : DualNumber R) X_D K_D ^ 2 = 0 := by
  rw [twistFParam_apply, pow_two, smul_mul_smul_comm, DualNumber.eps_mul_eps, zero_smul]

/-- Over `DualNumber R` at $\lambda = \varepsilon$, `exp (ε • F) = 1 + ε • F`. -/
theorem exp_twistFParam_dual [Algebra ℚ A_D] (gD : Matrix (Fin 6) (Fin 6) (DualNumber R))
    (iD : DualNumber R) (X_D K_D : Fin 6 → Fin 6 → A_D) :
    IsNilpotent.exp (twistFParam gD iD (DualNumber.eps : DualNumber R) X_D K_D) =
      1 + twistFParam gD iD (DualNumber.eps : DualNumber R) X_D K_D := by
  rw [IsNilpotent.exp_eq_sum (twistFParam_dual_sq gD iD X_D K_D),
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]; simp

/-- Non-vacuous dual-number `PowerSeries` BCH identity
$e^{-A} e^{A + \varepsilon F} = 1 + \varepsilon F T$ without nilpotency assumptions on
`twistBaseA` (eqs. 496–500). -/
theorem twist_bch_dual_eq [Algebra ℚ A_D] {i0 : DualNumber R} {X_D K_D : Fin 6 → Fin 6 → A_D}
    (hXK : IsHeisenbergPair i0 X_D K_D) {gD : Matrix (Fin 6) (Fin 6) (DualNumber R)}
    (hgD : gDᵀ = gD) (iD : DualNumber R) :
    let A₀ := twistBaseA iD X_D K_D
    let Fε := twistFParam gD iD (DualNumber.eps : DualNumber R) X_D K_D
    PowerSeries.mk (fun n => (n.factorial : ℚ)⁻¹ • (-A₀) ^ n) *
        PowerSeries.mk (fun n => (n.factorial : ℚ)⁻¹ • (A₀ + Fε) ^ n) =
      1 + PowerSeries.C Fε * PowerSeries.X := by
  intro A₀ Fε
  have hps := twist_bch_powerSeries_eq hXK hgD iD (DualNumber.eps : DualNumber R)
  dsimp only at hps; rw [← twistFParam_apply] at hps; rw [hps]; ext n
  rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_one,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
  rcases n with _ | _ | n
  · simp
  · change (1 : ℚ)⁻¹ • Fε ^ 1 = _; simp [Fε]
  · have hpow : Fε ^ (n + 2) = 0 := by
      rw [add_comm n 2, pow_add, twistFParam_dual_sq, zero_mul]
    change ((n + 2).factorial : ℚ)⁻¹ • Fε ^ (n + 2) = _
    rw [hpow, smul_zero]; simp
end DualBCH
end BCHDerivation

/-! ### 3. Twist conjugation (eqs. 491, 509) -/

section TwistConjugation
section Infinitesimal
variable {R A : Type*} [CommRing R] [Invertible (2 : R)] [Ring A] [Algebra R A]

/-- Bracket of `twistF g i X K` with $\Delta_0 K^{\mu\nu}$ for arbitrary `i` and `i0`. -/
theorem twistF_bracket_deltaZero_gen {i0 : R} {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i0 X K) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (i : R)
    (μ ν : Fin 6) :
    ⁅twistF g i X K, deltaZero (R := R) (K μ ν)⁆ = -(i * i0 * ⅟(2 : R)) • ∑ α : Fin 6,
      (K μ α ⊗ₜ[R] lowerSecondIndex g K ν α - K ν α ⊗ₜ[R] lowerSecondIndex g K μ α) := by
  let LF := lowerFirstIndex g K
  rw [twistF_eq_doubleSum g i X hXK.k_antisymm, deltaZero_apply, smul_lie, lie_add]
  have hkc (a b c d : Fin 6) : Commute (K a b) (K c d) :=
    sub_eq_zero.mp (by simpa [Ring.lie_def] using hXK.k_comm a b c d)
  have hL : ⁅∑ α : Fin 6, ∑ γ : Fin 6, ∑ β : Fin 6, K α γ ⊗ₜ[R] (X α β * LF γ β),
      K μ ν ⊗ₜ[R] (1 : A)⁆ = 0 := by
    simp_rw [finset_sum_lie', tmul_lie_tmul_of_commute_left (hkc _ _ μ ν)]; simp [Ring.lie_def]
  have hLK (γ β : Fin 6) : ⁅LF γ β, K μ ν⁆ = 0 := by
    dsimp only [LF]; simp [lowerFirstIndex_apply, finset_sum_lie', smul_lie, hXK.k_comm]
  have hR1 : ⁅∑ α : Fin 6, ∑ γ : Fin 6, ∑ β : Fin 6, K α γ ⊗ₜ[R] (X α β * LF γ β),
      (1 : A) ⊗ₜ[R] K μ ν⁆ = i0 • ∑ γ : Fin 6, (K μ γ ⊗ₜ[R] LF γ ν - K ν γ ⊗ₜ[R] LF γ μ) := by
    have hsum (a b : Fin 6) : (∑ α : Fin 6, ∑ γ : Fin 6, ∑ β : Fin 6,
        if α = a ∧ β = b then K α γ ⊗ₜ[R] LF γ β else 0) = ∑ γ : Fin 6, K a γ ⊗ₜ[R] LF γ b := by
      simp_rw [show ∀ α γ : Fin 6, (∑ β : Fin 6, if α = a ∧ β = b then K α γ ⊗ₜ[R] LF γ β
        else 0) = if α = a then K α γ ⊗ₜ[R] LF γ b else 0 from
          fun α γ => by by_cases h : α = a <;> simp [h]]; rw [Finset.sum_comm]; simp
    simp_rw [finset_sum_lie', show ∀ α γ β : Fin 6,
        ⁅K α γ ⊗ₜ[R] (X α β * LF γ β), (1 : A) ⊗ₜ[R] K μ ν⁆ = i0 • ((if α = μ ∧ β = ν then
          K α γ ⊗ₜ[R] LF γ β else 0) - (if α = ν ∧ β = μ then K α γ ⊗ₜ[R] LF γ β else 0)) from
      fun α γ β => by
        rw [tmul_lie_tmul_of_commute_left (Commute.one_right _), mul_one, assoc_mul_lie_t, hLK,
          mul_zero, zero_add, hXK.xk_comm, Algebra.smul_mul_assoc, sub_mul, ite_mul, ite_mul,
          one_mul, zero_mul, TensorProduct.tmul_smul, TensorProduct.tmul_sub]
        congr 2 <;> split_ifs <;> simp, ← Finset.smul_sum, Finset.sum_sub_distrib, hsum]
  rw [hL, zero_add, hR1, smul_smul, show (∑ γ : Fin 6, (K μ γ ⊗ₜ[R] LF γ ν -
      K ν γ ⊗ₜ[R] LF γ μ)) = -∑ α : Fin 6, (K μ α ⊗ₜ[R] lowerSecondIndex g K ν α -
        K ν α ⊗ₜ[R] lowerSecondIndex g K μ α) by
    dsimp only [LF]; rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun α _ => by
      rw [lowerSecondIndex_eq_neg_lowerFirstIndex hg hXK.k_antisymm ν α,
        lowerSecondIndex_eq_neg_lowerFirstIndex hg hXK.k_antisymm μ α]
      simp only [TensorProduct.tmul_neg, neg_sub_neg, neg_sub], smul_neg, ← neg_smul]
  congr 1; ring

/-- Twist bracket identity $[F, \Delta_0 K^{\mu\nu}] = \frac{1}{2} \sum_\alpha (K^{\mu\alpha}
\otimes K^\nu_{\ \alpha} - K^{\nu\alpha} \otimes K^\mu_{\ \alpha})$ when $i^2 = -1$ and
$g^{\mathsf{T}} = g$ (eqs. 491, 509). -/
theorem twistF_bracket_deltaZero {i : R} (hi : i * i = -1) {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i X K) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) :
    ⁅twistF g i X K, deltaZero (R := R) (K μ ν)⁆ = ⅟(2 : R) • ∑ α : Fin 6,
      (K μ α ⊗ₜ[R] lowerSecondIndex g K ν α - K ν α ⊗ₜ[R] lowerSecondIndex g K μ α) := by
  rw [twistF_bracket_deltaZero_gen hXK hg i μ ν, hi]; congr 1; ring

/-- Infinitesimal conjugation $\Delta_0 K^{\mu\nu} - [F, \Delta_0 K^{\mu\nu}] = \Delta K^{\mu\nu}$
(eq. 509). -/
theorem deltaZero_sub_bracket_twistF_eq_deltaK {i : R} (hi : i * i = -1) {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i X K) {g : Matrix (Fin 6) (Fin 6) R} (hg : gᵀ = g) (μ ν : Fin 6) :
    deltaZero (R := R) (K μ ν) - ⁅twistF g i X K, deltaZero (R := R) (K μ ν)⁆ =
      deltaK g K μ ν := by
  rw [twistF_bracket_deltaZero hi hXK hg μ ν, deltaK_def, deltaKParam_apply, one_mul]
end Infinitesimal

section DualConj
attribute [local instance 100] invertibleTwoDual
variable {R A_D : Type*} [CommRing R] [Invertible (2 : R)] [Ring A_D]
  [Algebra (DualNumber R) A_D] [Algebra ℚ A_D]

/-- Exact twist conjugation $\exp(-\varepsilon F) \Delta_0(K^{\mu\nu}) \exp(\varepsilon F) =
\Delta_\varepsilon K^{\mu\nu}$ over `DualNumber R` for general `gD` and `iD^2 = -1` (eq. 509). -/
theorem twist_dual_deltaZero_conj_of_dual {iD : DualNumber R} (hiD : iD * iD = -1)
    {gD : Matrix (Fin 6) (Fin 6) (DualNumber R)} (hgD : gDᵀ = gD)
    {X_D K_D : Fin 6 → Fin 6 → A_D} (hXK : IsHeisenbergPair iD X_D K_D) (μ ν : Fin 6) :
    let Fε := twistFParam gD iD (DualNumber.eps : DualNumber R) X_D K_D
    IsNilpotent.exp (-Fε) * deltaZero (R := DualNumber R) (K_D μ ν) * IsNilpotent.exp Fε =
      deltaKParam gD (DualNumber.eps : DualNumber R) K_D μ ν := by
  intro Fε; let dz := deltaZero (R := DualNumber R) (K_D μ ν)
  have hexpNeg : IsNilpotent.exp (-Fε) = 1 - Fε := by
    rw [IsNilpotent.exp_eq_sum (by rw [neg_pow_two, twistFParam_dual_sq] : (-Fε) ^ 2 = 0),
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]; simp [sub_eq_add_neg]
  have hFzF (z : A_D ⊗[DualNumber R] A_D) : Fε * z * Fε = 0 := by
    simp only [Fε, twistFParam_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
      DualNumber.eps_mul_eps, zero_smul]
  rw [hexpNeg, exp_twistFParam_dual, sub_mul, one_mul, mul_add, mul_one, sub_mul, hFzF, sub_zero,
    show dz - Fε * dz + dz * Fε = dz - ⁅Fε, dz⁆ by rw [Ring.lie_def]; abel,
    show ⁅Fε, dz⁆ = DualNumber.eps • ⁅twistF gD iD X_D K_D, dz⁆ from smul_lie ..,
    twistF_bracket_deltaZero hiD hXK hgD μ ν, smul_smul, deltaKParam_apply]

/-- Exact twist conjugation $\exp(-\varepsilon F) \Delta_0(K^{\mu\nu}) \exp(\varepsilon F) =
\Delta_\varepsilon K^{\mu\nu}$ over `DualNumber R` for lifted scalars (eqs. 491, 509). -/
theorem twist_dual_deltaZero_conj {i : R} (hi : i * i = -1) {g : Matrix (Fin 6) (Fin 6) R}
    (hg : gᵀ = g) {X_D K_D : Fin 6 → Fin 6 → A_D}
    (hXK : IsHeisenbergPair (algebraMap R (DualNumber R) i) X_D K_D) (μ ν : Fin 6) :
    let g_D := g.map (algebraMap R (DualNumber R))
    let Fε := twistFParam g_D (algebraMap R (DualNumber R) i) (DualNumber.eps : DualNumber R)
      X_D K_D
    IsNilpotent.exp (-Fε) * deltaZero (R := DualNumber R) (K_D μ ν) * IsNilpotent.exp Fε =
      deltaKParam g_D (DualNumber.eps : DualNumber R) K_D μ ν :=
  twist_dual_deltaZero_conj_of_dual (by rw [← map_mul, hi, map_neg, map_one])
    (by rw [← Matrix.transpose_map, hg]) hXK μ ν
end DualConj
end TwistConjugation

/-! ### 4. Repaired 4D component expansion of `twistF` (lines 515–521) -/

section FourDTwist
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- The $K^{ij} \otimes [\dots]$ block of the $4\mathrm{D}$ twist exponent (line 515). -/
def twistFBlockK (a b : Fin 4 → R) (α αInv β βInv : R) (X K : Fin 6 → Fin 6 → A) : A ⊗[R] A :=
  ∑ i : Fin 4, ∑ j : Fin 4, yangM K i j ⊗ₜ[R] ((∑ k : Fin 4, yangM X i k *
    (lower4 (fun l => yangM K l k) j - (β * a j) • heisQ βInv K k - (α * b j) • heisY αInv K k))
    + yangX β X i * (lower4 (heisQ βInv K) j - (α * b j) • heisW αInv βInv K) +
    yangP α X i * (lower4 (heisY αInv K) j + (β * a j) • heisW αInv βInv K))
theorem twistFBlockK_def (a b : Fin 4 → R) (α αInv β βInv : R) (X : Fin 6 → Fin 6 → A) :
    twistFBlockK a b α αInv β βInv X = fun K => ∑ i : Fin 4, ∑ j : Fin 4, yangM K i j ⊗ₜ[R]
      ((∑ k : Fin 4, yangM X i k * (lower4 (fun l => yangM K l k) j - (β * a j) • heisQ βInv K k
        - (α * b j) • heisY αInv K k)) + yangX β X i * (lower4 (heisQ βInv K) j - (α * b j) •
        heisW αInv βInv K) + yangP α X i * (lower4 (heisY αInv K) j + (β * a j) •
        heisW αInv βInv K)) := by funext K; rw [twistFBlockK]
@[simp] theorem twistFBlockK_apply (a b : Fin 4 → R) (α αInv β βInv : R)
    (X K : Fin 6 → Fin 6 → A) : twistFBlockK a b α αInv β βInv X K =
    ∑ i : Fin 4, ∑ j : Fin 4, yangM K i j ⊗ₜ[R] ((∑ k : Fin 4, yangM X i k * (lower4 (fun l =>
      yangM K l k) j - (β * a j) • heisQ βInv K k - (α * b j) • heisY αInv K k)) + yangX β X i *
      (lower4 (heisQ βInv K) j - (α * b j) • heisW αInv βInv K) + yangP α X i *
      (lower4 (heisY αInv K) j + (β * a j) • heisW αInv βInv K)) := by rw [twistFBlockK]

/-- The $Q^i \otimes [\dots]$ block of the $4\mathrm{D}$ twist exponent (lines 516–517). -/
def twistFBlockQ (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R) (X K : Fin 6 → Fin 6 → A) :
    A ⊗[R] A := ∑ i : Fin 4, heisQ βInv K i ⊗ₜ[R]
  (-β • (∑ j : Fin 4, yangM X i j * ((∑ k : Fin 4, a k • yangM K j k) + (β * aTilde A0 a) •
    heisQ βInv K j + (α * rhoTilde A0 B0 r a b) • heisY αInv K j)) + β • (yangX β X i *
    ((∑ j : Fin 4, a j • heisQ βInv K j) - (α * rhoTilde A0 B0 r a b) • heisW αInv βInv K)) +
    ∑ j : Fin 4, yangX β X j * (lower4 (fun l => yangM K l j) i - (β * a i) • heisQ βInv K j -
    (α * b i) • heisY αInv K j) + β • (yangP α X i * ((∑ j : Fin 4, a j • heisY αInv K j) +
    (β * aTilde A0 a) • heisW αInv βInv K)) - yangH α β X * (lower4 (heisY αInv K) i +
    (β * a i) • heisW αInv βInv K))
theorem twistFBlockQ_def (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (X : Fin 6 → Fin 6 → A) : twistFBlockQ A0 B0 r a b α αInv β βInv X = fun K => ∑ i : Fin 4,
    heisQ βInv K i ⊗ₜ[R] (-β • (∑ j : Fin 4, yangM X i j * ((∑ k : Fin 4, a k • yangM K j k) +
      (β * aTilde A0 a) • heisQ βInv K j + (α * rhoTilde A0 B0 r a b) • heisY αInv K j)) + β •
      (yangX β X i * ((∑ j : Fin 4, a j • heisQ βInv K j) - (α * rhoTilde A0 B0 r a b) •
      heisW αInv βInv K)) + ∑ j : Fin 4, yangX β X j * (lower4 (fun l => yangM K l j) i -
      (β * a i) • heisQ βInv K j - (α * b i) • heisY αInv K j) + β • (yangP α X i *
      ((∑ j : Fin 4, a j • heisY αInv K j) + (β * aTilde A0 a) • heisW αInv βInv K)) -
      yangH α β X * (lower4 (heisY αInv K) i + (β * a i) • heisW αInv βInv K)) := by
  funext K; rw [twistFBlockQ]
@[simp] theorem twistFBlockQ_apply (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (X K : Fin 6 → Fin 6 → A) : twistFBlockQ A0 B0 r a b α αInv β βInv X K = ∑ i : Fin 4,
    heisQ βInv K i ⊗ₜ[R] (-β • (∑ j : Fin 4, yangM X i j * ((∑ k : Fin 4, a k • yangM K j k) +
      (β * aTilde A0 a) • heisQ βInv K j + (α * rhoTilde A0 B0 r a b) • heisY αInv K j)) + β •
      (yangX β X i * ((∑ j : Fin 4, a j • heisQ βInv K j) - (α * rhoTilde A0 B0 r a b) •
      heisW αInv βInv K)) + ∑ j : Fin 4, yangX β X j * (lower4 (fun l => yangM K l j) i -
      (β * a i) • heisQ βInv K j - (α * b i) • heisY αInv K j) + β • (yangP α X i *
      ((∑ j : Fin 4, a j • heisY αInv K j) + (β * aTilde A0 a) • heisW αInv βInv K)) -
      yangH α β X * (lower4 (heisY αInv K) i + (β * a i) • heisW αInv βInv K)) := by
  rw [twistFBlockQ]

/-- Repaired $Y^i \otimes [\dots]$ block of the $4\mathrm{D}$ twist exponent (removing the
spurious $\beta$ on $b_j Q^j$ in line 519). -/
def twistFBlockY (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R) (X K : Fin 6 → Fin 6 → A) :
    A ⊗[R] A := ∑ i : Fin 4, heisY αInv K i ⊗ₜ[R]
  (-α • (∑ j : Fin 4, yangM X i j * ((∑ k : Fin 4, b k • yangM K j k) + (α * bTilde B0 b) •
    heisY αInv K j + (β * rhoTilde A0 B0 r a b) • heisQ βInv K j)) + α • (yangP α X i *
    ((∑ j : Fin 4, b j • heisY αInv K j) + (β * rhoTilde A0 B0 r a b) • heisW αInv βInv K)) +
    ∑ j : Fin 4, yangP α X j * (lower4 (fun l => yangM K l j) i - (α * b i) • heisY αInv K j -
    (β * a i) • heisQ βInv K j) + α • (yangX β X i * ((∑ j : Fin 4, b j • heisQ βInv K j) -
    (α * bTilde B0 b) • heisW αInv βInv K)) + yangH α β X * (lower4 (heisQ βInv K) i -
    (α * b i) • heisW αInv βInv K))
theorem twistFBlockY_def (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (X : Fin 6 → Fin 6 → A) : twistFBlockY A0 B0 r a b α αInv β βInv X = fun K => ∑ i : Fin 4,
    heisY αInv K i ⊗ₜ[R] (-α • (∑ j : Fin 4, yangM X i j * ((∑ k : Fin 4, b k • yangM K j k) +
      (α * bTilde B0 b) • heisY αInv K j + (β * rhoTilde A0 B0 r a b) • heisQ βInv K j)) + α •
      (yangP α X i * ((∑ j : Fin 4, b j • heisY αInv K j) + (β * rhoTilde A0 B0 r a b) •
      heisW αInv βInv K)) + ∑ j : Fin 4, yangP α X j * (lower4 (fun l => yangM K l j) i -
      (α * b i) • heisY αInv K j - (β * a i) • heisQ βInv K j) + α • (yangX β X i *
      ((∑ j : Fin 4, b j • heisQ βInv K j) - (α * bTilde B0 b) • heisW αInv βInv K)) +
      yangH α β X * (lower4 (heisQ βInv K) i - (α * b i) • heisW αInv βInv K)) := by
  funext K; rw [twistFBlockY]
@[simp] theorem twistFBlockY_apply (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (X K : Fin 6 → Fin 6 → A) : twistFBlockY A0 B0 r a b α αInv β βInv X K = ∑ i : Fin 4,
    heisY αInv K i ⊗ₜ[R] (-α • (∑ j : Fin 4, yangM X i j * ((∑ k : Fin 4, b k • yangM K j k) +
      (α * bTilde B0 b) • heisY αInv K j + (β * rhoTilde A0 B0 r a b) • heisQ βInv K j)) + α •
      (yangP α X i * ((∑ j : Fin 4, b j • heisY αInv K j) + (β * rhoTilde A0 B0 r a b) •
      heisW αInv βInv K)) + ∑ j : Fin 4, yangP α X j * (lower4 (fun l => yangM K l j) i -
      (α * b i) • heisY αInv K j - (β * a i) • heisQ βInv K j) + α • (yangX β X i *
      ((∑ j : Fin 4, b j • heisQ βInv K j) - (α * bTilde B0 b) • heisW αInv βInv K)) +
      yangH α β X * (lower4 (heisQ βInv K) i - (α * b i) • heisW αInv βInv K)) := by
  rw [twistFBlockY]

/-- Repaired $W \otimes [\dots]$ block of the $4\mathrm{D}$ twist exponent (fixing
$-\beta\tilde{\rho} Q^i$ to $+\beta\tilde{\rho} Q^i$ in line 520). -/
def twistFBlockW (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R) (X K : Fin 6 → Fin 6 → A) :
    A ⊗[R] A := heisW αInv βInv K ⊗ₜ[R]
  (α • (∑ i : Fin 4, yangX β X i * ((α * bTilde B0 b) • heisY αInv K i +
    (β * rhoTilde A0 B0 r a b) • heisQ βInv K i + ∑ j : Fin 4, b j • yangM K i j)) -
    β • (∑ i : Fin 4, yangP α X i * ((β * aTilde A0 a) • heisQ βInv K i +
    (α * rhoTilde A0 B0 r a b) • heisY αInv K i + ∑ j : Fin 4, a j • yangM K i j)) +
    yangH α β X * ((∑ i : Fin 4, (β * a i) • heisQ βInv K i) +
    (∑ i : Fin 4, (α * b i) • heisY αInv K i)))
theorem twistFBlockW_def (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (X : Fin 6 → Fin 6 → A) : twistFBlockW A0 B0 r a b α αInv β βInv X = fun K =>
    heisW αInv βInv K ⊗ₜ[R] (α • (∑ i : Fin 4, yangX β X i * ((α * bTilde B0 b) • heisY αInv K i
      + (β * rhoTilde A0 B0 r a b) • heisQ βInv K i + ∑ j : Fin 4, b j • yangM K i j)) -
      β • (∑ i : Fin 4, yangP α X i * ((β * aTilde A0 a) • heisQ βInv K i +
      (α * rhoTilde A0 B0 r a b) • heisY αInv K i + ∑ j : Fin 4, a j • yangM K i j)) +
      yangH α β X * ((∑ i : Fin 4, (β * a i) • heisQ βInv K i) +
      (∑ i : Fin 4, (α * b i) • heisY αInv K i))) := by funext K; rw [twistFBlockW]
@[simp] theorem twistFBlockW_apply (A0 B0 r : R) (a b : Fin 4 → R) (α αInv β βInv : R)
    (X K : Fin 6 → Fin 6 → A) : twistFBlockW A0 B0 r a b α αInv β βInv X K =
    heisW αInv βInv K ⊗ₜ[R] (α • (∑ i : Fin 4, yangX β X i * ((α * bTilde B0 b) • heisY αInv K i
      + (β * rhoTilde A0 B0 r a b) • heisQ βInv K i + ∑ j : Fin 4, b j • yangM K i j)) -
      β • (∑ i : Fin 4, yangP α X i * ((β * aTilde A0 a) • heisQ βInv K i +
      (α * rhoTilde A0 B0 r a b) • heisY αInv K i + ∑ j : Fin 4, a j • yangM K i j)) +
      yangH α β X * ((∑ i : Fin 4, (β * a i) • heisQ βInv K i) +
      (∑ i : Fin 4, (α * b i) • heisY αInv K i))) := by rw [twistFBlockW]

private theorem sum4_yangM_tmul_sub [Invertible (2 : R)] {K : Fin 6 → Fin 6 → A}
    (hK : ∀ μ ν : Fin 6, K μ ν = -K ν μ) (T : Fin 4 → Fin 4 → A) :
    ⅟(2 : R) • (∑ j : Fin 4, ∑ k : Fin 4, yangM K j k ⊗ₜ[R] (T j k - T k j)) =
      ∑ j : Fin 4, ∑ k : Fin 4, yangM K j k ⊗ₜ[R] T j k := by
  simp_rw [TensorProduct.tmul_sub, Finset.sum_sub_distrib]
  rw [show (∑ j : Fin 4, ∑ k : Fin 4, yangM K j k ⊗ₜ[R] T k j) = -∑ j : Fin 4, ∑ k : Fin 4,
      yangM K j k ⊗ₜ[R] T j k by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
      rw [yangM_def, yangM_def, hK (k.castAdd 2) (j.castAdd 2), TensorProduct.neg_tmul],
    sub_neg_eq_add, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

/-- Repaired $4\mathrm{D}$ component decomposition of `twistF (deformedMetric A0 B0 r a b) i X K`
(correcting lines 515–521). -/
theorem twistF_fourD [Invertible (2 : R)] {i0 A0 B0 r α αInv β βInv : R} {a b : Fin 4 → R}
    {X K : Fin 6 → Fin 6 → A} (hXK : IsHeisenbergPair i0 X K) (hα : α * αInv = 1)
    (hβ : β * βInv = 1) (i : R) :
    twistF (deformedMetric A0 B0 r a b) i X K = (i * ⅟(2 : R)) •
      (twistFBlockK a b α αInv β βInv X K + twistFBlockQ A0 B0 r a b α αInv β βInv X K +
       twistFBlockY A0 B0 r a b α αInv β βInv X K +
       twistFBlockW A0 B0 r a b α αInv β βInv X K) := by
  let g := deformedMetric A0 B0 r a b; let D (μ ν : Fin 6) : A := weylOrder1M g X K μ ν - X μ ν
  let f (μ ν : Fin 6) : A ⊗[R] A := K μ ν ⊗ₜ[R] D μ ν
  have hsym (μ ν : Fin 6) : f μ ν = f ν μ := by
    simp only [f, D]; rw [hXK.k_antisymm μ ν, weylOrder1M_antisymm g hXK.x_antisymm K μ ν,
      hXK.x_antisymm μ ν, show -weylOrder1M g X K ν μ - -X ν μ = -D ν μ by simp only [D]; abel,
      TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]
  rw [twistF_apply]; congr 1
  rw [show (∑ μ : Fin 6, ∑ ν : Fin 6, K μ ν ⊗ₜ[R] (weylOrder1M g X K μ ν - X μ ν)) =
      (∑ j : Fin 4, ∑ k : Fin 4, f (j.castAdd 2) (k.castAdd 2)) +
        (2 : R) • (∑ j : Fin 4, f (j.castAdd 2) 4) + (2 : R) • (∑ j : Fin 4, f (j.castAdd 2) 5)
        + (2 : R) • f 4 5 by
    change (∑ μ : Fin 6, ∑ ν : Fin 6, f μ ν) = _; rw [sum_fin6_split]
    simp_rw [sum_fin6_split, show ∀ μ : Fin 6, f μ μ = 0 from fun μ => by simp [f, hXK.k_diag μ],
      add_zero, hsym 4, hsym 5, Finset.sum_add_distrib, two_smul]; abel]
  have hKblk : (∑ j : Fin 4, ∑ k : Fin 4, f (j.castAdd 2) (k.castAdd 2)) =
      twistFBlockK a b α αInv β βInv X K := by
    let T : Fin 4 → Fin 4 → A := fun j k => (∑ l : Fin 4, yangM X j l * (lower4 (fun m =>
      yangM K m l) k - (β * a k) • heisQ βInv K l - (α * b k) • heisY αInv K l)) + yangX β X j *
      (lower4 (heisQ βInv K) k - (α * b k) • heisW αInv βInv K) + yangP α X j *
      (lower4 (heisY αInv K) k + (β * a k) • heisW αInv βInv K)
    have hDsub (j k : Fin 4) : D (j.castAdd 2) (k.castAdd 2) = ⅟(2 : R) • (T j k - T k j) := by
      dsimp only [D]
      rw [← yangM_def X j k, weylOrder1M_ij hXK (g := g) rfl hα hβ j k, add_sub_cancel_left]
    simp_rw [f, hDsub, TensorProduct.tmul_smul, ← Finset.smul_sum, ← yangM_def]
    rw [sum4_yangM_tmul_sub hXK.k_antisymm T, twistFBlockK_apply]
  have hQblk : (2 : R) • (∑ j : Fin 4, f (j.castAdd 2) 4) =
      twistFBlockQ A0 B0 r a b α αInv β βInv X K := by
    have hDj := weylOrder1M_X hXK (g := g) rfl hα hβ; dsimp only [f, D] at hDj ⊢
    simp_rw [show ∀ j : Fin 4, K (j.castAdd 2) 4 = β • heisQ βInv K j from fun j => by
        rw [heisQ_apply, smul_smul, hβ, one_smul], TensorProduct.smul_tmul, smul_sub,
      ← yangX_def β X, hDj, add_sub_cancel_left, TensorProduct.tmul_smul, ← Finset.smul_sum,
      smul_smul, mul_invOf_self, one_smul, twistFBlockQ_apply]
  have hYblk : (2 : R) • (∑ j : Fin 4, f (j.castAdd 2) 5) =
      twistFBlockY A0 B0 r a b α αInv β βInv X K := by
    have hDj := weylOrder1M_P hXK (g := g) rfl hα hβ; dsimp only [f, D] at hDj ⊢
    simp_rw [show ∀ j : Fin 4, K (j.castAdd 2) 5 = α • heisY αInv K j from fun j => by
        rw [heisY_apply, smul_smul, hα, one_smul], TensorProduct.smul_tmul, smul_sub,
      ← yangP_def α X, hDj, add_sub_cancel_left, TensorProduct.tmul_smul, ← Finset.smul_sum,
      smul_smul, mul_invOf_self, one_smul, twistFBlockY_apply]
  have hWblk : (2 : R) • f 4 5 = twistFBlockW A0 B0 r a b α αInv β βInv X K := by
    have hK45 : K 4 5 = (α * β) • heisW αInv βInv K := by
      rw [heisW_apply, smul_smul, mul_mul_mul_comm, hα, hβ, mul_one, one_smul]
    have hD45 := weylOrder1M_H hXK (g := g) rfl hα hβ; dsimp only [f, D] at hD45 ⊢
    rw [hK45, TensorProduct.smul_tmul, smul_sub, ← yangH_def α β X, hD45, add_sub_cancel_left,
      TensorProduct.tmul_smul, smul_smul, mul_invOf_self, one_smul, twistFBlockW_apply]
  rw [hKblk, hQblk, hYblk, hWblk]
end FourDTwist

/-! ### 5. Similarity pushforward for Heisenberg pairs, twists, and coproducts (line 422) -/

section SimilarityPushforward
variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private def conjUnitAlgHom (S : Aˣ) : A →ₐ[R] A where
  toFun a := (S : A) * a * (↑S⁻¹ : A)
  map_one' := by simp
  map_mul' a b := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by simp
  map_add' a b := by simp [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]
private noncomputable def expUnit [Module ℚ A] {G : A} (hG : IsNilpotent G) : Aˣ :=
  ⟨IsNilpotent.exp G, IsNilpotent.exp (-G), IsNilpotent.exp_mul_exp_neg_self hG,
    IsNilpotent.exp_neg_mul_exp_self hG⟩
private theorem tensorMap_conjUnit (S : Aˣ) (z : A ⊗[R] A) :
    Algebra.TensorProduct.map (conjUnitAlgHom (R := R) S) (conjUnitAlgHom (R := R) S) z =
      ((S : A) ⊗ₜ[R] (S : A)) * z * ((↑S⁻¹ : A) ⊗ₜ[R] (↑S⁻¹ : A)) := by
  induction z using TensorProduct.inductionOn with
  | tmul a b => simp only [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      conjUnitAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  | add x y hx hy => simp [map_add, mul_add, add_mul, hx, hy]

/-- Conjugation by a unit $S \in A^\times$ preserves `IsHeisenbergPair` (line 422). -/
theorem IsHeisenbergPair.conj_unit {i : R} {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i X K) (S : Aˣ) :
    IsHeisenbergPair i (fun μ ν => (S : A) * X μ ν * (↑S⁻¹ : A))
      (fun μ ν => (S : A) * K μ ν * (↑S⁻¹ : A)) := hXK.map (conjUnitAlgHom S)

/-- Conjugation by $\exp(G)$ for nilpotent $G$ preserves `IsHeisenbergPair` (line 422). -/
theorem IsHeisenbergPair.conj_exp [Module ℚ A] {i : R} {X K : Fin 6 → Fin 6 → A}
    (hXK : IsHeisenbergPair i X K) {G : A} (hG : IsNilpotent G) :
    IsHeisenbergPair i (fun μ ν => IsNilpotent.exp G * X μ ν * IsNilpotent.exp (-G))
      (fun μ ν => IsNilpotent.exp G * K μ ν * IsNilpotent.exp (-G)) :=
  hXK.conj_unit (expUnit hG)

/-- Similarity pushforward of `twistF` under conjugation by $S \otimes S$ (line 422). -/
theorem twistF_conj_unit [Invertible (2 : R)] (g : Matrix (Fin 6) (Fin 6) R) (i : R)
    (X K : Fin 6 → Fin 6 → A) (S : Aˣ) :
    twistF g i (fun μ ν => (S : A) * X μ ν * (↑S⁻¹ : A))
        (fun μ ν => (S : A) * K μ ν * (↑S⁻¹ : A)) =
      ((S : A) ⊗ₜ[R] (S : A)) * twistF g i X K * ((↑S⁻¹ : A) ⊗ₜ[R] (↑S⁻¹ : A)) :=
  (show twistF g i (fun μ ν => conjUnitAlgHom (R := R) S (X μ ν))
      (fun μ ν => conjUnitAlgHom (R := R) S (K μ ν)) =
      Algebra.TensorProduct.map (conjUnitAlgHom (R := R) S) (conjUnitAlgHom (R := R) S)
        (twistF g i X K) by
    simp only [twistF_apply, weylOrder1M_apply, lowerFirstIndex_apply, map_smul, map_sum,
      Algebra.TensorProduct.map_tmul, map_sub, map_add, map_mul]).trans (tensorMap_conjUnit S _)

/-- Similarity pushforward of `twistF` under $\exp(G) \otimes \exp(G)$ (line 422). -/
theorem twistF_conj_exp [Invertible (2 : R)] [Module ℚ A] (g : Matrix (Fin 6) (Fin 6) R) (i : R)
    (X K : Fin 6 → Fin 6 → A) {G : A} (hG : IsNilpotent G) :
    twistF g i (fun μ ν => IsNilpotent.exp G * X μ ν * IsNilpotent.exp (-G))
        (fun μ ν => IsNilpotent.exp G * K μ ν * IsNilpotent.exp (-G)) =
      (IsNilpotent.exp G ⊗ₜ[R] IsNilpotent.exp G) * twistF g i X K *
        (IsNilpotent.exp (-G) ⊗ₜ[R] IsNilpotent.exp (-G)) :=
  twistF_conj_unit g i X K (expUnit hG)

/-- Similarity pushforward of `deltaK` under conjugation by $S \otimes S$ (line 422). -/
theorem deltaK_conj_unit [Invertible (2 : R)] (g : Matrix (Fin 6) (Fin 6) R)
    (K : Fin 6 → Fin 6 → A) (S : Aˣ) (μ ν : Fin 6) :
    deltaK g (fun α β => (S : A) * K α β * (↑S⁻¹ : A)) μ ν =
      ((S : A) ⊗ₜ[R] (S : A)) * deltaK g K μ ν * ((↑S⁻¹ : A) ⊗ₜ[R] (↑S⁻¹ : A)) :=
  (show deltaK g (fun α β => conjUnitAlgHom (R := R) S (K α β)) μ ν =
      Algebra.TensorProduct.map (conjUnitAlgHom (R := R) S) (conjUnitAlgHom (R := R) S)
        (deltaK g K μ ν) by
    simp only [deltaKParam_apply, deltaZero_apply, lowerSecondIndex_apply, map_sub, map_add,
      map_smul, map_sum, Algebra.TensorProduct.map_tmul, map_one]).trans (tensorMap_conjUnit S _)

/-- Similarity pushforward of `deltaK` under $\exp(G) \otimes \exp(G)$ (line 422). -/
theorem deltaK_conj_exp [Invertible (2 : R)] [Module ℚ A] (g : Matrix (Fin 6) (Fin 6) R)
    (K : Fin 6 → Fin 6 → A) {G : A} (hG : IsNilpotent G) (μ ν : Fin 6) :
    deltaK g (fun α β => IsNilpotent.exp G * K α β * IsNilpotent.exp (-G)) μ ν =
      (IsNilpotent.exp G ⊗ₜ[R] IsNilpotent.exp G) * deltaK g K μ ν *
        (IsNilpotent.exp (-G) ⊗ₜ[R] IsNilpotent.exp (-G)) :=
  deltaK_conj_unit g K (expUnit hG) μ ν
end SimilarityPushforward

/-! ### 6. Counterexamples and dual-number BCH non-vacuity witness -/

section Counterexamples
private noncomputable def weylEv (R : Type*) [CommRing R] (p : Pair6) :
    WeylAlgebra R Pair6 →ₗ[R] R where
  toFun T := MvPolynomial.constantCoeff
    ((WeylAlgebra.toPolynomialEndAlgHom R Pair6 T) (MvPolynomial.X p))
  map_add' x y := by simp
  map_smul' c x := by simp
private noncomputable def weylCoeff1 (R : Type*) [CommRing R] (q r : Pair6) :
    WeylAlgebra R Pair6 →ₗ[R] R where
  toFun T := ((WeylAlgebra.toPolynomialEndAlgHom R Pair6 T) (MvPolynomial.X r)).coeff
    (Finsupp.single q 1)
  map_add' x y := by simp
  map_smul' c x := by simp
private noncomputable def weylTensorEvX (R : Type*) [CommRing R] (p q r : Pair6) :
    WeylAlgebra R Pair6 ⊗[R] WeylAlgebra R Pair6 →ₗ[R] R :=
  (LinearMap.mul' R R).comp (TensorProduct.map (weylEv R p) (weylCoeff1 R q r))
private theorem weylTensorEvX_tmul {R : Type*} [CommRing R] (p q r : Pair6)
    (a b : WeylAlgebra R Pair6) :
    weylTensorEvX R p q r (a ⊗ₜ[R] b) = weylEv R p a * weylCoeff1 R q r b := by
  simp [weylTensorEvX]
private theorem pair6_swap_ne {a b : Fin 6} (p : Pair6) (h : a < b) : (b, a) ≠ p.1 :=
  fun e => lt_asymm h (by have := p.2; rw [← e] at this; exact this)
private theorem pair6_diag_ne {a : Fin 6} (p : Pair6) : (a, a) ≠ p.1 :=
  fun e => lt_irrefl a (by have := p.2; rw [← e] at this; exact this)

private theorem lin_weylHeisK {R : Type*} [CommRing R] (i : R)
    (L : WeylAlgebra R Pair6 →ₗ[R] R) (r : Pair6) (c : R)
    (hL : ∀ d : Pair6, L (WeylAlgebra.D R d) = if d = r then c else 0) (ρ σ : Fin 6) :
    L (weylHeisK R i ρ σ) =
      c * (if (ρ, σ) = r.1 then -i else if (σ, ρ) = r.1 then i else 0) := by
  have hlt {a b : Fin 6} (hab : a < b) : L (weylHeisK R i a b) =
      c * (if (a, b) = r.1 then -i else if (b, a) = r.1 then i else 0) := by
    rw [weylHeisK_apply_lt R i hab, map_smul, hL, smul_eq_mul]
    simp only [pair6_swap_ne r hab, ↓reduceIte]
    by_cases hp : ⟨(a, b), hab⟩ = r
    · subst hp; simp [mul_comm]
    · simp [hp, show (a, b) ≠ r.1 from fun h1 => hp (Subtype.ext h1)]
  rcases lt_trichotomy ρ σ with h | rfl | h
  · exact hlt h
  · simp [pair6_diag_ne r]
  · rw [(weylHeis_isHeisenbergPair (R := R) i).k_antisymm ρ σ, map_neg, hlt h]
    simp only [pair6_swap_ne r h, ↓reduceIte]; split_ifs <;> ring

private theorem weylEv_weylHeisK {R : Type*} [CommRing R] (i : R) (p : Pair6) (μ ν : Fin 6) :
    weylEv R p (weylHeisK R i μ ν) =
      if (μ, ν) = p.1 then -i else if (ν, μ) = p.1 then i else 0 := by
  simpa using lin_weylHeisK i (weylEv R p) p 1 (fun d => by
    simp only [weylEv, LinearMap.coe_mk, AddHom.coe_mk, WeylAlgebra.toPolynomialEndAlgHom_D,
      MvPolynomial.weylPderiv_apply, MvPolynomial.pderiv_X, Pi.single_apply]
    exact if h : p = d then by subst h; simp else by simp [h, Ne.symm h]) μ ν

private theorem weylCoeff1_weylHeisX_mul_D {R : Type*} [CommRing R] (i : R)
    (q r : Pair6) (μ ν : Fin 6) (d : Pair6) :
    weylCoeff1 R q r (weylHeisX R μ ν * WeylAlgebra.D R d) = if d = r then
      (if (μ, ν) = q.1 then (1 : R) else if (ν, μ) = q.1 then -1 else 0) else 0 := by
  have hlt {a b : Fin 6} (h : a < b) : weylCoeff1 R q r (weylHeisX R a b * WeylAlgebra.D R d) =
      if d = r then (if (a, b) = q.1 then 1 else 0) else 0 := by
    rw [weylHeisX_apply_lt R h]
    simp only [weylCoeff1, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_apply_eq_comp,
      WeylAlgebra.toPolynomialEndAlgHom_D, WeylAlgebra.toPolynomialEndAlgHom_X,
      MvPolynomial.weylPderiv_apply, MvPolynomial.weylMulX_apply, MvPolynomial.pderiv_X,
      Pi.single_apply]
    by_cases hdr : d = r
    · subst hdr; simp only [↓reduceIte, mul_one, MvPolynomial.coeff_X]
      by_cases hp : (⟨(a, b), h⟩ : Pair6) = q
      · subst hp; simp
      · have h1 : (a, b) ≠ q.1 := fun e => hp (Subtype.ext e)
        simp [h1, (Finsupp.single_left_injective one_ne_zero).ne hp]
    · simp [Ne.symm hdr, hdr]
  rcases lt_trichotomy μ ν with h | rfl | h
  · simp only [hlt h, pair6_swap_ne q h, ↓reduceIte]
  · simp [pair6_diag_ne q]
  · rw [(weylHeis_isHeisenbergPair (R := R) i).x_antisymm μ ν, neg_mul, map_neg, hlt h]
    simp only [pair6_swap_ne q h, ↓reduceIte]; split_ifs <;> simp

private theorem weylCoeff1_weylHeisX_mul_weylHeisK {R : Type*} [CommRing R] (i : R)
    (q r : Pair6) (μ ν ρ σ : Fin 6) :
    weylCoeff1 R q r (weylHeisX R μ ν * weylHeisK R i ρ σ) =
      (if (μ, ν) = q.1 then (1 : R) else if (ν, μ) = q.1 then -1 else 0) *
      (if (ρ, σ) = r.1 then -i else if (σ, ρ) = r.1 then i else 0) :=
  lin_weylHeisK i ((weylCoeff1 R q r).comp (LinearMap.mulLeft R (weylHeisX R μ ν))) r _
    (fun d => weylCoeff1_weylHeisX_mul_D i q r μ ν d) ρ σ

private theorem twistF_eta6_eval45 {R : Type*} [CommRing R] [Invertible (2 : R)] (i : R) :
    weylTensorEvX R ⟨(4, 5), by decide⟩ ⟨(0, 4), by decide⟩ ⟨(0, 5), by decide⟩
      ((2 : R) • twistF (eta6 R) i (weylHeisX R) (weylHeisK R i)) = i * ((-i) * (-i)) := by
  have hk := weylHeis_isHeisenbergPair (R := R) i
  rw [twistF_eq_doubleSum (eta6 R) i (weylHeisX R) hk.k_antisymm, smul_smul,
    show (2 : R) * (i * ⅟(2 : R)) = i * (2 * ⅟(2 : R)) by ring, mul_invOf_self, mul_one,
    map_smul, map_sum, smul_eq_mul]
  congr 1
  have hK45 : ∀ α γ : Fin 6,
      weylEv R ⟨(4, 5), by decide⟩ (weylHeisK R i α γ) =
        if α = 4 ∧ γ = 5 then -i else if α = 5 ∧ γ = 4 then i else 0 := fun α γ => by
    rw [weylEv_weylHeisK]; simp only [Prod.mk.injEq]
    by_cases h1 : α = 4 <;> by_cases h2 : γ = 5 <;> by_cases h3 : α = 5 <;>
      by_cases h4 : γ = 4 <;> simp [h1, h2, h3, h4]
  have hlo4 : ∀ β : Fin 6, lowerFirstIndex (eta6 R) (weylHeisK R i) 4 β = weylHeisK R i 4 β :=
    fun β => by
      rw [lowerFirstIndex_apply, Finset.sum_eq_single (4 : Fin 6)]
      · simp
      · intro τ _ hτ; simp [Ne.symm hτ]
      · intro h4; exact absurd (Finset.mem_univ (4 : Fin 6)) h4
  have hlo5 : ∀ β : Fin 6, lowerFirstIndex (eta6 R) (weylHeisK R i) 5 β = weylHeisK R i 5 β :=
    fun β => by
      rw [lowerFirstIndex_apply, Finset.sum_eq_single (5 : Fin 6)]
      · simp
      · intro τ _ hτ; simp [Ne.symm hτ]
      · intro h5; exact absurd (Finset.mem_univ (5 : Fin 6)) h5
  have hc45 : (∑ β : Fin 6, weylCoeff1 R ⟨(0, 4), by decide⟩ ⟨(0, 5), by decide⟩
      (weylHeisX R 4 β * weylHeisK R i 5 β)) = -i := by
    rw [Finset.sum_eq_single (0 : Fin 6)]
    · rw [weylCoeff1_weylHeisX_mul_weylHeisK]; simp
    · intro β _ hβ0; rw [weylCoeff1_weylHeisX_mul_weylHeisK]; simp [Prod.mk.injEq, hβ0]
    · intro h0; exact absurd (Finset.mem_univ (0 : Fin 6)) h0
  have hc54 : (∑ β : Fin 6, weylCoeff1 R ⟨(0, 4), by decide⟩ ⟨(0, 5), by decide⟩
      (weylHeisX R 5 β * weylHeisK R i 4 β)) = 0 := by
    refine Finset.sum_eq_zero fun β _ => ?_
    rw [weylCoeff1_weylHeisX_mul_weylHeisK]; simp [Prod.mk.injEq]
  have hterm (α γ : Fin 6) : weylEv R ⟨(4, 5), by decide⟩ (weylHeisK R i α γ) *
      (∑ β : Fin 6, weylCoeff1 R ⟨(0, 4), by decide⟩ ⟨(0, 5), by decide⟩
        (weylHeisX R α β * lowerFirstIndex (eta6 R) (weylHeisK R i) γ β)) =
      if α = 4 ∧ γ = 5 then (-i) * (-i) else 0 := by
    rw [hK45]; split_ifs with h1 h2
    · rcases h1 with ⟨rfl, rfl⟩; simp_rw [hlo5]; rw [hc45]
    · rcases h2 with ⟨rfl, rfl⟩; simp_rw [hlo4]; rw [hc54, mul_zero]
    · rw [zero_mul]
  simp_rw [map_sum, weylTensorEvX_tmul, ← Finset.mul_sum, hterm]
  rw [Finset.sum_eq_single (4 : Fin 6), Finset.sum_eq_single (5 : Fin 6)]
  · simp
  · intro γ _ hγ; simp [hγ]
  · intro h5; exact absurd (Finset.mem_univ (5 : Fin 6)) h5
  · intro α _ hα; simp [hα]
  · intro h4; exact absurd (Finset.mem_univ (4 : Fin 6)) h4

/-- Joint non-vacuity witness for `twist_bch_dual_eq` on `WeylAlgebra (DualNumber ℂ) Pair6`:
$i_0 = i_D = i$, $g_D = \eta_6$, with `IsHeisenbergPair` satisfied and
$\varepsilon F \ne 0$. -/
theorem twist_bch_dual_witness :
    let _ : Invertible (2 : DualNumber ℂ) := invertibleTwoDual (R := ℂ)
    let iD : DualNumber ℂ := algebraMap ℂ (DualNumber ℂ) Complex.I
    let X_D := weylHeisX (DualNumber ℂ)
    let K_D := weylHeisK (DualNumber ℂ) iD
    let gD := eta6 (DualNumber ℂ)
    let A₀ := twistBaseA iD X_D K_D
    let Fε := twistFParam gD iD (DualNumber.eps : DualNumber ℂ) X_D K_D
    IsHeisenbergPair iD X_D K_D ∧ Fε ≠ 0 ∧
      PowerSeries.mk (fun n => (n.factorial : ℚ)⁻¹ • (-A₀) ^ n) *
          PowerSeries.mk (fun n => (n.factorial : ℚ)⁻¹ • (A₀ + Fε) ^ n) =
        1 + PowerSeries.C Fε * PowerSeries.X := by
  let _ : Invertible (2 : DualNumber ℂ) := invertibleTwoDual (R := ℂ)
  let iD : DualNumber ℂ := algebraMap ℂ (DualNumber ℂ) Complex.I
  let X_D := weylHeisX (DualNumber ℂ)
  let K_D := weylHeisK (DualNumber ℂ) iD
  let gD := eta6 (DualNumber ℂ)
  have hk := weylHeis_isHeisenbergPair (R := DualNumber ℂ) iD
  have hbch := twist_bch_dual_eq hk (eta6_transpose (DualNumber ℂ)) iD
  refine ⟨hk, fun hzero => ?_, hbch⟩
  have hev := congrArg (fun z => (weylTensorEvX (DualNumber ℂ) ⟨(4, 5), by decide⟩
    ⟨(0, 4), by decide⟩ ⟨(0, 5), by decide⟩ ((2 : DualNumber ℂ) • z)).snd) hzero
  rw [twistFParam_apply, smul_comm (2 : DualNumber ℂ) DualNumber.eps, map_smul,
    twistF_eta6_eval45 iD, smul_zero, map_zero, smul_eq_mul, TrivSqZeroExt.snd_zero] at hev
  have halg : iD = TrivSqZeroExt.inl Complex.I := rfl
  simp only [halg, DualNumber.eps, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul,
    TrivSqZeroExt.fst_neg, TrivSqZeroExt.snd_neg, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
    TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr] at hev
  simp [Complex.I_mul_I] at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to lines
515–521 of `arXiv:2404.01792v1`, which omit the overall $\frac{i}{2}$ prefactor in $F$. -/
theorem twistF_missing_halfI_paper_counterexample :
    let g := deformedMetric (1 : ℂ) 1 0 0 0; let x := weylHeisX ℂ
    let k := weylHeisK ℂ Complex.I
    IsHeisenbergPair Complex.I x k ∧ twistF g Complex.I x k ≠
      twistFBlockK 0 0 1 1 1 1 x k + twistFBlockQ 1 1 0 0 0 1 1 1 1 x k +
        twistFBlockY 1 1 0 0 0 1 1 1 1 x k + twistFBlockW 1 1 0 0 0 1 1 1 1 x k := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I; refine ⟨hk, fun heq => ?_⟩
  rw [twistF_fourD hk (α := 1) (αInv := 1) (β := 1) (βInv := 1) (by norm_num) (by norm_num)
    Complex.I] at heq
  have hev := congrArg (weylTensorEvX ℂ ⟨(4, 5), by decide⟩ ⟨(0, 4), by decide⟩
    ⟨(0, 5), by decide⟩) heq
  simp only [twistFBlockK_apply, twistFBlockQ_apply, twistFBlockY_apply, twistFBlockW_apply,
    yangM_def, yangX_def, yangP_def, yangH_def, heisQ_apply, heisY_apply, heisW_apply,
    lower4_apply, aTilde_def, bTilde_def, rhoTilde_def, lorentzSq_def, lorentzDot_def,
    Fin.sum_univ_four, map_add, map_sub, map_smul, weylTensorEvX_tmul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_add, mul_sub, mul_zero, invOf_eq_inv, weylEv_weylHeisK,
    weylCoeff1_weylHeisX_mul_weylHeisK] at hev; simp [Complex.ext_iff] at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to the
spurious $\beta$ multiplying $b_j Q^j$ in line 519 of `arXiv:2404.01792v1` (refuted even with
the $\frac{i}{2}$ prefactor restored). -/
theorem twistF_eq519_paper_counterexample :
    let b : Fin 4 → ℂ := ![1, 0, 0, 0]; let g := deformedMetric (1 : ℂ) 1 0 0 b
    let x := weylHeisX ℂ; let k := weylHeisK ℂ Complex.I; let X4 := yangX (2 : ℂ) x
    let P4 := yangP (1 : ℂ) x; let H4 := yangH (1 : ℂ) 2 x; let Xij := yangM x
    let Kij := yangM k; let Q := heisQ (2 : ℂ)⁻¹ k; let Y := heisY (1 : ℂ) k
    let W := heisW (1 : ℂ) (2 : ℂ)⁻¹ k; let blockY_paper := ∑ i : Fin 4, Y i ⊗ₜ[ℂ] (
      -(1 : ℂ) • (∑ j : Fin 4, Xij i j * ((∑ l : Fin 4, b l • Kij j l) +
          (1 * bTilde (1 : ℂ) b) • Y j + (2 * rhoTilde (1 : ℂ) 1 0 0 b) • Q j)) +
        (1 : ℂ) • (P4 i * ((∑ j : Fin 4, b j • Y j) + (2 * rhoTilde (1 : ℂ) 1 0 0 b) • W)) +
        ∑ j : Fin 4, P4 j * (lower4 (fun l => Kij l j) i - (1 * b i) • Y j -
          (2 * (0 : Fin 4 → ℂ) i) • Q j) +
        (1 : ℂ) • (X4 i * ((2 : ℂ) • (∑ j : Fin 4, b j • Q j) - (1 * bTilde (1 : ℂ) b) • W)) +
        H4 * (lower4 Q i - (1 * b i) • W))
    IsHeisenbergPair Complex.I x k ∧ twistF g Complex.I x k ≠ (Complex.I * ⅟(2 : ℂ)) •
      (twistFBlockK 0 b 1 1 2 (2 : ℂ)⁻¹ x k + twistFBlockQ 1 1 0 0 b 1 1 2 (2 : ℂ)⁻¹ x k +
        blockY_paper + twistFBlockW 1 1 0 0 b 1 1 2 (2 : ℂ)⁻¹ x k) := by
  intro b; have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I; refine ⟨hk, fun heq => ?_⟩
  rw [twistF_fourD hk (α := 1) (αInv := 1) (β := 2) (βInv := (2 : ℂ)⁻¹) (by norm_num)
    (by norm_num) Complex.I] at heq
  have hev := congrArg (weylTensorEvX ℂ ⟨(0, 5), by decide⟩ ⟨(0, 4), by decide⟩
    ⟨(0, 4), by decide⟩) heq
  simp only [twistFBlockK_apply, twistFBlockQ_apply, twistFBlockY_apply, twistFBlockW_apply,
    yangM_def, yangX_def, yangP_def, yangH_def, heisQ_apply, heisY_apply, heisW_apply,
    lower4_apply, aTilde_def, bTilde_def, rhoTilde_def, lorentzSq_def, lorentzDot_def,
    Fin.sum_univ_four, b, map_add, map_sub, map_smul, weylTensorEvX_tmul,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_add, mul_sub, mul_zero, invOf_eq_inv,
    weylEv_weylHeisK, weylCoeff1_weylHeisX_mul_weylHeisK] at hev; norm_num at hev

/-- Genuine-carrier counterexample in `WeylAlgebra ℂ Pair6 ⊗[ℂ] WeylAlgebra ℂ Pair6` to the
wrong sign $-\beta\tilde{\rho} Q^i$ in line 520 of `arXiv:2404.01792v1` (refuted even with the
$\frac{i}{2}$ prefactor restored), using the non-singular metric $A = 5/3, B = 1, r = 3/5$
($\tilde{\rho} = 1$, $\det g = -16/9 \ne 0$). -/
theorem twistF_eq520_paper_counterexample :
    let g := deformedMetric (5 / 3 : ℂ) 1 (3 / 5) 0 0; let x := weylHeisX ℂ
    let k := weylHeisK ℂ Complex.I; let X4 := yangX (1 : ℂ) x; let P4 := yangP (1 : ℂ) x
    let H4 := yangH (1 : ℂ) 1 x; let Q := heisQ (1 : ℂ) k; let Y := heisY (1 : ℂ) k
    let Kij := yangM k; let W := heisW (1 : ℂ) 1 k; let blockW_paper := W ⊗ₜ[ℂ]
      ((1 : ℂ) • (∑ i : Fin 4, X4 i * ((1 * bTilde (1 : ℂ) 0) • Y i -
          (1 * rhoTilde (5 / 3 : ℂ) 1 (3 / 5) 0 0) • Q i +
          ∑ j : Fin 4, (0 : Fin 4 → ℂ) j • Kij i j)) -
        (1 : ℂ) • (∑ i : Fin 4, P4 i * ((1 * aTilde (5 / 3 : ℂ) 0) • Q i +
          (1 * rhoTilde (5 / 3 : ℂ) 1 (3 / 5) 0 0) • Y i +
          ∑ j : Fin 4, (0 : Fin 4 → ℂ) j • Kij i j)) +
        H4 * ((∑ i : Fin 4, (1 * (0 : Fin 4 → ℂ) i) • Q i) +
          (∑ i : Fin 4, (1 * (0 : Fin 4 → ℂ) i) • Y i)))
    g.det ≠ 0 ∧ IsHeisenbergPair Complex.I x k ∧ twistF g Complex.I x k ≠
      (Complex.I * ⅟(2 : ℂ)) • (twistFBlockK 0 0 1 1 1 1 x k +
        twistFBlockQ (5 / 3) 1 (3 / 5) 0 0 1 1 1 1 x k +
        twistFBlockY (5 / 3) 1 (3 / 5) 0 0 1 1 1 1 x k + blockW_paper) := by
  have hk := weylHeis_isHeisenbergPair (R := ℂ) Complex.I
  have hdet : (deformedMetric (5 / 3 : ℂ) 1 (3 / 5) 0 0).det ≠ 0 := by
    rw [det_deformedMetric 0 0 (by norm_num : (3 / 5 : ℂ) ^ 2 + (4 / 5 : ℂ) ^ 2 = 1)]; norm_num
  refine ⟨hdet, hk, fun heq => ?_⟩
  rw [twistF_fourD hk (α := 1) (αInv := 1) (β := 1) (βInv := 1) (by norm_num) (by norm_num)
    Complex.I] at heq
  have hev := congrArg (weylTensorEvX ℂ ⟨(4, 5), by decide⟩ ⟨(0, 4), by decide⟩
    ⟨(0, 4), by decide⟩) heq
  simp only [twistFBlockK_apply, twistFBlockQ_apply, twistFBlockY_apply, twistFBlockW_apply,
    yangM_def, yangX_def, yangP_def, yangH_def, heisQ_apply, heisY_apply, heisW_apply,
    lower4_apply, aTilde_def, bTilde_def, rhoTilde_def, lorentzSq_def, lorentzDot_def,
    Fin.sum_univ_four, map_add, map_sub, map_smul, weylTensorEvX_tmul, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, mul_add, mul_sub, invOf_eq_inv, weylEv_weylHeisK,
    weylCoeff1_weylHeisX_mul_weylHeisK] at hev; norm_num [Complex.ext_iff] at hev
end Counterexamples

end Papers.arxiv_2404_01792
