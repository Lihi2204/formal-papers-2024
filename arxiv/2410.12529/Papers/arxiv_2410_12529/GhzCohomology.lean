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

public import Mathlib.Algebra.Polynomial.BigOperators
public import Papers.arxiv_2410_12529.SchmidtDecomposition

/-!
# Multipartite Qubit GHZ and W States, Entanglement Cohomology Dimensions, and Poincaré Polynomials

This module formalizes Section 1 (Equations (3)–(4)) and Section 3 (Equations (66)–(67)) of
*Hodge Theory for Entanglement Cohomology* (`arXiv:2410.12529v4`) under standard Lean axioms:
Poincaré polynomials of entanglement cohomology, $n$-qubit GHZ and tripartite W states with
local-unitary and local-linear (SLOCC) inequivalence, and closed-form GHZ cohomology dimensions and
polynomials $P_0$–$P_4$.

## Main declarations

- `Papers.arxiv-2410.12529.poincarePolynomial`, `Papers.arxiv-2410.12529.coeff_poincarePolynomial`
- `Papers.arxiv-2410.12529.QubitSubsys`, `Papers.arxiv-2410.12529.ketAllZero`,
  `Papers.arxiv-2410.12529.ketAllOne`, `Papers.arxiv-2410.12529.ghzState`,
  `Papers.arxiv-2410.12529.reducedSupportProj_ghzState`,
  `Papers.arxiv-2410.12529.schmidtRank_ghzState`
- `Papers.arxiv-2410.12529.tripartiteGHZState`, `Papers.arxiv-2410.12529.tripartiteWState`,
  `Papers.arxiv-2410.12529.applyLocalOps`, `Papers.arxiv-2410.12529.applySeparableChannel`,
  `Papers.arxiv-2410.12529.applySeparableChannel_pureDensityMatrix`,
  `Papers.arxiv-2410.12529.not_exists_localUnitary_tripartiteGHZ_eq_W`,
  `Papers.arxiv-2410.12529.not_exists_applyLocalOps_tripartiteGHZ_eq_W`,
  `Papers.arxiv-2410.12529.applySeparableChannel_tripartiteGHZ_ne_W`,
  `Papers.arxiv-2410.12529.not_exists_separableChannel_tripartiteGHZ_eq_W`
- `Papers.arxiv-2410.12529.ghzFormEquiv`,
  `Papers.arxiv-2410.12529.finrank_entanglementCohomology_ghzState_two`,
  `Papers.arxiv-2410.12529.finrank_entanglementCohomology_ghzState`,
  `Papers.arxiv-2410.12529.poincarePolynomial_ghzState_two` through
  `poincarePolynomial_ghzState_six`

## Source correspondence

Corresponds to `pra_v2.tex`: Section 1, Equations (3)–(4)
(`\label{GHZ}`, lines 263–276) and Section 3, Equations (66)–(67)
(`\label{poincare_defn}`, lines 924–949).

## Formalization Notes

None.
-/

public section
noncomputable section
open Matrix
open scoped ComplexOrder Kronecker MatrixOrder
namespace Papers.arxiv_2410_12529

/-! ### 1. Poincaré Polynomial of Entanglement Cohomology -/
section PoincarePolynomial
variable {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
/-- The Poincaré polynomial $P_{n-2}(x) = \sum_{k=1}^{n-1} \dim_{\mathbb{C}}(H^k(\rho))\, x^{k-1}$
collecting the interior entanglement cohomology dimensions of an $n$-partite operator $\rho$. -/
def poincarePolynomial (ρ : FullOp α) : Polynomial ℕ := ∑ k ∈ Finset.Icc 1 (n - 1),
  Polynomial.monomial (k - 1) (Module.finrank ℂ (EntanglementCohomology ρ k))
theorem poincarePolynomial_def (ρ : FullOp α) : poincarePolynomial ρ = ∑ k ∈ Finset.Icc 1 (n - 1),
    Polynomial.monomial (k - 1) (Module.finrank ℂ (EntanglementCohomology ρ k)) := by rfl
/-- Expansion of `poincarePolynomial ρ` in powers of `Polynomial.X`. -/
theorem poincarePolynomial_eq_sum_X_pow (ρ : FullOp α) : poincarePolynomial ρ = ∑ k ∈ Finset.Icc 1
    (n - 1), (Module.finrank ℂ (EntanglementCohomology ρ k) : Polynomial ℕ) * Polynomial.X ^ (k -
    1) := by
  rw [poincarePolynomial_def]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.C_eq_natCast, Polynomial.C_mul_X_pow_eq_monomial, Nat.cast_id]
/-- The $j$-th coefficient of `poincarePolynomial ρ` equals $\dim_{\mathbb{C}}(H^{j+1}(\rho))$ for
$2 \le n$ and $j \le n - 2$, and $0$ otherwise. -/
@[simp] theorem coeff_poincarePolynomial (ρ : FullOp α) (j : ℕ) : (poincarePolynomial ρ).coeff j =
    if 2 ≤ n ∧ j ≤ n - 2 then Module.finrank ℂ (EntanglementCohomology ρ (j + 1)) else 0 := by
  rw [poincarePolynomial_def, Polynomial.finsetSum_coeff]; simp_rw [Polynomial.coeff_monomial]
  split_ifs with hj
  · have hmem : j + 1 ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [Finset.sum_eq_single_of_mem (j + 1) hmem fun k hk hne ↦ by
      have := (Finset.mem_Icc.mp hk).1; simp [show k - 1 ≠ j by omega]]; simp
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩; simp [show k - 1 ≠ j by omega]
/-- For $1 \le k \le n - 1$, the degree-$(k-1)$ coefficient of `poincarePolynomial ρ` equals
$\dim_{\mathbb{C}}(H^k(\rho))$. -/
theorem coeff_poincarePolynomial_sub_one (ρ : FullOp α) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (poincarePolynomial ρ).coeff (k - 1) = Module.finrank ℂ (EntanglementCohomology ρ k) := by
  rw [coeff_poincarePolynomial, ite_eq_left ⟨by omega, by omega⟩, Nat.sub_add_cancel hk1]
end PoincarePolynomial

/-! ### 2. $n$-Qubit States, Tripartite GHZ and W States, and Local-Unitary Inequivalence -/
section QubitStatesAndInequivalence
/-- Homogeneous $n$-qubit subsystem type family `Fin n → Type` assigning `Fin 2` to each site. -/
abbrev QubitSubsys (n : ℕ) : Fin n → Type := fun _ ↦ Fin 2
/-- The $n$-qubit computational basis state $\ket{v} = \bigotimes_{i=1}^n \ket{v_i}$. -/
def computationalKet {n : ℕ} (v : FullIdx (QubitSubsys n)) : FullState (QubitSubsys n) :=
  productState (fun i b ↦ if b = v i then 1 else 0)
theorem computationalKet_def {n : ℕ} (v : FullIdx (QubitSubsys n)) :
    computationalKet v = productState (fun i b ↦ if b = v i then 1 else 0) := by rfl
@[simp, grind =] theorem computationalKet_apply {n : ℕ} (v x : FullIdx (QubitSubsys n)) :
    computationalKet v x = if x = v then 1 else 0 := by
  rw [computationalKet_def, productState_apply]; split_ifs with hxv
  · subst hxv; exact Finset.prod_eq_one fun _ _ ↦ by simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hxv
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
private theorem dotProduct_star_computationalKet {n : ℕ} (u v : FullIdx (QubitSubsys n)) :
    star (computationalKet u) ⬝ᵥ computationalKet v = if u = v then 1 else 0 := by
  simp only [dotProduct, Pi.star_apply, computationalKet_apply]
  rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _) fun x _ hxu ↦ by simp [hxu]]
  by_cases huv : u = v <;> simp [huv]
/-- The all-zero $n$-qubit computational basis state $\ket{0 \ldots 0}$. -/
def ketAllZero (n : ℕ) : FullState (QubitSubsys n) := productState fun _ b ↦ if b = 0 then 1 else 0
theorem ketAllZero_def (n : ℕ) : ketAllZero n = productState fun _ b ↦ if b = 0 then 1 else 0 := by
  rfl
@[simp, grind =] theorem ketAllZero_apply (n : ℕ) (x : FullIdx (QubitSubsys n)) : ketAllZero n x =
  if x = (fun _ ↦ 0) then 1 else 0 := computationalKet_apply (fun _ ↦ 0) x
/-- The all-one $n$-qubit computational basis state $\ket{1 \ldots 1}$. -/
def ketAllOne (n : ℕ) : FullState (QubitSubsys n) := productState fun _ b ↦ if b = 1 then 1 else 0
theorem ketAllOne_def (n : ℕ) : ketAllOne n = productState fun _ b ↦ if b = 1 then 1 else 0 := by
  rfl
@[simp, grind =] theorem ketAllOne_apply (n : ℕ) (x : FullIdx (QubitSubsys n)) : ketAllOne n x =
  if x = (fun _ ↦ 1) then 1 else 0 := computationalKet_apply (fun _ ↦ 1) x
/-- Generalized $n$-qubit GHZ state $\frac{1}{\sqrt{2}}(\ket{0}^{\otimes n}+\ket{1}^{\otimes n})$.
-/
def ghzState (n : ℕ) : FullState (QubitSubsys n) := ((Real.sqrt 2 : ℂ))⁻¹ • (ketAllZero n +
  ketAllOne n)
theorem ghzState_def (n : ℕ) : ghzState n = ((Real.sqrt 2 : ℂ))⁻¹ • (ketAllZero n + ketAllOne n) :=
  by rfl
@[simp, grind =] theorem ghzState_apply (n : ℕ) (x : FullIdx (QubitSubsys n)) :
    ghzState n x = ((Real.sqrt 2 : ℂ))⁻¹ * (ketAllZero n x + ketAllOne n x) := by rfl
private def subsysKet {n : ℕ} (I : Finset (Fin n)) (x₀ : SubsysIdx (QubitSubsys n) I) :
  SubsysState (QubitSubsys n) I := fun x ↦ if x = x₀ then 1 else 0
@[simp] private theorem subsysKet_apply {n : ℕ} (I : Finset (Fin n)) (x₀ x : SubsysIdx
  (QubitSubsys n) I) : subsysKet I x₀ x = if x = x₀ then 1 else 0 := rfl
/-- The all-zero subsystem ket $\ket{0_I}$ on subsystem $I$. -/
def ketZeroSubsys {n : ℕ} (I : Finset (Fin n)) : SubsysState (QubitSubsys n) I := fun x ↦ if x =
  (fun _ ↦ 0) then 1 else 0
theorem ketZeroSubsys_def {n : ℕ} (I : Finset (Fin n)) :
    ketZeroSubsys I = fun x ↦ if x = (fun _ ↦ 0) then 1 else 0 := by rfl
@[simp, grind =] theorem ketZeroSubsys_apply {n : ℕ} (I : Finset (Fin n)) (x : SubsysIdx
    (QubitSubsys n) I) : ketZeroSubsys I x = if x = (fun _ ↦ 0) then 1 else 0 := by rfl
/-- The all-one subsystem ket $\ket{1_I}$ on subsystem $I$. -/
def ketOneSubsys {n : ℕ} (I : Finset (Fin n)) : SubsysState (QubitSubsys n) I := fun x ↦ if x =
  (fun _ ↦ 1) then 1 else 0
theorem ketOneSubsys_def {n : ℕ} (I : Finset (Fin n)) :
    ketOneSubsys I = fun x ↦ if x = (fun _ ↦ 1) then 1 else 0 := by rfl
@[simp, grind =] theorem ketOneSubsys_apply {n : ℕ} (I : Finset (Fin n)) (x : SubsysIdx
    (QubitSubsys n) I) : ketOneSubsys I x = if x = (fun _ ↦ 1) then 1 else 0 := by rfl
private theorem ketZeroSubsys_eq {n : ℕ} (I) : ketZeroSubsys (n := n) I = subsysKet I fun _ ↦ 0 :=
  rfl
private theorem ketOneSubsys_eq {n : ℕ} (I) : ketOneSubsys (n := n) I = subsysKet I fun _ ↦ 1 := rfl
private theorem dotProduct_star_subsysKet {n : ℕ} (I : Finset (Fin n)) (x₀ y₀ : SubsysIdx
    (QubitSubsys n) I) : star (subsysKet I x₀) ⬝ᵥ subsysKet I y₀ = if x₀ = y₀ then 1 else 0 := by
  simp only [dotProduct, Pi.star_apply, subsysKet_apply]
  rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _) fun x _ hxx₀ ↦ by simp [hxx₀]]
  by_cases hxy : x₀ = y₀ <;> simp [hxy]
private theorem isNormalizedState_subsysKet {n : ℕ} (I : Finset (Fin n)) (x₀ : SubsysIdx
    (QubitSubsys n) I) : IsNormalizedState (subsysKet I x₀) := by
  simp [isNormalizedState_iff_dotProduct, dotProduct_star_subsysKet]
@[simp] private theorem pureDensityMatrix_subsysKet_mul {n : ℕ} (I : Finset (Fin n)) (x₀ y₀ :
    SubsysIdx (QubitSubsys n) I) : pureDensityMatrix (subsysKet I x₀) * pureDensityMatrix
    (subsysKet I y₀) = if x₀ = y₀ then pureDensityMatrix (subsysKet I x₀) else 0 := by
  rw [pureDensityMatrix_mul_pureDensityMatrix]; have hsum : (∑ z : SubsysIdx (QubitSubsys n) I,
    star (subsysKet I x₀ z) * subsysKet I y₀ z) = if x₀ = y₀ then 1 else 0 :=
    dotProduct_star_subsysKet I x₀ y₀
  rw [hsum]; split_ifs with hxy; · subst hxy; rw [one_smul]; rfl
  · rw [zero_smul]
private theorem stateCutMatrix_computationalKet_apply {n : ℕ} (v : FullIdx (QubitSubsys n)) (I :
    Finset (Fin n)) (x : SubsysIdx (QubitSubsys n) I) (z : SubsysIdx (QubitSubsys n) Iᶜ) :
    stateCutMatrix (computationalKet v) I x z = subsysKet I (subsysSplit I v).1 x * subsysKet Iᶜ
    (subsysSplit I v).2 z := by
  rw [stateCutMatrix_apply, computationalKet_apply, subsysKet_apply, subsysKet_apply, if_congr
    ((subsysSplit I).symm_apply_eq.trans Prod.ext_iff) rfl rfl]
  by_cases hx : x = (subsysSplit I v).1 <;> by_cases hz : z = (subsysSplit I v).2 <;> simp [hx, hz]
private theorem inv_sqrt_mul_star_inv_sqrt {k : ℝ} (hk : 0 ≤ k) : ((Real.sqrt k : ℂ))⁻¹ * star
    (((Real.sqrt k : ℂ))⁻¹) = ((k : ℂ))⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv]
  congr 1; exact_mod_cast Real.mul_self_sqrt hk
private theorem isNormalizedState_inv_sqrt_sum_computationalKet {n : ℕ} (s : Finset (FullIdx
    (QubitSubsys n))) (hs : 1 ≤ s.card) : IsNormalizedState (((Real.sqrt s.card : ℂ))⁻¹ • ∑ v ∈ s,
    computationalKet v) := by
  have hdot : star (∑ v ∈ s, computationalKet v) ⬝ᵥ (∑ v ∈ s, computationalKet v) = s.card := by
    rw [star_sum, sum_dotProduct, Finset.sum_congr rfl fun u hu ↦ show star (computationalKet u) ⬝ᵥ
      (∑ v ∈ s, computationalKet v) = 1 by rw [dotProduct_sum, Finset.sum_eq_single_of_mem u hu
      fun v _ hvu ↦ by simp [dotProduct_star_computationalKet, hvu.symm]]; simp
      [dotProduct_star_computationalKet], Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [isNormalizedState_iff_dotProduct, star_smul, dotProduct_smul, smul_dotProduct, hdot,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, inv_sqrt_mul_star_inv_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
private theorem reducedDensity_smul_sum_computationalKet {n : ℕ} (c : ℂ) (s : Finset (FullIdx
    (QubitSubsys n))) (I : Finset (Fin n)) (hinj : ∀ u ∈ s, ∀ v ∈ s, (subsysSplit I u).2 =
    (subsysSplit I v).2 → u = v) : reducedDensity (pureDensityMatrix (c • ∑ v ∈ s,
    computationalKet v)) I = (c * star c) • ∑ v ∈ s, pureDensityMatrix (subsysKet I (subsysSplit I
    v).1) := by
  let a (u : FullIdx (QubitSubsys n)) := (subsysSplit I u).1; let b (u : FullIdx (QubitSubsys n))
    := (subsysSplit I u).2; rw [reducedDensity_pureDensityMatrix_eq_mul_conjTranspose]; ext x y
  have hM (u : SubsysIdx (QubitSubsys n) I) (z : SubsysIdx (QubitSubsys n) Iᶜ) : stateCutMatrix (c
      • ∑ v ∈ s, computationalKet v) I u z = c * ∑ v ∈ s, subsysKet I (a v) u * subsysKet Iᶜ (b v)
      z := by
    rw [stateCutMatrix_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]; exact congrArg (c * ·)
      (Finset.sum_congr rfl fun v _ ↦ by
        rw [← stateCutMatrix_apply (computationalKet v) I u z,
          stateCutMatrix_computationalKet_apply])
  simp only [Matrix.mul_apply, conjTranspose_apply, hM, star_mul, star_sum, Matrix.smul_apply,
    Matrix.sum_apply, pureDensityMatrix_apply, smul_eq_mul]
  have hterm (z : SubsysIdx (QubitSubsys n) Iᶜ) : (c * ∑ u ∈ s, subsysKet I (a u) x * subsysKet Iᶜ
      (b u) z) * ((∑ v ∈ s, star (subsysKet Iᶜ (b v) z) * star (subsysKet I (a v) y)) * star c) =
      (c * star c) * ∑ u ∈ s, ∑ v ∈ s, (subsysKet I (a u) x * star (subsysKet I (a v) y)) * (star
      (subsysKet Iᶜ (b v) z) * subsysKet Iᶜ (b u) z) := by
    rw [show ∀ p q : ℂ, (c * p) * (q * star c) = (c * star c) * (p * q) by intros; ring,
      Finset.sum_mul]
    exact congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [Finset.sum_congr rfl fun z _ ↦ hterm z, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hdot (v) : (∑ z, star (subsysKet Iᶜ (b v) z) * subsysKet Iᶜ (b u) z) =
      if b v = b u then 1 else 0 := dotProduct_star_subsysKet Iᶜ (b v) (b u)
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem u hu fun v hv hvu ↦ by
    rw [← Finset.mul_sum, hdot v, ite_eq_right (fun h ↦ hvu (hinj v hv u hu h)), mul_zero],
    ← Finset.mul_sum, hdot u, ite_eq_left rfl, mul_one]
private theorem const_subsysIdx_eq_iff {n : ℕ} {I : Finset (Fin n)} (hI : 1 ≤ I.card) (a b : Fin
    2) : (fun _ : I ↦ a) = (fun _ : I ↦ b) ↔ a = b := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  exact ⟨fun h ↦ congrFun h ⟨i₀, hi₀⟩, fun h ↦ by subst h; rfl⟩
/-- For $1 \le n$, the generalized $n$-qubit GHZ state `ghzState n` is normalized. -/
theorem isNormalizedState_ghzState {n : ℕ} (hn : 1 ≤ n) : IsNormalizedState (ghzState n) := by
  have hne : (fun _ : Fin n ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦
    Fin.zero_ne_one (congrFun h ⟨0, by omega⟩)
  let s : Finset (FullIdx (QubitSubsys n)) := {fun _ ↦ 0, fun _ ↦ 1}
  have heq : ghzState n = ((Real.sqrt s.card : ℂ))⁻¹ • ∑ v ∈ s, computationalKet v := by
    rw [Finset.card_pair hne, Nat.cast_ofNat, Finset.sum_pair hne]; rfl
  rw [heq]; exact isNormalizedState_inv_sqrt_sum_computationalKet s
    (by simp [s, Finset.card_pair hne])
/-- For any non-trivial subsystem $I$ ($1 \le |I| \le n - 1$), the reduced density matrix of
`ghzState n` on $I$ equals $\frac{1}{2}(\ket{0_I}\bra{0_I} + \ket{1_I}\bra{1_I})$. -/
theorem reducedDensity_ghzState {n : ℕ} {I : Finset (Fin n)} (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n
    - 1) : reducedDensity (pureDensityMatrix (ghzState n)) I = (2⁻¹ : ℂ) • (pureDensityMatrix
    (ketZeroSubsys I) + pureDensityMatrix (ketOneSubsys I)) := by
  have hIc_card : 1 ≤ Iᶜ.card := by rw [Finset.card_compl, Fintype.card_fin]; omega
  have hneIc := (const_subsysIdx_eq_iff hIc_card 0 1).not.mpr Fin.zero_ne_one
  have hne : (fun _ : Fin n ↦ (0 : Fin 2)) ≠ (fun _ ↦ 1) := fun h ↦
    Fin.zero_ne_one (congrFun h ⟨0, by omega⟩)
  let s : Finset (FullIdx (QubitSubsys n)) := {fun _ ↦ 0, fun _ ↦ 1}
  have heq : ghzState n = ((Real.sqrt 2 : ℂ))⁻¹ • ∑ v ∈ s, computationalKet v := by
    rw [Finset.sum_pair hne]; rfl
  have hinj : ∀ u ∈ s, ∀ v ∈ s, (subsysSplit I u).2 = (subsysSplit I v).2 → u = v := by
    rintro u hu v hv h; simp only [s, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      [rfl; exact (hneIc h).elim; exact (hneIc h.symm).elim; rfl]
  rw [heq, reducedDensity_smul_sum_computationalKet _ s I hinj, inv_sqrt_mul_star_inv_sqrt
    (by norm_num), Finset.sum_pair hne]; norm_num; rfl
/-- For any non-trivial subsystem $I$ ($1 \le |I| \le n - 1$), the reduced support projection of
`ghzState n` on $I$ equals $\ket{0_I}\bra{0_I} + \ket{1_I}\bra{1_I}$. -/
theorem reducedSupportProj_ghzState {n : ℕ} {I : Finset (Fin n)} (hI1 : 1 ≤ I.card) (hIn : I.card
    ≤ n - 1) : reducedSupportProj (pureDensityMatrix (ghzState n)) I = pureDensityMatrix
    (ketZeroSubsys I) + pureDensityMatrix (ketOneSubsys I) := by
  let P := pureDensityMatrix (ketZeroSubsys I) + pureDensityMatrix (ketOneSubsys I)
  have hne : ((fun _ ↦ 0 : SubsysIdx (QubitSubsys n) I) ≠ fun _ ↦ 1) :=
    (const_subsysIdx_eq_iff hI1 0 1).not.mpr Fin.zero_ne_one
  have hIdem : P * P = P := by
    simp [P, ketZeroSubsys_eq, ketOneSubsys_eq, Matrix.mul_add, Matrix.add_mul, hne, hne.symm]
  have hPH : Pᴴ = P := by dsimp only [P]; rw [conjTranspose_add, pureDensityMatrix_conjTranspose,
    pureDensityMatrix_conjTranspose]
  have hPSD := pureReducedPosSemidef (ghzState n) I; have hρI := reducedDensity_ghzState hI1 hIn;
    have h1 : (1 - P) * reducedDensity (pureDensityMatrix (ghzState n)) I = 0 :=
    (by rw [hρI, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, hIdem, sub_self, smul_zero])
  have h2 : P * reducedSupportProj (pureDensityMatrix (ghzState n)) I = reducedSupportProj
      (pureDensityMatrix (ghzState n)) I := by
    have h := (mul_supportProj_eq_zero_iff hPSD (1 - P)).mpr h1; rwa [Matrix.sub_mul,
      Matrix.one_mul, sub_eq_zero, eq_comm] at h
  have h3 : reducedSupportProj (pureDensityMatrix (ghzState n)) I * P = reducedSupportProj
      (pureDensityMatrix (ghzState n)) I := by
    simpa only [conjTranspose_mul, hPH, reducedSupportProj_conjTranspose] using congrArg
      conjTranspose h2
  rw [← h3, reducedSupportProj_def, (supportProj_mul_eq_self_iff hPSD P).mpr]
  exact ⟨(2 : ℂ) • P, by rw [hρI, Matrix.smul_mul, Matrix.mul_smul, hIdem, smul_smul]; norm_num⟩
/-- Across every non-trivial cut $(I, I^c)$ ($1 \le |I| \le n - 1$), `ghzState n` has Schmidt rank
$2$. -/
theorem schmidtRank_ghzState {n : ℕ} {I : Finset (Fin n)} (hI1 : 1 ≤ I.card) (hIn : I.card ≤ n -
    1) : schmidtRank (ghzState n) I = 2 := by
  have htr : (reducedSupportProj (pureDensityMatrix (ghzState n)) I).trace = (schmidtRank
    (ghzState n) I : ℂ) := trace_supportProj (pureReducedPosSemidef (ghzState n) I)
  rw [reducedSupportProj_ghzState hI1 hIn, trace_add, ketZeroSubsys_eq, ketOneSubsys_eq,
    (isNormalizedState_subsysKet I _).trace_pureDensityMatrix,
    (isNormalizedState_subsysKet I _).trace_pureDensityMatrix,
    (by norm_num : ((1 : ℂ) + 1) = ((2 : ℕ) : ℂ))] at htr
  exact Nat.cast_injective htr.symm
/-- For $2 \le n$, the generalized $n$-qubit GHZ state `ghzState n` is entangled. -/
theorem isEntangledState_ghzState {n : ℕ} (hn : 2 ≤ n) : IsEntangledState (ghzState n) := by
  rw [isEntangledState_iff]; intro hprod; let I₀ : Finset (Fin n) := {⟨0, by omega⟩}
  have h1 := (isNormalizedState_ghzState (by omega)).schmidtRank_eq_one_of_isProductState hprod
    I₀; have h2 := schmidtRank_ghzState (I := I₀) (by simp [I₀]) (by simp [I₀]; omega)
  omega
/-- Tripartite qubit GHZ state $\ket{\mathrm{GHZ}} = \frac{1}{\sqrt{2}}(\ket{000}+\ket{111})$. -/
def tripartiteGHZState : FullState (QubitSubsys 3) := ghzState 3
theorem tripartiteGHZState_def : tripartiteGHZState = ghzState 3 := by rfl
@[simp, grind =] theorem tripartiteGHZState_apply (x : FullIdx (QubitSubsys 3)) :
    tripartiteGHZState x = ghzState 3 x := by rfl
/-- The tripartite qubit W state $\ket{W} = \frac{1}{\sqrt{3}}(\ket{001}+\ket{010}+\ket{100})$. -/
def tripartiteWState : FullState (QubitSubsys 3) := ((Real.sqrt 3 : ℂ))⁻¹ • fun x ↦ if
  (Finset.univ.filter (fun i : Fin 3 ↦ x i = 1)).card = 1 then 1 else 0
theorem tripartiteWState_def : tripartiteWState = ((Real.sqrt 3 : ℂ))⁻¹ •
    fun x ↦ if (Finset.univ.filter (fun i : Fin 3 ↦ x i = 1)).card = 1 then 1 else 0 := by rfl
@[simp, grind =] theorem tripartiteWState_apply (x : FullIdx (QubitSubsys 3)) :
    tripartiteWState x = ((Real.sqrt 3 : ℂ))⁻¹ *
      if (Finset.univ.filter (fun i : Fin 3 ↦ x i = 1)).card = 1 then 1 else 0 := by rfl
/-- Explicit expansion of `tripartiteWState` as
$\frac{1}{\sqrt{3}}(\ket{001}+\ket{010}+\ket{100})$. -/
theorem tripartiteWState_eq_sum_computationalKet : tripartiteWState = ((Real.sqrt 3 : ℂ))⁻¹ •
    (computationalKet ![0, 0, 1] + computationalKet ![0, 1, 0] + computationalKet ![1, 0, 0]) :=
    by
  have hnat : ∀ x : FullIdx (QubitSubsys 3), (if (Finset.univ.filter (fun i : Fin 3 ↦ x i =
    1)).card = 1 then (1 : ℕ) else 0) = (if x = ![0, 0, 1] then 1 else 0) + (if x = ![0, 1, 0]
    then 1 else 0) + (if x = ![1, 0, 0] then 1 else 0) := (by decide); ext x; simp only
    [tripartiteWState_apply, Pi.smul_apply, Pi.add_apply, computationalKet_apply, smul_eq_mul];
    exact congrArg (((Real.sqrt 3 : ℂ))⁻¹ * ·) (by exact_mod_cast hnat x)
/-- `tripartiteGHZState` is a normalized tripartite pure state. -/
theorem isNormalizedState_tripartiteGHZState : IsNormalizedState tripartiteGHZState := by
  rw [tripartiteGHZState_def]
  exact isNormalizedState_ghzState (by decide)
/-- `tripartiteGHZState` is an entangled tripartite pure state. -/
theorem isEntangledState_tripartiteGHZState : IsEntangledState tripartiteGHZState := by
  rw [tripartiteGHZState_def]
  exact isEntangledState_ghzState (by decide)
private def tripartiteWSupp : Finset (FullIdx (QubitSubsys 3)) := {![0, 0, 1], ![0, 1, 0], ![1, 0,
  0]}
private theorem tripartiteWState_eq_sum_supp : tripartiteWState = ((Real.sqrt 3 : ℂ))⁻¹ • ∑ v ∈
    tripartiteWSupp, computationalKet v := by
  rw [tripartiteWState_eq_sum_computationalKet]; dsimp only [tripartiteWSupp]; rw
    [Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
/-- `tripartiteWState` is a normalized tripartite pure state. -/
theorem isNormalizedState_tripartiteWState : IsNormalizedState tripartiteWState := by
  have hcard : tripartiteWSupp.card = 3 := (by decide); have heq : tripartiteWState = ((Real.sqrt
    tripartiteWSupp.card : ℂ))⁻¹ • ∑ v ∈ tripartiteWSupp, computationalKet v :=
    (by rw [hcard, Nat.cast_ofNat, ← tripartiteWState_eq_sum_supp]); rw [heq]; exact
    isNormalizedState_inv_sqrt_sum_computationalKet tripartiteWSupp (by omega)
private theorem reducedDensity_tripartiteWState_zero : reducedDensity (pureDensityMatrix
    tripartiteWState) {0} = (2 / 3 : ℂ) • pureDensityMatrix (ketZeroSubsys {0}) + (1 / 3 : ℂ) •
    pureDensityMatrix (ketOneSubsys {0}) := by
  let I₀ : Finset (Fin 3) := {0}; have hinj : ∀ u ∈ tripartiteWSupp, ∀ v ∈ tripartiteWSupp,
    (subsysSplit I₀ u).2 = (subsysSplit I₀ v).2 → u = v := (by decide); have hx1 : (subsysSplit I₀
    (![0, 0, 1] : FullIdx (QubitSubsys 3))).1 = fun _ ↦ 0 := (by decide); have hx2 : (subsysSplit
    I₀ (![0, 1, 0] : FullIdx (QubitSubsys 3))).1 = fun _ ↦ 0 := (by decide); have hx3 :
    (subsysSplit I₀ (![1, 0, 0] : FullIdx (QubitSubsys 3))).1 = fun _ ↦ 1 := (by decide)
  rw [tripartiteWState_eq_sum_supp, reducedDensity_smul_sum_computationalKet _ _ I₀ hinj,
    inv_sqrt_mul_star_inv_sqrt (by norm_num)]; dsimp only [tripartiteWSupp]; rw [Finset.sum_insert
    (by decide), Finset.sum_pair (by decide), hx1, hx2, hx3, ← ketZeroSubsys_eq, ←
    ketOneSubsys_eq, smul_add, smul_add, ← add_assoc, ← add_smul]; norm_num; rfl
private theorem trace_reducedDensity_tripartiteWState_zero_sq : (reducedDensity (pureDensityMatrix
    tripartiteWState) {0} * reducedDensity (pureDensityMatrix tripartiteWState) {0}).trace = 5 / 9
    := by
  have hne : ((fun _ ↦ 0 : SubsysIdx (QubitSubsys 3) {0}) ≠ fun _ ↦ 1) := (by decide); have htr
    (v) := (isNormalizedState_subsysKet ({0} : Finset (Fin 3)) v).trace_pureDensityMatrix; rw
    [reducedDensity_tripartiteWState_zero, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; simp
    only [ketZeroSubsys_eq, ketOneSubsys_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    pureDensityMatrix_subsysKet_mul, hne, hne.symm, ↓reduceIte, smul_zero, add_zero, zero_add,
    trace_add, trace_smul, htr, smul_eq_mul]; norm_num
private theorem trace_reducedDensity_tripartiteGHZState_zero_sq : (reducedDensity
    (pureDensityMatrix tripartiteGHZState) {0} * reducedDensity (pureDensityMatrix
    tripartiteGHZState) {0}).trace = 1 / 2 := by
  rw [tripartiteGHZState_def]
  have hρ := reducedDensity_ghzState (n := 3) (I := {0}) (by simp) (by simp)
  have hs := reducedSupportProj_ghzState (n := 3) (I := {0}) (by simp) (by simp)
  have htr : (reducedSupportProj (pureDensityMatrix (ghzState 3)) {0}).trace =
      (schmidtRank (ghzState 3) {0} : ℂ) :=
    trace_supportProj (pureReducedPosSemidef (ghzState 3) {0})
  rw [← hs] at hρ
  rw [hρ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, reducedSupportProj_mul_self, trace_smul,
    htr, schmidtRank_ghzState (n := 3) (I := {0}) (by simp) (by simp)]
  norm_num
/-- `tripartiteWState` is an entangled tripartite pure state. -/
theorem isEntangledState_tripartiteWState : IsEntangledState tripartiteWState := by
  rw [isEntangledState_iff]; intro hprod; obtain ⟨a₀, ha₀⟩ := Fintype.card_eq_one_iff.mp
    (isNormalizedState_tripartiteWState.schmidtRank_eq_one_of_isProductState hprod {0})
  have hcoeff : schmidtCoeff tripartiteWState {0} a₀ ^ 2 = 1 := by
    have hsum := isNormalizedState_tripartiteWState.sum_schmidtCoeff_sq {0}; rwa
      [Finset.sum_eq_single a₀ (fun b _ hb ↦ (hb (ha₀ b)).elim) (fun hnot ↦ (hnot (Finset.mem_univ
      a₀)).elim)] at hsum
  have hρ : reducedDensity (pureDensityMatrix tripartiteWState) {0} = pureDensityMatrix
      (schmidtLeftVec tripartiteWState {0} a₀) := by
    rw [reducedDensity_eq_sum_schmidtLeftVec, Finset.sum_eq_single a₀ (fun b _ hb ↦ (hb (ha₀
      b)).elim) (fun hnot ↦ (hnot (Finset.mem_univ a₀)).elim), hcoeff]; simp
  have htr1 : (reducedDensity (pureDensityMatrix tripartiteWState) {0} * reducedDensity
    (pureDensityMatrix tripartiteWState) {0}).trace = 1 := (by rw [hρ,
    (isNormalizedState_schmidtLeftVec tripartiteWState {0} a₀).trace_pureDensityMatrix_sq]); rw
    [trace_reducedDensity_tripartiteWState_zero_sq] at htr1; norm_num at htr1
/-- Tensor-product action $\big(\bigotimes_{i=1}^n L_i\big)\ket{\psi}$ of single-subsystem linear
operators `L : ∀ i, Matrix (α i) (α i) ℂ` on a multipartite state `ψ : FullState α`. -/
def applyLocalOps {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] (L : ∀ i, Matrix (α i) (α i) ℂ)
  (ψ : FullState α) : FullState α := fun x ↦ ∑ y : FullIdx α, (∏ i : Fin n, L i (x i) (y i)) * ψ y
theorem applyLocalOps_def {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (L : ∀ i, Matrix (α i) (α i) ℂ) (ψ : FullState α) :
    applyLocalOps L ψ = fun x ↦ ∑ y : FullIdx α, (∏ i : Fin n, L i (x i) (y i)) * ψ y := by rfl
@[simp, grind =] theorem applyLocalOps_apply {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (L : ∀ i, Matrix (α i) (α i) ℂ) (ψ : FullState α) (x : FullIdx α) :
    applyLocalOps L ψ x = ∑ y : FullIdx α, (∏ i : Fin n, L i (x i) (y i)) * ψ y := by rfl
private theorem stateCutMatrix_applyLocalOps {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)] (L :
    ∀ i, Matrix (α i) (α i) ℂ) (ψ : FullState α) (I : Finset (Fin n)) : stateCutMatrix
    (applyLocalOps L ψ) I = Matrix.piIsometry (fun i : I ↦ L i.1) * stateCutMatrix ψ I *
    (Matrix.piIsometry (fun i : (Iᶜ : Finset (Fin n)) ↦ L i.1))ᵀ := by
  let σ := (subsysSplit (α := α) I).symm; let LI := Matrix.piIsometry (fun i : I ↦ L i.1); let LIc
    := Matrix.piIsometry (fun i : (Iᶜ : Finset (Fin n)) ↦ L i.1); ext x z; rw
    [stateCutMatrix_apply, applyLocalOps_apply, ← Equiv.sum_comp σ, Fintype.sum_prod_type]; have
    hU : I ∪ Iᶜ = (Finset.univ : Finset (Fin n)) := (by ext j; simp)
  have hprod (x' : SubsysIdx α I) (z' : SubsysIdx α Iᶜ) : (∏ j : Fin n, L j (σ (x, z) j) (σ (x',
      z') j)) = LI x x' * LIc z z' := by
    rw [← hU, Finset.prod_union disjoint_compl_right, ← Finset.prod_attach I, ← Finset.prod_attach
      Iᶜ]; dsimp only [LI, LIc]; rw [Matrix.piIsometry_apply, Matrix.piIsometry_apply,
      Finset.univ_eq_attach, Finset.univ_eq_attach]; congr 1
    · exact Finset.prod_congr rfl fun i _ ↦ by simp [σ, subsysSplit_symm_apply, i.2]
    · exact Finset.prod_congr rfl fun i _ ↦ by
        simp [σ, subsysSplit_symm_apply, Finset.mem_compl.mp i.2]
  have hrow (x' : SubsysIdx α I) : (∑ z', (∏ j, L j (σ (x, z) j) (σ (x', z') j)) * ψ (σ (x', z'))) =
      ∑ z', LI x x' * stateCutMatrix ψ I x' z' * LIc z z' :=
    Finset.sum_congr rfl fun z' _ ↦ by rw [hprod x' z', stateCutMatrix_apply]; ring
  rw [Finset.sum_congr rfl fun x' _ ↦ hrow x', Finset.sum_comm]; simp only [Matrix.mul_apply,
    transpose_apply, Finset.sum_mul, LI, LIc]
private theorem trace_reducedDensity_sq_applyLocalOps_unitary {n : ℕ} {α : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (U : ∀ i : Fin n, Matrix.unitaryGroup (α i) ℂ)
    (ψ : FullState α) (I : Finset (Fin n)) :
    (reducedDensity (pureDensityMatrix (applyLocalOps (fun i ↦ (U i).1) ψ)) I *
      reducedDensity (pureDensityMatrix (applyLocalOps (fun i ↦ (U i).1) ψ)) I).trace =
    (reducedDensity (pureDensityMatrix ψ) I * reducedDensity (pureDensityMatrix ψ) I).trace := by
  let UI : SubsysOp α I := Matrix.piIsometry fun i : I ↦ (U i.1).1
  let UIc : SubsysOp α Iᶜ := Matrix.piIsometry fun i : (Iᶜ : Finset (Fin n)) ↦ (U i.1).1
  let M := stateCutMatrix ψ I
  have hUI : UIᴴ * UI = 1 := Matrix.conjTranspose_mul_piIsometry_of_isometry _ fun i ↦
    Matrix.mem_unitaryGroup_iff'.mp (U i.1).2
  have hUIc : UIcᵀ * (UIcᵀ)ᴴ = 1 := by
    rw [Matrix.conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul,
      Matrix.conjTranspose_mul_piIsometry_of_isometry _ fun i ↦
        Matrix.mem_unitaryGroup_iff'.mp (U i.1).2, transpose_one]
  have hρ : reducedDensity (pureDensityMatrix (applyLocalOps (fun i ↦ (U i).1) ψ)) I =
      UI * (M * Mᴴ) * UIᴴ := by
    rw [reducedDensity_pureDensityMatrix_eq_mul_conjTranspose, stateCutMatrix_applyLocalOps]
    calc (UI * M * UIcᵀ) * (UI * M * UIcᵀ)ᴴ = UI * M * (UIcᵀ * (UIcᵀ)ᴴ) * Mᴴ * UIᴴ := by
            simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = UI * (M * Mᴴ) * UIᴴ := by rw [hUIc, Matrix.mul_one, Matrix.mul_assoc UI]
  rw [hρ, reducedDensity_pureDensityMatrix_eq_mul_conjTranspose]; change
    ((UI * (M * Mᴴ) * UIᴴ) * (UI * (M * Mᴴ) * UIᴴ)).trace = ((M * Mᴴ) * (M * Mᴴ)).trace
  calc ((UI * (M * Mᴴ) * UIᴴ) * (UI * (M * Mᴴ) * UIᴴ)).trace
      = ((UI * ((M * Mᴴ) * (M * Mᴴ))) * UIᴴ).trace := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc UIᴴ UI, hUI, Matrix.one_mul]
    _ = (UIᴴ * (UI * ((M * Mᴴ) * (M * Mᴴ)))).trace := Matrix.trace_mul_comm _ _
    _ = ((M * Mᴴ) * (M * Mᴴ)).trace := by rw [← Matrix.mul_assoc, hUI, Matrix.one_mul]
/-- **Local-Unitary Inequivalence of $\ket{\mathrm{GHZ}}$ and $\ket{W}$**: no product of
single-site unitaries $U_1 \otimes U_2 \otimes U_3$ transforms `tripartiteGHZState` into
`tripartiteWState`. -/
theorem not_exists_localUnitary_tripartiteGHZ_eq_W : ¬ ∃ U : ∀ _ : Fin 3, Matrix.unitaryGroup (Fin
    2) ℂ, applyLocalOps (fun i ↦ (U i).1) tripartiteGHZState = tripartiteWState := by
  rintro ⟨U, hU⟩; have htr := trace_reducedDensity_sq_applyLocalOps_unitary U tripartiteGHZState
    {0}; rw [hU, trace_reducedDensity_tripartiteWState_zero_sq,
    trace_reducedDensity_tripartiteGHZState_zero_sq] at htr; norm_num at htr
private theorem applyLocalOps_tripartiteGHZState_apply
    (L : ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ) (a b c : Fin 2) :
    applyLocalOps L tripartiteGHZState ![a, b, c] =
      ((Real.sqrt 2 : ℂ))⁻¹ * (L 0 a 0 * L 1 b 0 * L 2 c 0 + L 0 a 1 * L 1 b 1 * L 2 c 1) := by
  have hy0 : ∀ y : FullIdx (QubitSubsys 3), (y = fun _ ↦ 0) ↔ y = ![0, 0, 0] := fun y ↦ by
    constructor <;> rintro rfl <;> ext i <;> fin_cases i <;> rfl
  have hy1 : ∀ y : FullIdx (QubitSubsys 3), (y = fun _ ↦ 1) ↔ y = ![1, 1, 1] := fun y ↦ by
    constructor <;> rintro rfl <;> ext i <;> fin_cases i <;> rfl
  have hterm : ∀ y : FullIdx (QubitSubsys 3),
      (∏ i : Fin 3, L i (![a, b, c] i) (y i)) * (ketAllZero 3 y + ketAllOne 3 y) =
        (if y = ![0, 0, 0] then L 0 a 0 * L 1 b 0 * L 2 c 0 else 0) +
        (if y = ![1, 1, 1] then L 0 a 1 * L 1 b 1 * L 2 c 1 else 0) := by
    intro y
    simp only [ketAllZero_apply, ketAllOne_apply, hy0, hy1, Fin.prod_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    by_cases h0 : y = ![0, 0, 0] <;> by_cases h1 : y = ![1, 1, 1]
    · subst h0; simp at h1
    · subst h0; simp
    · subst h1; simp
    · simp [h0, h1]
  simp only [applyLocalOps_apply, tripartiteGHZState_apply, ghzState_apply]
  have hfac : ∀ y : FullIdx (QubitSubsys 3),
      (∏ i : Fin 3, L i (![a, b, c] i) (y i)) *
        (((Real.sqrt 2 : ℂ))⁻¹ * (ketAllZero 3 y + ketAllOne 3 y)) =
      ((Real.sqrt 2 : ℂ))⁻¹ *
        ((∏ i : Fin 3, L i (![a, b, c] i) (y i)) * (ketAllZero 3 y + ketAllOne 3 y)) :=
    fun y ↦ by ring
  simp_rw [hfac, hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp
/-- **Local-Operation (SLOCC / Local Linear) Inequivalence of $\ket{\mathrm{GHZ}}$ and $\ket{W}$**:
no product of local linear operators $L_0 \otimes L_1 \otimes L_2$ (and in particular no invertible
SLOCC transformation) maps `tripartiteGHZState` to `tripartiteWState`. -/
theorem not_exists_applyLocalOps_tripartiteGHZ_eq_W :
    ¬ ∃ L : ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ,
      applyLocalOps L tripartiteGHZState = tripartiteWState := by
  rintro ⟨L, hL⟩
  let u₀ := L 0 0 0; let u'₀ := L 0 0 1; let u₁ := L 0 1 0; let u'₁ := L 0 1 1
  let v₀ := L 1 0 0; let v'₀ := L 1 0 1; let v₁ := L 1 1 0; let v'₁ := L 1 1 1
  let w₀ := L 2 0 0; let w'₀ := L 2 0 1; let w₁ := L 2 1 0; let w'₁ := L 2 1 1
  let r : ℂ := ((Real.sqrt 3 : ℂ))⁻¹ * (Real.sqrt 2 : ℂ)
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_num
  have hr : r ≠ 0 := by
    dsimp only [r]
    exact mul_ne_zero (inv_ne_zero (by norm_num)) hsqrt2
  have heval (a b c : Fin 2) :
      L 0 a 0 * L 1 b 0 * L 2 c 0 + L 0 a 1 * L 1 b 1 * L 2 c 1 =
        (if (Finset.univ.filter (fun i : Fin 3 ↦ ![a, b, c] i = 1)).card = 1 then (1 : ℂ) else 0) *
          r := by
    have h := congrFun hL ![a, b, c]
    rw [applyLocalOps_tripartiteGHZState_apply, tripartiteWState_apply] at h
    have h2 := congrArg ((Real.sqrt 2 : ℂ) * ·) h
    simp only [← mul_assoc, mul_inv_cancel₀ hsqrt2, one_mul] at h2
    rw [h2]; dsimp only [r]; ring
  have h000 : u₀ * v₀ * w₀ + u'₀ * v'₀ * w'₀ = 0 := by
    have h := heval 0 0 0; rw [ite_eq_right (by decide), zero_mul] at h; exact h
  have h001 : u₀ * v₀ * w₁ + u'₀ * v'₀ * w'₁ = r := by
    have h := heval 0 0 1; rw [ite_eq_left (by decide), one_mul] at h; exact h
  have h010 : u₀ * v₁ * w₀ + u'₀ * v'₁ * w'₀ = r := by
    have h := heval 0 1 0; rw [ite_eq_left (by decide), one_mul] at h; exact h
  have h011 : u₀ * v₁ * w₁ + u'₀ * v'₁ * w'₁ = 0 := by
    have h := heval 0 1 1; rw [ite_eq_right (by decide), zero_mul] at h; exact h
  have h100 : u₁ * v₀ * w₀ + u'₁ * v'₀ * w'₀ = r := by
    have h := heval 1 0 0; rw [ite_eq_left (by decide), one_mul] at h; exact h
  have h101 : u₁ * v₀ * w₁ + u'₁ * v'₀ * w'₁ = 0 := by
    have h := heval 1 0 1; rw [ite_eq_right (by decide), zero_mul] at h; exact h
  have h110 : u₁ * v₁ * w₀ + u'₁ * v'₁ * w'₀ = 0 := by
    have h := heval 1 1 0; rw [ite_eq_right (by decide), zero_mul] at h; exact h
  have h111 : u₁ * v₁ * w₁ + u'₁ * v'₁ * w'₁ = 0 := by
    have h := heval 1 1 1; rw [ite_eq_right (by decide), zero_mul] at h; exact h
  let Dv := v₀ * v'₁ - v₁ * v'₀
  let Dw := w₀ * w'₁ - w₁ * w'₀
  have hdet (α β : ℂ) :
      (α * v₀ * w₀ + β * v'₀ * w'₀) * (α * v₁ * w₁ + β * v'₁ * w'₁) -
        (α * v₀ * w₁ + β * v'₀ * w'₁) * (α * v₁ * w₀ + β * v'₁ * w'₀) =
      α * β * Dv * Dw := by
    dsimp only [Dv, Dw]; ring
  have hd0 : u₀ * u'₀ * Dv * Dw = -(r * r) := by
    have h := hdet u₀ u'₀
    rw [h000, h011, h001, h010] at h
    linear_combination -h
  have hd1 : u₁ * u'₁ * Dv * Dw = 0 := by
    have h := hdet u₁ u'₁
    rw [h100, h111, h101, h110] at h
    linear_combination -h
  have hd01 : (u₀ + u₁) * (u'₀ + u'₁) * Dv * Dw = -(r * r) := by
    have h := hdet (u₀ + u₁) (u'₀ + u'₁)
    have ha : (u₀ + u₁) * v₀ * w₀ + (u'₀ + u'₁) * v'₀ * w'₀ = r := by linear_combination h000 + h100
    have hb : (u₀ + u₁) * v₁ * w₁ + (u'₀ + u'₁) * v'₁ * w'₁ = 0 := by linear_combination h011 + h111
    have hc : (u₀ + u₁) * v₀ * w₁ + (u'₀ + u'₁) * v'₀ * w'₁ = r := by linear_combination h001 + h101
    have hd : (u₀ + u₁) * v₁ * w₀ + (u'₀ + u'₁) * v'₁ * w'₀ = r := by linear_combination h010 + h110
    rw [ha, hb, hc, hd] at h
    linear_combination -h
  have hne_prod : u₀ * u'₀ * Dv * Dw ≠ 0 := by
    rw [hd0]
    exact neg_ne_zero.mpr (mul_ne_zero hr hr)
  have hu₀ : u₀ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne_prod))
  have hu'₀ : u'₀ ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne_prod))
  have hDv : Dv ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hne_prod)
  have hDw : Dw ≠ 0 := right_ne_zero_of_mul hne_prod
  have hu1_prod : u₁ * u'₁ = 0 :=
    mul_eq_zero.mp (mul_eq_zero.mp hd1 |>.resolve_right hDw) |>.resolve_right hDv
  have hcross_prod : (u₀ * u'₁ + u₁ * u'₀) * Dv * Dw = 0 := by
    linear_combination hd01 - hd0 - hd1
  have hcross : u₀ * u'₁ + u₁ * u'₀ = 0 :=
    mul_eq_zero.mp (mul_eq_zero.mp hcross_prod |>.resolve_right hDw) |>.resolve_right hDv
  have hu1_zero : u₁ = 0 ∧ u'₁ = 0 := by
    rcases mul_eq_zero.mp hu1_prod with hu1 | hu'1
    · refine ⟨hu1, ?_⟩
      rw [hu1, zero_mul, add_zero] at hcross
      exact (mul_eq_zero.mp hcross).resolve_left hu₀
    · refine ⟨?_, hu'1⟩
      rw [hu'1, mul_zero, zero_add] at hcross
      exact (mul_eq_zero.mp hcross).resolve_right hu'₀
  rw [hu1_zero.1, hu1_zero.2] at h100
  simp only [zero_mul, add_zero] at h100
  exact hr h100.symm
/-- Separable quantum operation $\Phi_K(\rho) = \sum_{m \in \iota} (K_{m,0} \otimes K_{m,1}
\otimes K_{m,2})\,\rho\,(K_{m,0} \otimes K_{m,1} \otimes K_{m,2})^\dagger$ acting on
tripartite qubit operators. -/
def applySeparableChannel {ι : Type*} [Fintype ι]
    (K : ι → ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : FullOp (QubitSubsys 3)) : FullOp (QubitSubsys 3) :=
  ∑ m : ι, Matrix.piIsometry (K m) * ρ * (Matrix.piIsometry (K m))ᴴ
theorem applySeparableChannel_def {ι : Type*} [Fintype ι]
    (K : ι → ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ) (ρ : FullOp (QubitSubsys 3)) :
    applySeparableChannel K ρ =
      ∑ m : ι, Matrix.piIsometry (K m) * ρ * (Matrix.piIsometry (K m))ᴴ := by rfl
private theorem piIsometry_mul_pureDensityMatrix_mul_conjTranspose
    (L : ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ) (ψ : FullState (QubitSubsys 3)) :
    Matrix.piIsometry L * pureDensityMatrix ψ * (Matrix.piIsometry L)ᴴ =
      pureDensityMatrix (applyLocalOps L ψ) := by
  ext x y
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.piIsometry_apply,
    pureDensityMatrix_apply, applyLocalOps_apply, star_sum, star_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z₁ _ ↦ Finset.sum_congr rfl fun z₀ _ ↦ ?_
  ring
/-- Action of a separable quantum channel on a pure-state density matrix:
$\Phi_K(\ket{\psi}\bra{\psi}) = \sum_{m \in \iota} \ket{\varphi_m}\bra{\varphi_m}$ where
$\ket{\varphi_m} = (K_{m,0} \otimes K_{m,1} \otimes K_{m,2})\ket{\psi}$. -/
theorem applySeparableChannel_pureDensityMatrix {ι : Type*} [Fintype ι]
    (K : ι → ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ) (ψ : FullState (QubitSubsys 3)) :
    applySeparableChannel K (pureDensityMatrix ψ) =
      ∑ m : ι, pureDensityMatrix (applyLocalOps (K m) ψ) := by
  rw [applySeparableChannel_def]
  exact Finset.sum_congr rfl fun m _ ↦ piIsometry_mul_pureDensityMatrix_mul_conjTranspose (K m) ψ
private theorem sum_star_mul_pureDensityMatrix_mul {m : Type*} [Fintype m] (v ψ : m → ℂ) :
    (∑ i : m, ∑ j : m, star (v i) * pureDensityMatrix ψ i j * v j) =
      ((‖star v ⬝ᵥ ψ‖ ^ 2 : ℝ) : ℂ) := by
  have hterm (i j : m) : star (v i) * pureDensityMatrix ψ i j * v j =
      (star (v i) * ψ i) * star (star (v j) * ψ j) := by
    rw [pureDensityMatrix_apply, star_mul, star_star]; ring
  simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← star_sum]
  change (star v ⬝ᵥ ψ) * star (star v ⬝ᵥ ψ) = _
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
private theorem sum_norm_dotProduct_eq_of_sum_pureDensityMatrix_eq
    {ι m : Type*} [Fintype ι] [Fintype m] {φ : ι → m → ℂ} {ψ₀ : m → ℂ}
    (hsum : ∑ k : ι, pureDensityMatrix (φ k) = pureDensityMatrix ψ₀) (v : m → ℂ) :
    ∑ k : ι, ‖star v ⬝ᵥ φ k‖ ^ 2 = ‖star v ⬝ᵥ ψ₀‖ ^ 2 := by
  have hq : (∑ i : m, ∑ j : m, star (v i) * (∑ k : ι, pureDensityMatrix (φ k)) i j * v j) =
      ∑ i : m, ∑ j : m, star (v i) * pureDensityMatrix ψ₀ i j * v j := by
    rw [hsum]
  rw [sum_star_mul_pureDensityMatrix_mul] at hq
  have hlhs : (∑ i : m, ∑ j : m, star (v i) * (∑ k : ι, pureDensityMatrix (φ k)) i j * v j) =
      ((∑ k : ι, ‖star v ⬝ᵥ φ k‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.sum_apply, Finset.mul_sum, Finset.sum_mul]
    have hswap : ∀ i : m, (∑ j : m, ∑ k : ι, star (v i) * pureDensityMatrix (φ k) i j * v j) =
        ∑ k : ι, ∑ j : m, star (v i) * pureDensityMatrix (φ k) i j * v j :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    simp_rw [sum_star_mul_pureDensityMatrix_mul, ← Complex.ofReal_sum]
  rw [hlhs, Complex.ofReal_inj] at hq
  exact hq
private theorem applyLocalOps_update_zero_smul
    (L : ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ) (a : ℂ) (ψ : FullState (QubitSubsys 3)) :
    applyLocalOps (Function.update L 0 (a • L 0)) ψ = a • applyLocalOps L ψ := by
  ext x
  simp only [applyLocalOps_apply, Pi.smul_apply, smul_eq_mul, Fin.prod_univ_three,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have h0 : Function.update L 0 (a • L 0) 0 = a • L 0 := Function.update_self 0 (a • L 0) L
  have h1 : Function.update L 0 (a • L 0) 1 = L 1 := Function.update_of_ne (by decide) _ L
  have h2 : Function.update L 0 (a • L 0) 2 = L 2 := Function.update_of_ne (by decide) _ L
  rw [h0, h1, h2, Matrix.smul_apply, smul_eq_mul]
  ring
/-- **Separable Quantum Channel (LOCC / Kraus) Inequivalence of $\ket{\mathrm{GHZ}}$ and
$\ket{W}$**: no separable operation $\Phi_K$ with arbitrary finite Kraus index type $\iota$ maps
$\ket{\mathrm{GHZ}}\bra{\mathrm{GHZ}}$ to $\ket{W}\bra{W}$. -/
theorem applySeparableChannel_tripartiteGHZ_ne_W {ι : Type*} [Fintype ι]
    (K : ι → ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ) :
    applySeparableChannel K (pureDensityMatrix tripartiteGHZState) ≠
      pureDensityMatrix tripartiteWState := by
  intro hEq
  rw [applySeparableChannel_pureDensityMatrix] at hEq
  let φ : ι → FullState (QubitSubsys 3) := fun m ↦ applyLocalOps (K m) tripartiteGHZState
  let c : ι → ℂ := fun m ↦ star tripartiteWState ⬝ᵥ φ m
  have hW : star tripartiteWState ⬝ᵥ tripartiteWState = 1 :=
    isNormalizedState_iff_dotProduct.mp isNormalizedState_tripartiteWState
  have hφ_eq : ∀ m : ι, φ m = c m • tripartiteWState := by
    intro m
    let u : FullState (QubitSubsys 3) := φ m - c m • tripartiteWState
    have huW : star u ⬝ᵥ tripartiteWState = 0 := by
      have hcstar : star (c m) = star (φ m) ⬝ᵥ tripartiteWState := by
        dsimp only [c]
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul, star_star]
      dsimp only [u]
      simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, star_sub,
        star_mul, sub_mul, Finset.sum_sub_distrib]
      have hterm : (∑ x, star (tripartiteWState x) * star (c m) * tripartiteWState x) =
          star (c m) * (star tripartiteWState ⬝ᵥ tripartiteWState) := by
        dsimp only [dotProduct, Pi.star_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        ring
      rw [hterm, hW, mul_one]
      change star (φ m) ⬝ᵥ tripartiteWState - star (c m) = 0
      rw [← hcstar, sub_self]
    have hsum_u := sum_norm_dotProduct_eq_of_sum_pureDensityMatrix_eq hEq u
    rw [huW, norm_zero, sq, zero_mul] at hsum_u
    have hu_φ_zero : star u ⬝ᵥ φ m = 0 := by
      have hsq : ‖star u ⬝ᵥ φ m‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _).mp hsum_u m (Finset.mem_univ m)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hu_u : star u ⬝ᵥ u = 0 := by
      dsimp only [u]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hu_φ_zero, huW, mul_zero, sub_zero]
    have hu_sum : (∑ x : FullIdx (QubitSubsys 3), ‖u x‖ ^ 2) = 0 := by
      have hre : ((∑ x : FullIdx (QubitSubsys 3), ‖u x‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [Complex.ofReal_sum, ← hu_u]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_injective hre
    have hu_zero : u = 0 := funext fun x ↦ by
      have hsq : ‖u x‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ sq_nonneg _).mp hu_sum x (Finset.mem_univ x)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact sub_eq_zero.mp hu_zero
  have hsum_c : ∑ m : ι, ‖c m‖ ^ 2 = 1 := by
    have hsum_W := sum_norm_dotProduct_eq_of_sum_pureDensityMatrix_eq hEq tripartiteWState
    rw [hW, norm_one, one_pow] at hsum_W
    exact hsum_W
  have hex : ∃ m₀ : ι, c m₀ ≠ 0 := by
    by_contra hc
    push Not at hc
    simp [hc] at hsum_c
  obtain ⟨m₀, hm₀⟩ := hex
  refine not_exists_applyLocalOps_tripartiteGHZ_eq_W ⟨Function.update (K m₀) 0 ((c m₀)⁻¹ • K m₀ 0),
    ?_⟩
  rw [applyLocalOps_update_zero_smul]
  change (c m₀)⁻¹ • φ m₀ = tripartiteWState
  rw [hφ_eq m₀, smul_smul, inv_mul_cancel₀ hm₀, one_smul]
/-- **Non-Existence of a Separable Quantum Channel Mapping $\ket{\mathrm{GHZ}}$ to $\ket{W}$**:
no finite Kraus family of tripartite product operators maps
`pureDensityMatrix tripartiteGHZState` to `pureDensityMatrix tripartiteWState`. -/
theorem not_exists_separableChannel_tripartiteGHZ_eq_W :
    ¬ ∃ (N : ℕ) (K : Fin N → ∀ _ : Fin 3, Matrix (Fin 2) (Fin 2) ℂ),
      applySeparableChannel K (pureDensityMatrix tripartiteGHZState) =
        pureDensityMatrix tripartiteWState := by
  rintro ⟨N, K, hK⟩
  exact applySeparableChannel_tripartiteGHZ_ne_W K hK
end QubitStatesAndInequivalence

/-! ### 3. Coordinate Equivalence and Closed-Form GHZ Entanglement Cohomology Dimensions -/
section GhzCohomologyDimensions
private def ghzBasisOp {n : ℕ} (I : Finset (Fin n)) (a b : Fin 2) : SubsysOp (QubitSubsys n) I :=
  Matrix.of fun x y ↦ if x = (fun _ ↦ a) ∧ y = (fun _ ↦ b) then 1 else 0
@[simp] private theorem ghzBasisOp_apply {n : ℕ} (I : Finset (Fin n)) (a b : Fin 2) (x y :
  SubsysIdx (QubitSubsys n) I) : ghzBasisOp I a b x y = if x = (fun _ ↦ a) ∧ y = (fun _ ↦ b) then
  1 else 0 := rfl
private theorem ghzBasisOp_diag_eq {n : ℕ} (I : Finset (Fin n)) : ghzBasisOp I 0 0 + ghzBasisOp I
    1 1 = pureDensityMatrix (ketZeroSubsys I) + pureDensityMatrix (ketOneSubsys I) := by
  ext x y; simp only [Matrix.add_apply, ghzBasisOp_apply, pureDensityMatrix_apply,
    ketZeroSubsys_apply, ketOneSubsys_apply]; congr 1
  · by_cases hx : x = (fun _ ↦ 0) <;> by_cases hy : y = (fun _ ↦ 0) <;> simp [hx, hy]
  · by_cases hx : x = (fun _ ↦ 1) <;> by_cases hy : y = (fun _ ↦ 1) <;> simp [hx, hy]
private theorem ghzBasisOp_mul_diag {n : ℕ} (I : Finset (Fin n)) (a : Fin 2)
    (O : SubsysOp (QubitSubsys n) I) (b : Fin 2) :
    ghzBasisOp I a a * O * ghzBasisOp I b b = O (fun _ ↦ a) (fun _ ↦ b) • ghzBasisOp I a b := by
  ext x y; simp only [Matrix.mul_apply, ghzBasisOp_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem (fun _ ↦ b) (Finset.mem_univ _) fun _ _ h ↦ by simp [h],
    Finset.sum_eq_single_of_mem (fun _ ↦ a) (Finset.mem_univ _) fun _ _ h ↦ by simp [h]]
  by_cases hx : x = (fun _ ↦ a) <;> by_cases hy : y = (fun _ ↦ b) <;> simp [hx, hy]
private theorem sum_ghzBasisOp_const_apply {n : ℕ} {I : Finset (Fin n)} (hI1 : 1 ≤ I.card)
    (f : Fin 2 → Fin 2 → ℂ) (a b : Fin 2) :
    (∑ a', ∑ b', f a' b' • ghzBasisOp I a' b') (fun _ ↦ a) (fun _ ↦ b) = f a b := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, ghzBasisOp_apply, const_subsysIdx_eq_iff hI1,
    smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun _ _ h ↦ by simp [h.symm],
    Finset.sum_eq_single_of_mem b (Finset.mem_univ _) fun _ _ h ↦ by simp [h.symm]]; simp
private theorem restrictOp_ghzState_eq_sum {n : ℕ} {I : Finset (Fin n)} (hI1 : 1 ≤ I.card) (hIn :
    I.card ≤ n - 1) (O : SubsysOp (QubitSubsys n) I) : restrictOp (reducedDensity
    (pureDensityMatrix (ghzState n)) I) O = ∑ a : Fin 2, ∑ b : Fin 2, O (fun _ ↦ a) (fun _ ↦ b) •
    ghzBasisOp I a b := by
  let c (a b : Fin 2) : ℂ := O (fun _ ↦ a) (fun _ ↦ b); let B := ghzBasisOp I; rw [restrictOp_def,
    ← reducedSupportProj_def (pureDensityMatrix (ghzState n)) I, reducedSupportProj_ghzState hI1
    hIn, ← ghzBasisOp_diag_eq]
  calc (B 0 0 + B 1 1) * O * (B 0 0 + B 1 1)
      = (B 0 0 * O * B 0 0 + B 0 0 * O * B 1 1) + (B 1 1 * O * B 0 0 + B 1 1 * O * B 1 1) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]; abel
    _ = (c 0 0 • B 0 0 + c 0 1 • B 0 1) + (c 1 0 • B 1 0 + c 1 1 • B 1 1) := by
          dsimp only [B, c]; rw [ghzBasisOp_mul_diag, ghzBasisOp_mul_diag, ghzBasisOp_mul_diag,
            ghzBasisOp_mul_diag]
    _ = ∑ a : Fin 2, ∑ b : Fin 2, c a b • B a b := by
          rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
/-- Canonical $\mathbb{C}$-linear coordinate equivalence identifying entanglement $k$-forms of
`ghzState n` ($1 \le k \le n - 1$) with families of $2 \times 2$ complex matrices indexed by
size-$k$ subsets $I$, via matrix elements in $\{\ket{0_I}, \ket{1_I}\}$. -/
def ghzFormEquiv {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) : EntanglementForm (pureDensityMatrix
    (ghzState n)) k ≃ₗ[ℂ] ({I : Finset (Fin n) // I.card = k} → Matrix (Fin 2) (Fin 2) ℂ) where
  toFun ω I := Matrix.of fun a b ↦ ω.1 I (fun _ ↦ a) (fun _ ↦ b)
  map_add' _ _ := by ext I a b; rfl
  map_smul' _ _ := by ext I a b; rfl
  invFun M := ⟨fun I ↦ ∑ a : Fin 2, ∑ b : Fin 2, M I a b • ghzBasisOp I.1 a b, fun I ↦ by
    have hI1 : 1 ≤ I.1.card := (by omega)
    rw [restrictOp_ghzState_eq_sum hI1 (by omega)]; exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun b _ ↦ congrArg (· • ghzBasisOp I.1 a b)
        (sum_ghzBasisOp_const_apply hI1 (M I) a b)⟩
  left_inv ω := EntanglementForm.ext fun I ↦
    (restrictOp_ghzState_eq_sum (by omega) (by omega) (ω.1 I)).symm.trans (ω.2 I)
  right_inv M := by ext I a b; exact sum_ghzBasisOp_const_apply (by omega) (M I) a b
@[simp, grind =] theorem ghzFormEquiv_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1)
    (ω : EntanglementForm (pureDensityMatrix (ghzState n)) k)
    (I : {I : Finset (Fin n) // I.card = k}) (a b : Fin 2) :
    ghzFormEquiv hk1 hkn ω I a b = ω.1 I (fun _ ↦ a) (fun _ ↦ b) := by rfl
private abbrev SubsetsOfCard (n k : ℕ) : Type := {I : Finset (Fin n) // I.card = k}
private abbrev SimplicialCochain (n k : ℕ) : Type := SubsetsOfCard n k → ℂ
private abbrev ghzRho (n : ℕ) : FullOp (QubitSubsys n) := pureDensityMatrix (ghzState n)
private def simplicialDiff (n k : ℕ) : SimplicialCochain n k →ₗ[ℂ] SimplicialCochain n (k + 1)
    where
  toFun f I' := ∑ j ∈ I'.1.attach, (shuffleSign {j.1} (I'.1.erase j.1) : ℂ) *
    f ⟨I'.1.erase j.1, card_erase_of_mem_of_card_eq I'.2 j.2⟩
  map_add' _ _ := by ext I'; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext I'; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private theorem wedgeTensor_singleton_erase_const_apply {n : ℕ} {S : Finset (Fin n)} {j : Fin n}
    (hj : j ∈ S) (B : SubsysOp (QubitSubsys n) (S.erase j)) (a b : Fin 2) : wedgeTensor {j}
    (S.erase j) S 1 B (fun _ ↦ a) (fun _ ↦ b) = if a = b then (shuffleSign {j} (S.erase j) : ℂ) *
    B (fun _ ↦ a) (fun _ ↦ a) else 0 := by
  let x_a : SubsysIdx (QubitSubsys n) S := fun _ ↦ a
  let x_b : SubsysIdx (QubitSubsys n) S := fun _ ↦ b
  rw [congr_fun₂ (wedgeTensor_singleton_erase_one_left hj B) x_a x_b, Matrix.smul_apply,
    liftSubsysOp_apply, smul_eq_mul]; by_cases hab : a = b
  · subst hab; dsimp only [x_a, x_b]; simp only [↓reduceIte]; rfl
  · have hneq : restrictSubsys (Finset.sdiff_subset : S \ S.erase j ⊆ S) x_a ≠ restrictSubsys
      (Finset.sdiff_subset : S \ S.erase j ⊆ S) x_b := fun h ↦ hab (congrFun h ⟨j,
      Finset.mem_sdiff.mpr ⟨hj, Finset.notMem_erase j S⟩⟩); simp [hab, hneq]
private theorem ghzFormEquiv_entanglementDiff_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (ω :
    EntanglementForm (ghzRho n) k) (I' : SubsetsOfCard n (k + 1)) (a b : Fin 2) : ghzFormEquiv
    (by omega) (by omega) (entanglementDiff (ghzRho n) k ω) I' a b = if a = b then (k : ℂ) *
    simplicialDiff n k (fun I ↦ ghzFormEquiv hk1 (by omega) ω I a a) I' else 0 := by
  rw [ghzFormEquiv_apply, congr_fun₂ (entanglementDiff_coe _ k ω I') (fun _ ↦ a) (fun _ ↦ b),
    congr_fun₂ (restrictOp_ghzState_eq_sum (by omega) (by omega) _) (fun _ ↦ a) (fun _ ↦ b),
    sum_ghzBasisOp_const_apply (by omega), Nat.max_eq_left hk1, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul]
  simp_rw [fun j : {x // x ∈ I'.1} ↦ wedgeTensor_singleton_erase_const_apply j.2
    (ω.1 ⟨I'.1.erase j.1, card_erase_of_mem_of_card_eq I'.2 j.2⟩) a b]
  split_ifs with hab; · rfl
  · simp
private def ghzCoord {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (a b : Fin 2) :
    EntanglementForm (ghzRho n) k →ₗ[ℂ] SimplicialCochain n k :=
  { toFun := fun ω I ↦ ghzFormEquiv hk1 hkn ω I a b, map_add' := fun _ _ ↦ rfl,
    map_smul' := fun _ _ ↦ rfl }
@[simp] private theorem ghzCoord_apply {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (a b : Fin 2) (ω
  : EntanglementForm (ghzRho n) k) (I : SubsetsOfCard n k) : ghzCoord hk1 hkn a b ω I =
  ghzFormEquiv hk1 hkn ω I a b := rfl
private def mkGhzForm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (f₀₀ f₁₁ f₀₁ f₁₀ :
  SimplicialCochain n k) : EntanglementForm (ghzRho n) k := (ghzFormEquiv hk1 hkn).symm fun I ↦
  Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then f₀₀ I else if a = 1 ∧ b = 1 then f₁₁ I else if a = 0 ∧
  b = 1 then f₀₁ I else f₁₀ I
@[simp] private theorem mkGhzForm_coe {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (f₀₀ f₁₁ f₀₁ f₁₀ :
    SimplicialCochain n k) (I : SubsetsOfCard n k) (a b : Fin 2) : (mkGhzForm hk1 hkn f₀₀ f₁₁ f₀₁
    f₁₀).1 I (fun _ ↦ a) (fun _ ↦ b) = if a = 0 ∧ b = 0 then f₀₀ I else if a = 1 ∧ b = 1 then f₁₁
    I else if a = 0 ∧ b = 1 then f₀₁ I else f₁₀ I := by
  rw [← ghzFormEquiv_apply hk1 hkn, mkGhzForm, LinearEquiv.apply_symm_apply]; rfl
@[simp] private theorem ghzCoord_mkGhzForm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (f₀₀ f₁₁ f₀₁
    f₁₀ : SimplicialCochain n k) : ghzCoord hk1 hkn 0 0 (mkGhzForm hk1 hkn f₀₀ f₁₁ f₀₁ f₁₀) = f₀₀ ∧
    ghzCoord hk1 hkn 1 1 (mkGhzForm hk1 hkn f₀₀ f₁₁ f₀₁ f₁₀) = f₁₁ ∧ ghzCoord hk1 hkn 0 1 (mkGhzForm
    hk1 hkn f₀₀ f₁₁ f₀₁ f₁₀) = f₀₁ ∧ ghzCoord hk1 hkn 1 0 (mkGhzForm hk1 hkn f₀₀ f₁₁ f₀₁ f₁₀) = f₁₀
    :=
  ⟨funext fun _ ↦ by simp, funext fun _ ↦ by simp, funext fun _ ↦ by simp, funext fun _ ↦ by simp⟩
private theorem ghzForm_ext {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) {ω₁ ω₂ : EntanglementForm
  (ghzRho n) k} (h : ∀ I a b, ghzFormEquiv hk1 hkn ω₁ I a b = ghzFormEquiv hk1 hkn ω₂ I a b) : ω₁
  = ω₂ := (ghzFormEquiv hk1 hkn).injective (by ext I a b; exact h I a b)
private theorem eq_mkGhzForm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (ω : EntanglementForm (ghzRho
    n) k) : ω = mkGhzForm hk1 hkn (ghzCoord hk1 hkn 0 0 ω) (ghzCoord hk1 hkn 1 1 ω) (ghzCoord hk1
    hkn 0 1 ω) (ghzCoord hk1 hkn 1 0 ω) :=
  ghzForm_ext hk1 hkn fun I a b ↦ by fin_cases a <;> fin_cases b <;> simp
private theorem mkGhzForm_sub {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (f₀₀ f₁₁ f₀₁ f₁₀ g₀₀ g₁₁ g₀₁
    g₁₀ : SimplicialCochain n k) : mkGhzForm hk1 hkn f₀₀ f₁₁ f₀₁ f₁₀ - mkGhzForm hk1 hkn g₀₀ g₁₁ g₀₁
    g₁₀ = mkGhzForm hk1 hkn (f₀₀ - g₀₀) (f₁₁ - g₁₁) (f₀₁ - g₀₁) (f₁₀ - g₁₀) :=
  ghzForm_ext hk1 hkn fun I a b ↦ by
    rw [map_sub, Pi.sub_apply, Matrix.sub_apply]; fin_cases a <;> fin_cases b <;> simp
private theorem mkGhzForm_eq_zero_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (f₀₀ f₁₁ f₀₁ f₁₀ :
    SimplicialCochain n k) : mkGhzForm hk1 hkn f₀₀ f₁₁ f₀₁ f₁₀ = 0 ↔ f₀₀ = 0 ∧ f₁₁ = 0 ∧ f₀₁ = 0 ∧
    f₁₀ = 0 := by
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2, h3, h4⟩ ↦ ?_⟩
  · have h := ghzCoord_mkGhzForm hk1 hkn f₀₀ f₁₁ f₀₁ f₁₀; rw [h0, map_zero, map_zero, map_zero,
      map_zero] at h; exact ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
  · subst h1 h2 h3 h4; exact ghzForm_ext hk1 hkn fun I a b ↦ by fin_cases a <;> fin_cases b <;> simp
private theorem entanglementDiff_mkGhzForm {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 2) (f₀₀ f₁₁ f₀₁
    f₁₀ : SimplicialCochain n k) : entanglementDiff (ghzRho n) k (mkGhzForm hk1 (by omega) f₀₀ f₁₁
    f₀₁ f₁₀) = mkGhzForm (by omega) (by omega) ((k : ℂ) • simplicialDiff n k f₀₀) ((k : ℂ) •
    simplicialDiff n k f₁₁) 0 0 :=
  ghzForm_ext (by omega) (by omega) fun I' a b ↦ by
    rw [ghzFormEquiv_entanglementDiff_apply hk1 hkn]; fin_cases a <;> fin_cases b <;> simp
private theorem shuffleSign_zero_singleton {n : ℕ} (hn : 1 ≤ n) (S : Finset (Fin n)) : shuffleSign
    {(⟨0, hn⟩ : Fin n)} S = 1 := by
  have hempty : S.filter (· < (⟨0, hn⟩ : Fin n)) = ∅ := by ext x; simp [Fin.lt_def]
  rw [shuffleSign_def, shuffleInvCount_singleton_left, hempty, Finset.card_empty, pow_zero]
private theorem shuffleSign_singleton_insert_zero {n : ℕ} (hn : 1 ≤ n) {j : Fin n} {L : Finset
    (Fin n)} (hj0 : j ≠ ⟨0, hn⟩) (hjL : j ∉ L) (h0L : (⟨0, hn⟩ : Fin n) ∉ L) : shuffleSign {j}
    (insert ⟨0, hn⟩ L) = -shuffleSign {j} L := by
  have h := shuffleSign_singleton_insert_anticomm hj0 hjL h0L; rwa [shuffleSign_zero_singleton hn
    L, shuffleSign_zero_singleton hn (insert j L), mul_one, one_mul] at h
private def coneH {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (f : SimplicialCochain n (m + 1)) :
    SimplicialCochain n m := fun J ↦
  if h0 : (⟨0, hn⟩ : Fin n) ∈ J.1 then 0 else
    f ⟨insert ⟨0, hn⟩ J.1, by rw [Finset.card_insert_of_notMem h0, J.2]⟩
private theorem coneH_of_mem {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (f : SimplicialCochain n (m + 1)) (J :
  SubsetsOfCard n m) (h0 : (⟨0, hn⟩ : Fin n) ∈ J.1) : coneH hn m f J = 0 := dite_eq_left h0
private theorem coneH_of_notMem {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (f : SimplicialCochain n (m + 1))
    (J : SubsetsOfCard n m) (h0 : (⟨0, hn⟩ : Fin n) ∉ J.1) : coneH hn m f J =
      f ⟨insert ⟨0, hn⟩ J.1, by rw [Finset.card_insert_of_notMem h0, J.2]⟩ := dite_eq_right h0
private theorem simplicial_homotopy_id {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (f : SimplicialCochain n (m +
    1)) : simplicialDiff n m (coneH hn m f) + coneH hn (m + 1) (simplicialDiff n (m + 1) f) = f :=
    by
  let i₀ : Fin n := ⟨0, hn⟩; funext I; simp only [Pi.add_apply]; by_cases h0 : i₀ ∈ I.1
  · rw [coneH_of_mem hn (m + 1) _ I h0, add_zero]; change ∑ j ∈ I.1.attach, (shuffleSign {j.1}
      (I.1.erase j.1) : ℂ) * coneH hn m f ⟨I.1.erase j.1, _⟩ = f I; rw
      [Finset.sum_eq_single_of_mem ⟨i₀, h0⟩ (Finset.mem_attach _ _)]
    · rw [shuffleSign_zero_singleton hn, Int.cast_one, one_mul, coneH_of_notMem hn m _ _
        (Finset.notMem_erase i₀ I.1)]; exact congrArg f (Subtype.ext (Finset.insert_erase h0))
    · intro j _ hjne; rw [coneH_of_mem hn m _ _ (Finset.mem_erase.mpr ⟨fun h ↦ hjne (Subtype.ext
        h.symm), h0⟩), mul_zero]
  · rw [coneH_of_notMem hn (m + 1) _ I h0]; let S := insert i₀ I.1
    have hScard : S.card = m + 1 + 1 := by dsimp only [S]; rw [Finset.card_insert_of_notMem h0, I.2]
    let a₀ : {x // x ∈ S} := ⟨i₀, Finset.mem_insert_self i₀ I.1⟩
    have hins (j : {x // x ∈ I.1}) : (insert i₀ (I.1.erase j.1)).card = m + 1 := by
      rw [Finset.card_insert_of_notMem (fun h ↦ h0 (Finset.mem_of_mem_erase h)),
        card_erase_of_mem_of_card_eq I.2 j.2]
    let term (j : {x // x ∈ I.1}) : ℂ :=
      (shuffleSign {j.1} (I.1.erase j.1) : ℂ) * f ⟨insert i₀ (I.1.erase j.1), hins j⟩
    change (∑ j ∈ I.1.attach, (shuffleSign {j.1} (I.1.erase j.1) : ℂ) * coneH hn m f ⟨I.1.erase j.1,
      _⟩) + (∑ j ∈ S.attach, (shuffleSign {j.1} (S.erase j.1) : ℂ) * f ⟨S.erase j.1,
      card_erase_of_mem_of_card_eq hScard j.2⟩) = f I
    rw [← Finset.add_sum_erase S.attach _ (Finset.mem_attach S a₀)]
    have ha₀ : (shuffleSign {a₀.1} (S.erase a₀.1) : ℂ) *
        f ⟨S.erase a₀.1, card_erase_of_mem_of_card_eq hScard a₀.2⟩ = f I := by
      dsimp only [a₀, S]; rw [shuffleSign_zero_singleton hn, Int.cast_one, one_mul]
      exact congrArg f (Subtype.ext (Finset.erase_insert h0))
    have hbij : (∑ j ∈ S.attach.erase a₀, (shuffleSign {j.1} (S.erase j.1) : ℂ) * f ⟨S.erase j.1,
        card_erase_of_mem_of_card_eq hScard j.2⟩) = ∑ j ∈ I.1.attach, -term j := by
      symm; refine Finset.sum_bij (fun j _ ↦ (⟨j.1, Finset.mem_insert_of_mem j.2⟩ : {x // x ∈ S}))
        (fun j _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ h0 ((Subtype.mk.inj h) ▸ j.2),
          Finset.mem_attach _ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y hy ↦ ⟨⟨y.1, (Finset.mem_insert.mp y.2).resolve_left fun h ↦
          (Finset.mem_erase.mp hy).1 (Subtype.ext h)⟩, Finset.mem_attach _ _, rfl⟩) fun j _ ↦ ?_
      have her : S.erase j.1 = insert i₀ (I.1.erase j.1) := by
        dsimp only [S]; ext x; simp only [Finset.mem_erase, Finset.mem_insert]; grind
      dsimp only; change -((shuffleSign {j.1} (I.1.erase j.1) : ℂ) * f ⟨insert i₀ (I.1.erase j.1),
        hins j⟩) = _; rw [← neg_mul, congrArg (shuffleSign {j.1}) her,
        shuffleSign_singleton_insert_zero hn (fun h : j.1 = i₀ ↦ h0 (h ▸ j.2))
        (Finset.notMem_erase j.1 I.1) (fun h ↦ h0 (Finset.mem_of_mem_erase h)), Int.cast_neg];
        exact congrArg (-(shuffleSign {j.1} (I.1.erase j.1) : ℂ) * ·) (congrArg f (Subtype.ext
        her.symm))
    have hfirst : (∑ j ∈ I.1.attach, (shuffleSign {j.1} (I.1.erase j.1) : ℂ) *
        coneH hn m f ⟨I.1.erase j.1, card_erase_of_mem_of_card_eq I.2 j.2⟩) =
        ∑ j ∈ I.1.attach, term j := Finset.sum_congr rfl fun j _ ↦ by
      rw [coneH_of_notMem hn m _ _ (fun h ↦ h0 (Finset.mem_of_mem_erase h))]
    rw [ha₀, hbij, hfirst, Finset.sum_neg_distrib]; ring
private theorem finrank_simplicialCochain (n k : ℕ) : Module.finrank ℂ (SimplicialCochain n k) =
    n.choose k := by
  rw [Module.finrank_pi]; let e : SubsetsOfCard n k ≃ {I : Finset (Fin n) // I ∈ (Finset.univ :
    Finset (Fin n)).powersetCard k} := ⟨fun I ↦ ⟨I.1, Finset.mem_powersetCard_univ.mpr I.2⟩, fun I
    ↦ ⟨I.1, Finset.mem_powersetCard_univ.mp I.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩; rw
    [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]
private theorem entanglementCohomology_mk_eq_mk_iff {n : ℕ} {ρ : FullOp (QubitSubsys n)} {k : ℕ}
    {ω₁ ω₂ : ClosedFormSubmodule ρ k} : (Submodule.Quotient.mk ω₁ : EntanglementCohomology ρ k) =
    Submodule.Quotient.mk ω₂ ↔ ω₁.1 - ω₂.1 ∈ ExactFormSubmodule ρ k := by
  rw [Submodule.Quotient.eq, Submodule.mem_comap, Submodule.coe_subtype, AddSubgroupClass.coe_sub]
private def equivFromEntanglementCohomology {n k : ℕ} {ρ : FullOp (QubitSubsys n)} {V : Type*}
    [AddCommGroup V] [Module ℂ V] (F : EntanglementForm ρ k →ₗ[ℂ] V) (G : V → ClosedFormSubmodule
    ρ k) (hF : ∀ ω ∈ ExactFormSubmodule ρ k, F ω = 0) (hFG : ∀ v : V, F (G v).1 = v) (hGF : ∀ x :
    ClosedFormSubmodule ρ k, x.1 - (G (F x.1)).1 ∈ ExactFormSubmodule ρ k) :
    EntanglementCohomology ρ k ≃ₗ[ℂ] V where
  toFun := Quotient.lift (fun x : ClosedFormSubmodule ρ k ↦ F x.1) fun a b hab ↦ by
    have h0 := hF _ (entanglementCohomology_mk_eq_mk_iff.mp (Quotient.sound hab)); rwa [map_sub,
      sub_eq_zero] at h0
  map_add' q₁ q₂ := Quotient.inductionOn₂' q₁ q₂ fun a b ↦ map_add F a.1 b.1
  map_smul' c q := Quotient.inductionOn' q fun a ↦ map_smul F c a.1
  invFun v := Submodule.Quotient.mk (G v)
  left_inv q := Quotient.inductionOn' q fun x ↦
    (entanglementCohomology_mk_eq_mk_iff.mpr (hGF x)).symm
  right_inv v := hFG v
private theorem eq_simplicialDiff_of_ker {n m : ℕ} (hn : 1 ≤ n) {f : SimplicialCochain n (m + 1)}
    (hf : simplicialDiff n (m + 1) f = 0) : ∃ h : SimplicialCochain n m, simplicialDiff n m h = f
    := by
  refine ⟨coneH hn m f, ?_⟩; have h := simplicial_homotopy_id hn m f
  have hzero : coneH hn (m + 1) 0 = 0 := funext fun J ↦ by dsimp [coneH]; split_ifs <;> rfl
  rwa [hf, hzero, add_zero] at h
private theorem mkGhzForm_mem_exactFormSubmodule_succ {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n - 2)
    {f₀ f₁ : SimplicialCochain n (m + 1)} (hf₀ : ∃ h, simplicialDiff n m h = f₀) (hf₁ : ∃ h,
    simplicialDiff n m h = f₁) : mkGhzForm (by omega) (by omega) f₀ f₁ 0 0 ∈ ExactFormSubmodule
    (ghzRho n) (m + 1) := by
  rcases hf₀ with ⟨h₀, rfl⟩; rcases hf₁ with ⟨h₁, rfl⟩; have hm_ne : (m : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega); rw [mem_exactFormSubmodule_succ_iff]
  refine ⟨mkGhzForm hm1 (by omega) ((m : ℂ)⁻¹ • h₀) ((m : ℂ)⁻¹ • h₁) 0 0, ?_⟩
  rw [entanglementDiff_mkGhzForm hm1 hmn, map_smul, map_smul, smul_smul, smul_smul,
    mul_inv_cancel₀ hm_ne, one_smul, one_smul]
private def ghzCohomologyEquivMid {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n - 2) :
    EntanglementCohomology (ghzRho n) k ≃ₗ[ℂ] SimplicialCochain n k × SimplicialCochain n k := by
  have hk1 : 1 ≤ k := (by omega); have hkn1 : k ≤ n - 1 := (by omega); let F := (ghzCoord hk1 hkn1
    0 1).prod (ghzCoord hk1 hkn1 1 0)
  let G (p : SimplicialCochain n k × SimplicialCochain n k) : ClosedFormSubmodule (ghzRho n) k :=
    ⟨mkGhzForm hk1 hkn1 0 0 p.1 p.2, by simp [mem_closedFormSubmodule_iff,
      entanglementDiff_mkGhzForm hk1 hkn, mkGhzForm_eq_zero_iff]⟩
  refine equivFromEntanglementCohomology F G ?_ (fun p ↦ by simp [F, G]) ?_
  · intro ω hω; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rcases mem_exactFormSubmodule_succ_iff.mp hω with ⟨ζ, rfl⟩; rw [eq_mkGhzForm
      (by omega : 1 ≤ m) (by omega) ζ, entanglementDiff_mkGhzForm (by omega) (by omega)]; simp [F]
  · intro x; obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hxclosed := mem_closedFormSubmodule_iff.mp x.2; rw [eq_mkGhzForm hk1 hkn1 x.1,
      entanglementDiff_mkGhzForm hk1 hkn, mkGhzForm_eq_zero_iff] at hxclosed; have hne_c : ((m + 1
      : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show x.1 - (G (F x.1)).1 = mkGhzForm hk1 hkn1 (ghzCoord hk1 hkn1 0 0 x.1)
      (ghzCoord hk1 hkn1 1 1 x.1) 0 0 by
      dsimp only [G, F]; conv_lhs => enter [1]; rw [eq_mkGhzForm hk1 hkn1 x.1]
      rw [mkGhzForm_sub]; simp]
    exact mkGhzForm_mem_exactFormSubmodule_succ (by omega) (by omega)
      (eq_simplicialDiff_of_ker (by omega) ((smul_eq_zero.mp hxclosed.1).resolve_left hne_c))
      (eq_simplicialDiff_of_ker (by omega) ((smul_eq_zero.mp hxclosed.2.1).resolve_left hne_c))
private theorem simplicialDiff_zero_apply {n : ℕ} (h : SimplicialCochain n 0) (J : SubsetsOfCard n
    1) : simplicialDiff n 0 h J = h ⟨∅, Finset.card_empty⟩ := by
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp J.2; change ∑ j ∈ J.1.attach, _ = _; rw
    [Finset.sum_eq_single_of_mem ⟨u, hu ▸ Finset.mem_singleton_self u⟩ (Finset.mem_attach _ _)]
  · have her : J.1.erase u = ∅ := (by rw [hu, Finset.erase_singleton]); rw [congrArg (shuffleSign
      {u}) her, shuffleSign_empty_right, Int.cast_one, one_mul]; exact congrArg h (Subtype.ext
      her)
  · intro j _ hjne; exact (hjne (Subtype.ext (Finset.mem_singleton.mp (hu ▸ j.2)))).elim
private theorem simplicialDiff_one_const {n : ℕ} (c : ℂ) : simplicialDiff n 1 (fun _ ↦ c) = 0 := by
  funext I'; obtain ⟨a, b, hab, hI'⟩ := Finset.card_eq_two.mp I'.2
  have hatt : I'.1.attach = {⟨a, hI' ▸ Finset.mem_insert_self a {b}⟩,
      ⟨b, hI' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩} := by
    ext y; simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
      true_iff]; simpa [hI'] using y.2
  have hera : I'.1.erase a = {b} := by rw [hI', Finset.erase_insert (by simp [hab])]
  have herb : I'.1.erase b = {a} := by ext y; simp [hI']; grind
  change ∑ j ∈ I'.1.attach, (shuffleSign {j.1} (I'.1.erase j.1) : ℂ) * c = 0
  rw [hatt, Finset.sum_pair fun h ↦ hab (Subtype.mk.inj h), congrArg (shuffleSign {a}) hera,
    congrArg (shuffleSign {b}) herb, shuffleSign_singleton_swap hab, Int.cast_neg]; ring
private theorem coboundaryZero_ghzState_eq_mkGhzForm {n : ℕ} (hn : 2 ≤ n) (c : ℂ) : coboundaryZero
    (ghzRho n) c = mkGhzForm le_rfl (by omega) (fun _ ↦ c) (fun _ ↦ c) 0 0 :=
  ghzForm_ext le_rfl (by omega) fun I a b ↦ by
    have hI1 : 1 ≤ I.1.card := (by omega); rw [ghzFormEquiv_apply, coboundaryZero_coe,
      reducedSupportProj_ghzState hI1 (by omega), ← ghzBasisOp_diag_eq, Matrix.smul_apply,
      Matrix.add_apply, ghzBasisOp_apply, ghzBasisOp_apply, smul_eq_mul]; fin_cases a <;>
      fin_cases b <;> simp [const_subsysIdx_eq_iff hI1]
private def ghzCohomologyEquivOne {n : ℕ} (hn : 3 ≤ n) : EntanglementCohomology (ghzRho n) 1 ≃ₗ[ℂ]
    ℂ × (SimplicialCochain n 1 × SimplicialCochain n 1) := by
  have hn1 : 1 ≤ n := (by omega); have hkn1 : 1 ≤ n - 1 := (by omega); have hkn2 : 1 ≤ n - 2 :=
    (by omega); let s₀ : SubsetsOfCard n 1 := ⟨{⟨0, hn1⟩}, Finset.card_singleton _⟩; let F :=
    (((LinearMap.proj s₀).comp (ghzCoord le_rfl hkn1 0 0 - ghzCoord le_rfl hkn1 1 1)).prod
    ((ghzCoord le_rfl hkn1 0 1).prod (ghzCoord le_rfl hkn1 1 0)))
  let G (v : ℂ × (SimplicialCochain n 1 × SimplicialCochain n 1)) :
      ClosedFormSubmodule (ghzRho n) 1 :=
    ⟨mkGhzForm le_rfl hkn1 (fun _ ↦ v.1) 0 v.2.1 v.2.2, by
      rw [mem_closedFormSubmodule_iff, entanglementDiff_mkGhzForm le_rfl hkn2,
        simplicialDiff_one_const, map_zero, smul_zero, (mkGhzForm_eq_zero_iff _ _ _ _ _ _).mpr ⟨rfl,
        rfl, rfl, rfl⟩]⟩
  have hrange : ExactFormSubmodule (ghzRho n) 1 = LinearMap.range (coboundaryZero (ghzRho n)) := by
    rw [exactFormSubmodule_succ, ← LinearMap.range_comp_of_range_eq_top _ (LinearEquiv.range
      (entanglementFormZeroEquiv (isNormalizedState_ghzState
      hn1).isDensityMatrix_pureDensityMatrix)),
      entanglementDiff_zero_comp_entanglementFormZeroEquiv]
  have hconst (g : SimplicialCochain n 1) (hg : simplicialDiff n 1 g = 0) (I) : g I = g s₀ := by
    obtain ⟨h, rfl⟩ := eq_simplicialDiff_of_ker hn1 hg; rw [simplicialDiff_zero_apply h I,
      simplicialDiff_zero_apply h s₀]
  refine equivFromEntanglementCohomology F G ?_ (fun ⟨_, _, _⟩ ↦ by simp [F, G]) ?_
  · intro ω hω; rw [hrange] at hω; rcases LinearMap.mem_range.mp hω with ⟨c, rfl⟩; rw
      [coboundaryZero_ghzState_eq_mkGhzForm (by omega) c]; simp [F]
  · intro x; have hxclosed := mem_closedFormSubmodule_iff.mp x.2; rw [eq_mkGhzForm le_rfl hkn1
      x.1, entanglementDiff_mkGhzForm le_rfl hkn2, Nat.cast_one, one_smul, one_smul,
      mkGhzForm_eq_zero_iff] at hxclosed
    rw [hrange, LinearMap.mem_range]; refine ⟨ghzCoord le_rfl hkn1 1 1 x.1 s₀, ?_⟩
    rw [coboundaryZero_ghzState_eq_mkGhzForm (by omega)]; dsimp only [G, F]
    conv_rhs => enter [1]; rw [eq_mkGhzForm le_rfl hkn1 x.1]
    rw [mkGhzForm_sub]; congr 1
    · funext I; rw [Pi.sub_apply, hconst (ghzCoord le_rfl hkn1 0 0 x.1) hxclosed.1 I]; simp
    · funext I; rw [Pi.sub_apply, hconst (ghzCoord le_rfl hkn1 1 1 x.1) hxclosed.2.1 I]; simp
    · simp
    · simp
private abbrev ghzTopUniv (m : ℕ) : SubsetsOfCard (m + 3) (m + 3) := ⟨Finset.univ, by simp⟩
private def ghzAug (m : ℕ) : SimplicialCochain (m + 3) (m + 2) →ₗ[ℂ] ℂ :=
  (LinearMap.proj (ghzTopUniv m)).comp (simplicialDiff (m + 3) (m + 2))
private def ghzTopIndicator (m : ℕ) : SimplicialCochain (m + 3) (m + 2) := fun I ↦
  if I.1 = Finset.univ.erase 0 then 1 else 0
private theorem ghzAug_indicator (m : ℕ) : ghzAug m (ghzTopIndicator m) = 1 := by
  have hn1 : 1 ≤ m + 3 := by omega
  change ∑ j ∈ (ghzTopUniv m).1.attach, _ = 1
  rw [Finset.sum_eq_single_of_mem ⟨0, Finset.mem_univ 0⟩ (Finset.mem_attach _ _)]
  · rw [show (0 : Fin (m + 3)) = ⟨0, hn1⟩ from rfl, shuffleSign_zero_singleton hn1, Int.cast_one,
      one_mul]; simp [ghzTopIndicator]
  · intro j _ hjne; have hne : (ghzTopUniv m).1.erase j.1 ≠ Finset.univ.erase 0 := fun h ↦
      Finset.notMem_erase 0 Finset.univ (h ▸ Finset.mem_erase.mpr
        ⟨fun h0 ↦ hjne (Subtype.ext h0.symm), Finset.mem_univ 0⟩)
    simp [ghzTopIndicator, hne]
private theorem eq_simplicialDiff_of_ghzAug_eq_zero {m : ℕ}
    {f : SimplicialCochain (m + 3) (m + 2)} (hf : ghzAug m f = 0) :
    ∃ h : SimplicialCochain (m + 3) (m + 1), simplicialDiff (m + 3) (m + 1) h = f := by
  have hn1 : 1 ≤ m + 3 := by omega
  refine ⟨coneH hn1 (m + 1) f, ?_⟩; have h := simplicial_homotopy_id hn1 (m + 1) f
  have hzero : coneH hn1 (m + 2) (simplicialDiff (m + 3) (m + 2) f) = 0 := funext fun I ↦ by
    by_cases h0 : (⟨0, hn1⟩ : Fin (m + 3)) ∈ I.1
    · exact coneH_of_mem hn1 (m + 2) _ I h0
    · rw [coneH_of_notMem hn1 (m + 2) _ I h0, show (⟨insert ⟨0, hn1⟩ I.1, _⟩ :
        SubsetsOfCard (m + 3) (m + 3)) = ghzTopUniv m from Subtype.ext (Finset.eq_univ_of_card _
          (by rw [Finset.card_insert_of_notMem h0, I.2, Fintype.card_fin]))]; exact hf
  rwa [hzero, add_zero] at h
private def ghzUnivKet (n : ℕ) : SubsysState (QubitSubsys n) Finset.univ := fun u ↦ ghzState n
  (fullIdxEquivSubsysUniv.symm u)
private theorem reducedSupportProj_ghzState_univ {n : ℕ} (hn : 1 ≤ n) : reducedSupportProj (ghzRho
    n) Finset.univ = pureDensityMatrix (ghzUnivKet n) := by
  have hρ : reducedDensity (ghzRho n) Finset.univ = pureDensityMatrix (ghzUnivKet n) := by
    rw [reducedDensity_pureDensityMatrix_eq_mul_conjTranspose]; ext x y; let z₀ : SubsysIdx
      (QubitSubsys n) (Finset.univ : Finset (Fin n))ᶜ := fun i ↦ (Finset.mem_compl.mp i.2
      (Finset.mem_univ i.1)).elim; rw [Matrix.mul_apply, Finset.sum_eq_single_of_mem z₀
      (Finset.mem_univ _) (fun z _ hz ↦ (hz (funext fun i ↦ (Finset.mem_compl.mp i.2
      (Finset.mem_univ i.1)).elim)).elim), conjTranspose_apply, stateCutMatrix_apply,
      stateCutMatrix_apply, pureDensityMatrix_apply]
    have hsplit (u : SubsysIdx (QubitSubsys n) Finset.univ) :
        (subsysSplit (Finset.univ : Finset (Fin n))).symm (u, z₀) =
          fullIdxEquivSubsysUniv.symm u := by ext j; simp [subsysSplit_symm_apply]; rfl
    rw [hsplit x, hsplit y]; rfl
  have hnorm : IsNormalizedState (ghzUnivKet n) := by
    rw [isNormalizedState_iff_dotProduct]; dsimp only [dotProduct, Pi.star_apply, ghzUnivKet]; rw
      [Equiv.sum_comp fullIdxEquivSubsysUniv.symm (fun w ↦ star (ghzState n w) * ghzState n w)];
      exact isNormalizedState_iff_dotProduct.mp (isNormalizedState_ghzState hn)
  rw [reducedSupportProj_def, hρ, hnorm.supportProj_pureDensityMatrix]
private theorem pureDensityMatrix_ghzUnivKet_mul_self_right {n : ℕ} (M : SubsysOp (QubitSubsys n)
    Finset.univ) : pureDensityMatrix (ghzUnivKet n) * M * pureDensityMatrix (ghzUnivKet n) = ((2⁻¹
    : ℂ) * (M (fun _ ↦ 0) (fun _ ↦ 0) + M (fun _ ↦ 0) (fun _ ↦ 1) + M (fun _ ↦ 1) (fun _ ↦ 0) + M
    (fun _ ↦ 1) (fun _ ↦ 1))) • pureDensityMatrix (ghzUnivKet n) := by
  have hscalar (ψ : SubsysState (QubitSubsys n) Finset.univ) : pureDensityMatrix ψ * M *
      pureDensityMatrix ψ = (∑ u, ∑ v, star (ψ u) * M u v * ψ v) • pureDensityMatrix ψ := by
    ext x y; simp only [Matrix.mul_apply, pureDensityMatrix_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hscalar]; congr 1
  have hket (u : SubsysIdx (QubitSubsys n) Finset.univ) : ghzUnivKet n u = ((Real.sqrt 2 : ℂ))⁻¹ *
      ((if u = (fun _ ↦ 0) then 1 else 0) + (if u = (fun _ ↦ 1) then 1 else 0)) := by
    dsimp only [ghzUnivKet]; rw [ghzState_apply, ketAllZero_apply, ketAllOne_apply,
      if_congr fullIdxEquivSubsysUniv.symm_apply_eq rfl rfl,
      if_congr fullIdxEquivSubsysUniv.symm_apply_eq rfl rfl]; rfl
  have hsum (g : SubsysIdx (QubitSubsys n) Finset.univ → ℂ) : (∑ w, g w * ghzUnivKet n w) =
      ((Real.sqrt 2 : ℂ))⁻¹ * (g (fun _ ↦ 0) + g (fun _ ↦ 1)) := by
    have hw (w) : g w * ghzUnivKet n w = (if w = (fun _ ↦ 0) then ((Real.sqrt 2 : ℂ))⁻¹ * g w else
        0) + (if w = (fun _ ↦ 1) then ((Real.sqrt 2 : ℂ))⁻¹ * g w else 0) := by
      rw [hket w]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun w _ ↦ hw w, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _),
      mul_add]
  have hreal (u) : star (ghzUnivKet n u) = ghzUnivKet n u := by
    rw [hket u]; simp only [Complex.star_def, map_mul, map_add, map_inv₀, Complex.conj_ofReal]
    congr 1; split_ifs <;> simp
  have hrow (u) : (∑ v, star (ghzUnivKet n u) * M u v * ghzUnivKet n v) = (((Real.sqrt 2 : ℂ))⁻¹ *
      (M u (fun _ ↦ 0) + M u (fun _ ↦ 1))) * ghzUnivKet n u := by
    rw [hsum (fun v ↦ star (ghzUnivKet n u) * M u v), hreal u]; ring
  rw [Finset.sum_congr rfl fun u _ ↦ hrow u, hsum (fun u ↦ ((Real.sqrt 2 : ℂ))⁻¹ * (M u (fun _ ↦
    0) + M u (fun _ ↦ 1)))]
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  linear_combination (M (fun _ ↦ 0) (fun _ ↦ 0) + M (fun _ ↦ 0) (fun _ ↦ 1) + M (fun _ ↦ 1) (fun _
    ↦ 0) + M (fun _ ↦ 1) (fun _ ↦ 1)) * hsq
private theorem entanglementDiff_top_ghzState_eq_zero_iff {m : ℕ} (ω : EntanglementForm (ghzRho (m
    + 3)) (m + 2)) : entanglementDiff (ghzRho (m + 3)) (m + 2) ω = 0 ↔ ghzAug m (ghzCoord
    (by omega) le_rfl 0 0 ω) + ghzAug m (ghzCoord (by omega) le_rfl 1 1 ω) = 0 := by
  have hn1 : 1 ≤ m + 3 := (by omega); let ρ := ghzRho (m + 3); have huniq (U : SubsetsOfCard (m +
    3) (m + 3)) : U = ghzTopUniv m := Subtype.ext (Finset.eq_univ_of_card U.1
    (by rw [U.2, Fintype.card_fin])); let M : SubsysOp (QubitSubsys (m + 3)) Finset.univ := ∑ j ∈
    (ghzTopUniv m).1.attach, wedgeTensor {j.1} ((ghzTopUniv m).1.erase j.1) (ghzTopUniv m).1 1
    (ω.1 ⟨(ghzTopUniv m).1.erase j.1, card_erase_of_mem_of_card_eq (ghzTopUniv m).2 j.2⟩); have
    hproj := reducedSupportProj_ghzState_univ hn1
  have hM (a b : Fin 2) : M (fun _ ↦ a) (fun _ ↦ b) = if a = b then ghzAug m (ghzCoord (by omega)
      le_rfl a a ω) else 0 := by
    dsimp only [M]; rw [Matrix.sum_apply]; simp_rw [fun j : {x // x ∈ (ghzTopUniv m).1} ↦
      wedgeTensor_singleton_erase_const_apply j.2 (ω.1 ⟨(ghzTopUniv m).1.erase j.1,
      card_erase_of_mem_of_card_eq (ghzTopUniv m).2 j.2⟩) a b]
    split_ifs with hab; · rfl
    · simp
  have hlhs : (entanglementDiff ρ (m + 2) ω).1 (ghzTopUniv m) = (((max (m + 2) 1 : ℕ) : ℂ) * 2⁻¹ *
      (ghzAug m (ghzCoord (by omega) le_rfl 0 0 ω) + ghzAug m (ghzCoord (by omega) le_rfl 1 1 ω)))
      • pureDensityMatrix (ghzUnivKet (m + 3)) := by
    rw [entanglementDiff_coe]; change restrictOp (reducedDensity ρ Finset.univ) (((max (m + 2) 1 :
      ℕ) : ℂ) • M) = _
    rw [restrictOp_smul, restrictOp_def, ← reducedSupportProj_def ρ Finset.univ, hproj,
      pureDensityMatrix_ghzUnivKet_mul_self_right M, smul_smul, hM 0 0, hM 0 1, hM 1 0, hM 1 1,
      ite_eq_left rfl, ite_eq_right Fin.zero_ne_one, ite_eq_right Fin.zero_ne_one.symm,
      ite_eq_left rfl]; congr 1; ring
  have hρ_ne : pureDensityMatrix (ghzUnivKet (m + 3)) ≠ 0 :=
    hproj ▸ (isNormalizedState_ghzState hn1).reducedSupportProj_ne_zero Finset.univ
  have hc_ne : ((max (m + 2) 1 : ℕ) : ℂ) * 2⁻¹ ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr
    (by omega)) (by norm_num)
  rw [show (entanglementDiff ρ (m + 2) ω = 0) ↔ (entanglementDiff ρ (m + 2) ω).1 (ghzTopUniv m) = 0
    from ⟨fun h ↦ by simp [h], fun h ↦ EntanglementForm.ext fun U ↦ by rw [huniq U]; exact h⟩,
    hlhs, smul_eq_zero]
  exact ⟨fun h ↦ mul_eq_zero.mp (h.resolve_right hρ_ne) |>.resolve_left hc_ne, fun h ↦ Or.inl
    (by rw [h, mul_zero])⟩
private theorem ghzAug_simplicialDiff_eq_zero {m : ℕ} (h : SimplicialCochain (m + 3) (m + 1)) :
    ghzAug m (simplicialDiff (m + 3) (m + 1) h) = 0 := by
  have hdd := entanglementDiff_entanglementDiff (posSemidef_pureDensityMatrix (ghzState (m + 3)))
    (m + 1) (mkGhzForm (by omega : 1 ≤ m + 1) (by omega : m + 1 ≤ m + 3 - 1) h 0 0 0); rw
    [entanglementDiff_mkGhzForm (by omega) (by omega), map_zero, smul_zero,
    entanglementDiff_top_ghzState_eq_zero_iff] at hdd; simp only [ghzCoord_mkGhzForm, map_zero,
    add_zero, map_smul, smul_eq_mul, mul_eq_zero] at hdd; exact hdd.resolve_left
    (Nat.cast_ne_zero.mpr (by omega))
private def ghzCohomologyEquivTop (m : ℕ) : EntanglementCohomology (ghzRho (m + 3)) (m + 2) ≃ₗ[ℂ]
    ℂ × (SimplicialCochain (m + 3) (m + 2) × SimplicialCochain (m + 3) (m + 2)) := by
  have hk1 : 1 ≤ m + 2 := (by omega); let F := ((ghzAug m).comp (ghzCoord hk1 le_rfl 0 0)).prod
    ((ghzCoord hk1 le_rfl 0 1).prod (ghzCoord hk1 le_rfl 1 0))
  let G (v : ℂ × (SimplicialCochain (m + 3) (m + 2) × SimplicialCochain (m + 3) (m + 2))) :
      ClosedFormSubmodule (ghzRho (m + 3)) (m + 2) :=
    ⟨mkGhzForm hk1 le_rfl (v.1 • ghzTopIndicator m) ((-v.1) • ghzTopIndicator m) v.2.1 v.2.2, by
      simp [mem_closedFormSubmodule_iff, entanglementDiff_top_ghzState_eq_zero_iff,
        ghzAug_indicator]⟩
  refine equivFromEntanglementCohomology F G ?_
    (fun ⟨_, _, _⟩ ↦ by simp [F, G, ghzAug_indicator]) ?_
  · intro ω hω; rcases mem_exactFormSubmodule_succ_iff.mp hω with ⟨ζ, rfl⟩; rw [eq_mkGhzForm
      (by omega : 1 ≤ m + 1) (by omega) ζ, entanglementDiff_mkGhzForm (by omega) (by omega)]; simp
      [F, ghzAug_simplicialDiff_eq_zero]
  · intro x; let f₀ := ghzCoord hk1 le_rfl 0 0 x.1; let f₁ := ghzCoord hk1 le_rfl 1 1 x.1; have
      hxsum := (entanglementDiff_top_ghzState_eq_zero_iff x.1).mp (mem_closedFormSubmodule_iff.mp
      x.2); have haug₀ : ghzAug m (f₀ - ghzAug m f₀ • ghzTopIndicator m) = 0 :=
      (by rw [map_sub, map_smul, ghzAug_indicator, smul_eq_mul, mul_one, sub_self]); have haug₁ :
      ghzAug m (f₁ - (-ghzAug m f₀) • ghzTopIndicator m) = 0 :=
      (by rw [map_sub, map_smul, ghzAug_indicator, smul_eq_mul, mul_one]; linear_combination hxsum)
    rw [show x.1 - (G (F x.1)).1 = mkGhzForm hk1 le_rfl (f₀ - ghzAug m f₀ • ghzTopIndicator m)
      (f₁ - (-ghzAug m f₀) • ghzTopIndicator m) 0 0 by
      dsimp only [G, F]; conv_lhs => enter [1]; rw [eq_mkGhzForm hk1 le_rfl x.1]
      rw [mkGhzForm_sub]; simp [f₀, f₁]]
    exact mkGhzForm_mem_exactFormSubmodule_succ (by omega) (by omega)
      (eq_simplicialDiff_of_ghzAug_eq_zero haug₀) (eq_simplicialDiff_of_ghzAug_eq_zero haug₁)
/-- For the bipartite ($n = 2$) GHZ state (Bell state), $\dim_{\mathbb{C}}
H^1(\rho_{\mathrm{GHZ}_2}) = 6$. -/
theorem finrank_entanglementCohomology_ghzState_two : Module.finrank ℂ (EntanglementCohomology
    (pureDensityMatrix (ghzState 2)) 1) = 6 := by
  rw [bipartite_finrank_entanglementCohomology_one (isNormalizedState_ghzState (by decide)),
    schmidtRank_ghzState (n := 2) (I := {0}) (by simp) (by simp)]; norm_num
/-- **Closed-Form Entanglement Cohomology Dimensions of $\ket{\mathrm{GHZ}_n}$**: for all $3 \le
n$ and $1 \le k \le n - 1$, $\dim_{\mathbb{C}} H^k(\ket{\mathrm{GHZ}_n}\bra{\mathrm{GHZ}_n}) = 2n
+ 1$ when $k = 1$ or $k = n - 1$, and $2 \binom{n}{k}$ when $2 \le k \le n - 2$. -/
theorem finrank_entanglementCohomology_ghzState {n : ℕ} (hn : 3 ≤ n) {k : ℕ} (hk1 : 1 ≤ k) (hkn :
    k ≤ n - 1) : Module.finrank ℂ (EntanglementCohomology (pureDensityMatrix (ghzState n)) k) = if
    k = 1 ∨ k = n - 1 then 2 * n + 1 else 2 * n.choose k := by
  by_cases hk_one : k = 1
  · subst hk_one; simp only [true_or, ↓reduceIte]; rw [(ghzCohomologyEquivOne hn).finrank_eq,
      Module.finrank_prod, Module.finrank_prod, Module.finrank_self, finrank_simplicialCochain,
      Nat.choose_one_right]; omega
  · by_cases hk_top : k = n - 1
    · subst hk_top; simp only [or_true, ↓reduceIte]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      change Module.finrank ℂ (EntanglementCohomology (ghzRho (m + 3)) (m + 2)) = 2 * (m + 3) + 1
      rw [(ghzCohomologyEquivTop m).finrank_eq, Module.finrank_prod, Module.finrank_prod,
        Module.finrank_self, finrank_simplicialCochain, ← Nat.choose_symm
          (by omega : m + 2 ≤ m + 3), (by omega : m + 3 - (m + 2) = 1), Nat.choose_one_right]; omega
    · simp only [hk_one, hk_top, or_self, ↓reduceIte]; rw [(ghzCohomologyEquivMid (n := n) (k :=
        k) (by omega) (by omega)).finrank_eq, Module.finrank_prod, finrank_simplicialCochain];
        omega
end GhzCohomologyDimensions

/-! ### 4. Explicit Poincaré Polynomials of Generalized GHZ States -/
section GhzPoincarePolynomials
private theorem poincarePolynomial_ghzState_eq_sum {n : ℕ} (hn : 3 ≤ n) : poincarePolynomial
    (pureDensityMatrix (ghzState n)) = ∑ k ∈ Finset.Icc 1 (n - 1), ((if k = 1 ∨ k = n - 1 then 2 *
    n + 1 else 2 * n.choose k : ℕ) : Polynomial ℕ) * Polynomial.X ^ (k - 1) := by
  rw [poincarePolynomial_eq_sum_X_pow]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_Icc.mp hk with ⟨hk1, hkn⟩; rw [finrank_entanglementCohomology_ghzState hn hk1
    hkn]
/-- Explicit Poincaré polynomial $P_0(X) = 6$ of `ghzState 2`. -/
theorem poincarePolynomial_ghzState_two :
    poincarePolynomial (pureDensityMatrix (ghzState 2)) = 6 := by
  rw [poincarePolynomial_eq_sum_X_pow, (by decide : Finset.Icc 1 1 = {1}), Finset.sum_singleton,
    finrank_entanglementCohomology_ghzState_two]; simp
/-- Explicit Poincaré polynomial $P_1(X) = 7 + 7X$ of `ghzState 3`. -/
theorem poincarePolynomial_ghzState_three : poincarePolynomial (pureDensityMatrix (ghzState 3)) =
    7 + 7 * Polynomial.X := by
  rw [poincarePolynomial_ghzState_eq_sum (by decide), (by decide : Finset.Icc 1 2 = {1, 2}),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp
/-- Explicit Poincaré polynomial $P_2(X) = 9 + 12X + 9X^2$ of `ghzState 4`. -/
theorem poincarePolynomial_ghzState_four : poincarePolynomial (pureDensityMatrix (ghzState 4)) =
    9 + 12 * Polynomial.X + 9 * Polynomial.X ^ 2 := by
  rw [poincarePolynomial_ghzState_eq_sum (by decide), (by decide : Finset.Icc 1 3 = {1, 2, 3}),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)]
  simp [(by decide : Nat.choose 4 2 = 6), ← add_assoc]
/-- Explicit Poincaré polynomial $P_3(X) = 11 + 20X + 20X^2 + 11X^3$ of `ghzState 5`. -/
theorem poincarePolynomial_ghzState_five : poincarePolynomial (pureDensityMatrix (ghzState 5)) =
    11 + 20 * Polynomial.X + 20 * Polynomial.X ^ 2 + 11 * Polynomial.X ^ 3 := by
  rw [poincarePolynomial_ghzState_eq_sum (by decide), (by decide : Finset.Icc 1 4 = {1, 2, 3, 4}),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)]
  simp [(by decide : Nat.choose 5 2 = 10), (by decide : Nat.choose 5 3 = 10), ← add_assoc]
/-- Explicit Poincaré polynomial $P_4(X) = 13 + 30X + 40X^2 + 30X^3 + 13X^4$ of `ghzState 6`. -/
theorem poincarePolynomial_ghzState_six : poincarePolynomial (pureDensityMatrix (ghzState 6)) =
    13 + 30 * Polynomial.X + 40 * Polynomial.X ^ 2 + 30 * Polynomial.X ^ 3 +
      13 * Polynomial.X ^ 4 := by
  rw [poincarePolynomial_ghzState_eq_sum (by decide),
    (by decide : Finset.Icc 1 5 = {1, 2, 3, 4, 5}), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (4 : ℕ) ≠ 5)]
  simp [(by decide : Nat.choose 6 2 = 15), (by decide : Nat.choose 6 3 = 20),
    (by decide : Nat.choose 6 4 = 15), ← add_assoc]
end GhzPoincarePolynomials
end Papers.arxiv_2410_12529
