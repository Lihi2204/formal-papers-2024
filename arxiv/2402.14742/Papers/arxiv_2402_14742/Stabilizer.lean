module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentino Smaldore, Corrado Zanella,
   Ferdinando Zullo, "New scattered linearized quadrinomials", arXiv:2402.14742,
   https://arxiv.org/abs/2402.14742, DOI: https://doi.org/10.1016/j.laa.2024.08.012. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14742.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank

import Papers.arxiv_2402_14742.PartiallyScattered
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Tactic.FinCases
import PaperLib.Data.Nat.PowGcd
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Section 3: Graph Stabilizers of $\varphi_{m,\sigma}$ (`arXiv:2402.14742`)

Formalizes Section 3 (`\label{sec:stabil}`, `main.tex` lines 495–623) of Smaldore, Zanella, and
Zullo, *"New scattered linearized quadrinomials"* (`arXiv:2402.14742v5`): Proposition 3.1,
Theorem 3.2, and Remarks 3.3 and 3.4.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2402_14742

/-! ### 1. Matrix Templates and Frobenius Helpers -/

section MatrixTemplates

/-- The $2 \times 2$ stabilizer matrix $\begin{pmatrix} a & b \\ 4 m b^\sigma & a^\sigma
\end{pmatrix}$ over $E$, where $\sigma = |F|^J$ (`main.tex`, line 527). -/
noncomputable def stabilizerMatrix (F E : Type*) [CommRing E] (J : ℕ) (m a b : E) :
    Matrix (Fin 2) (Fin 2) E :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b
    | 1, 0 => 4 * m * b ^ (Nat.card F ^ J) | 1, 1 => a ^ (Nat.card F ^ J)

/-- Definitional unfolding of `stabilizerMatrix`. -/
theorem stabilizerMatrix_def (F E : Type*) [CommRing E] (J : ℕ) (m a b : E) :
    stabilizerMatrix F E J m a b = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => b
      | 1, 0 => 4 * m * b ^ (Nat.card F ^ J) | 1, 1 => a ^ (Nat.card F ^ J) := by rfl

/-- `(0, 0)` entry of `stabilizerMatrix`. -/
@[simp] theorem stabilizerMatrix_zero_zero (F E : Type*) [CommRing E] (J : ℕ) (m a b : E) :
    stabilizerMatrix F E J m a b 0 0 = a := by rfl

/-- `(0, 1)` entry of `stabilizerMatrix`. -/
@[simp] theorem stabilizerMatrix_zero_one (F E : Type*) [CommRing E] (J : ℕ) (m a b : E) :
    stabilizerMatrix F E J m a b 0 1 = b := by rfl

/-- `(1, 0)` entry of `stabilizerMatrix`. -/
@[simp] theorem stabilizerMatrix_one_zero (F E : Type*) [CommRing E] (J : ℕ) (m a b : E) :
    stabilizerMatrix F E J m a b 1 0 = 4 * m * b ^ (Nat.card F ^ J) := by rfl

/-- `(1, 1)` entry of `stabilizerMatrix`. -/
@[simp] theorem stabilizerMatrix_one_one (F E : Type*) [CommRing E] (J : ℕ) (m a b : E) :
    stabilizerMatrix F E J m a b 1 1 = a ^ (Nat.card F ^ J) := by rfl

/-- The $E$-linear endomorphism of $E \times E$ defined by a $2 \times 2$ matrix $A$. -/
def matrixProdLin {E : Type*} [CommRing E] (A : Matrix (Fin 2) (Fin 2) E) :
    E × E →ₗ[E] E × E where
  toFun := LinearMap.semilinearVecMap A 1
  map_add' := LinearMap.semilinearVecMap_add A 1
  map_smul' c p := by
    ext <;> simp only [LinearMap.semilinearVecMap_fst, LinearMap.semilinearVecMap_snd,
      RingAut.one_apply, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Definitional unfolding of `matrixProdLin`. -/
theorem matrixProdLin_def {E : Type*} [CommRing E] (A : Matrix (Fin 2) (Fin 2) E) :
    (matrixProdLin A : E × E → E × E) = LinearMap.semilinearVecMap A 1 := by rfl

/-- Pointwise evaluation of `matrixProdLin`. -/
@[simp] theorem matrixProdLin_apply {E : Type*} [CommRing E] (A : Matrix (Fin 2) (Fin 2) E)
    (p : E × E) :
    matrixProdLin A p = (A 0 0 * p.1 + A 0 1 * p.2, A 1 0 * p.1 + A 1 1 * p.2) := by
  ext <;> simp [matrixProdLin_def, LinearMap.semilinearVecMap_def]

end MatrixTemplates

section FrobeniusHelpers

private lemma finite_base' (F E : Type*) [Field F] [Field E] [Algebra F E] [Finite E] :
    Finite F := Finite.of_injective _ (algebraMap F E).injective

private lemma pow_sigma_pow {E : Type*} [Monoid E] (q J k : ℕ) (x : E) :
    x ^ ((q ^ J) ^ k) = x ^ (q ^ (J * k)) := by rw [← pow_mul]

private lemma pow_sigma_pow_add {E : Type*} [Monoid E] (q J a b : ℕ) (x : E) :
    (x ^ ((q ^ J) ^ a)) ^ ((q ^ J) ^ b) = x ^ ((q ^ J) ^ (a + b)) := by rw [← pow_mul, ← pow_add]

private lemma pow_sigma_succ {E : Type*} [Monoid E] (q J k : ℕ) (x : E) :
    (x ^ (q ^ J)) ^ ((q ^ J) ^ k) = x ^ ((q ^ J) ^ (1 + k)) := by
  rw [← pow_mul, ← pow_succ', add_comm k 1]

private lemma pow_iter_fixed {E : Type*} [Monoid E] {q : ℕ} {x : E} (hx : x ^ q = x) :
    ∀ k : ℕ, x ^ (q ^ k) = x
  | 0 => by simp
  | k + 1 => by rw [pow_succ q k, pow_mul, pow_iter_fixed hx k, hx]

private lemma add_pow_qpow {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (k : ℕ) (x y : E) :
    (x + y) ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ k) + y ^ (Nat.card F ^ k) := by
  let _ : Finite F := finite_base' F E
  simpa using map_add (FiniteField.frobeniusIterLinearMap F E k) x y

private lemma sub_pow_qpow {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (k : ℕ) (x y : E) :
    (x - y) ^ (Nat.card F ^ k) = x ^ (Nat.card F ^ k) - y ^ (Nat.card F ^ k) := by
  let _ : Finite F := finite_base' F E
  simpa using map_sub (FiniteField.frobeniusIterLinearMap F E k) x y

private lemma pow_sigma_pow_two_mul {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t : ℕ} (hn : Module.finrank F E = 2 * t) (J : ℕ) (x : E) :
    x ^ ((Nat.card F ^ J) ^ (2 * t)) = x := by
  rw [pow_sigma_pow, FiniteField.pow_natCard_pow_mod_finrank (F := F), hn,
    Nat.mul_mod_left, pow_zero, pow_one]

private lemma frobeniusSubfield_inf_two {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t : ℕ} (hn : Module.finrank F E = 2 * t) {J : ℕ} (hJc : Nat.Coprime J (2 * t)) :
    frobeniusSubfield F E t ⊓ frobeniusSubfield F E (2 * J) =
      frobeniusSubfield F E (Nat.gcd t 2) := by
  let _ : Finite F := finite_base' F E
  rw [frobeniusSubfield_eq_frobeniusPow, frobeniusSubfield_eq_frobeniusPow,
    frobeniusSubfield_eq_frobeniusPow, IntermediateField.eq_iff_finrank_eq]
  have hcop : Nat.Coprime J t := hJc.coprime_dvd_right (dvd_mul_left t 2)
  rw [IntermediateField.finrank_inf_eq_gcd, IntermediateField.finrank_frobeniusPow,
    IntermediateField.finrank_frobeniusPow, IntermediateField.finrank_frobeniusPow, hn,
    Nat.gcd_eq_left (dvd_mul_left t 2), show Nat.gcd (2 * J) (2 * t) = 2 from by
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one],
    Nat.gcd_eq_left ((Nat.gcd_dvd_left t 2).trans (dvd_mul_left t 2))]

private lemma frobeniusSubfield_gcd_two_le_midField {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (t : ℕ) : frobeniusSubfield F E (Nat.gcd t 2) ≤ midField F E t := by
  let _ : Finite F := finite_base' F E
  rw [midField_def, frobeniusSubfield_eq_frobeniusPow, frobeniusSubfield_eq_frobeniusPow]
  exact IntermediateField.frobeniusPow_le_of_dvd (Nat.gcd_dvd_left t 2)

private lemma pow_sigma_eq_pow_natCard_of_mem_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {k : ℕ} (hk : Odd k) {z : E} (hz : z ∈ frobeniusSubfield F E 2) :
    z ^ (Nat.card F ^ k) = z ^ Nat.card F := by
  rw [mem_frobeniusSubfield] at hz; rcases hk with ⟨m, rfl⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, pow_add (Nat.card F), pow_mul z, ih,
      ← pow_mul z, mul_comm (Nat.card F) (Nat.card F ^ 2), pow_mul z, hz]

private lemma pow_sigma_pow_eq_pow_sigma_of_mem_gcd_two {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {t J : ℕ} (ht : 1 ≤ t) (hJo : Odd J) {a : E}
    (ha : a ∈ frobeniusSubfield F E (Nat.gcd t 2)) :
    a ^ ((Nat.card F ^ J) ^ (t - 1)) = a ^ (Nat.card F ^ J) ∧
      a ^ ((Nat.card F ^ J) ^ (t + 1)) = a ^ (Nat.card F ^ J) ∧
      a ^ ((Nat.card F ^ J) ^ (2 * t - 1)) = a ^ (Nat.card F ^ J) := by
  rcases Nat.even_or_odd t with ⟨r, rfl⟩ | hto
  · have ha2 : a ∈ frobeniusSubfield F E 2 := by
      rwa [← show Nat.gcd (r + r) 2 = 2 from Nat.gcd_eq_right ⟨r, by omega⟩]
    have h1 := pow_sigma_eq_pow_natCard_of_mem_two hJo ha2
    rw [pow_sigma_pow, pow_sigma_pow, pow_sigma_pow]
    exact ⟨(pow_sigma_eq_pow_natCard_of_mem_two (hJo.mul ⟨r - 1, by omega⟩) ha2).trans h1.symm,
      (pow_sigma_eq_pow_natCard_of_mem_two (hJo.mul ⟨r, by omega⟩) ha2).trans h1.symm,
      (pow_sigma_eq_pow_natCard_of_mem_two (hJo.mul ⟨r + r - 1, by omega⟩) ha2).trans h1.symm⟩
  · have hgcd : Nat.gcd t 2 = 1 := Nat.Coprime.gcd_eq_one (by rcases hto with ⟨r, rfl⟩; simp)
    rw [hgcd, mem_frobeniusSubfield, pow_one] at ha
    rw [pow_sigma_pow, pow_sigma_pow, pow_sigma_pow, pow_iter_fixed ha, pow_iter_fixed ha,
      pow_iter_fixed ha, pow_iter_fixed ha]; exact ⟨rfl, rfl, rfl⟩

end FrobeniusHelpers

/-! ### 2. Proposition 3.1 -/

section PremStab

private lemma add_one_dvd_pow_odd_add_one {q J : ℕ} (hJo : Odd J) :
    (q + 1) ∣ (q ^ J + 1) := by
  simpa only [one_mul, pow_one] using Nat.pow_add_one_dvd_pow_add_one_of_odd_mul q 1 hJo

private lemma add_one_dvd_pow_even_sub_one {q t : ℕ} (ht : Even t) :
    (q + 1) ∣ (q ^ t - 1) := by
  simpa only [one_mul, pow_one] using Nat.pow_add_one_dvd_pow_sub_one_of_even_mul q 1 ht

private lemma coprime_sigma_add_one_div_card_sub_one {q t J : ℕ} (ht : Even t)
    (hJc : Nat.Coprime J (2 * t)) :
    Nat.Coprime ((q ^ J + 1) / (q + 1)) ((q ^ t - 1) / (q + 1)) := by
  have hcop : Nat.gcd t J = 1 := (hJc.coprime_dvd_right (dvd_mul_left t 2)).symm.gcd_eq_one
  have hgcd : Nat.gcd (q ^ t - 1) (q ^ J + 1) = q + 1 := by
    simpa [hcop] using Nat.gcd_pow_sub_one_pow_add_one_of_even_div q (m := t) (n := J)
      (by rwa [hcop, Nat.div_one])
  rw [← hgcd]; exact (Nat.coprime_div_gcd_div_gcd (by rw [hgcd]; omega)).symm

private lemma sigma_pow_sub_one_div_modEq {q t J : ℕ} (hq3 : 3 ≤ q) (ht : Even t) (ht_pos : 0 < t)
    (hJc : Nat.Coprime J (2 * t)) :
    ((q ^ J) ^ t - 1) / (q ^ J + 1) ≡ (q ^ t - 1) / (q + 1) [MOD (q ^ t - 1)] := by
  rcases odd_of_coprime_two_mul hJc with ⟨k, rfl⟩; rcases ht with ⟨r, rfl⟩
  have hr_pos : 0 < r := by omega
  set J' := 2 * k + 1; set t' := r + r; have ht'_eq : t' = 2 * r := by ring
  have hS : ∀ {b : ℕ}, 3 ≤ b → (b ^ t' - 1) / (b + 1) = (b - 1) * ∑ i : Fin r, (b ^ 2) ^ (i : ℕ) :=
    fun {b} hb ↦ by
      have hsum : (b ^ 2 - 1) * ∑ i : Fin r, (b ^ 2) ^ (i : ℕ) = b ^ t' - 1 := by
        rw [Fin.sum_univ_eq_sum_range]
        zify [show 1 ≤ b ^ 2 by nlinarith, Nat.one_le_pow r (b ^ 2) (by nlinarith),
          Nat.one_le_pow t' b (by omega)]
        rw [mul_comm, geom_sum_mul, ← pow_mul, ht'_eq]
      rw [← mul_div_cancel_left₀ ((b - 1) * ∑ i : Fin r, (b ^ 2) ^ (i : ℕ)) (by omega : b + 1 ≠ 0)]
      congr 1; rw [← mul_assoc, show (b + 1) * (b - 1) = b ^ 2 - 1 by
        zify [show 1 ≤ b by omega, show 1 ≤ b ^ 2 by nlinarith]; ring, hsum]
  let e : Fin r ≃ Fin r := Equiv.ofBijective
    (fun i ↦ ⟨(J' * (i : ℕ)) % r, Nat.mod_lt _ hr_pos⟩)
    (Finite.injective_iff_bijective.mp fun i j hij ↦ Fin.ext (by
      have hc := (show J' * (i : ℕ) ≡ J' * (j : ℕ) [MOD r] from
        Fin.mk.inj hij).cancel_left_of_coprime (hJc.coprime_dvd_right ⟨4, by ring⟩).symm
      rwa [Nat.ModEq, Nat.mod_eq_of_lt i.2, Nat.mod_eq_of_lt j.2] at hc))
  have hsum_mod : (∑ i : Fin r, ((q ^ J') ^ 2) ^ (i : ℕ)) ≡
      (∑ i : Fin r, (q ^ 2) ^ (i : ℕ)) [MOD (q ^ t' - 1)] := by
    rw [← Equiv.sum_comp e (fun i : Fin r ↦ (q ^ 2) ^ (i : ℕ)), ← ZMod.natCast_eq_natCast_iff]
    push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hbase : ((q : ZMod (q ^ t' - 1)) ^ 2) ^ r = 1 := by
      rw [← pow_mul, ← ht'_eq, ← Nat.cast_pow, ← sub_eq_zero,
        ← Nat.cast_one (R := ZMod (q ^ t' - 1)), ← Nat.cast_sub (Nat.one_le_pow t' q (by omega)),
        ZMod.natCast_self]
    rw [show ((q ^ J' : ZMod (q ^ t' - 1)) ^ 2) ^ (i : ℕ) =
        ((q : ZMod (q ^ t' - 1)) ^ 2) ^ (J' * (i : ℕ)) by
      rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring]
    change _ = ((q : ZMod (q ^ t' - 1)) ^ 2) ^ (J' * (i : ℕ) % r)
    conv_lhs => rw [← Nat.div_add_mod (J' * (i : ℕ)) r, pow_add, pow_mul, hbase, one_pow, one_mul]
  have hN_ge : 1 ≤ ∑ j ∈ Finset.range J', q ^ j :=
    (pow_zero q).symm.trans_le (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (by omega)))
  have hneg_sum : ∀ m : ℕ, ∑ i ∈ Finset.range (2 * m + 1), (-1 : ZMod (q + 1)) ^ i = 1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by ring, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, pow_add, pow_add]; ring
  obtain ⟨s, hs⟩ : ∃ s : ℕ, ∑ j ∈ Finset.range J', q ^ j = s * (q + 1) + 1 := by
    obtain ⟨s, hs⟩ : (q + 1) ∣ (∑ j ∈ Finset.range J', q ^ j - 1) := by
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hN_ge]; push_cast
      rw [show (q : ZMod (q + 1)) = -1 from eq_neg_of_add_eq_zero_left (by norm_cast; simp),
        hneg_sum k, sub_self]
    exact ⟨s, by rw [← Nat.sub_add_cancel hN_ge, hs, mul_comm]⟩
  rw [hS (le_trans hq3 (Nat.le_self_pow (by omega) q)), hS hq3]
  refine (hsum_mod.mul_left (q ^ J' - 1)).trans ?_
  have hgeom : (q - 1) * ∑ j ∈ Finset.range J', q ^ j = q ^ J' - 1 := by
    zify [show 1 ≤ q by omega, Nat.one_le_pow J' q (by omega)]; rw [mul_comm, geom_sum_mul]
  have hmul : (q + 1) * ((q - 1) * ∑ i : Fin r, (q ^ 2) ^ (i : ℕ)) = (q ^ 2) ^ r - 1 := by
    rw [← hS hq3, Nat.mul_div_cancel' (add_one_dvd_pow_even_sub_one ⟨r, rfl⟩), ← pow_mul, two_mul]
  have hprod_eq : (q ^ J' - 1) * ∑ i : Fin r, (q ^ 2) ^ (i : ℕ) =
      s * ((q ^ 2) ^ r - 1) + (q - 1) * ∑ i : Fin r, (q ^ 2) ^ (i : ℕ) := by
    rw [← hgeom, hs, ← hmul]; ring
  rw [hprod_eq, ← pow_mul q 2 r, ← ht'_eq, Nat.modEq_iff_dvd]; exact ⟨-(s : ℤ), by push_cast; ring⟩

private lemma pow_eq_pow_of_modEq {E : Type*} [Monoid E] {d a b : ℕ} {z : E}
    (hz : z ^ d = 1) (hab : a ≡ b [MOD d]) : z ^ a = z ^ b := by
  have hdiv : ∀ n : ℕ, z ^ n = z ^ (n % d) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n d, pow_add, pow_mul, hz, one_pow, one_mul]
  rw [hdiv a, hdiv b, hab]

/-- **Proposition 3.1** (`\label{p:premstab}`, `main.tex`, lines 505–520): for even $t$ and
$\gcd(J, 2t) = 1$, $S_{\sigma + 1} = \{x \in \mathbb{F}_{q^t} : x^{(\sigma^t - 1)/(\sigma + 1)}
= -1\}$. -/
theorem skewPowerSet_sigma_add_one_eq {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (hchar : ringChar F ≠ 2) {t J : ℕ} (hn : Module.finrank F E = 2 * t) (ht : Even t)
    (hJ : Nat.Coprime J (2 * t)) :
    skewPowerSet F E t (Nat.card F ^ J + 1) =
      {x : E | x ∈ midField F E t ∧
        x ^ (((Nat.card F ^ J) ^ t - 1) / (Nat.card F ^ J + 1)) = -1} := by
  let _ : Finite F := finite_base' F E
  have hq := odd_and_three_le_natCard (F := F) (E := E) hchar
  have ht_pos : 0 < t := by have := Module.finrank_pos (R := F) (M := E); omega
  have hJo : Odd J := odd_of_coprime_two_mul hJ
  have hJ_pos : 0 < J := by rcases hJo with ⟨k, rfl⟩; omega
  set q := Nat.card F; set σ := q ^ J
  set u := (σ ^ t - 1) / (σ + 1); set v := (q ^ t - 1) / (q + 1)
  have hσ3 : 3 ≤ σ := le_trans hq.2 (Nat.le_self_pow hJ_pos.ne' q)
  have h2t : 2 ≤ t := by rcases ht with ⟨r, rfl⟩; omega
  have hu_pos : 0 < u := Nat.div_pos (Nat.le_sub_of_add_le
    (by have := Nat.pow_le_pow_right (by omega : 1 ≤ σ) h2t; nlinarith)) (by omega)
  have hv_pos : 0 < v := Nat.div_pos (Nat.le_sub_of_add_le
    (by have := Nat.pow_le_pow_right (by omega : 1 ≤ q) h2t; nlinarith)) (by omega)
  have hdvd_u : (σ + 1) ∣ (σ ^ t - 1) := add_one_dvd_pow_even_sub_one ht
  have hmod := sigma_pow_sub_one_div_modEq hq.2 ht ht_pos hJ
  have hpow_w : ∀ {w : E}, w ∈ skewSubspace F E t → w ≠ 0 →
      w ^ (σ + 1) ∈ midField F E t ∧ (w ^ (σ + 1)) ^ u = -1 := fun {w} hw hw0 ↦
    ⟨by rw [mem_midField, ← pow_mul, mul_comm (σ + 1), pow_mul,
        mem_skewSubspace_iff_pow_eq_neg.mp hw, neg_pow, ((hq.1.pow).add_odd odd_one).neg_one_pow,
        one_mul],
     by rw [← pow_mul, Nat.mul_div_cancel' hdvd_u]
        exact mul_right_cancel₀ hw0 (by
          rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow t σ (by omega)),
            pow_frobenius_pow_half hn hJo, mem_skewSubspace_iff_pow_eq_neg.mp hw, neg_one_mul])⟩
  have hqt_one : ∀ {x : E}, x ≠ 0 → x ∈ midField F E t → x ^ (q ^ t - 1) = 1 := fun hx0 hx ↦
    mul_right_cancel₀ hx0 (by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow t q (by omega)), one_mul,
        mem_midField.mp hx])
  ext x; rw [mem_skewPowerSet]
  refine ⟨fun ⟨w, hw, hw0, hwx⟩ ↦ hwx ▸ hpow_w hw hw0, fun ⟨hx_mid, hx_u⟩ ↦ ?_⟩
  have hx0 : x ≠ 0 := by rintro rfl; rw [zero_pow hu_pos.ne'] at hx_u; norm_num at hx_u
  have hx_v : x ^ v = -1 := (pow_eq_pow_of_modEq (hqt_one hx0 hx_mid) hmod).symm.trans hx_u
  obtain ⟨w₀, hw₀, hw₀_ne, _⟩ := exists_skewSubspace_basis_elem hchar ht_pos hn
  set x₀ := w₀ ^ (σ + 1); have hx₀_p := hpow_w hw₀ hw₀_ne
  have hx₀_ne : x₀ ≠ 0 := pow_ne_zero _ hw₀_ne
  have hx₀_v : x₀ ^ v = -1 :=
    (pow_eq_pow_of_modEq (hqt_one hx₀_ne hx₀_p.1) hmod).symm.trans hx₀_p.2
  let y₀ : midField F E t :=
    ⟨x * x₀⁻¹, (midField F E t).mul_mem hx_mid ((midField F E t).inv_mem hx₀_p.1)⟩
  have hy₀_ne : y₀ ≠ 0 := fun h ↦
    (mul_eq_zero.mp (congrArg Subtype.val h)).elim hx0 (inv_ne_zero hx₀_ne)
  have hdvd_qt : (q + 1) ∣ (Nat.card (midField F E t) - 1) := by
    rw [natCard_midField hn]; exact add_one_dvd_pow_even_sub_one ht
  obtain ⟨y, hy⟩ := (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one
    hdvd_qt hy₀_ne).mpr (by
      rw [natCard_midField hn]; ext; push_cast
      rw [mul_pow, inv_pow, hx_v, hx₀_v, inv_neg, inv_one, neg_mul_neg, one_mul])
  have : NeZero v := ⟨hv_pos.ne'⟩; set M := (σ + 1) / (q + 1)
  have hcop_u : IsUnit (M : ZMod v) := (ZMod.isUnit_iff_coprime M v).mpr
    (coprime_sigma_add_one_div_card_sub_one ht hJ)
  set c : ℕ := ((hcop_u.unit⁻¹ : (ZMod v)ˣ) : ZMod v).val
  have hσc : (σ + 1) * c ≡ (q + 1) [MOD (q ^ t - 1)] := by
    have hdvd_qt' : (q + 1) ∣ (q ^ t - 1) := by rwa [natCard_midField hn] at hdvd_qt
    have hMc : M * c ≡ 1 [MOD v] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; rw [ZMod.natCast_zmod_val]
      exact IsUnit.mul_val_inv hcop_u
    have h1 := Nat.ModEq.mul_left' (q + 1) hMc
    rwa [← mul_assoc, Nat.mul_div_cancel' (add_one_dvd_pow_odd_add_one hJo), mul_one,
      Nat.mul_div_cancel' hdvd_qt'] at h1
  have hy_ne : (y : E) ≠ 0 := fun h ↦ by
    have : y = 0 := Subtype.ext h
    rw [this, zero_pow (by omega : q + 1 ≠ 0)] at hy; exact hy₀_ne hy.symm
  refine ⟨(y : E) ^ c * w₀, mul_mem_skewSubspace_of_mem_midField
      (by simpa using ((midField F E t).pow_mem y.2 (c : ℤ))) hw₀,
    mul_ne_zero (pow_ne_zero _ hy_ne) hw₀_ne, ?_⟩
  have hy_pow : (y : E) ^ (q + 1) = x * x₀⁻¹ := by simpa using congrArg Subtype.val hy
  rw [mul_pow, ← pow_mul (y : E) c (σ + 1), mul_comm c (σ + 1),
    pow_eq_pow_of_modEq (hqt_one hy_ne y.2) hσc, hy_pow, mul_assoc,
    inv_mul_cancel₀ hx₀_ne, mul_one]

/-- When $t$ is even and $\gcd(J, 2t) = 1$, $S_{\sigma + 1} = S_{q + 1}$. -/
theorem skewPowerSet_sigma_add_one_eq_add_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (hn : Module.finrank F E = 2 * t)
    (ht : Even t) (hJ : Nat.Coprime J (2 * t)) :
    skewPowerSet F E t (Nat.card F ^ J + 1) = skewPowerSet F E t (Nat.card F + 1) := by
  have h1 := skewPowerSet_sigma_add_one_eq hchar hn ht hJ
  have h2 := skewPowerSet_sigma_add_one_eq (F := F) (E := E) (J := 1) hchar hn ht
    (Nat.coprime_one_left _)
  simp only [pow_one] at h2; rw [h1, h2]
  have hq3 := (odd_and_three_le_natCard (F := F) (E := E) hchar).2
  have ht_pos : 0 < t := by have := Module.finrank_pos (R := F) (M := E); omega
  have h2t : 2 ≤ t := by rcases ht with ⟨r, rfl⟩; omega
  have hJ_pos : 0 < J := by rcases odd_of_coprime_two_mul hJ with ⟨k, rfl⟩; omega
  have hσ3 : 3 ≤ Nat.card F ^ J := le_trans hq3 (Nat.le_self_pow hJ_pos.ne' _)
  have hu_pos : 0 < ((Nat.card F ^ J) ^ t - 1) / (Nat.card F ^ J + 1) := Nat.div_pos
    (Nat.le_sub_of_add_le (by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ Nat.card F ^ J) h2t; nlinarith)) (by omega)
  have hv_pos : 0 < (Nat.card F ^ t - 1) / (Nat.card F + 1) := Nat.div_pos
    (Nat.le_sub_of_add_le (by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ Nat.card F) h2t; nlinarith)) (by omega)
  ext x; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_pow hu_pos.ne', zero_pow hv_pos.ne']
  · have hx_qt : x ^ (Nat.card F ^ t - 1) = 1 := mul_right_cancel₀ hx0 (by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow t (Nat.card F) (by omega)),
        one_mul, mem_midField.mp hx])
    rw [pow_eq_pow_of_modEq hx_qt (sigma_pow_sub_one_div_modEq hq3 ht ht_pos hJ)]

end PremStab

/-! ### 3. Theorem 3.2 -/

section StabilizerChar

private lemma frob_qmap_pow {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (t J : ℕ) (a b m x : E) (k : ℕ) :
    let σ := Nat.card F ^ J
    (a * x + b * (x ^ (σ ^ (t - 1)) + x ^ (σ ^ (2 * t - 1)) +
        m * (x ^ σ - x ^ (σ ^ (t + 1))))) ^ (σ ^ k) =
      a ^ (σ ^ k) * x ^ (σ ^ k) + b ^ (σ ^ k) *
        (x ^ (σ ^ (k + (t - 1))) + x ^ (σ ^ (k + (2 * t - 1))) +
          m ^ (σ ^ k) * (x ^ (σ ^ (k + 1)) - x ^ (σ ^ (k + (t + 1))))) := by
  intro σ; rw [pow_sigma_pow, add_pow_qpow, mul_pow, mul_pow, add_pow_qpow, add_pow_qpow,
    mul_pow, sub_pow_qpow]
  simp only [← pow_sigma_pow]
  rw [show (x ^ σ) ^ (σ ^ k) = x ^ (σ ^ (k + 1)) by rw [← pow_mul, ← pow_succ'],
    pow_sigma_pow_add, pow_sigma_pow_add, pow_sigma_pow_add,
    add_comm (t - 1) k, add_comm (2 * t - 1) k, add_comm (t + 1) k]

private noncomputable def stabTerms (F E : Type*) [CommRing E] (t J : ℕ) (a b c d m : E) :
    List (ℕ × E) :=
  let σ := Nat.card F ^ J
  [(0, -c - m ^ (σ ^ (t - 1)) * b ^ (σ ^ (t - 1)) +
      m ^ (σ ^ (2 * t - 1)) * b ^ (σ ^ (2 * t - 1)) + m * b ^ σ - m * b ^ (σ ^ (t + 1))),
   (1, m * a ^ σ - m * d), (2, m ^ (σ + 1) * b ^ σ + m ^ (σ ^ (t + 1) + 1) * b ^ (σ ^ (t + 1))),
   (t - 2, b ^ (σ ^ (t - 1)) + b ^ (σ ^ (2 * t - 1))), (t - 1, a ^ (σ ^ (t - 1)) - d),
   (t, m ^ (σ ^ (t - 1)) * b ^ (σ ^ (t - 1)) -
      m ^ (σ ^ (2 * t - 1)) * b ^ (σ ^ (2 * t - 1)) + m * b ^ σ - m * b ^ (σ ^ (t + 1))),
   (t + 1, m * d - m * a ^ (σ ^ (t + 1))),
   (t + 2, -(m ^ (σ + 1) * b ^ σ) - m ^ (σ ^ (t + 1) + 1) * b ^ (σ ^ (t + 1))),
   (2 * t - 2, b ^ (σ ^ (t - 1)) + b ^ (σ ^ (2 * t - 1))), (2 * t - 1, a ^ (σ ^ (2 * t - 1)) - d)]

private lemma stabilizer_poly_decomp {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t J : ℕ} (ht : 3 ≤ t) (hn : Module.finrank F E = 2 * t) (a b c d m x : E) :
    quadrinomialMap F E t J m (a * x + b * quadrinomialMap F E t J m x) -
        (c * x + d * quadrinomialMap F E t J m x) =
      ((stabTerms F E t J a b c d m).map fun p ↦ p.2 * x ^ (Nat.card F ^ (J * p.1))).sum := by
  set σ := Nat.card F ^ J
  have h2t := pow_sigma_pow_two_mul (F := F) hn J x
  have hsh : ∀ k, x ^ (σ ^ (2 * t + k)) = x ^ (σ ^ k) := fun k ↦ by rw [← pow_sigma_pow_add, h2t]
  simp only [quadrinomialMap_apply, stabTerms, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, ← pow_sigma_pow, pow_zero, pow_one]
  have hp1 := frob_qmap_pow (F := F) t J a b m x 1; dsimp only at hp1; rw [pow_one] at hp1
  rw [frob_qmap_pow (F := F) t J a b m x (t - 1),
    frob_qmap_pow (F := F) t J a b m x (2 * t - 1), hp1,
    frob_qmap_pow (F := F) t J a b m x (t + 1), show t - 1 + (t - 1) = 2 * t - 2 by omega,
    show t - 1 + (2 * t - 1) = 2 * t + (t - 2) by omega, show t - 1 + 1 = t by omega,
    show t - 1 + (t + 1) = 2 * t by omega, show 2 * t - 1 + (t - 1) = 2 * t + (t - 2) by omega,
    show 2 * t - 1 + (2 * t - 1) = 2 * t + (2 * t - 2) by omega,
    show 2 * t - 1 + 1 = 2 * t by omega, show 2 * t - 1 + (t + 1) = 2 * t + t by omega,
    show 1 + (t - 1) = t by omega, show 1 + (2 * t - 1) = 2 * t by omega,
    show (1 + 1 : ℕ) = 2 by rfl, show 1 + (t + 1) = t + 2 by omega,
    show t + 1 + (t - 1) = 2 * t by omega, show t + 1 + (2 * t - 1) = 2 * t + t by omega,
    show t + 1 + 1 = t + 2 by omega, show t + 1 + (t + 1) = 2 * t + 2 by omega,
    h2t, hsh (t - 2), hsh (2 * t - 2), hsh t, hsh 2,
    pow_add m σ 1, pow_add m (σ ^ (t + 1)) 1, pow_one m]; ring

private lemma list_sum_if_eq {E : Type*} [AddCommMonoid E] :
    ∀ {L : List (ℕ × E)}, (L.map Prod.fst).Nodup → ∀ {k : ℕ} {v : E}, (k, v) ∈ L →
      (L.map fun p ↦ if p.1 = k then p.2 else 0).sum = v
  | [], _, _, _, h => by cases h
  | (k', v') :: qs, hnd, k, v, h => by
    rw [List.map_cons, List.nodup_cons] at hnd; simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with hEq | hMem
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      have h0 : (qs.map fun p ↦ if p.1 = k then p.2 else 0).sum = 0 :=
        List.sum_eq_zero fun x hx ↦ by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
          have hne : p.1 ≠ k := fun heq ↦ hnd.1 (List.mem_map.mpr ⟨p, hp, heq⟩)
          simp [hne]
      simp [h0]
    · have hne : k' ≠ k := fun heq ↦ hnd.1 (List.mem_map.mpr ⟨(k, v), hMem, heq.symm⟩)
      simp [hne, list_sum_if_eq hnd.2 hMem]

private lemma stabTerms_sum_eval {F E : Type*} [Field F] [Field E] [Algebra F E]
    {t J : ℕ} (ht : 3 ≤ t) (hn : Module.finrank F E = 2 * t) (a b c d m x : E) :
    ∑ i : Fin (Module.finrank F E),
        ((stabTerms F E t J a b c d m).map fun p ↦ if p.1 = i.1 then p.2 else 0).sum *
          x ^ (Nat.card F ^ (J * (i : ℕ))) =
      ((stabTerms F E t J a b c d m).map fun p ↦ p.2 * x ^ (Nat.card F ^ (J * p.1))).sum := by
  have hsum : ∀ L : List (ℕ × E), (∀ p ∈ L, p.1 < Module.finrank F E) →
      ∑ i : Fin (Module.finrank F E),
        ((L.map fun p ↦ if p.1 = i.1 then p.2 else 0).sum) * x ^ (Nat.card F ^ (J * (i : ℕ))) =
        (L.map fun p ↦ p.2 * x ^ (Nat.card F ^ (J * p.1))).sum := fun L hL ↦ by
    induction L with
    | nil => simp
    | cons q qs ih =>
      rcases q with ⟨k, v⟩
      simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
      rw [ih fun p hp ↦ hL p (List.mem_cons_of_mem _ hp)]; congr 1
      let idx : Fin (Module.finrank F E) := ⟨k, hL (k, v) List.mem_cons_self⟩
      rw [Finset.sum_eq_single idx]
      · simp [idx]
      · intro i _ hi; have hne : k ≠ i.1 := fun h ↦ hi (Fin.ext h.symm); simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ idx) hnot
  exact hsum _ fun p hp ↦ by
    simp only [stabTerms, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private lemma stabilizerMatrix_mem_graphStabilizer {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) {m a b : E}
    (hm : m ∈ midField F E t) (ha : a ∈ frobeniusSubfield F E (Nat.gcd t 2))
    (hbW : b = -b ^ ((Nat.card F ^ J) ^ t))
    (hb_rec : b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2)) :
    stabilizerMatrix F E J m a b ∈ (quadrinomialMap F E t J m).graphStabilizer := by
  let _ : Finite F := finite_base' F E
  have hJo : Odd J := odd_of_coprime_two_mul hJc
  have hodd_neg : ∀ k : ℕ, (-1 : E) ^ ((Nat.card F ^ J) ^ k) = -1 := fun k ↦
    Odd.neg_one_pow ((odd_and_three_le_natCard (F := F) (E := E) hchar).1.pow.pow)
  have hσ_pos : 1 ≤ Nat.card F ^ J := Nat.one_le_pow J (Nat.card F) Nat.card_pos
  have hm_sig_t : m ^ ((Nat.card F ^ J) ^ t) = m := by
    rw [pow_frobenius_pow_half hn hJo, mem_midField.mp hm]
  set σ := Nat.card F ^ J with hσ_def
  have h2t : ∀ z : E, z ^ (σ ^ (2 * t)) = z := pow_sigma_pow_two_mul hn J
  rw [LinearMap.mem_graphStabilizer_iff]; intro x
  have hb_neg : b ^ (σ ^ t) = -b := by linear_combination hbW
  have hb_t1 : b ^ (σ ^ (t + 1)) = -b ^ σ := by
    rw [← pow_sigma_pow_add (Nat.card F) J t 1 b, pow_one, hb_neg, neg_pow,
      ← pow_one (Nat.card F ^ J), hodd_neg 1, neg_one_mul, pow_one]
  have hmb : m * b = m ^ σ * b ^ (σ ^ 2) := by
    conv_lhs => rw [hb_rec]
    rw [← mul_assoc, mul_comm m (m ^ (σ - 1)), ← pow_succ, Nat.sub_add_cancel hσ_pos]
  have hm_b_t1 : m ^ (σ ^ (t - 1)) * b ^ (σ ^ (t - 1)) = -(m * b ^ σ) := by
    have hpow := congrArg (· ^ (σ ^ (t - 1))) hmb
    rw [mul_pow, mul_pow, pow_sigma_succ, pow_sigma_pow_add, show 1 + (t - 1) = t by omega,
      show 2 + (t - 1) = t + 1 by omega, hm_sig_t, hb_t1] at hpow; linear_combination hpow
  have hm_b_2t1 : m ^ (σ ^ (2 * t - 1)) * b ^ (σ ^ (2 * t - 1)) = m * b ^ σ := by
    have hpow := congrArg (· ^ (σ ^ (2 * t - 1))) hmb
    rw [mul_pow, mul_pow, pow_sigma_succ, pow_sigma_pow_add,
      show 1 + (2 * t - 1) = 2 * t by omega, show 2 + (2 * t - 1) = 2 * t + 1 by omega, h2t,
      ← pow_sigma_pow_add (Nat.card F) J (2 * t) 1 b, h2t, pow_one] at hpow; exact hpow
  have hbt1_sq : m ^ (σ ^ (t + 1) + 1) * b ^ (σ ^ (t + 1)) = -(m ^ (σ + 1) * b ^ σ) := by
    have hm1 : m ^ (σ ^ (t + 1)) = m ^ σ := by
      rw [← pow_sigma_pow_add (Nat.card F) J t 1 m, hm_sig_t, pow_one]
    rw [pow_add, hm1, hb_t1, pow_add, pow_one]; ring
  have hb_2t1_sq : b ^ (σ ^ (2 * t - 1)) = -(b ^ (σ ^ (t - 1))) := by
    rw [show 2 * t - 1 = t + (t - 1) by omega, ← pow_sigma_pow_add (Nat.card F) J t (t - 1),
      hb_neg, neg_pow, hodd_neg (t - 1), neg_one_mul]
  have ha_pows := pow_sigma_pow_eq_pow_sigma_of_mem_gcd_two (by omega) hJo ha
  rw [← hσ_def] at ha_pows
  have hdecomp := stabilizer_poly_decomp (J := J) ht hn a b (4 * m * b ^ σ) (a ^ σ) m x
  simp only [stabTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, ← hσ_def] at hdecomp
  rw [hbt1_sq, hm_b_t1, hm_b_2t1, hb_t1, hb_2t1_sq, ha_pows.1, ha_pows.2.1, ha_pows.2.2]
    at hdecomp
  simpa only [stabilizerMatrix_zero_zero, stabilizerMatrix_zero_one, stabilizerMatrix_one_zero,
    stabilizerMatrix_one_one] using sub_eq_zero.mp (by rw [hdecomp]; ring)

/-- **Theorem 3.2(1)** (`\label{t:stab}`, `main.tex`, lines 522–528, 536–576;
and $t = 4$ from Remark 3.3, line 612): for $t \ge 4$, $\gcd(J, 2t) = 1$, and
$m \in \mathbb{F}_{q^t}^*$, $\mathbb{S}_{m,\sigma}$ consists of `stabilizerMatrix F E J m a b`
with $a \in \mathbb{F}_{q^{\gcd(t, 2)}}$ and $b = -b^{\sigma^t} = m^{\sigma - 1} b^{\sigma^2}$. -/
theorem mem_graphStabilizer_quadrinomialMap_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 4 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) {m : E}
    (hm : m ∈ midField F E t) (hm0 : m ≠ 0) (A : Matrix (Fin 2) (Fin 2) E) :
    A ∈ (quadrinomialMap F E t J m).graphStabilizer ↔
      ∃ a ∈ frobeniusSubfield F E (Nat.gcd t 2), ∃ b : E,
        b = -b ^ ((Nat.card F ^ J) ^ t) ∧
        b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2) ∧
        A = stabilizerMatrix F E J m a b := by
  let _ : Finite F := finite_base' F E
  have hJo : Odd J := odd_of_coprime_two_mul hJc
  have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  have hodd_neg : ∀ k : ℕ, (-1 : E) ^ ((Nat.card F ^ J) ^ k) = -1 := fun k ↦
    Odd.neg_one_pow ((odd_and_three_le_natCard (F := F) (E := E) hchar).1.pow.pow)
  have hσ_pos : 1 ≤ Nat.card F ^ J := Nat.one_le_pow J (Nat.card F) Nat.card_pos
  have hm_sig_t : m ^ ((Nat.card F ^ J) ^ t) = m := by
    rw [pow_frobenius_pow_half hn hJo, mem_midField.mp hm]
  set σ := Nat.card F ^ J with hσ_def
  have h2t : ∀ z : E, z ^ (σ ^ (2 * t)) = z := pow_sigma_pow_two_mul hn J
  refine ⟨fun hA ↦ ?_, fun ⟨a, ha, b, hbW, hb_rec, hA⟩ ↦
    hA ▸ stabilizerMatrix_mem_graphStabilizer hchar (by omega) hn hJc hm ha hbW hb_rec⟩
  rw [LinearMap.mem_graphStabilizer_iff] at hA
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hzero := FiniteField.eq_zero_of_forall_sum_frobeniusIter_eq_zero (hn ▸ hJc) _ fun x ↦ by
    rw [stabTerms_sum_eval (by omega) hn a b c d m x,
      ← stabilizer_poly_decomp (by omega) hn a b c d m x, hA x, sub_self]
  have hsum : ∀ k : ℕ, k < 2 * t →
      ((stabTerms F E t J a b c d m).map fun p ↦ if p.1 = k then p.2 else 0).sum = 0 :=
    fun k hk ↦ by simpa using congrFun hzero ⟨k, hn ▸ hk⟩
  have eq0 : -c - m ^ (σ ^ (t - 1)) * b ^ (σ ^ (t - 1)) +
      m ^ (σ ^ (2 * t - 1)) * b ^ (σ ^ (2 * t - 1)) + m * b ^ σ - m * b ^ (σ ^ (t + 1)) = 0 := by
    simpa (disch := omega) only [stabTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, zero_add, ite_true, ite_eq_right, ← hσ_def] using hsum 0 (by omega)
  have eq1 : m * a ^ σ - m * d = 0 := by
    simpa (disch := omega) only [stabTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, zero_add, ite_true, ite_eq_right, ← hσ_def] using hsum 1 (by omega)
  have eqt1 : a ^ (σ ^ (t - 1)) - d = 0 := by
    simpa (disch := omega) only [stabTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, zero_add, ite_true, ite_eq_right, ← hσ_def] using
      hsum (t - 1) (by omega)
  have eqt : m ^ (σ ^ (t - 1)) * b ^ (σ ^ (t - 1)) -
      m ^ (σ ^ (2 * t - 1)) * b ^ (σ ^ (2 * t - 1)) + m * b ^ σ - m * b ^ (σ ^ (t + 1)) = 0 := by
    simpa (disch := omega) only [stabTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, zero_add, ite_true, ite_eq_right, ← hσ_def] using hsum t (by omega)
  have eqt_1 : m * d - m * a ^ (σ ^ (t + 1)) = 0 := by
    simpa (disch := omega) only [stabTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, zero_add, ite_true, ite_eq_right, ← hσ_def] using
      hsum (t + 1) (by omega)
  have eqt_2 : b ^ (σ ^ (t - 1)) + b ^ (σ ^ (2 * t - 1)) = 0 := by
    rcases eq_or_lt_of_le ht with rfl | ht_gt
    · have hs2 := hsum 2 (by omega); have hs6 := hsum 6 (by omega)
      simp only [stabTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        ← hσ_def] at hs2 hs6
      norm_num at hs2 hs6
      exact mul_left_cancel₀ h2 (by linear_combination hs2 + hs6)
    · simpa (disch := omega) only [stabTerms, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, zero_add, ite_true, ite_eq_right, ← hσ_def] using
        hsum (t - 2) (by omega)
  have hda : d = a ^ σ := mul_left_cancel₀ hm0 (by linear_combination -eq1 : m * d = m * a ^ σ)
  have hat : a ^ (σ ^ (t - 1)) = a ^ σ := by linear_combination eqt1 + hda
  have hat1 : a ^ (σ ^ (t + 1)) = a ^ σ :=
    mul_left_cancel₀ hm0 (by linear_combination -eqt_1 + congrArg (m * ·) hda)
  have ha_sig_t : a ^ (σ ^ t) = a := by
    have hp := congrArg (· ^ (σ ^ (2 * t - 1))) hat1
    rw [pow_sigma_pow_add, show t + 1 + (2 * t - 1) = 2 * t + t by omega,
      ← pow_sigma_pow_add (Nat.card F) J (2 * t) t a, h2t, pow_sigma_succ,
      show 1 + (2 * t - 1) = 2 * t by omega, h2t] at hp; exact hp
  have ha_sig2 : a ^ (σ ^ 2) = a := by
    have hp := congrArg (· ^ σ) hat
    rw [← pow_mul, ← pow_succ, show t - 1 + 1 = t by omega, ha_sig_t, ← pow_mul, ← sq] at hp
    exact hp.symm
  have ha_mem : a ∈ frobeniusSubfield F E (Nat.gcd t 2) := by
    rw [← frobeniusSubfield_inf_two hn hJc, IntermediateField.mem_inf, mem_frobeniusSubfield,
      mem_frobeniusSubfield, ← pow_frobenius_pow_half hn hJo]
    exact ⟨ha_sig_t, by rwa [pow_sigma_pow, mul_comm J 2] at ha_sig2⟩
  have hb_neg : b ^ (σ ^ t) = -b := by
    have hpow := congrArg (· ^ (σ ^ (t + 1))) eqt_2
    rw [pow_sigma_pow, add_pow_qpow, ← pow_sigma_pow, ← pow_sigma_pow, pow_sigma_pow_add,
      pow_sigma_pow_add, show t - 1 + (t + 1) = 2 * t by omega,
      show 2 * t - 1 + (t + 1) = 2 * t + t by omega,
      ← pow_sigma_pow_add (Nat.card F) J (2 * t) t b, h2t,
      zero_pow (pow_ne_zero _ (pow_ne_zero _ Nat.card_pos.ne'))] at hpow
    exact eq_neg_of_add_eq_zero_right hpow
  have hbt1 : b ^ (σ ^ (t + 1)) = -b ^ σ := by
    rw [← pow_sigma_pow_add (Nat.card F) J t 1 b, pow_one, hb_neg, neg_pow,
      ← pow_one (Nat.card F ^ J), hodd_neg 1, neg_one_mul, pow_one]
  have hm_b_2t1 : m ^ (σ ^ (2 * t - 1)) * b ^ (σ ^ (2 * t - 1)) =
      -(m ^ (σ ^ (t - 1)) * b ^ (σ ^ (t - 1))) := by
    have h1 : m ^ (σ ^ (2 * t - 1)) = m ^ (σ ^ (t - 1)) := by
      rw [show 2 * t - 1 = t + (t - 1) by omega, ← pow_sigma_pow_add, hm_sig_t]
    have h2' : b ^ (σ ^ (2 * t - 1)) = -(b ^ (σ ^ (t - 1))) := by
      rw [show 2 * t - 1 = t + (t - 1) by omega, ← pow_sigma_pow_add, hb_neg, neg_pow,
        hodd_neg (t - 1), neg_one_mul]
    rw [h1, h2']; ring
  have hmb_t1 : m ^ (σ ^ (t - 1)) * b ^ (σ ^ (t - 1)) = -(m * b ^ σ) := by
    rw [hm_b_2t1, hbt1] at eqt
    exact eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp (by linear_combination eqt : (2 : E) * _ = 0)).resolve_left h2)
  have hb_rec : b = m ^ (σ - 1) * b ^ (σ ^ 2) := by
    have hpow := congrArg (· ^ (σ ^ (t + 1))) hmb_t1
    have hbt1_pow : (b ^ σ) ^ (σ ^ (t + 1)) = -(b ^ (σ ^ 2)) := by
      rw [pow_sigma_succ, add_comm 1 (t + 1), ← pow_sigma_pow_add (Nat.card F) J t 2 b,
        hb_neg, neg_pow, hodd_neg 2, neg_one_mul]
    rw [mul_pow, pow_sigma_pow_add, pow_sigma_pow_add, show t - 1 + (t + 1) = 2 * t by omega,
      neg_pow, hodd_neg (t + 1), neg_one_mul, mul_pow, h2t, h2t,
      ← pow_sigma_pow_add (Nat.card F) J t 1 m, pow_one, hm_sig_t, hbt1_pow] at hpow
    have hm_div : m ^ (σ - 1) * m = m ^ σ := by rw [← pow_succ, Nat.sub_add_cancel hσ_pos]
    exact mul_left_cancel₀ hm0
      (by rw [(by linear_combination hpow : m * b = m ^ σ * b ^ (σ ^ 2)), ← hm_div]; ring)
  have hc_eq : c = 4 * m * b ^ σ := by
    rw [hm_b_2t1, hmb_t1, neg_neg, hbt1] at eq0; linear_combination -eq0
  refine ⟨a, ha_mem, b, by rw [hb_neg, neg_neg], hb_rec, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hc_eq, hda, σ]

private lemma validB_iff_mul_unit {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t J : ℕ} (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t))
    {m b₀ b : E} (hm0 : m ≠ 0) (hb₀_ne : b₀ ≠ 0)
    (hb₀_W : b₀ = -b₀ ^ ((Nat.card F ^ J) ^ t))
    (hb₀_rec : b₀ = m ^ (Nat.card F ^ J - 1) * b₀ ^ ((Nat.card F ^ J) ^ 2)) :
    (b = -b ^ ((Nat.card F ^ J) ^ t) ∧
        b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2)) ↔
      ∃ u ∈ frobeniusSubfield F E (Nat.gcd t 2), b = u * b₀ := by
  have hJo : Odd J := odd_of_coprime_two_mul hJc; set σ := Nat.card F ^ J
  refine ⟨fun ⟨hbW, hb_rec⟩ ↦ ?_, ?_⟩
  · refine ⟨b * b₀⁻¹, ?_, (inv_mul_cancel_right₀ hb₀_ne b).symm⟩
    rw [← frobeniusSubfield_inf_two hn hJc, IntermediateField.mem_inf, mem_frobeniusSubfield,
      mem_frobeniusSubfield, ← pow_frobenius_pow_half hn hJo]
    have hb_neg : b ^ (σ ^ t) = -b := by linear_combination hbW
    have hb₀_neg : b₀ ^ (σ ^ t) = -b₀ := by linear_combination hb₀_W
    have hm_pow0 : m ^ (σ - 1) ≠ 0 := pow_ne_zero _ hm0
    have h2' : (b * b₀⁻¹) ^ (σ ^ 2) = b * b₀⁻¹ := by
      have eq2 : b ^ (σ ^ 2) = (m ^ (σ - 1))⁻¹ * b := by
        conv_rhs => rw [hb_rec]; rw [← mul_assoc, inv_mul_cancel₀ hm_pow0, one_mul]
      have eq3 : b₀ ^ (σ ^ 2) = (m ^ (σ - 1))⁻¹ * b₀ := by
        conv_rhs => rw [hb₀_rec]; rw [← mul_assoc, inv_mul_cancel₀ hm_pow0, one_mul]
      rw [mul_pow, inv_pow, eq2, eq3, mul_inv, inv_inv]
      calc (m ^ (σ - 1))⁻¹ * b * (m ^ (σ - 1) * b₀⁻¹)
          = ((m ^ (σ - 1))⁻¹ * m ^ (σ - 1)) * (b * b₀⁻¹) := by ring
        _ = b * b₀⁻¹ := by rw [inv_mul_cancel₀ hm_pow0, one_mul]
    refine ⟨by rw [mul_pow, inv_pow, hb_neg, hb₀_neg, inv_neg, neg_mul_neg], ?_⟩
    rw [pow_sigma_pow] at h2'; rwa [mul_comm 2 J]
  · rintro ⟨u, hu, rfl⟩
    have hu_t : u ^ (σ ^ t) = u := by
      rw [pow_frobenius_pow_half hn hJo,
        mem_midField.mp (frobeniusSubfield_gcd_two_le_midField t hu)]
    have hu_2 : u ^ (σ ^ 2) = u := by
      rw [← frobeniusSubfield_inf_two hn hJc, IntermediateField.mem_inf] at hu
      have hu2 : u ^ (Nat.card F ^ (2 * J)) = u := mem_frobeniusSubfield.mp hu.2
      rwa [pow_sigma_pow, mul_comm J 2]
    exact ⟨by rw [mul_pow, hu_t, ← mul_neg, ← hb₀_W],
      by rw [mul_pow, hu_2, mul_left_comm (m ^ (σ - 1)), ← hb₀_rec]⟩

private lemma inv_skew_rec_of_pow_add_one {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    {t J : ℕ} (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t))
    {m w : E} (hm0 : m ≠ 0) (hw : w ∈ skewSubspace F E t) (hwm : w ^ (Nat.card F ^ J + 1) = m) :
    let σ := Nat.card F ^ J
    w⁻¹ = -w⁻¹ ^ (σ ^ t) ∧ w⁻¹ = m ^ (σ - 1) * w⁻¹ ^ (σ ^ 2) := by
  intro σ; let _ : Finite F := finite_base' F E
  have hJo : Odd J := odd_of_coprime_two_mul hJc
  have hσ_pos : 1 ≤ σ := Nat.one_le_pow J (Nat.card F) Nat.card_pos
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hwm; exact hm0 hwm.symm
  refine ⟨by rw [inv_pow, pow_frobenius_pow_half hn hJo, mem_skewSubspace_iff_pow_eq_neg.mp hw,
    inv_neg, neg_neg], ?_⟩
  have hws : w ^ σ = m * w⁻¹ := mul_right_cancel₀ hw0 (by
    rw [← pow_succ, hwm, mul_assoc, inv_mul_cancel₀ hw0, mul_one])
  have hw2 : w ^ (σ ^ 2) = m ^ σ * w⁻¹ ^ σ := by rw [sq, pow_mul, hws, mul_pow]
  have hm_pow : m ^ (σ - 1) * (m ^ σ)⁻¹ = m⁻¹ := mul_right_cancel₀ hm0 (by
    calc m ^ (σ - 1) * (m ^ σ)⁻¹ * m = m ^ (σ - 1) * m * (m ^ σ)⁻¹ := by ring
      _ = m ^ σ * (m ^ σ)⁻¹ := by rw [← pow_succ, Nat.sub_add_cancel hσ_pos]
      _ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hm0)
      _ = m⁻¹ * m := (inv_mul_cancel₀ hm0).symm)
  rw [inv_pow, hw2, mul_inv, inv_pow, inv_inv, ← mul_assoc, hm_pow, hws, ← mul_assoc,
    inv_mul_cancel₀ hm0, one_mul]

/-- **Theorem 3.2(2a)** (`\label{t:stab}`, `main.tex`, lines 529, 578–591): for even $t \ge 4$,
$\mathbb{S}_{m,\sigma}$ contains a non-diagonal matrix iff $m$ is a $(\sigma + 1)$-power of an
element of $W$. -/
theorem exists_nonDiag_graphStabilizer_even_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 4 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) (hJc : Nat.Coprime J (2 * t))
    {m : E} (hm : m ∈ midField F E t) (hm0 : m ≠ 0) :
    (∃ A ∈ (quadrinomialMap F E t J m).graphStabilizer, A 0 1 ≠ 0 ∨ A 1 0 ≠ 0) ↔
      ∃ w ∈ skewSubspace F E t, w ^ (Nat.card F ^ J + 1) = m := by
  let _ : Finite F := finite_base' F E
  have hσ_pos : 1 ≤ Nat.card F ^ J := Nat.one_le_pow J (Nat.card F) Nat.card_pos
  set σ := Nat.card F ^ J; refine ⟨fun ⟨A, hA, hnd⟩ ↦ ?_, fun ⟨w, hw, hwm⟩ ↦ ?_⟩
  · obtain ⟨a, _, b, hbW, hb_rec, rfl⟩ :=
      (mem_graphStabilizer_quadrinomialMap_iff hchar ht hn hJc hm hm0 A).mp hA
    have hb0 : b ≠ 0 := fun h0 ↦ by
      simp only [h0, stabilizerMatrix_zero_one, stabilizerMatrix_one_zero,
        zero_pow (pow_ne_zero J Nat.card_pos.ne'), mul_zero, ne_eq, not_true_eq_false,
        or_self] at hnd
    have hb_sq : b ^ (σ ^ 2 - 1) * m ^ (σ - 1) = 1 := by
      have h2 : b ^ (σ ^ 2) = b ^ (σ ^ 2 - 1) * b := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 2 σ hσ_pos)]
      calc b ^ (σ ^ 2 - 1) * m ^ (σ - 1)
          = (m ^ (σ - 1) * b ^ (σ ^ 2)) * b⁻¹ := by rw [h2]; field_simp [hb0]
        _ = b * b⁻¹ := by rw [← hb_rec]
        _ = 1 := mul_inv_cancel₀ hb0
    rcases ht_even with ⟨r, rfl⟩
    have hb_neg : b ^ (σ ^ (r + r)) = -b := by linear_combination hbW
    have hb_qt : b ^ (σ ^ (r + r) - 1) = -1 := mul_right_cancel₀ hb0 (by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ σ (by omega)), neg_one_mul, hb_neg])
    have hgeom : (σ ^ 2 - 1) * ∑ i ∈ Finset.range r, (σ ^ 2) ^ i = σ ^ (r + r) - 1 := by
      have h1 := Nat.one_le_pow 2 σ hσ_pos
      have h3 : (σ ^ 2) ^ r = σ ^ (r + r) := by rw [← pow_mul, two_mul]
      zify [h1, Nat.one_le_pow r (σ ^ 2) h1, Nat.one_le_pow (r + r) σ hσ_pos] at h3 ⊢
      rw [mul_comm, geom_sum_mul, h3]
    have hdiv_eq : (σ - 1) * ∑ i ∈ Finset.range r, (σ ^ 2) ^ i = (σ ^ (r + r) - 1) / (σ + 1) := by
      apply Nat.mul_left_cancel (show 0 < σ + 1 by omega)
      rw [← mul_assoc, show (σ + 1) * (σ - 1) = σ ^ 2 - 1 by
        zify [hσ_pos, Nat.one_le_pow 2 σ hσ_pos]; ring, hgeom,
        Nat.mul_div_cancel' (add_one_dvd_pow_even_sub_one ⟨r, rfl⟩)]
    have hm_u : m ^ ((σ ^ (r + r) - 1) / (σ + 1)) = -1 := by
      have hpow := congrArg (· ^ ∑ i ∈ Finset.range r, (σ ^ 2) ^ i) hb_sq
      rw [mul_pow, ← pow_mul, hgeom, hb_qt, one_pow, ← pow_mul, hdiv_eq, neg_one_mul] at hpow
      linear_combination -hpow
    have hm_mem : m ∈ skewPowerSet F E (r + r) (σ + 1) := by
      rw [skewPowerSet_sigma_add_one_eq hchar hn ⟨r, rfl⟩ hJc]; exact ⟨hm, hm_u⟩
    obtain ⟨w, hw, _, hwm⟩ := (mem_skewPowerSet (F := F) (E := E)).mp hm_mem; exact ⟨w, hw, hwm⟩
  · have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hwm; exact hm0 hwm.symm
    obtain ⟨hW, hrec⟩ := inv_skew_rec_of_pow_add_one hn hJc hm0 hw hwm
    refine ⟨stabilizerMatrix F E J m 1 w⁻¹, ?_, Or.inl (by simp [inv_ne_zero hw0])⟩
    rw [mem_graphStabilizer_quadrinomialMap_iff hchar ht hn hJc hm hm0]
    exact ⟨1, (frobeniusSubfield F E _).one_mem, w⁻¹, hW, hrec, rfl⟩

/-- **Theorem 3.2(2b, non-diagonal case)** (`\label{t:stab}`, `main.tex`, lines 529, 578–591):
for even $t \ge 4$, when $m \in S_{\sigma + 1}$ the off-diagonal parameter $b$ takes $|F|^2$
distinct values. -/
theorem ncard_offDiag_graphStabilizer_even_of_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t J : ℕ} (hn : Module.finrank F E = 2 * t) (ht_even : Even t)
    (hJc : Nat.Coprime J (2 * t)) {m : E} (hm0 : m ≠ 0)
    (hm_in : m ∈ skewPowerSet F E t (Nat.card F ^ J + 1)) :
    {b : E | b = -b ^ ((Nat.card F ^ J) ^ t) ∧
        b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2)}.ncard = Nat.card F ^ 2 := by
  let _ : Finite F := finite_base' F E
  set S : Set E := {b : E | b = -b ^ ((Nat.card F ^ J) ^ t) ∧
    b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2)}
  obtain ⟨w, hw, _, hwm⟩ := (mem_skewPowerSet (F := F) (E := E)).mp hm_in
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hwm; exact hm0 hwm.symm
  obtain ⟨hbW, hbrec⟩ := inv_skew_rec_of_pow_add_one hn hJc hm0 hw hwm
  have hgcd2 : Nat.gcd t 2 = 2 := by
    rcases ht_even with ⟨r, rfl⟩; exact Nat.gcd_eq_right ⟨r, by omega⟩
  have hset : S = (fun u : E ↦ u * w⁻¹) '' (frobeniusSubfield F E 2 : Set E) := by
    ext b; simp only [S, Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe]
    rw [validB_iff_mul_unit hn hJc hm0 (inv_ne_zero hw0) hbW hbrec, hgcd2]
    exact ⟨fun ⟨u, hu, hb⟩ ↦ ⟨u, hu, hb.symm⟩, fun ⟨u, hu, hb⟩ ↦ ⟨u, hu, hb.symm⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦ mul_right_cancel₀ (inv_ne_zero hw0) h),
    ← Nat.card_coe_set_eq, frobeniusSubfield_eq_frobeniusPow]
  exact IntermediateField.natCard_frobeniusPow_of_dvd (hn ▸ dvd_trans ⟨1, rfl⟩
    (by rcases ht_even with ⟨r, rfl⟩; exact ⟨2 * r, by ring⟩))

/-- **Theorem 3.2(2b, diagonal case)** (`\label{t:stab}`, `main.tex`, lines 529, 578–591):
for even $t \ge 4$, when $m \notin S_{\sigma + 1}$ the off-diagonal parameter $b$ takes $1$
value ($b = 0$). -/
theorem ncard_offDiag_graphStabilizer_even_of_notMem {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 4 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) (hJc : Nat.Coprime J (2 * t))
    {m : E} (hm : m ∈ midField F E t) (hm0 : m ≠ 0)
    (hm_out : m ∉ skewPowerSet F E t (Nat.card F ^ J + 1)) :
    {b : E | b = -b ^ ((Nat.card F ^ J) ^ t) ∧
        b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2)}.ncard = 1 := by
  let _ : Finite F := finite_base' F E
  have hS_sing : {b : E | b = -b ^ ((Nat.card F ^ J) ^ t) ∧
      b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2)} = {0} := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hbW, hbrec⟩ ↦ by_contra fun hb0 ↦ hm_out ?_, fun h0 ↦ ?_⟩
    · obtain ⟨w, hw, hwm⟩ := (exists_nonDiag_graphStabilizer_even_iff hchar ht hn ht_even hJc hm
        hm0).mp ⟨stabilizerMatrix F E J m 1 b,
          (mem_graphStabilizer_quadrinomialMap_iff hchar ht hn hJc hm hm0 _).mpr
            ⟨1, (frobeniusSubfield F E _).one_mem, b, hbW, hbrec, rfl⟩, Or.inl (by simp [hb0])⟩
      exact mem_skewPowerSet.mpr ⟨w, hw, fun h0 ↦ by
        rw [h0, zero_pow (by omega)] at hwm; exact hm0 hwm.symm, hwm⟩
    · subst h0; have hσ_pos : 0 < Nat.card F ^ J := pow_pos Nat.card_pos J
      simp [zero_pow (pow_pos hσ_pos t).ne', zero_pow (pow_pos hσ_pos 2).ne']
  rw [hS_sing, Set.ncard_singleton]

private lemma exists_anti_frobenius_in_two {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t J : ℕ} (hchar : ringChar F ≠ 2) (ht_odd : Odd t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) :
    ∃ z : E, z ≠ 0 ∧ z ^ Nat.card F = -z ∧ z ^ (Nat.card F ^ J) = -z ∧
      z ∈ skewSubspace F E t := by
  let _ : Finite F := finite_base' F E; set q := Nat.card F
  have hq := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hJo : Odd J := odd_of_coprime_two_mul hJc
  have hcard2 : Nat.card (frobeniusSubfield F E 2)ˣ = q ^ 2 - 1 := by
    rw [Nat.card_units, frobeniusSubfield_eq_frobeniusPow,
      IntermediateField.natCard_frobeniusPow_of_dvd (hn ▸ dvd_mul_right 2 t)]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (frobeniusSubfield F E 2)ˣ)
  have hord : orderOf g = q ^ 2 - 1 :=
    (orderOf_eq_card_of_forall_mem_zpowers fun x ↦ hg x).trans hcard2
  set z₀ : (frobeniusSubfield F E 2)ˣ := g ^ ((q + 1) / 2)
  set z : E := ((z₀ : frobeniusSubfield F E 2) : E)
  have hz_mem : z ∈ frobeniusSubfield F E 2 := (z₀ : frobeniusSubfield F E 2).2
  have hz0 : z ≠ 0 := fun h ↦ z₀.ne_zero (Subtype.ext h)
  have hmul : ((q + 1) / 2 * (q - 1)) * 2 = q ^ 2 - 1 := by
    rw [mul_right_comm, mul_comm _ 2,
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (hq.1.add_odd odd_one))]
    zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
  have hz_neg_one : z ^ (q - 1) = -1 := by
    have hz_sq : (z₀ ^ (q - 1)) ^ 2 = 1 := by
      dsimp only [z₀]; rw [← pow_mul, ← pow_mul, ← mul_assoc, hmul, ← hord, pow_orderOf_eq_one]
    have hz_ne_one : z₀ ^ (q - 1) ≠ 1 := fun h1 ↦ by
      have h1' : g ^ ((q + 1) / 2 * (q - 1)) = 1 := by rw [pow_mul]; exact h1
      have hdvd := orderOf_dvd_of_pow_eq_one h1'
      have hlt : (q + 1) / 2 * (q - 1) < orderOf g := by
        rw [hord, ← hmul]
        exact lt_mul_of_one_lt_right (Nat.mul_pos (by omega) (by omega)) (by omega)
      exact absurd (Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hdvd) (not_le_of_gt hlt)
    have hval : ∀ k : ℕ, ((z₀ ^ k : (frobeniusSubfield F E 2)ˣ) : E) = z ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Units.val_mul, Subalgebra.coe_mul, ih, pow_succ]
    have hsq_e : (z ^ (q - 1)) ^ 2 = 1 := by
      have h := congrArg (fun u : (frobeniusSubfield F E 2)ˣ ↦ (u : E)) hz_sq
      simpa only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow, hval, Units.val_one,
        OneMemClass.coe_one] using h
    rcases sq_eq_one_iff.mp hsq_e with h1 | hm1
    · exact absurd (Units.ext (Subtype.ext ((hval (q - 1)).trans h1))) hz_ne_one
    · exact hm1
  have hz_q : z ^ q = -z := by
    calc z ^ q = z ^ (q - 1) * z := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      _ = -z := by rw [hz_neg_one, neg_one_mul]
  exact ⟨z, hz0, hz_q, (pow_sigma_eq_pow_natCard_of_mem_two hJo hz_mem).trans hz_q,
    mem_skewSubspace_iff_pow_eq_neg.mpr
      ((pow_sigma_eq_pow_natCard_of_mem_two ht_odd hz_mem).trans hz_q)⟩

/-- **Theorem 3.2(3)** (`\label{t:stab}`, `main.tex`, lines 531, 594–609): for odd $t \ge 3$, $b$
always takes $|F|$ distinct values. -/
theorem ncard_offDiag_graphStabilizer_odd {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ}
    (hn : Module.finrank F E = 2 * t) (ht_odd : Odd t) (hJc : Nat.Coprime J (2 * t))
    {m : E} (hm : m ∈ midField F E t) (hm0 : m ≠ 0) :
    {b : E | b = -b ^ ((Nat.card F ^ J) ^ t) ∧
        b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2)}.ncard = Nat.card F := by
  let _ : Finite F := finite_base' F E
  have hJo : Odd J := odd_of_coprime_two_mul hJc
  have hσ_pos : 1 ≤ Nat.card F ^ J := Nat.one_le_pow J (Nat.card F) Nat.card_pos
  set σ := Nat.card F ^ J
  obtain ⟨z, hz0, _, hz_sig, hzW⟩ := exists_anti_frobenius_in_two hchar ht_odd hn hJc
  have hdiv : σ ^ 2 - 1 ∣ σ ^ (t + 1) - 1 := by
    rcases ht_odd with ⟨r, rfl⟩
    rw [show 2 * r + 1 + 1 = 2 * (r + 1) by ring, pow_mul σ 2 (r + 1)]
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (σ ^ 2) 1 (r + 1)
  set R := (σ ^ (t + 1) - 1) / (σ ^ 2 - 1); set b₀ : E := z * (m ^ R)⁻¹
  have hb₀_ne : b₀ ≠ 0 := mul_ne_zero hz0 (inv_ne_zero (pow_ne_zero R hm0))
  have hb₀_W : b₀ = -b₀ ^ (σ ^ t) := by
    have hbw : b₀ ∈ skewSubspace F E t := by
      dsimp only [b₀]; rw [mul_comm]
      exact mul_mem_skewSubspace_of_mem_midField
        ((midField F E t).inv_mem (by simpa using (midField F E t).pow_mem hm (R : ℤ))) hzW
    rw [pow_frobenius_pow_half hn hJo, mem_skewSubspace_iff_pow_eq_neg.mp hbw, neg_neg]
  have hb₀_rec : b₀ = m ^ (σ - 1) * b₀ ^ (σ ^ 2) := by
    have hz_sig2 : z ^ (σ ^ 2) = z := by
      rw [sq, pow_mul, hz_sig, neg_pow,
        ((odd_and_three_le_natCard (F := F) (E := E) hchar).1.pow).neg_one_pow,
        neg_one_mul, hz_sig, neg_neg]
    have hm_t1 : m ^ (σ ^ (t + 1)) = m ^ σ := by
      rw [← pow_sigma_pow_add (Nat.card F) J t 1 m, pow_one, pow_frobenius_pow_half hn hJo,
        mem_midField.mp hm]
    have hm_rel : m ^ (σ - 1) * (m ^ (R * σ ^ 2))⁻¹ = (m ^ R)⁻¹ := by
      have h3 : m ^ (σ ^ (t + 1) - 1) = m ^ (σ - 1) := mul_right_cancel₀ hm0 (by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow (t + 1) σ hσ_pos), hm_t1,
          ← pow_succ, Nat.sub_add_cancel hσ_pos])
      have h4 : R * σ ^ 2 = (σ ^ (t + 1) - 1) + R := by
        have hnat : ((σ ^ 2 - 1 : ℕ) : ℤ) * R = (σ ^ (t + 1) - 1 : ℕ) := by
          exact_mod_cast Nat.mul_div_cancel' hdiv
        rw [Nat.cast_sub (Nat.one_le_pow 2 σ hσ_pos),
          Nat.cast_sub (Nat.one_le_pow (t + 1) σ hσ_pos)] at hnat
        zify [Nat.one_le_pow (t + 1) σ hσ_pos]; push_cast at hnat ⊢; linear_combination hnat
      rw [h4, pow_add, h3, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hm0), one_mul]
    rw [mul_pow, hz_sig2, inv_pow, ← pow_mul]
    calc z * (m ^ R)⁻¹ = z * (m ^ (σ - 1) * (m ^ (R * σ ^ 2))⁻¹) := by rw [hm_rel]
      _ = m ^ (σ - 1) * (z * (m ^ (R * σ ^ 2))⁻¹) := by ring
  have hgcd1 : Nat.gcd t 2 = 1 := Nat.Coprime.gcd_eq_one (by rcases ht_odd with ⟨r, rfl⟩; simp)
  have hset : {b : E | b = -b ^ (σ ^ t) ∧ b = m ^ (σ - 1) * b ^ (σ ^ 2)} =
      (fun c : F ↦ algebraMap F E c * b₀) '' Set.univ := by
    ext b; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
    rw [validB_iff_mul_unit hn hJc hm0 hb₀_ne hb₀_W hb₀_rec, hgcd1,
      frobeniusSubfield_eq_frobeniusPow, IntermediateField.frobeniusPow_one]
    simp only [IntermediateField.mem_bot]
    exact ⟨fun ⟨u, ⟨c, hc⟩, hbu⟩ ↦ ⟨c, by rw [hc, hbu]⟩,
      fun ⟨c, hbc⟩ ↦ ⟨algebraMap F E c, ⟨c, rfl⟩, hbc.symm⟩⟩
  rw [hset, Set.ncard_image_of_injective _ (fun _ _ h ↦
      (algebraMap F E).injective (mul_right_cancel₀ hb₀_ne h)), Set.ncard_univ]

private lemma not_isScattered_of_mem_skewPowerSet {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t J : ℕ} (hchar : ringChar F ≠ 2) (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) {m : E}
    (hm : m ∈ skewPowerSet F E t (Nat.card F ^ J + 1)) :
    ¬ (quadrinomialMap F E t J m).IsScattered := by
  obtain ⟨w, hwW, _, hwm⟩ := (mem_skewPowerSet (F := F) (E := E)).mp hm
  exact not_isScattered_quadrinomialMap_of_sigma_add_one_pow hchar ht hn hJc ⟨w, hwW, hwm⟩

/-- **Theorem 3.2(4)** (`\label{t:stab}`, `main.tex`, lines 529–531; and $t = 4$ from Remark 3.3):
when $t \ge 4$ and $\varphi_{m,\sigma}$ is scattered, $|\mathbb{S}_{m,\sigma}| = |F|^2$. -/
theorem natCard_graphStabilizer_quadrinomialMap_of_isScattered {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 4 ≤ t)
    (hn : Module.finrank F E = 2 * t) (hJc : Nat.Coprime J (2 * t)) {m : E}
    (hm : m ∈ midField F E t) (hm0 : m ≠ 0) (hscatt : (quadrinomialMap F E t J m).IsScattered) :
    Nat.card (quadrinomialMap F E t J m).graphStabilizer = Nat.card F ^ 2 := by
  let _ : Finite F := finite_base' F E
  set B : Set E := {b : E | b = -b ^ ((Nat.card F ^ J) ^ t) ∧
    b = m ^ (Nat.card F ^ J - 1) * b ^ ((Nat.card F ^ J) ^ 2)}
  let e : (frobeniusSubfield F E (Nat.gcd t 2) × B) ≃
      (quadrinomialMap F E t J m).graphStabilizer :=
    { toFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨stabilizerMatrix F E J m a b,
        (mem_graphStabilizer_quadrinomialMap_iff hchar ht hn hJc hm hm0 _).mpr
          ⟨a, ha, b, hb.1, hb.2, rfl⟩⟩
      invFun := fun A ↦
        have hA := (mem_graphStabilizer_quadrinomialMap_iff hchar ht hn hJc hm hm0 A.1).mp A.2
        ⟨⟨A.1 0 0, by rcases hA with ⟨a, ha, b, _, _, hA_eq⟩; rw [hA_eq]; exact ha⟩,
         ⟨A.1 0 1, by rcases hA with ⟨a, _, b, hb1, hb2, hA_eq⟩; rw [hA_eq]; exact ⟨hb1, hb2⟩⟩⟩
      left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ rfl
      right_inv := fun A ↦ Subtype.ext (by
        obtain ⟨a, _, b, _, _, hA⟩ :=
          (mem_graphStabilizer_quadrinomialMap_iff hchar ht hn hJc hm hm0 A.1).mp A.2
        ext i j; fin_cases i <;> fin_cases j <;> simp [hA]) }
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_coe_set_eq, frobeniusSubfield_eq_frobeniusPow,
    IntermediateField.natCard_frobeniusPow_of_dvd (hn ▸ (Nat.gcd_dvd_left t 2).trans
      (dvd_mul_left t 2))]
  rcases Nat.even_or_odd t with ht_even | ht_odd
  · have hnot : m ∉ skewPowerSet F E t (Nat.card F ^ J + 1) := fun hmem ↦
      not_isScattered_of_mem_skewPowerSet hchar (by omega) hn hJc hmem hscatt
    have hB : B.ncard = 1 :=
      ncard_offDiag_graphStabilizer_even_of_notMem hchar ht hn ht_even hJc hm hm0 hnot
    have hgcd : Nat.gcd t 2 = 2 := by
      rcases ht_even with ⟨r, rfl⟩; exact Nat.gcd_eq_right ⟨r, by omega⟩
    rw [hgcd, hB, mul_one]
  · have hB := ncard_offDiag_graphStabilizer_odd hchar hn ht_odd hJc hm hm0
    have hgcd : Nat.gcd t 2 = 1 := Nat.Coprime.gcd_eq_one (by rcases ht_odd with ⟨r, rfl⟩; simp)
    rw [hgcd, pow_one, hB, sq]

end StabilizerChar

/-! ### 4. Remarks 3.3 & 3.4 -/

section Remarks

private noncomputable def graphStabilizerEquivFrobeniusPowTwo_of_all_diag {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {t J : ℕ} (hchar : ringChar F ≠ 2) (ht : 4 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) (hJc : Nat.Coprime J (2 * t)) {m : E}
    (hm : m ∈ midField F E t) (hm0 : m ≠ 0)
    (hdiag : ∀ A ∈ (quadrinomialMap F E t J m).graphStabilizer, A 0 1 = 0 ∧ A 1 0 = 0) :
    (quadrinomialMap F E t J m).graphStabilizer ≃+* frobeniusSubfield F E 2 := by
  let _ : Finite F := finite_base' F E
  have hgcd : Nat.gcd t 2 = 2 := by
    rcases ht_even with ⟨r, rfl⟩; exact Nat.gcd_eq_right ⟨r, by omega⟩
  have hzero : ∀ A ∈ (quadrinomialMap F E t J m).graphStabilizer,
      A 0 0 ∈ frobeniusSubfield F E 2 ∧ A = stabilizerMatrix F E J m (A 0 0) 0 := fun A hA ↦ by
    obtain ⟨a, ha, b, _, _, hA_eq⟩ :=
      (mem_graphStabilizer_quadrinomialMap_iff hchar ht hn hJc hm hm0 A).mp hA
    have hb0 : b = 0 := by have h := (hdiag A hA).1; rw [hA_eq] at h; exact h
    subst hb0; rw [hA_eq]; exact ⟨by rwa [hgcd] at ha, rfl⟩
  have hσ_pos : 0 < Nat.card F ^ J := pow_pos Nat.card_pos J
  exact
    { toFun := fun A ↦ ⟨A.1 0 0, (hzero A.1 A.2).1⟩
      invFun := fun a ↦ ⟨stabilizerMatrix F E J m a.1 0,
        (mem_graphStabilizer_quadrinomialMap_iff hchar ht hn hJc hm hm0 _).mpr
          ⟨a.1, by rw [hgcd]; exact a.2, 0, by simp [zero_pow (pow_pos hσ_pos t).ne'],
            by simp [zero_pow (pow_pos hσ_pos 2).ne'], rfl⟩⟩
      left_inv := fun A ↦ Subtype.ext (hzero A.1 A.2).2.symm
      right_inv := fun a ↦ Subtype.ext rfl
      map_mul' := fun A B ↦ Subtype.ext (by
        change (A.1 * B.1) 0 0 = A.1 0 0 * B.1 0 0
        rw [Matrix.mul_apply, Fin.sum_univ_two, (hdiag A.1 A.2).1, zero_mul, add_zero])
      map_add' := fun _ _ ↦ Subtype.ext rfl }

/-- **Remark 3.3 (scattered even case, including $t = 4$)** (`main.tex`, lines 612–615): for even
$t \ge 4$, if $\varphi_{m,\sigma}$ is scattered, then $\mathbb{S}_{m,\sigma} \cong
\mathbb{F}_{q^2}$. -/
noncomputable def graphStabilizerEquivFrobeniusPowTwo_of_isScattered {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] {t J : ℕ} (hchar : ringChar F ≠ 2) (ht : 4 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) (hJc : Nat.Coprime J (2 * t)) {m : E}
    (hm : m ∈ midField F E t) (hm0 : m ≠ 0)
    (hscatt : (quadrinomialMap F E t J m).IsScattered) :
    (quadrinomialMap F E t J m).graphStabilizer ≃+* frobeniusSubfield F E 2 :=
  graphStabilizerEquivFrobeniusPowTwo_of_all_diag hchar ht hn ht_even hJc hm hm0 (fun A hA ↦ by
    by_contra hnot
    obtain ⟨w, hw, hwm⟩ := (exists_nonDiag_graphStabilizer_even_iff hchar ht hn ht_even hJc hm
      hm0).mp ⟨A, hA, not_and_or.mp hnot⟩
    exact not_isScattered_of_mem_skewPowerSet hchar (by omega) hn hJc
      (mem_skewPowerSet.mpr ⟨w, hw, fun h0 ↦ by
        rw [h0, zero_pow (by omega)] at hwm; exact hm0 hwm.symm, hwm⟩) hscatt)

/-- **Remark 3.3(i)** (`main.tex`, lines 612, 616): when $t \ge 4$ is even and $m = 1$, every
matrix in $\mathbb{S}_{1,\sigma}$ is diagonal. -/
theorem graphStabilizer_quadrinomialMap_one_even {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 4 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) (hJc : Nat.Coprime J (2 * t)) :
    ∀ A ∈ (quadrinomialMap F E t J 1).graphStabilizer, A 0 1 = 0 ∧ A 1 0 = 0 := fun A hA ↦ by
  by_contra hnot
  obtain ⟨w, hw, hwm⟩ := (exists_nonDiag_graphStabilizer_even_iff hchar ht hn ht_even hJc
    (midField F E t).one_mem one_ne_zero).mp ⟨A, hA, not_and_or.mp hnot⟩
  have h1_in : (1 : E) ∈ skewPowerSet F E t (Nat.card F ^ J + 1) :=
    mem_skewPowerSet.mpr ⟨w, hw, fun h0 ↦ by
      rw [h0, zero_pow (by omega)] at hwm; exact one_ne_zero hwm.symm, hwm⟩
  rw [skewPowerSet_sigma_add_one_eq hchar hn ht_even hJc, Set.mem_ofPred_eq, one_pow] at h1_in
  exact two_ne_zero_ext (F := F) hchar (by have h : (1 : E) = -1 := h1_in.2; linear_combination h)

/-- **Remark 3.3(i), ring isomorphism** (`main.tex`, lines 612–616): for even $t \ge 4$,
$\mathbb{S}_{1,\sigma} \cong \mathbb{F}_{q^2}$. -/
noncomputable def graphStabilizerOneEquivFrobeniusPowTwo {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {t J : ℕ} (hchar : ringChar F ≠ 2) (ht : 4 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_even : Even t) (hJc : Nat.Coprime J (2 * t)) :
    (quadrinomialMap F E t J 1).graphStabilizer ≃+* frobeniusSubfield F E 2 :=
  graphStabilizerEquivFrobeniusPowTwo_of_all_diag hchar ht hn ht_even hJc
    (midField F E t).one_mem one_ne_zero (graphStabilizer_quadrinomialMap_one_even hchar ht hn
      ht_even hJc)

private lemma pow_natCard_add_self_iff_one_odd {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t J : ℕ} (hchar : ringChar F ≠ 2) (hn : Module.finrank F E = 2 * t)
    (ht_odd : Odd t) (hJc : Nat.Coprime J (2 * t)) {b : E} :
    (b = -b ^ ((Nat.card F ^ J) ^ t) ∧ b = (1 : E) ^ (Nat.card F ^ J - 1) *
        b ^ ((Nat.card F ^ J) ^ 2)) ↔ b ^ Nat.card F + b = 0 := by
  let _ : Finite F := finite_base' F E
  have hJo : Odd J := odd_of_coprime_two_mul hJc
  have hqo : Odd (Nat.card F) := (odd_and_three_le_natCard (F := F) (E := E) hchar).1
  refine ⟨fun ⟨hbW, hb2⟩ ↦ ?_, fun hbq ↦ ?_⟩
  · rw [one_pow, one_mul, pow_sigma_pow, mul_comm J 2] at hb2
    have hb_neg : b ^ ((Nat.card F ^ J) ^ t) = -b := by linear_combination hbW
    have hb_in2 : b ∈ frobeniusSubfield F E 2 := by
      have heq : frobeniusSubfield F E (2 * J) = frobeniusSubfield F E 2 := by
        rw [frobeniusSubfield_eq_frobeniusPow, frobeniusSubfield_eq_frobeniusPow,
          IntermediateField.eq_iff_finrank_eq, IntermediateField.finrank_frobeniusPow,
          IntermediateField.finrank_frobeniusPow, hn,
          show Nat.gcd (2 * J) (2 * t) = 2 from by
            rw [Nat.gcd_mul_left, (hJc.coprime_dvd_right (dvd_mul_left t 2)).gcd_eq_one, mul_one],
          Nat.gcd_eq_left (dvd_mul_right 2 t)]
      exact heq ▸ mem_frobeniusSubfield.mpr hb2.symm
    rw [pow_frobenius_pow_half hn hJo, pow_sigma_eq_pow_natCard_of_mem_two ht_odd hb_in2] at hb_neg
    linear_combination hb_neg
  · have hq : b ^ Nat.card F = -b := eq_neg_of_add_eq_zero_left hbq
    have hb_in2 : b ∈ frobeniusSubfield F E 2 := mem_frobeniusSubfield.mpr
      (by rw [sq, pow_mul, hq, neg_pow, hqo.neg_one_pow, neg_one_mul, hq, neg_neg])
    have hpow_t := (pow_frobenius_pow_half hn hJo b).trans
      ((pow_sigma_eq_pow_natCard_of_mem_two ht_odd hb_in2).trans hq)
    have hb_J : b ^ (Nat.card F ^ J) = -b :=
      (pow_sigma_eq_pow_natCard_of_mem_two hJo hb_in2).trans hq
    refine ⟨by linear_combination hpow_t, ?_⟩
    rw [one_pow, one_mul, pow_sigma_pow, mul_comm J 2, two_mul, pow_add, pow_mul, hb_J, neg_pow,
      (hqo.pow).neg_one_pow, neg_one_mul, hb_J, neg_neg]

private lemma mem_graphStabilizer_one_three_forward {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {J : ℕ}
    (hn : Module.finrank F E = 2 * 3) (hJc : Nat.Coprime J (2 * 3))
    {A : Matrix (Fin 2) (Fin 2) E} (hA : A ∈ (quadrinomialMap F E 3 J 1).graphStabilizer) :
    ∃ a ∈ (⊥ : IntermediateField F E), ∃ b : E,
      b ^ Nat.card F + b = 0 ∧ A = stabilizerMatrix F E J 1 a b := by
  let _ : Finite F := finite_base' F E
  have h2 : (2 : E) ≠ 0 := two_ne_zero_ext (F := F) hchar
  have h4 : (4 : E) ≠ 0 := four_ne_zero_ext (F := F) hchar
  have hJo : Odd J := odd_of_coprime_two_mul hJc
  have hodd_neg : ∀ k : ℕ, (-1 : E) ^ ((Nat.card F ^ J) ^ k) = -1 := fun k ↦
    Odd.neg_one_pow ((odd_and_three_le_natCard (F := F) (E := E) hchar).1.pow.pow)
  set σ := Nat.card F ^ J with hσ_def
  have h6 : ∀ z : E, z ^ (σ ^ 6) = z := pow_sigma_pow_two_mul hn J
  rw [LinearMap.mem_graphStabilizer_iff] at hA
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hzero := FiniteField.eq_zero_of_forall_sum_frobeniusIter_eq_zero (hn ▸ hJc) _ fun x ↦ by
    rw [stabTerms_sum_eval (by decide) hn a b c d 1 x,
      ← stabilizer_poly_decomp (by decide) hn a b c d 1 x, hA x, sub_self]
  have hsum : ∀ k : ℕ, k < 6 →
      ((stabTerms F E 3 J a b c d 1).map fun p ↦ if p.1 = k then p.2 else 0).sum = 0 :=
    fun k hk ↦ by simpa using congrFun hzero ⟨k, hn ▸ hk⟩
  have s0 := hsum 0 (by decide); have s1 := hsum 1 (by decide)
  have s2 := hsum 2 (by decide); have s3 := hsum 3 (by decide); have s4 := hsum 4 (by decide)
  simp only [stabTerms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    one_pow, one_mul, ← hσ_def] at s0 s1 s2 s3 s4
  norm_num at s0 s1 s2 s3 s4
  have hu2v : (a ^ σ - a ^ (σ ^ 4)) + 2 * (b ^ (σ ^ 2) + b ^ (σ ^ 5)) = 0 := by
    linear_combination s1 + s4
  have hpow3 := congrArg (· ^ (σ ^ 3)) hu2v
  have h2_3 : (2 : E) ^ (σ ^ 3) = 2 := by
    rw [pow_sigma_pow]
    exact mem_frobeniusSubfield.mp
      (map_ofNat (algebraMap F E) 2 ▸ (frobeniusSubfield F E (J * 3)).algebraMap_mem 2)
  have hu_3 : (a ^ σ - a ^ (σ ^ 4)) ^ (σ ^ 3) = -(a ^ σ - a ^ (σ ^ 4)) := by
    rw [pow_sigma_pow, sub_pow_qpow, ← pow_sigma_pow, ← pow_sigma_pow, pow_sigma_succ,
      pow_sigma_pow_add, show 1 + 3 = 4 by rfl, show 4 + 3 = 6 + 1 by rfl,
      ← pow_sigma_pow_add (Nat.card F) J 6 1 a, h6, pow_one]; ring
  have hv_3 : (b ^ (σ ^ 2) + b ^ (σ ^ 5)) ^ (σ ^ 3) = b ^ (σ ^ 2) + b ^ (σ ^ 5) := by
    rw [pow_sigma_pow, add_pow_qpow, ← pow_sigma_pow, ← pow_sigma_pow, pow_sigma_pow_add,
      pow_sigma_pow_add, show 2 + 3 = 5 by rfl, show 5 + 3 = 6 + 2 by rfl,
      ← pow_sigma_pow_add (Nat.card F) J 6 2 b, h6]; ring
  rw [pow_sigma_pow, add_pow_qpow, mul_pow, ← pow_sigma_pow, ← pow_sigma_pow,
    ← pow_sigma_pow, h2_3, hu_3, hv_3,
    zero_pow (pow_ne_zero _ (pow_ne_zero _ Nat.card_pos.ne'))] at hpow3
  have hv0 : b ^ (σ ^ 2) + b ^ (σ ^ 5) = 0 :=
    mul_left_cancel₀ h4 (by linear_combination hu2v + hpow3)
  have hb_neg : b ^ (σ ^ 3) = -b := by
    have hp := congrArg (· ^ (σ ^ 4)) hv0
    rw [pow_sigma_pow, add_pow_qpow, ← pow_sigma_pow, ← pow_sigma_pow, pow_sigma_pow_add,
      pow_sigma_pow_add, show 2 + 4 = 6 by rfl, show 5 + 4 = 6 + 3 by rfl,
      ← pow_sigma_pow_add (Nat.card F) J 6 3 b, h6,
      zero_pow (pow_ne_zero _ (pow_ne_zero _ Nat.card_pos.ne'))] at hp
    rw [← hσ_def] at hp; linear_combination hp
  have hb4 : b ^ (σ ^ 4) = -(b ^ σ) := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, ← pow_sigma_pow_add (Nat.card F) J 3 1 b, ← hσ_def, pow_one,
      hb_neg, neg_pow, ← pow_one σ, hodd_neg 1, neg_one_mul]
  have hb5 : b ^ (σ ^ 5) = -(b ^ (σ ^ 2)) := by
    rw [show (5 : ℕ) = 3 + 2 by rfl, ← pow_sigma_pow_add (Nat.card F) J 3 2 b, hb_neg, neg_pow,
      hodd_neg 2, neg_one_mul]
  have hda : d = a ^ σ := by linear_combination -s1 + hv0
  have ha_sig : a ^ σ = a := by
    have ha2 : a ^ (σ ^ 2) = a ^ σ := by rw [hb4] at s2; linear_combination s2 + hda
    have hp := congrArg (· ^ (σ ^ 5)) ha2
    rw [pow_sigma_pow_add, show 2 + 5 = 6 + 1 by rfl, ← pow_sigma_pow_add (Nat.card F) J 6 1 a,
      h6, pow_one, pow_sigma_succ, show 1 + 5 = 6 by rfl, h6] at hp; exact hp
  have ha_bot : a ∈ (⊥ : IntermediateField F E) := by
    have heq : IntermediateField.frobeniusPow F E J = ⊥ := by
      rw [IntermediateField.frobeniusPow_eq_gcd, hn, hJc.gcd_eq_one,
        IntermediateField.frobeniusPow_one]
    exact heq ▸ IntermediateField.mem_frobeniusPow.mpr ha_sig
  have hb_sig : b ^ σ = -b := by
    have hb2_sig : b ^ (σ ^ 2) = -(b ^ σ) :=
      eq_neg_of_add_eq_zero_left
        (mul_left_cancel₀ h2 (by rw [hb5, hb4] at s3; linear_combination s3))
    have hp := congrArg (· ^ (σ ^ 5)) hb2_sig
    rw [pow_sigma_pow_add, show 2 + 5 = 6 + 1 by rfl, ← pow_sigma_pow_add (Nat.card F) J 6 1 b,
      h6, pow_one, neg_pow, hodd_neg 5, neg_one_mul, pow_sigma_succ, show 1 + 5 = 6 by rfl,
      h6] at hp; exact hp
  have hb2 : b ^ (σ ^ 2) = b := by
    rw [sq, pow_mul, hb_sig, neg_pow, ← pow_one σ, hodd_neg 1, neg_one_mul,
      pow_one, hb_sig, neg_neg]
  have hc_eq : c = 4 * 1 * b ^ σ := by
    rw [hb5, hb4, hb2, hb_sig] at s0; rw [hb_sig]; linear_combination -s0
  have hbq : b ^ Nat.card F + b = 0 :=
    (pow_natCard_add_self_iff_one_odd hchar hn ⟨1, rfl⟩ hJc).mp
      ⟨by linear_combination hb_neg, by rw [one_pow, one_mul, hb2]⟩
  refine ⟨a, ha_bot, b, hbq, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [a, b, c, d, hc_eq, hda, σ]

/-- **Remark 3.3(ii)** (`main.tex`, line 616): when $t \ge 3$ is odd and $m = 1$, a matrix lies
in $\mathbb{S}_{1,\sigma}$ iff it has the stabilizer template with $a \in \mathbb{F}_q$ and
$b^q + b = 0$. -/
theorem mem_graphStabilizer_quadrinomialMap_one_odd {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_odd : Odd t) (hJc : Nat.Coprime J (2 * t))
    (A : Matrix (Fin 2) (Fin 2) E) :
    A ∈ (quadrinomialMap F E t J 1).graphStabilizer ↔
      ∃ a ∈ (⊥ : IntermediateField F E), ∃ b : E,
        b ^ Nat.card F + b = 0 ∧ A = stabilizerMatrix F E J 1 a b := by
  let _ : Finite F := finite_base' F E
  have hgcd : Nat.gcd t 2 = 1 := Nat.Coprime.gcd_eq_one (by rcases ht_odd with ⟨r, rfl⟩; simp)
  rcases eq_or_lt_of_le ht with rfl | ht_gt3
  · refine ⟨mem_graphStabilizer_one_three_forward hchar hn hJc, fun ⟨a, ha, b, hbq, hA⟩ ↦ ?_⟩
    obtain ⟨hb1, hb2⟩ := (pow_natCard_add_self_iff_one_odd hchar hn ht_odd hJc).mpr hbq
    have ha_frob : a ∈ frobeniusSubfield F E (Nat.gcd 3 2) := by
      rwa [hgcd, frobeniusSubfield_eq_frobeniusPow, IntermediateField.frobeniusPow_one]
    exact hA ▸ stabilizerMatrix_mem_graphStabilizer hchar (by decide) hn hJc
      (midField F E 3).one_mem ha_frob hb1 hb2
  · rw [mem_graphStabilizer_quadrinomialMap_iff hchar (by omega) hn hJc (midField F E t).one_mem
      one_ne_zero, hgcd, frobeniusSubfield_eq_frobeniusPow, IntermediateField.frobeniusPow_one]
    exact ⟨fun ⟨a, ha, b, hb1, hb2, hA⟩ ↦
        ⟨a, ha, b, (pow_natCard_add_self_iff_one_odd hchar hn ht_odd hJc).mp ⟨hb1, hb2⟩, hA⟩,
      fun ⟨a, ha, b, hbq, hA⟩ ↦ by
        obtain ⟨hb1, hb2⟩ := (pow_natCard_add_self_iff_one_odd hchar hn ht_odd hJc).mpr hbq
        exact ⟨a, ha, b, hb1, hb2, hA⟩⟩

private lemma stabilizerMatrix_one_rank_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {t J : ℕ} (hchar : ringChar F ≠ 2) (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_odd : Odd t) (hJc : Nat.Coprime J (2 * t))
    (hmod4 : Nat.card F % 4 = 3) :
    ∃ A ∈ (quadrinomialMap F E t J 1).graphStabilizer, A.rank = 1 := by
  let _ : Finite F := finite_base' F E; let _ : Fintype F := Fintype.ofFinite F
  have hq := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hJo : Odd J := odd_of_coprime_two_mul hJc
  obtain ⟨z, hz0, hz_q, _, _⟩ := exists_anti_frobenius_in_two hchar ht_odd hn hJc
  have hz2_bot : z ^ 2 ∈ (⊥ : IntermediateField F E) := by
    rw [← IntermediateField.frobeniusPow_one F E, IntermediateField.mem_frobeniusPow, pow_one,
      sq, mul_pow, hz_q, neg_mul_neg]
  obtain ⟨r₀, hr₀_eq⟩ := IntermediateField.mem_bot.mp hz2_bot
  have hr₀0 : r₀ ≠ 0 := fun h0 ↦ pow_ne_zero 2 hz0 (by rw [← hr₀_eq, h0, map_zero])
  have hr₀_nsq : ¬ IsSquare r₀ := fun ⟨u, hu⟩ ↦ by
    have hu0 : u ≠ 0 := fun h0 ↦ hr₀0 (by rw [hu, h0, mul_zero])
    have hdvd : 2 ∣ Nat.card F - 1 := by rcases hq.1 with ⟨k, hk⟩; exact ⟨k, by omega⟩
    have hq_sub : z ^ (Nat.card F - 1) = -1 := mul_right_cancel₀ hz0 (by
      rw [← pow_succ, Nat.sub_add_cancel (by omega), hz_q, neg_one_mul])
    have hz1 : z ^ (Nat.card F - 1) = 1 := by
      calc z ^ (Nat.card F - 1) = (z ^ 2) ^ ((Nat.card F - 1) / 2) := by
            rw [← pow_mul, Nat.mul_div_cancel' hdvd]
        _ = algebraMap F E ((u ^ 2) ^ ((Nat.card F - 1) / 2)) := by
            rw [← hr₀_eq, ← map_pow, hu, ← sq]
        _ = algebraMap F E (u ^ (Nat.card F - 1)) := by rw [← pow_mul, Nat.mul_div_cancel' hdvd]
        _ = 1 := by
            rw [Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one u hu0, map_one]
    exact two_ne_zero_ext (F := F) hchar (by linear_combination hq_sub - hz1)
  have h2F : (2 : F) ≠ 0 := two_ne_zero_of_ringChar_ne_two hchar
  have h4_nsq : ¬ IsSquare (-(4 : F)⁻¹) := fun ⟨u, hu⟩ ↦ by
    have hns := FiniteField.isSquare_neg_one_iff.mp ⟨2 * u, by
      have h4F : (4 : F) = 2 * 2 := by norm_num
      calc -(1 : F) = 4 * -(4 : F)⁻¹ := by field_simp [h2F, h4F]
        _ = (2 * u) * (2 * u) := by rw [hu]; ring⟩
    rw [← Nat.card_eq_fintype_card] at hns; exact hns hmod4
  obtain ⟨c, hc⟩ : IsSquare (-(4 : F)⁻¹ * r₀⁻¹) := by
    rw [FiniteField.isSquare_iff hchar (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (by
      rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2F h2F))) (inv_ne_zero hr₀0)),
      ← Nat.card_eq_fintype_card, mul_pow,
      TauCeti.FiniteField.pow_card_div_two_eq_neg_one h4_nsq, inv_pow,
      TauCeti.FiniteField.pow_card_div_two_eq_neg_one hr₀_nsq, inv_neg, inv_one, neg_mul_neg,
      one_mul]
  set b : E := algebraMap F E c * z
  have hbq : b ^ Nat.card F + b = 0 := by
    have hc_mem := (IntermediateField.frobeniusPow_one F E ▸
      IntermediateField.mem_frobeniusPow).mp (IntermediateField.mem_bot.mpr ⟨c, rfl⟩)
    rw [pow_one] at hc_mem; rw [mul_pow, hc_mem, hz_q]; ring
  have h14b : 1 + 4 * b ^ 2 = 0 := by
    have hb2 : b ^ 2 = -(4 : E)⁻¹ := by
      calc b ^ 2 = algebraMap F E (c * c) * z ^ 2 := by rw [map_mul, sq b]; ring
        _ = algebraMap F E (-(4 : F)⁻¹ * (r₀⁻¹ * r₀)) := by
            rw [← hc, ← hr₀_eq, ← map_mul]; ring_nf
        _ = -(4 : E)⁻¹ := by
            rw [inv_mul_cancel₀ hr₀0, mul_one, map_neg, map_inv₀, map_ofNat (algebraMap F E) 4]
    rw [hb2]; have h4 := four_ne_zero_ext (F := F) (E := E) hchar; field_simp [h4]; ring
  refine ⟨stabilizerMatrix F E J 1 1 b, (mem_graphStabilizer_quadrinomialMap_one_odd hchar ht hn
    ht_odd hJc _).mpr ⟨1, (⊥ : IntermediateField F E).one_mem, b, hbq, rfl⟩, ?_⟩
  set A := stabilizerMatrix F E J 1 1 b
  have hbq' : b ^ Nat.card F = -b := eq_neg_of_add_eq_zero_left hbq
  have hb_sig : b ^ (Nat.card F ^ J) = -b := (pow_sigma_eq_pow_natCard_of_mem_two hJo
    (mem_frobeniusSubfield.mpr (by rw [sq, pow_mul, hbq', neg_pow, hq.1.neg_one_pow,
      neg_one_mul, hbq', neg_neg]))).trans hbq'
  have hcol1 : A.col 1 = b • A.col 0 := by
    ext i; fin_cases i
    · simp [A]
    · change A 1 1 = b * A 1 0
      simp only [A, stabilizerMatrix_one_one, one_pow, stabilizerMatrix_one_zero, mul_one, hb_sig]
      linear_combination h14b
  have hspan : Submodule.span E (Set.range A.col) = E ∙ A.col 0 := by
    refine le_antisymm (Submodule.span_le.mpr ?_)
      (Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨0, rfl⟩))
    rintro _ ⟨j, rfl⟩; fin_cases j
    · exact Submodule.subset_span (Set.mem_singleton _)
    · change A.col 1 ∈ _; rw [hcol1]
      exact Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_singleton _))
  have hcol0_ne : A.col 0 ≠ 0 :=
    fun h0 ↦ (one_ne_zero (α := E)) (by simpa [A] using congrFun h0 0)
  rw [Matrix.rank_eq_finrank_span_cols, hspan, finrank_span_singleton hcol0_ne]

/-- **Remark 3.4** (`main.tex`, lines 619–623): for odd $t \ge 3$, $m = 1$, and
$|F| \equiv 3 \pmod 4$, rank-one matrices exist in $\mathbb{S}_{1,\sigma}$, and both $\ker(A)$ and
$\mathrm{Im}(A)$ define points in $\mathbb{P}_E(E \times E)$ of weight $t = n / 2$ with respect to
the graph of $\varphi_{1,\sigma}$. -/
theorem exists_rankOne_graphStabilizer_and_linearSetWeight_eq_half {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] (hchar : ringChar F ≠ 2) {t J : ℕ} (ht : 3 ≤ t)
    (hn : Module.finrank F E = 2 * t) (ht_odd : Odd t) (hJc : Nat.Coprime J (2 * t))
    (hmod4 : Nat.card F % 4 = 3) :
    (∃ A ∈ (quadrinomialMap F E t J 1).graphStabilizer, A.rank = 1) ∧
      ∀ A ∈ (quadrinomialMap F E t J 1).graphStabilizer, A.rank = 1 →
        (∀ (v : E × E) (hv : v ≠ 0), v ∈ LinearMap.ker (matrixProdLin A) →
          Projectivization.linearSetWeight E (LinearMap.graph (quadrinomialMap F E t J 1))
            (Projectivization.mk E v hv) = t) ∧
        (∀ (v : E × E) (hv : v ≠ 0), v ∈ LinearMap.range (matrixProdLin A) →
          Projectivization.linearSetWeight E (LinearMap.graph (quadrinomialMap F E t J 1))
            (Projectivization.mk E v hv) = t) := by
  let _ : Finite F := finite_base' F E
  refine ⟨stabilizerMatrix_one_rank_one hchar ht hn ht_odd hJc hmod4, fun A hA hrk ↦ ?_⟩
  have h2E := two_ne_zero_ext (F := F) (E := E) hchar
  have hq := odd_and_three_le_natCard (F := F) (E := E) hchar
  have hJo := odd_of_coprime_two_mul hJc
  have hdet0 : A.det = 0 := by_contra fun hne ↦ by
    have h2 := Matrix.rank_of_det_ne_zero hne; rw [hrk, Fintype.card_fin] at h2; omega
  have hAne0 : A ≠ 0 := fun h0 ↦ by rw [h0, Matrix.rank_zero] at hrk; omega
  obtain ⟨a, ha_bot, b, hbq, rfl⟩ :=
    (mem_graphStabilizer_quadrinomialMap_one_odd hchar ht hn ht_odd hJc A).mp hA
  have ha_q : a ^ Nat.card F = a := by
    have h := (IntermediateField.frobeniusPow_one F E ▸
      IntermediateField.mem_frobeniusPow).mp ha_bot; rwa [pow_one] at h
  have haJ : a ^ (Nat.card F ^ J) = a := pow_iter_fixed ha_q J
  have hbq' : b ^ Nat.card F = -b := eq_neg_of_add_eq_zero_left hbq
  have hb_in2 : b ∈ frobeniusSubfield F E 2 := mem_frobeniusSubfield.mpr (by
    rw [sq, pow_mul, hbq', neg_pow, hq.1.neg_one_pow, neg_one_mul, hbq', neg_neg])
  have hbJ := (pow_sigma_eq_pow_natCard_of_mem_two hJo hb_in2).trans hbq'
  have hdet_eq : a ^ 2 + 4 * b ^ 2 = 0 := by
    rw [Matrix.det_fin_two] at hdet0
    simp only [stabilizerMatrix_zero_zero, stabilizerMatrix_zero_one, stabilizerMatrix_one_zero,
      stabilizerMatrix_one_one, mul_one, haJ, hbJ] at hdet0; linear_combination hdet0
  have hb0 : b ≠ 0 := fun h0 ↦ hAne0 (by
    have ha0 : a = 0 := sq_eq_zero_iff.mp (by simpa [h0] using hdet_eq)
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [stabilizerMatrix, h0, ha0, zero_pow (pow_ne_zero J Nat.card_pos.ne')])
  have ha0 : a ≠ 0 := fun h0 ↦ hb0 (sq_eq_zero_iff.mp (mul_left_cancel₀
    (four_ne_zero_ext (F := F) hchar) (by
      rw [h0] at hdet_eq; simpa using hdet_eq)))
  have hbW : b ∈ skewSubspace F E t := mem_skewSubspace.mpr (by
    rw [pow_sigma_eq_pow_natCard_of_mem_two ht_odd hb_in2, hbq])
  have ha_mid : a ∈ midField F E t := frobeniusSubfield_gcd_two_le_midField t (by
    have hgcd : Nat.gcd t 2 = 1 := Nat.Coprime.gcd_eq_one (by rcases ht_odd with ⟨r, rfl⟩; simp)
    rwa [hgcd, frobeniusSubfield_eq_frobeniusPow, IntermediateField.frobeniusPow_one])
  have hweight : ∀ d : E, d ^ 2 = -4 → d ∈ skewSubspace F E t →
      Projectivization.linearSetWeight E (LinearMap.graph (quadrinomialMap F E t J 1))
        (Projectivization.mk E (1, d) (by simp)) = t := fun d hd2 hdW ↦ by
    rw [Projectivization.linearSetWeight_graph_mk_one]
    have hd0 : d ≠ 0 := fun h0 ↦ four_ne_zero_ext (F := F) hchar (by
      rw [h0, zero_pow (by decide)] at hd2; linear_combination hd2)
    have h2m : (2 : E) ∈ midField F E t :=
      map_ofNat (algebraMap F E) 2 ▸ (midField F E t).algebraMap_mem 2
    have hproj_ker : ∀ x : E, x ∈ LinearMap.ker (quadrinomialMap F E t J 1 -
        d • (LinearMap.id : E →ₗ[F] E)) ↔
        2 * (projMid F E t x) ^ (Nat.card F ^ (J * (t - 1))) = d * projSkew F E t x := fun x ↦ by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
        smul_eq_mul, sub_eq_zero]
      have hproj : x = projMid F E t x + projSkew F E t x := (projMid_add_projSkew hchar t x).symm
      have hm_x := projMid_mem_midField hn x; have hs_x := projSkew_mem_skewSubspace hn x
      have hx1_pow : (projMid F E t x) ^ (Nat.card F ^ (J * (t - 1))) ∈ midField F E t := by
        rw [mem_midField, ← pow_mul, mul_comm (Nat.card F ^ _), pow_mul, mem_midField.mp hm_x]
      have hlhs : quadrinomialMap F E t J 1 x = 2 * (projMid F E t x) ^ (Nat.card F ^ (J * (t - 1)))
          + 2 * (projSkew F E t x) ^ (Nat.card F ^ J) := by
        conv_lhs => rw [hproj]
        rw [quadrinomialMap_add_decomp (by omega) hn hJo 1 hm_x hs_x, mul_one]
      have hrhs : d * x = d * projSkew F E t x + projMid F E t x * d := by
        calc d * x = d * (projMid F E t x + projSkew F E t x) := congrArg (d * ·) hproj
          _ = d * projSkew F E t x + projMid F E t x * d := by ring
      refine ⟨fun hfx ↦ ?_, fun hm_eq ↦ ?_⟩
      · have h1 := (eq_projMid_and_projSkew_of_mem hchar ((midField F E t).mul_mem h2m hx1_pow)
          (mul_mem_skewSubspace_of_mem_midField h2m (pow_natCard_pow_mem_skewSubspace hs_x J))
          rfl).1
        have h2' := (eq_projMid_and_projSkew_of_mem hchar
          (mul_mem_midField_of_mem_skewSubspace hdW hs_x)
          (mul_mem_skewSubspace_of_mem_midField hm_x hdW) (hlhs.symm.trans (hfx.trans hrhs))).1
        exact h1.trans h2'.symm
      · have hd_sig : d ^ (Nat.card F ^ J) = -d := by
          have hd_bot : (d ^ 2) ^ (Nat.card F) = d ^ 2 := by
            have hb := (IntermediateField.frobeniusPow_one F E ▸
              IntermediateField.mem_frobeniusPow).mp (hd2 ▸ (⊥ : IntermediateField F E).neg_mem
                (map_ofNat (algebraMap F E) 4 ▸ (⊥ : IntermediateField F E).algebraMap_mem 4))
            rwa [pow_one] at hb
          have hsq : (d ^ (Nat.card F ^ J)) ^ 2 = d ^ 2 := by
            rw [← pow_mul, mul_comm, pow_mul, pow_iter_fixed hd_bot J]
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
          · exfalso
            have hd_t : d ^ ((Nat.card F ^ J) ^ t) = d := pow_iter_fixed hpos t
            rw [pow_frobenius_pow_half hn hJo] at hd_t
            exact hd0 ((mul_eq_zero.mp
              (by linear_combination (mem_skewSubspace.mp hdW) - hd_t)).resolve_left h2E)
          · exact hneg
        have hpow := congrArg (· ^ (Nat.card F ^ J)) hm_eq
        have h2pow : (2 : E) ^ (Nat.card F ^ J) = 2 := mem_frobeniusSubfield.mp
          (map_ofNat (algebraMap F E) 2 ▸ (frobeniusSubfield F E J).algebraMap_mem 2)
        have hJt : (J * (t - 1)) + J = J * t := by rw [← mul_add_one, Nat.sub_add_cancel (by omega)]
        rw [mul_pow, h2pow, ← pow_mul, ← pow_add, hJt, pow_natCard_pow_mul_half hn hJo,
          mem_midField.mp hm_x, mul_pow, hd_sig] at hpow
        have hskew_eq : 2 * (projSkew F E t x) ^ (Nat.card F ^ J) = projMid F E t x * d := by
          calc 2 * (projSkew F E t x) ^ (Nat.card F ^ J)
              = (d * (-d * (projSkew F E t x) ^ (Nat.card F ^ J))) * 2⁻¹ := by
                field_simp [h2E]
                linear_combination (projSkew F E t x) ^ (Nat.card F ^ J) * hd2
            _ = (d * (2 * projMid F E t x)) * 2⁻¹ := by rw [← hpow]
            _ = projMid F E t x * d := by field_simp [h2E]
        rw [hlhs, hrhs, hm_eq, hskew_eq]
    have hinj : Function.Injective (FiniteField.frobeniusIterLinearMap F E (J * (t - 1))) := by
      rw [injective_iff_map_eq_zero]; intro z hz
      rw [FiniteField.frobeniusIterLinearMap_apply] at hz; exact eq_zero_of_pow_eq_zero hz
    let invFrob : E ≃ₗ[F] E := LinearEquiv.ofBijective
      (FiniteField.frobeniusIterLinearMap F E (J * (t - 1)))
      ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    have hinv_app : ∀ y : E, (invFrob.symm y) ^ (Nat.card F ^ (J * (t - 1))) = y := fun y ↦ by
      have h := invFrob.apply_symm_apply y
      change (FiniteField.frobeniusIterLinearMap F E (J * (t - 1))) (invFrob.symm y) = y at h
      rwa [FiniteField.frobeniusIterLinearMap_apply] at h
    have hinv_mem : ∀ {y : E}, y ∈ midField F E t → invFrob.symm y ∈ midField F E t :=
      fun {y} hy ↦ by
        rw [mem_midField]; apply hinj; simp only [FiniteField.frobeniusIterLinearMap_apply]
        rw [← pow_mul, mul_comm (Nat.card F ^ t), pow_mul, hinv_app y, mem_midField.mp hy]
    let Φ : skewSubspace F E t →ₗ[F]
        LinearMap.ker (quadrinomialMap F E t J 1 - d • (LinearMap.id : E →ₗ[F] E)) :=
      { toFun := fun w ↦ ⟨invFrob.symm (2⁻¹ * d * w.1) + w.1, by
          have hm1 : 2⁻¹ * d * w.1 ∈ midField F E t := by
            rw [mul_assoc]
            exact (midField F E t).mul_mem ((midField F E t).inv_mem h2m)
              (mul_mem_midField_of_mem_skewSubspace hdW w.2)
          rw [hproj_ker]
          obtain ⟨hp1, hp2⟩ := eq_projMid_and_projSkew_of_mem hchar (hinv_mem hm1) w.2 rfl
          rw [← hp1, ← hp2, hinv_app]; field_simp [h2E]⟩
        map_add' := fun u v ↦ Subtype.ext (by simp [mul_add, map_add]; ring)
        map_smul' := fun c u ↦ Subtype.ext (by
          simp only [Submodule.coe_smul_of_tower, Algebra.smul_def, RingHom.id_apply]
          rw [show 2⁻¹ * d * (algebraMap F E c * u.1) = c • (2⁻¹ * d * u.1) by
            rw [Algebra.smul_def]; ring, map_smul, Algebra.smul_def]; ring) }
    have hΦ_bij : Function.Bijective Φ := by
      refine ⟨fun u v huv ↦ Subtype.ext ?_, fun ⟨x, hx⟩ ↦ ?_⟩
      · have hmem : ∀ w : skewSubspace F E t, invFrob.symm (2⁻¹ * d * w.1) ∈ midField F E t :=
          fun w ↦ hinv_mem (by
            rw [mul_assoc]
            exact (midField F E t).mul_mem ((midField F E t).inv_mem h2m)
              (mul_mem_midField_of_mem_skewSubspace hdW w.2))
        exact (eq_projMid_and_projSkew_of_mem hchar (hmem u) u.2 rfl).2.trans
          (eq_projMid_and_projSkew_of_mem hchar (hmem v) v.2 (congrArg Subtype.val huv)).2.symm
      · refine ⟨⟨projSkew F E t x, projSkew_mem_skewSubspace hn x⟩, Subtype.ext ?_⟩
        rw [hproj_ker] at hx
        have heq_m : invFrob.symm (2⁻¹ * d * projSkew F E t x) = projMid F E t x :=
          hinj (by simp only [FiniteField.frobeniusIterLinearMap_apply]
                   rw [hinv_app, mul_assoc, ← hx]; field_simp [h2E])
        dsimp [Φ]; rw [heq_m, projMid_add_projSkew hchar t x]
    rw [← (LinearEquiv.ofBijective Φ hΦ_bij).finrank_eq]
    exact (finrank_and_natCard_skewSubspace hchar hn).1
  refine ⟨fun v hv hker ↦ ?_, fun v hv hrg ↦ ?_⟩
  · rw [LinearMap.mem_ker, matrixProdLin_apply, Prod.ext_iff] at hker
    simp only [stabilizerMatrix_zero_zero, stabilizerMatrix_zero_one, Prod.fst_zero,
      Prod.snd_zero] at hker
    have hv1 : v.1 ≠ 0 := fun h0 ↦ hv (Prod.ext h0 ((mul_eq_zero.mp (by
      simpa [h0] using hker.1)).resolve_left hb0))
    have hv2 : v.2 = -(a * b⁻¹) * v.1 := mul_left_cancel₀ hb0 (by
      calc b * v.2 = -(a * v.1) := eq_neg_of_add_eq_zero_right hker.1
        _ = b * (-(a * b⁻¹) * v.1) := by field_simp [hb0])
    rw [(Projectivization.mk_eq_mk_iff' E v (1, -(a * b⁻¹)) hv (by simp)).mpr
      ⟨Units.mk0 v.1 hv1, Prod.ext (by simp) (by simp [hv2, mul_comm])⟩]
    exact hweight (-(a * b⁻¹)) (by field_simp [hb0]; linear_combination hdet_eq)
      ((skewSubspace F E t).neg_mem (mul_mem_skewSubspace_of_mem_midField ha_mid
        (inv_mem_skewSubspace hbW)))
  · obtain ⟨⟨x, y⟩, hxy⟩ := LinearMap.mem_range.mp hrg
    rw [matrixProdLin_apply] at hxy
    simp only [stabilizerMatrix_zero_zero, stabilizerMatrix_zero_one, stabilizerMatrix_one_zero,
      stabilizerMatrix_one_one, mul_one, haJ, hbJ] at hxy
    have hv1 : v.1 ≠ 0 := fun h0 ↦ hv (by
      have hv1_eq : a * x + b * y = 0 := by rw [← h0, ← hxy]
      have hmul : a * v.2 = 0 := by
        calc a * v.2 = a * (-4 * b * x + a * y) := by rw [← hxy]; ring
          _ = -4 * b * (a * x + b * y) + (a ^ 2 + 4 * b ^ 2) * y := by ring
          _ = 0 := by rw [hv1_eq, hdet_eq, mul_zero, zero_mul, add_zero]
      exact Prod.ext h0 ((mul_eq_zero.mp hmul).resolve_left ha0))
    have hv2 : v.2 = (a * b⁻¹) * v.1 := mul_left_cancel₀ hb0 (by
      calc b * v.2 = a * (a * x + b * y) - (a ^ 2 + 4 * b ^ 2) * x := by rw [← hxy]; ring
        _ = a * v.1 := by rw [← hxy, hdet_eq, zero_mul, sub_zero]
        _ = b * ((a * b⁻¹) * v.1) := by field_simp [hb0])
    rw [(Projectivization.mk_eq_mk_iff' E v (1, a * b⁻¹) hv (by simp)).mpr
      ⟨Units.mk0 v.1 hv1, Prod.ext (by simp) (by simp [hv2, mul_comm])⟩]
    exact hweight (a * b⁻¹) (by field_simp [hb0]; linear_combination hdet_eq)
      (mul_mem_skewSubspace_of_mem_midField ha_mid (inv_mem_skewSubspace hbW))

end Remarks

end Papers.arxiv_2402_14742
