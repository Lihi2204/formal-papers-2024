module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_1$", arXiv:2401.05677v1, https://arxiv.org/abs/2401.05677v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2401_05677.Defs
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Representations for Discrete Appell Functions

This module formalizes the Euler, Dirichlet-simplex, and Gamma integral representations of the two
discrete Appell functions $\mathcal{F}_1^{(1)}$ and $\mathcal{F}_1^{(2)}$, proved under standard
Lean axioms in the terminating discrete regime, using the canonical upstream Kampé de Fériet
series `Hypergeometric.kampeDeFeriet`.

## Main declarations

- `unitSimplex2`, `mulParams`, `mulParams_pochhammer_eq`: the closed 2-simplex
  `{(u, v) ∈ ℝ² | u ≥ 0, v ≥ 0, u + v ≤ 1}` and the `Fin k`-indexed Gauss-multiplication
  parameter tuple `i ↦ (-t + i) / k`.
- `beta_pochhammer_ratio`, `dirichlet_simplex_pochhammer_ratio`, `gamma_pochhammer_integral`:
  Beta, Dirichlet-simplex, and Gamma integral representations of Pochhammer symbols and ratios.
- `discreteAppell1_integral_euler`, `discreteAppell1_integral_simplex`: Euler and
  Dirichlet-simplex integral representations of $\mathcal{F}_1^{(1)}$.
- `discreteAppell1_gamma_a`, `discreteAppell1_gamma_b1`, `discreteAppell1_gamma_b2`,
  `discreteAppell1_gamma_neg_t1`, `discreteAppell1_gamma_neg_t2`: Gamma integral representations
  of $\mathcal{F}_1^{(1)}$.
- `discreteAppell2_integral_euler`, `discreteAppell2_integral_simplex`,
  `discreteAppell2_gamma_a`, `discreteAppell2_gamma_b1`, `discreteAppell2_gamma_b2`,
  `discreteAppell2_gamma_neg_t`: Euler, Dirichlet-simplex, and Gamma integral representations of
  $\mathcal{F}_1^{(2)}$.

## Source correspondence

Corresponds to Ravi Dwivedi and Vivek Sahai, *On the discrete analogues of Appell function $F_1$*
(`arXiv:2401.05677v1`), `main.tex`:
- Section 3.1 (`main.tex:264–394`): Theorem 3.1 (`main.tex:266–288`, proof `main.tex:289–360`),
  comprising the Euler integral eq. (3.19) (`main.tex:268–274`, using Beta ratio eq. (3.21),
  `main.tex:291–297`) and Dirichlet-simplex double integral eq. (3.20) (`main.tex:275–287`, using
  eq. (3.23), `main.tex:317–325`); together with the five Gamma integral representations
  eqs. (3.26)–(3.30) (`main.tex:362–389`, using the Gamma integral eq. (3.31), `main.tex:391–393`).
- Section 7.1 (`main.tex:802–843`): Euler (`main.tex:805–813`), Dirichlet-simplex
  (`main.tex:814–823`), and Gamma (`main.tex:824–842`) integral representations for
  $\mathcal{F}_1^{(2)}$.

## Formalization notes

Because the discrete double series diverge when $k_i \ge 1$ and $t_i \notin \mathbb{N}$ (resp.
$k \ge 1$ and $t \notin \mathbb{N}$) unless terminated by a negative-integer upper parameter
(see `Papers/arxiv_2401_05677/README.md`, `## Formalization Notes`, item 1), the Euler,
Dirichlet-simplex, and $\Gamma(a)$, $\Gamma(b_1)$, $\Gamma(b_2)$ representations are stated in the
terminating discrete regime $t_1, t_2 \in \mathbb{N}$ (resp. $t \in \mathbb{N}$), while the
$\Gamma(-t_1)$, $\Gamma(-t_2)$, and $\Gamma(-t)$ integrals (where $\mathrm{Re}(-t_i) > 0$ forces
$t_i \notin \mathbb{N}$) are stated in their sharp terminating regime $b_1 \in -\mathbb{N}$,
$b_2 \in -\mathbb{N}$, and $a \in -\mathbb{N}$ respectively.
-/

open scoped BigOperators
open MeasureTheory Set

namespace Papers.arxiv_2401_05677

public section

/-! ### Simplex domain and Gauss-multiplication parameter tuple -/

/-- The standard closed 2-simplex `{(u, v) ∈ ℝ² | u ≥ 0, v ≥ 0, u + v ≤ 1}`. -/
def unitSimplex2 : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

lemma unitSimplex2_def :
    unitSimplex2 = {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by rfl

@[simp]
lemma mem_unitSimplex2 (p : ℝ × ℝ) :
    p ∈ unitSimplex2 ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by rfl

/-- Parameter tuple `i ↦ (-t + i) / k` on `Fin k` arising from the Gauss multiplication formula
for `(-t)_{m k}`. -/
noncomputable def mulParams (t : ℂ) (k : ℕ) : Fin k → ℂ :=
  fun i => (-t + ((i : ℕ) : ℂ)) / (k : ℂ)

lemma mulParams_def (t : ℂ) (k : ℕ) :
    mulParams t k = fun (i : Fin k) => (-t + ((i : ℕ) : ℂ)) / (k : ℂ) := by rfl

@[simp]
lemma mulParams_apply (t : ℂ) (k : ℕ) (i : Fin k) :
    mulParams t k i = (-t + ((i : ℕ) : ℂ)) / (k : ℂ) := by rfl

private lemma ascPochhammer_eval_eq_pochhammer (u : ℂ) (n : ℕ) :
    (ascPochhammer ℂ n).eval u = pochhammer u n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih, pochhammer_succ_right]

/-- Termwise Gauss-multiplication identity for `mulParams`:
`((-k)^k)^m * ∏ i : Fin k, ((-t + i) / k)_m = (-1)^{m k} * (-t)_{m k}`. -/
lemma mulParams_pochhammer_eq (t : ℂ) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ((-(k : ℂ)) ^ k) ^ m * ∏ i : Fin k, pochhammer (mulParams t k i) m =
      (-1 : ℂ) ^ (m * k) * pochhammer (-t) (m * k) := by
  simp_rw [mulParams_apply]
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => pochhammer ((-t + (i : ℂ)) / (k : ℂ)) m) k,
    pochhammer_neg_mul_eq_prod t m hk,
    show ((-(k : ℂ)) ^ k) ^ m = (-1 : ℂ) ^ (m * k) * (k : ℂ) ^ (m * k) by
      rw [← pow_mul, mul_comm k m, show -(k : ℂ) = (-1 : ℂ) * (k : ℂ) by ring, mul_pow],
    mul_assoc]

private lemma mulParams_prod_pochhammer_eq_zero {N k m : ℕ} (hk : 0 < k) (hlt : N < m) :
    ∏ i : Fin k, pochhammer (mulParams (N : ℂ) k i) m = 0 := by
  have hmul := mulParams_pochhammer_eq (N : ℂ) hk m
  rw [pochhammer_neg_nat_eq_zero (lt_of_lt_of_le hlt (Nat.le_mul_of_pos_right m hk)),
    mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left
    (pow_ne_zero m (pow_ne_zero k (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)))))

private lemma finCons_mulParams_pochhammer_eq (α t : ℂ) {k : ℕ} (hk : 0 < k) (m : ℕ) :
    ((-(k : ℂ)) ^ k) ^ m *
      ∏ i : Fin (k + 1), pochhammer ((Fin.cons α (mulParams t k) : Fin (k + 1) → ℂ) i) m =
      pochhammer α m * ((-1 : ℂ) ^ (m * k) * pochhammer (-t) (m * k)) := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  linear_combination pochhammer α m * mulParams_pochhammer_eq t hk m

private lemma finCons_mulParams_prod_pochhammer_eq_zero (α : ℂ) {N k m : ℕ} (hk : 0 < k)
    (hlt : N < m) :
    ∏ i : Fin (k + 1), pochhammer ((Fin.cons α (mulParams (N : ℂ) k) : Fin (k + 1) → ℂ) i) m = 0 :=
  by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mulParams_prod_pochhammer_eq_zero hk hlt, mul_zero]

/-! ### Finite-sum reduction lemmas -/

private lemma discreteHypergeom_one_zero_eq_finset_sum (b : ℂ) (N : ℕ) {k : ℕ} (hk : 0 < k)
    (z : ℂ) :
    discreteHypergeom [b] [] (N : ℂ) k z = ∑ m ∈ Finset.range (N + 1),
      pochhammer b m * ((-1 : ℂ) ^ (m * k) * pochhammer (-(N : ℂ)) (m * k) * z ^ m /
        (m.factorial : ℂ)) := by
  rw [discreteHypergeom_def]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, div_one]
  refine tsum_eq_sum fun m hm => ?_
  have h1 : N + 1 ≤ m := by simpa [Finset.mem_range] using hm
  have h2 : m ≤ m * k := Nat.le_mul_of_pos_right m hk
  simp [pochhammer_neg_nat_eq_zero (by omega : N < m * k)]

private lemma discreteAppell1_eq_finset_sum_neg_b1_nat_t2 (a b₂ c t₁ : ℂ)
    (M₁ N₂ k₁ : ℕ) {k₂ : ℕ} (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a (-(M₁ : ℂ)) b₂ c t₁ (N₂ : ℂ) k₁ k₂ x y =
      ∑ p ∈ Finset.range (M₁ + 1) ×ˢ Finset.range (N₂ + 1),
        discreteAppell1Term a (-(M₁ : ℂ)) b₂ c t₁ (N₂ : ℂ) k₁ k₂ x y p := by
  rw [discreteAppell1_def]
  refine tsum_eq_sum fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with h1 | h2
  · rw [discreteAppell1Term_def, pochhammer_neg_nat_eq_zero (by omega : M₁ < p.1)]; simp
  · have : p.2 ≤ p.2 * k₂ := Nat.le_mul_of_pos_right p.2 hk₂
    rw [discreteAppell1Term_def, pochhammer_neg_nat_eq_zero (by omega : N₂ < p.2 * k₂)]; simp

private lemma discreteAppell1_eq_finset_sum_nat_t1_neg_b2 (a b₁ c t₂ : ℂ)
    (N₁ M₂ : ℕ) {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) (x y : ℂ) :
    discreteAppell1 a b₁ (-(M₂ : ℂ)) c (N₁ : ℂ) t₂ k₁ k₂ x y =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (M₂ + 1),
        discreteAppell1Term a b₁ (-(M₂ : ℂ)) c (N₁ : ℂ) t₂ k₁ k₂ x y p := by
  rw [discreteAppell1_def]
  refine tsum_eq_sum fun p hp => ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
  rcases hp with h1 | h2
  · have : p.1 ≤ p.1 * k₁ := Nat.le_mul_of_pos_right p.1 hk₁
    rw [discreteAppell1Term_def, pochhammer_neg_nat_eq_zero (by omega : N₁ < p.1 * k₁)]; simp
  · rw [discreteAppell1Term_def, pochhammer_neg_nat_eq_zero (by omega : M₂ < p.2)]; simp

private lemma kdf_coeff_eq {l m n l' : ℕ}
    (A : Fin l → ℂ) (B : Fin m → ℂ) (C : Fin n → ℂ) (D : Fin l' → ℂ) (p q : ℕ) :
    Hypergeometric.kampeDeFerietCoeff A B C D ![] ![] p q =
      ((∏ i, pochhammer (A i) (p + q)) * (∏ i, pochhammer (B i) p) *
        (∏ i, pochhammer (C i) q)) /
      ((∏ i, pochhammer (D i) (p + q)) * ((p.factorial : ℂ) * (q.factorial : ℂ))) := by
  rw [Hypergeometric.kampeDeFerietCoeff_def]
  simp only [ascPochhammer_eval_eq_pochhammer, Finset.univ_eq_empty, Finset.prod_empty, mul_one]

private lemma kdf_BC_eq_finset_sum {l m n l' : ℕ}
    (A : Fin l → ℂ) (B : Fin m → ℂ) (C : Fin n → ℂ) (D : Fin l' → ℂ)
    (N₁ N₂ k₁ k₂ : ℕ) (fB fC : ℕ → ℂ)
    (hB : ∀ p, ((-(k₁ : ℂ)) ^ k₁) ^ p * ∏ i, pochhammer (B i) p =
      fB p * ((-1 : ℂ) ^ (p * k₁) * pochhammer (-(N₁ : ℂ)) (p * k₁)))
    (hB0 : ∀ p, N₁ < p → ∏ i, pochhammer (B i) p = 0)
    (hC : ∀ q, ((-(k₂ : ℂ)) ^ k₂) ^ q * ∏ i, pochhammer (C i) q =
      fC q * ((-1 : ℂ) ^ (q * k₂) * pochhammer (-(N₂ : ℂ)) (q * k₂)))
    (hC0 : ∀ q, N₂ < q → ∏ i, pochhammer (C i) q = 0)
    (u₁ u₂ : ℂ) :
    Hypergeometric.kampeDeFeriet A B C D ![] ![]
      ((-(k₁ : ℂ)) ^ k₁ * u₁) ((-(k₂ : ℂ)) ^ k₂ * u₂) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((∏ i, pochhammer (A i) (p.1 + p.2)) * fB p.1 * fC p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂)) /
          ((∏ i, pochhammer (D i) (p.1 + p.2)) *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * u₁ ^ p.1 * u₂ ^ p.2 := by
  rw [Hypergeometric.kampeDeFeriet_def, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [kdf_coeff_eq]
    simp only [mul_pow]
    linear_combination (∏ i, pochhammer (A i) (p.1 + p.2)) /
      ((∏ i, pochhammer (D i) (p.1 + p.2)) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      u₁ ^ p.1 * u₂ ^ p.2 *
      (((-(k₂ : ℂ)) ^ k₂) ^ p.2 * (∏ i, pochhammer (C i) p.2) * hB p.1 +
        fB p.1 * (-1 : ℂ) ^ (p.1 * k₁) * pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * hC p.2)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    rw [kdf_coeff_eq]
    rcases hp with h1 | h2
    · rw [hB0 p.1 (by omega)]; simp
    · rw [hC0 p.2 (by omega)]; simp

private lemma kdf_A_eq_finset_sum {l m n l' : ℕ}
    (A : Fin l → ℂ) (B : Fin m → ℂ) (C : Fin n → ℂ) (D : Fin l' → ℂ)
    (N k : ℕ) (fA : ℕ → ℂ)
    (hA : ∀ r, ((-(k : ℂ)) ^ k) ^ r * ∏ i, pochhammer (A i) r =
      fA r * ((-1 : ℂ) ^ (r * k) * pochhammer (-(N : ℂ)) (r * k)))
    (hA0 : ∀ r, N < r → ∏ i, pochhammer (A i) r = 0)
    (u₁ u₂ : ℂ) :
    Hypergeometric.kampeDeFeriet A B C D ![] ![]
      ((-(k : ℂ)) ^ k * u₁) ((-(k : ℂ)) ^ k * u₂) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (fA (p.1 + p.2) * (∏ i, pochhammer (B i) p.1) * (∏ i, pochhammer (C i) p.2) *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k)) /
          ((∏ i, pochhammer (D i) (p.1 + p.2)) *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * u₁ ^ p.1 * u₂ ^ p.2 := by
  rw [Hypergeometric.kampeDeFeriet_def, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [kdf_coeff_eq]
    simp only [mul_pow]
    have hmul := hA (p.1 + p.2)
    rw [pow_add] at hmul
    linear_combination (∏ i, pochhammer (B i) p.1) * (∏ i, pochhammer (C i) p.2) /
      ((∏ i, pochhammer (D i) (p.1 + p.2)) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
      u₁ ^ p.1 * u₂ ^ p.2 * hmul
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
    rw [kdf_coeff_eq, hA0 (p.1 + p.2) (by omega)]; simp

/-! ### Core Beta, Dirichlet-simplex, and Gamma integral identities -/

private lemma gamma_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero (nonNegPole_ne_neg_nat (nonNegPole_of_re_pos hz))

private lemma re_add_nat_pos {z : ℂ} (hz : 0 < z.re) (n : ℕ) : 0 < (z + (n : ℂ)).re := by
  simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Beta integral representation of the Pochhammer ratio `(a)_k / (c)_k` for
`\mathrm{Re}(a) > 0` and `\mathrm{Re}(c - a) > 0`. -/
theorem beta_pochhammer_ratio {a c : ℂ} (ha : 0 < a.re) (hca : 0 < (c - a).re) (k : ℕ) :
    pochhammer a k / pochhammer c k =
      (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (a + (k : ℂ) - 1) * (1 - (u : ℂ)) ^ (c - a - 1) := by
  have hc : 0 < c.re := by linarith [Complex.sub_re c a]
  change _ = _ * Complex.betaIntegral (a + (k : ℂ)) (c - a)
  rw [Complex.betaIntegral_eq_Gamma_mul_div (a + (k : ℂ)) (c - a) (re_add_nat_pos ha k) hca,
    show a + (k : ℂ) + (c - a) = c + (k : ℂ) by ring,
    pochhammer_eq_Gamma_div (nonNegPole_of_re_pos ha) k,
    pochhammer_eq_Gamma_div (nonNegPole_of_re_pos hc) k]
  field_simp [gamma_ne_zero_of_re_pos ha, gamma_ne_zero_of_re_pos hc,
    gamma_ne_zero_of_re_pos hca, gamma_ne_zero_of_re_pos (re_add_nat_pos hc k)]

private def openSimplex2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

private lemma measurableSet_openSimplex2 : MeasurableSet openSimplex2 :=
  ((isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt (continuous_fst.add continuous_snd) continuous_const))).measurableSet

private lemma openSimplex2_ae_eq_unitSimplex2 :
    (openSimplex2 : Set (ℝ × ℝ)) =ᵐ[volume] unitSimplex2 := by
  refine ae_eq_set.mpr ⟨by simp [sdiff_eq_empty.mpr fun p (hp : p ∈ openSimplex2) =>
    show p ∈ unitSimplex2 from ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩], ?_⟩
  have hdiff : unitSimplex2 \ openSimplex2 ⊆ ({(0 : ℝ)} ×ˢ (univ : Set ℝ)) ∪
      ((univ : Set ℝ) ×ˢ {(0 : ℝ)}) ∪ {p : ℝ × ℝ | p.1 + p.2 = 1} := fun p ⟨hp, hno⟩ => by
    simp only [unitSimplex2, openSimplex2, mem_ofPred_eq, not_and_or, not_lt] at hp hno
    rcases hno with h1 | h2 | h3
    · exact Or.inl (Or.inl ⟨le_antisymm h1 hp.1, trivial⟩)
    · exact Or.inl (Or.inr ⟨trivial, le_antisymm h2 hp.2.1⟩)
    · exact Or.inr (le_antisymm hp.2.2 h3)
  refine measure_mono_null hdiff (measure_union_null (measure_union_null ?_ ?_) ?_)
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  · have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 = 1} :=
      (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    have hsec : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1}) = 0 := fun x => by
      rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1} = {1 - x} by
        ext y; simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff]
        constructor <;> intro h <;> linarith, Real.volume_singleton]
    simp_rw [hsec]; simp

private lemma beta_scaled_integrableOn {v w : ℂ} (hv : 0 < v.re) (hw : 0 < w.re)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun y : ℝ => (y : ℂ) ^ (v - 1) * ((a : ℂ) - y) ^ (w - 1)) (Ioo 0 a) := by
  have h0 : IntegrableOn (fun y : ℝ =>
      ((a⁻¹ * y : ℝ) : ℂ) ^ (v - 1) * (1 - ((a⁻¹ * y : ℝ) : ℂ)) ^ (w - 1)) (Ioc 0 a) := by
    refine (integrable_indicator_iff measurableSet_Ioc).mp
      ((((integrable_indicator_iff measurableSet_Ioc).mpr
        (Complex.betaIntegral_convergent hv hw).1).comp_mul_left' (inv_ne_zero ha.ne')).congr
        (Filter.Eventually.of_forall fun y => ?_))
    have hiff : a⁻¹ * y ∈ Ioc (0 : ℝ) 1 ↔ y ∈ Ioc (0 : ℝ) a := by
      simp only [mem_Ioc, inv_mul_eq_div, div_pos_iff_of_pos_right ha, div_le_one ha]
    by_cases hy : y ∈ Ioc (0 : ℝ) a <;> simp [indicator, hy, hiff.mpr, mt hiff.mp]
  refine IntegrableOn.congr_fun
    ((h0.mono_set Ioo_subset_Ioc_self).const_mul ((a : ℂ) ^ (v - 1) * (a : ℂ) ^ (w - 1)))
    (fun y hy => ?_) measurableSet_Ioo
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hy0 : 0 ≤ a⁻¹ * y := mul_nonneg (inv_nonneg.mpr ha.le) hy.1.le
  have hy1 : 0 ≤ 1 - a⁻¹ * y := by rw [sub_nonneg, inv_mul_eq_div, div_le_one ha]; exact hy.2.le
  calc (a : ℂ) ^ (v - 1) * (a : ℂ) ^ (w - 1) *
        (((a⁻¹ * y : ℝ) : ℂ) ^ (v - 1) * (1 - ((a⁻¹ * y : ℝ) : ℂ)) ^ (w - 1))
      = ((a : ℂ) * ((a⁻¹ * y : ℝ) : ℂ)) ^ (v - 1) *
          ((a : ℂ) * ((1 - a⁻¹ * y : ℝ) : ℂ)) ^ (w - 1) := by
          rw [Complex.mul_cpow_ofReal_nonneg ha.le hy0,
            Complex.mul_cpow_ofReal_nonneg ha.le hy1]; push_cast; ring
    _ = (y : ℂ) ^ (v - 1) * ((a : ℂ) - y) ^ (w - 1) := by
          push_cast; rw [← mul_assoc, mul_inv_cancel₀ ha', one_mul, mul_sub, mul_one,
            ← mul_assoc, mul_inv_cancel₀ ha', one_mul]

private lemma dirichlet_simplex_integrable_and_eq {u v w : ℂ}
    (hu : 0 < u.re) (hv : 0 < v.re) (hw : 0 < w.re) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1 : ℂ) ^ (u - 1) * (p.2 : ℂ) ^ (v - 1) *
        (1 - (p.1 : ℂ) - (p.2 : ℂ)) ^ (w - 1)) unitSimplex2 ∧
    ∫ p in unitSimplex2, (p.1 : ℂ) ^ (u - 1) * (p.2 : ℂ) ^ (v - 1) *
        (1 - (p.1 : ℂ) - (p.2 : ℂ)) ^ (w - 1) =
      Complex.Gamma u * Complex.Gamma v * Complex.Gamma w / Complex.Gamma (u + v + w) := by
  let f : ℝ × ℝ → ℂ := fun p =>
    (p.1 : ℂ) ^ (u - 1) * (p.2 : ℂ) ^ (v - 1) * (1 - (p.1 : ℂ) - (p.2 : ℂ)) ^ (w - 1)
  let g : ℝ × ℝ → ℂ := openSimplex2.indicator f
  have hmem : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, (x, y) ∈ openSimplex2 ↔ y ∈ Ioo (0 : ℝ) (1 - x) :=
    fun x hx y => ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
  have hnot : ∀ x ∉ Ioo (0 : ℝ) 1, ∀ y : ℝ, (x, y) ∉ openSimplex2 :=
    fun x hx y h => hx ⟨h.1, by linarith [h.2.1, h.2.2]⟩
  have hf_cont : ContinuousOn f openSimplex2 := by
    refine ContinuousOn.mul (ContinuousOn.mul
      (ContinuousOn.cpow (Complex.continuous_ofReal.comp continuous_fst).continuousOn
        continuousOn_const fun p hp => Complex.ofReal_mem_slitPlane.mpr hp.1)
      (ContinuousOn.cpow (Complex.continuous_ofReal.comp continuous_snd).continuousOn
        continuousOn_const fun p hp => Complex.ofReal_mem_slitPlane.mpr hp.2.1)) ?_
    refine ContinuousOn.cpow ((continuous_const.sub (Complex.continuous_ofReal.comp
      continuous_fst)).sub (Complex.continuous_ofReal.comp continuous_snd)).continuousOn
      continuousOn_const fun p hp => ?_
    rw [show (1 - (p.1 : ℂ) - (p.2 : ℂ)) = ((1 - p.1 - p.2 : ℝ) : ℂ) by push_cast; ring]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith [hp.2.2])
  have hg_eq : ∀ x ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, g (x, y) = (Ioo 0 (1 - x)).indicator
      (fun y => (x : ℂ) ^ (u - 1) * ((y : ℂ) ^ (v - 1) * (((1 - x : ℝ) : ℂ) - y) ^ (w - 1))) y := by
    intro x hx y; by_cases hy : y ∈ Ioo (0 : ℝ) (1 - x)
    · simp only [g, f, indicator_of_mem ((hmem x hx y).mpr hy), indicator_of_mem hy]
      rw [show 1 - (x : ℂ) - (y : ℂ) = ((1 - x : ℝ) : ℂ) - (y : ℂ) by push_cast; ring, mul_assoc]
    · simp [g, indicator_of_notMem (mt (hmem x hx y).mp hy), indicator_of_notMem hy]
  have hg_slice : ∀ x : ℝ, Integrable (fun y : ℝ => g (x, y)) := fun x => by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · exact ((integrable_indicator_iff measurableSet_Ioo).mpr
        ((beta_scaled_integrableOn hv hw (sub_pos.mpr hx.2)).const_mul _)).congr
        (Filter.Eventually.of_forall fun y => (hg_eq x hx y).symm)
    · simp_rw [show ∀ y : ℝ, g (x, y) = 0 from fun y => indicator_of_notMem (hnot x hx y) f]
      exact integrable_zero _ _ _
  have hnorm_slice : ∀ x : ℝ, ∫ y, ‖g (x, y)‖ = (Ioo (0 : ℝ) 1).indicator (fun x =>
      ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v + w - 1)‖ *
        (Complex.betaIntegral (v.re : ℂ) (w.re : ℂ)).re) x := fun x => by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
      have h1x : 0 < 1 - x := sub_pos.mpr hx.2
      have hcongr (y : ℝ) : ‖g (x, y)‖ = (Ioo 0 (1 - x)).indicator
          (fun y => x ^ (u.re - 1) * (y ^ (v.re - 1) * ((1 - x) - y) ^ (w.re - 1))) y := by
        rw [hg_eq x hx y]; by_cases hy : y ∈ Ioo (0 : ℝ) (1 - x)
        · simp only [indicator_of_mem hy, norm_mul]
          rw [show (((1 - x : ℝ) : ℂ) - (y : ℂ)) = (((1 - x) - y : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_cpow_eq_rpow_re_of_pos hy.1,
            Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hy.2])]; simp
        · simp [indicator_of_notMem hy]
      have hsc := Complex.betaIntegral_scaled (v.re : ℂ) (w.re : ℂ) h1x
      rw [intervalIntegral.integral_of_le h1x.le, integral_Ioc_eq_integral_Ioo,
        setIntegral_congr_fun measurableSet_Ioo
          (g := fun y : ℝ => ((y ^ (v.re - 1) * ((1 - x) - y) ^ (w.re - 1) : ℝ) : ℂ))
          (fun y hy => by
            dsimp only
            rw [show (((1 - x : ℝ) : ℂ) - (y : ℂ)) = (((1 - x) - y : ℝ) : ℂ) by push_cast; ring,
              Complex.ofReal_mul, Complex.ofReal_cpow hy.1.le,
              Complex.ofReal_cpow (by linarith [hy.2])]; push_cast; rfl),
        integral_complex_ofReal] at hsc
      have hre := congrArg Complex.re hsc
      rw [Complex.ofReal_re, show (((1 - x : ℝ) : ℂ) ^ ((v.re : ℂ) + (w.re : ℂ) - 1)) =
        (((1 - x) ^ (v.re + w.re - 1) : ℝ) : ℂ) by rw [Complex.ofReal_cpow h1x.le]; push_cast; rfl,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
      simp_rw [hcongr]
      rw [integral_indicator measurableSet_Ioo, integral_const_mul, hre, norm_mul,
        Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
        show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos h1x]
      simp [Complex.sub_re, Complex.add_re, mul_assoc]
    · rw [indicator_of_notMem hx]
      simp_rw [show ∀ y : ℝ, ‖g (x, y)‖ = 0 from fun y => by
        simp [g, indicator_of_notMem (hnot x hx y)]]; simp
  have hvw : 0 < (v + w).re := by rw [Complex.add_re]; linarith
  have hg_int : Integrable g := by
    rw [Measure.volume_eq_prod, integrable_prod_iff (show AEStronglyMeasurable g volume from
      (aestronglyMeasurable_indicator_iff measurableSet_openSimplex2).mpr
        (hf_cont.aestronglyMeasurable measurableSet_openSimplex2))]
    refine ⟨Filter.Eventually.of_forall hg_slice, ?_⟩
    simp_rw [hnorm_slice]
    exact (integrable_indicator_iff measurableSet_Ioo).mpr
      (((Complex.betaIntegral_convergent hu hvw).1.mono_set Ioo_subset_Ioc_self).norm.mul_const _)
  refine ⟨((integrable_indicator_iff measurableSet_openSimplex2).mp
    hg_int).congr_set_ae openSimplex2_ae_eq_unitSimplex2.symm, ?_⟩
  rw [← setIntegral_congr_set openSimplex2_ae_eq_unitSimplex2,
    ← integral_indicator measurableSet_openSimplex2]
  change ∫ p, g p = _
  rw [Measure.volume_eq_prod, integral_prod g hg_int]
  have hinner (x : ℝ) : ∫ y, g (x, y) = (Ioo (0 : ℝ) 1).indicator
      (fun x => (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v + w - 1) * Complex.betaIntegral v w) x := by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]; have h1x : 0 < 1 - x := sub_pos.mpr hx.2; simp_rw [hg_eq x hx]
      rw [integral_indicator measurableSet_Ioo, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le h1x.le, Complex.betaIntegral_scaled v w h1x,
        show ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) by push_cast; ring, mul_assoc]
    · rw [indicator_of_notMem hx]
      simp_rw [show ∀ y : ℝ, g (x, y) = 0 from fun y => indicator_of_notMem (hnot x hx y) f]; simp
  simp_rw [hinner]
  rw [integral_indicator measurableSet_Ioo, integral_mul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  change Complex.betaIntegral u (v + w) * Complex.betaIntegral v w = _
  rw [Complex.betaIntegral_eq_Gamma_mul_div u (v + w) hu hvw,
    Complex.betaIntegral_eq_Gamma_mul_div v w hv hw, show u + (v + w) = u + v + w by ring]
  field_simp [gamma_ne_zero_of_re_pos hvw]

/-- Dirichlet-simplex integral representation of `(b₁)_m (b₂)_n / (c)_{m + n}` for
`\mathrm{Re}(b₁) > 0`, `\mathrm{Re}(b₂) > 0`, and `\mathrm{Re}(c - b₁ - b₂) > 0`. -/
theorem dirichlet_simplex_pochhammer_ratio {b₁ b₂ c : ℂ}
    (hb₁ : 0 < b₁.re) (hb₂ : 0 < b₂.re) (hcb : 0 < (c - b₁ - b₂).re) (m n : ℕ) :
    pochhammer b₁ m * pochhammer b₂ n / pochhammer c (m + n) =
      (Complex.Gamma c /
        (Complex.Gamma b₁ * Complex.Gamma b₂ * Complex.Gamma (c - b₁ - b₂))) *
        ∫ p in unitSimplex2,
          (p.1 : ℂ) ^ (b₁ + (m : ℂ) - 1) * (p.2 : ℂ) ^ (b₂ + (n : ℂ) - 1) *
            (1 - (p.1 : ℂ) - (p.2 : ℂ)) ^ (c - b₁ - b₂ - 1) := by
  have hc : 0 < c.re := by simp only [Complex.sub_re] at hcb; linarith
  rw [(dirichlet_simplex_integrable_and_eq (re_add_nat_pos hb₁ m) (re_add_nat_pos hb₂ n) hcb).2,
    show b₁ + (m : ℂ) + (b₂ + (n : ℂ)) + (c - b₁ - b₂) = c + ((m + n : ℕ) : ℂ) by push_cast; ring,
    pochhammer_eq_Gamma_div (nonNegPole_of_re_pos hb₁) m,
    pochhammer_eq_Gamma_div (nonNegPole_of_re_pos hb₂) n,
    pochhammer_eq_Gamma_div (nonNegPole_of_re_pos hc) (m + n)]
  field_simp [gamma_ne_zero_of_re_pos hb₁, gamma_ne_zero_of_re_pos hb₂,
    gamma_ne_zero_of_re_pos hc, gamma_ne_zero_of_re_pos hcb,
    gamma_ne_zero_of_re_pos (re_add_nat_pos hc (m + n))]

/-- Gamma integral representation of the Pochhammer symbol `(a)_k` for
`\mathrm{Re}(a) > 0`. -/
theorem gamma_pochhammer_integral {a : ℂ} (ha : 0 < a.re) (k : ℕ) :
    pochhammer a k = (Complex.Gamma a)⁻¹ *
      ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a + (k : ℂ) - 1) := by
  rw [show ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a + (k : ℂ) - 1) =
        Complex.Gamma (a + (k : ℂ)) by rw [Complex.Gamma_eq_integral (re_add_nat_pos ha k)]; rfl,
    pochhammer_eq_Gamma_div (nonNegPole_of_re_pos ha) k, div_eq_inv_mul]

/-! ### Reusable finite-sum-under-integral helpers -/

private lemma cpow_sub_one_mul_pow {u : ℝ} (hu : 0 < u) (α : ℂ) (k : ℕ) :
    (u : ℂ) ^ (α - 1) * (u : ℂ) ^ k = (u : ℂ) ^ (α + (k : ℂ) - 1) := by
  rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hu.ne')]
  congr 1; ring

private lemma mul_integral_euler_finset_sum {ι : Type*} {a c : ℂ}
    (ha : 0 < a.re) (hca : 0 < (c - a).re) (S : Finset ι) (coeff : ι → ℂ) (deg : ι → ℕ) :
    (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) *
      ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
        ∑ i ∈ S, coeff i * (u : ℂ) ^ (deg i) =
      ∑ i ∈ S, coeff i * (pochhammer a (deg i) / pochhammer c (deg i)) := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc
      (g := fun u : ℝ => ∑ i ∈ S,
        coeff i * ((u : ℂ) ^ (a + (deg i : ℂ) - 1) * (1 - (u : ℂ)) ^ (c - a - 1)))
      (fun u hu => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [← cpow_sub_one_mul_pow hu.1 a (deg i)]; ring),
    integral_finsetSum S (fun i _ =>
      (Complex.betaIntegral_convergent (re_add_nat_pos ha (deg i)) hca).1.const_mul _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
      beta_pochhammer_ratio ha hca (deg i)]; ring

private lemma mul_integral_simplex_finset_sum {b₁ b₂ c : ℂ}
    (hb₁ : 0 < b₁.re) (hb₂ : 0 < b₂.re) (hcb : 0 < (c - b₁ - b₂).re)
    (S : Finset (ℕ × ℕ)) (coeff : ℕ × ℕ → ℂ) :
    (Complex.Gamma c / (Complex.Gamma b₁ * Complex.Gamma b₂ * Complex.Gamma (c - b₁ - b₂))) *
      ∫ p in unitSimplex2, (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
        (1 - (p.1 : ℂ) - (p.2 : ℂ)) ^ (c - b₁ - b₂ - 1) *
        ∑ q ∈ S, coeff q * (p.1 : ℂ) ^ q.1 * (p.2 : ℂ) ^ q.2 =
      ∑ q ∈ S, coeff q * (pochhammer b₁ q.1 * pochhammer b₂ q.2 / pochhammer c (q.1 + q.2)) := by
  rw [← setIntegral_congr_set openSimplex2_ae_eq_unitSimplex2,
    setIntegral_congr_fun measurableSet_openSimplex2
      (g := fun p : ℝ × ℝ => ∑ q ∈ S, coeff q * ((p.1 : ℂ) ^ (b₁ + (q.1 : ℂ) - 1) *
        (p.2 : ℂ) ^ (b₂ + (q.2 : ℂ) - 1) * (1 - (p.1 : ℂ) - (p.2 : ℂ)) ^ (c - b₁ - b₂ - 1)))
      (fun p hp => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by
          rw [← cpow_sub_one_mul_pow hp.1 b₁ q.1, ← cpow_sub_one_mul_pow hp.2.1 b₂ q.2]; ring),
    integral_finsetSum S (fun q _ =>
      ((dirichlet_simplex_integrable_and_eq (re_add_nat_pos hb₁ q.1) (re_add_nat_pos hb₂ q.2)
        hcb).1.congr_set_ae openSimplex2_ae_eq_unitSimplex2).const_mul _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by
    rw [integral_const_mul, setIntegral_congr_set openSimplex2_ae_eq_unitSimplex2,
      dirichlet_simplex_pochhammer_ratio hb₁ hb₂ hcb q.1 q.2]; ring

private lemma inv_Gamma_mul_integral_finset_sum {ι : Type*} {α : ℂ} (hα : 0 < α.re)
    (S : Finset ι) (coeff : ι → ℂ) (deg : ι → ℕ) :
    (Complex.Gamma α)⁻¹ * ∫ u in Ioi (0 : ℝ),
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (α - 1) * ∑ i ∈ S, coeff i * (u : ℂ) ^ (deg i) =
      ∑ i ∈ S, coeff i * pochhammer α (deg i) := by
  rw [setIntegral_congr_fun measurableSet_Ioi
      (g := fun u : ℝ => ∑ i ∈ S,
        coeff i * ((Real.exp (-u) : ℂ) * (u : ℂ) ^ (α + (deg i : ℂ) - 1)))
      (fun u hu => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by
          rw [← cpow_sub_one_mul_pow (mem_Ioi.mp hu) α (deg i)]; ring),
    integral_finsetSum S (fun i _ =>
      (Complex.GammaIntegral_convergent (re_add_nat_pos hα (deg i))).const_mul _),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_const_mul, gamma_pochhammer_integral hα (deg i)]; ring

private lemma inv_Gamma_kdf_BC {α : ℂ} (hα : 0 < α.re) {l m n l' : ℕ}
    (A : Fin l → ℂ) (B : Fin m → ℂ) (C : Fin n → ℂ) (D : Fin l' → ℂ)
    (N₁ N₂ k₁ k₂ e₁ e₂ : ℕ) (fB fC : ℕ → ℂ)
    (hB : ∀ p, ((-(k₁ : ℂ)) ^ k₁) ^ p * ∏ i, pochhammer (B i) p =
      fB p * ((-1 : ℂ) ^ (p * k₁) * pochhammer (-(N₁ : ℂ)) (p * k₁)))
    (hB0 : ∀ p, N₁ < p → ∏ i, pochhammer (B i) p = 0)
    (hC : ∀ q, ((-(k₂ : ℂ)) ^ k₂) ^ q * ∏ i, pochhammer (C i) q =
      fC q * ((-1 : ℂ) ^ (q * k₂) * pochhammer (-(N₂ : ℂ)) (q * k₂)))
    (hC0 : ∀ q, N₂ < q → ∏ i, pochhammer (C i) q = 0) (x y : ℂ) :
    (Complex.Gamma α)⁻¹ * ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (α - 1) *
      Hypergeometric.kampeDeFeriet A B C D ![] ![]
        ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) ^ e₁ * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) ^ e₂ * y) =
      ∑ p ∈ Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1),
        ((∏ i, pochhammer (A i) (p.1 + p.2)) * fB p.1 * fC p.2 *
          (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
          pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂)) /
          ((∏ i, pochhammer (D i) (p.1 + p.2)) *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 * pochhammer α (e₁ * p.1 + e₂ * p.2) := by
  rw [← inv_Gamma_mul_integral_finset_sum hα (Finset.range (N₁ + 1) ×ˢ Finset.range (N₂ + 1)) _
    (fun p => e₁ * p.1 + e₂ * p.2)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_; congr 1
  rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁), mul_assoc ((-(k₂ : ℂ)) ^ k₂),
    kdf_BC_eq_finset_sum A B C D N₁ N₂ k₁ k₂ fB fC hB hB0 hC hC0
      ((u : ℂ) ^ e₁ * x) ((u : ℂ) ^ e₂ * y)]
  exact Finset.sum_congr rfl fun p _ => by simp only [mul_pow, pow_add, pow_mul]; ring

private lemma inv_Gamma_kdf_A {α : ℂ} (hα : 0 < α.re) {l m n l' : ℕ}
    (A : Fin l → ℂ) (B : Fin m → ℂ) (C : Fin n → ℂ) (D : Fin l' → ℂ)
    (N k e₁ e₂ : ℕ) (fA : ℕ → ℂ)
    (hA : ∀ r, ((-(k : ℂ)) ^ k) ^ r * ∏ i, pochhammer (A i) r =
      fA r * ((-1 : ℂ) ^ (r * k) * pochhammer (-(N : ℂ)) (r * k)))
    (hA0 : ∀ r, N < r → ∏ i, pochhammer (A i) r = 0) (x y : ℂ) :
    (Complex.Gamma α)⁻¹ * ∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (α - 1) *
      Hypergeometric.kampeDeFeriet A B C D ![] ![]
        ((-(k : ℂ)) ^ k * (u : ℂ) ^ e₁ * x) ((-(k : ℂ)) ^ k * (u : ℂ) ^ e₂ * y) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        (fA (p.1 + p.2) * (∏ i, pochhammer (B i) p.1) * (∏ i, pochhammer (C i) p.2) *
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * pochhammer (-(N : ℂ)) ((p.1 + p.2) * k)) /
          ((∏ i, pochhammer (D i) (p.1 + p.2)) *
            (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
          x ^ p.1 * y ^ p.2 * pochhammer α (e₁ * p.1 + e₂ * p.2) := by
  rw [← inv_Gamma_mul_integral_finset_sum hα (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) _
    (fun p => e₁ * p.1 + e₂ * p.2)]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_; congr 1
  rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k),
    kdf_A_eq_finset_sum A B C D N k fA hA hA0 ((u : ℂ) ^ e₁ * x) ((u : ℂ) ^ e₂ * y)]
  exact Finset.sum_congr rfl fun p _ => by simp only [mul_pow, pow_add, pow_mul]; ring

private lemma neg_pow_pow (u : ℂ) (k m : ℕ) :
    ((-(u : ℂ)) ^ k) ^ m = (-1 : ℂ) ^ (m * k) * u ^ (m * k) := by
  rw [← pow_mul, mul_comm k m, show -(u : ℂ) = (-1 : ℂ) * u by ring, mul_pow]

private lemma inv_Gamma_kdf_of_term {α : ℂ} (hα : 0 < α.re) {l m n l' : ℕ}
    (S : Finset (ℕ × ℕ)) (A : Fin l → ℂ) (B : Fin m → ℂ) (C : Fin n → ℂ) (D : Fin l' → ℂ)
    (X Y : ℝ → ℂ) (coeff : ℕ × ℕ → ℂ) (deg : ℕ × ℕ → ℕ)
    (hterm : ∀ u : ℝ, ∀ p ∈ S,
      Hypergeometric.kampeDeFerietCoeff A B C D ![] ![] p.1 p.2 * (X u) ^ p.1 * (Y u) ^ p.2 =
        coeff p * (u : ℂ) ^ (deg p))
    (hzero : ∀ u : ℝ, ∀ p ∉ S,
      Hypergeometric.kampeDeFerietCoeff A B C D ![] ![] p.1 p.2 *
        (X u) ^ p.1 * (Y u) ^ p.2 = 0) :
    (Complex.Gamma α)⁻¹ * ∫ u in Ioi (0 : ℝ),
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (α - 1) *
        Hypergeometric.kampeDeFeriet A B C D ![] ![] (X u) (Y u) =
    ∑ p ∈ S, coeff p * pochhammer α (deg p) := by
  rw [setIntegral_congr_fun measurableSet_Ioi (g := fun u : ℝ =>
    (Real.exp (-u) : ℂ) * (u : ℂ) ^ (α - 1) * ∑ p ∈ S, coeff p * (u : ℂ) ^ (deg p))
    (fun u _ => congrArg _ (by
      rw [Hypergeometric.kampeDeFeriet_def, tsum_eq_sum (hzero u)]
      exact Finset.sum_congr rfl fun p hp => hterm u p hp))]
  exact inv_Gamma_mul_integral_finset_sum hα S coeff deg

/-! ### Euler and Dirichlet-simplex integrals for `\mathcal{F}_1^{(1)}` -/

/-- Euler integral representation of `\mathcal{F}_1^{(1)}` in the terminating discrete regime. -/
theorem discreteAppell1_integral_euler {a c : ℂ} (ha : 0 < a.re) (hca : 0 < (c - a).re)
    (b₁ b₂ : ℂ) (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
          discreteHypergeom [b₁] [] (N₁ : ℂ) k₁ ((u : ℂ) * x) *
          discreteHypergeom [b₂] [] (N₂ : ℂ) k₂ ((u : ℂ) * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p =>
    pochhammer b₁ p.1 * pochhammer b₂ p.2 * (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) *
      pochhammer (-(N₁ : ℂ)) (p.1 * k₁) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
      ((p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  rw [discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y,
    Finset.sum_congr rfl fun p _ => show discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y p
      = coeff p * (pochhammer a (p.1 + p.2) / pochhammer c (p.1 + p.2)) by
      rw [discreteAppell1Term_def]; simp only [coeff]; ring,
    ← mul_integral_euler_finset_sum ha hca _ coeff (fun p => p.1 + p.2)]
  congr 1; refine intervalIntegral.integral_congr fun u _ => ?_
  rw [discreteHypergeom_one_zero_eq_finset_sum b₁ N₁ hk₁,
    discreteHypergeom_one_zero_eq_finset_sum b₂ N₂ hk₂,
    mul_assoc ((u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1))]
  congr 1; symm; rw [Finset.sum_mul_sum, ← Finset.sum_product']
  exact Finset.sum_congr rfl fun p _ => by simp only [coeff, mul_pow, pow_add]; ring

/-- Dirichlet-simplex double integral representation of `\mathcal{F}_1^{(1)}` in the terminating
discrete regime. -/
theorem discreteAppell1_integral_simplex {b₁ b₂ c : ℂ}
    (hb₁ : 0 < b₁.re) (hb₂ : 0 < b₂.re) (hcb : 0 < (c - b₁ - b₂).re)
    (a : ℂ) (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma c / (Complex.Gamma b₁ * Complex.Gamma b₂ * Complex.Gamma (c - b₁ - b₂))) *
        ∫ p in unitSimplex2, (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
          (1 - (p.1 : ℂ) - (p.2 : ℂ)) ^ (c - b₁ - b₂ - 1) *
          Hypergeometric.kampeDeFeriet ![a] (mulParams (N₁ : ℂ) k₁) (mulParams (N₂ : ℂ) k₂)
            ![] ![] ![] ((-(k₁ : ℂ)) ^ k₁ * (p.1 : ℂ) * x)
            ((-(k₂ : ℂ)) ^ k₂ * (p.2 : ℂ) * y) := by
  let coeff : ℕ × ℕ → ℂ := fun q =>
    pochhammer a (q.1 + q.2) * (-1 : ℂ) ^ (q.1 * k₁) * (-1 : ℂ) ^ (q.2 * k₂) *
      pochhammer (-(N₁ : ℂ)) (q.1 * k₁) * pochhammer (-(N₂ : ℂ)) (q.2 * k₂) /
      ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) * x ^ q.1 * y ^ q.2
  rw [discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y,
    Finset.sum_congr rfl fun q _ => show discreteAppell1Term a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y q
      = coeff q * (pochhammer b₁ q.1 * pochhammer b₂ q.2 / pochhammer c (q.1 + q.2)) by
      rw [discreteAppell1Term_def]; simp only [coeff]; ring,
    ← mul_integral_simplex_finset_sum hb₁ hb₂ hcb _ coeff]
  congr 1; congr 1; funext p; congr 1; symm
  rw [mul_assoc ((-(k₁ : ℂ)) ^ k₁), mul_assoc ((-(k₂ : ℂ)) ^ k₂)]
  refine (kdf_BC_eq_finset_sum ![a] (mulParams (N₁ : ℂ) k₁) (mulParams (N₂ : ℂ) k₂) ![]
    N₁ N₂ k₁ k₂ (fun _ => 1) (fun _ => 1)
    (fun r => by rw [one_mul]; exact mulParams_pochhammer_eq (N₁ : ℂ) hk₁ r)
    (fun _ hr => mulParams_prod_pochhammer_eq_zero hk₁ hr)
    (fun r => by rw [one_mul]; exact mulParams_pochhammer_eq (N₂ : ℂ) hk₂ r)
    (fun _ hr => mulParams_prod_pochhammer_eq_zero hk₂ hr)
    ((p.1 : ℂ) * x) ((p.2 : ℂ) * y)).trans ?_
  exact Finset.sum_congr rfl fun q _ => by
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero, mul_one, one_mul,
      coeff, mul_pow]; ring

/-! ### Gamma integral representations for `\mathcal{F}_1^{(1)}` -/

/-- Gamma integral representation of `\mathcal{F}_1^{(1)}` in the parameter `a`. -/
theorem discreteAppell1_gamma_a {a : ℂ} (ha : 0 < a.re) (b₁ b₂ c : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma a)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a - 1) *
        Hypergeometric.kampeDeFeriet ![] (Fin.cons b₁ (mulParams (N₁ : ℂ) k₁))
          (Fin.cons b₂ (mulParams (N₂ : ℂ) k₂)) ![c] ![] ![]
          ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * (u : ℂ) * y) := by
  have h := inv_Gamma_kdf_BC ha ![] (Fin.cons b₁ (mulParams (N₁ : ℂ) k₁))
    (Fin.cons b₂ (mulParams (N₂ : ℂ) k₂)) ![c] N₁ N₂ k₁ k₂ 1 1
    (pochhammer b₁) (pochhammer b₂)
    (finCons_mulParams_pochhammer_eq b₁ (N₁ : ℂ) hk₁)
    (fun _ hr => finCons_mulParams_prod_pochhammer_eq_zero b₁ hk₁ hr)
    (finCons_mulParams_pochhammer_eq b₂ (N₂ : ℂ) hk₂)
    (fun _ hr => finCons_mulParams_prod_pochhammer_eq_zero b₂ hk₂ hr) x y
  simp only [pow_one, one_mul] at h
  rw [h, discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y]
  exact Finset.sum_congr rfl fun p _ => by
    rw [discreteAppell1Term_def]
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero, one_mul]; ring

/-- Gamma integral representation of `\mathcal{F}_1^{(1)}` in the parameter `b₁`. -/
theorem discreteAppell1_gamma_b1 {b₁ : ℂ} (hb₁ : 0 < b₁.re) (a b₂ c : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma b₁)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (b₁ - 1) *
        Hypergeometric.kampeDeFeriet ![a] (mulParams (N₁ : ℂ) k₁)
          (Fin.cons b₂ (mulParams (N₂ : ℂ) k₂)) ![c] ![] ![]
          ((-(k₁ : ℂ)) ^ k₁ * (u : ℂ) * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  have h := inv_Gamma_kdf_BC hb₁ ![a] (mulParams (N₁ : ℂ) k₁)
    (Fin.cons b₂ (mulParams (N₂ : ℂ) k₂)) ![c] N₁ N₂ k₁ k₂ 1 0
    (fun _ => 1) (pochhammer b₂)
    (fun r => by rw [one_mul]; exact mulParams_pochhammer_eq (N₁ : ℂ) hk₁ r)
    (fun _ hr => mulParams_prod_pochhammer_eq_zero hk₁ hr)
    (finCons_mulParams_pochhammer_eq b₂ (N₂ : ℂ) hk₂)
    (fun _ hr => finCons_mulParams_prod_pochhammer_eq_zero b₂ hk₂ hr) x y
  simp only [pow_one, pow_zero, mul_one, one_mul, zero_mul, add_zero] at h
  rw [h, discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y]
  exact Finset.sum_congr rfl fun p _ => by
    rw [discreteAppell1Term_def]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]; ring

/-- Gamma integral representation of `\mathcal{F}_1^{(1)}` in the parameter `b₂`. -/
theorem discreteAppell1_gamma_b2 {b₂ : ℂ} (hb₂ : 0 < b₂.re) (a b₁ c : ℂ)
    (N₁ N₂ : ℕ) {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a b₁ b₂ c (N₁ : ℂ) (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma b₂)⁻¹ * ∫ v in Set.Ioi (0 : ℝ), (Real.exp (-v) : ℂ) * (v : ℂ) ^ (b₂ - 1) *
        Hypergeometric.kampeDeFeriet ![a] (Fin.cons b₁ (mulParams (N₁ : ℂ) k₁))
          (mulParams (N₂ : ℂ) k₂) ![c] ![] ![]
          ((-(k₁ : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * (v : ℂ) * y) := by
  have h := inv_Gamma_kdf_BC hb₂ ![a] (Fin.cons b₁ (mulParams (N₁ : ℂ) k₁))
    (mulParams (N₂ : ℂ) k₂) ![c] N₁ N₂ k₁ k₂ 0 1
    (pochhammer b₁) (fun _ => 1)
    (finCons_mulParams_pochhammer_eq b₁ (N₁ : ℂ) hk₁)
    (fun _ hr => finCons_mulParams_prod_pochhammer_eq_zero b₁ hk₁ hr)
    (fun r => by rw [one_mul]; exact mulParams_pochhammer_eq (N₂ : ℂ) hk₂ r)
    (fun _ hr => mulParams_prod_pochhammer_eq_zero hk₂ hr) x y
  simp only [pow_one, pow_zero, mul_one, one_mul, zero_mul, zero_add] at h
  rw [h, discreteAppell1_eq_finset_sum a b₁ b₂ c le_rfl le_rfl hk₁ hk₂ x y]
  exact Finset.sum_congr rfl fun p _ => by
    rw [discreteAppell1Term_def]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]; ring

/-- Gamma integral representation of `\mathcal{F}_1^{(1)}` in the parameter `-t₁`. -/
theorem discreteAppell1_gamma_neg_t1 {t₁ : ℂ} (ht₁ : 0 < (-t₁).re) (a b₂ c : ℂ)
    (M₁ N₂ k₁ : ℕ) {k₂ : ℕ} (hk₂ : 0 < k₂) (x y : ℂ) :
    discreteAppell1 a (-(M₁ : ℂ)) b₂ c t₁ (N₂ : ℂ) k₁ k₂ x y =
      (Complex.Gamma (-t₁))⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-t₁ - 1) *
        Hypergeometric.kampeDeFeriet ![a] ![-(M₁ : ℂ)] (Fin.cons b₂ (mulParams (N₂ : ℂ) k₂))
          ![c] ![] ![] ((-(u : ℂ)) ^ k₁ * x) ((-(k₂ : ℂ)) ^ k₂ * y) := by
  rw [inv_Gamma_kdf_of_term ht₁ (Finset.range (M₁ + 1) ×ˢ Finset.range (N₂ + 1)) _ _ _ _ _ _
    (fun p => pochhammer a (p.1 + p.2) * pochhammer (-(M₁ : ℂ)) p.1 * pochhammer b₂ p.2 *
      (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-(N₂ : ℂ)) (p.2 * k₂) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2)
    (fun p => p.1 * k₁)
    (fun u p _ => by
      rw [kdf_coeff_eq]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, mul_pow]
      rw [neg_pow_pow]
      linear_combination pochhammer a (p.1 + p.2) * pochhammer (-(M₁ : ℂ)) p.1 /
        (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
        (-1 : ℂ) ^ (p.1 * k₁) * (u : ℂ) ^ (p.1 * k₁) * x ^ p.1 * y ^ p.2 *
        finCons_mulParams_pochhammer_eq b₂ (N₂ : ℂ) hk₂ p.2)
    (fun u p hp => by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rw [kdf_coeff_eq]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
      rcases hp with h1 | h2
      · rw [pochhammer_neg_nat_eq_zero (by omega : M₁ < p.1)]; simp
      · rw [finCons_mulParams_prod_pochhammer_eq_zero b₂ hk₂ (by omega : N₂ < p.2)]; simp),
    discreteAppell1_eq_finset_sum_neg_b1_nat_t2 a b₂ c t₁ M₁ N₂ k₁ hk₂ x y]
  exact Finset.sum_congr rfl fun p _ => by rw [discreteAppell1Term_def]; ring

/-- Gamma integral representation of `\mathcal{F}_1^{(1)}` in the parameter `-t₂`. -/
theorem discreteAppell1_gamma_neg_t2 {t₂ : ℂ} (ht₂ : 0 < (-t₂).re) (a b₁ c : ℂ)
    (N₁ M₂ : ℕ) {k₁ : ℕ} (hk₁ : 0 < k₁) (k₂ : ℕ) (x y : ℂ) :
    discreteAppell1 a b₁ (-(M₂ : ℂ)) c (N₁ : ℂ) t₂ k₁ k₂ x y =
      (Complex.Gamma (-t₂))⁻¹ * ∫ v in Set.Ioi (0 : ℝ), (Real.exp (-v) : ℂ) * (v : ℂ) ^ (-t₂ - 1) *
        Hypergeometric.kampeDeFeriet ![a] (Fin.cons b₁ (mulParams (N₁ : ℂ) k₁)) ![-(M₂ : ℂ)]
          ![c] ![] ![] ((-(k₁ : ℂ)) ^ k₁ * x) ((-(v : ℂ)) ^ k₂ * y) := by
  rw [inv_Gamma_kdf_of_term ht₂ (Finset.range (N₁ + 1) ×ˢ Finset.range (M₂ + 1)) _ _ _ _ _ _
    (fun p => pochhammer a (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer (-(M₂ : ℂ)) p.2 *
      (-1 : ℂ) ^ (p.1 * k₁) * (-1 : ℂ) ^ (p.2 * k₂) * pochhammer (-(N₁ : ℂ)) (p.1 * k₁) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2)
    (fun p => p.2 * k₂)
    (fun v p _ => by
      rw [kdf_coeff_eq]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, mul_pow]
      rw [neg_pow_pow (v : ℂ) k₂ p.2]
      linear_combination pochhammer a (p.1 + p.2) * pochhammer (-(M₂ : ℂ)) p.2 /
        (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
        (-1 : ℂ) ^ (p.2 * k₂) * (v : ℂ) ^ (p.2 * k₂) * x ^ p.1 * y ^ p.2 *
        finCons_mulParams_pochhammer_eq b₁ (N₁ : ℂ) hk₁ p.1)
    (fun v p hp => by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rw [kdf_coeff_eq]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
      rcases hp with h1 | h2
      · rw [finCons_mulParams_prod_pochhammer_eq_zero b₁ hk₁ (by omega : N₁ < p.1)]; simp
      · rw [pochhammer_neg_nat_eq_zero (by omega : M₂ < p.2)]; simp),
    discreteAppell1_eq_finset_sum_nat_t1_neg_b2 a b₁ c t₂ N₁ M₂ hk₁ k₂ x y]
  exact Finset.sum_congr rfl fun p _ => by rw [discreteAppell1Term_def]; ring

/-! ### Integral representations for `\mathcal{F}_1^{(2)}` -/

/-- Euler integral representation of `\mathcal{F}_1^{(2)}` in the terminating discrete regime. -/
theorem discreteAppell2_integral_euler {a c : ℂ} (ha : 0 < a.re) (hca : 0 < (c - a).re)
    (b₁ b₂ : ℂ) (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma c / (Complex.Gamma a * Complex.Gamma (c - a))) *
        ∫ u in (0 : ℝ)..1, (u : ℂ) ^ (a - 1) * (1 - (u : ℂ)) ^ (c - a - 1) *
          Hypergeometric.kampeDeFeriet (mulParams (N : ℂ) k) ![b₁] ![b₂] ![] ![] ![]
            ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * (u : ℂ) * y) := by
  let coeff : ℕ × ℕ → ℂ := fun p =>
    pochhammer b₁ p.1 * pochhammer b₂ p.2 * (-1 : ℂ) ^ ((p.1 + p.2) * k) *
      pochhammer (-(N : ℂ)) ((p.1 + p.2) * k) /
      ((p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2
  rw [discreteAppell2_eq_finset_sum a b₁ b₂ c le_rfl hk x y,
    Finset.sum_congr rfl fun p _ => show discreteAppell2Term a b₁ b₂ c (N : ℂ) k x y p =
      coeff p * (pochhammer a (p.1 + p.2) / pochhammer c (p.1 + p.2)) by
      rw [discreteAppell2Term_def]; simp only [coeff]; ring,
    ← mul_integral_euler_finset_sum ha hca _ coeff (fun p => p.1 + p.2)]
  congr 1; refine intervalIntegral.integral_congr fun u _ => ?_; congr 1; symm
  rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k)]
  refine (kdf_A_eq_finset_sum (mulParams (N : ℂ) k) ![b₁] ![b₂] ![] N k (fun _ => 1)
    (fun r => by rw [one_mul]; exact mulParams_pochhammer_eq (N : ℂ) hk r)
    (fun _ hr => mulParams_prod_pochhammer_eq_zero hk hr)
    ((u : ℂ) * x) ((u : ℂ) * y)).trans ?_
  exact Finset.sum_congr rfl fun p _ => by
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero, one_mul,
      coeff, mul_pow, pow_add]; ring

/-- Dirichlet-simplex double integral representation of `\mathcal{F}_1^{(2)}` in the terminating
discrete regime. -/
theorem discreteAppell2_integral_simplex {b₁ b₂ c : ℂ}
    (hb₁ : 0 < b₁.re) (hb₂ : 0 < b₂.re) (hcb : 0 < (c - b₁ - b₂).re)
    (a : ℂ) (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma c / (Complex.Gamma b₁ * Complex.Gamma b₂ * Complex.Gamma (c - b₁ - b₂))) *
        ∫ p in unitSimplex2, (p.1 : ℂ) ^ (b₁ - 1) * (p.2 : ℂ) ^ (b₂ - 1) *
          (1 - (p.1 : ℂ) - (p.2 : ℂ)) ^ (c - b₁ - b₂ - 1) *
          Hypergeometric.kampeDeFeriet (Fin.cons a (mulParams (N : ℂ) k)) ![] ![] ![] ![] ![]
            ((-(k : ℂ)) ^ k * (p.1 : ℂ) * x) ((-(k : ℂ)) ^ k * (p.2 : ℂ) * y) := by
  let coeff : ℕ × ℕ → ℂ := fun q =>
    pochhammer a (q.1 + q.2) * (-1 : ℂ) ^ ((q.1 + q.2) * k) *
      pochhammer (-(N : ℂ)) ((q.1 + q.2) * k) /
      ((q.1.factorial : ℂ) * (q.2.factorial : ℂ)) * x ^ q.1 * y ^ q.2
  rw [discreteAppell2_eq_finset_sum a b₁ b₂ c le_rfl hk x y,
    Finset.sum_congr rfl fun q _ => show discreteAppell2Term a b₁ b₂ c (N : ℂ) k x y q =
      coeff q * (pochhammer b₁ q.1 * pochhammer b₂ q.2 / pochhammer c (q.1 + q.2)) by
      rw [discreteAppell2Term_def]; simp only [coeff]; ring,
    ← mul_integral_simplex_finset_sum hb₁ hb₂ hcb _ coeff]
  congr 1; congr 1; funext p; congr 1; symm
  rw [mul_assoc ((-(k : ℂ)) ^ k), mul_assoc ((-(k : ℂ)) ^ k)]
  refine (kdf_A_eq_finset_sum (Fin.cons a (mulParams (N : ℂ) k)) ![] ![] ![] N k (pochhammer a)
    (finCons_mulParams_pochhammer_eq a (N : ℂ) hk)
    (fun _ hr => finCons_mulParams_prod_pochhammer_eq_zero a hk hr)
    ((p.1 : ℂ) * x) ((p.2 : ℂ) * y)).trans ?_
  exact Finset.sum_congr rfl fun q _ => by
    simp only [Fin.prod_univ_zero, mul_one, one_mul, coeff, mul_pow]; ring

/-- Gamma integral representation of `\mathcal{F}_1^{(2)}` in the parameter `a`. -/
theorem discreteAppell2_gamma_a {a : ℂ} (ha : 0 < a.re) (b₁ b₂ c : ℂ)
    (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma a)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a - 1) *
        Hypergeometric.kampeDeFeriet (mulParams (N : ℂ) k) ![b₁] ![b₂] ![c] ![] ![]
          ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * (u : ℂ) * y) := by
  have h := inv_Gamma_kdf_A ha (mulParams (N : ℂ) k) ![b₁] ![b₂] ![c] N k 1 1 (fun _ => 1)
    (fun r => by rw [one_mul]; exact mulParams_pochhammer_eq (N : ℂ) hk r)
    (fun _ hr => mulParams_prod_pochhammer_eq_zero hk hr) x y
  simp only [pow_one, one_mul] at h
  rw [h, discreteAppell2_eq_finset_sum a b₁ b₂ c le_rfl hk x y]
  exact Finset.sum_congr rfl fun p _ => by
    rw [discreteAppell2Term_def]
    simp only [Fin.prod_univ_one, Matrix.cons_val_zero]; ring

/-- Gamma integral representation of `\mathcal{F}_1^{(2)}` in the parameter `b₁`. -/
theorem discreteAppell2_gamma_b1 {b₁ : ℂ} (hb₁ : 0 < b₁.re) (a b₂ c : ℂ)
    (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma b₁)⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (b₁ - 1) *
        Hypergeometric.kampeDeFeriet (Fin.cons a (mulParams (N : ℂ) k)) ![] ![b₂] ![c] ![] ![]
          ((-(k : ℂ)) ^ k * (u : ℂ) * x) ((-(k : ℂ)) ^ k * y) := by
  have h := inv_Gamma_kdf_A hb₁ (Fin.cons a (mulParams (N : ℂ) k)) ![] ![b₂] ![c] N k 1 0
    (pochhammer a) (finCons_mulParams_pochhammer_eq a (N : ℂ) hk)
    (fun _ hr => finCons_mulParams_prod_pochhammer_eq_zero a hk hr) x y
  simp only [pow_one, pow_zero, mul_one, one_mul, zero_mul, add_zero] at h
  rw [h, discreteAppell2_eq_finset_sum a b₁ b₂ c le_rfl hk x y]
  exact Finset.sum_congr rfl fun p _ => by
    rw [discreteAppell2Term_def]
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero, mul_one]; ring

/-- Gamma integral representation of `\mathcal{F}_1^{(2)}` in the parameter `b₂`. -/
theorem discreteAppell2_gamma_b2 {b₂ : ℂ} (hb₂ : 0 < b₂.re) (a b₁ c : ℂ)
    (N : ℕ) {k : ℕ} (hk : 0 < k) (x y : ℂ) :
    discreteAppell2 a b₁ b₂ c (N : ℂ) k x y =
      (Complex.Gamma b₂)⁻¹ * ∫ v in Set.Ioi (0 : ℝ), (Real.exp (-v) : ℂ) * (v : ℂ) ^ (b₂ - 1) *
        Hypergeometric.kampeDeFeriet (Fin.cons a (mulParams (N : ℂ) k)) ![b₁] ![] ![c] ![] ![]
          ((-(k : ℂ)) ^ k * x) ((-(k : ℂ)) ^ k * (v : ℂ) * y) := by
  have h := inv_Gamma_kdf_A hb₂ (Fin.cons a (mulParams (N : ℂ) k)) ![b₁] ![] ![c] N k 0 1
    (pochhammer a) (finCons_mulParams_pochhammer_eq a (N : ℂ) hk)
    (fun _ hr => finCons_mulParams_prod_pochhammer_eq_zero a hk hr) x y
  simp only [pow_one, pow_zero, mul_one, one_mul, zero_mul, zero_add] at h
  rw [h, discreteAppell2_eq_finset_sum a b₁ b₂ c le_rfl hk x y]
  exact Finset.sum_congr rfl fun p _ => by
    rw [discreteAppell2Term_def]
    simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero, mul_one]; ring

/-- Gamma integral representation of `\mathcal{F}_1^{(2)}` in the parameter `-t`. -/
theorem discreteAppell2_gamma_neg_t {t : ℂ} (ht : 0 < (-t).re) (b₁ b₂ c : ℂ)
    (M k : ℕ) (x y : ℂ) :
    discreteAppell2 (-(M : ℂ)) b₁ b₂ c t k x y =
      (Complex.Gamma (-t))⁻¹ * ∫ u in Set.Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * (u : ℂ) ^ (-t - 1) *
        Hypergeometric.kampeDeFeriet ![-(M : ℂ)] ![b₁] ![b₂] ![c] ![] ![]
          ((-(u : ℂ)) ^ k * x) ((-(u : ℂ)) ^ k * y) := by
  rw [inv_Gamma_kdf_of_term ht (Finset.range (M + 1) ×ˢ Finset.range (M + 1)) _ _ _ _ _ _
    (fun p => pochhammer (-(M : ℂ)) (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 *
      (-1 : ℂ) ^ ((p.1 + p.2) * k) /
      (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) * x ^ p.1 * y ^ p.2)
    (fun p => (p.1 + p.2) * k)
    (fun u p _ => by
      rw [kdf_coeff_eq]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero, mul_pow]
      have hneg : ((-(u : ℂ)) ^ k) ^ p.1 * ((-(u : ℂ)) ^ k) ^ p.2 =
          (-1 : ℂ) ^ ((p.1 + p.2) * k) * (u : ℂ) ^ ((p.1 + p.2) * k) := by
        rw [← pow_add, neg_pow_pow]
      linear_combination pochhammer (-(M : ℂ)) (p.1 + p.2) * pochhammer b₁ p.1 * pochhammer b₂ p.2 /
        (pochhammer c (p.1 + p.2) * (p.1.factorial : ℂ) * (p.2.factorial : ℂ)) *
        x ^ p.1 * y ^ p.2 * hneg)
    (fun u p hp => by
      simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hp
      rw [kdf_coeff_eq]
      simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
      rw [pochhammer_neg_nat_eq_zero (by omega : M < p.1 + p.2)]; simp),
    discreteAppell2_eq_finset_sum_of_neg_nat_a b₁ b₂ c t M k x y]
  exact Finset.sum_congr rfl fun p _ => by rw [discreteAppell2Term_def]; ring

end

end Papers.arxiv_2401_05677
