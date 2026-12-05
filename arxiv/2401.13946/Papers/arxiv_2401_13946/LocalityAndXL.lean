module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, Zi-Han Chen, Chao-Yang Lu,
   Jian-Wei Pan, Ming-Cheng Chen, "A polynomial-time dissipation-based quantum algorithm for
   solving the ground states of a class of classically hard Hamiltonians", arXiv:2401.13946,
   https://arxiv.org/abs/2401.13946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Papers.arxiv_2401_13946.PropertiesAndExpansions
public import Papers.arxiv_2401_13946.VectorizationMeasurement
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Locality Counting, Pauli Symmetry, XL Ratio, and XXZ Model (`Sec. II.C`, `Appendix G`)

This module formalizes Section II.C and Appendix G (`main.tex:826-879`) of
Shang–Chen–Lu–Pan–Chen (`arXiv:2401.13946`):

- **`k`-local Pauli counting (`main.tex:829`)**: exact cardinality
  `#{p : Fin n → PauliLabel | pauliWeight p ≤ k} = N(n, k, 3) = ∑_{l=0}^k C(n, l) 3^l` and the
  polynomial upper bound `N(n, k, 3) ≤ (n^k / (2 k!)) (3^{k+1} - 1)` for all `k ≤ n`.
- **Bipartite Pauli completeness & `Eq. (ba2)` Formalization Note (`main.tex:830-833`)**:
  every `2n`-qubit matrix expands uniquely in `P_p ⊗ P_q`. For `Lᴴ L`, Hermiticity forces all
  coefficients `g_{p,q}` to be real, and exchange time-reversal symmetry `[Lᴴ L, ST] = 0` forces
  the **sharp signed symmetry** `g_{q,p} = (-1)^{n_Y(p) + n_Y(q)} g_{p,q}` (since `Y^* = -Y`).
  We also provide a concrete 1-qubit counterexample (`H = X + Y`, zero jump operators) showing
  that the literal unsigned claim `g_{p,q} = g_{q,p}^*` fails (`g_{X,Y} = 2 ≠ -2 = g_{Y,X}^*`).
- **XL over-defined ratio & exact asymptotics (`Eq. (ba4)`, `main.tex:839-843`)**:
  for fixed even locality `k = 2m` (`m ≥ 1`), as `n → ∞`,
  `N_e / N_u² → r(2m) = 36^m / (2 C(2m, m) (2 · 5^m + 3^m)²) ∈ (0, 1/2]`, with exact rational
  values `r(4) = 108 / 3481` (`5.677 < 1/√r(4) < 5.678`) and `r(6) = 5832 / 383645`
  (`8.110 < 1/√r(6) < 8.111`).
- **1D open-boundary XXZ model under decay (`Eq. (XXZ)`, `main.tex:846-849`)**:
  explicit construction of `xxzHamiltonian` and `xxzLindbladian`, proof of Hermiticity, and exact
  product steady state `|0⟩⟨0|^{⊗ N}`.
- **XL extension/linearization soundness and ground-energy-shift invariance (`main.tex:866-872`)**:
  exact degree bound `≤ D` and root/linearization correspondence for `xlExtension ℐ D`, plus
  invariance of non-identity Pauli coefficients under `H ↦ H + E₀ I`.

## Main definitions

* `Papers.arxiv_2401_13946.pauliWeight`, `localPauliCount`, `pauliYCount`: Pauli locality weight,
  counting function `N(n, k, b)`, and `Y`-factor count.
* `Papers.arxiv_2401_13946.pauliBipartiteCoeff`: bipartite Pauli expansion coefficient `g_{p,q}`.
* `Papers.arxiv_2401_13946.xlUnknowns`, `xlEquations`, `xlRatio`, `xlAsymptoticRatio`:
  XL multivariate-quadratic parameters and asymptotic over-definition ratio `Eq. (ba4)`.
* `Papers.arxiv_2401_13946.xxzHamiltonian`, `xxzLindbladian`: 1D XXZ model under decay
  (`Eq. (XXZ)`).
* `Papers.arxiv_2401_13946.xlExtension`: degree-`D` XL extension `ℐ'`.

## Main results

* `Papers.arxiv_2401_13946.card_pauliWeight_le_eq`, `localPauliCount_three_le`: exact count and
  polynomial upper bound (`main.tex:829`).
* `Papers.arxiv_2401_13946.groundHamiltonian_pauliBipartiteCoeff_symm`,
  `pauli_symmetry_literal_counterexample`: sharp repair and counterexample for `Eq. (ba2)`.
* `Papers.arxiv_2401_13946.tendsto_xlRatio`, `xlAsymptoticRatio_pos`,
  `xlAsymptoticRatio_le_half`, `xlAsymptoticRatio_two`, `xlAsymptoticRatio_three`: `Eq. (ba4)`.
* `Papers.arxiv_2401_13946.xxzLindbladian_allZero_isSteadyState`: exact steady state of
  `Eq. (XXZ)`.
* `Papers.arxiv_2401_13946.xlExtension_linearized_sound`: XL extension & linearization soundness.
-/

public section

namespace Papers.arxiv_2401_13946

open Matrix Finset Filter Topology Cslib.Quantum
open scoped Kronecker

/-! ### `k`-local Pauli counting (`Appendix G L829`) -/

/-- The Pauli locality weight (number of non-identity tensor factors) of an `n`-qubit Pauli
string. -/
def pauliWeight {n : ℕ} (p : Fin n → PauliLabel) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ p i ≠ .I).card

/-- The local operator counting function `N(n, k, b) = ∑_{l=0}^k C(n, l) b^l` (`Appendix G`). -/
def localPauliCount (n k b : ℕ) : ℕ :=
  ∑ l ∈ Finset.range (k + 1), n.choose l * b ^ l

/-- Number of `Y` factors in an `n`-qubit Pauli string. -/
def pauliYCount {n : ℕ} (p : Fin n → PauliLabel) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ p i = .Y).card

/-- Exact number of `n`-qubit Pauli strings of weight `l`: `C(n, l) 3^l`. -/
theorem card_pauliWeight_eq (n l : ℕ) :
    (Finset.univ.filter fun p : Fin n → PauliLabel ↦ pauliWeight p = l).card =
      n.choose l * 3 ^ l := by
  let supp : (Fin n → PauliLabel) → Finset (Fin n) := fun p ↦
    Finset.univ.filter fun i ↦ p i ≠ .I
  have hpart : (Finset.univ.filter fun p : Fin n → PauliLabel ↦ pauliWeight p = l) =
      (Finset.powersetCard l (Finset.univ : Finset (Fin n))).biUnion
        (fun S ↦ Finset.univ.filter fun p : Fin n → PauliLabel ↦ supp p = S) := by
    ext p
    simp [pauliWeight, supp]
  rw [hpart, Finset.card_biUnion]
  · have hfiber : ∀ S ∈ Finset.powersetCard l (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun p : Fin n → PauliLabel ↦ supp p = S).card = 3 ^ l := by
      intro S hS
      have hScard : S.card = l := (Finset.mem_powersetCard.mp hS).2
      let toNonI : Fin 3 → PauliLabel := fun j ↦ match j with
        | ⟨0, _⟩ => .X | ⟨1, _⟩ => .Y | ⟨2, _⟩ => .Z
      let fromNonI : PauliLabel → Fin 3 := fun q ↦ match q with
        | .X => 0 | .Y => 1 | .Z => 2 | .I => 0
      have hcard_eq : (Finset.univ.filter fun p : Fin n → PauliLabel ↦ supp p = S).card =
          (Finset.univ : Finset (S → Fin 3)).card := by
        refine Finset.card_bij
          (fun p _ (i : S) ↦ fromNonI (p i.1))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_)
          (fun f _ ↦ ?_)
        · have hs1 : supp p₁ = S := (Finset.mem_filter.mp hp₁).2
          have hs2 : supp p₂ = S := (Finset.mem_filter.mp hp₂).2
          funext i
          by_cases hi : i ∈ S
          · have h1 : p₁ i ≠ .I := by
              have : i ∈ supp p₁ := hs1.symm ▸ hi
              exact (Finset.mem_filter.mp this).2
            have h2 : p₂ i ≠ .I := by
              have : i ∈ supp p₂ := hs2.symm ▸ hi
              exact (Finset.mem_filter.mp this).2
            have hf := congrFun hEq ⟨i, hi⟩
            cases hp1i : p₁ i <;> cases hp2i : p₂ i <;>
              simp_all [fromNonI]
          · have h1 : p₁ i = .I := by
              by_contra hne
              exact hi (hs1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            have h2 : p₂ i = .I := by
              by_contra hne
              exact hi (hs2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
            rw [h1, h2]
        · refine ⟨fun i ↦ if hi : i ∈ S then toNonI (f ⟨i, hi⟩) else .I, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            ext i
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hi : i ∈ S
            · simp only [hi, ↓reduceDIte, iff_true]
              generalize f ⟨i, hi⟩ = v
              fin_cases v <;> simp [toNonI]
            · simp [hi]
          · funext ⟨i, hi⟩
            simp only [hi, ↓reduceDIte]
            generalize f ⟨i, hi⟩ = v
            fin_cases v <;> simp [toNonI, fromNonI]
      rw [hcard_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hScard]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  · intro S₁ _ S₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne (((Finset.mem_filter.mp hp₁).2).symm.trans (Finset.mem_filter.mp hp₂).2)

/-- Exact count of `k`-local `n`-qubit Pauli strings: `N(n, k, 3) = ∑_{l=0}^k C(n, l) 3^l`
(`Appendix G L829`). -/
theorem card_pauliWeight_le_eq (n k : ℕ) :
    (Finset.univ.filter fun p : Fin n → PauliLabel ↦ pauliWeight p ≤ k).card =
      localPauliCount n k 3 := by
  have hpart : (Finset.univ.filter fun p : Fin n → PauliLabel ↦ pauliWeight p ≤ k) =
      (Finset.range (k + 1)).biUnion
        (fun l ↦ Finset.univ.filter fun p : Fin n → PauliLabel ↦ pauliWeight p = l) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun h ↦ ⟨pauliWeight p, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨l, hl, hEq⟩ ↦ hEq ▸ Nat.lt_succ_iff.mp hl⟩
  rw [hpart, Finset.card_biUnion]
  · rw [localPauliCount]
    refine Finset.sum_congr rfl fun l _ ↦ card_pauliWeight_eq n l
  · intro l₁ _ l₂ _ hne
    exact Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦
      hne (((Finset.mem_filter.mp hp₁).2).symm.trans (Finset.mem_filter.mp hp₂).2)

/-- **Polynomial upper bound on `k`-local Pauli terms (`Appendix G L829`)**:
for all `k ≤ n`, `N(n, k, 3) ≤ (n^k / (2 k!)) * (3^{k+1} - 1)`. -/
theorem localPauliCount_three_le {n k : ℕ} (hkn : k ≤ n) :
    (localPauliCount n k 3 : ℝ) ≤
      (n : ℝ) ^ k / (2 * (k.factorial : ℝ)) * ((3 : ℝ) ^ (k + 1) - 1) := by
  have hchoose_le : ∀ l ≤ k, (n.choose l : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
    intro l hlk
    have hstep1 : (n.choose l : ℝ) ≤ (n : ℝ) ^ l / (l.factorial : ℝ) := by
      have hnat : n.choose l * l.factorial ≤ n ^ l := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n l
      have hreal : (n.choose l : ℝ) * (l.factorial : ℝ) ≤ (n : ℝ) ^ l := by exact_mod_cast hnat
      exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos l))).mpr hreal
    have hmono : ∀ m, l ≤ m → m ≤ k →
        (n : ℝ) ^ l / (l.factorial : ℝ) ≤ (n : ℝ) ^ m / (m.factorial : ℝ) := by
      intro m hlm hmk
      induction m with
      | zero =>
        have hl0 : l = 0 := by omega
        subst hl0; exact le_refl _
      | succ m ih =>
        by_cases hlm' : l ≤ m
        · refine le_trans (ih hlm' (by omega)) ?_
          have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
          have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          have hm1_le : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show m + 1 ≤ n by omega)
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ,
            div_le_div_iff₀ hfact_pos (mul_pos hm1_pos hfact_pos)]
          have hpow_nn : (0 : ℝ) ≤ (n : ℝ) ^ m := by positivity
          nlinarith [mul_nonneg hpow_nn (le_of_lt hfact_pos)]
        · have hle : l = m + 1 := by omega
          subst hle; exact le_refl _
    exact le_trans hstep1 (hmono k hlk (le_refl k))
  have hgeom : (∑ l ∈ Finset.range (k + 1), (3 : ℝ) ^ l) = ((3 : ℝ) ^ (k + 1) - 1) / 2 := by
    have h := geom_sum_mul (3 : ℝ) (k + 1)
    linarith
  have hsum : (localPauliCount n k 3 : ℝ) ≤
      ((n : ℝ) ^ k / (k.factorial : ℝ)) * ∑ l ∈ Finset.range (k + 1), (3 : ℝ) ^ l := by
    rw [localPauliCount, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (hchoose_le l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
      (by positivity)
  rw [hgeom] at hsum
  calc (localPauliCount n k 3 : ℝ)
      ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * (((3 : ℝ) ^ (k + 1) - 1) / 2) := hsum
    _ = (n : ℝ) ^ k / (2 * (k.factorial : ℝ)) * ((3 : ℝ) ^ (k + 1) - 1) := by ring

/-! ### Bipartite Pauli basis completeness & `Eq. (ba2)` symmetry (`Appendix G L830–833`) -/

/-- Transpose of an `n`-qubit Pauli string: `P_pᵀ = (-1)^{n_Y(p)} P_p`. -/
theorem nQubitPauli_transpose {n : ℕ} (p : Fin n → PauliLabel) :
    (nQubitPauli p)ᵀ = ((-1 : ℂ) ^ pauliYCount p) • nQubitPauli p := by
  ext x y
  simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, nQubitPauli_apply]
  have hfac : ∀ i : Fin n,
      pauliMatrix (p i) (y i) (x i) =
        (if p i = .Y then (-1 : ℂ) else 1) * pauliMatrix (p i) (x i) (y i) := fun i ↦ by
    have ht := congrFun (congrFun (pauliMatrix_transpose (p i)) (x i)) (y i)
    simp only [Matrix.transpose_apply] at ht
    rw [ht]
    by_cases hY : p i = .Y <;> simp [hY]
  simp_rw [hfac, Finset.prod_mul_distrib]
  congr 1
  rw [pauliYCount, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ p i = .Y)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ p i = .Y),
      (if p i = .Y then (-1 : ℂ) else 1) =
      (-1 : ℂ) ^ (Finset.univ.filter fun i ↦ p i = .Y).card := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2, Finset.prod_const]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬p i = .Y),
      (if p i = .Y then (-1 : ℂ) else 1) = 1 := by
    rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_right (Finset.mem_filter.mp hi).2,
      Finset.prod_const_one]
  rw [h1, h2, mul_one]

/-- Entrywise complex conjugate of an `n`-qubit Pauli string: `P_p^* = (-1)^{n_Y(p)} P_p`. -/
theorem nQubitPauli_map_star {n : ℕ} (p : Fin n → PauliLabel) :
    (nQubitPauli p).map star = ((-1 : ℂ) ^ pauliYCount p) • nQubitPauli p := by
  have hH : (nQubitPauli p).map star = (nQubitPauli p)ᵀ := by
    have heq := (nQubitPauli_isHermitian p).eq
    ext x y
    have hxy := congrFun (congrFun heq y) x
    simpa [Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply] using hxy
  rw [hH, nQubitPauli_transpose]

/-- Bipartite `2n`-qubit Pauli expansion coefficient `g_{p,q} = 2^{-2n} Tr((P_p ⊗ P_q) A)`
(`Appendix G Eq. (ba2)`). -/
noncomputable def pauliBipartiteCoeff {n : ℕ}
    (A : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)
    (p q : Fin n → PauliLabel) : ℂ :=
  ((2 : ℂ) ^ (2 * n))⁻¹ * (twoRegisterPauli p q * A).trace

private theorem sum_pauliMatrix_mul_eq (a b c d : Bool) :
    ∑ p : PauliLabel, pauliMatrix p a c * pauliMatrix p d b =
      if a = b ∧ c = d then (2 : ℂ) else 0 := by
  have hsum : ∀ f : PauliLabel → ℂ, ∑ p : PauliLabel, f p = f .I + f .X + f .Y + f .Z := fun f ↦ by
    have huniv : (Finset.univ : Finset PauliLabel) = {.I, .X, .Y, .Z} := by
      ext p; cases p <;> simp
    rw [huniv]
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [pauliMatrix_I, pauliMatrix_X, pauliMatrix_Y, pauliMatrix_Z,
      pauliX_apply, pauliY_apply, pauliZ_apply] <;> ring

private theorem sum_nQubitPauli_mul_eq {n : ℕ} (a b c d : Fin n → Bool) :
    ∑ p : Fin n → PauliLabel, nQubitPauli p a c * nQubitPauli p d b =
      if a = b ∧ c = d then (2 : ℂ) ^ n else 0 := by
  have hprod : ∑ p : Fin n → PauliLabel, nQubitPauli p a c * nQubitPauli p d b =
      ∏ i : Fin n, ∑ q : PauliLabel, pauliMatrix q (a i) (c i) * pauliMatrix q (d i) (b i) := by
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [nQubitPauli_apply, ← Finset.prod_mul_distrib]
  rw [hprod]
  simp_rw [sum_pauliMatrix_mul_eq]
  by_cases h : a = b ∧ c = d
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin n, ¬(a i = b i ∧ c i = d i) := by
      by_contra hall
      push Not at hall
      exact h ⟨funext fun i ↦ (hall i).1, funext fun i ↦ (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- **Completeness of the bipartite Pauli basis (`Appendix G Eq. (ba2)`)**:
every `2n`-qubit operator `A` equals `∑_{p,q} pauliBipartiteCoeff A p q • (P_p ⊗ P_q)`. -/
theorem eq_sum_pauliBipartiteCoeff {n : ℕ}
    (A : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ) :
    A = ∑ p : Fin n → PauliLabel, ∑ q : Fin n → PauliLabel,
      pauliBipartiteCoeff A p q • twoRegisterPauli p q := by
  ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliBipartiteCoeff,
    twoRegisterPauli_eq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, kroneckerMap_apply,
    Fintype.sum_prod_type]
  have hpull : (∑ p : Fin n → PauliLabel, ∑ q : Fin n → PauliLabel,
      ((2 : ℂ) ^ (2 * n))⁻¹ *
        (∑ c₁, ∑ c₂, ∑ d₁, ∑ d₂,
          nQubitPauli p c₁ d₁ * nQubitPauli q c₂ d₂ * A (d₁, d₂) (c₁, c₂)) *
        (nQubitPauli p a₁ b₁ * nQubitPauli q a₂ b₂)) =
      ((2 : ℂ) ^ (2 * n))⁻¹ *
        ∑ p : Fin n → PauliLabel, ∑ q : Fin n → PauliLabel,
          (∑ c₁, ∑ c₂, ∑ d₁, ∑ d₂,
            nQubitPauli p c₁ d₁ * nQubitPauli q c₂ d₂ * A (d₁, d₂) (c₁, c₂)) *
          (nQubitPauli p a₁ b₁ * nQubitPauli q a₂ b₂) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpull]
  have hswap :
      ∑ p : Fin n → PauliLabel, ∑ q : Fin n → PauliLabel,
        (∑ c₁ : Fin n → Bool, ∑ c₂ : Fin n → Bool,
          ∑ d₁ : Fin n → Bool, ∑ d₂ : Fin n → Bool,
            nQubitPauli p c₁ d₁ * nQubitPauli q c₂ d₂ * A (d₁, d₂) (c₁, c₂)) *
          (nQubitPauli p a₁ b₁ * nQubitPauli q a₂ b₂) =
      ∑ c₁ : Fin n → Bool, ∑ c₂ : Fin n → Bool,
        ∑ d₁ : Fin n → Bool, ∑ d₂ : Fin n → Bool,
          A (d₁, d₂) (c₁, c₂) *
            ((∑ p : Fin n → PauliLabel, nQubitPauli p a₁ b₁ * nQubitPauli p c₁ d₁) *
              (∑ q : Fin n → PauliLabel, nQubitPauli q a₂ b₂ * nQubitPauli q c₂ d₂)) := by
    have h1 : ∀ p q : Fin n → PauliLabel,
        (∑ c₁ : Fin n → Bool, ∑ c₂ : Fin n → Bool,
          ∑ d₁ : Fin n → Bool, ∑ d₂ : Fin n → Bool,
            nQubitPauli p c₁ d₁ * nQubitPauli q c₂ d₂ * A (d₁, d₂) (c₁, c₂)) *
          (nQubitPauli p a₁ b₁ * nQubitPauli q a₂ b₂) =
        ∑ c₁ : Fin n → Bool, ∑ c₂ : Fin n → Bool,
          ∑ d₁ : Fin n → Bool, ∑ d₂ : Fin n → Bool,
            A (d₁, d₂) (c₁, c₂) *
              ((nQubitPauli p a₁ b₁ * nQubitPauli p c₁ d₁) *
                (nQubitPauli q a₂ b₂ * nQubitPauli q c₂ d₂)) := fun p q ↦ by
      simp only [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
        Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ by ring
    simp_rw [h1]
    have hreord :
        ∀ f : (Fin n → PauliLabel) → (Fin n → PauliLabel) →
            (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → ℂ,
        ∑ p, ∑ q, ∑ c₁, ∑ c₂, ∑ d₁, ∑ d₂, f p q c₁ c₂ d₁ d₂ =
        ∑ c₁, ∑ c₂, ∑ d₁, ∑ d₂, ∑ p, ∑ q, f p q c₁ c₂ d₁ d₂ := fun f ↦ by
      let g : ((Fin n → PauliLabel) × (Fin n → PauliLabel)) →
          (((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool))) → ℂ :=
        fun pq cd ↦ f pq.1 pq.2 cd.1.1 cd.1.2 cd.2.1 cd.2.2
      have hL : ∑ pq, ∑ cd, g pq cd = ∑ p, ∑ q, ∑ c₁, ∑ c₂, ∑ d₁, ∑ d₂, f p q c₁ c₂ d₁ d₂ := by
        simp only [Fintype.sum_prod_type, g]
      have hR : ∑ cd, ∑ pq, g pq cd = ∑ c₁, ∑ c₂, ∑ d₁, ∑ d₂, ∑ p, ∑ q, f p q c₁ c₂ d₁ d₂ := by
        simp only [Fintype.sum_prod_type, g]
      rw [← hL, ← hR, Finset.sum_comm]
    rw [hreord]
    refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
      Finset.sum_congr rfl fun d₁ _ ↦ Finset.sum_congr rfl fun d₂ _ ↦ ?_
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hswap]
  simp_rw [sum_nQubitPauli_mul_eq]
  rw [Finset.sum_eq_single b₁]
  · rw [Finset.sum_eq_single b₂]
    · rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · simp only [↓reduceIte, and_self]
          rw [two_mul, pow_add]
          have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
          field_simp [h2n]
        · intro d₂ _ hd₂; simp [hd₂.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro d₁ _ hd₁
        refine Finset.sum_eq_zero fun d₂ _ ↦ by simp [hd₁.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro c₂ _ hc₂
      refine Finset.sum_eq_zero fun d₁ _ ↦ Finset.sum_eq_zero fun d₂ _ ↦ by simp [hc₂.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro c₁ _ hc₁
    refine Finset.sum_eq_zero fun c₂ _ ↦ Finset.sum_eq_zero fun d₁ _ ↦
      Finset.sum_eq_zero fun d₂ _ ↦ by simp [hc₁.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Sharp symmetry of `Lᴴ L` in the bipartite Pauli basis (`Appendix G Eq. (ba2)` repair)**:
for any `n`-qubit Lindbladian `ℒ`:
1. every coefficient `g_{p,q}` is real (`star g_{p,q} = g_{p,q}`), and
2. `g_{q,p} = (-1)^{n_Y(p) + n_Y(q)} g_{p,q}` (accounting for `Y^* = -Y`). -/
theorem groundHamiltonian_pauliBipartiteCoeff_symm {n : ℕ} {κ : Type*} [Fintype κ]
    (ℒ : Lindbladian (Fin n → Bool) κ) (p q : Fin n → PauliLabel) :
    star (pauliBipartiteCoeff ℒ.groundHamiltonian p q) =
      pauliBipartiteCoeff ℒ.groundHamiltonian p q ∧
    pauliBipartiteCoeff ℒ.groundHamiltonian q p =
      ((-1 : ℂ) ^ (pauliYCount p + pauliYCount q)) *
        pauliBipartiteCoeff ℒ.groundHamiltonian p q := by
  have hP_H : ∀ a b : Fin n → PauliLabel, (twoRegisterPauli a b)ᴴ = twoRegisterPauli a b := by
    intro a b
    rw [twoRegisterPauli_eq, kronecker_conjTranspose, (nQubitPauli_isHermitian a).eq,
      (nQubitPauli_isHermitian b).eq]
  have hreal : ∀ a b : Fin n → PauliLabel,
      star (pauliBipartiteCoeff ℒ.groundHamiltonian a b) =
        pauliBipartiteCoeff ℒ.groundHamiltonian a b := by
    intro a b
    simp only [pauliBipartiteCoeff, star_mul', star_inv₀, star_pow, Complex.star_def,
      map_ofNat]
    congr 1
    have htr : star (twoRegisterPauli a b * ℒ.groundHamiltonian).trace =
        ((twoRegisterPauli a b * ℒ.groundHamiltonian)ᴴ).trace := by
      rw [Matrix.trace_conjTranspose]
    rw [← Complex.star_def, htr, Matrix.conjTranspose_mul, (groundHamiltonian_isHermitian ℒ).eq,
      hP_H a b, Matrix.trace_mul_comm]
  refine ⟨hreal p q, ?_⟩
  have hsym := swapMatrix_mul_groundHamiltonian_conj_mul_swapMatrix ℒ
  have hS_conj :
      (twoRegisterPauli q p * ℒ.groundHamiltonian).trace =
        (twoRegisterPauli p q * ℒ.groundHamiltonian.map star).trace := by
    calc (twoRegisterPauli q p * ℒ.groundHamiltonian).trace
        = (twoRegisterPauli q p *
            (swapMatrix (Fin n → Bool) * ℒ.groundHamiltonian.map star *
              swapMatrix (Fin n → Bool))).trace := by rw [hsym]
      _ = ((twoRegisterPauli q p * swapMatrix (Fin n → Bool) *
            ℒ.groundHamiltonian.map star) * swapMatrix (Fin n → Bool)).trace := by
            simp only [Matrix.mul_assoc]
      _ = (swapMatrix (Fin n → Bool) *
            (twoRegisterPauli q p * swapMatrix (Fin n → Bool) *
              ℒ.groundHamiltonian.map star)).trace := Matrix.trace_mul_comm _ _
      _ = ((swapMatrix (Fin n → Bool) * twoRegisterPauli q p * swapMatrix (Fin n → Bool)) *
            ℒ.groundHamiltonian.map star).trace := by simp only [Matrix.mul_assoc]
      _ = (twoRegisterPauli p q * ℒ.groundHamiltonian.map star).trace := by
            rw [twoRegisterPauli_eq, swapMatrix_mul_kronecker_mul_swapMatrix, ← twoRegisterPauli_eq]
  have htr_star :
      (twoRegisterPauli p q * ℒ.groundHamiltonian.map star).trace =
        star ((twoRegisterPauli p q).map star * ℒ.groundHamiltonian).trace := by
    have hmap : ((twoRegisterPauli p q).map star * ℒ.groundHamiltonian).map star =
        twoRegisterPauli p q * ℒ.groundHamiltonian.map star := by
      ext r s
      simp only [Matrix.map_apply, Matrix.mul_apply, star_sum, star_mul', star_star]
    rw [← hmap]
    simp only [Matrix.trace, Matrix.diag_apply, star_sum, Matrix.map_apply]
  have hP_star : (twoRegisterPauli p q).map star =
      ((-1 : ℂ) ^ (pauliYCount p + pauliYCount q)) • twoRegisterPauli p q := by
    ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, twoRegisterPauli_eq,
      kroneckerMap_apply, star_mul', pow_add]
    have hp := congrFun (congrFun (nQubitPauli_map_star p) a₁) b₁
    have hq := congrFun (congrFun (nQubitPauli_map_star q) a₂) b₂
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hp hq
    rw [hp, hq]
    ring
  rw [pauliBipartiteCoeff, pauliBipartiteCoeff, hS_conj, htr_star, hP_star, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, star_mul']
  have hsign : star ((-1 : ℂ) ^ (pauliYCount p + pauliYCount q)) =
      (-1 : ℂ) ^ (pauliYCount p + pauliYCount q) := by
    rw [star_pow, star_neg, star_one]
  rw [hsign]
  have htr_real : star (twoRegisterPauli p q * ℒ.groundHamiltonian).trace =
      (twoRegisterPauli p q * ℒ.groundHamiltonian).trace := by
    have h := hreal p q
    simp only [pauliBipartiteCoeff, star_mul', star_inv₀, star_pow, Complex.star_def,
      map_ofNat] at h
    have hne : ((2 : ℂ) ^ (2 * n))⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ (by norm_num))
    exact mul_left_cancel₀ hne h
  rw [htr_real]
  ring

/-- **Formalization Note (`Appendix G Eq. (ba2)` literal counterexample)**:
for the 1-qubit purely Hamiltonian Lindbladian `H = X + Y` (zero jump operators),
`g_{X,Y} = 2` while `g_{Y,X}^* = -2`, refuting the literal unsigned claim `g_{ij} = g_{ji}^*`
in `main.tex:833`. -/
theorem pauli_symmetry_literal_counterexample :
    ∃ ℒ : Lindbladian (Fin 1 → Bool) Empty,
      let pX : Fin 1 → PauliLabel := fun _ ↦ .X
      let pY : Fin 1 → PauliLabel := fun _ ↦ .Y
      pauliBipartiteCoeff ℒ.groundHamiltonian pX pY = 2 ∧
      star (pauliBipartiteCoeff ℒ.groundHamiltonian pY pX) = -2 ∧
      pauliBipartiteCoeff ℒ.groundHamiltonian pX pY ≠
        star (pauliBipartiteCoeff ℒ.groundHamiltonian pY pX) := by
  let pX : Fin 1 → PauliLabel := fun _ ↦ .X
  let pY : Fin 1 → PauliLabel := fun _ ↦ .Y
  let H : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ := nQubitPauli pX + nQubitPauli pY
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, (nQubitPauli_isHermitian pX).eq,
      (nQubitPauli_isHermitian pY).eq]
  let ℒ : Lindbladian (Fin 1 → Bool) Empty :=
    { hamiltonian := H
      hamiltonian_isHermitian := hH_herm
      jumpOp := Empty.elim
      rate := Empty.elim
      rate_nonneg := fun k ↦ Empty.elim k }
  refine ⟨ℒ, ?_⟩
  have hHs : H.map star = nQubitPauli pX - nQubitPauli pY := by
    have hx : (nQubitPauli pX).map star = nQubitPauli pX := by
      rw [nQubitPauli_map_star]
      have hy0 : pauliYCount pX = 0 := by
        simp [pauliYCount, pX]
      simp [hy0]
    have hy : (nQubitPauli pY).map star = -nQubitPauli pY := by
      rw [nQubitPauli_map_star]
      have hy1 : pauliYCount pY = 1 := by
        simp [pauliYCount, pY]
      simp [hy1]
    ext a b
    have h1 := congrFun (congrFun hx a) b
    have h2 := congrFun (congrFun hy a) b
    simp only [H, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
      star_add] at h1 h2 ⊢
    rw [h1, h2]
    ring
  have hH2 : H * H = (2 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    have hXY : nQubitPauli pX * nQubitPauli pY + nQubitPauli pY * nQubitPauli pX = 0 := by
      ext a b
      simp only [Matrix.add_apply, Matrix.mul_apply, nQubitPauli_apply, Fin.prod_univ_one,
        pX, pY, Matrix.zero_apply]
      have hsum : ∀ f : (Fin 1 → Bool) → ℂ,
          ∑ z : Fin 1 → Bool, f z = f (fun _ ↦ false) + f (fun _ ↦ true) := fun f ↦ by
        let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
        rw [← Equiv.sum_comp e, Fintype.sum_bool, add_comm]
        congr 1
      rw [hsum, hsum]
      cases a 0 <;> cases b 0 <;>
        simp [pauliMatrix_X, pauliMatrix_Y, pauliX_apply, pauliY_apply]
    have hXX : nQubitPauli pX * nQubitPauli pX = 1 := nQubitPauli_mul_self pX
    have hYY : nQubitPauli pY * nQubitPauli pY = 1 := nQubitPauli_mul_self pY
    calc H * H = nQubitPauli pX * nQubitPauli pX +
          (nQubitPauli pX * nQubitPauli pY + nQubitPauli pY * nQubitPauli pX) +
          nQubitPauli pY * nQubitPauli pY := by
            simp only [H, add_mul, mul_add]; abel
      _ = (2 : ℂ) • 1 := by
            rw [hXX, hYY, hXY, add_zero]
            ext a b; simp [two_mul]
  have hHs2 : H.map star * H.map star = (2 : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    have hmap : (H * H).map star = H.map star * H.map star := by
      ext a b; simp [Matrix.map_apply, Matrix.mul_apply]
    rw [← hmap, hH2]
    ext a b
    by_cases hab : a = b
    · subst hab; simp [map_ofNat]
    · simp [hab]
  have hG : ℒ.groundHamiltonian =
      (4 : ℂ) • twoRegisterPauli (fun _ ↦ .I) (fun _ ↦ .I) -
      (2 : ℂ) • twoRegisterPauli pX pX + (2 : ℂ) • twoRegisterPauli pX pY -
      (2 : ℂ) • twoRegisterPauli pY pX + (2 : ℂ) • twoRegisterPauli pY pY := by
    have hHT : Hᵀ = H.map star := by
      ext a b
      have h := congrFun (congrFun hH_herm.eq b) a
      simpa [Matrix.transpose_apply, Matrix.map_apply, Matrix.conjTranspose_apply] using h.symm
    have hL : ℒ.liouvillian = (-Complex.I) • (H ⊗ₖ 1 - 1 ⊗ₖ H.map star) := by
      rw [Lindbladian.liouvillian_eq]
      simp [ℒ, hHT]
    have hHs_herm : (H.map star)ᴴ = H.map star := by
      rw [← hHT]
      ext a b
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
        congrFun (congrFun hH_herm.eq b) a
    have hLH : ℒ.liouvillianᴴ = Complex.I • (H ⊗ₖ 1 - 1 ⊗ₖ H.map star) := by
      rw [hL, Matrix.conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
      congr 1
      ext ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
      simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, kroneckerMap_apply, star_sub,
        star_mul', Matrix.one_apply]
      have h1 : star (H b₁ a₁) = H a₁ b₁ := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH_herm.eq a₁) b₁
      have h2 : star (H.map star b₂ a₂) = H.map star a₂ b₂ := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hHs_herm a₂) b₂
      simp only [Complex.star_def] at h1 h2 ⊢
      rw [h1, h2]
      by_cases h1e : b₁ = a₁ <;> by_cases h2e : b₂ = a₂ <;> simp [h1e, h2e, Ne.symm]
    have hI1 : nQubitPauli (fun _ : Fin 1 ↦ PauliLabel.I) = 1 := by
      ext a b
      simp only [nQubitPauli_apply, Fin.prod_univ_one, pauliMatrix_I, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · have h0 : a 0 ≠ b 0 := fun h ↦ hab (funext fun i ↦ by rw [Subsingleton.elim i 0]; exact h)
        simp [hab, h0]
    have hG_prod : ℒ.groundHamiltonian =
        (H * H) ⊗ₖ 1 - (2 : ℂ) • (H ⊗ₖ H.map star) + 1 ⊗ₖ (H.map star * H.map star) := by
      rw [Lindbladian.groundHamiltonian_eq, hLH, hL, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hI : Complex.I * -Complex.I = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      rw [hI, one_smul, sub_mul, mul_sub, mul_sub, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp only [Matrix.one_mul, Matrix.mul_one]
      ext r s
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hG_prod, hH2, hHs2]
    ext ⟨r₁, r₂⟩ ⟨s₁, s₂⟩
    simp only [twoRegisterPauli_eq, hI1, H, hHs, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    ring
  have hcoeff : ∀ a b : Fin 1 → PauliLabel,
      pauliBipartiteCoeff ℒ.groundHamiltonian a b =
        (if a = (fun _ ↦ .I) ∧ b = (fun _ ↦ .I) then (4 : ℂ) else 0) -
        (if a = pX ∧ b = pX then 2 else 0) +
        (if a = pX ∧ b = pY then 2 else 0) -
        (if a = pY ∧ b = pX then 2 else 0) +
        (if a = pY ∧ b = pY then 2 else 0) := by
    intro a b
    rw [pauliBipartiteCoeff, hG]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, twoRegisterPauli_eq, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, trace_nQubitPauli_mul]
    have hterm : ∀ (c : ℂ) (p q : Fin 1 → PauliLabel),
        ((2 : ℂ) ^ (2 * 1))⁻¹ * (c * ((if a = p then (2 : ℂ) ^ 1 else 0) *
          (if b = q then (2 : ℂ) ^ 1 else 0))) =
        if a = p ∧ b = q then c else 0 := fun c p q ↦ by
      by_cases ha : a = p <;> by_cases hb : b = q <;> simp [ha, hb]
      ring
    simp only [mul_add, mul_sub, hterm]
  have hXY_val : pauliBipartiteCoeff ℒ.groundHamiltonian pX pY = 2 := by
    rw [hcoeff pX pY]
    have h1 : pX ≠ pY := fun h ↦ by have := congrFun h 0; simp [pX, pY] at this
    have h2 : pX ≠ (fun _ ↦ .I) := fun h ↦ by have := congrFun h 0; simp [pX] at this
    simp [h1, h1.symm, h2]
  have hYX_val : pauliBipartiteCoeff ℒ.groundHamiltonian pY pX = -2 := by
    rw [hcoeff pY pX]
    have h1 : pY ≠ pX := fun h ↦ by have := congrFun h 0; simp [pX, pY] at this
    have h2 : pY ≠ (fun _ ↦ .I) := fun h ↦ by have := congrFun h 0; simp [pY] at this
    simp [h1, h1.symm, h2]
  have hYX_star : star (pauliBipartiteCoeff ℒ.groundHamiltonian pY pX) = -2 := by
    rw [hYX_val]; norm_num
  refine ⟨hXY_val, hYX_star, ?_⟩
  rw [hXY_val, hYX_star]
  norm_num

/-! ### XL algorithm over-definition ratio & exact asymptotics (`Appendix G Eq. (ba4)`) -/

/-- Number of unknowns `N_u = 2 N(n, m, 5) + N(n, m, 3)` for a `2m`-local `2n`-qubit Hamiltonian
`Lᴴ L` with `m`-local `n`-qubit Lindbladian `L` (`Appendix G L839`). -/
noncomputable def xlUnknowns (n m : ℕ) : ℝ :=
  2 * (localPauliCount n m 5 : ℝ) + (localPauliCount n m 3 : ℝ)

/-- Number of quadratic equations `N_e = N(2n, 2m, 3) / 2 + N(n, m, 5)` (`Appendix G L839`). -/
noncomputable def xlEquations (n m : ℕ) : ℝ :=
  (localPauliCount (2 * n) (2 * m) 3 : ℝ) / 2 + (localPauliCount n m 5 : ℝ)

/-- Finite-size XL over-definition ratio `N_e / N_u²` (`Appendix G Eq. (ba4)`). -/
noncomputable def xlRatio (n m : ℕ) : ℝ :=
  xlEquations n m / (xlUnknowns n m) ^ 2

/-- Closed-form asymptotic XL ratio
`r(2m) = 36^m / (2 C(2m, m) (2 · 5^m + 3^m)²)` (`Appendix G Eq. (ba4)`). -/
noncomputable def xlAsymptoticRatio (m : ℕ) : ℝ :=
  (36 : ℝ) ^ m / (2 * ((2 * m).choose m : ℝ) * (2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m) ^ 2)

private theorem tendsto_descFactorial_div_pow (d : ℕ) :
    Tendsto (fun n : ℕ ↦ (n.descFactorial d : ℝ) / (n : ℝ) ^ d) atTop (𝓝 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep : ∀ᶠ n : ℕ in atTop,
        (n.descFactorial (d + 1) : ℝ) / (n : ℝ) ^ (d + 1) =
          ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) * (1 - (d : ℝ) / (n : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop (d + 1)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega), pow_succ]
      field_simp [hn0]
    refine Tendsto.congr' (hstep.mono fun n h ↦ h.symm) ?_
    have hsub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (d : ℝ) / (n : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa only [sub_zero, mul_one] using ih.mul hsub

private theorem tendsto_localPauliCount_div_pow (d b : ℕ) :
    Tendsto (fun n : ℕ ↦ (localPauliCount n d b : ℝ) / (n : ℝ) ^ d) atTop
      (𝓝 ((b : ℝ) ^ d / (d.factorial : ℝ))) := by
  have hsum : ∀ n : ℕ, (localPauliCount n d b : ℝ) / (n : ℝ) ^ d =
      ∑ l ∈ Finset.range (d + 1),
        ((n.choose l : ℝ) * (b : ℝ) ^ l) / (n : ℝ) ^ d := fun n ↦ by
    rw [localPauliCount, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ ↦ by push_cast; rfl
  simp_rw [hsum]
  have hterm : ∀ l ∈ Finset.range (d + 1),
      Tendsto (fun n : ℕ ↦ ((n.choose l : ℝ) * (b : ℝ) ^ l) / (n : ℝ) ^ d) atTop
        (𝓝 (if l = d then (b : ℝ) ^ d / (d.factorial : ℝ) else 0)) := by
    intro l hl
    have hle : l ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    by_cases hld : l = d
    · subst hld
      simp only [↓reduceIte]
      have heq : ∀ n : ℕ, ((n.choose l : ℝ) * (b : ℝ) ^ l) / (n : ℝ) ^ l =
          ((n.descFactorial l : ℝ) / (n : ℝ) ^ l) * ((b : ℝ) ^ l / (l.factorial : ℝ)) := fun n ↦ by
        have hch : (n.choose l : ℝ) = (n.descFactorial l : ℝ) / (l.factorial : ℝ) := by
          rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l))]
          exact_mod_cast (mul_comm (n.choose l) l.factorial).trans
            (Nat.descFactorial_eq_factorial_mul_choose n l).symm
        rw [hch]; ring
      simp_rw [heq]
      simpa only [one_mul] using (tendsto_descFactorial_div_pow l).mul tendsto_const_nhds
    · rw [ite_eq_right hld]
      have hlt : l < d := lt_of_le_of_ne hle hld
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ (b : ℝ) ^ l / (n : ℝ) ^ (d - l)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hnn : 0 ≤ ((n.choose l : ℝ) * (b : ℝ) ^ l) / (n : ℝ) ^ d := by positivity
        rw [Real.norm_of_nonneg hnn]
        have hch : (n.choose l : ℝ) ≤ (n : ℝ) ^ l := by
          have h1 : n.choose l ≤ n.choose l * l.factorial :=
            Nat.le_mul_of_pos_right _ (Nat.factorial_pos l)
          have h2 : n.choose l * l.factorial ≤ n ^ l := by
            rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.descFactorial_le_pow n l
          exact_mod_cast le_trans h1 h2
        have hpow : (n : ℝ) ^ d = (n : ℝ) ^ l * (n : ℝ) ^ (d - l) := by
          rw [← pow_add, Nat.add_sub_cancel' hle]
        rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right hch
          (show 0 ≤ (b : ℝ) ^ l * (n : ℝ) ^ (d - l) by positivity)
        linarith
      · refine tendsto_const_nhds.div_atTop ?_
        exact (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hlt)).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦ ∑ l ∈ Finset.range (d + 1),
      ((n.choose l : ℝ) * (b : ℝ) ^ l) / (n : ℝ) ^ d) atTop
      (𝓝 (∑ l ∈ Finset.range (d + 1), if l = d then (b : ℝ) ^ d / (d.factorial : ℝ) else 0)) := by
    suffices ∀ S : Finset ℕ,
        (∀ l ∈ S, Tendsto (fun n : ℕ ↦ ((n.choose l : ℝ) * (b : ℝ) ^ l) / (n : ℝ) ^ d) atTop
          (𝓝 (if l = d then (b : ℝ) ^ d / (d.factorial : ℝ) else 0))) →
        Tendsto (fun n : ℕ ↦ ∑ l ∈ S, ((n.choose l : ℝ) * (b : ℝ) ^ l) / (n : ℝ) ^ d) atTop
          (𝓝 (∑ l ∈ S, if l = d then (b : ℝ) ^ d / (d.factorial : ℝ) else 0)) from
      this (Finset.range (d + 1)) hterm
    intro S
    induction S using Finset.cons_induction with
    | empty => intro _; simp
    | cons a s has ih =>
      intro h
      simp only [Finset.sum_cons]
      exact (h a (Finset.mem_cons_self a s)).add
        (ih fun l hl ↦ h l (Finset.mem_cons_of_mem hl))
  have hsum_val : (∑ l ∈ Finset.range (d + 1),
      if l = d then (b : ℝ) ^ d / (d.factorial : ℝ) else 0) =
      (b : ℝ) ^ d / (d.factorial : ℝ) := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro l _ hld; simp [hld]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
  rwa [hsum_val] at hlim

/-- **Asymptotic XL over-definition limit (`Appendix G Eq. (ba4)`)**:
for any fixed even locality `2m` (`m ≥ 1`), `xlRatio n m → xlAsymptoticRatio m` as `n → ∞`. -/
theorem tendsto_xlRatio {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ xlRatio n m) atTop (𝓝 (xlAsymptoticRatio m)) := by
  have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by omega⟩
  have hN2m : Tendsto
      (fun n : ℕ ↦ (localPauliCount (2 * n) (2 * m) 3 : ℝ) / (2 * (n : ℝ)) ^ (2 * m))
      atTop (𝓝 ((3 : ℝ) ^ (2 * m) / ((2 * m).factorial : ℝ))) := by
    simpa [Function.comp_def, Nat.cast_mul, Nat.cast_ofNat] using
      (tendsto_localPauliCount_div_pow (2 * m) 3).comp h2n
  have hnum1 : Tendsto
      (fun n : ℕ ↦ (localPauliCount (2 * n) (2 * m) 3 : ℝ) / 2 / (n : ℝ) ^ (2 * m))
      atTop (𝓝 ((36 : ℝ) ^ m / (2 * ((2 * m).factorial : ℝ)))) := by
    have heq : ∀ n : ℕ, (localPauliCount (2 * n) (2 * m) 3 : ℝ) / 2 / (n : ℝ) ^ (2 * m) =
        ((2 : ℝ) ^ (2 * m) / 2) *
          ((localPauliCount (2 * n) (2 * m) 3 : ℝ) / (2 * (n : ℝ)) ^ (2 * m)) := fun n ↦ by
      have h2ne : (2 : ℝ) ^ (2 * m) ≠ 0 := by positivity
      rw [mul_pow]; field_simp [h2ne]
    simp_rw [heq]
    have hval : ((2 : ℝ) ^ (2 * m) / 2) * ((3 : ℝ) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
        (36 : ℝ) ^ m / (2 * ((2 * m).factorial : ℝ)) := by
      have h36 : (2 : ℝ) ^ (2 * m) * (3 : ℝ) ^ (2 * m) = (36 : ℝ) ^ m := by
        rw [← mul_pow, pow_mul]; norm_num
      field_simp
      linarith
    rw [← hval]
    exact tendsto_const_nhds.mul hN2m
  have hNm5 := tendsto_localPauliCount_div_pow m 5
  have hNm3 := tendsto_localPauliCount_div_pow m 3
  have hnum2 : Tendsto (fun n : ℕ ↦ (localPauliCount n m 5 : ℝ) / (n : ℝ) ^ (2 * m))
      atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, (localPauliCount n m 5 : ℝ) / (n : ℝ) ^ (2 * m) =
        ((localPauliCount n m 5 : ℝ) / (n : ℝ) ^ m) * ((n : ℝ) ^ m)⁻¹ := fun n ↦ by
      rw [two_mul, pow_add]; ring
    simp_rw [heq]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_pow_atTop (by omega : m ≠ 0)).comp tendsto_natCast_atTop_atTop)
    simpa only [mul_zero] using hNm5.mul hinv
  have hnum : Tendsto (fun n : ℕ ↦ xlEquations n m / (n : ℝ) ^ (2 * m)) atTop
      (𝓝 ((36 : ℝ) ^ m / (2 * ((2 * m).factorial : ℝ)))) := by
    have heq : ∀ n : ℕ, xlEquations n m / (n : ℝ) ^ (2 * m) =
        (localPauliCount (2 * n) (2 * m) 3 : ℝ) / 2 / (n : ℝ) ^ (2 * m) +
          (localPauliCount n m 5 : ℝ) / (n : ℝ) ^ (2 * m) := fun n ↦ by
      rw [xlEquations, add_div]
    simp_rw [heq]
    simpa only [add_zero] using hnum1.add hnum2
  have hden : Tendsto (fun n : ℕ ↦ (xlUnknowns n m) ^ 2 / (n : ℝ) ^ (2 * m)) atTop
      (𝓝 (((2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m) / (m.factorial : ℝ)) ^ 2)) := by
    have hbase : Tendsto (fun n : ℕ ↦ xlUnknowns n m / (n : ℝ) ^ m) atTop
        (𝓝 ((2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m) / (m.factorial : ℝ))) := by
      have heq : ∀ n : ℕ, xlUnknowns n m / (n : ℝ) ^ m =
          2 * ((localPauliCount n m 5 : ℝ) / (n : ℝ) ^ m) +
            (localPauliCount n m 3 : ℝ) / (n : ℝ) ^ m := fun n ↦ by
        rw [xlUnknowns]; ring
      simp_rw [heq]
      have hval : 2 * ((5 : ℝ) ^ m / (m.factorial : ℝ)) + (3 : ℝ) ^ m / (m.factorial : ℝ) =
          (2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m) / (m.factorial : ℝ) := by ring
      rw [← hval]
      exact (tendsto_const_nhds.mul hNm5).add hNm3
    have heq2 : ∀ n : ℕ, (xlUnknowns n m) ^ 2 / (n : ℝ) ^ (2 * m) =
        (xlUnknowns n m / (n : ℝ) ^ m) ^ 2 := fun n ↦ by
      rw [div_pow, ← pow_mul, mul_comm m 2]
    simp_rw [heq2]
    exact hbase.pow 2
  have hden_ne : ((2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m) / (m.factorial : ℝ)) ^ 2 ≠ 0 := by
    have hfm : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    positivity
  have hratio_eq : ∀ᶠ n : ℕ in atTop,
      xlRatio n m =
        (xlEquations n m / (n : ℝ) ^ (2 * m)) / ((xlUnknowns n m) ^ 2 / (n : ℝ) ^ (2 * m)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hne : (n : ℝ) ^ (2 * m) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    rw [xlRatio, div_div_div_cancel_right₀ hne]
  refine Tendsto.congr' (hratio_eq.mono fun n h ↦ h.symm) ?_
  have hlim_eq : ((36 : ℝ) ^ m / (2 * ((2 * m).factorial : ℝ))) /
      ((2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m) / (m.factorial : ℝ)) ^ 2 = xlAsymptoticRatio m := by
    have hch : (((2 * m).choose m : ℝ)) * ((m.factorial : ℝ) ^ 2) = ((2 * m).factorial : ℝ) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at hnat
      have hreal : (((2 * m).choose m : ℝ)) * (m.factorial : ℝ) * (m.factorial : ℝ) =
          ((2 * m).factorial : ℝ) := by exact_mod_cast hnat
      linarith [show (((2 * m).choose m : ℝ)) * ((m.factorial : ℝ) ^ 2) =
        (((2 * m).choose m : ℝ)) * (m.factorial : ℝ) * (m.factorial : ℝ) by ring]
    have hfm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have h2m_ne : ((2 * m).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
    have hch_ne : ((2 * m).choose m : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (ne_of_gt (Nat.choose_pos (by omega)))
    have h53_ne : 2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m ≠ 0 := by positivity
    rw [xlAsymptoticRatio]
    rw [← hch]
    field_simp [hfm_ne, hch_ne, h53_ne]
  rw [← hlim_eq]
  exact hnum.div hden hden_ne

/-- Positivity of the asymptotic XL over-definition ratio: `0 < r(2m)`. -/
theorem xlAsymptoticRatio_pos (m : ℕ) : 0 < xlAsymptoticRatio m := by
  have hch : (0 : ℝ) < ((2 * m).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  rw [xlAsymptoticRatio]
  positivity

/-- Upper bound `r(2m) ≤ 1/2` placing every even locality in the XL over-defined regime
`(0, 1/2]` (`Appendix G L839`). -/
theorem xlAsymptoticRatio_le_half (m : ℕ) : xlAsymptoticRatio m ≤ 1 / 2 := by
  have hch_ge : (2 : ℝ) ^ m ≤ ((2 * m).choose m : ℝ) := by
    have hnat : 2 ^ m ≤ (2 * m).choose m := by
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : (2 * (m + 1)).choose (m + 1) * (m + 1) =
            2 * (2 * m + 1) * (2 * m).choose m := by
          have h1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ 2 * (m + 1) by omega)
          have h2 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
          have hs1 : 2 * (m + 1) - (m + 1) = m + 1 := by omega
          have hs2 : 2 * m - m = m := by omega
          rw [hs1] at h1; rw [hs2] at h2
          have hfact : (2 * (m + 1)).factorial = (2 * m + 2) * (2 * m + 1) * (2 * m).factorial := by
            rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, Nat.factorial_succ,
              Nat.factorial_succ]
            ring
          have hmf : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
          have hpos : 0 < m.factorial * m.factorial * (m + 1) := by positivity
          have hlhs : ((2 * (m + 1)).choose (m + 1) * (m + 1)) *
              (m.factorial * m.factorial * (m + 1)) =
              (2 * (m + 1)).choose (m + 1) * (m + 1).factorial * (m + 1).factorial := by
            rw [hmf]; ring
          have hrhs : (2 * (2 * m + 1) * (2 * m).choose m) *
              (m.factorial * m.factorial * (m + 1)) =
              (2 * m + 2) * (2 * m + 1) * ((2 * m).choose m * m.factorial * m.factorial) := by ring
          exact Nat.eq_of_mul_eq_mul_right hpos (by rw [hlhs, hrhs, h1, h2, hfact])
        have hle : 2 * (m + 1) * (2 * m).choose m ≤ 2 * (2 * m + 1) * (2 * m).choose m := by
          nlinarith
        have hpow : 2 ^ (m + 1) * (m + 1) ≤ (2 * (m + 1)).choose (m + 1) * (m + 1) := by
          rw [hstep, pow_succ]
          nlinarith [ih]
        exact Nat.le_of_mul_le_mul_right hpow (Nat.succ_pos m)
    exact_mod_cast hnat
  have hch_pos : (0 : ℝ) < ((2 * m).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have h53_ge : (2 * (5 : ℝ) ^ m) ^ 2 ≤ (2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m) ^ 2 := by
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) m]
  have h36_le : (36 : ℝ) ^ m ≤ ((2 * m).choose m : ℝ) * (2 * (5 : ℝ) ^ m + (3 : ℝ) ^ m) ^ 2 := by
    have h50 : (36 : ℝ) ^ m ≤ (50 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    have h50_eq : (50 : ℝ) ^ m = (2 : ℝ) ^ m * (5 : ℝ) ^ m * (5 : ℝ) ^ m := by
      rw [← mul_pow, ← mul_pow]; norm_num
    have hstep : (50 : ℝ) ^ m ≤ ((2 * m).choose m : ℝ) * (2 * (5 : ℝ) ^ m) ^ 2 := by
      rw [h50_eq]
      have h1 : (2 : ℝ) ^ m * (5 : ℝ) ^ m * (5 : ℝ) ^ m ≤
          ((2 * m).choose m : ℝ) * (5 : ℝ) ^ m * (5 : ℝ) ^ m := by
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) m]
      nlinarith [hch_pos, pow_nonneg (by norm_num : (0 : ℝ) ≤ 5) m]
    exact le_trans h50 (le_trans hstep (mul_le_mul_of_nonneg_left h53_ge (le_of_lt hch_pos)))
  rw [xlAsymptoticRatio, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

/-- Exact value and XL exponent bound for `4`-local `Lᴴ L` (`Appendix G L843`):
`r(4) = 108 / 3481 ≈ 0.0310` and `5.677 < 1 / √r(4) < 5.678`. -/
theorem xlAsymptoticRatio_two :
    xlAsymptoticRatio 2 = 108 / 3481 ∧
    5.677 < (Real.sqrt (xlAsymptoticRatio 2))⁻¹ ∧
    (Real.sqrt (xlAsymptoticRatio 2))⁻¹ < 5.678 := by
  have hval : xlAsymptoticRatio 2 = 108 / 3481 := by
    rw [xlAsymptoticRatio]
    norm_num [Nat.choose]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, inv_eq_one_div, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (5.677 * Real.sqrt (108 / 3481 : ℝ)) ^ 2 < (1 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (108 / 3481 : ℝ)]
  · rw [hval, inv_eq_one_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (1 : ℝ) ^ 2 < (5.678 * Real.sqrt (108 / 3481 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (108 / 3481 : ℝ)]

/-- Exact value and XL exponent bound for `6`-local `Lᴴ L` (`Appendix G L843`):
`r(6) = 5832 / 383645 ≈ 0.0152` and `8.110 < 1 / √r(6) < 8.111`. -/
theorem xlAsymptoticRatio_three :
    xlAsymptoticRatio 3 = 5832 / 383645 ∧
    8.110 < (Real.sqrt (xlAsymptoticRatio 3))⁻¹ ∧
    (Real.sqrt (xlAsymptoticRatio 3))⁻¹ < 8.111 := by
  have hval : xlAsymptoticRatio 3 = 5832 / 383645 := by
    rw [xlAsymptoticRatio]
    norm_num [Nat.choose]
  refine ⟨hval, ?_, ?_⟩
  · rw [hval, inv_eq_one_div, lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (8.110 * Real.sqrt (5832 / 383645 : ℝ)) ^ 2 < (1 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (5832 / 383645 : ℝ)]
  · rw [hval, inv_eq_one_div, div_lt_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
    have hsq : (1 : ℝ) ^ 2 < (8.111 * Real.sqrt (5832 / 383645 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (5832 / 383645 : ℝ)]

/-! ### 1D open-boundary XXZ model under decay (`Appendix G Eq. (XXZ)`) -/

/-- Single-qubit operator `M` embedded at site `i` of an `n`-qubit register. -/
def singleSiteOp {n : ℕ} (i : Fin n) (M : Matrix Bool Bool ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y ↦ if ∀ j, j ≠ i → x j = y j then M (x i) (y i) else 0

/-- Nearest-neighbor two-site Pauli operator `σ_p^i σ_q^j` on an `n`-qubit register. -/
noncomputable def twoSitePauli {n : ℕ} (i j : Fin n) (p q : PauliLabel) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  singleSiteOp i (pauliMatrix p) * singleSiteOp j (pauliMatrix q)

/-- Spin raising/decay jump operator `σ_+ = |0⟩⟨1|` mapping `|1⟩ ↦ |0⟩` and `|0⟩ ↦ 0`. -/
def sigmaPlus : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ if a = false ∧ b = true then 1 else 0

/-- 1D open-boundary nearest-neighbor XXZ Hamiltonian
`H_XXZ = ∑_{i=0}^{N-2} (J_z(i) σ_z^i σ_z^{i+1} + J_{xy}(i) (σ_x^i σ_x^{i+1} + σ_y^i σ_y^{i+1}))`
(`Appendix G Eq. (XXZ)`). -/
noncomputable def xxzHamiltonian (N : ℕ) (jz jxy : Fin (N - 1) → ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  ∑ e : Fin (N - 1),
    let i : Fin N := ⟨e.1, by omega⟩
    let j : Fin N := ⟨e.1 + 1, by omega⟩
    (jz e : ℂ) • twoSitePauli i j .Z .Z +
      (jxy e : ℂ) • (twoSitePauli i j .X .X + twoSitePauli i j .Y .Y)

private theorem singleSiteOp_isHermitian {n : ℕ} (i : Fin n) {M : Matrix Bool Bool ℂ}
    (hM : M.IsHermitian) : (singleSiteOp i M).IsHermitian := by
  ext x y
  simp only [Matrix.conjTranspose_apply, singleSiteOp, Matrix.of_apply]
  by_cases h : ∀ j, j ≠ i → y j = x j
  · have h' : ∀ j, j ≠ i → x j = y j := fun j hj ↦ (h j hj).symm
    rw [ite_eq_left h, ite_eq_left h']
    have hentry := congrFun (congrFun hM.eq (x i)) (y i)
    simp only [Matrix.conjTranspose_apply] at hentry
    exact hentry
  · have h' : ¬∀ j, j ≠ i → x j = y j := fun h' ↦ h fun j hj ↦ (h' j hj).symm
    rw [ite_eq_right h, ite_eq_right h', star_zero]

private theorem singleSiteOp_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (M N : Matrix Bool Bool ℂ) :
    singleSiteOp i M * singleSiteOp j N = singleSiteOp j N * singleSiteOp i M := by
  ext x y
  simp only [Matrix.mul_apply, singleSiteOp, Matrix.of_apply]
  have hL : ∑ z : Fin n → Bool,
      (if ∀ k, k ≠ i → x k = z k then M (x i) (z i) else 0) *
        (if ∀ k, k ≠ j → z k = y k then N (z j) (y j) else 0) =
      if ∀ k, k ≠ i → k ≠ j → x k = y k then M (x i) (y i) * N (x j) (y j) else 0 := by
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
    · rw [ite_eq_left h]
      let z₀ : Fin n → Bool := Function.update x i (y i)
      rw [Finset.sum_eq_single z₀]
      · have h1 : ∀ k, k ≠ i → x k = z₀ k := fun k hk ↦ (Function.update_of_ne hk _ _).symm
        have h2 : ∀ k, k ≠ j → z₀ k = y k := fun k hk ↦ by
          by_cases hki : k = i
          · subst hki; simp [z₀]
          · dsimp only [z₀]; rw [Function.update_of_ne hki]; exact h k hki hk
        have hz0i : z₀ i = y i := Function.update_self _ _ _
        have hz0j : z₀ j = x j := Function.update_of_ne hij.symm _ _
        rw [ite_eq_left h1, ite_eq_left h2, hz0i, hz0j]
      · intro z _ hz
        by_cases h1 : ∀ k, k ≠ i → x k = z k
        · by_cases h2 : ∀ k, k ≠ j → z k = y k
          · exfalso; apply hz; funext k
            by_cases hki : k = i
            · subst hki
              have hzi : z k = y k := h2 k hij
              have hz0 : z₀ k = y k := Function.update_self k (y k) x
              rw [hzi, hz0]
            · dsimp only [z₀]; rw [Function.update_of_ne hki, h1 k hki]
          · simp [h2]
        · simp [h1]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : ∀ k, k ≠ i → x k = z k
      · by_cases h2 : ∀ k, k ≠ j → z k = y k
        · exact absurd (fun k hki hkj ↦ (h1 k hki).trans (h2 k hkj)) h
        · simp [h2]
      · simp [h1]
  have hR : ∑ z : Fin n → Bool,
      (if ∀ k, k ≠ j → x k = z k then N (x j) (z j) else 0) *
        (if ∀ k, k ≠ i → z k = y k then M (z i) (y i) else 0) =
      if ∀ k, k ≠ j → k ≠ i → x k = y k then N (x j) (y j) * M (x i) (y i) else 0 := by
    by_cases h : ∀ k, k ≠ j → k ≠ i → x k = y k
    · rw [ite_eq_left h]
      let z₀ : Fin n → Bool := Function.update x j (y j)
      rw [Finset.sum_eq_single z₀]
      · have h1 : ∀ k, k ≠ j → x k = z₀ k := fun k hk ↦ (Function.update_of_ne hk _ _).symm
        have h2 : ∀ k, k ≠ i → z₀ k = y k := fun k hk ↦ by
          by_cases hkj : k = j
          · subst hkj; simp [z₀]
          · dsimp only [z₀]; rw [Function.update_of_ne hkj]; exact h k hkj hk
        have hz0j : z₀ j = y j := Function.update_self _ _ _
        have hz0i : z₀ i = x i := Function.update_of_ne hij _ _
        rw [ite_eq_left h1, ite_eq_left h2, hz0j, hz0i]
      · intro z _ hz
        by_cases h1 : ∀ k, k ≠ j → x k = z k
        · by_cases h2 : ∀ k, k ≠ i → z k = y k
          · exfalso; apply hz; funext k
            by_cases hkj : k = j
            · subst hkj
              have hzj : z k = y k := h2 k hij.symm
              have hz0 : z₀ k = y k := Function.update_self k (y k) x
              rw [hzj, hz0]
            · dsimp only [z₀]; rw [Function.update_of_ne hkj, h1 k hkj]
          · simp [h2]
        · simp [h1]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases h1 : ∀ k, k ≠ j → x k = z k
      · by_cases h2 : ∀ k, k ≠ i → z k = y k
        · exact absurd (fun k hkj hki ↦ (h1 k hkj).trans (h2 k hki)) h
        · simp [h2]
      · simp [h1]
  rw [hL, hR]
  by_cases h : ∀ k, k ≠ i → k ≠ j → x k = y k
  · have h' : ∀ k, k ≠ j → k ≠ i → x k = y k := fun k hkj hki ↦ h k hki hkj
    rw [ite_eq_left h, ite_eq_left h', mul_comm]
  · have h' : ¬∀ k, k ≠ j → k ≠ i → x k = y k := fun h' ↦ h fun k hki hkj ↦ h' k hkj hki
    rw [ite_eq_right h, ite_eq_right h']

/-- `xxzHamiltonian` is Hermitian for all real coupling profiles. -/
theorem xxzHamiltonian_isHermitian (N : ℕ) (jz jxy : Fin (N - 1) → ℝ) :
    (xxzHamiltonian N jz jxy).IsHermitian := by
  have hpair : ∀ (i j : Fin N) (p : PauliLabel), i ≠ j →
      (twoSitePauli i j p p).IsHermitian := fun i j p hij ↦ by
    rw [Matrix.IsHermitian, twoSitePauli, Matrix.conjTranspose_mul,
      (singleSiteOp_isHermitian i (pauliMatrix_isHermitian p)).eq,
      (singleSiteOp_isHermitian j (pauliMatrix_isHermitian p)).eq, singleSiteOp_comm hij.symm]
  rw [Matrix.IsHermitian, xxzHamiltonian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hij : (⟨e.1, by omega⟩ : Fin N) ≠ ⟨e.1 + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; simp at this
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, (hpair _ _ .Z hij).eq, (hpair _ _ .X hij).eq, (hpair _ _ .Y hij).eq]

/-- The 1D open-boundary XXZ Lindbladian under local decay (`Appendix G Eq. (XXZ)`). -/
noncomputable def xxzLindbladian (N : ℕ) (jz jxy : Fin (N - 1) → ℝ)
    (γ : Fin N → ℝ) (hγ : ∀ i, 0 ≤ γ i) :
    Lindbladian (Fin N → Bool) (Fin N) where
  hamiltonian := xxzHamiltonian N jz jxy
  hamiltonian_isHermitian := xxzHamiltonian_isHermitian N jz jxy
  jumpOp := fun i ↦ singleSiteOp i sigmaPlus
  rate := γ
  rate_nonneg := hγ

/-- **Exact pure steady state of the 1D XXZ model under decay (`Appendix G Eq. (XXZ)`)**:
for any lattice size `N`, any XXZ couplings `jz, jxy`, and any decay rates `γ ≥ 0`, the
all-`|0⟩` product state `|0⟩⟨0|^{⊗ N}` is an exact steady state of `xxzLindbladian`. -/
theorem xxzLindbladian_allZero_isSteadyState (N : ℕ) (jz jxy : Fin (N - 1) → ℝ)
    (γ : Fin N → ℝ) (hγ : ∀ i, 0 ≤ γ i) :
    (xxzLindbladian N jz jxy γ hγ).IsSteadyState (pureState (ket fun _ : Fin N ↦ false)) := by
  set z0 : Fin N → Bool := fun _ ↦ false
  set ρ₀ : Matrix (Fin N → Bool) (Fin N → Bool) ℂ := pureState (ket z0)
  have hsingle_ket : ∀ (i : Fin N) (M : Matrix Bool Bool ℂ) (x : Fin N → Bool),
      (singleSiteOp i M *ᵥ (ket z0).ofLp) x =
        if ∀ k, k ≠ i → x k = false then M (x i) false else 0 := fun i M x ↦ by
    simp only [mulVec, dotProduct, singleSiteOp, Matrix.of_apply, ket_apply]
    rw [Finset.sum_eq_single z0]
    · simp [z0]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpair_ket : ∀ (i j : Fin N) (hij : i ≠ j) (p : PauliLabel) (x : Fin N → Bool),
      (twoSitePauli i j p p *ᵥ (ket z0).ofLp) x =
        if ∀ k, k ≠ i → k ≠ j → x k = false then
          pauliMatrix p (x i) false * pauliMatrix p (x j) false else 0 := by
    intro i j hij p x
    rw [twoSitePauli, ← Matrix.mulVec_mulVec]
    change ∑ y : Fin N → Bool, singleSiteOp i (pauliMatrix p) x y *
        (singleSiteOp j (pauliMatrix p) *ᵥ (ket z0).ofLp) y = _
    simp_rw [hsingle_ket, singleSiteOp, Matrix.of_apply]
    by_cases h : ∀ k, k ≠ i → k ≠ j → x k = false
    · rw [ite_eq_left h]
      let w : Fin N → Bool := Function.update z0 j (x j)
      rw [Finset.sum_eq_single w]
      · have h1 : ∀ k, k ≠ i → x k = w k := fun k hki ↦ by
          by_cases hkj : k = j
          · subst hkj; simp [w]
          · dsimp only [w]; rw [Function.update_of_ne hkj]; exact h k hki hkj
        have h2 : ∀ k, k ≠ j → w k = false := fun k hkj ↦ by
          dsimp only [w]; rw [Function.update_of_ne hkj]
        have hwi : w i = false := Function.update_of_ne hij _ _
        have hwj : w j = x j := Function.update_self _ _ _
        rw [ite_eq_left h1, ite_eq_left h2, hwi, hwj]
      · intro y _ hy
        by_cases h1 : ∀ k, k ≠ i → x k = y k
        · by_cases h2 : ∀ k, k ≠ j → y k = false
          · exfalso; apply hy; funext k
            by_cases hkj : k = j
            · subst hkj
              have hyj : y k = x k := (h1 k hij.symm).symm
              have hw : w k = x k := Function.update_self k (x k) z0
              rw [hyj, hw]
            · dsimp only [w]; rw [Function.update_of_ne hkj, h2 k hkj]
          · rw [ite_eq_right h2, mul_zero]
        · rw [ite_eq_right h1, zero_mul]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      by_cases h1 : ∀ k, k ≠ i → x k = y k
      · by_cases h2 : ∀ k, k ≠ j → y k = false
        · exact absurd (fun k hki hkj ↦ (h1 k hki).trans (h2 k hkj)) h
        · rw [ite_eq_right h2, mul_zero]
      · rw [ite_eq_right h1, zero_mul]
  have hH_eig : xxzHamiltonian N jz jxy *ᵥ (ket z0).ofLp =
      (∑ e : Fin (N - 1), (jz e : ℂ)) • (ket z0).ofLp := by
    ext x
    simp only [xxzHamiltonian, sum_mulVec, add_mulVec, smul_mulVec, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, Pi.add_apply, ket_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    set i : Fin N := ⟨e.1, by omega⟩
    set j : Fin N := ⟨e.1 + 1, by omega⟩
    have hij : i ≠ j := fun h ↦ by have := congrArg Fin.val h; simp [i, j] at this
    rw [hpair_ket i j hij .Z x, hpair_ket i j hij .X x, hpair_ket i j hij .Y x]
    have hxy0 : (if ∀ k, k ≠ i → k ≠ j → x k = false then
          pauliMatrix .X (x i) false * pauliMatrix .X (x j) false else 0) +
        (if ∀ k, k ≠ i → k ≠ j → x k = false then
          pauliMatrix .Y (x i) false * pauliMatrix .Y (x j) false else 0) = 0 := by
      split_ifs
      · cases x i <;> cases x j <;>
          simp [pauliMatrix_X, pauliMatrix_Y, pauliX_apply, pauliY_apply]
      · simp
    rw [hxy0, mul_zero, add_zero]
    by_cases hxz : x = z0
    · subst hxz; simp [z0, pauliMatrix_Z, pauliZ_apply]
    · rw [ite_eq_right hxz, mul_zero]
      by_cases hrest : ∀ k, k ≠ i → k ≠ j → x k = false
      · have hor : x i = true ∨ x j = true := by
          by_contra hboth; push Not at hboth
          apply hxz; funext k
          by_cases hki : k = i
          · subst hki; cases h : x i <;> simp_all [z0]
          · by_cases hkj : k = j
            · subst hkj; cases h : x j <;> simp_all [z0]
            · exact hrest k hki hkj
        rcases hor with hi | hj
        · simp [hi, pauliMatrix_Z, pauliZ_apply]
        · simp [hj, pauliMatrix_Z, pauliZ_apply]
      · simp [hrest]
  have hρH : ρ₀ᴴ = ρ₀ := by
    ext a b
    by_cases ha : a = z0 <;> by_cases hb : b = z0 <;>
      simp [ρ₀, Matrix.conjTranspose_apply, pureState_apply, ket_apply, ha, hb]
  have hH_comm : xxzHamiltonian N jz jxy * ρ₀ = ρ₀ * xxzHamiltonian N jz jxy := by
    have hL : xxzHamiltonian N jz jxy * ρ₀ = (∑ e : Fin (N - 1), (jz e : ℂ)) • ρ₀ := by
      ext x y
      have hx := congrFun hH_eig x
      simp only [Matrix.mul_apply, ρ₀, pureState_apply, Matrix.smul_apply, smul_eq_mul]
      simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hx
      calc ∑ z, xxzHamiltonian N jz jxy x z * ((ket z0).ofLp z * star ((ket z0).ofLp y))
          = (∑ z, xxzHamiltonian N jz jxy x z * (ket z0).ofLp z) * star ((ket z0).ofLp y) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ by ring
        _ = (∑ e, (jz e : ℂ)) * (ket z0).ofLp x * star ((ket z0).ofLp y) := by rw [hx]
        _ = (∑ e, (jz e : ℂ)) * ((ket z0).ofLp x * star ((ket z0).ofLp y)) := by ring
    have hR : ρ₀ * xxzHamiltonian N jz jxy = (∑ e : Fin (N - 1), (jz e : ℂ)) • ρ₀ := by
      have h := congrArg Matrix.conjTranspose hL
      have hsum_star : star (∑ e : Fin (N - 1), (jz e : ℂ)) = ∑ e : Fin (N - 1), (jz e : ℂ) := by
        simp
      simpa [Matrix.conjTranspose_mul, (xxzHamiltonian_isHermitian N jz jxy).eq, hρH, hsum_star]
        using h
    rw [hL, hR]
  have hdiss_zero : ∀ i : Fin N, Lindbladian.dissipator (singleSiteOp i sigmaPlus) ρ₀ = 0 := by
    intro i
    have hFρ : singleSiteOp i sigmaPlus * ρ₀ = 0 := by
      ext x y
      simp only [Matrix.mul_apply, ρ₀, pureState_apply, ket_apply, Matrix.zero_apply]
      rw [Finset.sum_eq_single z0]
      · simp [singleSiteOp, sigmaPlus, z0]
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hFHF : (singleSiteOp i sigmaPlus)ᴴ * singleSiteOp i sigmaPlus * ρ₀ = 0 := by
      rw [Matrix.mul_assoc, hFρ, Matrix.mul_zero]
    have hρFHF : ρ₀ * ((singleSiteOp i sigmaPlus)ᴴ * singleSiteOp i sigmaPlus) = 0 := by
      have h := congrArg Matrix.conjTranspose hFHF
      simpa [Matrix.conjTranspose_mul, Matrix.mul_assoc, hρH] using h
    simp [Lindbladian.dissipator_eq, hFρ, hFHF, hρFHF]
  simp only [Lindbladian.isSteadyState_iff, Lindbladian.apply_eq, xxzLindbladian, hH_comm,
    sub_self, smul_zero, zero_add, hdiss_zero, Finset.sum_const_zero]

/-! ### XL extension, linearization soundness & shift invariance (`Appendix G L866–872`) -/

/-- All exponent vectors `α : Fin v →₀ ℕ` of total degree `≤ d`. -/
noncomputable def boundedExponents (v d : ℕ) : Finset (Fin v →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin v ↦ Finset.range (d + 1)).image (Finsupp.equivFunOnFinite.symm)
    |>.filter fun α ↦ α.sum (fun _ k ↦ k) ≤ d

/-- Membership characterization for `boundedExponents v d`. -/
theorem mem_boundedExponents {v d : ℕ} {α : Fin v →₀ ℕ} :
    α ∈ boundedExponents v d ↔ α.sum (fun _ k ↦ k) ≤ d := by
  simp only [boundedExponents, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hle
  refine ⟨fun i ↦ α i, ?_, by ext i; rfl⟩
  intro i
  dsimp only
  have hi : α i ≤ α.sum (fun _ k ↦ k) := by
    by_cases hmem : i ∈ α.support
    · exact Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) hmem
    · simp only [Finsupp.mem_support_iff, not_not] at hmem
      omega
  omega

/-- Degree-`D` XL extension `ℐ' = {f · x^α | f ∈ ℐ, deg(α) ≤ D - 2}` (`Appendix G Step 1`). -/
noncomputable def xlExtension {v : ℕ} (ℐ : Finset (MvPolynomial (Fin v) ℂ)) (D : ℕ) :
    Finset (MvPolynomial (Fin v) ℂ) :=
  ℐ.biUnion fun f ↦ (boundedExponents v (D - 2)).image fun α ↦ f * MvPolynomial.monomial α (1 : ℂ)

/-- **XL extension and linearization soundness (`Appendix G Steps 1–2, L866–870`)**:
for any quadratic system `ℐ` (`∀ f ∈ ℐ, f.totalDegree ≤ 2`) and extension degree `D ≥ 2`:
1. `ℐ ⊆ xlExtension ℐ D`;
2. every `h ∈ xlExtension ℐ D` has `h.totalDegree ≤ D`;
3. `x` is a common zero of `ℐ` iff `x` is a common zero of `xlExtension ℐ D`;
4. every common zero `x` of `ℐ` induces a solution `y(α) = ∏ i, x i ^ (α i)` of the linearized
   system `∑ α ∈ boundedExponents v D, h.coeff α * y(α) = 0` for all `h ∈ xlExtension ℐ D`. -/
theorem xlExtension_linearized_sound {v : ℕ} (ℐ : Finset (MvPolynomial (Fin v) ℂ))
    (hquad : ∀ f ∈ ℐ, f.totalDegree ≤ 2) {D : ℕ} (hD : 2 ≤ D) :
    ℐ ⊆ xlExtension ℐ D ∧
    (∀ h ∈ xlExtension ℐ D, h.totalDegree ≤ D) ∧
    (∀ x : Fin v → ℂ, (∀ f ∈ ℐ, MvPolynomial.eval x f = 0) ↔
      ∀ h ∈ xlExtension ℐ D, MvPolynomial.eval x h = 0) ∧
    (∀ x : Fin v → ℂ, (∀ f ∈ ℐ, MvPolynomial.eval x f = 0) →
      ∀ h ∈ xlExtension ℐ D,
        ∑ α ∈ boundedExponents v D, h.coeff α * (∏ i : Fin v, x i ^ α i) = 0) := by
  have hsub : ℐ ⊆ xlExtension ℐ D := by
    intro f hf
    rw [xlExtension, Finset.mem_biUnion]
    refine ⟨f, hf, Finset.mem_image.mpr ⟨0, mem_boundedExponents.mpr (by simp), ?_⟩⟩
    rw [MvPolynomial.monomial_zero', map_one, mul_one]
  have hdeg : ∀ h ∈ xlExtension ℐ D, h.totalDegree ≤ D := by
    intro h hh
    rw [xlExtension, Finset.mem_biUnion] at hh
    obtain ⟨f, hf, hmem⟩ := hh
    obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hmem
    have hα_le : α.sum (fun _ k ↦ k) ≤ D - 2 := mem_boundedExponents.mp hα
    have h1 := MvPolynomial.totalDegree_mul f (MvPolynomial.monomial α (1 : ℂ))
    have h2 : (MvPolynomial.monomial α (1 : ℂ)).totalDegree = α.sum (fun _ k ↦ k) :=
      MvPolynomial.totalDegree_monomial α one_ne_zero
    have hf_le := hquad f hf
    omega
  have hroots : ∀ x : Fin v → ℂ, (∀ f ∈ ℐ, MvPolynomial.eval x f = 0) ↔
      ∀ h ∈ xlExtension ℐ D, MvPolynomial.eval x h = 0 := by
    intro x
    constructor
    · intro hx h hh
      rw [xlExtension, Finset.mem_biUnion] at hh
      obtain ⟨f, hf, hmem⟩ := hh
      obtain ⟨α, _, rfl⟩ := Finset.mem_image.mp hmem
      rw [map_mul, hx f hf, zero_mul]
    · intro hx f hf
      exact hx f (hsub hf)
  refine ⟨hsub, hdeg, hroots, ?_⟩
  intro x hx h hh
  have heval0 : MvPolynomial.eval x h = 0 := (hroots x).mp hx h hh
  rw [← heval0, MvPolynomial.eval_eq']
  symm
  refine Finset.sum_subset (fun α hα ↦ ?_) (fun α _ hnot ↦ ?_)
  · rw [mem_boundedExponents]
    exact le_trans
      (Finset.le_sup (f := fun s : Fin v →₀ ℕ ↦ s.sum fun _ k ↦ k) hα) (hdeg h hh)
  · simp [Finsupp.notMem_support_iff.mp hnot]

/-- **Ground-energy shift invariance (`Appendix G L872`)**:
shifting a `2n`-qubit Hamiltonian `H_g ↦ H_g + E₀ I` leaves every non-identity bipartite Pauli
coefficient `g_{p,q}` (`(p, q) ≠ (I^n, I^n)`) invariant and shifts only `g_{I^n, I^n}` by `E₀`. -/
theorem pauliBipartiteCoeff_add_smul_one {n : ℕ}
    (H : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ)
    (E₀ : ℂ) (p q : Fin n → PauliLabel) :
    pauliBipartiteCoeff (H + E₀ • 1) p q =
      pauliBipartiteCoeff H p q +
        if p = (fun _ ↦ .I) ∧ q = (fun _ ↦ .I) then E₀ else 0 := by
  have hI : twoRegisterPauli (fun _ : Fin n ↦ PauliLabel.I) (fun _ : Fin n ↦ PauliLabel.I) = 1 := by
    have h1 : nQubitPauli (fun _ : Fin n ↦ PauliLabel.I) = 1 := by
      ext a b
      simp only [nQubitPauli_apply, pauliMatrix_I, Matrix.one_apply]
      by_cases hab : a = b
      · subst hab; simp
      · rw [ite_eq_right hab]
        have hex : ∃ i : Fin n, a i ≠ b i := by
          by_contra hall; push Not at hall; exact hab (funext hall)
        obtain ⟨i, hi⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    rw [twoRegisterPauli_eq, h1, Matrix.one_kronecker_one]
  rw [pauliBipartiteCoeff, pauliBipartiteCoeff, Matrix.mul_add, Matrix.trace_add, mul_add]
  congr 1
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← hI, twoRegisterPauli_eq,
    twoRegisterPauli_eq, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_nQubitPauli_mul,
    trace_nQubitPauli_mul]
  by_cases h : p = (fun _ ↦ .I) ∧ q = (fun _ ↦ .I)
  · rcases h with ⟨rfl, rfl⟩
    simp only [↓reduceIte, and_self]
    rw [two_mul, pow_add]
    have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp [h2n]
  · rw [ite_eq_right h]
    by_cases hp : p = (fun _ ↦ .I)
    · have hq : q ≠ (fun _ ↦ .I) := fun hq ↦ h ⟨hp, hq⟩
      simp [hp, hq]
    · simp [hp]

end Papers.arxiv_2401_13946
