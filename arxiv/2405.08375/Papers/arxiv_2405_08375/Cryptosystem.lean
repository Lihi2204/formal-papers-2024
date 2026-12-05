module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Corbo Esposito, Rosa Fera,
   Francesco Romeo, "OliVier: an Oil and Vinegar based cryptosystem", arXiv:2405.08375v1,
   https://arxiv.org/abs/2405.08375v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08375/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2405_08375.Defs

/-!
# The OliVier Cryptosystem, Guessing Algorithm, and Communication Optimizations

This module formalizes Section 4 and Section 8 of Corbo Esposito, Fera, and Romeo
(`arXiv:2405.08375v1`): secret and public key generation of the OliVier cryptosystem, full-rank
mixing characterization of `Λ`, Algorithm 4.1 for preimage recovery and shared-hash
agreement, and the Method of Four Russians and bitwise OR-filter optimizations.

## Main declarations

* `Papers.arxiv_2405_08375.OlivierSecretKey`, `OlivierSecretKey.publicKey`: secret key
  `(F, S, Q, Λ)` and public key `𝒫 = (g₁ + ∑ⱼ λ₁ⱼ qⱼ, ..., gₙ + ∑ⱼ λₙⱼ qⱼ, q₁, ..., qᵤ)`.
* `Papers.arxiv_2405_08375.no_quad_elimination_iff_mixingMatrix_rank_eq`: no non-zero linear
  combination of `p₁, ..., pₙ` eliminates the `qⱼ` terms if and only if `rank(Λ) = n` (implying
  `n ≤ u`).
* `Papers.arxiv_2405_08375.unmixCiphertext`, `oilCoeffMatrix`, `vinegarShiftVec`,
  `algResidualVec`: Step 1 unmixing, Step 2 linear coefficient matrix `M_{ȳ}`, affine vinegar shift
  `F(ȳ, 0)`, and compatibility residual check.
* `Papers.arxiv_2405_08375.alg_unshifted_linear_system_counterexample`: counterexample showing
  that even for homogeneous quadratic Oil-and-Vinegar maps `F`, vinegar-vinegar terms evaluate to a
  non-zero constant `F(ȳ, 0)` so the unshifted system `M_{ȳ} y_oil = w_k` rejects valid guesses.
* `Papers.arxiv_2405_08375.alg_residual_eq_zero_of_true_guess`, `alg_preimage_soundness`,
  `alg_exhaustive_termination`: necessity, uniqueness/preimage recovery, hash agreement, and
  termination of repaired Algorithm 4.1.
* `Papers.arxiv_2405_08375.fourRussiansChunk`, `fourRussians_sum_eq`, `orFilter_sound`,
  `card_zero_residual_vec`, `perGuessVerifyOps`, `maxTotalVerifyOps`: Section 8 optimizations.

## Source correspondence

* OliVier public-key construction (`main.tex:578-599`).
* Communication protocol and Algorithm 4.1 (`main.tex:602-690`).
* Optimization of the communication process (`main.tex:969-990`).

## Formalization Notes

* In Algorithm 4.1 (`main.tex:642, 660-674`), substituting a vinegar guess `ȳ ∈ 𝔽₂^v` into an
  Oil-and-Vinegar polynomial `f_j(ȳ, y_oil)` produces `(M_{ȳ} y_oil)_j + f_j(ȳ, 0)` rather than the
  purely homogeneous linear expression `(M_{ȳ} y_oil)_j` (even when `f_j` is homogeneous of degree
  `2`, due to pure vinegar terms `y_a y_b` with `a, b < v`), and the compatibility residual check
  tests `w'_i + ∑_{j=1}^{n-v} d_{ij} w'_j = 0` for `i > n - v` (`w'_k = w_k + F(ȳ, 0)`). Both the
  counterexample (`alg_unshifted_linear_system_counterexample`) and the repaired soundness and
  completeness theorems are proved here.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_08375

open MvPolynomial
open scoped Matrix

local instance instFactPrimeTwoCrypto : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### Linear coordinate changes and OliVier key structure (`main.tex:580-599`) -/

/-- Composition `p(A x)` of a multivariate polynomial `p` with a linear transformation `A`. -/
def compLinear {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin n) R :=
  aeval (fun i : Fin n ↦ ∑ j : Fin n, C (A i j) * X j) p

@[simp]
theorem eval_compLinear {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (p : MvPolynomial (Fin n) R) (x : Fin n → R) :
    eval x (compLinear A p) = eval (A *ᵥ x) p := by
  have heq : (eval x).comp (aeval (fun i : Fin n ↦ ∑ j : Fin n, C (A i j) * X j)).toRingHom =
      eval (A *ᵥ x) :=
    MvPolynomial.ringHom_ext (fun c ↦ by simp)
      (fun i ↦ by simp [Matrix.mulVec, dotProduct])
  exact RingHom.congr_fun heq p

private lemma totalDegree_linearForm_le_one {R : Type*} [CommSemiring R] {n : ℕ}
    (row : Fin n → R) :
    (∑ j : Fin n, C (row j) * (X j : MvPolynomial (Fin n) R)).totalDegree ≤ 1 := by
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.sum_insert hjs]
    refine (totalDegree_add _ _).trans (max_le ?_ ih)
    have h1 : (C (row j) : MvPolynomial (Fin n) R).totalDegree ≤ 0 := by simp
    have h2 : (X j : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
      rw [X, totalDegree]
      refine Finset.sup_le fun m hm ↦ ?_
      rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
      simp
    have hmul := totalDegree_mul (C (row j)) (X j)
    omega

theorem isFullyQuadratic_compLinear {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) {p : MvPolynomial (Fin n) R} (hp : IsFullyQuadratic p) :
    IsFullyQuadratic (compLinear A p) := by
  rw [isFullyQuadratic_iff] at hp ⊢
  rw [compLinear, p.as_sum, map_sum]
  have hsum : ∀ s : Finset (Fin n →₀ ℕ),
      (∀ d ∈ s, d.degree ≤ 2) →
      (∑ d ∈ s, aeval (fun i : Fin n ↦ ∑ j : Fin n, C (A i j) * X j)
        (monomial d (p.coeff d))).totalDegree ≤ 2 := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert d t hdt ih =>
      rw [Finset.sum_insert hdt]
      refine (totalDegree_add _ _).trans
        (max_le ?_ (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm)))
      have hd_deg : d.degree ≤ 2 := hs d (Finset.mem_insert_self d t)
      rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
      have hprod : (∏ i ∈ d.support,
          (∑ j : Fin n, C (A i j) * X j) ^ d i).totalDegree ≤ d.degree := by
        rw [Finsupp.degree_apply]
        have hsup : ∀ u : Finset (Fin n),
            (∏ i ∈ u, (∑ j : Fin n, C (A i j) * X j) ^ d i).totalDegree ≤ ∑ i ∈ u, d i := by
          intro u
          induction u using Finset.induction_on with
          | empty => simp
          | insert i u' hiu' ihu =>
            rw [Finset.prod_insert hiu', Finset.sum_insert hiu']
            refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ihu)
            have hpow : ∀ e : ℕ, ((∑ j : Fin n, C (A i j) * X j) ^ e).totalDegree ≤ e := by
              intro e
              induction e with
              | zero => simp
              | succ e ihe =>
                rw [pow_succ]
                refine (totalDegree_mul _ _).trans ?_
                have hl := totalDegree_linearForm_le_one (A i)
                omega
            exact hpow (d i)
        exact hsup d.support
      have hc : (C (p.coeff d) : MvPolynomial (Fin n) R).totalDegree ≤ 0 := by simp
      have hmul := totalDegree_mul (C (p.coeff d))
        (∏ i ∈ d.support, (∑ j : Fin n, C (A i j) * X j) ^ d i)
      omega
  exact hsum p.support fun d hd ↦ (le_totalDegree hd).trans hp

/-- Secret key `(F, S, Q, Λ)` of the OliVier cryptosystem (`main.tex:580-588`), parameterized by
total variables `n`, vinegar variables `v`, and auxiliary fully quadratic equations `u`. -/
structure OlivierSecretKey (n v u : ℕ) where
  /-- Central Oil-and-Vinegar map `F = (f₁, ..., fₙ)`. -/
  centralMap : Fin n → MvPolynomial (Fin n) (ZMod 2)
  /-- Every central polynomial `fᵢ` is Oil-and-Vinegar with `v` vinegar variables. -/
  isOilVinegar_centralMap : ∀ i, IsOilVinegar v (centralMap i)
  /-- Invertible linear coordinate change `S ∈ GLₙ(𝔽₂)`. -/
  coordChange : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)
  /-- Auxiliary fully quadratic polynomials `q₁, ..., qᵤ`. -/
  quadMap : Fin u → MvPolynomial (Fin n) (ZMod 2)
  /-- Every `qⱼ` has total degree at most `2`. -/
  isQuadratic_quadMap : ∀ j, IsFullyQuadratic (quadMap j)
  /-- Mixing matrix `Λ = (λᵢⱼ) ∈ 𝔽₂^{n × u}`. -/
  mixingMatrix : Matrix (Fin n) (Fin u) (ZMod 2)

/-- The hidden Oil-and-Vinegar map `gᵢ(x) = fᵢ(S x)` (`main.tex:586`). -/
def OlivierSecretKey.hiddenOVMap {n v u : ℕ} (sk : OlivierSecretKey n v u) (i : Fin n) :
    MvPolynomial (Fin n) (ZMod 2) :=
  compLinear sk.coordChange.1 (sk.centralMap i)

lemma OlivierSecretKey.hiddenOVMap_def {n v u : ℕ} (sk : OlivierSecretKey n v u) (i : Fin n) :
    sk.hiddenOVMap i = compLinear sk.coordChange.1 (sk.centralMap i) := by rfl

/-- The OliVier public key `𝒫 = (p₁, ..., p_{n + u})` (`main.tex:589-596`), where
`pᵢ = gᵢ + ∑ⱼ λᵢⱼ qⱼ` for `i < n` and `p_{n + j} = qⱼ` for `j < u`. -/
def OlivierSecretKey.publicKey {n v u : ℕ} (sk : OlivierSecretKey n v u) :
    Fin (n + u) → MvPolynomial (Fin n) (ZMod 2) :=
  Fin.append
    (fun i : Fin n ↦ sk.hiddenOVMap i + ∑ j : Fin u, C (sk.mixingMatrix i j) * sk.quadMap j)
    sk.quadMap

@[simp]
lemma publicKey_castAdd {n v u : ℕ} (sk : OlivierSecretKey n v u) (i : Fin n) :
    sk.publicKey (Fin.castAdd u i) =
      sk.hiddenOVMap i + ∑ j : Fin u, C (sk.mixingMatrix i j) * sk.quadMap j := by
  simp [OlivierSecretKey.publicKey]

@[simp]
lemma publicKey_natAdd {n v u : ℕ} (sk : OlivierSecretKey n v u) (j : Fin u) :
    sk.publicKey (Fin.natAdd n j) = sk.quadMap j := by
  simp [OlivierSecretKey.publicKey]

/-- Every component of an OliVier public key is a fully quadratic polynomial. -/
theorem isFullyQuadratic_publicKey {n v u : ℕ} (sk : OlivierSecretKey n v u) (k : Fin (n + u)) :
    IsFullyQuadratic (sk.publicKey k) := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · rw [publicKey_castAdd, isFullyQuadratic_iff]
    have hg : (sk.hiddenOVMap i).totalDegree ≤ 2 := isFullyQuadratic_iff.mp
      (isFullyQuadratic_compLinear sk.coordChange.1 (sk.isOilVinegar_centralMap i).isFullyQuadratic)
    refine (totalDegree_add _ _).trans (max_le hg ?_)
    induction (Finset.univ : Finset (Fin u)) using Finset.induction_on with
    | empty => simp
    | insert j s hjs ih =>
      rw [Finset.sum_insert hjs]
      refine (totalDegree_add _ _).trans (max_le ?_ ih)
      have hc : (C (sk.mixingMatrix i j) : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 0 := by simp
      have hq : (sk.quadMap j).totalDegree ≤ 2 := isFullyQuadratic_iff.mp (sk.isQuadratic_quadMap j)
      have hm := totalDegree_mul (C (sk.mixingMatrix i j)) (sk.quadMap j)
      omega
  · rw [publicKey_natAdd]
    exact sk.isQuadratic_quadMap j

/-- Pointwise evaluation of a tuple of multivariate polynomials on `x ∈ 𝔽₂^n`. -/
def evalPolyTuple {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  fun k ↦ eval x (P k)

@[simp]
lemma evalPolyTuple_apply {m n : ℕ} (P : Fin m → MvPolynomial (Fin n) (ZMod 2))
    (x : Fin n → ZMod 2) (k : Fin m) :
    evalPolyTuple P x k = eval x (P k) := by rfl

/-- Non-degenerate existence witness for `OlivierSecretKey` under the standing parameter regime
`0 < v`, `2v < n`, and `n ≤ u` (`main.tex:580, 598`). -/
theorem olivierSecretKey_nonempty {n v u : ℕ} (hv : 0 < v) (h2v : 2 * v < n) (hnu : n ≤ u) :
    ∃ sk : OlivierSecretKey n v u,
      sk.centralMap ⟨0, by omega⟩ ≠ 0 ∧
      ∀ c : Fin n → ZMod 2, c ≠ 0 → c ᵥ* sk.mixingMatrix ≠ 0 := by
  have hvn : v ≤ n := by omega
  let v0 : Fin v := ⟨0, hv⟩
  let o0 : Fin n := ⟨v, by omega⟩
  have hx1 : ∀ k : Fin n, (X k : MvPolynomial (Fin n) (ZMod 2)).totalDegree ≤ 1 := fun k ↦ by
    rw [X, totalDegree]; refine Finset.sup_le fun m hm ↦ ?_
    rw [Finset.mem_singleton.mp (support_monomial_subset hm)]; simp
  have hf_ov : IsOilVinegar v
      (X (Fin.castLE hvn v0) * X o0 : MvPolynomial (Fin n) (ZMod 2)) := by
    rw [isOilVinegar_def]
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add (hx1 _) (hx1 _)), fun d hd ↦ ?_⟩
    rw [X, X, monomial_mul_monomial, mul_one] at hd
    rw [Finset.mem_singleton.mp (support_monomial_subset hd), oilDegree_add, oilDegree_single,
      oilDegree_single]
    have hnot : ¬ v ≤ (Fin.castLE hvn v0).1 := not_le.mpr v0.2
    simp only [hnot, ↓reduceIte, zero_add]
    split_ifs <;> omega
  let sk : OlivierSecretKey n v u :=
    { centralMap := fun _ ↦ X (Fin.castLE hvn v0) * X o0
      isOilVinegar_centralMap := fun _ ↦ hf_ov
      coordChange := 1
      quadMap := fun _ ↦ X o0 ^ 2
      isQuadratic_quadMap := fun _ ↦ by
        rw [isFullyQuadratic_iff, sq]
        exact (totalDegree_mul _ _).trans (Nat.add_le_add (hx1 o0) (hx1 o0))
      mixingMatrix := Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0 }
  refine ⟨sk, ?_, ?_⟩
  · intro h0
    have hev := congrArg (eval fun _ : Fin n ↦ (1 : ZMod 2)) h0
    simp [sk] at hev
  · intro c hc hmul
    apply hc
    ext i
    have hi := congrFun hmul (Fin.castLE hnu i)
    simp only [sk, Matrix.vecMul, dotProduct, Matrix.of_apply, Fin.val_castLE, Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro k _ hki
      have hval : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
      simp [hval]
    · intro habs; exact absurd (Finset.mem_univ i) habs

/-- Full-row-rank property of `Λ` (`main.tex:598`):
1. If `c ᵥ* Λ = 0` for a vector `c`, then `∑ᵢ cᵢ pᵢ = ∑ᵢ cᵢ gᵢ` eliminates all `qⱼ` terms, yielding
   a hidden Oil-and-Vinegar polynomial directly from the first `n` public equations.
2. `∀ c ≠ 0, c ᵥ* Λ ≠ 0` holds if and only if `rank(Λ) = n` (over `𝔽₂`), which forces `n ≤ u`. -/
theorem publicKey_linearComb_eliminates_quad {n v u : ℕ} (sk : OlivierSecretKey n v u)
    (c : Fin n → ZMod 2) (hc : c ᵥ* sk.mixingMatrix = 0) :
    ∑ i : Fin n, C (c i) * sk.publicKey (Fin.castAdd u i) =
      ∑ i : Fin n, C (c i) * sk.hiddenOVMap i := by
  simp only [publicKey_castAdd, mul_add, Finset.sum_add_distrib]
  suffices hzero : ∑ x : Fin n, C (c x) * ∑ j : Fin u, C (sk.mixingMatrix x j) * sk.quadMap j = 0 by
    rw [hzero, add_zero]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have hfactor : (∑ x : Fin n, C (c x) * (C (sk.mixingMatrix x j) * sk.quadMap j)) =
      C ((c ᵥ* sk.mixingMatrix) j) * sk.quadMap j := by
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [hfactor, hc, Pi.zero_apply, map_zero, zero_mul]

theorem no_quad_elimination_iff_mixingMatrix_rank_eq {n u : ℕ}
    (Λ : Matrix (Fin n) (Fin u) (ZMod 2)) :
    ((∀ c : Fin n → ZMod 2, c ≠ 0 → c ᵥ* Λ ≠ 0) ↔ Λ.rank = n) ∧
      (Λ.rank = n → n ≤ u) := by
  refine ⟨?_, fun hrk ↦ hrk ▸ Matrix.rank_le_width Λ⟩
  have hvec : (∀ c : Fin n → ZMod 2, c ≠ 0 → c ᵥ* Λ ≠ 0) ↔
      LinearMap.ker Λᵀ.mulVecLin = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    constructor
    · intro h c hc
      by_contra hc0
      apply h c hc0
      simpa [Matrix.mulVec_transpose] using hc
    · intro h c hc0 hmul
      exact hc0 (h c (by simpa [Matrix.mulVec_transpose] using hmul))
  rw [hvec, ← Submodule.finrank_eq_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker Λᵀ.mulVecLin
  have hdom : Module.finrank (ZMod 2) (Fin n → ZMod 2) = n := by simp
  have hrk_tr : Module.finrank (ZMod 2) (LinearMap.range Λᵀ.mulVecLin) = Λ.rank := by
    change Λᵀ.rank = Λ.rank
    exact Matrix.rank_transpose Λ
  rw [hdom, hrk_tr] at hrn
  omega

/-! ### Algorithm 4.1 (`\label{alg}`, `main.tex:605-690`) -/

/-- Concatenation `(ȳ | ỹ) ∈ 𝔽₂^n` of `v` vinegar coordinates and `n - v` oil coordinates. -/
def joinVinegarOil {n v : ℕ} (hv : v ≤ n)
    (yVin : Fin v → ZMod 2) (yOil : Fin (n - v) → ZMod 2) : Fin n → ZMod 2 :=
  fun i ↦ if hi : i.1 < v then yVin ⟨i.1, hi⟩ else yOil ⟨i.1 - v, by omega⟩

lemma joinVinegarOil_def {n v : ℕ} (hv : v ≤ n)
    (yVin : Fin v → ZMod 2) (yOil : Fin (n - v) → ZMod 2) (i : Fin n) :
    joinVinegarOil hv yVin yOil i =
      if hi : i.1 < v then yVin ⟨i.1, hi⟩ else yOil ⟨i.1 - v, by omega⟩ := by rfl

@[simp]
lemma joinVinegarOil_castLE {n v : ℕ} (hv : v ≤ n)
    (yVin : Fin v → ZMod 2) (yOil : Fin (n - v) → ZMod 2) (j : Fin v) :
    joinVinegarOil hv yVin yOil (Fin.castLE hv j) = yVin j := by
  simp [joinVinegarOil, j.isLt]

@[simp]
lemma joinVinegarOil_oil {n v : ℕ} (hv : v ≤ n)
    (yVin : Fin v → ZMod 2) (yOil : Fin (n - v) → ZMod 2) (r : Fin (n - v)) :
    joinVinegarOil hv yVin yOil ⟨v + r.1, by omega⟩ = yOil r := by
  have hnot : ¬ v + r.1 < v := by omega
  simp [joinVinegarOil, hnot]

lemma joinVinegarOil_split {n v : ℕ} (hv : v ≤ n) (y : Fin n → ZMod 2) :
    joinVinegarOil hv (fun j : Fin v ↦ y (Fin.castLE hv j))
      (fun r : Fin (n - v) ↦ y ⟨v + r.1, by omega⟩) = y := by
  ext i
  simp only [joinVinegarOil]
  split_ifs with hi
  · rfl
  · congr 1
    ext; dsimp; omega

/-- Step 1 of Algorithm 4.1 (`main.tex:618-630`): given ciphertext `b ∈ 𝔽₂^{n + u}`, Bob computes
`w^{(j)} = b^{(j)} + ∑_{k=1}^u λ_{jk} b^{(n + k)}`. -/
def unmixCiphertext {n u : ℕ} (Λ : Matrix (Fin n) (Fin u) (ZMod 2))
    (b : Fin (n + u) → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦ b (Fin.castAdd u j) + ∑ k : Fin u, Λ j k * b (Fin.natAdd n k)

/-- Matrix `W ∈ 𝔽₂^{n × t}` whose columns are the unmixed vectors `w₁, ..., w_t`
(`main.tex:630`). -/
def unmixMatrix {n u t : ℕ} (Λ : Matrix (Fin n) (Fin u) (ZMod 2))
    (b : Fin t → Fin (n + u) → ZMod 2) : Matrix (Fin n) (Fin t) (ZMod 2) :=
  Matrix.of fun j i ↦ unmixCiphertext Λ (b i) j

/-- Step 1 exactness: unmixing `b = 𝒫(a)` cancels the quadratic mask `Q(a)` over `𝔽₂` and recovers
`F(S a)`. -/
theorem unmixCiphertext_publicKey {n v u : ℕ} (sk : OlivierSecretKey n v u)
    (a : Fin n → ZMod 2) :
    unmixCiphertext sk.mixingMatrix (evalPolyTuple sk.publicKey a) =
      evalPolyTuple sk.centralMap (sk.coordChange.1 *ᵥ a) := by
  ext j
  simp only [unmixCiphertext, evalPolyTuple_apply, publicKey_castAdd, publicKey_natAdd, map_add,
    map_sum, map_mul, eval_C, OlivierSecretKey.hiddenOVMap, eval_compLinear]
  have hself : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  rw [add_assoc, hself, add_zero]

/-- Step 2 linear coefficient matrix `M_{ȳ} ∈ 𝔽₂^{n × (n - v)}` of the specialized Oil-and-Vinegar
system `f_j(ȳ, y_oil)` (`main.tex:636-640`). -/
def oilCoeffMatrix {n v : ℕ} (hv : v ≤ n)
    (F : Fin n → MvPolynomial (Fin n) (ZMod 2)) (yVin : Fin v → ZMod 2) :
    Matrix (Fin n) (Fin (n - v)) (ZMod 2) :=
  Matrix.of fun j r ↦
    eval (joinVinegarOil hv yVin (Pi.single r 1)) (F j) +
      eval (joinVinegarOil hv yVin 0) (F j)

/-- Affine vinegar constant shift `F(ȳ, 0) ∈ 𝔽₂^n` obtained upon substituting `ȳ` into `F`. -/
def vinegarShiftVec {n v : ℕ} (hv : v ≤ n)
    (F : Fin n → MvPolynomial (Fin n) (ZMod 2)) (yVin : Fin v → ZMod 2) :
    Fin n → ZMod 2 :=
  fun j ↦ eval (joinVinegarOil hv yVin 0) (F j)

private lemma oilDegree_eq_sum {n : ℕ} (v : ℕ) (d : Fin n →₀ ℕ) :
    oilDegree v d = (Finset.univ.filter (fun i : Fin n ↦ v ≤ i.1)).sum fun i ↦ d i := by
  induction d using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [oilDegree_add, oilDegree_single, ih]
    simp [Finset.sum_add_distrib, Finsupp.single_apply]

/-- Exact Oil-and-Vinegar specialization identity: for every Oil-and-Vinegar polynomial `f_j`,
`f_j(ȳ, y_oil) = (M_{ȳ} y_oil)_j + f_j(ȳ, 0)`. -/
theorem eval_joinVinegarOil_eq_mulVec_add {n v : ℕ} (hv : v ≤ n)
    (F : Fin n → MvPolynomial (Fin n) (ZMod 2))
    (hOV : ∀ j, IsOilVinegar v (F j))
    (yVin : Fin v → ZMod 2) (yOil : Fin (n - v) → ZMod 2) :
    evalPolyTuple F (joinVinegarOil hv yVin yOil) =
      oilCoeffMatrix hv F yVin *ᵥ yOil + vinegarShiftVec hv F yVin := by
  have hself : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  ext j
  simp only [evalPolyTuple_apply, Pi.add_apply, Matrix.mulVec, dotProduct, oilCoeffMatrix,
    Matrix.of_apply, vinegarShiftVec]
  have hmon : ∀ d : Fin n →₀ ℕ, oilDegree v d ≤ 1 → ∀ c : ZMod 2,
      eval (joinVinegarOil hv yVin yOil) (monomial d c) =
        (∑ r : Fin (n - v),
          (eval (joinVinegarOil hv yVin (Pi.single r 1)) (monomial d c) +
            eval (joinVinegarOil hv yVin 0) (monomial d c)) * yOil r) +
          eval (joinVinegarOil hv yVin 0) (monomial d c) := by
    intro d hod c
    by_cases hod0 : oilDegree v d = 0
    · have hall0 : ∀ i : Fin n, v ≤ i.1 → d i = 0 := by
        intro i hi
        have hle : d i ≤ oilDegree v d := by
          rw [oilDegree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
        omega
      have hev_const : ∀ z : Fin (n - v) → ZMod 2,
          eval (joinVinegarOil hv yVin z) (monomial d c) =
            eval (joinVinegarOil hv yVin 0) (monomial d c) := by
        intro z
        simp only [eval_monomial, Finsupp.prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hiv : i.1 < v
        · simp [joinVinegarOil, hiv]
        · rw [hall0 i (not_lt.mp hiv), pow_zero, pow_zero]
      simp_rw [hev_const, hself, zero_mul, Finset.sum_const_zero, zero_add]
    · have hod1 : oilDegree v d = 1 := by omega
      have hexists : ∃ i₀ : Fin n, v ≤ i₀.1 ∧ d i₀ = 1 ∧
          ∀ i : Fin n, v ≤ i.1 → i ≠ i₀ → d i = 0 := by
        have hpos : ∃ i₀ ∈ Finset.univ.filter (fun i : Fin n ↦ v ≤ i.1), 0 < d i₀ := by
          by_contra! hall
          have h0 : oilDegree v d = 0 := by
            rw [oilDegree_eq_sum]
            exact Finset.sum_eq_zero fun i hi ↦ Nat.eq_zero_of_le_zero (hall i hi)
          omega
        rcases hpos with ⟨i₀, hi₀f, hi₀p⟩
        have hi₀v : v ≤ i₀.1 := (Finset.mem_filter.mp hi₀f).2
        have hle1 : d i₀ ≤ 1 := by
          rw [← hod1, oilDegree_eq_sum]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀f
        have hdi₀ : d i₀ = 1 := by omega
        refine ⟨i₀, hi₀v, hdi₀, fun i hiv hne ↦ ?_⟩
        by_contra hne0
        have hsum2 : d i₀ + d i ≤ oilDegree v d := by
          rw [oilDegree_eq_sum, ← Finset.sum_pair hne.symm]
          exact Finset.sum_le_sum_of_subset fun k hk ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with hki₀ | hki
            · exact hki₀ ▸ hi₀f
            · exact hki ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiv⟩
        have hip : 0 < d i := Nat.pos_of_ne_zero hne0
        omega
      rcases hexists with ⟨i₀, hi₀v, hdi₀, hother⟩
      let r₀ : Fin (n - v) := ⟨i₀.1 - v, by omega⟩
      have hi₀_eq : (⟨v + r₀.1, by omega⟩ : Fin n) = i₀ := by ext; simp [r₀]; omega
      have hev_lin : ∀ z : Fin (n - v) → ZMod 2,
          eval (joinVinegarOil hv yVin z) (monomial d c) =
            (c * ∏ i ∈ d.support.erase i₀, joinVinegarOil hv yVin 0 i ^ d i) * z r₀ := by
        intro z
        simp only [eval_monomial, Finsupp.prod]
        have hi₀_supp : i₀ ∈ d.support := Finsupp.mem_support_iff.mpr (by omega)
        rw [← Finset.mul_prod_erase d.support _ hi₀_supp, hdi₀, pow_one]
        have hji₀ : joinVinegarOil hv yVin z i₀ = z r₀ := by
          rw [← hi₀_eq, joinVinegarOil_oil]
        rw [hji₀]
        have hprod_eq : (∏ i ∈ d.support.erase i₀, joinVinegarOil hv yVin z i ^ d i) =
            ∏ i ∈ d.support.erase i₀, joinVinegarOil hv yVin 0 i ^ d i := by
          refine Finset.prod_congr rfl fun i hi ↦ ?_
          have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
          by_cases hiv : i.1 < v
          · simp [joinVinegarOil, hiv]
          · rw [hother i (not_lt.mp hiv) hne, pow_zero, pow_zero]
        rw [hprod_eq]
        ring
      simp_rw [hev_lin, Pi.zero_apply, mul_zero, add_zero]
      rw [Finset.sum_eq_single r₀]
      · simp
      · intro r _ hne
        simp [Pi.single_eq_of_ne hne.symm]
      · intro habs; exact absurd (Finset.mem_univ r₀) habs
  let p := F j
  change eval (joinVinegarOil hv yVin yOil) p = _
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  have hrhs : (∑ r : Fin (n - v),
      (eval (joinVinegarOil hv yVin (Pi.single r 1)) p +
        eval (joinVinegarOil hv yVin 0) p) * yOil r) +
      eval (joinVinegarOil hv yVin 0) p =
      ∑ d ∈ p.support,
        ((∑ r : Fin (n - v),
          (eval (joinVinegarOil hv yVin (Pi.single r 1)) (monomial d (p.coeff d)) +
            eval (joinVinegarOil hv yVin 0) (monomial d (p.coeff d))) * yOil r) +
          eval (joinVinegarOil hv yVin 0) (monomial d (p.coeff d))) := by
    conv_lhs => rw [p.as_sum]
    simp only [map_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_add_distrib]
  rw [hrhs]
  exact Finset.sum_congr rfl fun d hd ↦ hmon d (((isOilVinegar_def v p).mp (hOV j)).2 d hd)
    (p.coeff d)

/-- Counterexample to the literal unshifted linear system `M_{ȳ} y_oil = w` in Algorithm 4.1
(`main.tex:642, 660-674`): there exists a homogeneous degree-2 Oil-and-Vinegar central map `F` with
`n = 3, v = 1` (`o = 2 > v = 1`) and a point `y = (ȳ | ỹ) ∈ 𝔽₂^3` such that `M_{ȳ} ỹ ≠ F(y)` and a
valid row dependency `M₂ = M₀ + M₁` fails the unshifted compatibility check `w₂ = w₀ + w₁`. -/
theorem alg_unshifted_linear_system_counterexample :
    ∃ (F : Fin 3 → MvPolynomial (Fin 3) (ZMod 2))
      (yVin : Fin 1 → ZMod 2) (yOil : Fin 2 → ZMod 2) (hv : 1 ≤ 3),
      (∀ j, (F j).IsHomogeneous 2 ∧ IsOilVinegar 1 (F j)) ∧
      let w := evalPolyTuple F (joinVinegarOil hv yVin yOil)
      let M := oilCoeffMatrix hv F yVin
      M *ᵥ yOil ≠ w ∧ M 2 = M 0 + M 1 ∧ w 2 ≠ w 0 + w 1 := by
  let F : Fin 3 → MvPolynomial (Fin 3) (ZMod 2) :=
    ![X 0 ^ 2 + X 0 * X 1, X 0 * X 2, X 0 * X 1 + X 0 * X 2]
  let yVin : Fin 1 → ZMod 2 := ![1]
  let yOil : Fin 2 → ZMod 2 := ![1, 0]
  have hv : 1 ≤ 3 := by decide
  refine ⟨F, yVin, yOil, hv, ?_, ?_⟩
  · intro j
    have h0_hom : (X 0 : MvPolynomial (Fin 3) (ZMod 2)).IsHomogeneous 1 := isHomogeneous_X _ 0
    have h1_hom : (X 1 : MvPolynomial (Fin 3) (ZMod 2)).IsHomogeneous 1 := isHomogeneous_X _ 1
    have h2_hom : (X 2 : MvPolynomial (Fin 3) (ZMod 2)).IsHomogeneous 1 := isHomogeneous_X _ 2
    have hx1 : ∀ k : Fin 3, (X k : MvPolynomial (Fin 3) (ZMod 2)).totalDegree ≤ 1 := fun k ↦ by
      rw [X, totalDegree]; refine Finset.sup_le fun m hm ↦ ?_
      rw [Finset.mem_singleton.mp (support_monomial_subset hm)]; simp
    have h00_ov : IsOilVinegar 1 (X 0 ^ 2 : MvPolynomial (Fin 3) (ZMod 2)) := by
      rw [isOilVinegar_def]
      refine ⟨by rw [sq]; exact (totalDegree_mul _ _).trans (Nat.add_le_add (hx1 0) (hx1 0)),
        fun d hd ↦ ?_⟩
      rw [X_pow_eq_monomial] at hd
      rw [Finset.mem_singleton.mp (support_monomial_subset hd), oilDegree_single]
      decide
    have h01_ov : IsOilVinegar 1 (X 0 * X 1 : MvPolynomial (Fin 3) (ZMod 2)) := by
      rw [isOilVinegar_def]
      refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add (hx1 0) (hx1 1)), fun d hd ↦ ?_⟩
      rw [X, X, monomial_mul_monomial, mul_one] at hd
      rw [Finset.mem_singleton.mp (support_monomial_subset hd), oilDegree_add, oilDegree_single,
        oilDegree_single]
      decide
    have h02_ov : IsOilVinegar 1 (X 0 * X 2 : MvPolynomial (Fin 3) (ZMod 2)) := by
      rw [isOilVinegar_def]
      refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add (hx1 0) (hx1 2)), fun d hd ↦ ?_⟩
      rw [X, X, monomial_mul_monomial, mul_one] at hd
      rw [Finset.mem_singleton.mp (support_monomial_subset hd), oilDegree_add, oilDegree_single,
        oilDegree_single]
      decide
    fin_cases j
    · exact ⟨(isHomogeneous_X_pow (0 : Fin 3) 2).add (h0_hom.mul h1_hom),
        isOilVinegar_add h00_ov h01_ov⟩
    · exact ⟨h0_hom.mul h2_hom, h02_ov⟩
    · exact ⟨(h0_hom.mul h1_hom).add (h0_hom.mul h2_hom), isOilVinegar_add h01_ov h02_ov⟩
  · dsimp only
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    have hj10 : joinVinegarOil hv yVin yOil = ![1, 1, 0] := by ext i; fin_cases i <;> rfl
    have hj00 : joinVinegarOil hv yVin 0 = ![1, 0, 0] := by ext i; fin_cases i <;> rfl
    have hj_e0 : joinVinegarOil hv yVin (Pi.single 0 1) = ![1, 1, 0] := by
      ext i; fin_cases i <;> rfl
    have hj_e1 : joinVinegarOil hv yVin (Pi.single 1 1) = ![1, 0, 1] := by
      ext i; fin_cases i <;> rfl
    have hw0 : evalPolyTuple F (joinVinegarOil hv yVin yOil) 0 = 0 := by
      simp [evalPolyTuple, F, hj10, h11]
    have hw1 : evalPolyTuple F (joinVinegarOil hv yVin yOil) 1 = 0 := by
      simp [evalPolyTuple, F, hj10]
    have hw2 : evalPolyTuple F (joinVinegarOil hv yVin yOil) 2 = 1 := by
      simp [evalPolyTuple, F, hj10]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      have h0 := congrFun heq 0
      rw [hw0, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      have hm0 : oilCoeffMatrix hv F yVin 0 0 = 1 := by
        simp [oilCoeffMatrix, hj_e0, hj00, F, h11]
      have hm1 : oilCoeffMatrix hv F yVin 0 1 = 0 := by
        simp [oilCoeffMatrix, hj_e1, hj00, F, h11]
      rw [hm0, hm1] at h0
      simp [yOil] at h0
    · ext r
      fin_cases r <;> simp [oilCoeffMatrix, hj_e0, hj_e1, hj00, F, h11]
    · rw [hw0, hw1, hw2]
      decide

/-- Row-dependency relation `M_{n - v + i} = ∑_{j < n - v} D_{i, j} M_j` expressing the bottom `v`
rows of `M_{ȳ}` as linear combinations of its top `n - v` rows (`main.tex:650-652`). -/
def IsRowDependency {n v : ℕ} (hv : v ≤ n)
    (M : Matrix (Fin n) (Fin (n - v)) (ZMod 2))
    (D : Matrix (Fin v) (Fin (n - v)) (ZMod 2)) : Prop :=
  ∀ (i : Fin v) (r : Fin (n - v)),
    M ⟨n - v + i.1, by omega⟩ r = ∑ j : Fin (n - v), D i j * M ⟨j.1, by omega⟩ r

/-- Repaired residual vector `w'_{n - v + i} + ∑_{j < n - v} D_{i, j} w'_j ∈ 𝔽₂^v` for Step 2 of
Algorithm 4.1 (`main.tex:654-674`), where `w' = w + F(ȳ, 0)`. -/
def algResidualVec {n v : ℕ} (hv : v ≤ n)
    (D : Matrix (Fin v) (Fin (n - v)) (ZMod 2)) (w' : Fin n → ZMod 2) : Fin v → ZMod 2 :=
  fun i ↦ w' ⟨n - v + i.1, by omega⟩ + ∑ j : Fin (n - v), D i j * w' ⟨j.1, by omega⟩

/-- Step 2 compatibility necessity (zero false rejections): if `b = 𝒫(a)` and `ȳ` equals the vinegar
slice of `S a`, then the shifted right-hand side `w' = unmix(b) + F(ȳ, 0)` satisfies `M_{ȳ} ỹ = w'`
and annihilates `algResidualVec` for every row-dependency matrix `D`. -/
theorem alg_residual_eq_zero_of_true_guess {n v u : ℕ} (hv : v ≤ n)
    (sk : OlivierSecretKey n v u) (a : Fin n → ZMod 2)
    (D : Matrix (Fin v) (Fin (n - v)) (ZMod 2))
    (hD : IsRowDependency hv
      (oilCoeffMatrix hv sk.centralMap (fun j ↦ (sk.coordChange.1 *ᵥ a) (Fin.castLE hv j))) D) :
    let y := sk.coordChange.1 *ᵥ a
    let yVin : Fin v → ZMod 2 := fun j ↦ y (Fin.castLE hv j)
    let yOil : Fin (n - v) → ZMod 2 := fun r ↦ y ⟨v + r.1, by omega⟩
    let w := unmixCiphertext sk.mixingMatrix (evalPolyTuple sk.publicKey a)
    let w' := w + vinegarShiftVec hv sk.centralMap yVin
    oilCoeffMatrix hv sk.centralMap yVin *ᵥ yOil = w' ∧
      algResidualVec hv D w' = 0 := by
  have hself : ∀ x : ZMod 2, x + x = 0 := fun x ↦ by fin_cases x <;> decide
  dsimp only
  set y := sk.coordChange.1 *ᵥ a
  set yVin : Fin v → ZMod 2 := fun j ↦ y (Fin.castLE hv j)
  set yOil : Fin (n - v) → ZMod 2 := fun r ↦ y ⟨v + r.1, by omega⟩
  set w := unmixCiphertext sk.mixingMatrix (evalPolyTuple sk.publicKey a)
  have hw : w = evalPolyTuple sk.centralMap (joinVinegarOil hv yVin yOil) := by
    dsimp only [w]
    rw [unmixCiphertext_publicKey sk a]
    change evalPolyTuple sk.centralMap y = _
    rw [← joinVinegarOil_split hv y]
  have hlin : oilCoeffMatrix hv sk.centralMap yVin *ᵥ yOil =
      w + vinegarShiftVec hv sk.centralMap yVin := by
    rw [hw, eval_joinVinegarOil_eq_mulVec_add hv sk.centralMap sk.isOilVinegar_centralMap]
    ext j
    simp only [Pi.add_apply, add_assoc]
    rw [hself, add_zero]
  refine ⟨hlin, ?_⟩
  ext i
  simp only [algResidualVec, Pi.zero_apply, ← hlin, Matrix.mulVec, dotProduct]
  have hrow : ∑ r : Fin (n - v),
      oilCoeffMatrix hv sk.centralMap yVin ⟨n - v + i.1, by omega⟩ r * yOil r =
      ∑ j : Fin (n - v), D i j *
        ∑ r : Fin (n - v), oilCoeffMatrix hv sk.centralMap yVin ⟨j.1, by omega⟩ r * yOil r := by
    simp_rw [fun r ↦ hD i r, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  rw [hrow, hself]

/-- Step 3–5 preimage soundness and hash agreement (`main.tex:675-686`): when the top
`(n - v) × (n - v)` block `M_top` of `M_{ȳ}` is invertible and `M_{ȳ}` satisfies `IsRowDependency`
with `D`, vanishing of `algResidualVec` guarantees a unique `yOil ∈ 𝔽₂^{n - v}` solving
`M_{ȳ} yOil = w + F(ȳ, 0)`, and `x = S⁻¹(ȳ | yOil)` recovers `F(S x) = w` (and agrees on `H(x)` with
Alice whenever `x = a_k`). -/
theorem alg_preimage_soundness {n v u : ℕ} (hv : v ≤ n)
    (sk : OlivierSecretKey n v u)
    (yVin : Fin v → ZMod 2)
    (Mtop : Matrix.GeneralLinearGroup (Fin (n - v)) (ZMod 2))
    (hMtop : ∀ j r : Fin (n - v),
      Mtop.1 j r = oilCoeffMatrix hv sk.centralMap yVin ⟨j.1, by omega⟩ r)
    (D : Matrix (Fin v) (Fin (n - v)) (ZMod 2))
    (hD : IsRowDependency hv (oilCoeffMatrix hv sk.centralMap yVin) D)
    {b : Fin (n + u) → ZMod 2}
    (hres : algResidualVec hv D
      (unmixCiphertext sk.mixingMatrix b + vinegarShiftVec hv sk.centralMap yVin) = 0) :
    let w := unmixCiphertext sk.mixingMatrix b
    let w' := w + vinegarShiftVec hv sk.centralMap yVin
    let yOil := (Mtop⁻¹).val *ᵥ fun j : Fin (n - v) ↦ w' ⟨j.1, by omega⟩
    let x := (sk.coordChange⁻¹).val *ᵥ joinVinegarOil hv yVin yOil
    oilCoeffMatrix hv sk.centralMap yVin *ᵥ yOil = w' ∧
      (∀ z : Fin (n - v) → ZMod 2,
        oilCoeffMatrix hv sk.centralMap yVin *ᵥ z = w' → z = yOil) ∧
      evalPolyTuple sk.centralMap (sk.coordChange.1 *ᵥ x) = w ∧
      (evalPolyTuple sk.quadMap x = (fun j ↦ b (Fin.natAdd n j)) →
        evalPolyTuple sk.publicKey x = b) := by
  have hself : ∀ s : ZMod 2, s + s = 0 := fun s ↦ by fin_cases s <;> decide
  dsimp only
  set w := unmixCiphertext sk.mixingMatrix b
  set w' := w + vinegarShiftVec hv sk.centralMap yVin
  set wTop : Fin (n - v) → ZMod 2 := fun j ↦ w' ⟨j.1, by omega⟩
  set yOil := (Mtop⁻¹).val *ᵥ wTop
  set x := (sk.coordChange⁻¹).val *ᵥ joinVinegarOil hv yVin yOil
  have htop_sol : Mtop.1 *ᵥ yOil = wTop := by
    simp [yOil, Matrix.mulVec_mulVec]
  have hfull_sol : oilCoeffMatrix hv sk.centralMap yVin *ᵥ yOil = w' := by
    ext k
    by_cases hk : k.1 < n - v
    · let j : Fin (n - v) := ⟨k.1, hk⟩
      have hkj : (⟨j.1, by omega⟩ : Fin n) = k := Fin.ext rfl
      have hj := congrFun htop_sol j
      rw [Matrix.mulVec, dotProduct] at hj ⊢
      rw [← hkj]
      simpa only [← hMtop j] using hj
    · let i : Fin v := ⟨k.1 - (n - v), by omega⟩
      have hki : (⟨n - v + i.1, by omega⟩ : Fin n) = k := by ext; simp [i]; omega
      rw [← hki, Matrix.mulVec, dotProduct]
      simp_rw [fun r ↦ hD i r, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have htop_i : ∀ j : Fin (n - v),
          (∑ r : Fin (n - v), oilCoeffMatrix hv sk.centralMap yVin ⟨j.1, by omega⟩ r * yOil r) =
            w' ⟨j.1, by omega⟩ := by
        intro j
        have hj := congrFun htop_sol j
        dsimp only [wTop] at hj
        rw [Matrix.mulVec, dotProduct] at hj
        rw [← hj]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [hMtop j r]
      have hsum_eq :
          (∑ j : Fin (n - v), ∑ r : Fin (n - v),
            D i j * (oilCoeffMatrix hv sk.centralMap yVin ⟨j.1, by omega⟩ r * yOil r)) =
          ∑ j : Fin (n - v), D i j * w' ⟨j.1, by omega⟩ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, htop_i j]
      rw [hsum_eq]
      have hri := congrFun hres i
      simp only [algResidualVec, Pi.zero_apply] at hri
      have hadd := congrArg (· + w' ⟨n - v + i.1, by omega⟩) hri
      rw [zero_add, add_right_comm, hself, zero_add] at hadd
      exact hadd
  have huniq : ∀ z : Fin (n - v) → ZMod 2,
      oilCoeffMatrix hv sk.centralMap yVin *ᵥ z = w' → z = yOil := by
    intro z hz
    have hMz : Mtop.1 *ᵥ z = wTop := by
      ext j
      have hj := congrFun hz ⟨j.1, by omega⟩
      simpa only [Matrix.mulVec, dotProduct, ← hMtop j] using hj
    calc z = ((Mtop⁻¹).val * Mtop.1) *ᵥ z := by simp
      _ = (Mtop⁻¹).val *ᵥ (Mtop.1 *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = yOil := by rw [hMz]
  have hx_mul : sk.coordChange.1 *ᵥ x = joinVinegarOil hv yVin yOil := by
    simp [x, Matrix.mulVec_mulVec]
  have hcentral : evalPolyTuple sk.centralMap (sk.coordChange.1 *ᵥ x) = w := by
    rw [hx_mul, eval_joinVinegarOil_eq_mulVec_add hv sk.centralMap sk.isOilVinegar_centralMap,
      hfull_sol]
    ext j
    simp only [w', Pi.add_apply, add_assoc]
    rw [hself, add_zero]
  refine ⟨hfull_sol, huniq, hcentral, fun hquad ↦ ?_⟩
  ext k
  refine Fin.addCases (fun j ↦ ?_) (fun r ↦ ?_) k
  · simp only [evalPolyTuple_apply, publicKey_castAdd, map_add, map_sum, map_mul, eval_C,
      OlivierSecretKey.hiddenOVMap, eval_compLinear]
    have hcj := congrFun hcentral j
    rw [evalPolyTuple_apply] at hcj
    rw [hcj]
    have hqj : ∀ r : Fin u, eval x (sk.quadMap r) = b (Fin.natAdd n r) := fun r ↦
      congrFun hquad r
    simp_rw [hqj]
    simp only [w, unmixCiphertext, add_assoc]
    rw [hself, add_zero]
  · simpa [evalPolyTuple_apply] using congrFun hquad r

/-- Exhaustive termination over `𝔽₂^v` and shared hash agreement (`main.tex:684-690`): for every
Alice challenge list `a : Fin t → Fin n → ZMod 2`, every index `k : Fin t`, and every hash function
`H`, there exists a vinegar guess `ȳ ∈ 𝔽₂^v` and oil vector `ỹ ∈ 𝔽₂^{n - v}` solving the repaired
linear system whose recovered preimage `x = S⁻¹(ȳ | ỹ)` satisfies `𝒫(x) = 𝒫(a k)` and
`H x ∈ Finset.univ.image (H ∘ a)`. -/
theorem alg_exhaustive_termination {n v u t : ℕ} {α : Type*} [DecidableEq α]
    (hv : v ≤ n) (sk : OlivierSecretKey n v u)
    (a : Fin t → Fin n → ZMod 2) (k : Fin t) (H : (Fin n → ZMod 2) → α) :
    ∃ (yVin : Fin v → ZMod 2) (yOil : Fin (n - v) → ZMod 2),
      oilCoeffMatrix hv sk.centralMap yVin *ᵥ yOil =
        unmixCiphertext sk.mixingMatrix (evalPolyTuple sk.publicKey (a k)) +
          vinegarShiftVec hv sk.centralMap yVin ∧
      let x := (sk.coordChange⁻¹).val *ᵥ joinVinegarOil hv yVin yOil
      x = a k ∧
      evalPolyTuple sk.publicKey x = evalPolyTuple sk.publicKey (a k) ∧
      H x ∈ Finset.univ.image (fun i : Fin t ↦ H (a i)) := by
  let y := sk.coordChange.1 *ᵥ a k
  let yVin : Fin v → ZMod 2 := fun j ↦ y (Fin.castLE hv j)
  let yOil : Fin (n - v) → ZMod 2 := fun r ↦ y ⟨v + r.1, by omega⟩
  have hself : ∀ s : ZMod 2, s + s = 0 := fun s ↦ by fin_cases s <;> decide
  refine ⟨yVin, yOil, ?_, ?_⟩
  · rw [unmixCiphertext_publicKey]
    change oilCoeffMatrix hv sk.centralMap yVin *ᵥ yOil =
      evalPolyTuple sk.centralMap y + vinegarShiftVec hv sk.centralMap yVin
    rw [← joinVinegarOil_split hv y,
      eval_joinVinegarOil_eq_mulVec_add hv sk.centralMap sk.isOilVinegar_centralMap]
    ext j
    simp only [Pi.add_apply, add_assoc]
    rw [hself, add_zero]
  · dsimp only
    have hx : (sk.coordChange⁻¹).val *ᵥ joinVinegarOil hv yVin yOil = a k := by
      rw [joinVinegarOil_split hv y]
      simp [y, Matrix.mulVec_mulVec]
    refine ⟨hx, by rw [hx], ?_⟩
    rw [hx]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ k)

/-! ### Section 8 communication optimizations (`main.tex:969-990`) -/

/-- Method of Four Russians precomputed chunk vector `C^{(h)}_e = ∑_{j < s} e_j W_{h s + j}`
(`main.tex:974-975`). -/
def fourRussiansChunk {q s t : ℕ}
    (W : Matrix (Fin (q * s)) (Fin t) (ZMod 2)) (h : Fin q) (e : Fin s → ZMod 2) :
    Fin t → ZMod 2 :=
  ∑ j : Fin s, e j • W ⟨h.1 * s + j.1, by
    calc h.1 * s + j.1 < h.1 * s + s := Nat.add_lt_add_left j.2 _
      _ = (h.1 + 1) * s := by ring
      _ ≤ q * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h.2)⟩

/-- Exact chunk decomposition (`main.tex:975-976`): any row combination `∑_{r < q s} d_r W_r` equals
the sum of `q` precomputed Four-Russians chunk vectors `C^{(h)}_{e_h}`. -/
theorem fourRussians_sum_eq {q s t : ℕ}
    (W : Matrix (Fin (q * s)) (Fin t) (ZMod 2)) (d : Fin (q * s) → ZMod 2) :
    (∑ r : Fin (q * s), d r • W r) =
      ∑ h : Fin q, fourRussiansChunk W h fun j : Fin s ↦
        d ⟨h.1 * s + j.1, by
          calc h.1 * s + j.1 < h.1 * s + s := Nat.add_lt_add_left j.2 _
            _ = (h.1 + 1) * s := by ring
            _ ≤ q * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h.2)⟩ := by
  unfold fourRussiansChunk
  let eqv : Fin q × Fin s ≃ Fin (q * s) :=
    { toFun := fun ⟨h, j⟩ ↦ ⟨h.1 * s + j.1, by
        calc h.1 * s + j.1 < h.1 * s + s := Nat.add_lt_add_left j.2 _
          _ = (h.1 + 1) * s := by ring
          _ ≤ q * s := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h.2)⟩
      invFun := fun r ↦
        have hs0 : 0 < s := by
          by_contra hs
          have h0 : s = 0 := by omega
          exact Fin.elim0 (cast (by rw [h0, mul_zero]) r)
        ⟨⟨r.1 / s, Nat.div_lt_of_lt_mul (by rw [mul_comm s q]; exact r.2)⟩,
         ⟨r.1 % s, Nat.mod_lt _ hs0⟩⟩
      left_inv := fun ⟨h, j⟩ ↦ by
        have hs0 : 0 < s := Nat.zero_lt_of_lt j.2
        ext
        · dsimp
          rw [mul_comm h.1 s, Nat.mul_add_div hs0, Nat.div_eq_of_lt j.2, add_zero]
        · dsimp
          rw [mul_comm h.1 s, Nat.mul_add_mod, Nat.mod_eq_of_lt j.2]
      right_inv := fun r ↦ by
        ext
        dsimp
        rw [mul_comm (r.1 / s) s, Nat.div_add_mod] }
  rw [← Fintype.sum_prod_type', ← eqv.sum_comp]
  rfl

/-- Number of precomputed chunk vectors `2^s * ((n - v) / s)` stored in the Four-Russians table
(`main.tex:977`). -/
def fourRussiansStorage (o s : ℕ) : ℕ :=
  2 ^ s * (o / s)

/-- Columnwise bitwise OR over `θ` residual rows (`main.tex:979`): `true` in column `k` iff at
least one of the `θ` checked residual entries in column `k` is non-zero. -/
def orFilterCol {θ t : ℕ} (res : Matrix (Fin θ) (Fin t) (ZMod 2)) (k : Fin t) : Bool :=
  decide (∃ r : Fin θ, res r k ≠ 0)

/-- Soundness of the `θ`-row OR filter (`main.tex:979`): if the bitwise OR of the `θ` residual rows
is `true` across all `t` columns (`1`), then no challenge index `k` has zero residual on those `θ`
rows. -/
theorem orFilter_sound {θ t : ℕ} (res : Matrix (Fin θ) (Fin t) (ZMod 2))
    (hall : ∀ k : Fin t, orFilterCol res k = true) :
    ¬ ∃ k : Fin t, ∀ r : Fin θ, res r k = 0 := by
  rintro ⟨k, hk0⟩
  rcases decide_eq_true_eq.mp (hall k) with ⟨r, hr⟩
  exact hr (hk0 r)

/-- Among the `2^θ` residual vectors in `𝔽₂^θ`, the zero vector is the unique vector passing the
`θ`-row OR filter (`main.tex:979`, giving false-positive ratio `1 / 2^θ`, e.g., `1 / 2^8 = 1 / 256`
for `θ = 8`). -/
theorem card_zero_residual_vec (θ : ℕ) :
    ((Finset.univ : Finset (Fin θ → ZMod 2)).filter
        (fun v ↦ !decide (∃ r : Fin θ, v r ≠ 0))).card = 1 ∧
      Fintype.card (Fin θ → ZMod 2) = 2 ^ θ := by
  refine ⟨?_, by simp [ZMod.card]⟩
  have hset : (Finset.univ : Finset (Fin θ → ZMod 2)).filter
      (fun v ↦ !decide (∃ r : Fin θ, v r ≠ 0)) = {0} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
      decide_eq_false_iff_not, not_exists, not_not, Finset.mem_singleton]
    exact ⟨fun h ↦ funext h, fun hv r ↦ by rw [hv]; rfl⟩
  rw [hset, Finset.card_singleton]

/-- Per-guess verification operation count `((n - v) / s) * θ + θ` (`main.tex:981-983`). -/
def perGuessVerifyOps (o s θ : ℕ) : ℕ :=
  (o / s) * θ + θ

/-- Maximum total verification operation count `2^{v - log₂ t} * (((n - v) / s) * θ + θ)`
(`main.tex:985-988`). -/
def maxTotalVerifyOps (v log2t o s θ : ℕ) : ℕ :=
  2 ^ (v - log2t) * perGuessVerifyOps o s θ

end Papers.arxiv_2405_08375

end
