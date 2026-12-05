module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Andrés Armario, Ronan Egan, Hadi
   Kharaghani, Padraig Ó Catháin, "A generalisation of bent vectors for Butson Hadamard
   matrices", arXiv:2412.16579v2, https://arxiv.org/abs/2412.16579, DOI:
   https://doi.org/10.1007/s12095-026-00922-x. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ButsonHadamard
public import PaperLib.NumberTheory.Cyclotomic.PrimeAutomorphism
public import PaperLib.NumberTheory.Cyclotomic.SelfConjugate

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Tactic

/-!
# Preliminaries on Butson Hadamard Matrices, Bent Vectors, and Cyclotomic Fields

Introductory results and algebraic preliminaries for generalized bent vectors of Butson Hadamard
matrices (`arXiv:2412.16579v2`), on canonical carriers under standard Lean axioms:

1. **Character tables, Sylvester matrices, bent predicates**: `F(G) ∈ BH(|G|, exp G)`
   (`abelianCharMatrix_mulVec`), binary Sylvester recurrence, `±1` self-dual bent / eigenvector
   characterizations, and `IsBent*`.
2. **Monomial equivalence, logarithmic form, dephasing**: `BH(n, k)` monomial invariance
   (`isButsonHadamard_monomial_act`), `butsonLog` (`zetaRoot_pow_val_butsonLog`),
   `formaLogMatrix ∈ BH(4, 8)`, and existence of a dephased representative.
3. **Kumar--Scholtz--Welch construction**: conjugate self-dual bent vectors for `F(Cₖᵐ)`
   (`m` even).
4. **Algebraic number theory**: unit-modulus cyclotomic integers, prime splitting, BJL stabilizer
   criterion (`primeSelfConjugateMod_iff_forall_stabilizer`), self-conjugacy, `5 mod 13`
   (`example_five_mod_thirteen_selfConj`), and determinant even-valuation parity.
-/

public section

namespace Papers.arxiv_2412_16579

open Matrix Complex NumberField IsCyclotomicExtension IsCyclotomicExtension.Rat
open scoped Kronecker Pointwise

/-! ### 1. Character Tables, Sylvester Matrices, and Bent Vectors -/

section Introduction

/-- Determinant identity `det H * star (det H) = n ^ n` for a complex `BH(n, k)` matrix. -/
theorem det_mul_star_det_of_isButsonHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {k : ℕ} {H : Matrix n n ℂ} (hH : H.IsButsonHadamard k) :
    H.det * star H.det = (Fintype.card n : ℂ) ^ Fintype.card n := hH.det_mul_star_det

/-- Character table `F(G)` of a finite abelian group `G` of exponent `k` lies in `BH(|G|, k)`. -/
theorem charTable_isButsonHadamard {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (e : G ≃ AddChar G ℂ) {k : ℕ} (hexp : AddMonoid.exponent G = k) :
    (abelianCharMatrixOn e).IsButsonHadamard k :=
  isButsonHadamard_abelianCharMatrixOn_of_exponent e hexp

/-- Character table `F(G)` lies in `BH(|G|, k)` when `0 < k` and `AddMonoid.exponent G ∣ k`. -/
theorem charTable_isButsonHadamard_of_exponent_dvd {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (e : G ≃ AddChar G ℂ) {k : ℕ} (hk : 0 < k)
    (hdvd : AddMonoid.exponent G ∣ k) : (abelianCharMatrixOn e).IsButsonHadamard k :=
  isButsonHadamard_abelianCharMatrixOn_of_exponent_dvd e hk hdvd

/-- Every finite abelian group `G` admits `e : G ≃ AddChar G ℂ` with `F(G) ∈ BH(|G|, exp G)`. -/
theorem exists_charTable_isButsonHadamard (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    ∃ e : G ≃ AddChar G ℂ, (abelianCharMatrixOn e).IsButsonHadamard (AddMonoid.exponent G) :=
  ⟨Fintype.equivOfCardEq (AddChar.card_eq (α := G)).symm,
    isButsonHadamard_abelianCharMatrixOn_of_exponent _ rfl⟩

/-- Action of `F(G)` on `f : G → ℂ` evaluates character inner products against `star f`. -/
theorem abelianCharMatrix_mulVec {G : Type*} [AddCommGroup G] [Fintype G]
    (f : G → ℂ) (χ : AddChar G ℂ) :
    (abelianCharMatrix G *ᵥ f) χ = ∑ g : G, χ g * star (star f g) := by
  simp [Matrix.mulVec, dotProduct, abelianCharMatrix_apply]

/-- The `n × n` discrete Fourier matrix `F(Cₙ)` lies in `BH(n, n)`. -/
theorem fourier_isButsonHadamard (n : ℕ) [NeZero n] :
    (fourierButsonMatrix n).IsButsonHadamard n := isButsonHadamard_fourierButsonMatrix n

/-- Binary Sylvester matrix `F(C₂ᵐ) = sylvesterGenMatrix 2 m` of order `2 ^ m`. -/
noncomputable def sylvesterMatrix (m : ℕ) :
    Matrix (Fin m → ZMod 2) (Fin m → ZMod 2) ℂ := sylvesterGenMatrix 2 m
/-- Definitional unfolding of `sylvesterMatrix`. -/
theorem sylvesterMatrix_def (m : ℕ) : sylvesterMatrix m = sylvesterGenMatrix 2 m := by rfl
@[simp, grind =] theorem sylvesterMatrix_apply (m : ℕ) (x y : Fin m → ZMod 2) :
    sylvesterMatrix m x y = ZMod.stdAddChar (∑ i, x i * y i) := sylvesterGenMatrix_apply 2 m x y

/-- Canonical index equivalence `Fin 2 × (Fin m → ZMod 2) ≃ (Fin (m + 1) → ZMod 2)`. -/
def sylvesterConsEquiv (m : ℕ) : (Fin 2 × (Fin m → ZMod 2)) ≃ (Fin (m + 1) → ZMod 2) :=
  (Equiv.prodCongr (ZMod.finEquiv 2).toEquiv (.refl _)).trans (Fin.consEquiv fun _ ↦ ZMod 2)
/-- Definitional unfolding of `sylvesterConsEquiv`. -/
theorem sylvesterConsEquiv_def (m : ℕ) : sylvesterConsEquiv m =
    (Equiv.prodCongr (ZMod.finEquiv 2).toEquiv (.refl _)).trans (Fin.consEquiv fun _ ↦ ZMod 2) :=
  by rfl
@[simp, grind =] theorem sylvesterConsEquiv_apply (m : ℕ) (a : Fin 2) (f : Fin m → ZMod 2) :
    sylvesterConsEquiv m (a, f) = Fin.cons (ZMod.finEquiv 2 a) f := by rfl
@[simp, grind =] theorem sylvesterConsEquiv_symm_apply (m : ℕ) (x : Fin (m + 1) → ZMod 2) :
    (sylvesterConsEquiv m).symm x = ((ZMod.finEquiv 2).symm (x 0), fun i : Fin m ↦ x i.succ) := by
  rw [sylvesterConsEquiv_def, Equiv.symm_trans_apply, Fin.consEquiv_symm_apply]; rfl

private lemma stdAddChar_zmod_two_eq_one_or_neg_one (a : ZMod 2) :
    ZMod.stdAddChar a = 1 ∨ ZMod.stdAddChar a = -1 := by
  rw [← sq_eq_one_iff, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,
    CharP.cast_eq_zero, zero_mul, AddChar.map_zero_eq_one]

/-- Kronecker recurrence `!![1, 1; 1, -1] ⊗ₖ sylvesterMatrix m` equals `sylvesterMatrix (m+1)`. -/
theorem sylvesterMatrix_succ (m : ℕ) :
    ((!![(1 : ℂ), 1; 1, -1] ⊗ₖ sylvesterMatrix m).reindex
      (sylvesterConsEquiv m) (sylvesterConsEquiv m)) = sylvesterMatrix (m + 1) := by
  have h1 : ZMod.stdAddChar (1 : ZMod 2) = -1 :=
    (stdAddChar_zmod_two_eq_one_or_neg_one 1).resolve_left fun h ↦
      absurd (ZMod.injective_stdAddChar (h.trans (ZMod.stdAddChar.map_zero_eq_one).symm))
        (by decide)
  have h2 : (fourierButsonMatrix 2).submatrix (ZMod.finEquiv 2) (ZMod.finEquiv 2) =
      !![(1 : ℂ), 1; 1, -1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [fourierButsonMatrix_apply, h1]
  ext x y; simp [← h2, fourierButsonMatrix_apply, ← AddChar.map_add_eq_mul, Fin.sum_univ_succ]

/-- Every binary Sylvester matrix `sylvesterMatrix m` belongs to `BH(2^m, 2)`. -/
theorem isButsonHadamard_sylvesterMatrix (m : ℕ) : (sylvesterMatrix m).IsButsonHadamard 2 :=
  isButsonHadamard_sylvesterGenMatrix 2 m

/-- Squaring `sylvesterMatrix m` yields `2 ^ m • 1`. -/
theorem sylvesterMatrix_mul_self (m : ℕ) :
    sylvesterMatrix m * sylvesterMatrix m = ((2 ^ m : ℕ) : ℂ) • 1 := by
  have hconj : (sylvesterMatrix m)ᴴ = sylvesterMatrix m := by
    ext x y; rw [conjTranspose_apply, sylvesterMatrix_def,
      (isSymm_sylvesterGenMatrix 2 m).apply x y, ← sylvesterMatrix_def, sylvesterMatrix_apply]
    rcases stdAddChar_zmod_two_eq_one_or_neg_one (∑ i, x i * y i) with h | h <;> simp [h]
  simpa [hconj, ZMod.card] using (isButsonHadamard_sylvesterMatrix m).isHadamard.mul_conjTranspose

private lemma real_rpow_half_eq_sqrt_two_pow (m : ℕ) :
    (2 : ℝ) ^ ((m : ℝ) / 2) = Real.sqrt (Fintype.card (Fin m → ZMod 2)) := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat, eq_comm,
    Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
    ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]; norm_num

private lemma sq_eq_one_of_eq_one_or_neg_one {m : ℕ} {x : (Fin m → ZMod 2) → ℂ}
    (hx : ∀ i, x i = 1 ∨ x i = -1) (i : Fin m → ZMod 2) : x i ^ 2 = 1 := by
  rcases hx i with h | h <;> simp [h]

/-- A `±1` vector `x` mapped by `sylvesterMatrix m` to `2 ^ (m / 2) • y` (`y` `±1`) is bent. -/
theorem isBentVector_sylvesterMatrix_of_mulVec {m : ℕ} {x y : (Fin m → ZMod 2) → ℂ}
    (hx : ∀ i, x i = 1 ∨ x i = -1) (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hxy : sylvesterMatrix m *ᵥ x = (((2 : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) • y) :
    IsBentVector 2 (sylvesterMatrix m) x :=
  .of_mulVec_eq_smul (y := y) (isButsonHadamard_sylvesterMatrix m)
    (sq_eq_one_of_eq_one_or_neg_one hx) (fun i ↦ by rcases hy i with h | h <;> simp [h])
    (by rw [← real_rpow_half_eq_sqrt_two_pow m]; exact hxy)

/-- A `±1` vector `x` is self-dual bent for `sylvesterMatrix m` iff
`sylvesterMatrix m *ᵥ x = ± 2 ^ (m / 2) • x`. -/
theorem isSelfDualBentVector_sylvesterMatrix_iff (m : ℕ)
    {x : (Fin m → ZMod 2) → ℂ} (hx : ∀ i, x i = 1 ∨ x i = -1) :
    IsSelfDualBentVector 2 (sylvesterMatrix m) x ↔
      sylvesterMatrix m *ᵥ x = (((2 : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) • x ∨
        sylvesterMatrix m *ᵥ x = -((((2 : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) • x) := by
  constructor
  · intro hsdb; obtain ⟨μ, hμ, hmul⟩ := hsdb.exists_unitary_smul
    rw [← real_rpow_half_eq_sqrt_two_pow m] at hmul
    have hμ_im : μ.im = 0 := by
      have hlhs := congrArg Complex.im (congrArg (· * x 0) (congrFun hmul 0))
      have h0 : ((sylvesterMatrix m *ᵥ x) 0 * x 0).im = 0 := by
        have hx_im : ∀ i, (x i).im = 0 := fun i ↦ by rcases hx i with h | h <;> simp [h]
        simp [mulVec, dotProduct, hx_im]
      have hsq : x 0 * x 0 = 1 := by rcases hx 0 with h | h <;> simp [h]
      simp [h0, mul_assoc, hsq] at hlhs
      exact hlhs.resolve_left (by positivity)
    have hμ_abs : |μ.re| = 1 := by
      rwa [← Real.norm_eq_abs, ← Complex.norm_real,
        show (μ.re : ℂ) = μ from Complex.ext rfl hμ_im.symm]
    rcases abs_eq zero_le_one |>.mp hμ_abs with hre | hre
    · exact Or.inl (by rwa [show μ = 1 from Complex.ext hre hμ_im, one_smul] at hmul)
    · exact Or.inr (by rwa [show μ = -1 from Complex.ext hre (by simp [hμ_im]), neg_one_smul,
        smul_neg] at hmul)
  · rintro (h | h)
    · exact .of_mulVec_eq_smul (isButsonHadamard_sylvesterMatrix m)
        (sq_eq_one_of_eq_one_or_neg_one hx) (μ := 1) norm_one
        (by rwa [← real_rpow_half_eq_sqrt_two_pow m, one_smul])
    · exact .of_mulVec_eq_smul (isButsonHadamard_sylvesterMatrix m)
        (sq_eq_one_of_eq_one_or_neg_one hx) (μ := -1) (by simp)
        (by rwa [← real_rpow_half_eq_sqrt_two_pow m, neg_one_smul, smul_neg])

/-- A `±1` vector `x` is self-dual bent for `sylvesterMatrix m` iff `x` is an eigenvector. -/
theorem isSelfDualBentVector_sylvesterMatrix_iff_exists_eigenvalue (m : ℕ)
    {x : (Fin m → ZMod 2) → ℂ} (hx : ∀ i, x i = 1 ∨ x i = -1) :
    IsSelfDualBentVector 2 (sylvesterMatrix m) x ↔
      ∃ lam : ℂ, sylvesterMatrix m *ᵥ x = lam • x := by
  rw [isSelfDualBentVector_sylvesterMatrix_iff m hx]
  refine ⟨by rintro (h | h); exacts [⟨_, h⟩, ⟨_, by rw [neg_smul]; exact h⟩], fun ⟨lam, hlam⟩ ↦ ?_⟩
  have hsq : ((2 ^ m : ℕ) : ℂ) • x = (lam * lam) • x := by
    nth_rw 1 [← Matrix.one_mulVec x]
    rw [← Matrix.smul_mulVec, ← sylvesterMatrix_mul_self m, ← Matrix.mulVec_mulVec, hlam,
      Matrix.mulVec_smul, hlam, smul_smul]
  have h0 := congrFun hsq 0; simp only [Pi.smul_apply, smul_eq_mul] at h0
  have hpow : lam ^ 2 = (((2 : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) ^ 2 := by
    rw [sq, mul_right_cancel₀ (by rcases hx 0 with h | h <;> simp [h]) h0.symm,
      ← Complex.ofReal_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 2,
      ← Real.rpow_mul (by norm_num)]; norm_num
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with h | h
  exacts [Or.inl (h ▸ hlam), Or.inr (by rwa [h, neg_smul] at hlam)]

/-- Non-degenerate witness for `isSelfDualBentVector_sylvesterMatrix_iff`: on `Fin 2 → ZMod 2`
(order `4`), there exists a `±1`-valued self-dual bent vector for `sylvesterMatrix 2`. -/
theorem isSelfDualBent_sylvesterMatrix_two_witness :
    ∃ x : (Fin 2 → ZMod 2) → ℂ,
      (∀ i, x i = 1 ∨ x i = -1) ∧ IsSelfDualBentVector 2 (sylvesterMatrix 2) x := by
  obtain ⟨x, hx⟩ := Matrix.exists_isSelfDualBentVector_sylvesterGenMatrix_two_two
  rw [sylvesterMatrix_def]
  exact ⟨x, fun i ↦ sq_eq_one_iff.mp (hx.isBent.pow_eq_one i), hx⟩

section BentPreds
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `H`-bent predicate (`H ∈ BH(n, k)`, `x_i^k = 1`, `‖(H *ᵥ x)_i‖ = √n`). -/
def IsBent (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop := IsBentVector k H x
/-- Definitional unfolding of `IsBent`. -/
theorem isBent_def (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) :
    IsBent k H x = IsBentVector k H x := by rfl
@[simp, grind =] theorem isBent_iff {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ} :
    IsBent k H x ↔ IsBentVector k H x := Iff.rfl

/-- Characterization of `IsBent` via `zetaRoot k ^ t` entries and unit-modulus transform `y`. -/
theorem isBent_iff_exists {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ} :
    IsBent k H x ↔ H.IsButsonHadamard k ∧ (∀ i, ∃ t : ℕ, x i = zetaRoot k ^ t) ∧
      ∃ y : n → ℂ, (∀ i, ‖y i‖ = 1) ∧ H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • y := by
  rw [isBent_iff, isBentVector_iff_exists]
  refine ⟨fun ⟨hH, hx, y, hy, hxy⟩ ↦ ⟨hH, fun i ↦ ?_, y, hy, hxy⟩,
    fun ⟨hH, hx, y, hy, hxy⟩ ↦ ⟨hH, fun i ↦ ?_, y, hy, hxy⟩⟩
  · have := hH.neZero_phase; obtain ⟨a, ha⟩ := (pow_eq_one_iff_exists_zmod k).mp (hx i)
    exact ⟨a.val, by rw [zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val, ha]⟩
  · obtain ⟨t, ht⟩ := hx i
    rw [ht, ← pow_mul, mul_comm t k, pow_mul, zetaRoot_pow_eq_one hH.k_pos.ne', one_pow]

/-- Self-dual `H`-bent predicate (`H *ᵥ x = √n • (μ • x)` with `‖μ‖ = 1`). -/
def IsSelfDualBent (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop := IsSelfDualBentVector k H x
/-- Definitional unfolding of `IsSelfDualBent`. -/
theorem isSelfDualBent_def (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) :
    IsSelfDualBent k H x = IsSelfDualBentVector k H x := by rfl
@[simp, grind =] theorem isSelfDualBent_iff {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ} :
    IsSelfDualBent k H x ↔ IsSelfDualBentVector k H x := Iff.rfl
/-- Characterization of `IsSelfDualBent` via `IsBent` and a unimodular multiplier. -/
theorem isSelfDualBent_iff_exists {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ} :
    IsSelfDualBent k H x ↔ IsBent k H x ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • (μ • x) := by
  rw [isSelfDualBent_iff, isSelfDualBentVector_iff, isBent_iff]

/-- Conjugate self-dual `H`-bent predicate (`H *ᵥ x = √n • (μ • star x)` with `‖μ‖ = 1`). -/
def IsConjSelfDualBent (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) : Prop :=
  IsConjSelfDualBentVector k H x
/-- Definitional unfolding of `IsConjSelfDualBent`. -/
theorem isConjSelfDualBent_def (k : ℕ) (H : Matrix n n ℂ) (x : n → ℂ) :
    IsConjSelfDualBent k H x = IsConjSelfDualBentVector k H x := by rfl
@[simp, grind =] theorem isConjSelfDualBent_iff {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ} :
    IsConjSelfDualBent k H x ↔ IsConjSelfDualBentVector k H x := Iff.rfl
/-- Characterization of `IsConjSelfDualBent` via `IsBent` and a unimodular multiplier. -/
theorem isConjSelfDualBent_iff_exists {k : ℕ} {H : Matrix n n ℂ} {x : n → ℂ} :
    IsConjSelfDualBent k H x ↔ IsBent k H x ∧
      ∃ μ : ℂ, ‖μ‖ = 1 ∧ H *ᵥ x = (Real.sqrt (Fintype.card n) : ℂ) • (μ • star x) := by
  rw [isConjSelfDualBent_iff, isConjSelfDualBentVector_iff, isBent_iff]

end BentPreds

end Introduction

/-! ### 2. Butson Hadamard Equivalence, Logarithmic Form, and Dephasing -/

section ButsonEquivAndLog

/-- Action of `k`-th root monomial matrices `(P, Q)` on `BH(n, k)` preserves `BH(n, k)`. -/
theorem isButsonHadamard_monomial_act {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] [StarRing R] {k : ℕ} {H P Q : Matrix n n R}
    (hH : H.IsButsonHadamard k) (hP : IsButsonMonomial k P) (hQ : IsButsonMonomial k Q) :
    (P * H * Qᴴ).IsButsonHadamard k :=
  IsButsonEquiv.isButsonHadamard hH ((isButsonEquiv_iff).mpr ⟨P, Q, hP, hQ, rfl⟩)

/-- Hadamard equivalence on `BH(n, k)` is an equivalence relation when `0 < k`. -/
theorem isButsonEquiv_equivalence {n R : Type*} [Fintype n] [DecidableEq n]
    [CommSemiring R] [StarRing R] {k : ℕ} (hk : 0 < k) :
    Equivalence (IsButsonEquiv (n := n) (R := R) k) :=
  ⟨isButsonEquiv_refl hk, fun h ↦ h.symm, fun h₁₂ h₂₃ ↦ h₁₂.trans h₂₃⟩

/-- Exponentiating `butsonLog k H` via `zetaRoot k` recovers `H` entrywise. -/
theorem zetaRoot_pow_val_butsonLog {m n : Type*} {k : ℕ} [NeZero k] {H : Matrix m n ℂ}
    (hpow : ∀ i j, H i j ^ k = 1) (i : m) (j : n) :
    zetaRoot k ^ (butsonLog k H i j).val = H i j := by
  rw [butsonLog_apply, zetaRoot_pow_val_rootLog (hpow i j)]

/-- Exponent matrix in `ZMod 8` for `formaLogMatrix`. -/
def formaLogExp : Matrix (Fin 4) (Fin 4) (ZMod 8) :=
  !![0, 0, 0, 0; 0, 2, 4, 6; 0, 4, 0, 4; 0, 6, 4, 2]
/-- Definitional unfolding of `formaLogExp`. -/
theorem formaLogExp_def :
    formaLogExp = !![0, 0, 0, 0; 0, 2, 4, 6; 0, 4, 0, 4; 0, 6, 4, 2] := by rfl
@[simp, grind =] theorem formaLogExp_apply (i j : Fin 4) :
    formaLogExp i j = !![0, 0, 0, 0; 0, 2, 4, 6; 0, 4, 0, 4; 0, 6, 4, 2] i j := by rfl

/-- Complex `BH(4, 8)` matrix with logarithmic form `formaLogExp`. -/
noncomputable def formaLogMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦ zetaRoot 8 ^ (formaLogExp i j).val
/-- Definitional unfolding of `formaLogMatrix`. -/
theorem formaLogMatrix_def :
    formaLogMatrix = Matrix.of fun i j ↦ zetaRoot 8 ^ (formaLogExp i j).val := by rfl
@[simp, grind =] theorem formaLogMatrix_apply (i j : Fin 4) :
    formaLogMatrix i j = zetaRoot 8 ^ (formaLogExp i j).val := by rfl

/-- `formaLogMatrix` is a Butson Hadamard matrix in `BH(4, 8)`. -/
theorem isButsonHadamard_formaLogMatrix : formaLogMatrix.IsButsonHadamard 8 := by
  have heq : formaLogMatrix =
      (fourierButsonMatrix 4).submatrix (ZMod.finEquiv 4) (ZMod.finEquiv 4) := by
    have h8sq : zetaRoot 8 ^ 2 = zetaRoot 4 := by
      rw [zetaRoot_def, zetaRoot_def, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    ext i j
    have hmod : formaLogExp i j = ((2 * (i.val * j.val) : ℕ) : ZMod 8) := by
      fin_cases i <;> fin_cases j <;> decide
    rw [formaLogMatrix_apply, zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val, hmod,
      ← zetaRoot_pow_nat_eq_stdAddChar, pow_mul, h8sq, zetaRoot_pow_nat_eq_stdAddChar,
      submatrix_apply, fourierButsonMatrix_apply]
    congr 1
  rw [heq]
  exact ((isButsonHadamard_submatrix_equiv_iff (ZMod.finEquiv 4).toEquiv
    (ZMod.finEquiv 4).toEquiv).mpr (isButsonHadamard_fourierButsonMatrix 4)).dvd_phase
    (by decide) (by decide)

/-- `formaLogMatrix` is dephased at index `0`. -/
theorem isDephasedAt_formaLogMatrix : IsDephasedAt 0 formaLogMatrix :=
  isDephasedAt_iff.mpr ⟨fun j ↦ by fin_cases j <;> simp, fun i ↦ by fin_cases i <;> simp⟩

/-- `butsonLog 8 formaLogMatrix` equals the explicit `4 × 4` matrix over `ZMod 8`. -/
theorem butsonLog_formaLogMatrix :
    butsonLog 8 formaLogMatrix = !![0, 0, 0, 0; 0, 2, 4, 6; 0, 4, 0, 4; 0, 6, 4, 2] := by
  ext i j; rw [butsonLog_apply, formaLogMatrix_apply, rootLog_zetaRoot_pow, ZMod.natCast_zmod_val,
    formaLogExp_apply]

/-- Every `BH(n, k)` matrix over `Fin n` (`n ≠ 0`) is Hadamard-equivalent to a matrix dephased
at `0`. -/
theorem exists_isButsonEquiv_isDephasedAt_zero {n : ℕ} [NeZero n] {k : ℕ}
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsButsonHadamard k) :
    ∃ H' : Matrix (Fin n) (Fin n) ℂ, IsButsonEquiv k H H' ∧ IsDephasedAt 0 H' :=
  exists_isButsonEquiv_isDephasedAt hH 0

end ButsonEquivAndLog

/-! ### 3. Kumar--Scholtz--Welch Conjugate Self-Dual Bent Vectors -/

section KumarScholtzWelch

/-- Kumar--Scholtz--Welch quadratic form `∑ i, x_i * x_{t + i}` on `(Fin (2 * t) → ZMod k)`. -/
def kswQuadraticForm (k t : ℕ) (x : Fin (2 * t) → ZMod k) : ZMod k :=
  ∑ i : Fin t, x ⟨i.1, by omega⟩ * x ⟨t + i.1, by omega⟩
/-- Definitional unfolding of `kswQuadraticForm`. -/
theorem kswQuadraticForm_def (k t : ℕ) (x : Fin (2 * t) → ZMod k) :
    kswQuadraticForm k t x = ∑ i : Fin t, x ⟨i.1, by omega⟩ * x ⟨t + i.1, by omega⟩ := by rfl
@[simp, grind =] theorem kswQuadraticForm_apply (k t : ℕ) (x : Fin (2 * t) → ZMod k) :
    kswQuadraticForm k t x = ∑ i : Fin t, x ⟨i.1, by omega⟩ * x ⟨t + i.1, by omega⟩ := by rfl

/-- Kumar--Scholtz--Welch vector `c ↦ zetaRoot k ^ (kswQuadraticForm k t c).val`. -/
noncomputable def kswBentVector (k t : ℕ) (c : Fin (2 * t) → ZMod k) : ℂ :=
  zetaRoot k ^ (kswQuadraticForm k t c).val
/-- Definitional unfolding of `kswBentVector`. -/
theorem kswBentVector_def (k t : ℕ) (c : Fin (2 * t) → ZMod k) :
    kswBentVector k t c = zetaRoot k ^ (kswQuadraticForm k t c).val := by rfl
@[simp, grind =] theorem kswBentVector_apply (k t : ℕ) (c : Fin (2 * t) → ZMod k) :
    kswBentVector k t c = zetaRoot k ^ (kswQuadraticForm k t c).val := by rfl

/-- Character form of `kswBentVector`. -/
theorem kswBentVector_eq_stdAddChar (k t : ℕ) [NeZero k] (c : Fin (2 * t) → ZMod k) :
    kswBentVector k t c = ZMod.stdAddChar (kswQuadraticForm k t c) := by
  rw [kswBentVector_apply, zetaRoot_pow_nat_eq_stdAddChar, ZMod.natCast_zmod_val]

private def splitFinTwoMulEquiv (k t : ℕ) :
    (Fin (2 * t) → ZMod k) ≃ (Fin t → ZMod k) × (Fin t → ZMod k) where
  toFun x := (fun i ↦ x ⟨i.1, by omega⟩, fun i ↦ x ⟨t + i.1, by omega⟩)
  invFun ab j := if hj : j.1 < t then ab.1 ⟨j.1, hj⟩ else ab.2 ⟨j.1 - t, by omega⟩
  left_inv x := funext fun j ↦ by
    by_cases hj : j.1 < t <;> simp only [hj, ↓reduceDIte]
    exact congrArg x (Fin.ext (by dsimp; omega))
  right_inv ab := Prod.ext (funext fun i ↦ by simp [i.2])
    (funext fun i ↦ by simp [show ¬ t + i.1 < t by omega])

private lemma addChar_map_sum {ι A M : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

private lemma ksw_inner_double_sum (k : ℕ) [NeZero k] (u₁ u₂ : ZMod k) :
    (∑ a : ZMod k, ∑ b : ZMod k, ZMod.stdAddChar (u₁ * a + (u₂ + a) * b)) =
      (k : ℂ) * ZMod.stdAddChar (-(u₁ * u₂)) := by
  have hms : ∀ z : ZMod k, (ZMod.stdAddChar (N := k)).mulShift z = 0 ↔ z = 0 := fun z ↦
    AddChar.eq_zero_iff.trans
      ⟨fun h ↦ ZMod.injective_stdAddChar (by simpa using h 1), fun h y ↦ by simp [h]⟩
  have hinner (a : ZMod k) : (∑ b : ZMod k, ZMod.stdAddChar (u₁ * a + (u₂ + a) * b)) =
      if u₂ + a = 0 then (k : ℂ) * ZMod.stdAddChar (u₁ * a) else 0 := by
    have hsum : (∑ b : ZMod k, ZMod.stdAddChar (u₁ * a + (u₂ + a) * b)) =
        ZMod.stdAddChar (u₁ * a) *
          ∑ b : ZMod k, (ZMod.stdAddChar (N := k)).mulShift (u₂ + a) b := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
        rw [AddChar.map_add_eq_mul, AddChar.mulShift_apply]
    simp_rw [hsum, AddChar.sum_eq_ite, hms]; split_ifs <;> simp [ZMod.card, mul_comm]
  simp_rw [hinner, add_eq_zero_iff_neg_eq, Finset.sum_ite_eq]; simp [mul_neg]

/-- Kumar--Scholtz--Welch matrix-vector identity: `F(Cₖ²ᵗ) x = kᵗ • star x`. -/
theorem ex_sd_bent_mulVec (k t : ℕ) [NeZero k] :
    sylvesterGenMatrix k (2 * t) *ᵥ kswBentVector k t =
      ((k : ℝ) ^ t : ℂ) • star (kswBentVector k t) := by
  ext u
  have hstar : star (kswBentVector k t u) = ZMod.stdAddChar (-kswQuadraticForm k t u) := by
    rw [kswBentVector_eq_stdAddChar, AddChar.map_neg_eq_inv]
    exact star_eq_inv_of_pow_eq_one (NeZero.ne k) ((pow_eq_one_iff_exists_zmod k).mpr ⟨_, rfl⟩)
  rw [Pi.smul_apply, smul_eq_mul, Pi.star_apply, hstar, Matrix.mulVec, dotProduct]
  let u₁ : Fin t → ZMod k := fun i ↦ u ⟨i.1, by omega⟩
  let u₂ : Fin t → ZMod k := fun i ↦ u ⟨t + i.1, by omega⟩
  have h1 : (∑ x : Fin (2 * t) → ZMod k,
      sylvesterGenMatrix k (2 * t) u x * kswBentVector k t x) =
      ∑ a : Fin t → ZMod k, ∑ b : Fin t → ZMod k,
        ∏ i : Fin t, ZMod.stdAddChar (u₁ i * a i + (u₂ i + a i) * b i) := by
    rw [← (splitFinTwoMulEquiv k t).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [sylvesterGenMatrix_apply, kswBentVector_eq_stdAddChar, ← AddChar.map_add_eq_mul,
      ← addChar_map_sum]; congr 1
    rw [← (finCongr (two_mul t)).symm.sum_comp, Fin.sum_univ_add, ← Finset.sum_add_distrib,
      kswQuadraticForm_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hl : (splitFinTwoMulEquiv k t).symm (a, b) ⟨i.1, by omega⟩ = a i := by
      simp [splitFinTwoMulEquiv, i.2]
    have hr : (splitFinTwoMulEquiv k t).symm (a, b) ⟨t + i.1, by omega⟩ = b i := by
      dsimp [splitFinTwoMulEquiv]; split_ifs <;> [omega; exact congrArg b (Fin.ext (by simp))]
    rw [show (finCongr (two_mul t)).symm (Fin.castAdd t i) = ⟨i.1, by omega⟩ from Fin.ext rfl,
      show (finCongr (two_mul t)).symm (Fin.natAdd t i) = ⟨t + i.1, by omega⟩ from Fin.ext rfl,
      hl, hr]; dsimp [u₁, u₂]; ring
  have h2 : (∑ a : Fin t → ZMod k, ∑ b : Fin t → ZMod k,
      ∏ i : Fin t, ZMod.stdAddChar (u₁ i * a i + (u₂ i + a i) * b i)) =
      ∏ i : Fin t, ∑ a : ZMod k, ∑ b : ZMod k, ZMod.stdAddChar (u₁ i * a + (u₂ i + a) * b) := by
    rw [Finset.sum_congr rfl fun a _ ↦
      (Fintype.prod_sum fun i b ↦ ZMod.stdAddChar (u₁ i * a i + (u₂ i + a i) * b)).symm]
    exact (Fintype.prod_sum fun i a ↦
      ∑ b : ZMod k, ZMod.stdAddChar (u₁ i * a + (u₂ i + a) * b)).symm
  rw [h1, h2]; simp_rw [ksw_inner_double_sum k, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← addChar_map_sum, kswQuadraticForm_apply,
    ← Finset.sum_neg_distrib]; push_cast; rfl

private lemma kswBentVector_pow_k (k t : ℕ) [NeZero k] (c : Fin (2 * t) → ZMod k) :
    kswBentVector k t c ^ k = 1 := by
  rw [kswBentVector_apply, ← pow_mul, mul_comm _ k, pow_mul,
    zetaRoot_pow_eq_one (NeZero.ne k), one_pow]

/-- `kswBentVector k t` is conjugate self-dual bent for `sylvesterGenMatrix k (2 * t)`. -/
theorem ex_sd_bent (k t : ℕ) [NeZero k] :
    IsConjSelfDualBentVector k (sylvesterGenMatrix k (2 * t)) (kswBentVector k t) := by
  refine .of_mulVec_eq_smul (isButsonHadamard_sylvesterGenMatrix k (2 * t))
    (kswBentVector_pow_k k t) (μ := 1) norm_one ?_
  have hsqrt : Real.sqrt (Fintype.card (Fin (2 * t) → ZMod k)) = (k : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_mul', Nat.cast_pow, Nat.cast_pow,
      Real.sqrt_sq (by positivity)]
  rw [hsqrt, one_smul, ex_sd_bent_mulVec]; push_cast; rfl

/-- Kumar--Scholtz--Welch vector indexed directly over `Fin m` for an even dimension `m`. -/
noncomputable def kswBentVectorEven (k m : ℕ) (hm : Even m) (c : Fin m → ZMod k) : ℂ :=
  kswBentVector k (m / 2) (c ∘ Fin.cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)))
/-- Definitional unfolding of `kswBentVectorEven`. -/
theorem kswBentVectorEven_def (k m : ℕ) (hm : Even m) (c : Fin m → ZMod k) :
    kswBentVectorEven k m hm c =
      kswBentVector k (m / 2) (c ∘ Fin.cast (Nat.mul_div_cancel' (even_iff_two_dvd.mp hm))) :=
  by rfl
@[simp, grind =] theorem kswBentVectorEven_apply (k m : ℕ) (hm : Even m)
    (c : Fin m → ZMod k) : kswBentVectorEven k m hm c =
      zetaRoot k ^ (∑ i : Fin (m / 2),
        c ⟨i.1, by have := even_iff_two_dvd.mp hm; omega⟩ *
          c ⟨m / 2 + i.1, by have := even_iff_two_dvd.mp hm; omega⟩).val := by
  rw [kswBentVectorEven_def, kswBentVector_apply, kswQuadraticForm_apply]; rfl

/-- Matrix-vector identity `F(Cₖᵐ) x = k ^ (m / 2) • star x` for any even `m`. -/
theorem ex_sd_bent_even_mulVec (k m : ℕ) [NeZero k] (hm : Even m) :
    sylvesterGenMatrix k m *ᵥ kswBentVectorEven k m hm =
      (((k : ℝ) ^ ((m : ℝ) / 2) : ℝ) : ℂ) • star (kswBentVectorEven k m hm) := by
  have h2t : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)
  let e := Equiv.piCongrLeft' (fun _ ↦ ZMod k) (finCongr h2t)
  rw [show (m : ℝ) / 2 = ((m / 2 : ℕ) : ℝ) by nth_rw 1 [← h2t]; push_cast; ring,
    Real.rpow_natCast]
  ext u; have hu := congrFun (ex_sd_bent_mulVec k (m / 2)) (e.symm u)
  have hk : kswBentVector k (m / 2) (e.symm u) = kswBentVectorEven k m hm u := rfl
  simp only [Pi.smul_apply, smul_eq_mul, Pi.star_apply] at hu ⊢
  rw [hk] at hu; push_cast at hu ⊢
  rw [← hu, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, ← e.sum_comp]
  refine Finset.sum_congr rfl fun v _ ↦ congrArg₂ (· * ·) ?_ (by rw [kswBentVectorEven_def]; rfl)
  rw [sylvesterGenMatrix_apply, sylvesterGenMatrix_apply]; congr 1
  rw [← (finCongr h2t).sum_comp]; exact Finset.sum_congr rfl fun i _ ↦ by simp [e]

/-- For any `k ≠ 0` and even `m`, `kswBentVectorEven k m hm` is conjugate self-dual bent. -/
theorem ex_sd_bent_even (k m : ℕ) [NeZero k] (hm : Even m) :
    IsConjSelfDualBentVector k (sylvesterGenMatrix k m) (kswBentVectorEven k m hm) := by
  refine .of_mulVec_eq_smul (isButsonHadamard_sylvesterGenMatrix k m)
    (fun c ↦ kswBentVector_pow_k k (m / 2) _) (μ := 1) norm_one ?_
  have h2t : 2 * (m / 2) = m := Nat.mul_div_cancel' (even_iff_two_dvd.mp hm)
  have hsqrt : Real.sqrt (Fintype.card (Fin m → ZMod k)) = (k : ℝ) ^ ((m : ℝ) / 2) := by
    rw [show (m : ℝ) / 2 = ((m / 2 : ℕ) : ℝ) by nth_rw 1 [← h2t]; push_cast; ring,
      Real.rpow_natCast, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    nth_rw 1 [← h2t]
    rw [mul_comm, pow_mul, Nat.cast_pow, Nat.cast_pow, Real.sqrt_sq (by positivity)]
  rw [hsqrt, one_smul, ex_sd_bent_even_mulVec]

end KumarScholtzWelch

/-! ### 4. Algebraic Number Theory Preliminaries -/

section AlgebraicNumberTheory

/-- Any algebraic integer of modulus `1` in `ℤ[ζ_k]` has the form `± ζ_k ^ t`. -/
theorem prop_cycint {k : ℕ} [NeZero k] {z : ℂ}
    (hz : z ∈ Algebra.adjoin ℤ ({zetaRoot k} : Set ℂ)) (hnorm : ‖z‖ = 1) :
    ∃ t : ℕ, z = zetaRoot k ^ t ∨ z = -(zetaRoot k ^ t) := by
  obtain ⟨s, t, hst⟩ := eq_or_neg_eq_pow_of_mem_adjoin_of_norm_eq_one
    (isPrimitiveRoot_zetaRoot (NeZero.ne k)) hz hnorm
  cases s <;> [exact ⟨t, Or.inr (by simpa using hst)⟩; exact ⟨t, Or.inl (by simpa using hst)⟩]

/-- `orderOf (p : ZMod (ordCompl[p] k))` is the least positive `f` with `p ^ f ≡ 1 [MOD k / k_p]`.
-/
theorem orderOf_zmod_ordCompl_eq_sInf {k p : ℕ} [NeZero k] (hp : p.Prime) :
    orderOf (p : ZMod (ordCompl[p] k)) =
      sInf {f : ℕ | 0 < f ∧ p ^ f ≡ 1 [MOD ordCompl[p] k]} := by
  let m := ordCompl[p] k; have : NeZero m := ⟨(Nat.ordCompl_pos p (NeZero.ne k)).ne'⟩
  have hcop : Nat.Coprime p m :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp (NeZero.ne k))
  have hpow : (p : ZMod m) ^ Fintype.card (ZMod m)ˣ = 1 := by
    have h := congrArg Units.val (pow_card_eq_one (x := ZMod.unitOfCoprime p hcop))
    rwa [Units.val_pow_eq_pow_val, Units.val_one, ZMod.coe_unitOfCoprime] at h
  have hmem : orderOf (p : ZMod m) ∈ {f : ℕ | 0 < f ∧ p ^ f ≡ 1 [MOD m]} :=
    ⟨orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Fintype.card_pos, hpow⟩),
      by rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, pow_orderOf_eq_one]⟩
  exact le_antisymm (le_csInf ⟨_, hmem⟩ fun f hf ↦ Nat.le_of_dvd hf.1 (orderOf_dvd_of_pow_eq_one
    (by rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]; exact hf.2)))
    (Nat.sInf_le hmem)

section CyclotomicPrimes
variable (k : ℕ) [NeZero k] (K : Type*) [Field K] [NumberField K]
  [IsCyclotomicExtension {k} ℚ K] (p : ℕ) [Fact p.Prime]

/-- Prime ideal factorization of `p ℤ[ζ_k]` (Ireland--Rosen). -/
theorem thm_cycprime_factorization :
    (Ideal.span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) =
      (∏ P ∈ ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).toFinset, P) ^
        (ordProj[p] k).totient := map_span_prime_eq_prod_primesOver k K p

/-- Splitting degree relation `g * f = φ(k / k_p)` for primes over `p` in `ℤ[ζ_k]`. -/
theorem thm_cycprime_card_mul_inertia :
    ((Ideal.span {(p : ℤ)}).primesOver (𝓞 K)).ncard *
        (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = (ordCompl[p] k).totient ∧
      (Ideal.span {(p : ℤ)}).inertiaDegIn (𝓞 K) = orderOf (p : ZMod (ordCompl[p] k)) :=
  ⟨by rw [inertiaDegIn_eq_orderOf_ordCompl k K p]
      exact primesOver_ncard_mul_orderOf_eq_totient k K p,
   inertiaDegIn_eq_orderOf_ordCompl k K p⟩

/-- Exact ramification criterion for `p` in `ℤ[ζ_k]`: `4 ∣ k` when `p = 2`, else `p ∣ k`. -/
theorem thm_cycprime_ramified_iff :
    1 < (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 K) ↔
      if p = 2 then 4 ∣ k else p ∣ k := one_lt_ramificationIdxIn_iff k K p

/-- Beth--Jungnickel--Lenz stabilizer criterion: `σ ∈ Gal(K/ℚ)` fixes `P` above `p` iff
`σ ζₘ = ζₘ ^ (p ^ j)` for some `j : ℕ`, where `m = k / k_p`. -/
theorem thm_BJLThm (P : Ideal (𝓞 K)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {ζₘ : K} (hζₘ : IsPrimitiveRoot ζₘ (ordCompl[p] k)) (σ : Gal(K/ℚ)) :
    σ ∈ MulAction.stabilizer Gal(K/ℚ) P ↔ ∃ j : ℕ, σ ζₘ = ζₘ ^ (p ^ j) :=
  stabilizer_iff_exists_apply_pow_prime_pow k K p P hζₘ σ

/-- Complex conjugation specialization of the Beth--Jungnickel--Lenz criterion. -/
theorem thm_BJLThm_complexConjAut (P : Ideal (𝓞 K)) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})] {ζₘ : K} (hζₘ : IsPrimitiveRoot ζₘ (ordCompl[p] k)) :
    complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P ↔
      ∃ j : ℕ, complexConjAut k K ζₘ = ζₘ ^ (p ^ j) :=
  complexConjAut_mem_stabilizer_iff_exists_apply_pow k K p P hζₘ

/-- `p` is self-conjugate mod `k ≠ 0` iff complex conjugation fixes every maximal ideal over `p`.
-/
theorem primeSelfConjugateMod_iff_forall_stabilizer :
    Nat.PrimeSelfConjugateMod p k ↔
      ∀ P : Ideal (𝓞 K), P.IsMaximal → P.LiesOver (Ideal.span {(p : ℤ)}) →
        complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P :=
  IsCyclotomicExtension.Rat.primeSelfConjugateMod_iff_forall_stabilizer k K p

end CyclotomicPrimes

/-- Self-conjugacy modulo `k / k_p` coincides with self-conjugacy modulo `k` for a prime `p`. -/
theorem primeSelfConjugateMod_ordCompl_iff (p k : ℕ) (hp : p.Prime) :
    Nat.PrimeSelfConjugateMod p (ordCompl[p] k) ↔ Nat.PrimeSelfConjugateMod p k := by
  rw [Nat.primeSelfConjugateMod_iff, Nat.primeSelfConjugateMod_iff]
  rcases eq_or_ne k 0 with rfl | hk
  · rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd (ordCompl[p] 0) hp).mpr
      (Or.inl (Nat.zero_div _))]
  · rw [(Nat.ordCompl_eq_self_iff_zero_or_not_dvd (ordCompl[p] k) hp).mpr
      (Or.inr (Nat.not_dvd_ordCompl hp hk))]

/-- Characterization of `Nat.SelfConjugateMod n k` via `ordCompl[p] k`. -/
theorem selfConjugateMod_iff_ordCompl (n k : ℕ) :
    Nat.SelfConjugateMod n k ↔
      ∀ p : ℕ, p.Prime → p ∣ n → Nat.PrimeSelfConjugateMod p (ordCompl[p] k) := by
  rw [Nat.selfConjugateMod_iff]
  exact forall₂_congr fun p hp ↦
    imp_congr_right fun _ ↦ (primeSelfConjugateMod_ordCompl_iff p k hp).symm

private lemma ringOfIntegers_mul_conj_eq_natCast {k n : ℕ} [NeZero k]
    (y : 𝓞 (cyclotomicIntermediateField k))
    (hy : ((y : cyclotomicIntermediateField k) : ℂ) *
      star ((y : cyclotomicIntermediateField k) : ℂ) = (n : ℂ)) :
    have := isCyclotomicExtension_cyclotomicIntermediateField k
    have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
    y * (complexConjAut k (cyclotomicIntermediateField k) • y) =
      (n : 𝓞 (cyclotomicIntermediateField k)) := by
  have := isCyclotomicExtension_cyclotomicIntermediateField k
  have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
  let F := cyclotomicIntermediateField k
  apply FaithfulSMul.algebraMap_injective (𝓞 F) F; apply Subtype.val_injective
  change F.val.toRingHom ((y * (complexConjAut k F • y) : 𝓞 F) : F) =
    F.val.toRingHom (((n : 𝓞 F) : F))
  rw [RingOfIntegers.coe_eq_algebraMap, map_mul, map_mul, ← RingOfIntegers.coe_eq_algebraMap,
    ← RingOfIntegers.coe_eq_algebraMap, algebraMap_complexConjAut_smul]; simpa using hy

/-- `5` is self-conjugate modulo `13`. -/
theorem example_five_mod_thirteen_selfConj : Nat.PrimeSelfConjugateMod 5 13 :=
  Nat.primeSelfConjugateMod_five_thirteen

/-- In `ℤ[ζ₁₃]`, `5` is unramified and splits into three prime ideals. -/
theorem example_five_mod_thirteen_primesOver (K : Type*) [Field K] [NumberField K]
    [IsCyclotomicExtension {13} ℚ K] :
    ((Ideal.span {(5 : ℤ)}).primesOver (𝓞 K)).ncard = 3 ∧
      (Ideal.span {(5 : ℤ)}).ramificationIdxIn (𝓞 K) = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : ordCompl[5] 13 = 13 :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 13 (by decide)).mpr (Or.inr (by decide))
  have ho : orderOf ((5 : ℕ) : ZMod (ordCompl[5] 13)) = 4 := by
    rw [hc]; refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun q hq hqd ↦ ?_
    have hq2 : q = 2 := ((Nat.Prime.dvd_iff_eq Nat.prime_two hq.ne_one).mp
      (hq.dvd_of_dvd_pow (n := 2) (by norm_num; exact hqd))).symm
    subst hq2; decide
  have hgf := primesOver_ncard_mul_orderOf_eq_totient 13 K 5
  rw [ho, hc, show Nat.totient 13 = 12 by decide, show ((5 : ℕ) : ℤ) = 5 from rfl] at hgf
  have hm := Nat.ordProj_mul_ordCompl_eq_self 13 5; rw [hc] at hm
  refine ⟨by omega, ?_⟩
  rw [show (5 : ℤ) = ((5 : ℕ) : ℤ) from rfl, ramificationIdxIn_eq_totient_ordProj 13 K 5,
    show ordProj[5] 13 = 1 by omega, Nat.totient_one]

private lemma exists_ringOfIntegers_eq_of_mem_adjoin {k : ℕ} [NeZero k] {ζ z : ℂ}
    (hζ : ζ ^ k = 1) (hz : z ∈ Algebra.adjoin ℤ ({ζ} : Set ℂ)) :
    ∃ y : 𝓞 (cyclotomicIntermediateField k), ((y : cyclotomicIntermediateField k) : ℂ) = z := by
  let F := cyclotomicIntermediateField k
  let ζF : F := ⟨ζ, mem_cyclotomicIntermediateField_of_pow_eq_one hζ⟩
  have hζF : IsIntegral ℤ ζF :=
    ⟨Polynomial.X ^ k - 1, Polynomial.monic_X_pow_sub_C _ (NeZero.ne k), by ext; simp [ζF, hζ]⟩
  induction hz using Algebra.adjoin_induction with
  | mem _ hx => rw [Set.mem_singleton_iff] at hx; exact ⟨⟨ζF, hζF⟩, hx.symm⟩
  | algebraMap r => exact ⟨(r : 𝓞 F), by simp⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a + b, by simp [ha, hb]⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx; obtain ⟨b, hb⟩ := hy; exact ⟨a * b, by simp [ha, hb]⟩

/-- In `ℤ[ζ₁₃]`, no element `x` satisfies `x * star x = 5 ^ (2 * t + 1)`. -/
theorem example_five_mod_thirteen (t : ℕ) :
    ¬ ∃ x ∈ Algebra.adjoin ℤ ({zetaRoot 13} : Set ℂ),
      x * star x = ((5 ^ (2 * t + 1) : ℕ) : ℂ) := by
  rintro ⟨x, hx_mem, hx_eq⟩
  have := isCyclotomicExtension_cyclotomicIntermediateField 13
  have := IsCyclotomicExtension.numberField {13} ℚ (cyclotomicIntermediateField 13)
  obtain ⟨y, hy_eq⟩ := exists_ringOfIntegers_eq_of_mem_adjoin
    (zetaRoot_pow_eq_one (k := 13) (by decide)) hx_mem
  exact not_exists_norm_five_pow_odd_cyclotomic_thirteen t (cyclotomicIntermediateField 13)
    ⟨y, ringOfIntegers_mul_conj_eq_natCast y (by rwa [hy_eq])⟩

private lemma multiplicity_span_complexConjAut_smul_eq {k : ℕ} [NeZero k] {K : Type*} [Field K]
    [NumberField K] [IsCyclotomicExtension {k} ℚ K] {P : Ideal (𝓞 K)}
    (hstab : complexConjAut k K ∈ MulAction.stabilizer Gal(K/ℚ) P) (y : 𝓞 K) :
    multiplicity P (Ideal.span ({complexConjAut k K • y} : Set (𝓞 K))) =
      multiplicity P (Ideal.span ({y} : Set (𝓞 K))) := by
  let e := NumberField.RingOfIntegers.mapRingEquiv (complexConjAut k K).toRingEquiv
  let f : Ideal (𝓞 K) ≃* Ideal (𝓞 K) :=
    { toFun := Ideal.map (e : 𝓞 K →+* 𝓞 K), invFun := Ideal.map (e.symm : 𝓞 K →+* 𝓞 K)
      left_inv := fun I ↦ by rw [Ideal.map_map]; convert Ideal.map_id I; ext x; simp
      right_inv := fun I ↦ by rw [Ideal.map_map]; convert Ideal.map_id I; ext x; simp
      map_mul' := Ideal.map_mul _ }
  have hfP : f P = P := MulAction.mem_stabilizer_iff.mp hstab
  have hf_span : f (Ideal.span ({y} : Set (𝓞 K))) =
      Ideal.span ({complexConjAut k K • y} : Set (𝓞 K)) := by
    change Ideal.map _ (Ideal.span ({y} : Set (𝓞 K))) = _
    rw [Ideal.map_span, Set.image_singleton]; rfl
  conv_lhs => rw [← hf_span, ← hfP]; exact multiplicity_map_eq f

private lemma lift_butson_det_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {H : Matrix ι ι ℂ} (hH : H.IsButsonHadamard k) :
    have : NeZero k := hH.neZero_phase
    have := isCyclotomicExtension_cyclotomicIntermediateField k
    have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
    ∃ y : 𝓞 (cyclotomicIntermediateField k),
      y * (complexConjAut k (cyclotomicIntermediateField k) • y) =
        (((Fintype.card ι ^ Fintype.card ι : ℕ) : 𝓞 (cyclotomicIntermediateField k))) := by
  have : NeZero k := hH.neZero_phase
  have := isCyclotomicExtension_cyclotomicIntermediateField k
  have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
  let F := cyclotomicIntermediateField k
  let Hint : Matrix ι ι (𝓞 F) := Matrix.of fun i j ↦
    ⟨⟨H i j, mem_cyclotomicIntermediateField_of_pow_eq_one (hH.pow_eq_one i j)⟩,
      ⟨Polynomial.X ^ k - 1, Polynomial.monic_X_pow_sub_C _ hH.k_pos.ne',
        by ext; simp [hH.pow_eq_one i j]⟩⟩
  have hdet : ((Hint.det : F) : ℂ) = H.det := by
    change (F.val.toRingHom.comp (algebraMap (𝓞 F) F)) Hint.det = H.det
    rw [RingHom.map_det]; congr 1
  refine ⟨Hint.det, ringOfIntegers_mul_conj_eq_natCast Hint.det ?_⟩
  rw [hdet, hH.det_mul_star_det]; push_cast; rfl

/-- If `p` is prime, self-conjugate modulo `k`, `p ∣ n`, and `H ∈ BH(n, k)` of positive order
`n`, then every prime ideal `P` above `p` in `𝓞 (cyclotomicIntermediateField k)` divides `n ^ n`
to an even `P`-adic valuation (and `P ^ 2 ∣ n ^ n`). -/
theorem butson_det_even_valuation_primesOver {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {k n p : ℕ} [Fact p.Prime] (hn : Fintype.card ι = n) (hpn : p ∣ n)
    (hsc : Nat.PrimeSelfConjugateMod p k) {H : Matrix ι ι ℂ} (hH : H.IsButsonHadamard k)
    (P : Ideal (𝓞 (cyclotomicIntermediateField k))) [P.IsMaximal]
    [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Even (multiplicity P (Ideal.span {((n ^ n : ℕ) : 𝓞 (cyclotomicIntermediateField k))})) ∧
      P ^ 2 ∣ Ideal.span {((n ^ n : ℕ) : 𝓞 (cyclotomicIntermediateField k))} := by
  have : NeZero k := hH.neZero_phase
  have := isCyclotomicExtension_cyclotomicIntermediateField k
  have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
  let F := cyclotomicIntermediateField k
  obtain ⟨y, hy⟩ := lift_butson_det_norm hH; rw [hn] at hy
  have hstab :=
    (primeSelfConjugateMod_iff_forall_stabilizer k F p).mp hsc P inferInstance inferInstance
  have hP : Prime P :=
    Ideal.prime_of_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int P) inferInstance
  have hn_pos : n ≠ 0 := hn ▸ Fintype.card_ne_zero
  have hfinN := Ideal.finiteMultiplicity (inferInstance : P.IsMaximal).ne_top
    (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (pow_ne_zero n hn_pos)))
  have hmult : multiplicity P (Ideal.span {((n ^ n : ℕ) : 𝓞 F)}) =
      2 * multiplicity P (Ideal.span ({y} : Set (𝓞 F))) := by
    rw [← hy, ← Ideal.span_singleton_mul_span_singleton,
      multiplicity_mul hP (by rwa [Ideal.span_singleton_mul_span_singleton, hy]),
      multiplicity_span_complexConjAut_smul_eq hstab y, two_mul]
  have hp_mem : (p : 𝓞 F) ∈ P := by
    have h := (Ideal.liesOver_iff P (Ideal.span {(p : ℤ)})).mp inferInstance ▸
      Ideal.subset_span (Set.mem_singleton (p : ℤ))
    simpa using h
  have h1 : 1 ≤ multiplicity P (Ideal.span {((n ^ n : ℕ) : 𝓞 F)}) :=
    hfinN.pow_dvd_iff_le_multiplicity.mp (by
      obtain ⟨c, hc⟩ := hpn.trans (dvd_pow_self n hn_pos)
      simpa [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, hc] using P.mul_mem_right _ hp_mem)
  exact ⟨⟨_, by rw [hmult, two_mul]⟩, hfinN.pow_dvd_iff_le_multiplicity.mpr (by omega)⟩

/-- When `p` is unramified (`¬ p ∣ k`) and self-conjugate modulo `k`, and `H ∈ BH(n, k)`,
`p` divides `n ^ n` to an even power. -/
theorem butson_det_even_factorization_of_not_dvd {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k n p : ℕ} [Fact p.Prime] (hn : Fintype.card ι = n) (hpk : ¬ p ∣ k)
    (hsc : Nat.PrimeSelfConjugateMod p k) {H : Matrix ι ι ℂ} (hH : H.IsButsonHadamard k) :
    Even ((n ^ n).factorization p) := by
  have : NeZero k := hH.neZero_phase
  have := isCyclotomicExtension_cyclotomicIntermediateField k
  have := IsCyclotomicExtension.numberField {k} ℚ (cyclotomicIntermediateField k)
  obtain ⟨y, hy⟩ := lift_butson_det_norm hH; rw [hn] at hy
  exact even_factorization_of_primeSelfConjugateMod_of_not_dvd
    (by cases n <;> simp) hpk hsc ⟨y, hy⟩

/-- Non-degenerate joint-hypothesis witness for `butson_det_even_factorization_of_not_dvd`:
for `n = 9` (`Fin 2 → ZMod 3`), `k = 3`, `p = 2`, `H = sylvesterGenMatrix 3 2` satisfies
`2 ≤ 9`, `¬ 2 ∣ 3`, `Nat.PrimeSelfConjugateMod 2 3`, and `H.IsButsonHadamard 3`. -/
theorem butson_det_even_factorization_of_not_dvd_witness :
    ∃ H : Matrix (Fin 2 → ZMod 3) (Fin 2 → ZMod 3) ℂ,
      2 ≤ Fintype.card (Fin 2 → ZMod 3) ∧ ¬ 2 ∣ 3 ∧ Nat.PrimeSelfConjugateMod 2 3 ∧
        H.IsButsonHadamard 3 := by
  refine ⟨sylvesterGenMatrix 3 2, ?_, by decide, ?_, isButsonHadamard_sylvesterGenMatrix 3 2⟩
  · rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    decide
  · refine (Nat.primeSelfConjugateMod_iff 2 3).mpr ⟨1, ?_⟩
    have hoc : ordCompl[2] 3 = 3 :=
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 3 (by decide)).mpr (Or.inr (by decide))
    rw [hoc]
    decide

/-- Counterexample to the ramified case of the prose claim at `main.tex:181-183`: for `n = 3`,
`k = 21`, `p = 3`, `H = fourierButsonMatrix 3` (viewed in `BH(3, 21)`), `3` is self-conjugate
modulo `21` and divides `3`, yet `(3 ^ 3).factorization 3 = 3` is odd (since `3 ∣ 21` is
ramified). -/
theorem prose_det_even_factorization_counterexample :
    ∃ (n k p : ℕ) (H : Matrix (Fin n) (Fin n) ℂ),
      0 < n ∧ p.Prime ∧ p ∣ n ∧ Nat.PrimeSelfConjugateMod p k ∧
        H.IsButsonHadamard k ∧ ¬ Even ((n ^ n).factorization p) := by
  let H : Matrix (Fin 3) (Fin 3) ℂ :=
    (fourierButsonMatrix 3).submatrix (ZMod.finEquiv 3) (ZMod.finEquiv 3)
  refine ⟨3, 21, 3, H, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · refine (Nat.primeSelfConjugateMod_iff 3 21).mpr ⟨3, ?_⟩
    have hf21 : (21 : ℕ).factorization 3 = 1 := by
      rw [show (21 : ℕ) = 3 * 7 from rfl, Nat.factorization_mul (by decide) (by decide),
        Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hoc : ordCompl[3] 21 = 7 := by rw [hf21]; decide
    rw [hoc]; decide
  · exact ((isButsonHadamard_submatrix_equiv_iff (ZMod.finEquiv 3).toEquiv
      (ZMod.finEquiv 3).toEquiv).mpr (isButsonHadamard_fourierButsonMatrix 3)).dvd_phase
      (by decide) (by decide)
  · rw [show (3 ^ 3 : ℕ) = 3 ^ 3 from rfl, Nat.Prime.factorization_pow (by decide)]
    simp only [Finsupp.single_eq_same]; decide

/-- Counterexample to the literal ideal-divisibility claim `P ^ 2 ∣ n` at `main.tex:181-183`:
for `n = 2`, `k = 6`, `p = 2`, `H = F(C_2) ∈ BH(2, 6)`, and a maximal ideal `P` above `(2)` in
`𝓞 (cyclotomicIntermediateField 6)`, `2` is prime, self-conjugate modulo `6`, and divides `2`,
yet `¬ P ^ 2 ∣ Ideal.span {(2 : 𝓞 (cyclotomicIntermediateField 6))}` (as `2` is unramified). -/
theorem prose_det_primeIdeal_sq_counterexample :
    ∃ (n k p : ℕ) (H : Matrix (Fin n) (Fin n) ℂ)
      (P : Ideal (𝓞 (cyclotomicIntermediateField k))),
      0 < n ∧ p.Prime ∧ p ∣ n ∧ Nat.PrimeSelfConjugateMod p k ∧ H.IsButsonHadamard k ∧
        P.IsMaximal ∧ P.LiesOver (Ideal.span {(p : ℤ)}) ∧
        ¬ P ^ 2 ∣ Ideal.span {((n : ℕ) : 𝓞 (cyclotomicIntermediateField k))} := by
  have : NeZero 6 := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := isCyclotomicExtension_cyclotomicIntermediateField 6
  have := IsCyclotomicExtension.numberField {6} ℚ (cyclotomicIntermediateField 6)
  let F := cyclotomicIntermediateField 6
  have hmax2 : (Ideal.span {((2 : ℕ) : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  have hker : RingHom.ker (algebraMap ℤ (𝓞 F)) ≤ Ideal.span {((2 : ℕ) : ℤ)} := fun x hx ↦ by
    simp only [RingHom.mem_ker, eq_intCast, Int.cast_eq_zero] at hx
    rw [hx]; exact Submodule.zero_mem _
  obtain ⟨P, hP_max, hP_under⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (Ideal.span {((2 : ℕ) : ℤ)}) hker
  have hP_over : P.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := ⟨hP_under.symm⟩
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    (fourierButsonMatrix 2).submatrix (ZMod.finEquiv 2) (ZMod.finEquiv 2)
  refine ⟨2, 6, 2, H, P, by decide, Nat.prime_two, dvd_refl 2, ?_, ?_, hP_max, hP_over, ?_⟩
  · refine (Nat.primeSelfConjugateMod_iff 2 6).mpr ⟨1, ?_⟩
    have hf6 : (6 : ℕ).factorization 2 = 1 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
        Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two,
        Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
    have hoc : ordCompl[2] 6 = 3 := by rw [hf6]; decide
    rw [hoc]; decide
  · exact ((isButsonHadamard_submatrix_equiv_iff (ZMod.finEquiv 2).toEquiv
      (ZMod.finEquiv 2).toEquiv).mpr (isButsonHadamard_fourierButsonMatrix 2)).dvd_phase
      (by decide) (by decide)
  · intro hdvd
    have hmap : Ideal.span {((2 : ℕ) : 𝓞 F)} =
        (Ideal.span {((2 : ℕ) : ℤ)}).map (algebraMap ℤ (𝓞 F)) := by
      rw [Ideal.map_span, Set.image_singleton]; norm_cast
    have hprod := map_span_prime_eq_prod_primesOver 6 F 2
    have htot : (2 ^ (6 : ℕ).factorization 2).totient = 1 := by
      have hf6 : (6 : ℕ).factorization 2 = 1 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.factorization_mul (by decide) (by decide),
          Finsupp.coe_add, Pi.add_apply, Nat.Prime.factorization_self Nat.prime_two,
          Nat.factorization_eq_zero_of_not_dvd (by decide), add_zero]
      rw [hf6]; decide
    rw [htot, pow_one, ← hmap] at hprod
    let s := ((Ideal.span {((2 : ℕ) : ℤ)}).primesOver (𝓞 F)).toFinset
    have hP_mem : P ∈ s := by
      rw [Set.mem_toFinset]
      exact ⟨hP_max.isPrime, hP_over⟩
    have hsplit : ∏ Q ∈ s, Q = P * ∏ Q ∈ s.erase P, Q :=
      (Finset.mul_prod_erase s id hP_mem).symm
    have hP_prime : Prime P :=
      Ideal.prime_of_isPrime (Ideal.IsMaximal.ne_bot_of_isIntegral_int P) hP_max.isPrime
    have hfin2 := Ideal.finiteMultiplicity hP_max.ne_top
      (Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0)))
    have hle2 : 2 ≤ multiplicity P (Ideal.span {((2 : ℕ) : 𝓞 F)}) :=
      hfin2.pow_dvd_iff_le_multiplicity.mp hdvd
    have hnotdvd : ¬ P ∣ ∏ Q ∈ s.erase P, Q := by
      intro hdvd_prod
      have hle_prod : ∏ Q ∈ s.erase P, Q ≤ P := Ideal.dvd_iff_le.mp hdvd_prod
      suffices ∀ t : Finset (Ideal (𝓞 F)),
          (∀ Q ∈ t, Q ∈ s.erase P) → ∏ Q ∈ t, Q ≤ P → False from
        this (s.erase P) (fun _ h ↦ h) hle_prod
      intro t ht hle
      induction t using Finset.induction with
      | empty =>
        simp only [Finset.prod_empty, Ideal.one_eq_top, top_le_iff] at hle
        exact hP_max.ne_top hle
      | @insert Q t hQt ih =>
        rw [Finset.prod_insert hQt] at hle
        rcases hP_max.isPrime.mul_le.mp hle with hQP | htp
        · have hQer : Q ∈ s.erase P := ht Q (Finset.mem_insert_self Q t)
          have hQne : Q ≠ P := Finset.ne_of_mem_erase hQer
          have hQmem : Q ∈ s := Finset.erase_subset P s hQer
          rw [Set.mem_toFinset] at hQmem
          have : Q.IsPrime := hQmem.1
          have : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}) := hQmem.2
          have hQmax : Q.IsMaximal :=
            Ideal.IsMaximal.of_liesOver_isMaximal Q (Ideal.span {((2 : ℕ) : ℤ)})
          exact hQne (hQmax.eq_of_le hP_max.ne_top hQP)
        · exact ih (fun R hR ↦ ht R (Finset.mem_insert_of_mem hR)) htp
    have hmult1 : multiplicity P (P * ∏ Q ∈ s.erase P, Q) = 1 := by
      have hfin_mul : FiniteMultiplicity P (P * ∏ Q ∈ s.erase P, Q) := by
        rwa [← hsplit, ← hprod]
      have hfinP := Ideal.finiteMultiplicity hP_max.ne_top
        (Ideal.IsMaximal.ne_bot_of_isIntegral_int P)
      rw [multiplicity_mul hP_prime hfin_mul, multiplicity_self hfinP,
        multiplicity_eq_zero_of_not_dvd hnotdvd, add_zero]
    rw [hprod, hsplit, hmult1] at hle2
    omega

/-- Odd-dimensional matrix implication of `main.tex:179`: for odd `n`, no `n × n` matrix `M`
with entries in `ℤ[ζ₁₃]` satisfies `M * Mᴴ = 5 • 1`. -/
theorem example_five_mod_thirteen_matrix_odd {n : ℕ} (hn : Odd n)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, M i j ∈ Algebra.adjoin ℤ ({zetaRoot 13} : Set ℂ)) :
    M * Mᴴ ≠ (5 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  intro hMM
  obtain ⟨t, rfl⟩ := hn
  have hdet : M.det * star M.det = ((5 ^ (2 * t + 1) : ℕ) : ℂ) := by
    calc M.det * star M.det = M.det * Mᴴ.det := by rw [Matrix.det_conjTranspose]
      _ = (M * Mᴴ).det := (Matrix.det_mul M Mᴴ).symm
      _ = ((5 : ℂ) • (1 : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) ℂ)).det := by rw [hMM]
      _ = ((5 ^ (2 * t + 1) : ℕ) : ℂ) := by
        rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]; norm_cast
  have hmem : M.det ∈ Algebra.adjoin ℤ ({zetaRoot 13} : Set ℂ) := by
    rw [Matrix.det_apply]
    refine Subalgebra.sum_mem _ fun σ _ ↦ Subalgebra.smul_mem _ ?_ _
    exact Subalgebra.prod_mem _ fun i _ ↦ hM (σ i) i
  exact example_five_mod_thirteen t ⟨M.det, hmem, hdet⟩

/-- Even-dimensional counterexample to the unguarded prose claim at `main.tex:179`: for `n = 2`,
`M = !![(1 : ℂ), 2; -2, 1]` has entries in `ℤ ⊂ ℤ[ζ₁₃]` and satisfies `M * Mᴴ = 5 • 1`. -/
theorem example_five_mod_thirteen_matrix_even_counterexample :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      0 < n ∧ (∀ i j, M i j ∈ Algebra.adjoin ℤ ({zetaRoot 13} : Set ℂ)) ∧
        M * Mᴴ = (5 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 2; -2, 1]
  refine ⟨2, M, by decide, fun i j ↦ ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [M]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        Complex.ext_iff] <;> norm_num

end AlgebraicNumberTheory

end Papers.arxiv_2412_16579
