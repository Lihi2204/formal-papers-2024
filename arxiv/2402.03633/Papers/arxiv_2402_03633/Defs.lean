module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Dao, Aayush Jain, "Lossy Cryptography
   from Code-Based Assumptions", arXiv:2402.03633v1, https://arxiv.org/abs/2402.03633v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Data.BitString.ZModTwo
public import CslibFrontier.Probability.PMF.Event
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.InformationTheory.Hamming
public import PaperLib.InformationTheory.Coding.BoundedDistanceDecoder
public import PaperLib.InformationTheory.Coding.SparseDualDistance

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Dense-Sparse LPN, CRHF, ABO-LTDF, and Cryptanalysis

Formalizes the shared definitions from Sections 1–7 of Quang Dao and Aayush Jain,
*Lossy Cryptography from Code-Based Assumptions* (`arXiv:2402.03633`), built on canonical
`Mathlib`, `TauCeti`, `Cslib`, `CslibFrontier`, and `PaperLib` carriers:

- Bit-vector encodings (`vecBitsEquiv`, `matBitsEquiv`, `lpnBitsEquiv`, `dualLpnBitsEquiv`,
  `matPairBitsEquiv`, `pairVecBitsEquiv`) via `Cslib.BitString.bitEquiv` and non-uniform circuit
  computational indistinguishability (`CircuitIndistinguishable`) via
  `Cslib.Crypto.Game.Indistinguishable`, `Cslib.PolynomiallyBounded`, and
  `Cslib.Circuits.complexity`.
- Finite-field and binary Bernoulli distributions (`fieldBernoulliWeight`, `fieldBernoulliPMF`,
  `bernoulliZMod2PMF`, `vecBernoulliPMF`, `matBernoulliPMF`) and bias (`vectorBias`,
  `distributionBias`, Def. 3.1 `def:bias`).
- Hamming balls (`hammingBallLe`, `hammingSphereZero`, `regularHammingBall`), binary decomposition,
  exact and zero-padded sparsification and LPN gadget matrices (`binDecomp`, `binDecompInv`,
  `indicatorVec`, `sparsify`, `gadgetBlock`, `gadgetMatrix`, `sparsifyInto`, `gadgetMatrixInto`,
  Def. 3.6 `def:gadget-matrix`).
- Dual distance (`dualDistance`, Def. 3.7 `def:dual-distance`) and base-$q$/base-$2$ entropy
  (`qaryEntropyBaseQ`, `binEntropyBase2`) via `Real.qaryEntropyBase`.
- Decisional LPN, Dual LPN, Sparse LPN, Good Sparse Matrix Distributions, Dense-Sparse LPN,
  Dense-Sparse Dual LPN, Dense-Sparse Indistinguishability, and compression thresholds
  (`Defs 4.1–4.5`, `Assump 1.1`, `Assump 2.1`, `Rem 4.6`, `Lemma 4.8`).
- Collision-resistant hash function families (`CRHFFamily`, `IsCRHF`, Def. 5.1 `def:CRHF`),
  all-injective-but-one lossy trapdoor functions (`ABOLTDFFamily`, `IsABOLTDF`, `IsLTDF`,
  Def. 6.1 `def:ltdf`), and security against linear tests (`lpnTargetDist`, `IsLinearTestSecure`,
  Def. 7.1 `def:linear-test-framework`).
-/

public section

open PaperLib MeasureTheory Cslib.Probability
open scoped ENNReal NNReal BigOperators Matrix

namespace Papers.arxiv_2402_03633

/-! ### Bit-Vector Encodings and Non-Uniform Circuit Indistinguishability -/

/-- Coordinatewise bit-vector equivalence `(Fin m → ZMod 2) ≃ (Fin m → Bool)` induced by
`Cslib.BitString.bitEquiv`. -/
def vecBitsEquiv (m : ℕ) : (Fin m → ZMod 2) ≃ (Fin m → Bool) where
  toFun v i := Cslib.BitString.bitEquiv (v i)
  invFun f i := Cslib.BitString.bitEquiv.symm (f i)
  left_inv v := funext fun i ↦ Cslib.BitString.bitEquiv.symm_apply_apply (v i)
  right_inv f := funext fun i ↦ Cslib.BitString.bitEquiv.apply_symm_apply (f i)

@[simp] theorem vecBitsEquiv_apply {m : ℕ} (v : Fin m → ZMod 2) (i : Fin m) :
    vecBitsEquiv m v i = Cslib.BitString.bitEquiv (v i) := by rfl

@[simp] theorem vecBitsEquiv_symm_apply {m : ℕ} (f : Fin m → Bool) (i : Fin m) :
    (vecBitsEquiv m).symm f i = Cslib.BitString.bitEquiv.symm (f i) := by rfl

/-- Bit-vector equivalence encoding an `r × c` binary matrix as `Fin (r * c) → Bool`. -/
def matBitsEquiv (r c : ℕ) : Matrix (Fin r) (Fin c) (ZMod 2) ≃ (Fin (r * c) → Bool) where
  toFun A idx :=
    let p := finProdFinEquiv.symm idx
    Cslib.BitString.bitEquiv (A p.1 p.2)
  invFun f := Matrix.of fun i j ↦ Cslib.BitString.bitEquiv.symm (f (finProdFinEquiv (i, j)))
  left_inv A := by
    ext i j
    simp [Matrix.of_apply]
  right_inv f := by
    ext idx
    simp only [Matrix.of_apply, Prod.mk.eta, RingEquiv.apply_symm_apply]
    exact congrArg f (finProdFinEquiv.apply_symm_apply idx)

@[simp] theorem matBitsEquiv_apply {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod 2))
    (idx : Fin (r * c)) :
    matBitsEquiv r c A idx =
      Cslib.BitString.bitEquiv (A (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2) := by
        rfl

/-- Entrywise evaluation of `matBitsEquiv` at `finProdFinEquiv (i, j)`. -/
theorem matBitsEquiv_apply_prod {r c : ℕ} (A : Matrix (Fin r) (Fin c) (ZMod 2))
    (i : Fin r) (j : Fin c) :
    matBitsEquiv r c A (finProdFinEquiv (i, j)) = Cslib.BitString.bitEquiv (A i j) := by
  simp

@[simp] theorem matBitsEquiv_symm_apply {r c : ℕ} (f : Fin (r * c) → Bool)
    (i : Fin r) (j : Fin c) :
    (matBitsEquiv r c).symm f i j = Cslib.BitString.bitEquiv.symm (f (finProdFinEquiv (i, j))) := by
  rfl

/-- Concatenates two fixed-length bit vectors into `Fin (m₁ + m₂) → Bool` via `finSumFinEquiv`. -/
def appendBitsEquiv (m₁ m₂ : ℕ) :
    ((Fin m₁ → Bool) × (Fin m₂ → Bool)) ≃ (Fin (m₁ + m₂) → Bool) where
  toFun p idx := Sum.elim p.1 p.2 (finSumFinEquiv.symm idx)
  invFun f :=
    (fun i ↦ f (finSumFinEquiv (Sum.inl i)), fun j ↦ f (finSumFinEquiv (Sum.inr j)))
  left_inv p := by
    rcases p with ⟨u, v⟩
    ext <;> simp
  right_inv f := by
    ext idx
    rcases h : finSumFinEquiv.symm idx with i | j
    · have hidx : idx = finSumFinEquiv (Sum.inl i) := ((Equiv.eq_symm_apply _).mp h.symm).symm
      subst hidx
      simp
    · have hidx : idx = finSumFinEquiv (Sum.inr j) := ((Equiv.eq_symm_apply _).mp h.symm).symm
      subst hidx
      simp

@[simp] theorem appendBitsEquiv_apply (m₁ m₂ : ℕ)
    (p : (Fin m₁ → Bool) × (Fin m₂ → Bool)) (idx : Fin (m₁ + m₂)) :
    appendBitsEquiv m₁ m₂ p idx = Sum.elim p.1 p.2 (finSumFinEquiv.symm idx) := by rfl

@[simp] theorem appendBitsEquiv_symm_apply (m₁ m₂ : ℕ) (f : Fin (m₁ + m₂) → Bool) :
    (appendBitsEquiv m₁ m₂).symm f =
      (fun i ↦ f (finSumFinEquiv (Sum.inl i)), fun j ↦ f (finSumFinEquiv (Sum.inr j))) := by rfl

/-- Bit-vector equivalence encoding an LPN sample `(A, b) ∈ 𝔽₂^{r × c} × 𝔽₂^c`. -/
def lpnBitsEquiv (r c : ℕ) :
    (Matrix (Fin r) (Fin c) (ZMod 2) × (Fin c → ZMod 2)) ≃ (Fin (r * c + c) → Bool) :=
  (Equiv.prodCongr (matBitsEquiv r c) (vecBitsEquiv c)).trans (appendBitsEquiv (r * c) c)

@[simp] theorem lpnBitsEquiv_apply (r c : ℕ)
    (p : Matrix (Fin r) (Fin c) (ZMod 2) × (Fin c → ZMod 2)) (idx : Fin (r * c + c)) :
    lpnBitsEquiv r c p idx =
      Sum.elim (matBitsEquiv r c p.1) (vecBitsEquiv c p.2) (finSumFinEquiv.symm idx) := by rfl

@[simp] theorem lpnBitsEquiv_symm_apply (r c : ℕ) (f : Fin (r * c + c) → Bool) :
    (lpnBitsEquiv r c).symm f =
      ((matBitsEquiv r c).symm (fun i ↦ f (finSumFinEquiv (Sum.inl i))),
        (vecBitsEquiv c).symm (fun j ↦ f (finSumFinEquiv (Sum.inr j)))) := by rfl

/-- Bit-vector equivalence encoding a Dual-LPN sample `(H, y) ∈ 𝔽₂^{n × m} × 𝔽₂^n`. -/
def dualLpnBitsEquiv (n m : ℕ) :
    (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2)) ≃ (Fin (n * m + n) → Bool) :=
  (Equiv.prodCongr (matBitsEquiv n m) (vecBitsEquiv n)).trans (appendBitsEquiv (n * m) n)

@[simp] theorem dualLpnBitsEquiv_apply (n m : ℕ)
    (p : Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2)) (idx : Fin (n * m + n)) :
    dualLpnBitsEquiv n m p idx =
      Sum.elim (matBitsEquiv n m p.1) (vecBitsEquiv n p.2) (finSumFinEquiv.symm idx) := by rfl

@[simp] theorem dualLpnBitsEquiv_symm_apply (n m : ℕ) (f : Fin (n * m + n) → Bool) :
    (dualLpnBitsEquiv n m).symm f =
      ((matBitsEquiv n m).symm (fun i ↦ f (finSumFinEquiv (Sum.inl i))),
        (vecBitsEquiv n).symm (fun j ↦ f (finSumFinEquiv (Sum.inr j)))) := by rfl

/-- Bit-vector equivalence encoding a pair of binary matrices
`(A, B) ∈ 𝔽₂^{r₁ × c₁} × 𝔽₂^{r₂ × c₂}`. -/
def matPairBitsEquiv (r₁ c₁ r₂ c₂ : ℕ) :
    (Matrix (Fin r₁) (Fin c₁) (ZMod 2) × Matrix (Fin r₂) (Fin c₂) (ZMod 2)) ≃
      (Fin (r₁ * c₁ + r₂ * c₂) → Bool) :=
  (Equiv.prodCongr (matBitsEquiv r₁ c₁) (matBitsEquiv r₂ c₂)).trans
    (appendBitsEquiv (r₁ * c₁) (r₂ * c₂))

@[simp] theorem matPairBitsEquiv_apply (r₁ c₁ r₂ c₂ : ℕ)
    (p : Matrix (Fin r₁) (Fin c₁) (ZMod 2) × Matrix (Fin r₂) (Fin c₂) (ZMod 2))
    (idx : Fin (r₁ * c₁ + r₂ * c₂)) :
    matPairBitsEquiv r₁ c₁ r₂ c₂ p idx =
      Sum.elim (matBitsEquiv r₁ c₁ p.1) (matBitsEquiv r₂ c₂ p.2) (finSumFinEquiv.symm idx) := by
  rfl

@[simp] theorem matPairBitsEquiv_symm_apply (r₁ c₁ r₂ c₂ : ℕ)
    (f : Fin (r₁ * c₁ + r₂ * c₂) → Bool) :
    (matPairBitsEquiv r₁ c₁ r₂ c₂).symm f =
      ((matBitsEquiv r₁ c₁).symm (fun i ↦ f (finSumFinEquiv (Sum.inl i))),
        (matBitsEquiv r₂ c₂).symm (fun j ↦ f (finSumFinEquiv (Sum.inr j)))) := by rfl

/-- Bit-vector equivalence encoding a pair of binary vectors `(x, y) ∈ 𝔽₂^{m₁} × 𝔽₂^{m₂}`. -/
def pairVecBitsEquiv (m₁ m₂ : ℕ) :
    ((Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) ≃ (Fin (m₁ + m₂) → Bool) :=
  (Equiv.prodCongr (vecBitsEquiv m₁) (vecBitsEquiv m₂)).trans (appendBitsEquiv m₁ m₂)

@[simp] theorem pairVecBitsEquiv_apply (m₁ m₂ : ℕ)
    (p : (Fin m₁ → ZMod 2) × (Fin m₂ → ZMod 2)) (idx : Fin (m₁ + m₂)) :
    pairVecBitsEquiv m₁ m₂ p idx =
      Sum.elim (vecBitsEquiv m₁ p.1) (vecBitsEquiv m₂ p.2) (finSumFinEquiv.symm idx) := by rfl

@[simp] theorem pairVecBitsEquiv_symm_apply (m₁ m₂ : ℕ) (f : Fin (m₁ + m₂) → Bool) :
    (pairVecBitsEquiv m₁ m₂).symm f =
      ((vecBitsEquiv m₁).symm (fun i ↦ f (finSumFinEquiv (Sum.inl i))),
        (vecBitsEquiv m₂).symm (fun j ↦ f (finSumFinEquiv (Sum.inr j)))) := by rfl

/-- Non-uniform computational indistinguishability (`3-preliminaries.tex:5`) between two bit-vector
ensembles `X, Y : (sec : ℕ) → PMF (Fin (len sec) → Bool)` against all families of De Morgan Boolean
circuits of polynomially bounded gate complexity. -/
@[expose] def CircuitIndistinguishable (len : ℕ → ℕ)
    (X Y : (sec : ℕ) → PMF (Fin (len sec) → Bool)) : Prop :=
  Cslib.Crypto.Game.Indistinguishable
    (fun (D : (sec : ℕ) → (Fin (len sec) → Bool) → Bool) sec ↦ (X sec).map (D sec))
    (fun D sec ↦ (Y sec).map (D sec))
    (fun D ↦ Cslib.PolynomiallyBounded (fun sec ↦
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (Cslib.Circuits.single (D sec))))

/-! ### Section 3: Bernoulli Distributions and Bias -/

/-- Real probability mass weight for the finite-field Bernoulli distribution
$\mathrm{Ber}(\mathbb{F}_q, \varepsilon)$ (`3-preliminaries.tex:10`): assigns $1 - \varepsilon$ to
$0$ and $\varepsilon / (q - 1)$ to every nonzero element of $F$. -/
noncomputable def fieldBernoulliWeight (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) (x : F) : ℝ :=
  if x = 0 then 1 - ε else ε / ((Fintype.card F : ℝ) - 1)

@[simp] theorem fieldBernoulliWeight_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) : fieldBernoulliWeight F ε 0 = 1 - ε := by
  simp [fieldBernoulliWeight]

@[simp] theorem fieldBernoulliWeight_of_ne_zero (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) {x : F} (hx : x ≠ 0) :
    fieldBernoulliWeight F ε x = ε / ((Fintype.card F : ℝ) - 1) := by
  simp [fieldBernoulliWeight, hx]

/-- Non-negativity of `fieldBernoulliWeight F ε x` for `0 ≤ ε ≤ 1`. -/
theorem fieldBernoulliWeight_nonneg {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : F) : 0 ≤ fieldBernoulliWeight F ε x := by
  have hcard : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  by_cases hx : x = 0
  · subst hx; simp [hε1]
  · simp only [fieldBernoulliWeight_of_ne_zero F ε hx]
    exact div_nonneg hε0 (by linarith)

/-- The `ENNReal.ofReal` weights of `fieldBernoulliWeight F ε` sum to `1` over any finite field `F`
for `0 ≤ ε ≤ 1`. -/
theorem sum_fieldBernoulliWeight_ennreal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∑ x : F, ENNReal.ofReal (fieldBernoulliWeight F ε x) = 1 := by
  have hcard_gt : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hsub_ne : ((Fintype.card F : ℝ) - 1) ≠ 0 := by linarith
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ fieldBernoulliWeight_nonneg hε0 hε1 x)]
  have hsum : ∑ x : F, fieldBernoulliWeight F ε x = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), fieldBernoulliWeight_zero]
    have hrest :
        ∑ x ∈ Finset.univ.erase (0 : F), fieldBernoulliWeight F ε x =
          ∑ _x ∈ Finset.univ.erase (0 : F), (ε / ((Fintype.card F : ℝ) - 1)) :=
      Finset.sum_congr rfl fun x hx ↦
        fieldBernoulliWeight_of_ne_zero F ε (Finset.ne_of_mem_erase hx)
    rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      nsmul_eq_mul]
    have hnat : ((Fintype.card F - 1 : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
      rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    rw [hnat, mul_div_cancel₀ _ hsub_ne]
    ring
  rw [hsum, ENNReal.ofReal_one]

/-- The Bernoulli distribution $\mathrm{Ber}(\mathbb{F}_q, \varepsilon)$ over a finite field $F$
(`3-preliminaries.tex:10`): outputs $0$ with probability $1 - \varepsilon$ and a uniformly random
nonzero element of $F$ with probability $\varepsilon$. -/
noncomputable def fieldBernoulliPMF (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF F :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (fieldBernoulliWeight F ε x))
    (sum_fieldBernoulliWeight_ennreal F hε0 hε1)

@[simp] theorem fieldBernoulliPMF_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : F) :
    fieldBernoulliPMF F ε hε0 hε1 x = ENNReal.ofReal (fieldBernoulliWeight F ε x) := by rfl

/-- Real probability mass of `fieldBernoulliPMF F ε hε0 hε1` at `x`. -/
theorem fieldBernoulliPMF_toReal (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (x : F) :
    (fieldBernoulliPMF F ε hε0 hε1 x).toReal = fieldBernoulliWeight F ε x :=
  ENNReal.toReal_ofReal (fieldBernoulliWeight_nonneg hε0 hε1 x)

/-- Binary Bernoulli distribution $\mathrm{Ber}(\varepsilon)$ over $\mathbb{F}_2 = \mathrm{ZMod}\,2$
(`3-preliminaries.tex:10`). -/
noncomputable def bernoulliZMod2PMF (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (ZMod 2) :=
  fieldBernoulliPMF (ZMod 2) ε hε0 hε1

@[simp] theorem bernoulliZMod2PMF_zero (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bernoulliZMod2PMF ε hε0 hε1 0).toReal = 1 - ε := by
  rw [bernoulliZMod2PMF, fieldBernoulliPMF_toReal, fieldBernoulliWeight_zero]

@[simp] theorem bernoulliZMod2PMF_one (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    (bernoulliZMod2PMF ε hε0 hε1 1).toReal = ε := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  rw [bernoulliZMod2PMF, fieldBernoulliPMF_toReal, fieldBernoulliWeight_of_ne_zero _ _ h1]
  have hc : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
  rw [hc]
  ring

/-- Product normalization identity showing `∏ i : ι, fieldBernoulliPMF F ε hε0 hε1 (e i)` sums to
`1` over `e : ι → F`. -/
theorem sum_prod_fieldBernoulliPMF (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    ∑ e : ι → F, ∏ i : ι, fieldBernoulliPMF F ε hε0 hε1 (e i) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) (x : F) ↦ fieldBernoulliPMF F ε hε0 hε1 x)]
  simp [fieldBernoulliPMF, sum_fieldBernoulliWeight_ennreal F hε0 hε1]

/-- Product Bernoulli distribution $\mathrm{Ber}(\mathbb{F}_q, \varepsilon)^{\iota}$ on functions
$\iota \to F$. -/
noncomputable def vecBernoulliPMF (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF (ι → F) :=
  PMF.ofFintype (fun e ↦ ∏ i : ι, fieldBernoulliPMF F ε hε0 hε1 (e i))
    (sum_prod_fieldBernoulliPMF F ι ε hε0 hε1)

@[simp] theorem vecBernoulliPMF_apply (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ι : Type*) [Fintype ι] [DecidableEq ι] (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (e : ι → F) :
    vecBernoulliPMF F ι ε hε0 hε1 e = ∏ i : ι, fieldBernoulliPMF F ε hε0 hε1 (e i) := by rfl

/-- Matrix Bernoulli distribution $\mathrm{Ber}(\mathbb{F}_q, \varepsilon)^{\ell \times m}$. -/
noncomputable def matBernoulliPMF (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ℓ m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (Matrix (Fin ℓ) (Fin m) F) :=
  (vecBernoulliPMF F (Fin ℓ × Fin m) ε hε0 hε1).map fun f ↦ Matrix.of fun i j ↦ f (i, j)

/-- Pushforward characterization of `matBernoulliPMF`. -/
theorem matBernoulliPMF_eq (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (ℓ m : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    matBernoulliPMF F ℓ m ε hε0 hε1 =
      (vecBernoulliPMF F (Fin ℓ × Fin m) ε hε0 hε1).map fun f ↦ Matrix.of fun i j ↦ f (i, j) := by
  rfl

/-- Zero-hit bias of a distribution $\mathcal{D}$ over $F^m$ with respect to a linear test vector
$u \in F^m$ (Definition `def:bias`, `3-preliminaries.tex:12-18`):
$\mathrm{bias}_u(\mathcal{D}) = |\Pr_{x \sim \mathcal{D}}[\langle u, x \rangle = 0] - 1 / |F||$. -/
noncomputable def vectorBias {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (u : Fin m → F) (D : PMF (Fin m → F)) : ℝ :=
  |((D.map fun x ↦ decide (dotProduct u x = 0)) true).toReal - (Fintype.card F : ℝ)⁻¹|

/-- Explicit absolute-difference formula for `vectorBias`. -/
theorem vectorBias_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (u : Fin m → F) (D : PMF (Fin m → F)) :
    vectorBias u D =
      |((D.map fun x ↦ decide (dotProduct u x = 0)) true).toReal - (Fintype.card F : ℝ)⁻¹| := by
  rfl

/-- Overall bias of a distribution $\mathcal{D}$ over $F^m$ (Definition `def:bias`,
`3-preliminaries.tex:17`): $\mathrm{bias}(\mathcal{D}) =
  \sup_{u \neq 0} \mathrm{bias}_u(\mathcal{D})$. -/
noncomputable def distributionBias {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}
    (D : PMF (Fin m → F)) : ℝ :=
  sSup {r : ℝ | ∃ u : Fin m → F, u ≠ 0 ∧ r = vectorBias u D}

/-- Normalized Fourier bias decay factor $\left(1 - \frac{q}{q - 1} \varepsilon\right)^d$ from
Lemma `lem:bias-bernoulli` (`3-preliminaries.tex:20-22`). -/
noncomputable def bernoulliBiasFactor (q : ℕ) (ε : ℝ) (d : ℕ) : ℝ :=
  (1 - (q : ℝ) / ((q : ℝ) - 1) * ε) ^ d

/-- Explicit power formula for `bernoulliBiasFactor`. -/
theorem bernoulliBiasFactor_eq (q : ℕ) (ε : ℝ) (d : ℕ) :
    bernoulliBiasFactor q ε d = (1 - (q : ℝ) / ((q : ℝ) - 1) * ε) ^ d := by rfl

/-! ### Section 3: Hamming Balls, Sparsification, and the LPN Gadget Matrix -/

/-- Closed binary Hamming ball $\mathcal{B}_{\le}(n, w) = \{x \in \mathbb{F}_2^n \mid
\mathrm{wt}(x) \le w\}$ (`3-preliminaries.tex:46`), via `TauCeti.hammingBall`. -/
noncomputable def hammingBallLe (n w : ℕ) : Finset (Fin n → ZMod 2) :=
  TauCeti.hammingBall (0 : Fin n → ZMod 2) w

@[simp] theorem mem_hammingBallLe {n w : ℕ} {x : Fin n → ZMod 2} :
    x ∈ hammingBallLe n w ↔ hammingNorm x ≤ w := by
  simp [hammingBallLe, TauCeti.mem_hammingBall, hammingDist_zero_left]

/-- Binary Hamming sphere $\mathcal{B}(n, w) = \{x \in \mathbb{F}_2^n \mid \mathrm{wt}(x) = w\}$
(`3-preliminaries.tex:47`), via `TauCeti.hammingSphere`. -/
noncomputable def hammingSphereZero (n w : ℕ) : Finset (Fin n → ZMod 2) :=
  TauCeti.hammingSphere (0 : Fin n → ZMod 2) w

/-- Cardinality of `hammingBallLe n w` in terms of `TauCeti.hammingBallVolume`. -/
theorem card_hammingBallLe_eq_volume (n w : ℕ) :
    (hammingBallLe n w).card = TauCeti.hammingBallVolume 2 n w := by
  rw [hammingBallLe, TauCeti.card_hammingBall, ZMod.card, Fintype.card_fin]

@[simp] theorem mem_hammingSphereZero {n w : ℕ} {x : Fin n → ZMod 2} :
    x ∈ hammingSphereZero n w ↔ hammingNorm x = w := by
  simp [hammingSphereZero, TauCeti.mem_hammingSphere, hammingDist_zero_left]

/-- Cardinality of `hammingSphereZero n w` in terms of `TauCeti.hammingSphereVolume`. -/
theorem card_hammingSphereZero_eq_volume (n w : ℕ) :
    (hammingSphereZero n w).card = TauCeti.hammingSphereVolume 2 n w := by
  rw [hammingSphereZero, TauCeti.card_hammingSphere, ZMod.card, Fintype.card_fin]

/-- Regular $w$-sparse binary vectors $\mathcal{B}_{\mathrm{reg}}(w \cdot b, w)$
(`3-preliminaries.tex:48`): vectors in $\mathbb{F}_2^{w \cdot b}$ partitioned into $w$ blocks of
length $b$, each of Hamming weight $1$. -/
def regularHammingBall (w b : ℕ) : Finset (Fin (w * b) → ZMod 2) :=
  Finset.univ.filter fun x ↦
    ∀ i : Fin w, hammingNorm (fun j : Fin b ↦ x (finProdFinEquiv (i, j))) = 1

@[simp] theorem mem_regularHammingBall {w b : ℕ} {x : Fin (w * b) → ZMod 2} :
    x ∈ regularHammingBall w b ↔
      ∀ i : Fin w, hammingNorm (fun j : Fin b ↦ x (finProdFinEquiv (i, j))) = 1 := by
  simp [regularHammingBall]

/-- Binary decomposition $\mathrm{bin}_s : \mathrm{Fin}(2^s) \to \mathbb{F}_2^s$
(`3-preliminaries.tex:67`). -/
def binDecomp (s : ℕ) (k : Fin (2 ^ s)) : Fin s → ZMod 2 :=
  fun i ↦ if k.1.testBit i.1 then 1 else 0

@[simp] theorem binDecomp_apply (s : ℕ) (k : Fin (2 ^ s)) (i : Fin s) :
    binDecomp s k i = if k.1.testBit i.1 then 1 else 0 := by rfl

private lemma sum_two_pow_lt (s : ℕ) : ∑ i ∈ Finset.range s, 2 ^ i < 2 ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

private lemma binDecompInv_val_lt (s : ℕ) (v : Fin s → ZMod 2) :
    (∑ i : Fin s, if v i = 1 then 2 ^ i.1 else 0) < 2 ^ s := by
  calc
    (∑ i : Fin s, if v i = 1 then 2 ^ i.1 else 0)
        ≤ ∑ i : Fin s, 2 ^ i.1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · exact le_rfl
          · exact Nat.zero_le _
    _ = ∑ i ∈ Finset.range s, 2 ^ i := Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i) s
    _ < 2 ^ s := sum_two_pow_lt s

/-- Inverse binary decomposition $\mathrm{bin}_s^{-1} : \mathbb{F}_2^s \to \mathrm{Fin}(2^s)$
(`3-preliminaries.tex:67`). -/
def binDecompInv (s : ℕ) (v : Fin s → ZMod 2) : Fin (2 ^ s) :=
  ⟨∑ i : Fin s, if v i = 1 then 2 ^ i.1 else 0, binDecompInv_val_lt s v⟩

@[simp] theorem binDecompInv_val (s : ℕ) (v : Fin s → ZMod 2) :
    (binDecompInv s v).1 = ∑ i : Fin s, if v i = 1 then 2 ^ i.1 else 0 := by rfl

/-- Indicator vector $\mathrm{ind}(v) \in \mathbb{F}_2^{2^s}$ (`3-preliminaries.tex:67`): all zeros
except $1$ at coordinate $\mathrm{bin}_s^{-1}(v)$. -/
def indicatorVec (s : ℕ) (v : Fin s → ZMod 2) : Fin (2 ^ s) → ZMod 2 :=
  fun j ↦ if j = binDecompInv s v then 1 else 0

@[simp] theorem indicatorVec_apply (s : ℕ) (v : Fin s → ZMod 2) (j : Fin (2 ^ s)) :
    indicatorVec s v j = if j = binDecompInv s v then 1 else 0 := by rfl

/-- Exact $(w \cdot 2^s, w)$-block sparsification $\mathrm{spfy}_{w \cdot 2^s, w} :
\mathbb{F}_2^{w s} \to \mathbb{F}_2^{w \cdot 2^s}$ (Definition `def:gadget-matrix`,
`3-preliminaries.tex:69-74`). -/
def sparsify (w s : ℕ) (x : Fin (w * s) → ZMod 2) : Fin (w * 2 ^ s) → ZMod 2 :=
  fun idx ↦
    let p := finProdFinEquiv.symm idx
    indicatorVec s (fun r : Fin s ↦ x (finProdFinEquiv (p.1, r))) p.2

@[simp] theorem sparsify_apply_prod (w s : ℕ) (x : Fin (w * s) → ZMod 2)
    (i : Fin w) (j : Fin (2 ^ s)) :
    sparsify w s x (finProdFinEquiv (i, j)) =
      indicatorVec s (fun r : Fin s ↦ x (finProdFinEquiv (i, r))) j := by
  simp only [sparsify, Equiv.symm_apply_apply]

/-- Single-block gadget matrix $\mathbf{g}_s \in \mathbb{F}_2^{s \times 2^s}$ whose $j$-th column
is $\mathrm{bin}_s(j)$ (Definition `def:gadget-matrix`, `3-preliminaries.tex:72`). -/
def gadgetBlock (s : ℕ) : Matrix (Fin s) (Fin (2 ^ s)) (ZMod 2) :=
  Matrix.of fun r j ↦ binDecomp s j r

@[simp] theorem gadgetBlock_apply (s : ℕ) (r : Fin s) (j : Fin (2 ^ s)) :
    gadgetBlock s r j = binDecomp s j r := by rfl

/-- Exact $(w \cdot 2^s, w)$-gadget matrix $\mathbf{G}_{w \cdot 2^s, w} \in
\mathbb{F}_2^{(w s) \times (w \cdot 2^s)}$ (Definition `def:gadget-matrix`,
`3-preliminaries.tex:72`). -/
def gadgetMatrix (w s : ℕ) : Matrix (Fin (w * s)) (Fin (w * 2 ^ s)) (ZMod 2) :=
  Matrix.of fun row col ↦
    let pr := finProdFinEquiv.symm row
    let pc := finProdFinEquiv.symm col
    if pr.1 = pc.1 then gadgetBlock s pr.2 pc.2 else 0

@[simp] theorem gadgetMatrix_apply_prod (w s : ℕ) (i₁ i₂ : Fin w) (r : Fin s) (j : Fin (2 ^ s)) :
    gadgetMatrix w s (finProdFinEquiv (i₁, r)) (finProdFinEquiv (i₂, j)) =
      if i₁ = i₂ then gadgetBlock s r j else 0 := by
  simp only [gadgetMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Zero-padded block sparsification into an arbitrary sample dimension $m \ge w \cdot 2^s$
(extending `sparsify w s x` by zeros on coordinates $[w \cdot 2^s, m)$ so arbitrary sample counts
such as $m = \lfloor n^c \rfloor$ instantiate `fig:CRHF` and `fig:LTDF` with $s = \lfloor \log_2
(m / w) \rfloor$). -/
def sparsifyInto (m w s : ℕ) (_hw : w * 2 ^ s ≤ m) (x : Fin (w * s) → ZMod 2) :
    Fin m → ZMod 2 :=
  fun idx ↦ if h : idx.1 < w * 2 ^ s then sparsify w s x ⟨idx.1, h⟩ else 0

/-- Coordinate formula for `sparsifyInto`. -/
theorem sparsifyInto_apply (m w s : ℕ) (hw : w * 2 ^ s ≤ m) (x : Fin (w * s) → ZMod 2)
    (idx : Fin m) :
    sparsifyInto m w s hw x idx =
      if h : idx.1 < w * 2 ^ s then sparsify w s x ⟨idx.1, h⟩ else 0 := by rfl

/-- Zero-padded gadget matrix $\mathbf{G}_{m, w, s} \in \mathbb{F}_2^{(w s) \times m}$ matching
`sparsifyInto m w s`. -/
def gadgetMatrixInto (m w s : ℕ) (_hw : w * 2 ^ s ≤ m) :
    Matrix (Fin (w * s)) (Fin m) (ZMod 2) :=
  Matrix.of fun row col ↦
    if h : col.1 < w * 2 ^ s then gadgetMatrix w s row ⟨col.1, h⟩ else 0

@[simp] theorem gadgetMatrixInto_apply (m w s : ℕ) (hw : w * 2 ^ s ≤ m)
    (row : Fin (w * s)) (col : Fin m) :
    gadgetMatrixInto m w s hw row col =
      if h : col.1 < w * 2 ^ s then gadgetMatrix w s row ⟨col.1, h⟩ else 0 := by rfl

/-! ### Section 3.1: Dual Distance and Base-$q$ / Base-$2$ Entropy -/

/-- Dual distance $\mathrm{dd}(A)$ of a matrix $A \in F^{n \times m}$ (Definition
`def:dual-distance`, `3-preliminaries.tex:88-90`), defined via `A.checkedBy` and
`Set.hammingMinDist`. -/
noncomputable def dualDistance {F : Type*} [Field F] [DecidableEq F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) : ℕ :=
  Set.hammingMinDist (A.checkedBy : Set (Fin m → F))

/-- Base-$q$ normalized $q$-ary entropy $H_q(x)$ (`3-preliminaries.tex:92-94`), directly
referencing `Real.qaryEntropyBase` from `PaperLib.InformationTheory.Coding.CoveringRate`. -/
noncomputable abbrev qaryEntropyBaseQ (q : ℕ) (x : ℝ) : ℝ :=
  Real.qaryEntropyBase q x

/-- Base-$2$ binary entropy $H(x) = -x \log_2 x - (1 - x) \log_2(1 - x)$
(`3-preliminaries.tex:93`), directly referencing `Real.qaryEntropyBase 2`. -/
noncomputable abbrev binEntropyBase2 (x : ℝ) : ℝ :=
  Real.qaryEntropyBase 2 x

/-- Identification of `binEntropyBase2` with `Real.qaryEntropyBase 2`. -/
theorem binEntropyBase2_eq (x : ℝ) : binEntropyBase2 x = Real.qaryEntropyBase 2 x := by rfl

/-! ### Section 4: LPN, Dual LPN, Sparse LPN, Good Sparse Distributions, and Dense-Sparse LPN -/

/-- LPN sample distribution $(A, s A + e)$ for $A \sim \mathcal{M}$, $s \sim \mathbb{F}_2^n$,
$e \sim \mathrm{Ber}(\varepsilon)^m$ (Definition `def:lpn`, `4-assumption.tex:6-15`). -/
noncomputable def lpnSamplePMF {n m : ℕ} (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin m → ZMod 2)) :=
  M.bind fun A ↦
    (PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s ↦
      (vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).map fun e ↦
        (A, s ᵥ* A + e)

/-- Monadic bind decomposition of `lpnSamplePMF`. -/
theorem lpnSamplePMF_eq {n m : ℕ} (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    lpnSamplePMF M ε hε0 hε1 =
      M.bind fun A ↦
        (PMF.uniformOfFintype (Fin n → ZMod 2)).bind fun s ↦
          (vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).map fun e ↦ (A, s ᵥ* A + e) := by rfl

/-- Uniform-target LPN distribution $(A, u)$ for $A \sim \mathcal{M}$, $u \sim \mathbb{F}_2^m$
(Definition `def:lpn`, `4-assumption.tex:11`). -/
noncomputable def lpnUniformPMF {n m : ℕ} (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin m → ZMod 2)) :=
  M.bind fun A ↦ (PMF.uniformOfFintype (Fin m → ZMod 2)).map fun u ↦ (A, u)

/-- Monadic bind decomposition of `lpnUniformPMF`. -/
theorem lpnUniformPMF_eq {n m : ℕ} (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))) :
    lpnUniformPMF M =
      M.bind fun A ↦ (PMF.uniformOfFintype (Fin m → ZMod 2)).map fun u ↦ (A, u) := by rfl

/-- Distinguishing advantage $\mathrm{Adv}^{\mathrm{LPN}}_{n, m, \mathcal{M}, \varepsilon}$ of a
Boolean distinguisher `D` on LPN samples (Definition `def:lpn`, `4-assumption.tex:9-12`), via
`Cslib.Crypto.Game.advantage`. -/
noncomputable def lpnAdv {n m : ℕ} (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (D : (Fin (n * m + m) → Bool) → Bool) : ℝ≥0 :=
  Cslib.Crypto.Game.advantage
    (((lpnSamplePMF M ε hε0 hε1).map (lpnBitsEquiv n m)).map D)
    (((lpnUniformPMF M).map (lpnBitsEquiv n m)).map D)

/-- $(T, \delta)$-hardness of the $(\mathcal{M}, \varepsilon)$-LPN assumption against De Morgan
circuits of gate complexity at most $T$ (Definition `def:lpn`, `4-assumption.tex:7-14`). -/
@[expose] def IsLPNHard (nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1)
    (T : ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  ∀ (D : (sec : ℕ) → (Fin (nDim sec * m sec + m sec) → Bool) → Bool),
    (∀ sec, Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (Cslib.Circuits.single (D sec)) ≤ T sec) →
      ∀ sec, (lpnAdv (M sec) (ε sec) (hε0 sec) (hε1 sec) (D sec) : ℝ) ≤ δ sec

/-- Polynomial hardness of the $(\mathcal{M}, \varepsilon)$-LPN assumption (Definition `def:lpn`,
`4-assumption.tex:14`). -/
@[expose] def IsLPNPolyHard (nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1) : Prop :=
  CircuitIndistinguishable (fun sec ↦ nDim sec * m sec + m sec)
    (fun sec ↦ (lpnSamplePMF (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
      (lpnBitsEquiv (nDim sec) (m sec)))
    (fun sec ↦ (lpnUniformPMF (M sec)).map (lpnBitsEquiv (nDim sec) (m sec)))

/-- Subexponential hardness of the $(\mathcal{M}, \varepsilon)$-LPN assumption
(Definition `def:lpn`, `4-assumption.tex:14`). -/
@[expose] def IsLPNSubexpHard (nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1) : Prop :=
  ∃ (c : ℝ) (δ : ℕ → ℝ≥0), 0 < c ∧ c < 1 ∧ Cslib.Crypto.Negligible δ ∧
    IsLPNHard nDim m M ε hε0 hε1
      (fun sec ↦ ⌊(2 : ℝ) ^ ((nDim sec : ℝ) ^ c)⌋₊) (fun sec ↦ (δ sec : ℝ))

/-- Dual LPN sample distribution $(H, H e)$ for $H \sim \mathcal{M}$,
$e \sim \mathrm{Ber}(\varepsilon)^m$ (Definition `def:dual-lpn`, `4-assumption.tex:17-26`). -/
noncomputable def dualLpnSamplePMF {n m : ℕ} (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2)))
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2)) :=
  M.bind fun H ↦
    (vecBernoulliPMF (ZMod 2) (Fin m) ε hε0 hε1).map fun e ↦ (H, H *ᵥ e)

/-- Dual LPN uniform target distribution $(H, u)$ for $H \sim \mathcal{M}$,
$u \sim \mathbb{F}_2^n$ (Definition `def:dual-lpn`, `4-assumption.tex:22`). -/
noncomputable def dualLpnUniformPMF {n m : ℕ} (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))) :
    PMF (Matrix (Fin n) (Fin m) (ZMod 2) × (Fin n → ZMod 2)) :=
  M.bind fun H ↦ (PMF.uniformOfFintype (Fin n → ZMod 2)).map fun u ↦ (H, u)

/-- Polynomial hardness of the $(\mathcal{M}, \varepsilon)$-Dual LPN assumption
(Definition `def:dual-lpn`, `4-assumption.tex:17-26`). -/
@[expose] def IsDualLPNPolyHard (nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1) : Prop :=
  CircuitIndistinguishable (fun sec ↦ nDim sec * m sec + nDim sec)
    (fun sec ↦ (dualLpnSamplePMF (M sec) (ε sec) (hε0 sec) (hε1 sec)).map
      (dualLpnBitsEquiv (nDim sec) (m sec)))
    (fun sec ↦ (dualLpnUniformPMF (M sec)).map (dualLpnBitsEquiv (nDim sec) (m sec)))

/-- Sparse LPN assumption (Definition `def:sparse-lpn`, `4-assumption.tex:35-39`): there exists a
polynomial-size circuit-sampleable ensemble over column-$k$-sparse matrices for which LPN is
polynomially hard. -/
@[expose] def IsSparseLPNPolyHard (nDim m k : ℕ → ℕ)
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1) : Prop :=
  ∃ (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2))),
    (∃ r p : Polynomial ℕ, ∀ sec,
      InformationTheory.IsCircuitSampleableMatrixDist (M sec) (r.eval sec) (p.eval sec)) ∧
    (∃ N₀ : ℕ, ∀ sec ≥ N₀, ∀ A ∈ (M sec).support, InformationTheory.IsColumnKSparse A (k sec)) ∧
    IsLPNPolyHard nDim m M ε hε0 hε1

/-- $(d, \delta)$-good column-$k$-sparse matrix distribution ensemble (Definition `def:good-dist`,
`4-assumption.tex:45-49`): polynomial-size circuit-sampleable, eventually column-$k$-sparse on its
support, and failing dual distance $d$ with probability eventually at most $\delta$. -/
@[expose] def IsGoodSparseMatrixDist (nDim m k d : ℕ → ℕ) (δ : ℕ → ℝ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2))) : Prop :=
  (∃ r p : Polynomial ℕ, ∀ sec,
    InformationTheory.IsCircuitSampleableMatrixDist (M sec) (r.eval sec) (p.eval sec)) ∧
  (∃ N₀ : ℕ, ∀ sec ≥ N₀, ∀ A ∈ (M sec).support, InformationTheory.IsColumnKSparse A (k sec)) ∧
  (∃ N₀ : ℕ, ∀ sec ≥ N₀,
    ((M sec).toOuterMeasure
      {A | ¬ InformationTheory.HasDualDistanceAtLeast A (d sec)}).toReal ≤ δ sec)

/-- Good sparse matrix distribution ensemble (Definition `def:good-dist`, `4-assumption.tex:48-49`):
$(d, \delta)$-good for some super-constant $d = \omega(1)$ and negligible $\delta$. -/
@[expose] def IsGoodSparseDist (nDim m k : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2))) : Prop :=
  ∃ (d : ℕ → ℕ) (δ : ℕ → ℝ≥0),
    Filter.Tendsto d Filter.atTop Filter.atTop ∧
    Cslib.Crypto.Negligible δ ∧
    IsGoodSparseMatrixDist nDim m k d (fun sec ↦ (δ sec : ℝ)) M

/-- Dense-Sparse matrix distribution $\mathcal{M}_{\mathrm{DS}} = \{T \cdot M \mid
T \leftarrow \mathbb{F}_2^{r \times n},\, M \leftarrow \mathcal{M}_{\mathrm{sparse}}\}$
(Definition `def:dense-sparse-lpn`, `4-assumption.tex:64-66`). -/
noncomputable def denseSparseMatrixDist {r n m : ℕ}
    (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))) :
    PMF (Matrix (Fin r) (Fin m) (ZMod 2)) :=
  (PMF.uniformOfFintype (Matrix (Fin r) (Fin n) (ZMod 2))).bind fun T ↦
    M.map fun A ↦ T * A

/-- Monadic bind decomposition of `denseSparseMatrixDist`. -/
theorem denseSparseMatrixDist_eq {r n m : ℕ}
    (M : PMF (Matrix (Fin n) (Fin m) (ZMod 2))) :
    denseSparseMatrixDist (r := r) M =
      (PMF.uniformOfFintype (Matrix (Fin r) (Fin n) (ZMod 2))).bind fun T ↦
        M.map fun A ↦ T * A := by rfl

/-- $(T, \delta)$-hardness of Dense-Sparse LPN (Definition `def:dense-sparse-lpn`,
`4-assumption.tex:67-72`). -/
@[expose] def IsDSLPNHard (rDim nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1)
    (T : ℕ → ℕ) (δ : ℕ → ℝ) : Prop :=
  IsLPNHard rDim m (fun sec ↦ denseSparseMatrixDist (r := rDim sec) (M sec)) ε hε0 hε1 T δ

/-- Polynomial hardness of the $(n, m, k, \mathcal{M}_{\mathrm{sparse}}, \varepsilon)$-Dense-Sparse
LPN ($\mathrm{DSLPN}$) assumption (Assumption `ass:dense-sparse-lpn`, `1-intro.tex:55-62`;
Definition `def:dense-sparse-lpn`, `4-assumption.tex:61-72`). -/
@[expose] def IsDSLPNPolyHard (rDim nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1) : Prop :=
  IsLPNPolyHard rDim m (fun sec ↦ denseSparseMatrixDist (r := rDim sec) (M sec)) ε hε0 hε1

/-- Subexponential hardness of Dense-Sparse LPN (`4-assumption.tex:67-72`). -/
@[expose] def IsDSLPNSubexpHard (rDim nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1) : Prop :=
  IsLPNSubexpHard rDim m (fun sec ↦ denseSparseMatrixDist (r := rDim sec) (M sec)) ε hε0 hε1

/-- Dual Dense-Sparse LPN assumption (Remark `rem:dense-sparse-dual-lpn`,
`4-assumption.tex:76-84`). -/
@[expose] def IsDSDualLPNPolyHard (rDim nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1) : Prop :=
  IsDualLPNPolyHard rDim m (fun sec ↦ denseSparseMatrixDist (r := rDim sec) (M sec)) ε hε0 hε1

/-- Dense-Sparse Indistinguishability assumption (Assumption `ass:dense-sparse-pseudorandom`,
`2-techover.tex:217-219`): $T \cdot M \approx_c U$ for uniform $T$ and $U$. -/
@[expose] def IsDenseSparseIndistinguishable (rDim nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2))) : Prop :=
  CircuitIndistinguishable (fun sec ↦ rDim sec * m sec)
    (fun sec ↦ (denseSparseMatrixDist (r := rDim sec) (M sec)).map
      (matBitsEquiv (rDim sec) (m sec)))
    (fun sec ↦ (PMF.uniformOfFintype (Matrix (Fin (rDim sec)) (Fin (m sec)) (ZMod 2))).map
      (matBitsEquiv (rDim sec) (m sec)))

/-- Compression regime exponent threshold $\delta_{\mathrm{compress}}(k, D) = 1 -
\frac{k / 2 - 1}{D k - 1}$ (Lemma `lem:compress`, `4-assumption.tex:90`). -/
noncomputable def deltaCompress (k : ℕ) (D : ℝ) : ℝ :=
  1 - ((k : ℝ) / 2 - 1) / (D * (k : ℝ) - 1)

/-- Explicit ratio formula for `deltaCompress`. -/
theorem deltaCompress_eq (k : ℕ) (D : ℝ) :
    deltaCompress k D = 1 - ((k : ℝ) / 2 - 1) / (D * (k : ℝ) - 1) := by rfl

/-- Compression regime sample threshold $m_{\mathrm{compress}}(n, k, D, \delta) =
n^{1 + (D k - 1)(1 - \delta)}$ (Lemma `lem:compress`, `4-assumption.tex:94`). -/
noncomputable def mCompress (n k : ℕ) (D δ : ℝ) : ℝ :=
  (n : ℝ) ^ (1 + (D * (k : ℝ) - 1) * (1 - δ))

/-- Explicit power formula for `mCompress`. -/
theorem mCompress_eq (n k : ℕ) (D δ : ℝ) :
    mCompress n k D δ = (n : ℝ) ^ (1 + (D * (k : ℝ) - 1) * (1 - δ)) := by rfl

/-! ### Section 5: Collision-Resistant Hash Function Families -/

/-- Syntax of a collision-resistant hash function (CRHF) family (Definition `def:CRHF`,
`5-CRHF.tex:8-30`). -/
structure CRHFFamily where
  /-- Key bit-length indexed by the security parameter. -/
  keyLen : ℕ → ℕ
  /-- Input bit-length $m(\lambda)$. -/
  inputLen : ℕ → ℕ
  /-- Output bit-length $n(\lambda)$. -/
  outputLen : ℕ → ℕ
  /-- Key generation distribution $\mathrm{Gen}(1^\lambda)$. -/
  gen : (sec : ℕ) → PMF (Fin (keyLen sec) → Bool)
  /-- Deterministic hash evaluation $\mathrm{Hash}(\mathsf{hk}, x)$. -/
  hash : (sec : ℕ) → (Fin (keyLen sec) → Bool) → (Fin (inputLen sec) → ZMod 2) →
    (Fin (outputLen sec) → ZMod 2)

/-- Nonnegative collision-finding probability $\mathrm{Adv}^{\mathrm{CRHF}}(\mathcal{A})$ of a
collision-finding adversary `A` (Definition `def:CRHF`, `5-CRHF.tex:19-28`). -/
noncomputable def crhfCollisionProb (H : CRHFFamily) (sec : ℕ)
    (A : (Fin (H.keyLen sec) → Bool) →
      (Fin (H.inputLen sec) → ZMod 2) × (Fin (H.inputLen sec) → ZMod 2)) : ℝ≥0 :=
  Cslib.Crypto.Game.succProbability
    ((H.gen sec).map fun k ↦
      let p := A k
      decide (p.1 ≠ p.2 ∧ H.hash sec k p.1 = H.hash sec k p.2))

/-- Explicit game success probability formula for `crhfCollisionProb`. -/
theorem crhfCollisionProb_eq (H : CRHFFamily) (sec : ℕ)
    (A : (Fin (H.keyLen sec) → Bool) →
      (Fin (H.inputLen sec) → ZMod 2) × (Fin (H.inputLen sec) → ZMod 2)) :
    crhfCollisionProb H sec A =
      Cslib.Crypto.Game.succProbability
        ((H.gen sec).map fun k ↦
          let p := A k
          decide (p.1 ≠ p.2 ∧ H.hash sec k p.1 = H.hash sec k p.2)) := by rfl

/-- Security, efficiency, and compression predicate for a CRHF family (Definition `def:CRHF`,
`5-CRHF.tex:8-30`):
1. Polynomial-size circuit key generation from polynomially many uniform random bits;
2. Polynomial-size De Morgan circuit hash evaluation;
3. Compression: $m(\lambda) > n(\lambda) + 2 \lambda$ for all $\lambda \ge 1$;
4. Collision resistance against all polynomially-bounded De Morgan circuit adversaries. -/
@[expose] def IsCRHF (H : CRHFFamily) : Prop :=
  (∃ r s : ℕ → ℕ, Cslib.PolynomiallyBounded r ∧ Cslib.PolynomiallyBounded s ∧
    ∀ sec, ∃ g : (Fin (r sec) → Bool) → (Fin (H.keyLen sec) → Bool),
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation g ≤ s sec ∧
      H.gen sec = (PMF.uniformOfFintype (Fin (r sec) → Bool)).map g) ∧
  Cslib.PolynomiallyBounded (fun sec ↦
    Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun (kx : Fin (H.keyLen sec + H.inputLen sec) → Bool) ↦
        let p := (appendBitsEquiv (H.keyLen sec) (H.inputLen sec)).symm kx
        vecBitsEquiv (H.outputLen sec)
          (H.hash sec p.1 ((vecBitsEquiv (H.inputLen sec)).symm p.2)))) ∧
  (∀ sec : ℕ, 1 ≤ sec → H.outputLen sec + 2 * sec < H.inputLen sec) ∧
  ∀ (A : (sec : ℕ) → (Fin (H.keyLen sec) → Bool) →
      (Fin (H.inputLen sec) → ZMod 2) × (Fin (H.inputLen sec) → ZMod 2)),
    Cslib.PolynomiallyBounded (fun sec ↦
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (fun k ↦ pairVecBitsEquiv (H.inputLen sec) (H.inputLen sec) (A sec k))) →
    Cslib.Crypto.Negligible (fun sec ↦ crhfCollisionProb H sec (A sec))

/-! ### Section 6: All-(Injective)-But-One Lossy Trapdoor Functions -/

/-- Syntax of an all-(injective)-but-one lossy trapdoor function ($\mathrm{ABO\text{-}LTDF}$)
(Definition `def:ltdf`, `6-LTDF.tex:7-32`), with bit-encoded function keys, trapdoors, and
branches. -/
structure ABOLTDFFamily where
  /-- Input bit-length $n(\lambda)$. -/
  inputLen : ℕ → ℕ
  /-- Output bit-length $m(\lambda)$. -/
  outputLen : ℕ → ℕ
  /-- Function key bit-length. -/
  fkLen : ℕ → ℕ
  /-- Trapdoor bit-length. -/
  tdLen : ℕ → ℕ
  /-- Branch index type $[B(\lambda)]$. -/
  branchType : ℕ → Type
  /-- Finite branch space at every security parameter. -/
  instFintypeBranch : ∀ sec, Fintype (branchType sec)
  /-- Key/trapdoor generation $\mathrm{Gen}(1^\lambda, b^*)$. -/
  gen : (sec : ℕ) → branchType sec → PMF ((Fin (fkLen sec) → Bool) × (Fin (tdLen sec) → Bool))
  /-- Deterministic evaluation $F(\mathrm{fk}, b, x)$. -/
  eval : (sec : ℕ) → (Fin (fkLen sec) → Bool) → branchType sec →
    (Fin (inputLen sec) → ZMod 2) → (Fin (outputLen sec) → ZMod 2)
  /-- Deterministic trapdoor inversion $F^{-1}(\mathrm{td}, b, y)$. -/
  inv : (sec : ℕ) → (Fin (tdLen sec) → Bool) → branchType sec →
    (Fin (outputLen sec) → ZMod 2) → (Fin (inputLen sec) → ZMod 2)

attribute [instance] ABOLTDFFamily.instFintypeBranch

/-- Security, efficiency, and lossiness predicate for an $\mathrm{ABO\text{-}LTDF}$ with residual
leakage $r(\lambda)$ (Definition `def:ltdf`, `6-LTDF.tex:14-32`):
1. Polynomial-size De Morgan circuit evaluation `(fk, x) ↦ F(fk, b, x)` across branches;
2. Polynomial-size De Morgan circuit trapdoor inversion `(td, y) ↦ F⁻¹(td, b, y)` across branches;
3. Branch indistinguishability: for any two branch sequences $b_0^*, b_1^*$, the marginal
   distributions of $\mathrm{fk}$ are computationally indistinguishable against polynomial-size
   circuits;
4. Correct inversion on injective branches ($b \neq b^*$) simultaneously for all inputs $x$ except
   with negligible probability;
5. Lossiness on the lossy branch ($b^*$): image size at most $2^{r(\lambda)}$ except with
   negligible probability. -/
@[expose] def IsABOLTDF (F : ABOLTDFFamily) (r : ℕ → ℝ) : Prop :=
  (∀ b : (sec : ℕ) → F.branchType sec,
    Cslib.PolynomiallyBounded (fun sec ↦
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (fun (fkx : Fin (F.fkLen sec + F.inputLen sec) → Bool) ↦
          let p := (appendBitsEquiv (F.fkLen sec) (F.inputLen sec)).symm fkx
          vecBitsEquiv (F.outputLen sec)
            (F.eval sec p.1 (b sec) ((vecBitsEquiv (F.inputLen sec)).symm p.2))))) ∧
  (∀ b : (sec : ℕ) → F.branchType sec,
    Cslib.PolynomiallyBounded (fun sec ↦
      Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
        (fun (tdy : Fin (F.tdLen sec + F.outputLen sec) → Bool) ↦
          let p := (appendBitsEquiv (F.tdLen sec) (F.outputLen sec)).symm tdy
          vecBitsEquiv (F.inputLen sec)
            (F.inv sec p.1 (b sec) ((vecBitsEquiv (F.outputLen sec)).symm p.2))))) ∧
  (∀ (b₀ b₁ : (sec : ℕ) → F.branchType sec),
    (∀ sec, b₀ sec ≠ b₁ sec) →
    CircuitIndistinguishable F.fkLen
      (fun sec ↦ (F.gen sec (b₀ sec)).map Prod.fst)
      (fun sec ↦ (F.gen sec (b₁ sec)).map Prod.fst)) ∧
  (∀ (bStar b : (sec : ℕ) → F.branchType sec),
    (∀ sec, b sec ≠ bStar sec) →
    Cslib.Crypto.Negligible fun sec ↦
      Real.toNNReal (((F.gen sec (bStar sec)).toOuterMeasure
        {p | ¬ ∀ x : Fin (F.inputLen sec) → ZMod 2,
          F.inv sec p.2 (b sec) (F.eval sec p.1 (b sec) x) = x}).toReal)) ∧
  (∀ (bStar : (sec : ℕ) → F.branchType sec),
    Cslib.Crypto.Negligible fun sec ↦
      Real.toNNReal (((F.gen sec (bStar sec)).toOuterMeasure
        {p | ¬ ((Finset.univ.image (fun x ↦ F.eval sec p.1 (bStar sec) x)).card : ℝ) ≤
          (2 : ℝ) ^ (r sec)}).toReal))

/-- A lossy trapdoor function ($\mathrm{LTDF}$) is an $\mathrm{ABO\text{-}LTDF}$ with exactly two
branches $B(\lambda) = 2$ (Definition `def:ltdf`, `6-LTDF.tex:31`). -/
@[expose] def IsLTDF (F : ABOLTDFFamily) (r : ℕ → ℝ) : Prop :=
  (∀ sec, Nonempty (F.branchType sec ≃ Fin 2)) ∧ IsABOLTDF F r

/-! ### Section 7: Security Against Linear Tests -/

/-- LPN sample vector distribution $\mathcal{D}_A = \{s A + e \mid s \leftarrow F^n,\,
e \leftarrow \mathrm{Ber}(F, \varepsilon)^m\}$ conditioned on $A \in F^{n \times m}$
(Definition `def:linear-test-framework`, `7-cryptanalysis.tex:13`). -/
noncomputable def lpnTargetDist {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : PMF (Fin m → F) :=
  (PMF.uniformOfFintype (Fin n → F)).bind fun s ↦
    (vecBernoulliPMF F (Fin m) ε hε0 hε1).map fun e ↦ s ᵥ* A + e

/-- Monadic bind decomposition of `lpnTargetDist`. -/
theorem lpnTargetDist_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) F) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    lpnTargetDist A ε hε0 hε1 =
      (PMF.uniformOfFintype (Fin n → F)).bind fun s ↦
        (vecBernoulliPMF F (Fin m) ε hε0 hε1).map fun e ↦ s ᵥ* A + e := by rfl

/-- $(T(n), \beta(n), \delta(n))$-computational security of binary $(\mathcal{M}, \varepsilon)$-LPN
against nonzero linear tests (Definition `def:linear-test-framework`, `7-cryptanalysis.tex:7-14`,
with `def:bias`, `3-preliminaries.tex:17`). -/
@[expose] def IsLinearTestSecure (nDim m : ℕ → ℕ)
    (M : (sec : ℕ) → PMF (Matrix (Fin (nDim sec)) (Fin (m sec)) (ZMod 2)))
    (ε : ℕ → ℝ) (hε0 : ∀ sec, 0 ≤ ε sec) (hε1 : ∀ sec, ε sec ≤ 1)
    (T : ℕ → ℕ) (β δ : ℕ → ℝ) : Prop :=
  ∀ (A : (sec : ℕ) → (Fin (nDim sec * m sec) → Bool) → (Fin (m sec) → ZMod 2)),
    (∀ sec, Cslib.Circuits.complexity Cslib.Circuits.Boolean.interpretation
      (fun bits ↦ vecBitsEquiv (m sec) (A sec bits)) ≤ T sec) →
    ∀ sec,
      (((M sec).toOuterMeasure
        {mat | A sec (matBitsEquiv (nDim sec) (m sec) mat) ≠ 0 ∧
          β sec ≤
            vectorBias (A sec (matBitsEquiv (nDim sec) (m sec) mat))
              (lpnTargetDist mat (ε sec) (hε0 sec) (hε1 sec))}).toReal) ≤ δ sec

end Papers.arxiv_2402_03633
