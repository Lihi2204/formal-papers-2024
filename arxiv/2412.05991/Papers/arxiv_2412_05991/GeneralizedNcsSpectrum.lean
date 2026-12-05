module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import Papers.arxiv_2412_05991.FourierTorusDuality
public import Papers.arxiv_2412_05991.NonlocalCoherentStates

/-!
# Generalized Nonlocal Coherent States and Full Spectrum of $\hat{a}_n$

Formalizes Section 6 and Subsection 6.1 (lines 883–914, 954–993) of `arXiv:2412.05991v1` under
standard Lean axioms:

* Prime-weighted $\ell^2$ condition `IsPrimeWeightedL2`, squared norm `primeWeightedNormSq`,
  amplitude vector `genPrimeAmpLp`, and generalized NCS `genNcs` and
  `polarNcs`.
* Identification with `SymmetricFock.coherentState`, normalization, overlap formula
  `\label{prod_z}`, simultaneous eigenstates `\label{a_p_s_z}`, and site/total number
  expectations `\label{Nsz}`.
* Corollary 2: $\sigma(\hat{a}_n) = \mathbb{C}$ for $n \ge 2$,
  together with the $n = 1$ discrepancy witness $\sigma(\hat{a}_1) = \{1\}$.

## Formalization Notes

- At $n = 1$, Corollary 2 (`\label{cor_spectrum_a_n}`, line 989) claims $\sigma(\hat{a}_n) =
  \mathbb{C}$ for all $n$, whereas `annihilNat 1` is the identity operator with spectrum $\{1\}$
  (`spectrum_annihilNat_one`).
-/

public section
noncomputable section

open Complex Filter Finset PaperLib
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2412_05991

/-! ### Prime-weighted Sobolev-type norm and generalized NCS -/

/-- Prime-weighted $\ell^2$ summability condition $\sum_p p^{-2\sigma}|z_p|^2 < \infty$. -/
def IsPrimeWeightedL2 (σ : ℝ) (z : Nat.Primes → ℂ) : Prop :=
  Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2)

theorem isPrimeWeightedL2_def (σ : ℝ) (z : Nat.Primes → ℂ) :
    IsPrimeWeightedL2 σ z ↔ Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2) :=
  Iff.rfl

@[simp] theorem isPrimeWeightedL2_iff (σ : ℝ) (z : Nat.Primes → ℂ) :
    IsPrimeWeightedL2 σ z ↔ Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2) :=
  Iff.rfl

/-- Prime-weighted squared norm $\|\vec{z}\|_\sigma^2 = \sum_p p^{-2\sigma} |z_p|^2$. -/
def primeWeightedNormSq (σ : ℝ) (z : Nat.Primes → ℂ) : ℝ :=
  ∑' p : Nat.Primes, (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2

theorem primeWeightedNormSq_def (σ : ℝ) (z : Nat.Primes → ℂ) :
    primeWeightedNormSq σ z = ∑' p : Nat.Primes, (p : ℝ) ^ (-2 * σ) * ‖z p‖ ^ 2 := by rfl

@[simp] theorem primeWeightedNormSq_one (σ : ℝ) :
    primeWeightedNormSq σ 1 = Real.primeZeta (2 * σ) := by
  rw [primeWeightedNormSq_def, Real.primeZeta_def]; refine tsum_congr fun _ ↦ ?_
  simp only [Pi.one_apply, norm_one, one_pow, mul_one]; ring_nf

theorem isPrimeWeightedL2_one_iff (σ : ℝ) : IsPrimeWeightedL2 σ 1 ↔ 1 / 2 < σ := by
  rw [isPrimeWeightedL2_iff]
  have h : (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * ‖(1 : Nat.Primes → ℂ) p‖ ^ 2) =
      fun p : Nat.Primes ↦ (p : ℝ) ^ (-(2 * σ)) := by
    ext; simp only [Pi.one_apply, norm_one, one_pow, mul_one]; ring_nf
  rw [h, Real.summable_prime_rpow_neg_iff]; constructor <;> intro h' <;> linarith

theorem primeWeightedNormSq_nonneg (σ : ℝ) (z : Nat.Primes → ℂ) :
    0 ≤ primeWeightedNormSq σ z :=
  tsum_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (sq_nonneg _)

theorem isPrimeWeightedL2_of_finite_support (σ : ℝ) {z : Nat.Primes → ℂ}
    {F : Finset Nat.Primes} (hz : ∀ p ∉ F, z p = 0) : IsPrimeWeightedL2 σ z :=
  (isPrimeWeightedL2_iff σ z).mpr <| summable_of_ne_finset_zero (s := F) fun p hp ↦ by
    simp [hz p hp]

theorem isPrimeWeightedL2_of_eq_outside_finset {σ : ℝ} {z₁ z₂ : Nat.Primes → ℂ}
    {F : Finset Nat.Primes} (hz₁ : IsPrimeWeightedL2 σ z₁) (heq : ∀ p ∉ F, z₂ p = z₁ p) :
    IsPrimeWeightedL2 σ z₂ := by
  rw [isPrimeWeightedL2_iff] at hz₁ ⊢
  refine (hz₁.add <| summable_of_ne_finset_zero (s := F) (f := fun p : Nat.Primes ↦
    (p : ℝ) ^ (-2 * σ) * ‖z₂ p‖ ^ 2 - (p : ℝ) ^ (-2 * σ) * ‖z₁ p‖ ^ 2) fun p hp ↦ by
      rw [heq p hp, sub_self]).congr fun _ ↦ by ring

private lemma norm_cpow_neg_mul_sq (s w : ℂ) (p : Nat.Primes) :
    ‖(p : ℂ) ^ (-s) * w‖ ^ 2 = (p : ℝ) ^ (-2 * s.re) * ‖w‖ ^ 2 := by
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp,
    Complex.neg_re, mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)) 2,
    ← Real.rpow_mul hp.le]; ring_nf

private lemma conj_mul_eq_ofReal_norm_sq (w : ℂ) : star w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma finset_prod_sq_eq {α : Type*} (S : Finset α) (f : α → ℝ) (e : α → ℕ) :
    (∏ p ∈ S, f p ^ e p) ^ 2 = ∏ p ∈ S, f p ^ (2 * e p) := by
  rw [← Finset.prod_pow]; exact Finset.prod_congr rfl fun p _ ↦ by rw [← pow_mul, mul_comm]

/-- Weighted prime-site amplitude vector $(p^{-s} z_p)_p \in \ell^2(\mathrm{Primes}, \mathbb{C})$.
-/
def genPrimeAmpLp (s : ℂ) (z : Nat.Primes → ℂ) (hz : IsPrimeWeightedL2 s.re z) :
    lp (fun _ : Nat.Primes ↦ ℂ) 2 :=
  ⟨fun p : Nat.Primes ↦ (p : ℂ) ^ (-s) * z p, memℓp_gen <| by
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    exact ((isPrimeWeightedL2_iff s.re z).mp hz).congr fun p ↦
      (norm_cpow_neg_mul_sq s (z p) p).symm⟩

@[simp] theorem genPrimeAmpLp_apply (s : ℂ) (z : Nat.Primes → ℂ)
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) :
    genPrimeAmpLp s z hz p = (p : ℂ) ^ (-s) * z p := by rfl

theorem inner_genPrimeAmpLp {s₁ s₂ : ℂ} {z₁ z₂ : Nat.Primes → ℂ}
    (hz₁ : IsPrimeWeightedL2 s₁.re z₁) (hz₂ : IsPrimeWeightedL2 s₂.re z₂) :
    ⟪genPrimeAmpLp s₁ z₁ hz₁, genPrimeAmpLp s₂ z₂ hz₂⟫_ℂ =
      ∑' p : Nat.Primes, (p : ℂ) ^ (-(star s₁ + s₂)) * (star (z₁ p) * z₂ p) := by
  rw [lp.inner_eq_tsum]; refine tsum_congr fun p ↦ ?_
  have harg : ((p : ℝ) : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg _)]; exact Real.pi_ne_zero.symm
  have hpow : star ((p : ℂ) ^ (-s₁)) * (p : ℂ) ^ (-s₂) = (p : ℂ) ^ (-(star s₁ + s₂)) := by
    have hconj : star (((p : ℝ) : ℂ) ^ (-s₁)) = ((p : ℝ) : ℂ) ^ (-(star s₁)) := by
      symm; rw [Complex.star_def, ← map_neg, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
    calc star ((p : ℂ) ^ (-s₁)) * (p : ℂ) ^ (-s₂)
        = ((p : ℝ) : ℂ) ^ (-(star s₁)) * ((p : ℝ) : ℂ) ^ (-s₂) := by
          simp only [← Complex.ofReal_natCast, hconj]
      _ = ((p : ℝ) : ℂ) ^ (-(star s₁) + -s₂) :=
          (Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr
            p.prop.ne_zero))).symm
      _ = (p : ℂ) ^ (-(star s₁ + s₂)) := by simp only [Complex.ofReal_natCast, neg_add]
  rw [RCLike.inner_apply, genPrimeAmpLp_apply, genPrimeAmpLp_apply, mul_comm, starRingEnd_apply,
    star_mul]
  calc (star (z₁ p) * star ((p : ℂ) ^ (-s₁))) * ((p : ℂ) ^ (-s₂) * z₂ p)
      = (star ((p : ℂ) ^ (-s₁)) * (p : ℂ) ^ (-s₂)) * (star (z₁ p) * z₂ p) := by ring
    _ = (p : ℂ) ^ (-(star s₁ + s₂)) * (star (z₁ p) * z₂ p) := by rw [hpow]

theorem norm_sq_genPrimeAmpLp {s : ℂ} {z : Nat.Primes → ℂ} (hz : IsPrimeWeightedL2 s.re z) :
    ‖genPrimeAmpLp s z hz‖ ^ 2 = primeWeightedNormSq s.re z := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (genPrimeAmpLp s z hz)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  rw [h, primeWeightedNormSq_def]
  exact tsum_congr fun p ↦ by rw [genPrimeAmpLp_apply, norm_cpow_neg_mul_sq]

/-- Unnormalized generalized NCS, totalized to $0$ outside `IsPrimeWeightedL2 s.re z`. -/
def genNcsUnnorm (s : ℂ) (z : Nat.Primes → ℂ) : BosonFock := by
  classical
  exact if hz : IsPrimeWeightedL2 s.re z then bosonExpVec (genPrimeAmpLp s z hz) else 0

/-- Normalized generalized nonlocal coherent state $|s, \vec{z}\rangle$ in `BosonFock`. -/
def genNcs (s : ℂ) (z : Nat.Primes → ℂ) : BosonFock :=
  (Real.exp (-primeWeightedNormSq s.re z / 2) : ℂ) • genNcsUnnorm s z

theorem genNcs_def (s : ℂ) (z : Nat.Primes → ℂ) :
    genNcs s z = (Real.exp (-primeWeightedNormSq s.re z / 2) : ℂ) • genNcsUnnorm s z := by rfl

theorem genNcsUnnorm_eq_bosonExpVec {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) :
    genNcsUnnorm s z = bosonExpVec (genPrimeAmpLp s z hz) := by
  rw [genNcsUnnorm, dite_eq_left hz]

theorem genNcsUnnorm_eq_zero_of_not {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : ¬ IsPrimeWeightedL2 s.re z) :
    genNcsUnnorm s z = 0 := by
  rw [genNcsUnnorm, dite_eq_right hz]

theorem genNcs_eq_zero_of_not {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : ¬ IsPrimeWeightedL2 s.re z) :
    genNcs s z = 0 := by
  rw [genNcs_def, genNcsUnnorm_eq_zero_of_not hz, smul_zero]

@[simp] theorem genNcsUnnorm_apply {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (k : ℕ+) :
    genNcsUnnorm s z k = ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) * pnatPrimeProd z k := by
  rw [genNcsUnnorm_eq_bosonExpVec hz, bosonExpVec_apply]
  simp_rw [genPrimeAmpLp_apply, ← pnatPrimeProd_def, ← cpow_neg_mul_pnatPrimeProd]; ring

@[simp] theorem genNcs_apply {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (k : ℕ+) :
    genNcs s z k = (Real.exp (-primeWeightedNormSq s.re z / 2) : ℂ) *
      ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) * pnatPrimeProd z k := by
  rw [genNcs_def, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, genNcsUnnorm_apply hz, mul_assoc]

theorem genNcs_one {s : ℂ} (hs : 1 / 2 < s.re) : genNcs s 1 = ncs s := by
  have hz : IsPrimeWeightedL2 s.re 1 := (isPrimeWeightedL2_one_iff s.re).mpr hs
  ext k; rw [genNcs_apply hz k, ncs_apply hs k, primeWeightedNormSq_one]
  rw [show pnatPrimeProd (1 : Nat.Primes → ℂ) k = pnatPrimeProd (fun _ ↦ 1) k from rfl,
    pnatPrimeProd_const_one, mul_one]

/-- Identification of $|s, \vec{z}\rangle$ with `SymmetricFock.coherentState`. -/
theorem bosonFockSymFockEquiv_genNcs {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) :
    bosonFockSymFockEquiv (genNcs s z) = SymmetricFock.coherentState (genPrimeAmpLp s z hz) := by
  rw [genNcs_def, genNcsUnnorm_eq_bosonExpVec hz, map_smul, bosonFockSymFockEquiv_bosonExpVec,
    SymmetricFock.coherentState_def, norm_sq_genPrimeAmpLp hz, Complex.ofReal_exp]
  congr 2; push_cast; ring

/-- Unit normalization $\||s, \vec{z}\rangle\| = 1$ whenever `IsPrimeWeightedL2 s.re z`. -/
theorem norm_genNcs {s : ℂ} {z : Nat.Primes → ℂ} (hz : IsPrimeWeightedL2 s.re z) :
    ‖genNcs s z‖ = 1 := by
  rw [← bosonFockSymFockEquiv.norm_map, bosonFockSymFockEquiv_genNcs hz,
    SymmetricFock.norm_coherentState]

/-- Reproducing-kernel overlap $\langle s, \vec{z} | s', \vec{z}'\rangle$. -/
theorem inner_genNcs {s s' : ℂ} {z z' : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (hz' : IsPrimeWeightedL2 s'.re z') :
    ⟪genNcs s z, genNcs s' z'⟫_ℂ =
      Complex.exp (-((primeWeightedNormSq s.re z : ℂ) / 2) -
        ((primeWeightedNormSq s'.re z' : ℂ) / 2) +
        ∑' p : Nat.Primes, (p : ℂ) ^ (-(star s + s')) * (star (z p) * z' p)) := by
  rw [← bosonFockSymFockEquiv.inner_map_map, bosonFockSymFockEquiv_genNcs hz,
    bosonFockSymFockEquiv_genNcs hz', SymmetricFock.inner_coherentState,
    norm_sq_genPrimeAmpLp hz, norm_sq_genPrimeAmpLp hz', inner_genPrimeAmpLp hz hz']
  congr 1; push_cast; ring

/-! ### Polar generalized NCS and simultaneous eigenstates -/

/-- Polar prime-site coordinate sequence $z_p = r_p e^{2\pi i \mu_p}$. -/
def polarPrimeSeq (r : Nat.Primes → ℝ) (μ : PrimeTorus) : Nat.Primes → ℂ :=
  fun p ↦ (r p : ℂ) * torusChar (pnatToQPos (p : ℕ+)) μ

@[simp] theorem polarPrimeSeq_apply (r : Nat.Primes → ℝ) (μ : PrimeTorus) (p : Nat.Primes) :
    polarPrimeSeq r μ p = (r p : ℂ) * torusChar (pnatToQPos (p : ℕ+)) μ := by rfl

theorem isPrimeWeightedL2_polarPrimeSeq_iff (σ : ℝ) (r : Nat.Primes → ℝ) (μ : PrimeTorus) :
    IsPrimeWeightedL2 σ (polarPrimeSeq r μ) ↔
      Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * σ) * r p ^ 2) := by
  rw [isPrimeWeightedL2_iff]; exact summable_congr fun p ↦ by
    rw [polarPrimeSeq_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_torusChar_apply, mul_one, sq_abs]

@[simp] theorem primeWeightedNormSq_polarPrimeSeq (σ : ℝ) (r : Nat.Primes → ℝ) (μ : PrimeTorus) :
    primeWeightedNormSq σ (polarPrimeSeq r μ) =
      ∑' p : Nat.Primes, (p : ℝ) ^ (-2 * σ) * r p ^ 2 := by
  rw [primeWeightedNormSq_def]; exact tsum_congr fun p ↦ by
    rw [polarPrimeSeq_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_torusChar_apply, mul_one, sq_abs]

private lemma torusChar_prod_primes (F : Finset Nat.Primes) (f : Nat.Primes → QPos)
    (μ : PrimeTorus) :
    torusChar (∏ p ∈ F, f p) μ = ∏ p ∈ F, torusChar (f p) μ := by
  induction F using Finset.induction_on with
  | empty => simp [torusChar_one]
  | @insert p s hp ih =>
      rw [Finset.prod_insert hp, Finset.prod_insert hp, torusChar_mul, ContinuousMap.mul_apply,
        ih]

private lemma torusChar_pow (w : QPos) (n : ℕ) (μ : PrimeTorus) :
    torusChar (w ^ n) μ = torusChar w μ ^ n := by
  induction n with
  | zero => simp [torusChar_one]
  | succ n ih => rw [pow_succ, pow_succ, torusChar_mul, ContinuousMap.mul_apply, ih]

theorem pnatPrimeProd_polarPrimeSeq (r : Nat.Primes → ℝ) (μ : PrimeTorus) (k : ℕ+) :
    pnatPrimeProd (polarPrimeSeq r μ) k =
      (pnatRealPrimeProd r k : ℂ) * torusChar (pnatToQPos k) μ := by
  rw [show polarPrimeSeq r μ = fun p ↦ (r p : ℂ) * torusChar (pnatToQPos (p : ℕ+)) μ from rfl,
    pnatPrimeProd_mul_weights, pnatPrimeProd_ofReal]; congr 1; rw [pnatPrimeProd_def]
  have hk : k = ∏ p ∈ primeFactorFinset k, (p : ℕ+) ^ primeExp p k :=
    (prod_primeExp_eq_self k).symm
  conv_rhs => rw [hk, map_prod, torusChar_prod_primes]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [map_pow, torusChar_pow]

/-- Polar generalized nonlocal coherent state $|s, \vec{r}, \vec{\mu}\rangle$. -/
def polarNcs (s : ℂ) (r : Nat.Primes → ℝ) (μ : PrimeTorus) : BosonFock :=
  genNcs s (polarPrimeSeq r μ)

theorem polarNcs_def (s : ℂ) (r : Nat.Primes → ℝ) (μ : PrimeTorus) :
    polarNcs s r μ = genNcs s (polarPrimeSeq r μ) := by rfl

@[simp] theorem polarNcs_apply {s : ℂ} {r : Nat.Primes → ℝ} {μ : PrimeTorus}
    (hr : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * r p ^ 2)) (k : ℕ+) :
    polarNcs s r μ k =
      (Real.exp (-(∑' p : Nat.Primes, (p : ℝ) ^ (-2 * s.re) * r p ^ 2) / 2) : ℂ) *
        ((k : ℂ) ^ (-s) / (factWeight k : ℂ)) *
        (pnatRealPrimeProd r k : ℂ) * torusChar (pnatToQPos k) μ := by
  have hz := (isPrimeWeightedL2_polarPrimeSeq_iff s.re r μ).mpr hr
  rw [polarNcs_def, genNcs_apply hz k, primeWeightedNormSq_polarPrimeSeq,
    pnatPrimeProd_polarPrimeSeq]; ring

theorem polarNcs_one {s : ℂ} (hs : 1 / 2 < s.re) (μ : PrimeTorus) :
    polarNcs s 1 μ = phaseUnitary μ (ncs s) := by
  have hr : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * (1 : Nat.Primes → ℝ) p ^ 2) :=
    ((isPrimeWeightedL2_one_iff s.re).mpr hs).congr fun _ ↦ by simp
  ext k; rw [polarNcs_apply hr k, phaseUnitary_apply, ncs_apply hs k,
    show pnatRealPrimeProd (1 : Nat.Primes → ℝ) k = pnatRealPrimeProd (fun _ ↦ 1) k from rfl,
    pnatRealPrimeProd_const_one, Complex.ofReal_one, mul_one]
  have hsum : ∑' p : Nat.Primes, (p : ℝ) ^ (-2 * s.re) * (1 : Nat.Primes → ℝ) p ^ 2 =
      Real.primeZeta (2 * s.re) := by
    rw [Real.primeZeta_def]; exact tsum_congr fun _ ↦ by simp
  rw [hsum]; ring

private lemma norm_genNcsUnnorm_apply_sq {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (k : ℕ+) :
    ‖genNcsUnnorm s z k‖ ^ 2 =
      ((k : ℝ) ^ (-2 * s.re) / (pnatFactSq k : ℝ)) *
        pnatRealPrimeProd (fun p ↦ ‖z p‖ ^ 2) k := by
  have hk : 0 < (k : ℝ) := Nat.cast_pos.mpr k.pos
  rw [genNcsUnnorm_apply hz k, norm_mul, norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hk, Complex.neg_re, Complex.norm_real,
    Real.norm_of_nonneg (factWeight_pos k).le, mul_pow, div_pow, ← pnatFactSq_cast_real,
    ← Real.rpow_natCast ((k : ℝ) ^ (-s.re)) 2, ← Real.rpow_mul hk.le, norm_pnatPrimeProd,
    pnatRealPrimeProd_def, pnatRealPrimeProd_def, finset_prod_sq_eq]
  congr 1; · congr 2; push_cast; ring
  · exact Finset.prod_congr rfl fun _ _ ↦ by rw [pow_mul]

private lemma pmap_apply_congr' {T₁ T₂ : BosonFock →ₗ.[ℂ] BosonFock} (hT : T₁ = T₂)
    {v₁ v₂ : BosonFock} (hv : v₁ = v₂) (h₁ : v₁ ∈ T₁.domain) (h₂ : v₂ ∈ T₂.domain) :
    T₁ ⟨v₁, h₁⟩ = T₂ ⟨v₂, h₂⟩ := by subst hT hv; rfl

theorem genNcsUnnorm_mem_annihilNatDomain {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (n : ℕ+) : genNcsUnnorm s z ∈ annihilNatDomain n := by
  rw [mem_annihilNatDomain_iff]
  refine ((summable_weighted_rpow_neg_div_pnatFactSq
    ((isPrimeWeightedL2_iff s.re z).mp hz)).mul_left
    ((n : ℝ) ^ (-2 * s.re) * pnatRealPrimeProd (fun p ↦ ‖z p‖ ^ 2) n)).congr fun k ↦ ?_
  rw [norm_genNcsUnnorm_apply_sq hz (k * n), pnatFactSq_cast_real (k * n),
    pnatFactSq_cast_real k, PNat.mul_coe, Nat.cast_mul,
    Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), pnatRealPrimeProd_mul]
  field_simp [factWeight_ne_zero (k * n), factWeight_ne_zero k]

theorem annihilNat_genNcsUnnorm {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (n : ℕ+) :
    annihilNat n ⟨genNcsUnnorm s z, genNcsUnnorm_mem_annihilNatDomain hz n⟩ =
      ((n : ℂ) ^ (-s) * pnatPrimeProd z n) • genNcsUnnorm s z := by
  ext k; erw [annihilNat_apply]; rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  change ((factWeight (k * n) / factWeight k : ℝ) : ℂ) * genNcsUnnorm s z (k * n) =
    ((n : ℂ) ^ (-s) * pnatPrimeProd z n) * genNcsUnnorm s z k
  rw [genNcsUnnorm_apply hz (k * n), genNcsUnnorm_apply hz k, Complex.ofReal_div, PNat.mul_coe,
    Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), pnatPrimeProd_mul]
  field_simp [Complex.ofReal_ne_zero.mpr (factWeight_ne_zero (k * n)),
    Complex.ofReal_ne_zero.mpr (factWeight_ne_zero k)]

theorem genNcs_mem_annihilNatDomain {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (n : ℕ+) : genNcs s z ∈ annihilNatDomain n :=
  (annihilNatDomain n).smul_mem _ (genNcsUnnorm_mem_annihilNatDomain hz n)

/-- Simultaneous composite eigenstate equation
$\hat{a}_n |s, \vec{z}\rangle = n^{-s} \prod_{p \mid n} z_p^{a_p(n)} |s, \vec{z}\rangle$. -/
theorem annihilNat_genNcs {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (n : ℕ+) :
    annihilNat n ⟨genNcs s z, genNcs_mem_annihilNatDomain hz n⟩ =
      ((n : ℂ) ^ (-s) * pnatPrimeProd z n) • genNcs s z := by
  have hsmul : (⟨genNcs s z, genNcs_mem_annihilNatDomain hz n⟩ : (annihilNat n).domain) =
      (Real.exp (-primeWeightedNormSq s.re z / 2) : ℂ) •
        ⟨genNcsUnnorm s z, genNcsUnnorm_mem_annihilNatDomain hz n⟩ := Subtype.ext (genNcs_def s z)
  erw [hsmul, LinearPMap.map_smul, annihilNat_genNcsUnnorm hz n]
  rw [smul_comm, ← genNcs_def]

theorem genNcs_mem_siteDomain {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) : genNcs s z ∈ siteDomain p := by
  have h := genNcs_mem_annihilNatDomain hz (p : ℕ+)
  rwa [← annihilNat_domain, annihilNat_prime p, annihilSite_domain] at h

/-- Prime-site eigenstate equation
$\hat{a}_p |s, \vec{z}\rangle = p^{-s} z_p |s, \vec{z}\rangle$. -/
theorem annihilSite_genNcs {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) :
    annihilSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩ =
      ((p : ℂ) ^ (-s) * z p) • genNcs s z := by
  have h := (pmap_apply_congr' (annihilNat_prime p).symm rfl
    (annihilSite_domain p ▸ genNcs_mem_siteDomain hz p)
    (genNcs_mem_annihilNatDomain hz (p : ℕ+))).trans (annihilNat_genNcs hz (p : ℕ+))
  rwa [pnatPrimeProd_prime, Nat.Primes.coe_pnat_nat] at h

private lemma norm_sq_sectorProj_genNcs {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (n : ℕ) :
    ‖sectorProj n (genNcs s z)‖ ^ 2 =
      Real.exp (-primeWeightedNormSq s.re z) *
        primeWeightedNormSq s.re z ^ n / (n.factorial : ℝ) := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (sectorProj n (genNcs s z))
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  have hterm : (fun k : ℕ+ ↦ ‖sectorProj n (genNcs s z) k‖ ^ 2) = fun k : ℕ+ ↦
      Real.exp (-primeWeightedNormSq s.re z) * (if primeOmega k = n then
        ((k : ℝ) ^ (-2 * s.re) / (pnatFactSq k : ℝ)) *
          pnatRealPrimeProd (fun p ↦ ‖z p‖ ^ 2) k else 0) := by
    ext k; rw [sectorProj_apply]; split_ifs with hk; swap; · simp
    rw [genNcs_def, lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul,
      norm_genNcsUnnorm_apply_sq hz k]; congr 2; ring
  have hg : Summable (fun p : Nat.Primes ↦ ‖(p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2‖) :=
    ((isPrimeWeightedL2_iff s.re z).mp hz).congr fun _ ↦
      (Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (sq_nonneg _))).symm
  have hsec := tsum_sector_eulerCoeffReal hg n
  have heul : ∀ k : ℕ+,
      eulerCoeffReal (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2) k =
        ((k : ℝ) ^ (-2 * s.re) / (pnatFactSq k : ℝ)) *
          pnatRealPrimeProd (fun p ↦ ‖z p‖ ^ 2) k := fun k ↦ by
    have hk := rpow_neg_mul_pnatRealPrimeProd (2 * s.re) (fun p ↦ ‖z p‖ ^ 2) k
    have hneg : (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2) =
        fun p : Nat.Primes ↦ (p : ℝ) ^ (-(2 * s.re)) * ‖z p‖ ^ 2 :=
      funext fun _ ↦ by ring_nf
    rw [eulerCoeffReal_eq_div, hneg, ← hk, div_mul_eq_mul_div]; ring_nf
  simp_rw [heul] at hsec
  rw [h, hterm, tsum_mul_left, hsec, ← primeWeightedNormSq_def, mul_div_assoc]

theorem genNcs_mem_totalNumberDomain {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) : genNcs s z ∈ totalNumberDomain := by
  rw [mem_totalNumberDomain_iff_summable_sectorProj]
  set x : ℝ := primeWeightedNormSq s.re z
  have hx : 0 ≤ x := primeWeightedNormSq_nonneg s.re z
  simp_rw [norm_sq_sectorProj_genNcs hz]; rw [← summable_nat_add_iff 2]
  have hexp : Summable (fun m : ℕ ↦
      (2 * Real.exp (-x) * x ^ 2) * (x ^ m / (m.factorial : ℝ))) := by
    rw [Real.exp_eq_exp_ℝ] at *
    exact (NormedSpace.expSeries_div_hasSum_exp x).summable.mul_left _
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) hexp
  have hdiv : ((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) ≤ 2 :=
    (div_le_iff₀ (by positivity)).mpr (by push_cast; nlinarith)
  have hfact : ((m + 2).factorial : ℝ) =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
    rw [Nat.factorial_succ (m + 1), Nat.factorial_succ m]; push_cast; ring
  have hrew : ((m + 2 : ℕ) : ℝ) ^ 2 * (Real.exp (-x) * x ^ (m + 2) / ((m + 2).factorial : ℝ)) =
      (Real.exp (-x) * x ^ 2 * (x ^ m / (m.factorial : ℝ))) *
        (((m + 2 : ℕ) : ℝ) ^ 2 / (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
    rw [pow_add, hfact]; ring
  rw [hrew]; linarith [mul_le_mul_of_nonneg_left hdiv
    (by positivity : 0 ≤ Real.exp (-x) * x ^ 2 * (x ^ m / (m.factorial : ℝ)))]

theorem genNcs_mem_siteNumberDomain {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) : genNcs s z ∈ siteNumberDomain p := by
  rw [mem_siteNumberDomain_iff]
  exact ((mem_totalNumberDomain_iff (genNcs s z)).mp
    (genNcs_mem_totalNumberDomain hz)).of_nonneg_of_le (fun _ ↦ by positivity)
    fun k ↦ by gcongr; exact primeExp_le_primeOmega p k

/-- Expected site particle number
$\langle s, \vec{z} | \hat{N}_p | s, \vec{z}\rangle = p^{-2\sigma} |z_p|^2$. -/
theorem inner_genNcs_siteNumberOp {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) (p : Nat.Primes) :
    ⟪genNcs s z, siteNumberOp p ⟨genNcs s z,
        (siteNumberOp_domain p).symm ▸ genNcs_mem_siteNumberDomain hz p⟩⟫_ℂ =
      (((p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2 : ℝ) : ℂ) := by
  rw [lp.inner_eq_tsum]
  have hterm : (fun k : ℕ+ ↦ ⟪genNcs s z k, (siteNumberOp p ⟨genNcs s z,
        (siteNumberOp_domain p).symm ▸ genNcs_mem_siteNumberDomain hz p⟩) k⟫_ℂ) =
      fun k : ℕ+ ↦ ((‖genNcs s z k‖ ^ 2 * (primeExp p k : ℝ) : ℝ) : ℂ) := by
    ext k; rw [RCLike.inner_apply, starRingEnd_apply]
    have hsite : (siteNumberOp p ⟨genNcs s z,
        (siteNumberOp_domain p).symm ▸ genNcs_mem_siteNumberDomain hz p⟩ : BosonFock) k =
        (primeExp p k : ℂ) * genNcs s z k :=
      MeasureTheory.lpDiagonalOp_apply (fun k : ℕ+ ↦ (primeExp p k : ℂ))
        ⟨genNcs s z, (siteNumberOp_domain p).symm ▸ genNcs_mem_siteNumberDomain hz p⟩ k
    rw [hsite, mul_assoc, mul_comm (genNcs s z k), conj_mul_eq_ofReal_norm_sq]
    push_cast; ring
  rw [hterm, ← Complex.ofReal_tsum,
    ← norm_sq_annihilSite p ⟨genNcs s z, genNcs_mem_siteDomain hz p⟩]
  erw [annihilSite_genNcs hz p]; rw [norm_smul, norm_genNcs hz, mul_one, norm_cpow_neg_mul_sq]

/-- Expected total particle number
$\langle s, \vec{z} | \hat{N} | s, \vec{z}\rangle = \|\vec{z}\|_\sigma^2$. -/
theorem inner_genNcs_totalNumberOp {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : IsPrimeWeightedL2 s.re z) :
    ⟪genNcs s z, totalNumberOp ⟨genNcs s z,
        totalNumberOp_domain.symm ▸ genNcs_mem_totalNumberDomain hz⟩⟫_ℂ =
      (primeWeightedNormSq s.re z : ℂ) := by
  have hmem := genNcs_mem_totalNumberDomain hz
  have hsqrt := (mem_numberSqrtDomain_iff (genNcs s z)).mp
    (totalNumberDomain_le_numberSqrtDomain hmem)
  rw [lp.inner_eq_tsum]
  have hterm : (fun k : ℕ+ ↦ ⟪genNcs s z k,
        (totalNumberOp ⟨genNcs s z, totalNumberOp_domain.symm ▸ hmem⟩) k⟫_ℂ) =
      fun k : ℕ+ ↦ ((‖genNcs s z k‖ ^ 2 * (primeOmega k : ℝ) : ℝ) : ℂ) := by
    ext k; rw [RCLike.inner_apply, starRingEnd_apply]
    have htot : (totalNumberOp ⟨genNcs s z, totalNumberOp_domain.symm ▸ hmem⟩ : BosonFock) k =
        (primeOmega k : ℂ) * genNcs s z k :=
      MeasureTheory.lpDiagonalOp_apply (fun k : ℕ+ ↦ (primeOmega k : ℂ))
        ⟨genNcs s z, totalNumberOp_domain.symm ▸ hmem⟩ k
    rw [htot, mul_assoc, mul_comm (genNcs s z k), conj_mul_eq_ofReal_norm_sq]
    push_cast; ring
  rw [hterm, ← Complex.ofReal_tsum]; congr 1
  have hfib := hsqrt.hasSum.tsum_fiberwise primeOmega
  have hsec : ∀ n : ℕ, (∑' k : primeOmega ⁻¹' {n}, ‖genNcs s z (k : ℕ+)‖ ^ 2 *
      (primeOmega (k : ℕ+) : ℝ)) = (n : ℝ) * ‖sectorProj n (genNcs s z)‖ ^ 2 := fun n ↦ by
    have hsub : (fun k : primeOmega ⁻¹' {n} ↦ ‖genNcs s z (k : ℕ+)‖ ^ 2 *
        (primeOmega (k : ℕ+) : ℝ)) =
        fun k : primeOmega ⁻¹' {n} ↦ (n : ℝ) * ‖genNcs s z k.1‖ ^ 2 := funext fun ⟨k, hk⟩ ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk; rw [hk]; ring
    rw [hsub, tsum_mul_left,
      _root_.tsum_subtype (primeOmega ⁻¹' {n}) (fun k ↦ ‖genNcs s z k‖ ^ 2)]
    have hnorm := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      (sectorProj n (genNcs s z))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hnorm
    rw [hnorm]; congr 1; refine tsum_congr fun k ↦ ?_
    rw [sectorProj_apply]; split_ifs with hk <;> simp [Set.indicator, hk]
  simp_rw [hsec, norm_sq_sectorProj_genNcs hz] at hfib
  set x : ℝ := primeWeightedNormSq s.re z
  have hexp : HasSum (fun m : ℕ ↦ x ^ m / (m.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
  have hshift : HasSum (fun n : ℕ ↦ (n : ℝ) * (Real.exp (-x) * x ^ n / (n.factorial : ℝ)))
      (Real.exp (-x) * x * Real.exp x) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
    have hcongr : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) *
        (Real.exp (-x) * x ^ (m + 1) / ((m + 1).factorial : ℝ))) =
        fun m : ℕ ↦ (Real.exp (-x) * x) * (x ^ m / (m.factorial : ℝ)) := by
      ext m; rw [Nat.factorial_succ, pow_succ]; push_cast
      field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]
    simpa only [hcongr, mul_assoc] using hexp.mul_left (Real.exp (-x) * x)
  rw [← hfib.tsum_eq, hshift.tsum_eq, mul_right_comm, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]

/-! ### Corollary 2: Full-plane spectrum of $\hat{a}_n$ for $n \ge 2$ and $n = 1$ discrepancy -/

/-- For every $n \ge 2$, the point spectrum of $\hat{a}_n$ is $\mathbb{C}$. -/
theorem pointSpectrum_annihilNat_eq_univ {n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    (annihilNat n).pointSpectrum = Set.univ := by
  ext w; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩; rw [LinearPMap.mem_pointSpectrum_iff]
  by_cases hw : w = 0
  · subst hw; refine ⟨⟨ket 1, annihilNat_domain n ▸ ket_mem_annihilNatDomain n 1⟩, ?_, ?_⟩
    · intro h0; have := congrArg norm h0; simp at this
    · erw [annihilNat_ket n 1]
      have hndvd : ¬ n ∣ 1 := fun ⟨k, hk⟩ ↦ by
        have hk' := congrArg PNat.val hk; simp at hk'; nlinarith [k.pos, hn]
      rw [dite_eq_right hndvd, zero_smul]
  · let p : Nat.Primes := ⟨(n : ℕ).minFac, Nat.minFac_prime (by omega)⟩
    have hpn : (p : ℕ+) ∣ n := PNat.dvd_iff.mpr (Nat.minFac_dvd (n : ℕ))
    let a : ℕ := primeExp p n
    have ha_pos : 0 < a := primeExp_pos_of_dvd hpn
    let z : Nat.Primes → ℂ := fun q ↦ if q = p then (w * (n : ℂ)) ^ ((1 : ℂ) / (a : ℂ)) else 1
    have hz : IsPrimeWeightedL2 (1 : ℂ).re z :=
      isPrimeWeightedL2_of_eq_outside_finset (F := {p})
        ((isPrimeWeightedL2_one_iff 1).mpr (by norm_num)) fun q hq ↦ by
          rw [Finset.mem_singleton] at hq; simp [z, hq]
    refine ⟨⟨genNcs 1 z, annihilNat_domain n ▸ genNcs_mem_annihilNatDomain hz n⟩, ?_, ?_⟩
    · intro h0; have := congrArg norm h0
      rw [norm_genNcs hz, norm_zero] at this; exact one_ne_zero this
    · change annihilNat n ⟨genNcs 1 z, genNcs_mem_annihilNatDomain hz n⟩ = w • genNcs 1 z
      rw [annihilNat_genNcs hz n]; congr 1
      have hwn : w * (n : ℂ) ≠ 0 := mul_ne_zero hw (Nat.cast_ne_zero.mpr n.ne_zero)
      have ha_ne : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha_pos.ne'
      have hzp : z p ^ a = w * (n : ℂ) := by
        simp only [z, ↓reduceIte, Complex.cpow_def_of_ne_zero hwn, ← Complex.exp_nat_mul]
        rw [show (a : ℂ) * (Complex.log (w * (n : ℂ)) * ((1 : ℂ) / (a : ℂ))) =
          Complex.log (w * (n : ℂ)) by field_simp [ha_ne], Complex.exp_log hwn]
      have hprod : pnatPrimeProd z n = w * (n : ℂ) := by
        rw [pnatPrimeProd_def, Finset.prod_eq_single p (fun q _ hqp ↦ by simp [z, hqp])
          (fun hp_not ↦ False.elim (hp_not (mem_primeFactorFinset_iff.mpr hpn)))]
        exact hzp
      rw [hprod, Complex.cpow_neg_one]; field_simp [Nat.cast_ne_zero.mpr n.ne_zero]

/-- Corollary 2: for $n \ge 2$, $\sigma(\hat{a}_n) = \mathbb{C}$. -/
theorem spectrum_annihilNat_eq_univ {n : ℕ+} (hn : 2 ≤ (n : ℕ)) :
    (annihilNat n).spectrum = Set.univ :=
  Set.eq_univ_of_univ_subset ((pointSpectrum_annihilNat_eq_univ hn).symm.trans_subset
    (LinearPMap.pointSpectrum_subset_spectrum (annihilNat n)))

/-- Discrepancy witness for Corollary 2 at $n = 1$: $\sigma_p(\hat{a}_1) = \{1\}$. -/
theorem pointSpectrum_annihilNat_one : (annihilNat 1).pointSpectrum = {1} := by
  ext z; rw [LinearPMap.mem_pointSpectrum_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨x, hx0, hTx⟩
    have hid : annihilNat 1 x = (x : BosonFock) :=
      pmap_apply_congr' annihilNat_one rfl x.2 (by simp)
    have hsub : (1 - z) • (x : BosonFock) = 0 := by
      rw [sub_smul, one_smul, ← hTx, hid, sub_self]
    exact (smul_eq_zero.mp hsub).elim (fun hz ↦ (sub_eq_zero.mp hz).symm)
      fun h0 ↦ False.elim (hx0 h0)
  · rintro rfl
    refine ⟨⟨ket 1, annihilNat_domain 1 ▸ ket_mem_annihilNatDomain 1 1⟩,
      fun h0 ↦ by have := congrArg norm h0; simp at this, ?_⟩
    simpa using pmap_apply_congr' annihilNat_one rfl
      (annihilNat_domain 1 ▸ ket_mem_annihilNatDomain 1 1) (by simp)

/-- Discrepancy witness for Corollary 2 at $n = 1$: $\sigma(\hat{a}_1) = \{1\} \ne \mathbb{C}$. -/
theorem spectrum_annihilNat_one : (annihilNat 1).spectrum = {1} := by
  ext z; rw [Set.mem_singleton_iff]; constructor
  · intro hz; by_contra hne
    have hne' : z - 1 ≠ 0 := sub_ne_zero.mpr hne
    let R : BosonFock →L[ℂ] BosonFock := (z - 1)⁻¹ • ContinuousLinearMap.id ℂ BosonFock
    have hdom : (annihilNat 1).domain = ⊤ := by rw [annihilNat_one]; rfl
    have hres : (annihilNat 1).IsResolventAt z R :=
      { mem_domain := fun y ↦ hdom ▸ trivial
        smul_sub_apply := fun y ↦ by
          have hid : annihilNat 1 ⟨R y, hdom ▸ trivial⟩ = R y :=
            pmap_apply_congr' annihilNat_one rfl _ (by simp)
          rw [hid]; change z • ((z - 1)⁻¹ • y) - (z - 1)⁻¹ • y = y
          rw [smul_smul, ← sub_smul, show z * (z - 1)⁻¹ - (z - 1)⁻¹ = (z - 1) * (z - 1)⁻¹ by ring,
            mul_inv_cancel₀ hne', one_smul]
        apply_smul_sub := fun x ↦ by
          have hid : annihilNat 1 x = (x : BosonFock) :=
            pmap_apply_congr' annihilNat_one rfl x.2 (by simp)
          rw [hid]
          change (z - 1)⁻¹ • (z • (x : BosonFock) - (x : BosonFock)) = (x : BosonFock)
          nth_rw 2 [← one_smul ℂ (x : BosonFock)]
          rw [← sub_smul, smul_smul, inv_mul_cancel₀ hne', one_smul] }
    exact (LinearPMap.mem_spectrum_iff _ _).mp hz hres.mem_resolventSet
  · rintro rfl; exact LinearPMap.pointSpectrum_subset_spectrum _
      (pointSpectrum_annihilNat_one.symm ▸ rfl)

theorem zero_notMem_spectrum_annihilNat_one : (0 : ℂ) ∉ (annihilNat 1).spectrum := by
  rw [spectrum_annihilNat_one]; simp

end Papers.arxiv_2412_05991

end
