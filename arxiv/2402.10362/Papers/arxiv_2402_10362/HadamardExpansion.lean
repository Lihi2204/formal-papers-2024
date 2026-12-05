module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10362.ErrorOperator
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Exact Hadamard Nested-Commutator Expansions and Unprojected Error Bounds

This module proves the exact norm-convergent Hadamard nested-commutator expansions of the
product-formula generator `\mathcal{F}(s)`, error operator `\mathcal{E}(s) = \mathcal{F}(s) - H`,
and interaction-picture error operator `\mathcal{E}^I(s) = e^{iHs}\mathcal{E}(s)e^{-iHs}`
(Supplemental Material Eqs. (14)–(15), (17)), together with the unprojected order-`p` error bounds
(Section I Eq. (2), Supplemental Material Eqs. (16), (32)):

## Main results

- `generator_hasSum_generatorCoeff`: `\mathcal{F}(s) = \sum_{n=0}^{\infty} (-is)^n \mathcal{F}_n`.
- `errorOp_hasSum_of_isOrder`: `\mathcal{E}(s) = \sum_{j=0}^{\infty} (-is)^{p+j} \mathcal{F}_{p+j}`.
- `interactionErrorOp_hasSum_of_isOrder`:
  `\mathcal{E}^I(s) = \sum_{d=0}^{\infty} (-is)^{p+d} \mathcal{E}^I_{p+d}`.
- `norm_generatorCoeff_le`, `norm_generator_tail_le`: norm bounds on `\mathcal{F}_n` and tails.
- `norm_errorOp_le_of_isOrder`, `norm_eval_sub_timeEvolution_order_bound`: full-space error bounds.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped Nat
open intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Exact Hadamard Nested-Commutator Expansions -/

section HadamardExpansions

/-- Antidiagonal index equivalence `(Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ`. -/
private def antidiagSigmaEquiv : (Σ n : ℕ, Fin (n + 1)) ≃ ℕ × ℕ where
  toFun x := (x.2.val, x.1 - x.2.val)
  invFun p := ⟨p.1 + p.2, ⟨p.1, by omega⟩⟩
  left_inv x := by
    rcases x with ⟨n, ⟨k, hk⟩⟩
    have hn : k + (n - k) = n := by omega
    refine Sigma.ext hn ?_
    exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext <;> simp

/-- Reindexing an absolutely summable double series over `ℕ × ℕ` into its antidiagonal sum. -/
private theorem hasSum_antidiagonal_of_summable_norm {F : Type*} [NormedAddCommGroup F]
    [CompleteSpace F] (f : ℕ → ℕ → F)
    (hnorm : Summable fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) :
    HasSum (fun n : ℕ ↦ ∑ k : Fin (n + 1), f k.val (n - k.val))
      (∑' k : ℕ, ∑' j : ℕ, f k j) := by
  have hprod : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := hnorm.of_norm
  have hrow : ∀ k : ℕ, Summable fun j : ℕ ↦ f k j := fun k ↦
    (hnorm.comp_injective (Prod.mk_right_injective k)).of_norm
  have htsum : (∑' p : ℕ × ℕ, f p.1 p.2) = ∑' k : ℕ, ∑' j : ℕ, f k j := hprod.tsum_prod' hrow
  have hsigma : Summable (fun x : Σ n : ℕ, Fin (n + 1) ↦ f x.2.val (x.1 - x.2.val)) :=
    (antidiagSigmaEquiv.summable_iff).mpr hprod
  have heq : (∑' x : Σ n : ℕ, Fin (n + 1), f x.2.val (x.1 - x.2.val)) =
      ∑' p : ℕ × ℕ, f p.1 p.2 :=
    antidiagSigmaEquiv.tsum_eq (fun p : ℕ × ℕ ↦ f p.1 p.2)
  have hhas : HasSum (fun n : ℕ ↦ ∑' k : Fin (n + 1), f k.val (n - k.val))
      (∑' x : Σ n : ℕ, Fin (n + 1), f x.2.val (x.1 - x.2.val)) :=
    hsigma.hasSum.sigma fun n ↦
      (hasSum_fintype (fun k : Fin (n + 1) ↦ f k.val (n - k.val))).tsum_eq ▸
        hasSum_fintype (fun k : Fin (n + 1) ↦ f k.val (n - k.val))
  rw [heq, htsum] at hhas
  exact hhas.congr_fun fun n ↦ (tsum_fintype _).symm

/-- Coarse upper bound on `‖nestedCommFin H.groupOp seq m‖` valid for all `n ≥ 0`. -/
private theorem norm_nestedCommFin_coarse (H : LocalHamiltonian E V) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (seq : Fin n → Fin H.M) (m : Fin H.M),
      ‖nestedCommFin H.groupOp seq m‖ ≤ (2 * B) ^ n * B := by
  let B : ℝ := ∑ m : Fin H.M, ‖H.groupOp m‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hle : ∀ m : Fin H.M, ‖H.groupOp m‖ ≤ B := fun m ↦
    Finset.single_le_sum (f := fun m' : Fin H.M ↦ ‖H.groupOp m'‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ m)
  refine ⟨B, hB, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro seq m
    simpa [nestedCommFin_zero] using hle m
  | succ n ih =>
    intro seq m
    rw [nestedCommFin_succ]
    calc ‖opComm (H.groupOp (seq 0)) (nestedCommFin H.groupOp (fun i ↦ seq i.succ) m)‖
        ≤ 2 * ‖H.groupOp (seq 0)‖ * ‖nestedCommFin H.groupOp (fun i ↦ seq i.succ) m‖ :=
          norm_opComm_le _ _
      _ ≤ 2 * B * ((2 * B) ^ n * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hle (seq 0)) (by positivity))
            (ih (fun i ↦ seq i.succ) m) (norm_nonneg _) (by positivity)
      _ = (2 * B) ^ (n + 1) * B := by rw [pow_succ']; ring

private theorem nestedCommFin_cast {M : ℕ} {A : Type*} [Ring A] (f : Fin M → A)
    {a b : ℕ} (h : a = b) (s : Fin b → Fin M) (m : Fin M) :
    nestedCommFin f (s ∘ Fin.cast h) m = nestedCommFin f s m := by
  subst h
  rfl

/-- Prepending a prefix `pref` via `splitConcat` equals `nestedCommOp (f ∘ pref)` applied to
the suffix nested commutator. -/
private theorem nestedCommFin_splitConcat {M : ℕ} {A : Type*} [Ring A] (f : Fin M → A)
    {n k : ℕ} (hk : k ≤ n) (pref : Fin k → Fin M) (suff : Fin (n - k) → Fin M) (m : Fin M) :
    nestedCommFin f (splitConcat hk pref suff) m =
      nestedCommOp (f ∘ pref) (nestedCommFin f suff m) := by
  induction k generalizing n with
  | zero =>
    have heq : splitConcat hk pref suff = suff ∘ Fin.cast (Nat.sub_zero n).symm := by
      funext i
      rw [splitConcat_apply]
      simp
    simp only [nestedCommOp_zero]
    rw [heq, nestedCommFin_cast]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [nestedCommFin_succ, nestedCommOp_succ]
      have h0 : splitConcat hk pref suff 0 = pref 0 := by
        rw [splitConcat_apply]
        simp
      rw [h0, Function.comp_apply]
      congr 1
      let suff' : Fin (n - k) → Fin M := suff ∘ Fin.cast (Nat.succ_sub_succ_eq_sub n k).symm
      have htail : (fun i : Fin n ↦ splitConcat hk pref suff i.succ) =
          splitConcat (Nat.le_of_succ_le_succ hk) (fun j ↦ pref j.succ) suff' := by
        funext i
        rw [splitConcat_apply, splitConcat_apply]
        simp only [Fin.val_succ]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · simp only [suff', Function.comp_apply, Fin.cast]
          congr 1
          exact Fin.ext (by dsimp; omega)
      rw [htail, ih (Nat.le_of_succ_le_succ hk) (fun j ↦ pref j.succ) suff',
        nestedCommFin_cast f (Nat.succ_sub_succ_eq_sub n k).symm suff m]
      rfl

/-- Iterated commutator with a single group `H_{m₀}` corresponds to prepending constant `m₀`. -/
private theorem iteratedComm_nestedCommFin {M : ℕ} {A : Type*} [Ring A] (f : Fin M → A)
    (m₀ : Fin M) {n k : ℕ} (hk : k ≤ n) (suff : Fin (n - k) → Fin M) (m : Fin M) :
    iteratedComm (f m₀) k (nestedCommFin f suff m) =
      nestedCommFin f (splitConcat hk (fun _ ↦ m₀) suff) m := by
  rw [nestedCommFin_splitConcat]
  have hconst : ∀ (j : ℕ) (X : A),
      iteratedComm (f m₀) j X = nestedCommOp (f ∘ fun _ : Fin j ↦ m₀) X := by
    intro j X
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedComm_succ, nestedCommOp_succ, Function.comp_apply]
      exact congrArg (opComm (f m₀)) ih
  exact hconst k (nestedCommFin f suff m)

/-- Iterated commutator with `H.totalOp = ∑ H_m` expands as the sum over all `Fin r → Fin H.M`
of `nestedCommOp (H.groupOp ∘ pref)`. -/
private theorem iteratedComm_totalOp_eq_sum (H : LocalHamiltonian E V) (r : ℕ) (X : E →L[ℂ] E) :
    iteratedComm H.totalOp r X =
      ∑ pref : Fin r → Fin H.M, nestedCommOp (H.groupOp ∘ pref) X := by
  induction r with
  | zero =>
    simp
  | succ r ih =>
    rw [iteratedComm_succ, ih, H.totalOp_eq, opComm_sum_left]
    simp_rw [opComm_sum_right]
    have hsum : (∑ m : Fin H.M, ∑ pref : Fin r → Fin H.M,
          opComm (H.groupOp m) (nestedCommOp (H.groupOp ∘ pref) X)) =
        ∑ p : Fin H.M × (Fin r → Fin H.M),
          opComm (H.groupOp p.1) (nestedCommOp (H.groupOp ∘ p.2) X) :=
      (Fintype.sum_prod_type
        (fun p : Fin H.M × (Fin r → Fin H.M) ↦
          opComm (H.groupOp p.1) (nestedCommOp (H.groupOp ∘ p.2) X))).symm
    rw [hsum]
    let e : (Fin H.M × (Fin r → Fin H.M)) ≃ (Fin (r + 1) → Fin H.M) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun seq ↦ (seq 0, fun i ↦ seq i.succ)
        left_inv := fun p ↦ by
          ext
          · simp
          · simp
        right_inv := fun seq ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp }
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, nestedCommOp_succ, Function.comp_apply, Fin.cons_zero]
    rfl

/-- Bounded continuous linear map `X ↦ iteratedComm A k X` on `E →L[ℂ] E`. -/
private def adCLM (A : E →L[ℂ] E) (k : ℕ) : (E →L[ℂ] E) →L[ℂ] (E →L[ℂ] E) :=
  match k with
  | 0 => ContinuousLinearMap.id ℂ (E →L[ℂ] E)
  | k + 1 =>
    (((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)) A) -
      ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip A)).comp (adCLM A k)

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
private theorem adCLM_apply (A X : E →L[ℂ] E) (k : ℕ) :
    adCLM A k X = iteratedComm A k X := by
  induction k with
  | zero => simp [adCLM]
  | succ k ih =>
    simp [adCLM, ih, iteratedComm_succ, opComm_eq]

omit [FiniteDimensional ℂ E] in
/-- For self-adjoint `A` and real `t`, `star (exp ((-i t) • A)) = exp (-((-i t) • A))`. -/
private theorem star_exp_neg_I_smul {A : E →L[ℂ] E} (hA : IsSelfAdjoint A) (t : ℝ) :
    star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) =
      NormedSpace.exp (-((-Complex.I * (t : ℂ)) • A)) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  have hu := exp_neg_I_smul_mem_unitary hA t
  have h1 : star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) *
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) = 1 :=
    (Unitary.mem_iff.mp hu).1
  have hcomm : Commute ((-Complex.I * (t : ℂ)) • A) (-((-Complex.I * (t : ℂ)) • A)) :=
    (Commute.refl _).neg_right
  have h2 : NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) *
      NormedSpace.exp (-((-Complex.I * (t : ℂ)) • A)) = 1 := by
    rw [← NormedSpace.exp_add_of_commute hcomm, add_neg_cancel, NormedSpace.exp_zero]
  calc star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A))
      = star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) * 1 := (mul_one _).symm
    _ = star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) *
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A) *
            NormedSpace.exp (-((-Complex.I * (t : ℂ)) • A))) := by rw [h2]
    _ = (star (NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) *
          NormedSpace.exp ((-Complex.I * (t : ℂ)) • A)) *
          NormedSpace.exp (-((-Complex.I * (t : ℂ)) • A)) := (mul_assoc ..).symm
    _ = NormedSpace.exp (-((-Complex.I * (t : ℂ)) • A)) := by rw [h1, one_mul]

/-- Conjugation step: if `X(s)` has the Hadamard expansion with coefficients `c` (satisfying an
exponential `L^1` bound), then `exp(-i a s H_{m₀}) X(s) exp(i a s H_{m₀})` has the Hadamard
expansion with coefficients `prependExpCoeff a m₀ c`. -/
private theorem exp_conj_hadamard_step (H : LocalHamiltonian E V)
    (a : ℝ) (m₀ m : Fin H.M) (c : ∀ n, (Fin n → Fin H.M) → ℝ)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hc : ∀ n, ∑ seq : Fin n → Fin H.M, |c n seq| ≤ C * R ^ n / (n.factorial : ℝ))
    (s : ℝ) (X : E →L[ℂ] E)
    (hX : HasSum (fun n : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ n) •
        ∑ seq : Fin n → Fin H.M, (c n seq : ℂ) • nestedCommFin H.groupOp seq m) X) :
    HasSum (fun n : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ n) •
        ∑ seq : Fin n → Fin H.M,
          (ProductFormula.prependExpCoeff a m₀ c n seq : ℂ) • nestedCommFin H.groupOp seq m)
      (NormedSpace.exp ((-Complex.I * ((a * s : ℝ) : ℂ)) • H.groupOp m₀) * X *
        star (NormedSpace.exp ((-Complex.I * ((a * s : ℝ) : ℂ)) • H.groupOp m₀))) := by
  rw [star_exp_neg_I_smul (H.isSelfAdjoint_groupOp m₀) (a * s)]
  have hhad := exp_conj_hasSum_iteratedComm (H.groupOp m₀) X (-Complex.I * ((a * s : ℝ) : ℂ))
  have hhad' : HasSum (fun k : ℕ ↦ ((-Complex.I * ((a * s : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) •
        adCLM (H.groupOp m₀) k X)
      (NormedSpace.exp ((-Complex.I * ((a * s : ℝ) : ℂ)) • H.groupOp m₀) * X *
        NormedSpace.exp (-((-Complex.I * ((a * s : ℝ) : ℂ)) • H.groupOp m₀))) := by
    simpa [adCLM_apply, neg_smul] using hhad
  let term : ℕ → ℕ → E →L[ℂ] E := fun k j ↦
    ((-Complex.I * ((a * s : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) •
      adCLM (H.groupOp m₀) k (((-Complex.I * (s : ℂ)) ^ j) •
        ∑ τ : Fin j → Fin H.M, (c j τ : ℂ) • nestedCommFin H.groupOp τ m)
  obtain ⟨B, hB, hnc⟩ := norm_nestedCommFin_coarse H
  have hnorm_term : Summable fun p : ℕ × ℕ ↦ ‖term p.1 p.2‖ := by
    have hbound : ∀ p : ℕ × ℕ,
        ‖term p.1 p.2‖ ≤
          (((2 * ‖H.groupOp m₀‖ * (|a| * |s|)) ^ p.1 / (p.1.factorial : ℝ)) *
            (C * B * (2 * B * R * |s|) ^ p.2 / (p.2.factorial : ℝ))) := by
      intro ⟨k, j⟩
      simp only [term, adCLM_apply]
      have h1 : ‖((-Complex.I * ((a * s : ℝ) : ℂ)) ^ k / (k.factorial : ℂ))‖ =
          (|a| * |s|) ^ k / (k.factorial : ℝ) := by
        rw [norm_div, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_mul, Complex.norm_natCast]
      have h2 : ‖((-Complex.I * (s : ℂ)) ^ j)‖ = |s| ^ j := by
        rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
      have h3 : ‖∑ τ : Fin j → Fin H.M, (c j τ : ℂ) • nestedCommFin H.groupOp τ m‖ ≤
          (C * R ^ j / (j.factorial : ℝ)) * ((2 * B) ^ j * B) := by
        calc ‖∑ τ : Fin j → Fin H.M, (c j τ : ℂ) • nestedCommFin H.groupOp τ m‖
            ≤ ∑ τ : Fin j → Fin H.M, ‖(c j τ : ℂ) • nestedCommFin H.groupOp τ m‖ :=
              norm_sum_le _ _
          _ ≤ ∑ τ : Fin j → Fin H.M, |c j τ| * ((2 * B) ^ j * B) := by
              refine Finset.sum_le_sum fun τ _ ↦ ?_
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hnc j τ m) (abs_nonneg _)
          _ = (∑ τ : Fin j → Fin H.M, |c j τ|) * ((2 * B) ^ j * B) := (Finset.sum_mul ..).symm
          _ ≤ (C * R ^ j / (j.factorial : ℝ)) * ((2 * B) ^ j * B) :=
              mul_le_mul_of_nonneg_right (hc j) (by positivity)
      calc ‖((-Complex.I * ((a * s : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) •
              iteratedComm (H.groupOp m₀) k (((-Complex.I * (s : ℂ)) ^ j) •
                ∑ τ : Fin j → Fin H.M, (c j τ : ℂ) • nestedCommFin H.groupOp τ m)‖
          = ((|a| * |s|) ^ k / (k.factorial : ℝ)) *
              ‖iteratedComm (H.groupOp m₀) k (((-Complex.I * (s : ℂ)) ^ j) •
                ∑ τ : Fin j → Fin H.M, (c j τ : ℂ) • nestedCommFin H.groupOp τ m)‖ := by
            rw [norm_smul, h1]
        _ ≤ ((|a| * |s|) ^ k / (k.factorial : ℝ)) *
              ((2 * ‖H.groupOp m₀‖) ^ k *
                ‖((-Complex.I * (s : ℂ)) ^ j) •
                  ∑ τ : Fin j → Fin H.M, (c j τ : ℂ) • nestedCommFin H.groupOp τ m‖) := by
            gcongr
            exact norm_iteratedComm_le _ _ _
        _ ≤ ((|a| * |s|) ^ k / (k.factorial : ℝ)) *
              ((2 * ‖H.groupOp m₀‖) ^ k *
                (|s| ^ j * ((C * R ^ j / (j.factorial : ℝ)) * ((2 * B) ^ j * B)))) := by
            rw [norm_smul, h2]
            gcongr
        _ = ((2 * ‖H.groupOp m₀‖ * (|a| * |s|)) ^ k / (k.factorial : ℝ)) *
              (C * B * (2 * B * R * |s|) ^ j / (j.factorial : ℝ)) := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow]
            ring
    have hs1 : Summable fun k : ℕ ↦ (2 * ‖H.groupOp m₀‖ * (|a| * |s|)) ^ k / (k.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    have hs2 : Summable fun j : ℕ ↦ C * B * (2 * B * R * |s|) ^ j / (j.factorial : ℝ) := by
      simpa [mul_div_assoc] using (Real.summable_pow_div_factorial (2 * B * R * |s|)).mul_left
        (C * B)
    exact (hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hbound
  have hrow : ∀ k : ℕ, (∑' j : ℕ, term k j) =
      ((-Complex.I * ((a * s : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) • adCLM (H.groupOp m₀) k X := by
    intro k
    have hmap : HasSum (fun j : ℕ ↦ term k j)
        (((-Complex.I * ((a * s : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)) • adCLM (H.groupOp m₀) k X) :=
      (hX.map (adCLM (H.groupOp m₀) k) (adCLM (H.groupOp m₀) k).continuous).const_smul _
    exact hmap.tsum_eq
  have hanti := hasSum_antidiagonal_of_summable_norm term hnorm_term
  simp_rw [hrow] at hanti
  rw [hhad'.tsum_eq] at hanti
  refine hanti.congr_fun fun n ↦ ?_
  rw [Finset.smul_sum]
  simp_rw [ProductFormula.prependExpCoeff_eq, Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkn : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  have hrhs :
      (∑ seq : Fin n → Fin H.M,
        ((-Complex.I * (s : ℂ)) ^ n) •
          (((if ∀ j : Fin k.val, seq ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ = m₀ then
              (a ^ k.val / (k.val.factorial : ℝ)) *
                c (n - k.val) (fun i ↦ seq ⟨k.val + i.val, by omega⟩)
            else 0 : ℝ) : ℂ) • nestedCommFin H.groupOp seq m)) =
      ∑ τ : Fin (n - k.val) → Fin H.M,
        ((-Complex.I * (s : ℂ)) ^ n) •
          ((((a ^ k.val / (k.val.factorial : ℝ)) * c (n - k.val) τ : ℝ) : ℂ) •
            nestedCommFin H.groupOp (splitConcat hkn (fun _ ↦ m₀) τ) m) := by
    have hrewrite : ∀ seq : Fin n → Fin H.M,
        ((-Complex.I * (s : ℂ)) ^ n) •
          (((if ∀ j : Fin k.val, seq ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ = m₀ then
              (a ^ k.val / (k.val.factorial : ℝ)) *
                c (n - k.val) (fun i ↦ seq ⟨k.val + i.val, by omega⟩)
            else 0 : ℝ) : ℂ) • nestedCommFin H.groupOp seq m) =
        if ∀ j : Fin k.val, seq ⟨j.val, lt_of_lt_of_le j.isLt hkn⟩ = m₀ then
          ((-Complex.I * (s : ℂ)) ^ n) •
            ((((a ^ k.val / (k.val.factorial : ℝ)) *
              c (n - k.val) (fun i ↦ seq ⟨k.val + i.val, by omega⟩) : ℝ) : ℂ) •
              nestedCommFin H.groupOp
                (splitConcat hkn (fun _ ↦ m₀) (fun i ↦ seq ⟨k.val + i.val, by omega⟩)) m)
        else 0 := by
      intro seq
      split_ifs with hpref
      · congr 2
        have hseq : splitConcat hkn (fun _ ↦ m₀) (fun i ↦ seq ⟨k.val + i.val, by omega⟩) = seq := by
          funext i
          rw [splitConcat_apply]
          split_ifs with hi
          · exact (hpref ⟨i.val, hi⟩).symm
          · congr 1
            exact Fin.ext (by dsimp; omega)
        rw [hseq]
      · simp
    simp_rw [hrewrite]
    exact sum_prefix_const_eq m₀ hkn fun τ ↦
      ((-Complex.I * (s : ℂ)) ^ n) •
        ((((a ^ k.val / (k.val.factorial : ℝ)) * c (n - k.val) τ : ℝ) : ℂ) •
          nestedCommFin H.groupOp (splitConcat hkn (fun _ ↦ m₀) τ) m)
  rw [hrhs]
  simp only [term, map_smul, map_sum, adCLM_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [← iteratedComm_nestedCommFin H.groupOp m₀ hkn τ m, smul_smul, smul_smul, smul_smul]
  congr 1
  have hpow : (-Complex.I * ((a * s : ℝ) : ℂ)) ^ k.val * (-Complex.I * (s : ℂ)) ^ (n - k.val) =
      (-Complex.I * (s : ℂ)) ^ n * (a : ℂ) ^ k.val := by
    have hsplit_c : (-Complex.I * ((a * s : ℝ) : ℂ)) = (-Complex.I * (s : ℂ)) * (a : ℂ) := by
      push_cast
      ring
    rw [hsplit_c, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_of_le hkn]
  calc (-Complex.I * (s : ℂ)) ^ n *
          ((((a ^ k.val / (k.val.factorial : ℝ)) * c (n - k.val) τ : ℝ) : ℂ))
      = ((-Complex.I * (s : ℂ)) ^ n * (a : ℂ) ^ k.val) / (k.val.factorial : ℂ) *
          (c (n - k.val) τ : ℂ) := by
        push_cast
        ring
    _ = ((-Complex.I * ((a * s : ℝ) : ℂ)) ^ k.val * (-Complex.I * (s : ℂ)) ^ (n - k.val)) /
          (k.val.factorial : ℂ) * (c (n - k.val) τ : ℂ) := by rw [← hpow]
    _ = (-Complex.I * ((a * s : ℝ) : ℂ)) ^ k.val / (k.val.factorial : ℂ) *
          (-Complex.I * (s : ℂ)) ^ (n - k.val) * (c (n - k.val) τ : ℂ) := by ring

/-- Partial conjugation unitary for stage `ν` after `r` outer stages. -/
private def stageConjUnitary (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) (s : ℝ) : ℕ → E →L[ℂ] E
  | 0 => 1
  | r + 1 =>
    if h : ν.val + 1 + r < W.numStages then
      W.stageExp H ⟨ν.val + 1 + r, h⟩ s * stageConjUnitary H W ν s r
    else
      stageConjUnitary H W ν s r

private theorem stageConjUnitary_eq_suffixProd (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (ν : Fin W.numStages) (s : ℝ) :
    ∀ k : ℕ, ∀ r : ℕ, ν.val + 1 + r = k → k ≤ W.numStages →
      W.suffixProd H s k * stageConjUnitary H W ν s r = W.tailProd H ν s := by
  intro k r hkr hk
  induction r generalizing k with
  | zero =>
    have : k = ν.val + 1 := by omega
    subst this
    simp [stageConjUnitary, ProductFormula.tailProd_eq_suffixProd]
  | succ r ih =>
    have hlt : ν.val + 1 + r < W.numStages := by omega
    simp only [stageConjUnitary, hlt, ↓reduceDIte]
    have h1 := W.suffixProd_lt H s hlt
    have hk_eq : k = ν.val + 1 + r + 1 := by omega
    rw [← mul_assoc]
    have hstep : W.suffixProd H s k * W.stageExp H ⟨ν.val + 1 + r, hlt⟩ s =
        W.suffixProd H s (ν.val + 1 + r) := by
      rw [hk_eq, ← h1]
    rw [hstep]
    exact ih (ν.val + 1 + r) rfl (by omega)

private theorem stageConjUnitary_full (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) (s : ℝ) :
    stageConjUnitary H W ν s (W.numStages - (ν.val + 1)) = W.tailProd H ν s := by
  have h := stageConjUnitary_eq_suffixProd H W ν s W.numStages (W.numStages - (ν.val + 1))
    (by omega) le_rfl
  rw [W.suffixProd_ge H s le_rfl, one_mul] at h
  exact h

/-- Hadamard expansion for each stage `ν` after `r` conjugating exponentials. -/
private theorem stageConj_hasSum (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) (s : ℝ) (r : ℕ) :
    HasSum (fun n : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ n) •
        ∑ seq : Fin n → Fin H.M,
          (W.stageConjCoeff ν r n seq : ℂ) • nestedCommFin H.groupOp seq (W.idx ν))
      ((W.coeff ν : ℂ) • (stageConjUnitary H W ν s r * H.groupOp (W.idx ν) *
        star (stageConjUnitary H W ν s r))) := by
  induction r with
  | zero =>
    have hsingle : (fun n : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ n) •
        ∑ seq : Fin n → Fin H.M,
          (W.stageConjCoeff ν 0 n seq : ℂ) • nestedCommFin H.groupOp seq (W.idx ν)) =
        Pi.single 0 ((W.coeff ν : ℂ) • H.groupOp (W.idx ν)) := by
      funext n
      cases n with
      | zero =>
        simp [ProductFormula.stageConjCoeff_zero, nestedCommFin_zero]
      | succ n =>
        simp [ProductFormula.stageConjCoeff_zero]
    rw [hsingle]
    have hhs := hasSum_single (0 : ℕ)
      (f := Pi.single (M := fun _ : ℕ ↦ E →L[ℂ] E) 0 ((W.coeff ν : ℂ) • H.groupOp (W.idx ν)))
      fun b hb ↦ Pi.single_eq_of_ne hb _
    simpa [stageConjUnitary] using hhs
  | succ r ih =>
    simp only [stageConjUnitary]
    split_ifs with h
    · have hstep := exp_conj_hadamard_step H (W.coeff ⟨ν.val + 1 + r, h⟩)
        (W.idx ⟨ν.val + 1 + r, h⟩) (W.idx ν) (W.stageConjCoeff ν r)
        (abs_nonneg _) (stageTailWeight_nonneg W ν r) (sum_abs_stageConjCoeff_le W ν r) s _ ih
      have hcongr : (fun n : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ n) •
          ∑ seq : Fin n → Fin H.M,
            (ProductFormula.prependExpCoeff (W.coeff ⟨ν.val + 1 + r, h⟩)
              (W.idx ⟨ν.val + 1 + r, h⟩) (W.stageConjCoeff ν r) n seq : ℂ) •
              nestedCommFin H.groupOp seq (W.idx ν)) =
          (fun n : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ n) •
            ∑ seq : Fin n → Fin H.M,
              (W.stageConjCoeff ν (r + 1) n seq : ℂ) •
                nestedCommFin H.groupOp seq (W.idx ν)) := by
        funext n
        simp [ProductFormula.stageConjCoeff_succ, h]
      rw [hcongr] at hstep
      have htarget :
          NormedSpace.exp
              ((-Complex.I * ((W.coeff ⟨ν.val + 1 + r, h⟩ * s : ℝ) : ℂ)) •
                H.groupOp (W.idx ⟨ν.val + 1 + r, h⟩)) *
            ((W.coeff ν : ℂ) •
              (stageConjUnitary H W ν s r * H.groupOp (W.idx ν) *
                star (stageConjUnitary H W ν s r))) *
            star (NormedSpace.exp
              ((-Complex.I * ((W.coeff ⟨ν.val + 1 + r, h⟩ * s : ℝ) : ℂ)) •
                H.groupOp (W.idx ⟨ν.val + 1 + r, h⟩))) =
          (W.coeff ν : ℂ) •
            (W.stageExp H ⟨ν.val + 1 + r, h⟩ s * stageConjUnitary H W ν s r *
              H.groupOp (W.idx ν) *
              star (W.stageExp H ⟨ν.val + 1 + r, h⟩ s * stageConjUnitary H W ν s r)) := by
        rw [W.stageExp_eq, star_mul, mul_smul_comm, smul_mul_assoc]
        simp only [mul_assoc]
      rw [htarget] at hstep
      exact hstep
    · refine ih.congr_fun fun n ↦ ?_
      simp [ProductFormula.stageConjCoeff_succ, h]

/-- Exact Hadamard nested-commutator expansion of the generator `\mathcal{F}(s)`
(Supplemental Material Eqs. (14)–(15)):
`\mathcal{F}(s) = \sum_{n=0}^{\infty} (-i s)^n \mathcal{F}_n`. -/
theorem generator_hasSum_generatorCoeff (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (s : ℝ) :
    HasSum (fun n : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ n) • W.generatorCoeff H n)
      (W.generator H s) := by
  have hsum : HasSum (fun n : ℕ ↦ ∑ ν : Fin W.numStages,
        ((-Complex.I * (s : ℂ)) ^ n) •
          ∑ seq : Fin n → Fin H.M,
            (W.stageConjCoeff ν (W.numStages - (ν.val + 1)) n seq : ℂ) •
              nestedCommFin H.groupOp seq (W.idx ν))
      (∑ ν : Fin W.numStages,
        (W.coeff ν : ℂ) •
          (W.tailProd H ν s * H.groupOp (W.idx ν) * star (W.tailProd H ν s))) := by
    refine hasSum_sum fun ν _ ↦ ?_
    simpa [stageConjUnitary_full H W ν s] using
      stageConj_hasSum H W ν s (W.numStages - (ν.val + 1))
  rw [← W.generator_eq H s] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [W.generatorCoeff_eq, Finset.smul_sum]
  have hgrp : ∀ m : Fin H.M,
      ((-Complex.I * (s : ℂ)) ^ n) •
        (∑ seq : Fin n → Fin H.M, (W.fCoeff n seq m : ℂ) • nestedCommFin H.groupOp seq m) =
      ∑ ν : Fin W.numStages,
        if W.idx ν = m then
          ((-Complex.I * (s : ℂ)) ^ n) •
            ∑ seq : Fin n → Fin H.M,
              (W.stageConjCoeff ν (W.numStages - (ν.val + 1)) n seq : ℂ) •
                nestedCommFin H.groupOp seq (W.idx ν)
        else 0 := by
    intro m
    simp_rw [W.fCoeff_eq, Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    split_ifs with h
    · subst h
      rfl
    · simp
  simp_rw [hgrp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [Finset.sum_eq_single (W.idx ν)]
  · simp
  · intro m _ hm
    simp [Ne.symm hm]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- For an order-`p` product formula,
`\mathcal{E}(s) = \sum_{j=0}^{\infty} (-is)^{p+j} \mathcal{F}_{p+j}`
(Supplemental Material Sections II–III). -/
theorem errorOp_hasSum_of_isOrder (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {p : ℕ} (hp : W.IsOrder H p) (s : ℝ) :
    HasSum (fun j : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ (p + j)) • W.generatorCoeff H (p + j))
      (W.errorOp H s) := by
  have hgen := generator_hasSum_generatorCoeff H W s
  have hlow : HasSum (fun n : ℕ ↦
      if n < p then ((-Complex.I * (s : ℂ)) ^ n) • W.generatorCoeff H n else 0)
      H.totalOp := by
    have h0 : (fun n : ℕ ↦
        if n < p then ((-Complex.I * (s : ℂ)) ^ n) • W.generatorCoeff H n else 0) =
        Pi.single 0 H.totalOp := by
      funext n
      cases n with
      | zero =>
        have hp0 : 0 < p := hp.one_le
        simp [hp0, hp.generatorCoeff_zero]
      | succ n =>
        simp only [Pi.single_eq_of_ne (Nat.succ_ne_zero n)]
        split_ifs with hlt
        · rw [hp.generatorCoeff_eq_zero (Nat.succ_pos n) hlt, smul_zero]
        · rfl
    rw [h0]
    have hhs := hasSum_single (0 : ℕ)
      (f := Pi.single (M := fun _ : ℕ ↦ E →L[ℂ] E) 0 H.totalOp)
      fun b hb ↦ Pi.single_eq_of_ne hb _
    simpa using hhs
  have hsub : HasSum (fun n : ℕ ↦
      if n < p then 0 else ((-Complex.I * (s : ℂ)) ^ n) • W.generatorCoeff H n)
      (W.errorOp H s) := by
    have hres := hgen.sub hlow
    rw [← W.errorOp_eq H s] at hres
    refine hres.congr_fun fun n ↦ ?_
    split_ifs <;> simp
  have hshift := (hasSum_nat_add_iff' p).mpr hsub
  have hfin : ∑ i ∈ Finset.range p,
      (if i < p then (0 : E →L[ℂ] E) else ((-Complex.I * (s : ℂ)) ^ i) • W.generatorCoeff H i) =
      0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [Finset.mem_range.mp hi]
  rw [hfin, sub_zero] at hshift
  refine hshift.congr_fun fun j ↦ ?_
  simp [Nat.add_comm]

/-- Exact interaction-picture Hadamard nested-commutator expansion for an order-`p` product formula
(Supplemental Material Eq. (17)):
`\mathcal{E}^I(s) = \sum_{d=0}^{\infty} (-is)^{p+d} \mathcal{E}^I_{p+d}`. -/
theorem interactionErrorOp_hasSum_of_isOrder (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {p : ℕ} (hp : W.IsOrder H p) (s : ℝ) :
    HasSum (fun d : ℕ ↦ ((-Complex.I * (s : ℂ)) ^ (p + d)) • W.interactionErrorCoeff H p (p + d))
      (W.interactionErrorOp H s) := by
  have hconj : W.interactionErrorOp H s =
      NormedSpace.exp ((Complex.I * (s : ℂ)) • H.totalOp) * W.errorOp H s *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H.totalOp) := by
    have h1 : (-Complex.I * ((-s : ℝ) : ℂ)) = Complex.I * (s : ℂ) := by
      push_cast
      ring
    have h2 : (-Complex.I * (s : ℂ)) = -(Complex.I * (s : ℂ)) := by ring
    rw [W.interactionErrorOp_eq, LocalHamiltonian.timeEvolution_eq,
      LocalHamiltonian.timeEvolution_eq, h1, h2]
  rw [hconj]
  have hhad := exp_conj_hasSum_iteratedComm H.totalOp (W.errorOp H s) (Complex.I * (s : ℂ))
  have hhad' : HasSum (fun r : ℕ ↦ ((Complex.I * (s : ℂ)) ^ r / (r.factorial : ℂ)) •
        adCLM H.totalOp r (W.errorOp H s))
      (NormedSpace.exp ((Complex.I * (s : ℂ)) • H.totalOp) * W.errorOp H s *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H.totalOp)) := by
    simpa [adCLM_apply] using hhad
  have herr := errorOp_hasSum_of_isOrder H W hp s
  let term : ℕ → ℕ → E →L[ℂ] E := fun r j ↦
    ((Complex.I * (s : ℂ)) ^ r / (r.factorial : ℂ)) •
      adCLM H.totalOp r (((-Complex.I * (s : ℂ)) ^ (p + j)) • W.generatorCoeff H (p + j))
  obtain ⟨B, hB, hnc⟩ := norm_nestedCommFin_coarse H
  have hnorm_term : Summable fun q : ℕ × ℕ ↦ ‖term q.1 q.2‖ := by
    have hbound : ∀ q : ℕ × ℕ,
        ‖term q.1 q.2‖ ≤
          ((2 * ‖H.totalOp‖ * |s|) ^ q.1 / (q.1.factorial : ℝ)) *
            ((W.weightNorm * B * (2 * B * W.weightNorm * |s|) ^ p) *
              (2 * B * W.weightNorm * |s|) ^ q.2 / (q.2.factorial : ℝ)) := by
      intro ⟨r, j⟩
      simp only [term, adCLM_apply]
      have h1 : ‖(Complex.I * (s : ℂ)) ^ r / (r.factorial : ℂ)‖ = |s| ^ r / (r.factorial : ℝ) := by
        rw [norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have h2 : ‖(-Complex.I * (s : ℂ)) ^ (p + j)‖ = |s| ^ (p + j) := by
        rw [norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
          Complex.norm_real, Real.norm_eq_abs]
      have h3 : ‖W.generatorCoeff H (p + j)‖ ≤
          (W.weightNorm ^ (p + j + 1) / ((p + j).factorial : ℝ)) * ((2 * B) ^ (p + j) * B) := by
        rw [W.generatorCoeff_eq]
        calc ‖∑ m : Fin H.M, ∑ seq : Fin (p + j) → Fin H.M,
                (W.fCoeff (p + j) seq m : ℂ) • nestedCommFin H.groupOp seq m‖
            ≤ ∑ m : Fin H.M, ∑ seq : Fin (p + j) → Fin H.M,
                ‖(W.fCoeff (p + j) seq m : ℂ) • nestedCommFin H.groupOp seq m‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
          _ ≤ ∑ m : Fin H.M, ∑ seq : Fin (p + j) → Fin H.M,
                |W.fCoeff (p + j) seq m| * ((2 * B) ^ (p + j) * B) := by
              refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun seq _ ↦ ?_
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left (hnc (p + j) seq m) (abs_nonneg _)
          _ = W.fWeightSum (p + j) * ((2 * B) ^ (p + j) * B) := by
              rw [W.fWeightSum_eq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul ..).symm
          _ ≤ (W.weightNorm ^ (p + j + 1) / ((p + j).factorial : ℝ)) * ((2 * B) ^ (p + j) * B) :=
              mul_le_mul_of_nonneg_right (fWeightSum_le W (p + j)) (by positivity)
      have hfac : (j.factorial : ℝ) ≤ ((p + j).factorial : ℝ) :=
        Nat.cast_le.mpr (Nat.factorial_le (Nat.le_add_left j p))
      have hA := W.weightNorm_nonneg
      calc ‖((Complex.I * (s : ℂ)) ^ r / (r.factorial : ℂ)) •
              iteratedComm H.totalOp r
                (((-Complex.I * (s : ℂ)) ^ (p + j)) • W.generatorCoeff H (p + j))‖
          = (|s| ^ r / (r.factorial : ℝ)) *
              ‖iteratedComm H.totalOp r
                (((-Complex.I * (s : ℂ)) ^ (p + j)) • W.generatorCoeff H (p + j))‖ := by
            rw [norm_smul, h1]
        _ ≤ (|s| ^ r / (r.factorial : ℝ)) *
              ((2 * ‖H.totalOp‖) ^ r *
                (|s| ^ (p + j) *
                  ((W.weightNorm ^ (p + j + 1) / ((p + j).factorial : ℝ)) *
                    ((2 * B) ^ (p + j) * B)))) := by
            gcongr
            refine (norm_iteratedComm_le _ _ _).trans ?_
            rw [norm_smul, h2]
            gcongr
        _ ≤ (|s| ^ r / (r.factorial : ℝ)) *
              ((2 * ‖H.totalOp‖) ^ r *
                (|s| ^ (p + j) *
                  ((W.weightNorm ^ (p + j + 1) / (j.factorial : ℝ)) *
                    ((2 * B) ^ (p + j) * B)))) := by
            have hjpos : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
            gcongr
        _ = ((2 * ‖H.totalOp‖ * |s|) ^ r / (r.factorial : ℝ)) *
              ((W.weightNorm * B * (2 * B * W.weightNorm * |s|) ^ p) *
                (2 * B * W.weightNorm * |s|) ^ j / (j.factorial : ℝ)) := by
            rw [pow_add, pow_add, pow_add, pow_succ', mul_pow, mul_pow, mul_pow, mul_pow,
              mul_pow, mul_pow, mul_pow]
            ring
    have hs1 : Summable fun r : ℕ ↦ (2 * ‖H.totalOp‖ * |s|) ^ r / (r.factorial : ℝ) :=
      Real.summable_pow_div_factorial _
    have hs2 : Summable fun j : ℕ ↦
        (W.weightNorm * B * (2 * B * W.weightNorm * |s|) ^ p) *
          (2 * B * W.weightNorm * |s|) ^ j / (j.factorial : ℝ) := by
      simpa [mul_div_assoc] using
        (Real.summable_pow_div_factorial (2 * B * W.weightNorm * |s|)).mul_left _
    have hA := W.weightNorm_nonneg
    exact (hs1.mul_of_nonneg hs2 (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) hbound
  have hrow : ∀ r : ℕ, (∑' j : ℕ, term r j) =
      ((Complex.I * (s : ℂ)) ^ r / (r.factorial : ℂ)) • adCLM H.totalOp r (W.errorOp H s) := by
    intro r
    exact ((herr.map (adCLM H.totalOp r) (adCLM H.totalOp r).continuous).const_smul _).tsum_eq
  have hanti := hasSum_antidiagonal_of_summable_norm term hnorm_term
  simp_rw [hrow] at hanti
  rw [hhad'.tsum_eq] at hanti
  refine hanti.congr_fun fun d ↦ ?_
  rw [W.interactionErrorCoeff_eq, Finset.smul_sum]
  have hle : p ≤ p + d := Nat.le_add_right p d
  have hd_sub : p + d - p + 1 = d + 1 := by omega
  have hterm_eq : ∀ r : Fin (d + 1),
      term r.val (d - r.val) =
      ∑ m : Fin H.M, ∑ seq : Fin (p + d) → Fin H.M,
        ((-Complex.I * (s : ℂ)) ^ (p + d)) •
          ((((-1 : ℝ) ^ r.val / (r.val.factorial : ℝ)) *
            W.fCoeff (p + d - r.val) (fun i ↦ seq ⟨r.val + i.val, by omega⟩) m : ℂ) •
              nestedCommFin H.groupOp seq m) := by
    intro r
    have hrle : r.val ≤ p + d := by omega
    have hsub_eq : p + (d - r.val) = p + d - r.val := by omega
    simp only [term, W.generatorCoeff_eq, map_smul, map_sum, Finset.smul_sum, adCLM_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← (splitEquiv hrle).sum_comp, Fintype.sum_prod_type]
    have hsplit_inner :
        (∑ pref : Fin r.val → Fin H.M, ∑ τ : Fin (p + d - r.val) → Fin H.M,
          ((-Complex.I * (s : ℂ)) ^ (p + d)) •
            ((((-1 : ℝ) ^ r.val / (r.val.factorial : ℝ)) *
              W.fCoeff (p + d - r.val)
                (fun i ↦ splitConcat hrle pref τ ⟨r.val + i.val, by omega⟩) m : ℂ) •
                nestedCommFin H.groupOp (splitConcat hrle pref τ) m)) =
        ∑ τ : Fin (p + d - r.val) → Fin H.M,
          ((-Complex.I * (s : ℂ)) ^ (p + d) *
            ((((-1 : ℝ) ^ r.val / (r.val.factorial : ℝ)) * W.fCoeff (p + d - r.val) τ m : ℂ))) •
            iteratedComm H.totalOp r.val (nestedCommFin H.groupOp τ m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [iteratedComm_totalOp_eq_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun pref _ ↦ ?_
      rw [splitConcat_suffix, nestedCommFin_splitConcat, smul_smul]
    simp_rw [splitEquiv_apply]
    rw [hsplit_inner]
    have hcast_sum :
        (∑ seq : Fin (p + (d - r.val)) → Fin H.M,
          ((Complex.I * (s : ℂ)) ^ r.val / (r.val.factorial : ℂ)) •
            ((-Complex.I * (s : ℂ)) ^ (p + (d - r.val))) •
              (W.fCoeff (p + (d - r.val)) seq m : ℂ) •
                iteratedComm H.totalOp r.val (nestedCommFin H.groupOp seq m)) =
        ∑ τ : Fin (p + d - r.val) → Fin H.M,
          ((Complex.I * (s : ℂ)) ^ r.val / (r.val.factorial : ℂ)) •
            ((-Complex.I * (s : ℂ)) ^ (p + d - r.val)) •
              (W.fCoeff (p + d - r.val) τ m : ℂ) •
                iteratedComm H.totalOp r.val (nestedCommFin H.groupOp τ m) := by
      have hgen_cast : ∀ {a b : ℕ} (hab : a = b),
          (∑ seq : Fin a → Fin H.M,
            ((Complex.I * (s : ℂ)) ^ r.val / (r.val.factorial : ℂ)) •
              ((-Complex.I * (s : ℂ)) ^ a) •
                (W.fCoeff a seq m : ℂ) •
                  iteratedComm H.totalOp r.val (nestedCommFin H.groupOp seq m)) =
          ∑ τ : Fin b → Fin H.M,
            ((Complex.I * (s : ℂ)) ^ r.val / (r.val.factorial : ℂ)) •
              ((-Complex.I * (s : ℂ)) ^ b) •
                (W.fCoeff b τ m : ℂ) •
                  iteratedComm H.totalOp r.val (nestedCommFin H.groupOp τ m) := by
        intro a b hab
        subst hab
        rfl
      exact hgen_cast hsub_eq
    rw [hcast_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [smul_smul, smul_smul]
    congr 1
    have hpow : (Complex.I * (s : ℂ)) ^ r.val * (-Complex.I * (s : ℂ)) ^ (p + d - r.val) =
        (-Complex.I * (s : ℂ)) ^ (p + d) * (-1 : ℂ) ^ r.val := by
      have hI : Complex.I * (s : ℂ) = (-1 : ℂ) * (-Complex.I * (s : ℂ)) := by ring
      rw [hI, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hrle, mul_comm]
    push_cast
    calc (Complex.I * (s : ℂ)) ^ r.val / (r.val.factorial : ℂ) *
            (-Complex.I * (s : ℂ)) ^ (p + d - r.val) * (W.fCoeff (p + d - r.val) τ m : ℂ)
        = (((Complex.I * (s : ℂ)) ^ r.val * (-Complex.I * (s : ℂ)) ^ (p + d - r.val)) /
            (r.val.factorial : ℂ)) * (W.fCoeff (p + d - r.val) τ m : ℂ) := by ring
      _ = (-Complex.I * (s : ℂ)) ^ (p + d) *
            ((-1 : ℂ) ^ r.val / (r.val.factorial : ℂ) * (W.fCoeff (p + d - r.val) τ m : ℂ)) := by
          rw [hpow]
          ring
  simp_rw [hterm_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun seq _ ↦ ?_
  rw [W.fCoeffI_eq]
  simp only [hle, ↓reduceIte]
  have hcast_fin :
      (∑ r : Fin (p + d - p + 1),
        ((-1 : ℝ) ^ r.val / (r.val.factorial : ℝ)) *
          W.fCoeff (p + d - r.val) (fun i ↦ seq ⟨r.val + i.val, by omega⟩) m) =
      ∑ r : Fin (d + 1),
        ((-1 : ℝ) ^ r.val / (r.val.factorial : ℝ)) *
          W.fCoeff (p + d - r.val) (fun i ↦ seq ⟨r.val + i.val, by omega⟩) m := by
    refine Fintype.sum_equiv (finCongr hd_sub) _ _ fun r ↦ ?_
    rfl
  rw [hcast_fin, Complex.ofReal_sum, Finset.sum_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ by push_cast; rfl

end HadamardExpansions

/-! ### Unprojected Order-`p` Error Bounds -/

section UnprojectedBounds

/-- Operator-norm bound for each order-`n` generator term (`n ≥ 1`):
`\|\mathcal{F}_n\| \le L A J (A k d J)^n`, where the `n!` factors cancel identically. -/
theorem norm_generatorCoeff_le (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖W.generatorCoeff H n‖ ≤
      (H.L : ℝ) * W.weightNorm * H.J * (W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ n := by
  rw [W.generatorCoeff_eq]
  calc ‖∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
          (W.fCoeff n seq m : ℂ) • nestedCommFin H.groupOp seq m‖
      ≤ ∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
          |W.fCoeff n seq m| *
            ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ) * H.J ^ (n + 1)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun seq _ ↦ ?_))
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_nestedCommFin_le H hn seq m) (abs_nonneg _)
    _ = W.fWeightSum n *
          ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ) * H.J ^ (n + 1)) := by
        rw [W.fWeightSum_eq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul ..).symm
    _ ≤ (W.weightNorm ^ (n + 1) / (n.factorial : ℝ)) *
          ((H.L : ℝ) * ((H.k : ℝ) * (H.d : ℝ)) ^ n * (n.factorial : ℝ) * H.J ^ (n + 1)) := by
        have hJ := H.J_pos.le
        exact mul_le_mul_of_nonneg_right (fWeightSum_le W n) (by positivity)
    _ = (H.L : ℝ) * W.weightNorm * H.J * (W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ n := by
        have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        rw [pow_succ', pow_succ', mul_pow, mul_pow, mul_pow, mul_pow]
        field_simp [hfac]

/-- Tail bound for the Hadamard series of `\mathcal{F}(s)` starting at any order `n₀ ≥ 1`
when `|s| A k d J < 1`. -/
theorem norm_generator_tail_le (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {n₀ : ℕ} (hn₀ : 1 ≤ n₀) {s : ℝ}
    (hs : |s| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1) :
    ‖∑' j : ℕ, ((-Complex.I * (s : ℂ)) ^ (n₀ + j)) • W.generatorCoeff H (n₀ + j)‖ ≤
      (H.L : ℝ) * W.weightNorm * H.J *
        (|s| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ n₀ /
        (1 - |s| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) := by
  set r : ℝ := |s| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
  have hr0 : 0 ≤ r := by
    have hA := W.weightNorm_nonneg
    have hJ := H.J_pos.le
    positivity
  have hgeom : Summable fun j : ℕ ↦ (H.L : ℝ) * W.weightNorm * H.J * r ^ n₀ * r ^ j :=
    (summable_geometric_of_lt_one hr0 hs).mul_left _
  have hterm : ∀ j : ℕ,
      ‖((-Complex.I * (s : ℂ)) ^ (n₀ + j)) • W.generatorCoeff H (n₀ + j)‖ ≤
        (H.L : ℝ) * W.weightNorm * H.J * r ^ n₀ * r ^ j := by
    intro j
    rw [norm_smul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc |s| ^ (n₀ + j) * ‖W.generatorCoeff H (n₀ + j)‖
        ≤ |s| ^ (n₀ + j) *
            ((H.L : ℝ) * W.weightNorm * H.J *
              (W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ (n₀ + j)) :=
          mul_le_mul_of_nonneg_left (norm_generatorCoeff_le H W (by omega)) (by positivity)
      _ = (H.L : ℝ) * W.weightNorm * H.J * r ^ (n₀ + j) := by
          simp only [r]
          rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
          ring
      _ = (H.L : ℝ) * W.weightNorm * H.J * r ^ n₀ * r ^ j := by rw [pow_add]; ring
  calc ‖∑' j : ℕ, ((-Complex.I * (s : ℂ)) ^ (n₀ + j)) • W.generatorCoeff H (n₀ + j)‖
      ≤ ∑' j : ℕ, ‖((-Complex.I * (s : ℂ)) ^ (n₀ + j)) • W.generatorCoeff H (n₀ + j)‖ :=
        norm_tsum_le_tsum_norm (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
    _ ≤ ∑' j : ℕ, (H.L : ℝ) * W.weightNorm * H.J * r ^ n₀ * r ^ j :=
        Summable.tsum_le_tsum hterm (hgeom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hgeom
    _ = (H.L : ℝ) * W.weightNorm * H.J * r ^ n₀ * (1 - r)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hs]
    _ = (H.L : ℝ) * W.weightNorm * H.J * r ^ n₀ / (1 - r) := by rw [div_eq_mul_inv]

/-- Full-Hilbert-space norm bound for `\mathcal{E}(s)` of an order-`p` product formula
(Supplemental Material Section V):
`\|\mathcal{E}(s)\| \le \frac{L A J (|s| A k d J)^p}{1 - |s| A k d J}`. -/
theorem norm_errorOp_le_of_isOrder (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {p : ℕ} (hp : W.IsOrder H p) {s : ℝ}
    (hs : |s| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1) :
    ‖W.errorOp H s‖ ≤
      (H.L : ℝ) * W.weightNorm * H.J *
        (|s| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ p /
        (1 - |s| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) := by
  rw [← (errorOp_hasSum_of_isOrder H W hp s).tsum_eq]
  exact norm_generator_tail_le H W hp.one_le hs

/-- Full-Hilbert-space order-`p` error bound for `\mathcal{W}(s) - e^{-iHs}` (Section I Eq. (2)):
for `0 ≤ s` with `s A k d J < 1`,
`\|\mathcal{W}(s) - e^{-iHs}\| \le \frac{L A J (A k d J)^p s^{p+1}}{(p+1)(1 - s A k d J)}`. -/
theorem norm_eval_sub_timeEvolution_order_bound (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {p : ℕ} (hp : W.IsOrder H p) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1) :
    ‖W.eval H s - H.timeEvolution s‖ ≤
      (H.L : ℝ) * W.weightNorm * H.J *
        (W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ p * s ^ (p + 1) /
        (((p + 1 : ℕ) : ℝ) * (1 - s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J)) := by
  set α : ℝ := W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
  set C : ℝ := (H.L : ℝ) * W.weightNorm * H.J * α ^ p / (1 - s * α)
  have hα0 : 0 ≤ α := by
    have hA := W.weightNorm_nonneg
    have hJ := H.J_pos.le
    positivity
  have hden : 0 < 1 - s * α := by
    have : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
    linarith
  have hle : ∀ σ ∈ Set.Icc (0 : ℝ) s, ‖W.errorOp H σ‖ ≤ C * σ ^ p := by
    intro σ hσ
    have hσ0 : 0 ≤ σ := hσ.1
    have hσs : σ ≤ s := hσ.2
    have hσ1 : |σ| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1 := by
      rw [abs_of_nonneg hσ0]
      have : σ * α ≤ s * α := mul_le_mul_of_nonneg_right hσs hα0
      have h1 : σ * α = σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      have h2 : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      linarith
    have hbound := norm_errorOp_le_of_isOrder H W hp hσ1
    rw [abs_of_nonneg hσ0] at hbound
    have hσ_den : 1 - s * α ≤ 1 - σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by
      have : σ * α ≤ s * α := mul_le_mul_of_nonneg_right hσs hα0
      have h1 : σ * α = σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      linarith
    have hnum_eq :
        (H.L : ℝ) * W.weightNorm * H.J *
          (σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ p =
        (H.L : ℝ) * W.weightNorm * H.J * α ^ p * σ ^ p := by
      simp only [α]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      ring
    refine hbound.trans ?_
    rw [hnum_eq]
    have hnum_nn : 0 ≤ (H.L : ℝ) * W.weightNorm * H.J * α ^ p * σ ^ p := by
      have hA := W.weightNorm_nonneg
      have hJ := H.J_pos.le
      positivity
    calc (H.L : ℝ) * W.weightNorm * H.J * α ^ p * σ ^ p /
            (1 - σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J)
        ≤ (H.L : ℝ) * W.weightNorm * H.J * α ^ p * σ ^ p / (1 - s * α) :=
          div_le_div_of_nonneg_left hnum_nn hden hσ_den
      _ = C * σ ^ p := by simp only [C]; ring
  calc ‖W.eval H s - H.timeEvolution s‖
      ≤ ∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖ := norm_eval_sub_timeEvolution_le_integral H W hs0
    _ ≤ ∫ σ in (0 : ℝ)..s, C * σ ^ p := by
        refine intervalIntegral.integral_mono_on hs0
          ((continuous_errorOp H W).norm.intervalIntegrable 0 s)
          ((continuous_const.mul (continuous_pow p)).intervalIntegrable 0 s) hle
    _ = C * (s ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp
    _ = (H.L : ℝ) * W.weightNorm * H.J * α ^ p * s ^ (p + 1) /
          (((p + 1 : ℕ) : ℝ) * (1 - s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J)) := by
        have hs_eq : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by
          simp only [α]
          ring
        have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
        have hden' : 1 - s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J ≠ 0 := by linarith
        simp only [C, hs_eq]
        field_simp [hp1, hden']

end UnprojectedBounds

end Papers.arxiv_2402_10362
