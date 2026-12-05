module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xian-Jin Li, "On the spectrum of a
   differential operator on a Hilbert-P\'olya space", arXiv:2404.11902,
   https://arxiv.org/abs/2404.11902. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.PNat.Defs

/-!
# Multiplicative Schwartz Space, $\mathcal{H}_-$, Euler Operator, and Zeta Operators

This module formalizes the basic spaces and operators from Section 1 of Xian-Jin Li,
*"On the spectrum of a differential operator on a Hilbert–Pólya space"* (`arXiv:2404.11902`):

## Main declarations

* `IsSchwartzMulPos`: the multiplicative Schwartz space $S(\mathbb{R}_+^\times)$ on $(0, \infty)$.
* `IsHMinus`, `HMinus`: the ambient space $\mathcal{H}_-$ of functions vanishing on $(-\infty, 0]$
  such that $x^\alpha f(x) \in S(\mathbb{R}_+^\times)$ for every $\alpha \in \mathbb{R}$.
* `eulerDiffOp`, `eulerDiffLinear`: the Euler differential operator $Df(x) = -x f'(x)$ on
  $(0, \infty)$, shown to preserve $\mathcal{H}_-$.
* `zetaOp`, `zetaInv`, `deltaF`: the zeta summation operator $Zf(x) = \sum_{n=1}^\infty f(nx)$,
  its Möbius inverse $Z^{-1}F(x) = \sum_{n=1}^\infty \mu(n) F(n|x|)$, and the Dirichlet-kernel
  obstruction $\delta_{l, F}(x)$.
-/

public section

open Complex MeasureTheory Real Set Filter
open scoped ContDiff Topology

namespace Papers.arxiv_2404_11902

/-! ### 1. Multiplicative Schwartz Space $S(\mathbb{R}_+^\times)$ -/

/-- A function `f : ℝ → ℂ` belongs to $S(\mathbb{R}_+^\times)$ when it is smooth on $(0, \infty)$
and $|(\log x)^a| \|f^{(b)}(x)\|$ is bounded above on $(0, \infty)$ for $a, b \in \mathbb{N}$. -/
def IsSchwartzMulPos (f : ℝ → ℂ) : Prop := ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧ ∀ a b : ℕ,
  BddAbove (Set.range fun x : Set.Ioi (0 : ℝ) ↦ |(Real.log x.1) ^ a| * ‖iteratedDeriv b f x.1‖)

/-- Definitional equality for `IsSchwartzMulPos`. -/
lemma isSchwartzMulPos_def (f : ℝ → ℂ) : IsSchwartzMulPos f = (ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
    ∀ a b : ℕ, BddAbove (Set.range fun x : Set.Ioi (0 : ℝ) ↦
      |(Real.log x.1) ^ a| * ‖iteratedDeriv b f x.1‖)) := by rfl

/-- Unfolding equivalence for `IsSchwartzMulPos`. -/
theorem isSchwartzMulPos_iff (f : ℝ → ℂ) : IsSchwartzMulPos f ↔ ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
    ∀ a b : ℕ, BddAbove (Set.range fun x : Set.Ioi (0 : ℝ) ↦
      |(Real.log x.1) ^ a| * ‖iteratedDeriv b f x.1‖) := by rfl

/-- Smoothness on `(0, ∞)` implies `ContDiffAt ℝ b f x` for every `x > 0` and `b : ℕ`. -/
theorem contDiffAt_of_contDiffOn_Ioi {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) (b : ℕ) : ContDiffAt ℝ b f x :=
  (hf.contDiffAt (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx))).of_le
    (mod_cast (le_top : (b : ℕ∞) ≤ ⊤))

private lemma hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi {f : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x) x := by
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 x := isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)
  simpa [iteratedDeriv_succ] using
    (((hf.differentiableOn_iteratedDerivWithin (mod_cast WithTop.coe_lt_top k)
      isOpen_Ioi.uniqueDiffOn x hx).differentiableAt hmem).congr_of_eventuallyEq
      (Filter.Eventually.mono hmem fun z hz ↦
        (iteratedDerivWithin_of_isOpen isOpen_Ioi hz).symm)).hasDerivAt

private lemma bddAbove_range_sum {α ι : Type*} (s : Finset ι) (F : ι → α → ℝ)
    (hF : ∀ i ∈ s, BddAbove (Set.range (F i))) : BddAbove (Set.range fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ ⟨x, hx⟩ ↦ by simp [← hx]⟩
  | insert i t hit iht =>
    obtain ⟨M₁, hM₁⟩ := hF i (Finset.mem_insert_self i t)
    obtain ⟨M₂, hM₂⟩ := iht (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    refine ⟨M₁ + M₂, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢; rw [← hx, Finset.sum_insert hit]
    exact add_le_add (hM₁ ⟨x, rfl⟩) (hM₂ ⟨x, rfl⟩)

/-- The zero function belongs to $S(\mathbb{R}_+^\times)$. -/
theorem isSchwartzMulPos_zero : IsSchwartzMulPos (0 : ℝ → ℂ) :=
  ⟨contDiffOn_const, fun _ _ ↦ ⟨0, fun _ ⟨x, hx⟩ ↦ by simp [← hx]⟩⟩

/-- $S(\mathbb{R}_+^\times)$ is closed under pointwise addition. -/
theorem IsSchwartzMulPos.add {f g : ℝ → ℂ} (hf : IsSchwartzMulPos f) (hg : IsSchwartzMulPos g) :
    IsSchwartzMulPos (f + g) := by
  refine ⟨hf.1.add hg.1, fun a b ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := hf.2 a b; obtain ⟨M₂, hM₂⟩ := hg.2 a b
  exact ⟨M₁ + M₂, fun _ ⟨x, hx⟩ ↦ by
    dsimp only at hx ⊢
    rw [← hx, iteratedDeriv_add (contDiffAt_of_contDiffOn_Ioi hf.1 x.2 b)
      (contDiffAt_of_contDiffOn_Ioi hg.1 x.2 b)]
    exact ((mul_le_mul_of_nonneg_left (norm_add_le _ _)
      (abs_nonneg _)).trans_eq (mul_add _ _ _)).trans (add_le_add (hM₁ ⟨x, rfl⟩) (hM₂ ⟨x, rfl⟩))⟩

/-- $S(\mathbb{R}_+^\times)$ is closed under complex scalar multiplication. -/
theorem IsSchwartzMulPos.smul {f : ℝ → ℂ} (c : ℂ) (hf : IsSchwartzMulPos f) :
    IsSchwartzMulPos (c • f) := by
  refine ⟨hf.1.const_smul c, fun a b ↦ ?_⟩; obtain ⟨M, hM⟩ := hf.2 a b
  exact ⟨‖c‖ * M, fun _ ⟨x, hx⟩ ↦ by
    dsimp only at hx ⊢
    rw [← hx, iteratedDeriv_const_smul_field, norm_smul,
      mul_left_comm |(Real.log x.1) ^ a| ‖c‖ ‖iteratedDeriv b f x.1‖]
    exact mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) (norm_nonneg c)⟩

/-- $S(\mathbb{R}_+^\times)$ is closed under differentiation. -/
theorem IsSchwartzMulPos.deriv {f : ℝ → ℂ} (hf : IsSchwartzMulPos f) :
    IsSchwartzMulPos (deriv f) :=
  ⟨hf.1.deriv_of_isOpen isOpen_Ioi (by simp), fun a b ↦ by
    simpa only [iteratedDeriv_succ'] using hf.2 a (b + 1)⟩

/-! ### 2. The Space $\mathcal{H}_-$ and Euler Differential Operator $D$ -/

private lemma abs_log_pow_le_rpow {x : ℝ} (hx : 0 < x) (a : ℕ) :
    |(Real.log x) ^ a| ≤ (2 : ℝ) ^ a * x ^ (a : ℝ) + (2 : ℝ) ^ a * x ^ (-(a : ℝ)) := by
  rw [abs_pow]; rcases le_total 1 x with hx1 | hx1
  · have hlog : |Real.log x| ≤ 2 * x := by
      rw [abs_of_nonneg (Real.log_nonneg hx1)]
      linarith [Real.log_le_sub_one_of_pos hx, (inv_le_one_of_one_le₀ hx1).trans hx1]
    have h1 : |Real.log x| ^ a ≤ (2 * x) ^ a := pow_le_pow_left₀ (abs_nonneg _) hlog a
    rw [mul_pow, ← Real.rpow_natCast x a] at h1
    exact h1.trans (le_add_of_nonneg_right (by positivity))
  · have hlog : |Real.log x| ≤ 2 * x⁻¹ := by
      rw [abs_of_nonpos (Real.log_nonpos hx.le hx1), ← Real.log_inv]
      linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hx),
        hx1.trans ((one_le_inv₀ hx).mpr hx1)]
    have h1 : |Real.log x| ^ a ≤ (2 * x⁻¹) ^ a := pow_le_pow_left₀ (abs_nonneg _) hlog a
    rw [mul_pow, inv_pow, ← Real.rpow_natCast x a, ← Real.rpow_neg hx.le] at h1
    exact h1.trans (le_add_of_nonneg_left (by positivity))

/-- Smoothness of `t ↦ (t : ℂ) ^ α` on `(0, ∞)`. -/
theorem contDiffOn_ofReal_cpow_Ioi (α : ℂ) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ (t : ℂ) ^ α) (Set.Ioi 0) :=
  ((Complex.contDiff_exp (n := ∞)).comp_contDiffOn
    (((Complex.ofRealCLM.contDiff (n := ∞)).comp_contDiffOn
      (Real.contDiffOn_log.mono fun _ ht ↦ ne_of_gt ht)).mul
        (contDiffOn_const (c := α)))).congr
    fun t ht ↦ by
      simp only [Function.comp_apply, Complex.ofRealCLM_apply]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt ht)),
        ← Complex.ofReal_log (le_of_lt ht)]

private lemma exists_iteratedDeriv_ofReal_cpow (α : ℝ) (k : ℕ) :
    ∃ c : ℂ, ∀ x : ℝ, 0 < x →
      iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ (α : ℂ)) x = c * (x : ℂ) ^ ((α - k : ℝ) : ℂ) := by
  induction k with
  | zero => exact ⟨1, fun _ _ ↦ by simp⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih; refine ⟨c * ((α - k : ℝ) : ℂ), fun x hx ↦ ?_⟩
    have hd : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ) ^ ((α - k : ℝ) : ℂ))
        (c * (((α - k : ℝ) : ℂ) * (x : ℂ) ^ (((α - k : ℝ) : ℂ) - 1))) x := by
      simpa using (((hasDerivAt_id (x : ℂ)).cpow_const
        (Or.inl (by simpa using hx : 0 < ((x : ℂ)).re))).comp_ofReal).const_mul c
    rw [iteratedDeriv_succ,
      Filter.EventuallyEq.deriv_eq
        (Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)) hc),
      hd.deriv, show (((α - k : ℝ) : ℂ) - 1) = ((α - ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ) by
        push_cast; ring]
    ring

/-- Leibniz propagation of power-weighted iterated derivative bounds under multiplication by
`t ↦ (t : ℂ) ^ (r : ℂ)`. -/
theorem bddAbove_cpow_mul_iteratedDeriv_of_bdd {S : Set ℝ} (hS : S ⊆ Set.Ioi 0)
    (r : ℝ) {F : ℝ → ℂ} (hF : ContDiffOn ℝ ∞ F (Set.Ioi 0)) (b : ℕ) (α : ℝ) (hbdd : ∀ k ≤ b,
      BddAbove (Set.range fun x : S ↦ x.1 ^ (α + r - ((b - k : ℕ) : ℝ)) *
        ‖iteratedDeriv k F x.1‖)) :
    BddAbove (Set.range fun x : S ↦
      x.1 ^ α * ‖iteratedDeriv b (fun t : ℝ ↦ (t : ℂ) ^ (r : ℂ) * F t) x.1‖) := by
  let ck : ℕ → ℂ := fun k ↦ (exists_iteratedDeriv_ofReal_cpow r k).choose
  obtain ⟨M, hM⟩ := bddAbove_range_sum (Finset.range (b + 1)) (fun k (x : S) ↦
      (b.choose k : ℝ) * ‖ck k‖ * (x.1 ^ (α + r - k) * ‖iteratedDeriv (b - k) F x.1‖))
    fun k hk ↦ by
      obtain ⟨M, hM⟩ := hbdd (b - k) (Nat.sub_le b k)
      rw [Nat.sub_sub_self (Finset.mem_range_succ_iff.mp hk)] at hM
      exact ⟨(b.choose k : ℝ) * ‖ck k‖ * M, fun _ ⟨x, hx⟩ ↦
        hx ▸ mul_le_mul_of_nonneg_left (hM ⟨x, rfl⟩) (by positivity)⟩
  refine ⟨M, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢; have hx0 : 0 < x.1 := hS x.2
  rw [← hx, show (fun t : ℝ ↦ (t : ℂ) ^ (r : ℂ) * F t) = (fun t : ℝ ↦ (t : ℂ) ^ (r : ℂ)) * F from
      rfl, iteratedDeriv_mul (contDiffAt_of_contDiffOn_Ioi (contDiffOn_ofReal_cpow_Ioi r) hx0 b)
      (contDiffAt_of_contDiffOn_Ioi hF hx0 b)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Real.rpow_nonneg hx0.le α)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hM ⟨x, rfl⟩)
  change x.1 ^ α * ‖(b.choose k : ℂ) * iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ (r : ℂ)) x.1 *
      iteratedDeriv (b - k) F x.1‖ ≤
    (b.choose k : ℝ) * ‖ck k‖ * (x.1 ^ (α + r - k) * ‖iteratedDeriv (b - k) F x.1‖)
  rw [(exists_iteratedDeriv_ofReal_cpow r k).choose_spec x.1 hx0, norm_mul, norm_mul,
    Complex.norm_natCast, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.ofReal_re]
  refine le_of_eq ?_
  have hrpow : x.1 ^ (α + r - (k : ℝ)) = x.1 ^ α * x.1 ^ (r - (k : ℝ)) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  rw [hrpow]; change _ = _; ring

/-- Membership predicate for $\mathcal{H}_-$: $f$ vanishes on $(-\infty, 0]$ and
$x \mapsto x^\alpha f(x)$ lies in $S(\mathbb{R}_+^\times)$ for every $\alpha \in \mathbb{R}$. -/
def IsHMinus (f : ℝ → ℂ) : Prop :=
  (∀ x ≤ 0, f x = 0) ∧ ∀ α : ℝ, IsSchwartzMulPos (fun x ↦ (x : ℂ) ^ (α : ℂ) * f x)

/-- Definitional equality for `IsHMinus`. -/
lemma isHMinus_def (f : ℝ → ℂ) : IsHMinus f =
    ((∀ x ≤ 0, f x = 0) ∧ ∀ α : ℝ, IsSchwartzMulPos (fun x ↦ (x : ℂ) ^ (α : ℂ) * f x)) := by rfl

/-- Unfolding equivalence for `IsHMinus`. -/
theorem isHMinus_iff (f : ℝ → ℂ) : IsHMinus f ↔
    (∀ x ≤ 0, f x = 0) ∧ ∀ α : ℝ, IsSchwartzMulPos (fun x ↦ (x : ℂ) ^ (α : ℂ) * f x) := by rfl

private lemma bddAbove_rpow_mul_iteratedDeriv_of_isHMinus {f : ℝ → ℂ} (hf : IsHMinus f) (b : ℕ) :
    ∀ α : ℝ, BddAbove (Set.range fun x : Set.Ioi (0 : ℝ) ↦ x.1 ^ α * ‖iteratedDeriv b f x.1‖) := by
  have hf_smooth : ContDiffOn ℝ ∞ f (Set.Ioi 0) := by
    simpa only [Complex.ofReal_zero, Complex.cpow_zero, one_mul] using (hf.2 0).1
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro α; let ck : ℕ → ℂ := fun k ↦ (exists_iteratedDeriv_ofReal_cpow α k).choose
    obtain ⟨M₀, hM₀⟩ := (hf.2 α).2 0 b
    obtain ⟨Ms, hMs⟩ := bddAbove_range_sum (Finset.Ico 1 (b + 1)) (fun k (x : Set.Ioi (0 : ℝ)) ↦
        (b.choose k : ℝ) * ‖ck k‖ * (x.1 ^ (α - k) * ‖iteratedDeriv (b - k) f x.1‖))
      fun k hk ↦ by
        obtain ⟨M, hM⟩ := ih (b - k)
          (Nat.sub_lt_self (Finset.mem_Ico.mp hk).1 (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2))
          (α - k)
        exact ⟨(b.choose k : ℝ) * ‖ck k‖ * M, fun _ ⟨x, hx⟩ ↦
          hx ▸ mul_le_mul_of_nonneg_left (hM (Set.mem_range_self x)) (by positivity)⟩
    refine ⟨M₀ + Ms, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢
    have hleib := iteratedDeriv_fun_mul
      (contDiffAt_of_contDiffOn_Ioi (contDiffOn_ofReal_cpow_Ioi α) x.2 b)
      (contDiffAt_of_contDiffOn_Ioi hf_smooth x.2 b)
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos b), Nat.choose_zero_right, iteratedDeriv_zero,
      Nat.cast_one, one_mul, Nat.sub_zero] at hleib
    have hM₀' := hM₀ ⟨x, rfl⟩; simp only [pow_zero, abs_one, one_mul] at hM₀'
    have hsum_le :
        ‖∑ k ∈ Finset.Ico 1 (b + 1), ↑(b.choose k) *
          iteratedDeriv k (fun t : ℝ ↦ (t : ℂ) ^ (α : ℂ)) x.1 * iteratedDeriv (b - k) f x.1‖ ≤
        ∑ k ∈ Finset.Ico 1 (b + 1),
          (b.choose k : ℝ) * ‖ck k‖ * (x.1 ^ (α - (k : ℝ)) * ‖iteratedDeriv (b - k) f x.1‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_)
      rw [(exists_iteratedDeriv_ofReal_cpow α k).choose_spec x.1 x.2, norm_mul, norm_mul,
        Complex.norm_natCast, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos x.2, Complex.ofReal_re]
      ring
    rw [← hx, show x.1 ^ α * ‖iteratedDeriv b f x.1‖ =
      ‖(x.1 : ℂ) ^ (α : ℂ) * iteratedDeriv b f x.1‖ by
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos x.2, Complex.ofReal_re],
      eq_sub_of_add_eq hleib.symm]
    exact (norm_sub_le _ _).trans (add_le_add hM₀' (hsum_le.trans (hMs (Set.mem_range_self x))))

/-- Characterization of `IsHMinus f` via smoothness on $(0, \infty)$ and uniform boundedness of
$x^\alpha \|f^{(b)}(x)\|$ on $(0, \infty)$ for $\alpha \in \mathbb{R}$ and $b \in \mathbb{N}$. -/
theorem isHMinus_iff_rpow_mul_iteratedDeriv_bdd (f : ℝ → ℂ) :
    IsHMinus f ↔ (∀ x ≤ 0, f x = 0) ∧ ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
      ∀ (α : ℝ) (b : ℕ), BddAbove
        (Set.range fun x : Set.Ioi (0 : ℝ) ↦ x.1 ^ α * ‖iteratedDeriv b f x.1‖) := by
  refine ⟨fun hf ↦ ⟨hf.1, by simpa only [Complex.ofReal_zero, Complex.cpow_zero, one_mul] using
    (hf.2 0).1, fun α b ↦ bddAbove_rpow_mul_iteratedDeriv_of_isHMinus hf b α⟩,
    fun ⟨h0, hsmooth, hbdd⟩ ↦ ⟨h0, fun α ↦ ⟨(contDiffOn_ofReal_cpow_Ioi α).mul hsmooth,
      fun a b ↦ ?_⟩⟩⟩
  obtain ⟨M₁, hM₁⟩ := bddAbove_cpow_mul_iteratedDeriv_of_bdd (Set.Subset.refl _) α hsmooth b
    (a : ℝ) (fun k _ ↦ hbdd (a + α - (b - k : ℕ)) k)
  obtain ⟨M₂, hM₂⟩ := bddAbove_cpow_mul_iteratedDeriv_of_bdd (Set.Subset.refl _) α hsmooth b
    (-(a : ℝ)) (fun k _ ↦ hbdd (-a + α - (b - k : ℕ)) k)
  refine ⟨(2 : ℝ) ^ a * M₁ + (2 : ℝ) ^ a * M₂, fun _ ⟨x, hx⟩ ↦ ?_⟩; dsimp only at hx ⊢; rw [← hx]
  exact ((mul_le_mul_of_nonneg_right (abs_log_pow_le_rpow x.2 a) (norm_nonneg _)).trans_eq
    (by ring)).trans (add_le_add (mul_le_mul_of_nonneg_left (hM₁ ⟨x, rfl⟩) (by positivity))
      (mul_le_mul_of_nonneg_left (hM₂ ⟨x, rfl⟩) (by positivity)))

/-- For every `f` satisfying `IsHMinus f` and every `α : ℝ`, `‖f x‖ * x ^ α` is uniformly
bounded on `(0, ∞)` by a positive constant. -/
theorem IsHMinus.norm_mul_rpow_le {f : ℝ → ℂ} (hf : IsHMinus f) (α : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ‖f x‖ * x ^ α ≤ C := by
  obtain ⟨M, hM⟩ := ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd f).mp hf).2.2 α 0
  refine ⟨max M 1, by positivity, fun x hx ↦ ?_⟩
  simpa only [iteratedDeriv_zero, mul_comm] using (hM ⟨⟨x, hx⟩, rfl⟩).trans (le_max_left M 1)

/-- For every `f` satisfying `IsHMinus f`, `α : ℝ`, and `b : ℕ`, `‖iteratedDeriv b f x‖ * x ^ α`
is uniformly bounded on `(0, ∞)` by a positive constant. -/
theorem IsHMinus.norm_iteratedDeriv_mul_rpow_le {f : ℝ → ℂ} (hf : IsHMinus f) (α : ℝ) (b : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ‖iteratedDeriv b f x‖ * x ^ α ≤ C := by
  obtain ⟨M, hM⟩ := ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd f).mp hf).2.2 α b
  exact ⟨max M 1, by positivity, fun x hx ↦ by
    rw [mul_comm]; exact (hM ⟨⟨x, hx⟩, rfl⟩).trans (le_max_left M 1)⟩

/-- Every function in $\mathcal{H}_-$ is differentiable at every positive real number. -/
theorem IsHMinus.differentiableAt_pos {f : ℝ → ℂ} (hf : IsHMinus f) {x : ℝ} (hx : 0 < x) :
    DifferentiableAt ℝ f x :=
  (contDiffAt_of_contDiffOn_Ioi
    ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd f).mp hf).2.1 hx 1).differentiableAt (by simp)

/-- The zero function belongs to $\mathcal{H}_-$. -/
theorem isHMinus_zero : IsHMinus (0 : ℝ → ℂ) := ⟨fun _ _ ↦ rfl, fun α ↦ by
  rw [show (fun x : ℝ ↦ (x : ℂ) ^ (α : ℂ) * (0 : ℝ → ℂ) x) = 0 from funext fun _ ↦ by simp]
  exact isSchwartzMulPos_zero⟩

/-- $\mathcal{H}_-$ is closed under pointwise addition. -/
theorem IsHMinus.add {f g : ℝ → ℂ} (hf : IsHMinus f) (hg : IsHMinus g) : IsHMinus (f + g) :=
  ⟨fun x hx ↦ by simp [hf.1 x hx, hg.1 x hx], fun α ↦ by
    rw [show (fun x : ℝ ↦ (x : ℂ) ^ (α : ℂ) * (f + g) x) =
      (fun x : ℝ ↦ (x : ℂ) ^ (α : ℂ) * f x) + fun x : ℝ ↦ (x : ℂ) ^ (α : ℂ) * g x from
        funext fun x ↦ by simp [mul_add]]
    exact (hf.2 α).add (hg.2 α)⟩

/-- $\mathcal{H}_-$ is closed under complex scalar multiplication. -/
theorem IsHMinus.smul {f : ℝ → ℂ} (c : ℂ) (hf : IsHMinus f) : IsHMinus (c • f) :=
  ⟨fun x hx ↦ by simp [hf.1 x hx], fun α ↦ by
    rw [show (fun x : ℝ ↦ (x : ℂ) ^ (α : ℂ) * (c • f) x) =
      c • fun x : ℝ ↦ (x : ℂ) ^ (α : ℂ) * f x from
        funext fun x ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring]
    exact (hf.2 α).smul c⟩

/-- The space $\mathcal{H}_-$ as a $\mathbb{C}$-submodule of `ℝ → ℂ`. -/
def HMinus : Submodule ℂ (ℝ → ℂ) where
  carrier := {f | IsHMinus f}
  add_mem' hf hg := IsHMinus.add hf hg
  zero_mem' := isHMinus_zero
  smul_mem' c _ hf := IsHMinus.smul c hf

/-- Coercion from `HMinus` to `ℝ → ℂ`. -/
instance : CoeFun HMinus (fun _ ↦ ℝ → ℂ) where coe f := f.1

/-- Constructor for `HMinus` from a proof of `IsHMinus`. -/
def HMinus.ofIsHMinus (f : ℝ → ℂ) (hf : IsHMinus f) : HMinus := ⟨f, hf⟩

/-- Evaluation of `HMinus.ofIsHMinus`. -/
@[simp] theorem HMinus.ofIsHMinus_apply (f : ℝ → ℂ) (hf : IsHMinus f) (x : ℝ) :
    (HMinus.ofIsHMinus f hf : ℝ → ℂ) x = f x := by rfl

/-- Membership characterization for `HMinus`. -/
@[simp] theorem HMinus.mem_iff (f : ℝ → ℂ) : f ∈ HMinus ↔ IsHMinus f := by rfl

/-- Extensionality for elements of `HMinus`. -/
@[ext] theorem HMinus.ext {f g : HMinus} (h : ∀ x : ℝ, f x = g x) : f = g := Subtype.ext (funext h)

/-- Membership witness for any element of `HMinus`. -/
theorem HMinus.isHMinus (f : HMinus) : IsHMinus (f : ℝ → ℂ) := f.2

/-- The fundamental Euler differential operator $Df(x) = -x f'(x)$ on $(0, \infty)$ (extended by
$0$ on $(-\infty, 0]$). -/
noncomputable def eulerDiffOp (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then -((x : ℂ) * deriv f x) else 0

/-- Definitional unfolding for `eulerDiffOp`. -/
theorem eulerDiffOp_def (f : ℝ → ℂ) (x : ℝ) :
    eulerDiffOp f x = if 0 < x then -((x : ℂ) * deriv f x) else 0 := by rfl

/-- Evaluation of `eulerDiffOp` at positive arguments. -/
@[simp, grind =] theorem eulerDiffOp_apply_pos {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    eulerDiffOp f x = -((x : ℂ) * deriv f x) := by
  exact ite_eq_left_of_eq_true _ _ (eq_true hx)

/-- Evaluation of `eulerDiffOp` at nonpositive arguments. -/
@[simp] theorem eulerDiffOp_apply_nonpos {f : ℝ → ℂ} {x : ℝ} (hx : x ≤ 0) :
    eulerDiffOp f x = 0 := by
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx))

private lemma iteratedDeriv_ofReal_mul_deriv {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (b : ℕ) : ∀ x : ℝ, 0 < x → iteratedDeriv b (fun t : ℝ ↦ (t : ℂ) * deriv f t) x =
      (x : ℂ) * iteratedDeriv (b + 1) f x + (b : ℂ) * iteratedDeriv b f x := by
  induction b with
  | zero => intro _ _; simp [iteratedDeriv_one]
  | succ b ih =>
    intro x hx
    have hd : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * iteratedDeriv (b + 1) f t +
        (b : ℂ) * iteratedDeriv b f t)
        (1 * iteratedDeriv (b + 1) f x + (x : ℂ) * iteratedDeriv (b + 1 + 1) f x +
          (b : ℂ) * iteratedDeriv (b + 1) f x) x :=
      (((hasDerivAt_id x).ofReal_comp.fun_mul
        (hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi hf (b + 1) hx)).fun_add
        ((hasDerivAt_iteratedDeriv_of_contDiffOn_Ioi hf b hx).const_mul (b : ℂ)))
    rw [iteratedDeriv_succ,
      Filter.EventuallyEq.deriv_eq
        (Filter.Eventually.mono (isOpen_Ioi.mem_nhds (Set.mem_Ioi.mpr hx)) ih),
      hd.deriv]
    push_cast; ring

/-- The Euler differential operator preserves $\mathcal{H}_-$. -/
theorem eulerDiffOp_mem_HMinus {f : ℝ → ℂ} (hf : IsHMinus f) : IsHMinus (eulerDiffOp f) := by
  rw [isHMinus_iff_rpow_mul_iteratedDeriv_bdd]
  have hf_smooth := ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd f).mp hf).2.1
  have heqOn : Set.EqOn (eulerDiffOp f) (fun t : ℝ ↦ -((t : ℂ) * deriv f t)) (Set.Ioi 0) :=
    fun _ hx ↦ eulerDiffOp_apply_pos hx
  refine ⟨fun _ hx ↦ eulerDiffOp_apply_nonpos hx,
    ((Complex.ofRealCLM.contDiff (n := ∞)).contDiffOn.mul
      (hf_smooth.deriv_of_isOpen isOpen_Ioi (by simp))).neg.congr heqOn, fun α b ↦ ?_⟩
  obtain ⟨M₁, hM₁⟩ := ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd f).mp hf).2.2 (α + 1) (b + 1)
  obtain ⟨M₂, hM₂⟩ := ((isHMinus_iff_rpow_mul_iteratedDeriv_bdd f).mp hf).2.2 α b
  exact ⟨M₁ + (b : ℝ) * M₂, fun _ ⟨x, hx⟩ ↦ by
    dsimp only at hx ⊢
    rw [← hx, heqOn.iteratedDeriv_of_isOpen isOpen_Ioi b x.2, iteratedDeriv_fun_neg, norm_neg,
      iteratedDeriv_ofReal_mul_deriv hf_smooth b x.1 x.2]
    exact ((mul_le_mul_of_nonneg_left (by
      simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg x.2.le, Complex.norm_natCast]
        using norm_add_le
          ((x.1 : ℂ) * iteratedDeriv (b + 1) f x.1) ((b : ℂ) * iteratedDeriv b f x.1))
      (Real.rpow_nonneg x.2.le α)).trans_eq (by
        rw [mul_add, ← mul_assoc, show x.1 ^ α * x.1 = x.1 ^ (α + 1) by
          rw [Real.rpow_add x.2, Real.rpow_one]]; ring)).trans
      (add_le_add (hM₁ ⟨x, rfl⟩) (mul_le_mul_of_nonneg_left (hM₂ ⟨x, rfl⟩) (Nat.cast_nonneg b)))⟩

/-- The Euler differential operator $D$ as a $\mathbb{C}$-linear endomorphism of $\mathcal{H}_-$. -/
noncomputable def eulerDiffLinear : HMinus →ₗ[ℂ] HMinus where
  toFun f := HMinus.ofIsHMinus (eulerDiffOp f) (eulerDiffOp_mem_HMinus (HMinus.isHMinus f))
  map_add' f g := by
    ext x; rcases le_or_gt x 0 with hx | hx
    · simp [hx]
    · simp only [HMinus.ofIsHMinus_apply, eulerDiffOp_apply_pos hx,
        AddMemClass.coe_add, Pi.add_apply]
      rw [deriv_add ((HMinus.isHMinus f).differentiableAt_pos hx)
        ((HMinus.isHMinus g).differentiableAt_pos hx)]
      ring
  map_smul' c f := by
    ext x; rcases le_or_gt x 0 with hx | hx
    · simp [hx]
    · simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, HMinus.ofIsHMinus_apply, eulerDiffOp_apply_pos hx]
      rw [deriv_const_smul c ((HMinus.isHMinus f).differentiableAt_pos hx), smul_eq_mul]; ring

/-- Pointwise evaluation of `eulerDiffLinear`. -/
@[simp] theorem eulerDiffLinear_apply (f : HMinus) (x : ℝ) :
    eulerDiffLinear f x = eulerDiffOp f x := by rfl

/-! ### 3. Zeta Summation, Möbius Inversion, and Dirichlet Kernel Operators -/

/-- The zeta summation operator $Zf(x) = \sum_{n=1}^\infty f(nx)$ for $x > 0$ (and $0$ for
$x \le 0$). -/
noncomputable def zetaOp (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  if 0 < x then ∑' n : ℕ+, f ((n : ℝ) * x) else 0

/-- Definitional unfolding for `zetaOp`. -/
theorem zetaOp_def (f : ℝ → ℂ) (x : ℝ) :
    zetaOp f x = if 0 < x then ∑' n : ℕ+, f ((n : ℝ) * x) else 0 := by rfl

/-- Evaluation of `zetaOp` at positive arguments. -/
@[simp, grind =] theorem zetaOp_apply_pos {f : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    zetaOp f x = ∑' n : ℕ+, f ((n : ℝ) * x) := by
  exact ite_eq_left_of_eq_true _ _ (eq_true hx)

/-- Evaluation of `zetaOp` at nonpositive arguments. -/
@[simp] theorem zetaOp_apply_nonpos {f : ℝ → ℂ} {x : ℝ} (hx : x ≤ 0) :
    zetaOp f x = 0 := by
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx))

/-- The formal Möbius inverse $Z^{-1}F(x) = \sum_{n=1}^\infty \mu(n) F(n|x|)$ for $x \neq 0$,
vanishing at $x = 0$. -/
noncomputable def zetaInv (F : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x = 0 then 0 else ∑' n : ℕ+, (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * |x|)

/-- Definitional unfolding for `zetaInv`. -/
theorem zetaInv_def (F : ℝ → ℂ) (x : ℝ) : zetaInv F x = if x = 0 then 0 else
    ∑' n : ℕ+, (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * |x|) := by rfl

/-- `zetaInv F` vanishes at `0`. -/
@[simp] theorem zetaInv_zero (F : ℝ → ℂ) : zetaInv F 0 = 0 := by
  exact ite_eq_left_of_eq_true _ _ (eq_true rfl)

/-- `zetaInv F` is an even function on `ℝ`. -/
@[simp] theorem zetaInv_neg (F : ℝ → ℂ) (x : ℝ) : zetaInv F (-x) = zetaInv F x := by
  simp [zetaInv, abs_neg]

/-- Evaluation of `zetaInv` at positive arguments. -/
@[simp, grind =] theorem zetaInv_apply_pos {F : ℝ → ℂ} {x : ℝ} (hx : 0 < x) :
    zetaInv F x = ∑' n : ℕ+, (ArithmeticFunction.moebius n : ℂ) * F ((n : ℝ) * x) := by
  simp [zetaInv, hx.ne', abs_of_pos hx]

/-- The Dirichlet-kernel obstruction function
$\delta_{l, F}(x) = \int_0^\infty Z^{-1}F(xt) \frac{\sin((2l+1)\pi t)}{\pi t} \, dt$ for $x > 0$
(and $0$ for $x \le 0$). -/
noncomputable def deltaF (l : ℕ) (F : ℝ → ℂ) (x : ℝ) : ℂ := if 0 < x then
  ∫ t in Set.Ioi (0 : ℝ), zetaInv F (x * t) *
    ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ) else 0

/-- Definitional unfolding for `deltaF`. -/
theorem deltaF_def (l : ℕ) (F : ℝ → ℂ) (x : ℝ) : deltaF l F x = if 0 < x then
    ∫ t in Set.Ioi (0 : ℝ), zetaInv F (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ) else 0 := by rfl

/-- Evaluation of `deltaF` at positive arguments. -/
@[simp, grind =] theorem deltaF_apply_pos (l : ℕ) (F : ℝ → ℂ) {x : ℝ} (hx : 0 < x) :
    deltaF l F x = ∫ t in Set.Ioi (0 : ℝ), zetaInv F (x * t) *
      ((Real.sin ((2 * (l : ℝ) + 1) * Real.pi * t) / (Real.pi * t) : ℝ) : ℂ) := by
  exact ite_eq_left_of_eq_true _ _ (eq_true hx)

/-- Evaluation of `deltaF` at nonpositive arguments. -/
@[simp] theorem deltaF_apply_nonpos (l : ℕ) (F : ℝ → ℂ) {x : ℝ} (hx : x ≤ 0) :
    deltaF l F x = 0 := by
  exact ite_eq_right_of_eq_false _ _ (eq_false (not_lt.mpr hx))

end Papers.arxiv_2404_11902
