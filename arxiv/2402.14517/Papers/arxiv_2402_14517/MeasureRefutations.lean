module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijiu Shang, Yang Xu, "The elliptical
   invariant tori of nearly integrable Hamiltonian system through symplectic algorithms",
   arXiv:2402.14517, https://arxiv.org/abs/2402.14517. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2402_14517.Defs

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Measure-Estimation Refutations for arXiv:2402.14517

Counterexamples under all standing and local hypotheses of Section 5 of Shang and Xu
(`arXiv:2402.14517`, 2024), refuting Theorems 5.1, 5.2, and 5.3, as well as the sublevel-set
measure claim for small $k$ (`main.tex:1018-1025`),
under standard Lean axioms.

The key observation is that Rüssmann non-degeneracy allows a constant first frequency component
$\omega_0(\xi) \equiv 1$ via
$h(y) = y_0 + \frac{1}{2} \sum_{j=1}^n y_j^2$, for which $\langle k, t \omega(\xi) \rangle - 2\pi l$
vanishes identically on $V = [-1, 1]^{n+1}$ whenever $t = 2\pi / N$ (with $k = N e_0$, $l = 1$),
and similarly for $\langle k, t \omega(\xi) \rangle - \theta_0^t - 2\pi l$ when
$N t = \arctan t + 2\pi$.
-/

namespace Papers.arxiv_2402_14517

public section

open scoped RealInnerProductSpace

/-- The $(n+1)$-dimensional integrable Hamiltonian
$h(y) = y_0 + \frac{1}{2} \sum_{j=1}^n y_j^2$, whose frequency map has constant first component
$\omega_0 \equiv 1$ while remaining Rüssmann non-degenerate on $[-1, 1]^{n+1}$. -/
noncomputable def resonantH (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  y 0 + (1 / 2 : ℝ) * ∑ j : Fin n, (y j.succ) ^ 2

lemma resonantH_def (n : ℕ) :
    resonantH n = fun y => y 0 + (1 / 2 : ℝ) * ∑ j : Fin n, (y j.succ) ^ 2 := by
  rfl

@[simp]
lemma resonantH_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    resonantH n y = y 0 + (1 / 2 : ℝ) * ∑ j : Fin n, (y j.succ) ^ 2 := by
  rfl

/-- The frequency map $\omega(\xi) = (1, \xi_1, \dots, \xi_n) = \nabla h(\xi)$ for the
resonant integrable Hamiltonian `resonantH n`. -/
def resonantOmega (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 (fun j : Fin n => ξ j.succ))

lemma resonantOmega_def (n : ℕ) :
    resonantOmega n = fun ξ => WithLp.toLp 2 (Fin.cons 1 (fun j : Fin n => ξ j.succ)) := by
  rfl

lemma resonantOmega_apply (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    resonantOmega n ξ = WithLp.toLp 2 (Fin.cons 1 (fun j : Fin n => ξ j.succ)) := by
  rfl

@[simp]
lemma resonantOmega_apply_zero (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    resonantOmega n ξ 0 = 1 := by
  simp [resonantOmega_apply]

@[simp]
lemma resonantOmega_apply_succ (n : ℕ) (ξ : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin n) :
    resonantOmega n ξ j.succ = ξ j.succ := by
  simp [resonantOmega_apply]

/-- The Hamiltonian `resonantH n` is real analytic everywhere on $\mathbb{R}^{n+1}$. -/
theorem analyticOnNhd_resonantH (n : ℕ) : AnalyticOnNhd ℝ (resonantH n) Set.univ := by
  intro y _
  have h0 : AnalyticAt ℝ (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z 0) y :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).analyticAt y
  have hsum : AnalyticAt ℝ
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) => ∑ j : Fin n, (z j.succ) ^ 2) y := by
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    exact ((EuclideanSpace.proj j.succ :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).analyticAt y).pow 2
  exact h0.fun_add (analyticAt_const.fun_mul hsum)

/-- The frequency map `resonantOmega n` equals the gradient $h'$ of `resonantH n`. -/
theorem fderiv_resonantH (n : ℕ) (y ξ : EuclideanSpace ℝ (Fin (n + 1))) :
    inner ℝ (resonantOmega n y) ξ = fderiv ℝ (resonantH n) y ξ := by
  have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z 0)
      (EuclideanSpace.proj (0 : Fin (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) y :=
    (EuclideanSpace.proj (0 : Fin (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
  have hsum : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin (n + 1)) => ∑ j : Fin n, (z j.succ) ^ 2)
      (∑ j : Fin n, (2 * y j.succ) •
        (EuclideanSpace.proj j.succ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) y := by
    refine HasFDerivAt.fun_sum fun j _ => ?_
    have hj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (n + 1)) => z j.succ)
        (EuclideanSpace.proj j.succ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) y :=
      (EuclideanSpace.proj j.succ :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).hasFDerivAt
    simpa [mul_comm, smul_smul] using hj.pow 2
  have htot : HasFDerivAt (resonantH n)
      ((EuclideanSpace.proj (0 : Fin (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ) +
        (1 / 2 : ℝ) • ∑ j : Fin n, (2 * y j.succ) •
          (EuclideanSpace.proj j.succ : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ)) y := by
    simpa [resonantH_def] using h0.fun_add (hsum.const_smul (1 / 2 : ℝ))
  rw [htot.fderiv]
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    EuclideanSpace.proj, PiLp.proj_apply, smul_eq_mul, Finset.mul_sum]
  rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [RCLike.inner_apply, conj_trivial, resonantOmega_apply_zero,
    resonantOmega_apply_succ, mul_one]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma unitBasis_mem_unitCube {m : ℕ} (i : Fin m) :
    (WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin m → ℝ)) ∈ unitCube m := by
  rw [mem_unitCube_iff]
  intro j
  by_cases hij : j = i
  · subst hij
    simp
  · simp [hij]

private lemma norm_unitBasis {m : ℕ} (i : Fin m) :
    ‖(WithLp.toLp 2 (Pi.single i (1 : ℝ) : Fin m → ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ j : Fin m, (Pi.single i (1 : ℝ) : Fin m → ℝ) j ^ 2 = 1 := by
    simp [Pi.single_apply]
  simp [Real.norm_eq_abs, hsum]

/-- `resonantOmega n` satisfies Rüssmann's non-degeneracy condition on `unitCube (n + 1)`. -/
theorem isRussmannNondegenerate_resonantOmega (n : ℕ) :
    IsRussmannNondegenerate (resonantOmega n) (unitCube (n + 1)) := by
  rw [isRussmannNondegenerate_def]
  intro y hy
  by_cases h0 : y 0 = 0
  · have hex : ∃ j : Fin n, y j.succ ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hy
      refine PiLp.ext ?_
      intro i
      refine Fin.cases h0 hno i
    obtain ⟨j, hj⟩ := hex
    refine ⟨WithLp.toLp 2 (Pi.single j.succ (1 : ℝ) : Fin (n + 1) → ℝ),
      unitBasis_mem_unitCube j.succ, ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp only [RCLike.inner_apply, conj_trivial, resonantOmega_apply_zero,
      resonantOmega_apply_succ]
    have hsum : ∑ i : Fin n, y i.succ * (Pi.single (j.succ) (1 : ℝ) : Fin (n + 1) → ℝ) i.succ =
        y j.succ := by
      have hsingle : ∀ i : Fin n,
          (Pi.single (j.succ) (1 : ℝ) : Fin (n + 1) → ℝ) i.succ = if i = j then 1 else 0 := by
        intro i
        simp [Pi.single_apply, Fin.succ_inj]
      simp_rw [hsingle, mul_ite, mul_one, mul_zero]
      simp
    rw [h0, zero_mul, zero_add, hsum]
    exact hj
  · refine ⟨0, zero_mem_unitCube (n + 1), ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_succ]
    simp [h0]

/-- `resonantOmega n` satisfies Rüssmann's quantitative index/amount estimate (eq. (2.6)) on
`unitCube (n + 1)` with index $\bar{n} = 1$ and amount $\beta = \frac{1}{4(n + 1)}$. -/
theorem hasRussmannIndexAmount_resonantOmega (n : ℕ) :
    HasRussmannIndexAmount (resonantOmega n) (unitCube (n + 1)) 1 (1 / (4 * (n + 1 : ℝ))) := by
  rw [hasRussmannIndexAmount_def]
  refine ⟨by positivity, fun k hk ξ hξ => ?_⟩
  let L : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ :=
    ∑ j : Fin n, (k j.succ : ℝ) • EuclideanSpace.proj j.succ
  have hfun : (fun ζ : EuclideanSpace ℝ (Fin (n + 1)) => intDot k (resonantOmega n ζ)) =
      fun ζ => (k 0 : ℝ) + L ζ := by
    ext ζ
    rw [intDot_def, Fin.sum_univ_succ]
    simp only [resonantOmega_apply_zero, mul_one, resonantOmega_apply_succ, L,
      FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.proj, PiLp.proj_apply,
      smul_eq_mul]
  let S : ℝ := ∑ j : Fin n, |(k j.succ : ℝ)|
  have hk0 : (l1IntNorm k : ℝ) = |(k 0 : ℝ)| + S := by
    rw [l1IntNorm_def, Fin.sum_univ_succ]
    push_cast
    simp [S, Int.cast_abs]
  have hkpos : (0 : ℝ) < (l1IntNorm k : ℝ) := by
    exact_mod_cast l1IntNorm_pos_of_ne_zero hk
  by_cases hsmall : S ≤ (1 / 2 : ℝ) * |(k 0 : ℝ)|
  · refine ⟨0, Nat.zero_le 1, ?_⟩
    rw [hfun, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    have hLξ : |L ξ| ≤ S := by
      simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.proj,
        PiLp.proj_apply, smul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      have hξj : |ξ j.succ| ≤ 1 := abs_le.mpr (mem_unitCube_iff.mp hξ j.succ)
      exact mul_le_of_le_one_right (abs_nonneg _) hξj
    have htri : |(k 0 : ℝ)| - S ≤ |(k 0 : ℝ) + L ξ| := by
      have h1 : |(k 0 : ℝ)| - |L ξ| ≤ |(k 0 : ℝ) + L ξ| := by
        simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (k 0 : ℝ) (-L ξ)
      linarith
    have hn1 : (3 : ℝ) ≤ 4 * (n + 1 : ℝ) := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hbeta : (1 / (4 * (n + 1 : ℝ))) * (l1IntNorm k : ℝ) ≤ (1 / 3 : ℝ) * (l1IntNorm k : ℝ) := by
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hn1) hkpos.le
    have hlower : (1 / 3 : ℝ) * (l1IntNorm k : ℝ) ≤ |(k 0 : ℝ)| - S := by
      rw [hk0]
      linarith
    exact hbeta.trans (hlower.trans htri)
  · push Not at hsmall
    have hS_lower : (1 / 3 : ℝ) * (l1IntNorm k : ℝ) < S := by
      rw [hk0]
      linarith
    have hex : ∃ j : Fin n, (1 / (4 * (n + 1 : ℝ))) * (l1IntNorm k : ℝ) ≤ |(k j.succ : ℝ)| := by
      by_contra hno
      push Not at hno
      have hsum_le : S ≤ ∑ _j : Fin n, (1 / (4 * (n + 1 : ℝ))) * (l1IntNorm k : ℝ) :=
        Finset.sum_le_sum fun j _ => (hno j).le
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
      have hcoef : (n : ℝ) * (1 / (4 * (n + 1 : ℝ))) ≤ (1 / 4 : ℝ) := by
        have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        linarith
      have hle_quarter : (n : ℝ) * ((1 / (4 * (n + 1 : ℝ))) * (l1IntNorm k : ℝ)) ≤
          (1 / 4 : ℝ) * (l1IntNorm k : ℝ) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoef hkpos.le
      linarith
    obtain ⟨j, hj⟩ := hex
    refine ⟨1, le_rfl, ?_⟩
    have hfderiv : fderiv ℝ (fun ζ => (k 0 : ℝ) + L ζ) ξ = L := by
      have hd : HasFDerivAt (fun ζ => (k 0 : ℝ) + L ζ) L ξ := by
        simpa using (hasFDerivAt_const (k 0 : ℝ) ξ).fun_add L.hasFDerivAt
      exact hd.fderiv
    rw [hfun, norm_iteratedFDeriv_one, hfderiv]
    let ej : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (Pi.single j.succ (1 : ℝ) : Fin (n + 1) → ℝ)
    have hLej : ‖L ej‖ ≤ ‖L‖ * ‖ej‖ := L.le_opNorm ej
    rw [norm_unitBasis, mul_one] at hLej
    have heval : L ej = (k j.succ : ℝ) := by
      simp only [L, FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.proj,
        PiLp.proj_apply, smul_eq_mul, ej]
      have hsingle : ∀ i : Fin n,
          (Pi.single (j.succ) (1 : ℝ) : Fin (n + 1) → ℝ) i.succ = if i = j then 1 else 0 := by
        intro i
        simp [Pi.single_apply, Fin.succ_inj]
      simp_rw [hsingle, mul_ite, mul_one, mul_zero]
      simp
    rw [heval, Real.norm_eq_abs] at hLej
    exact hj.trans hLej

/-- `resonantOmega n` satisfies the Lipschitz condition (eq. (2.3)) everywhere with constant $1$. -/
theorem isFreqLipschitzOn_resonantOmega (n : ℕ) :
    IsFreqLipschitzOn (resonantOmega n) Set.univ 1 := by
  rw [isFreqLipschitzOn_def]
  refine ⟨by norm_num, fun ξ₁ _ ξ₂ _ => ?_⟩
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [PiLp.sub_apply, resonantOmega_apply_zero, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, resonantOmega_apply_succ]
  have hnonneg : 0 ≤ ‖ξ₁ 0 - ξ₂ 0‖ ^ 2 := sq_nonneg _
  linarith

/-- For $t = 2\pi / N$ ($N \ge 1$), the first Melnikov set $\bar{V}$ of `resonantOmega n`
on `unitCube (n + 1)` is empty whenever $0 < \gamma_0$. -/
lemma firstMelnikovSet_resonantOmega_eq_empty (n N : ℕ) (hN : 1 ≤ N)
    (γSeq : ℕ → ℝ) (τ : ℝ) (hγ : 0 < γSeq 0) :
    firstMelnikovSet (unitCube (n + 1)) (2 * Real.pi / (N : ℝ))
      (fun _ => resonantOmega n) γSeq τ = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro ξ hξ
  rw [mem_firstMelnikovSet_iff] at hξ
  have h0 := (mem_firstMelnikovStep_iff.mp (hξ 0)).2
  let k : Fin (n + 1) → ℤ := Fin.cons (N : ℤ) 0
  have hk : k ≠ 0 := by
    intro h
    have hz : k 0 = 0 := congrFun h 0
    simp [k] at hz
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hspec := h0 k hk 1
  have hnorm : l1IntNorm k = N := by
    rw [l1IntNorm_def, Fin.sum_univ_succ]
    simp [k]
  have hdot : intDot k ((2 * Real.pi / (N : ℝ)) • resonantOmega n ξ) = 2 * Real.pi := by
    rw [intDot_smul, intDot_def, Fin.sum_univ_succ]
    simp only [k, Fin.cons_zero, Int.cast_natCast, resonantOmega_apply_zero, mul_one,
      Fin.cons_succ, Pi.zero_apply, Int.cast_zero, resonantOmega_apply_succ, zero_mul,
      Finset.sum_const_zero, add_zero]
    field_simp [hNpos.ne']
  rw [hnorm, hdot, Int.cast_one, mul_one, sub_self, abs_zero] at hspec
  have hrhs_pos : 0 < (2 * Real.pi / (N : ℝ)) * γSeq 0 / ((N : ℝ) ^ τ) := by
    have ht : 0 < 2 * Real.pi / (N : ℝ) := div_pos (by positivity) hNpos
    have hpow : 0 < (N : ℝ) ^ τ := Real.rpow_pos_of_pos hNpos τ
    positivity
  linarith

private lemma exists_gamma_not_volume_le_linear (n : ℕ)
    {S : ℝ → Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hempty : ∀ γ > 0, S γ = ∅) (C : ℝ) :
    ∃ γ > 0, ¬ (MeasureTheory.volume (unitCube (n + 1) \ S γ) ≤ ENNReal.ofReal (C * γ)) := by
  let γ : ℝ := 1 / (max C 0 + 1)
  have hγ : 0 < γ := by positivity
  refine ⟨γ, hγ, ?_⟩
  rw [hempty γ hγ, Set.sdiff_empty, volume_unitCube]
  intro hle
  have hCγ : C * γ ≤ 1 := by
    have hden : 0 < max C 0 + 1 := by positivity
    have hC : C ≤ max C 0 + 1 := by linarith [le_max_left C 0]
    dsimp [γ]
    rw [mul_one_div, div_le_one hden]
    exact hC
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
    simpa using this
  have hle' : (2 : ℝ) ^ (n + 1) ≤ max (C * γ) 0 :=
    (ENNReal.ofReal_le_ofReal_iff (le_max_right (C * γ) 0)).mp
      (hle.trans (ENNReal.ofReal_le_ofReal (le_max_left (C * γ) 0)))
  have hmax : max (C * γ) 0 ≤ 1 := max_le hCγ (by norm_num)
  linarith

/-- Refutation of Theorem 5.1 (`\label{t1}`, `main.tex:782-800`): for any $n \ge 0$ and any
$t_0 > 0$, there exists $t \in (0, t_0)$ such that `resonantH n` and `resonantOmega n` satisfy
all standing and local hypotheses of Theorem 5.1 on `V = unitCube (n + 1)`, yet for every
$\gamma_0 > 0$ and $\tau \in \mathbb{R}$, $\bar{V} = \emptyset$,
$|V \setminus \bar{V}| = 2^{n+1} > 0$, $\bar{V}$ does not have positive measure, and no
linear bound $|V \setminus \bar{V}| \le C \gamma$ holds for small $\gamma > 0$. -/
theorem refute_theorem_5_1 (n : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ t ∈ Set.Ioo 0 t₀,
      let V := unitCube (n + 1)
      let ω := resonantOmega n
      let ωSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun _ => ω
      (IsCompact V ∧ IsConnected V ∧ (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ V ∧
        MeasureTheory.volume V = ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ∧
        AnalyticOnNhd ℝ (resonantH n) Set.univ ∧
        (∀ y ξ, inner ℝ (ω y) ξ = fderiv ℝ (resonantH n) y ξ) ∧
        IsRussmannNondegenerate ω V ∧
        HasRussmannIndexAmount ω V 1 (1 / (4 * (n + 1 : ℝ))) ∧
        IsFreqLipschitzOn ω Set.univ 1) ∧
      (∀ (γSeq : ℕ → ℝ) (τ : ℝ), 0 < γSeq 0 →
        firstMelnikovSet V t ωSeq γSeq τ = ∅ ∧
        MeasureTheory.volume (V \ firstMelnikovSet V t ωSeq γSeq τ) =
          ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ∧
        ¬ (0 < MeasureTheory.volume (firstMelnikovSet V t ωSeq γSeq τ))) ∧
      ∀ (C τ : ℝ), ∃ γ > 0,
        ¬ (MeasureTheory.volume (V \ firstMelnikovSet V t ωSeq (fun _ => γ) τ) ≤
          ENNReal.ofReal (C * γ)) := by
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / t₀)
  let N : ℕ := M + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMN : 2 * Real.pi / t₀ < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ M)
  have hlt : 2 * Real.pi / (N : ℝ) < t₀ := by
    rw [div_lt_iff₀ hNpos]
    have h1 := (div_lt_iff₀ ht₀).mp hMN
    linarith
  refine ⟨2 * Real.pi / (N : ℝ), ⟨div_pos (by positivity) hNpos, hlt⟩, ?_, ?_, ?_⟩
  · exact ⟨isCompact_unitCube (n + 1), isConnected_unitCube (n + 1), zero_mem_unitCube (n + 1),
      volume_unitCube (n + 1), analyticOnNhd_resonantH n, fderiv_resonantH n,
      isRussmannNondegenerate_resonantOmega n, hasRussmannIndexAmount_resonantOmega n,
      isFreqLipschitzOn_resonantOmega n⟩
  · intro γSeq τ hγ
    have hempty := firstMelnikovSet_resonantOmega_eq_empty n N hN γSeq τ hγ
    exact ⟨hempty, by rw [hempty, Set.sdiff_empty, volume_unitCube],
      by rw [hempty, MeasureTheory.measure_empty]; exact lt_irrefl 0⟩
  · intro C τ
    exact exists_gamma_not_volume_le_linear n
      (fun γ hγ => firstMelnikovSet_resonantOmega_eq_empty n N hN (fun _ => γ) τ hγ) C

/-- Refutation of Theorem 5.2 (`\label{t2}`, `main.tex:887-902`): for any $n, m \ge 0$ and any
$t_0 > 0$, there exists $t \in (0, \min(t_0, \frac{1}{m+1}))$ and $N \ge 10$ such that
`resonantOmega n` and `stdEllipticAngles (m + 1) t` satisfy all standing hypotheses including
strong elliptic non-resonance (eq. (2.2)), yet $N t - \arctan t - 2\pi = 0$, forcing
$\bar{\bar{V}} = \emptyset$, $|V \setminus \bar{\bar{V}}| = 2^{n+1}$, and refuting both
positivity of $|\bar{\bar{V}}|$ and any linear bound $|V \setminus \bar{\bar{V}}| \le C\gamma$. -/
theorem refute_theorem_5_2 (n m : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ (t : ℝ) (N : ℕ), t ∈ Set.Ioo 0 (min t₀ (1 / (m + 1 : ℝ))) ∧ 10 ≤ N ∧
      (N : ℝ) * t - Real.arctan t - 2 * Real.pi = 0 ∧
      let V := unitCube (n + 1)
      let ω := resonantOmega n
      let ωSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun _ => ω
      let θ := stdEllipticAngles (m + 1) t
      let θSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Fin (m + 1) → ℝ := fun _ _ => θ
      θ 0 = Real.arctan t ∧ IsStrongEllipticNonResonant θ ∧ IsEllipticNonResonant θ ∧
      IsRussmannNondegenerate ω V ∧ HasRussmannIndexAmount ω V 1 (1 / (4 * (n + 1 : ℝ))) ∧
      IsFreqLipschitzOn ω Set.univ 1 ∧
      (∀ (γSeq : ℕ → ℝ) (τ : ℝ), 0 < γSeq 1 →
        secondMelnikovSet V t ωSeq θSeq γSeq τ = ∅ ∧
        MeasureTheory.volume (V \ secondMelnikovSet V t ωSeq θSeq γSeq τ) =
          ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ∧
        ¬ (0 < MeasureTheory.volume (secondMelnikovSet V t ωSeq θSeq γSeq τ))) ∧
      ∀ (C τ : ℝ), ∃ γ > 0,
        ¬ (MeasureTheory.volume (V \ secondMelnikovSet V t ωSeq θSeq (fun _ => γ) τ) ≤
          ENNReal.ofReal (C * γ)) := by
  let b : ℝ := min t₀ (1 / (m + 1 : ℝ))
  have hb : 0 < b := lt_min ht₀ (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (3 * Real.pi / b)
  let N : ℕ := M + 10
  have hN10 : 10 ≤ N := Nat.le_add_left 10 M
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hMN : 3 * Real.pi / b < (N : ℝ) := by
    refine lt_of_lt_of_le hM ?_
    exact_mod_cast Nat.le_add_right M 10
  let hi : ℝ := 3 * Real.pi / (N : ℝ)
  have hhi_pos : 0 < hi := div_pos (by positivity) hNpos
  have hhi_lt_b : hi < b := by
    dsimp [hi]
    rw [div_lt_iff₀ hNpos]
    have h1 := (div_lt_iff₀ hb).mp hMN
    linarith
  let g : ℝ → ℝ := fun x => (N : ℝ) * x - Real.arctan x - 2 * Real.pi
  have hg_cont : ContinuousOn g (Set.Icc 0 hi) := by
    refine Continuous.continuousOn ?_
    exact ((continuous_const.mul continuous_id).sub Real.continuous_arctan).sub continuous_const
  have hg0 : g 0 < 0 := by
    simp [g, Real.arctan_zero, Real.pi_pos]
  have hghi : 0 < g hi := by
    have hmul : (N : ℝ) * hi = 3 * Real.pi := by
      dsimp [hi]
      field_simp [hNpos.ne']
    have harctan : Real.arctan hi < Real.pi / 2 := Real.arctan_lt_pi_div_two hi
    dsimp [g]
    rw [hmul]
    linarith [Real.pi_pos]
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g hi) := ⟨hg0.le, hghi.le⟩
  obtain ⟨t, ht_icc, hgt⟩ := intermediate_value_Icc hhi_pos.le hg_cont hzero_mem
  have ht_ne : t ≠ 0 := by
    intro h
    rw [h] at hgt
    exact hg0.ne hgt
  have ht_pos : 0 < t := lt_of_le_of_ne ht_icc.1 ht_ne.symm
  have ht_lt_b : t < b := lt_of_le_of_lt ht_icc.2 hhi_lt_b
  have ht_lt_inv : t < 1 / (m + 1 : ℝ) := lt_of_lt_of_le ht_lt_b (min_le_right _ _)
  have htm : t * (m + 1 : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp ht_lt_inv
  have hstrong : IsStrongEllipticNonResonant (stdEllipticAngles (m + 1) t) :=
    isStrongEllipticNonResonant_stdEllipticAngles ht_pos (by simpa using htm)
  have hθ0 : stdEllipticAngles (m + 1) t 0 = Real.arctan t := by
    rw [stdEllipticAngles_def]
    simp
  have hempty_all : ∀ (γSeq : ℕ → ℝ) (τ : ℝ), 0 < γSeq 1 →
      secondMelnikovSet (unitCube (n + 1)) t (fun _ => resonantOmega n)
        (fun _ _ => stdEllipticAngles (m + 1) t) γSeq τ = ∅ := by
    intro γSeq τ hγ
    rw [Set.eq_empty_iff_forall_notMem]
    intro ξ hξ
    rw [mem_secondMelnikovSet_iff] at hξ
    have h1 := (mem_secondMelnikovStep_iff.mp (hξ 0)).2
    let k : Fin (n + 1) → ℤ := Fin.cons (N : ℤ) 0
    have hk : k ≠ 0 := by
      intro h
      have hz : k 0 = 0 := congrFun h 0
      simp [k] at hz
    have hspec := h1 k hk 1 0
    have hnorm : l1IntNorm k = N := by
      rw [l1IntNorm_def, Fin.sum_univ_succ]
      simp [k]
    have hdot : intDot k (t • resonantOmega n ξ) = (N : ℝ) * t := by
      rw [intDot_smul, intDot_def, Fin.sum_univ_succ]
      simp [k, mul_comm]
    have hgt' : (N : ℝ) * t - Real.arctan t - 2 * Real.pi = 0 := hgt
    rw [hdot, hθ0, Int.cast_one, mul_one, hgt', abs_zero, hnorm] at hspec
    have hrhs_pos : 0 < t * γSeq 1 / ((N : ℝ) ^ τ) := by
      have hpow : 0 < (N : ℝ) ^ τ := Real.rpow_pos_of_pos hNpos τ
      positivity
    linarith
  refine ⟨t, N, ⟨ht_pos, ht_lt_b⟩, hN10, hgt, hθ0, hstrong, hstrong.toWeak,
    isRussmannNondegenerate_resonantOmega n, hasRussmannIndexAmount_resonantOmega n,
    isFreqLipschitzOn_resonantOmega n, ?_, ?_⟩
  · intro γSeq τ hγ
    have hempty := hempty_all γSeq τ hγ
    exact ⟨hempty, by rw [hempty, Set.sdiff_empty, volume_unitCube],
      by rw [hempty, MeasureTheory.measure_empty]; exact lt_irrefl 0⟩
  · intro C τ
    exact exists_gamma_not_volume_le_linear n (fun γ hγ => hempty_all (fun _ => γ) τ hγ) C

/-- Refutation of the small-$|k|$ claim in the proof of Theorem 5.2 (`main.tex:1018-1025`),
where the authors conclude $|V \setminus \bar{\bar{V}}''| = 0$ from the measure-zero vanishing locus
$|R''_{k,v,l,j}| = 0$: even for Kolmogorov-nondegenerate $\omega(\xi) = \xi$ on $V = [1, 2]$,
with $k = 1, l = 0, t = 1, \theta = 3/2$, the zero set $\{\xi \in [1, 2] \mid \xi - 3/2 = 0\}$ has
measure $0$, yet for $0 < \gamma < 1/2$ the sublevel set
$\{\xi \in [1, 2] \mid |\xi - 3/2| < \gamma\}$ has measure $2\gamma > 0$, forcing
$2\gamma \le |V \setminus \bar{\bar{V}}''_1|$. -/
theorem refute_theorem_5_2_small_k_claim {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) (τ : ℝ) :
    let V : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (1 : ℝ) 2}
    let ω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let θ : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun _ _ => (3 / 2 : ℝ)
    (IsCompact V ∧ IsConnected V ∧ IsRussmannNondegenerate ω V ∧
      HasRussmannIndexAmount ω V 1 1 ∧ IsFreqLipschitzOn ω Set.univ 1) ∧
    MeasureTheory.volume {ξ : ℝ | ξ ∈ Set.Icc (1 : ℝ) 2 ∧ ξ - 3 / 2 = 0} = 0 ∧
    MeasureTheory.volume {ξ : ℝ | ξ ∈ Set.Icc (1 : ℝ) 2 ∧ |ξ - 3 / 2| < γ} =
      ENNReal.ofReal (2 * γ) ∧
    0 < ENNReal.ofReal (2 * γ) ∧
    ENNReal.ofReal (2 * γ) ≤
      MeasureTheory.volume (V \ secondMelnikovStep V 1 ω θ γ τ) := by
  let V : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Icc (1 : ℝ) 2}
  let ω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
  let θ : EuclideanSpace ℝ (Fin 1) → Fin 1 → ℝ := fun _ _ => (3 / 2 : ℝ)
  have hV_pre : V = (EuclideanSpace.equiv (Fin 1) ℝ) ⁻¹'
      Set.univ.pi (fun _ : Fin 1 => Set.Icc (1 : ℝ) 2) := by
    ext ξ
    rw [Set.mem_preimage, Set.mem_univ_pi]
    simp only [V, Set.mem_ofPred_eq]
    constructor
    · intro h i
      fin_cases i
      exact h
    · intro h
      exact h 0
  have hcomp : IsCompact V := by
    rw [hV_pre]
    exact (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hconn : IsConnected V := by
    refine ⟨⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), by simp [V]⟩, ?_⟩
    have hconv : Convex ℝ V := by
      intro x hx y hy a b ha hb hab
      simp only [V, Set.mem_ofPred_eq, Set.mem_Icc, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul] at hx hy ⊢
      constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
    exact hconv.isPreconnected
  have hruss : IsRussmannNondegenerate ω V := by
    rw [isRussmannNondegenerate_def]
    intro y hy
    refine ⟨WithLp.toLp 2 (fun _ => (1 : ℝ)), by simp [V], ?_⟩
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp only [RCLike.inner_apply, conj_trivial]
    intro hy0
    apply hy
    refine PiLp.ext fun i => ?_
    fin_cases i
    simpa [ω] using hy0
  have hidx : HasRussmannIndexAmount ω V 1 1 := by
    rw [hasRussmannIndexAmount_def]
    refine ⟨by norm_num, fun k hk ξ _ => ?_⟩
    refine ⟨1, le_rfl, ?_⟩
    let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := (k 0 : ℝ) • EuclideanSpace.proj (0 : Fin 1)
    have hfun : (fun ζ : EuclideanSpace ℝ (Fin 1) => intDot k (ω ζ)) = fun ζ => L ζ := by
      ext ζ
      simp [L, ω, intDot_def]
    rw [hfun, norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    let e0 : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 (Pi.single 0 (1 : ℝ) : Fin 1 → ℝ)
    have h1 : ‖L e0‖ ≤ ‖L‖ * ‖e0‖ := L.le_opNorm e0
    rw [norm_unitBasis, mul_one] at h1
    have hL0 : L e0 = (k 0 : ℝ) := by
      simp [L, e0, EuclideanSpace.proj, PiLp.proj_apply]
    rw [hL0, Real.norm_eq_abs] at h1
    rw [l1IntNorm_def, Fin.sum_univ_one, one_mul]
    simpa [Int.cast_abs] using h1
  have hlip : IsFreqLipschitzOn ω Set.univ 1 := by
    rw [isFreqLipschitzOn_def]
    exact ⟨by norm_num, fun ξ₁ _ ξ₂ _ => by simp [ω]⟩
  have hzero : MeasureTheory.volume {ξ : ℝ | ξ ∈ Set.Icc (1 : ℝ) 2 ∧ ξ - 3 / 2 = 0} = 0 := by
    have heq : {ξ : ℝ | ξ ∈ Set.Icc (1 : ℝ) 2 ∧ ξ - 3 / 2 = 0} = {(3 / 2 : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, hx⟩; linarith
      · rintro rfl; norm_num
    rw [heq, Real.volume_singleton]
  have hsub_eq : {ξ : ℝ | ξ ∈ Set.Icc (1 : ℝ) 2 ∧ |ξ - 3 / 2| < γ} =
      Set.Ioo (3 / 2 - γ) (3 / 2 + γ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo, abs_sub_lt_iff]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsub_vol : MeasureTheory.volume {ξ : ℝ | ξ ∈ Set.Icc (1 : ℝ) 2 ∧ |ξ - 3 / 2| < γ} =
      ENNReal.ofReal (2 * γ) := by
    rw [hsub_eq, Real.volume_Ioo]
    congr 1
    ring
  have hpos_vol : 0 < ENNReal.ofReal (2 * γ) := ENNReal.ofReal_pos.mpr (by linarith)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {ξ | ξ 0 ∈ Set.Ioo (3 / 2 - γ) (3 / 2 + γ)}
  have hS_sub : S ⊆ V \ secondMelnikovStep V 1 ω θ γ τ := by
    intro ξ hξ
    simp only [S, Set.mem_ofPred_eq, Set.mem_Ioo] at hξ
    refine ⟨?_, ?_⟩
    · simp only [V, Set.mem_ofPred_eq, Set.mem_Icc]
      exact ⟨by linarith, by linarith⟩
    · intro hmem
      have hstep := (mem_secondMelnikovStep_iff.mp hmem).2
      let k : Fin 1 → ℤ := fun _ => 1
      have hk : k ≠ 0 := fun h => by have := congrFun h 0; simp [k] at this
      have hspec := hstep k hk 0 0
      have hnorm : l1IntNorm k = 1 := by simp [l1IntNorm_def, k]
      have hdot : intDot k ((1 : ℝ) • ω ξ) = ξ 0 := by
        simp [intDot_def, ω, k]
      rw [hnorm, hdot] at hspec
      simp only [Nat.cast_one, Real.one_rpow, div_one, one_mul, θ, Int.cast_zero, mul_zero,
        sub_zero] at hspec
      have habs : |ξ 0 - 3 / 2| < γ := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      linarith
  have hS_vol : MeasureTheory.volume S = ENNReal.ofReal (2 * γ) := by
    have hpre : (@WithLp.toLp 2 (Fin 1 → ℝ)) ⁻¹' S =
        Set.univ.pi (fun _ : Fin 1 => Set.Ioo (3 / 2 - γ) (3 / 2 + γ)) := by
      ext x
      simp [S, Fin.forall_fin_one]
    have hmeas : MeasurableSet S := by
      have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 1) => ξ 0) :=
        (EuclideanSpace.proj (0 : Fin 1) :
          EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).continuous
      exact measurableSet_Ioo.preimage hcont.measurable
    rw [← (PiLp.volume_preserving_toLp (Fin 1)).measure_preimage hmeas.nullMeasurableSet,
      hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
    simp only [Real.volume_Ioo, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
    congr 1
    ring
  refine ⟨⟨hcomp, hconn, hruss, hidx, hlip⟩, hzero, hsub_vol, hpos_vol, ?_⟩
  calc ENNReal.ofReal (2 * γ) = MeasureTheory.volume S := hS_vol.symm
    _ ≤ MeasureTheory.volume (V \ secondMelnikovStep V 1 ω θ γ τ) :=
      MeasureTheory.measure_mono hS_sub

/-- Refutation of Theorem 5.3 (`\label{t5}`, `main.tex:1044-1051`): for any $n, m \ge 0$ and any
$t_0 > 0$, there exists $t \in (0, \min(t_0, \frac{1}{m+1}))$ such that `resonantH n`,
`resonantOmega n`, and `stdEllipticAngles (m + 1) t` satisfy all standing hypotheses of Theorems
5.1, 5.2, and 5.3, yet for every $\gamma_0 > 0$ and $\tau \in \mathbb{R}$,
$V_\gamma = \emptyset$, $|V \setminus V_\gamma| = 2^{n+1}$, and neither positivity of $|V_\gamma|$
nor any linear bound $|V \setminus V_\gamma| \le C\gamma$ holds. -/
theorem refute_theorem_5_3 (n m : ℕ) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ t ∈ Set.Ioo 0 (min t₀ (1 / (m + 1 : ℝ))),
      let V := unitCube (n + 1)
      let ω := resonantOmega n
      let ωSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
        fun _ => ω
      let θ := stdEllipticAngles (m + 1) t
      let θSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → Fin (m + 1) → ℝ := fun _ _ => θ
      IsStrongEllipticNonResonant θ ∧ IsEllipticNonResonant θ ∧
      IsRussmannNondegenerate ω V ∧ HasRussmannIndexAmount ω V 1 (1 / (4 * (n + 1 : ℝ))) ∧
      IsFreqLipschitzOn ω Set.univ 1 ∧
      (∀ (γSeq : ℕ → ℝ) (τ : ℝ), 0 < γSeq 0 →
        fullMelnikovSet V t ωSeq θSeq γSeq τ = ∅ ∧
        MeasureTheory.volume (V \ fullMelnikovSet V t ωSeq θSeq γSeq τ) =
          ENNReal.ofReal ((2 : ℝ) ^ (n + 1)) ∧
        ¬ (0 < MeasureTheory.volume (fullMelnikovSet V t ωSeq θSeq γSeq τ))) ∧
      ∀ (C τ : ℝ), ∃ γ > 0,
        ¬ (MeasureTheory.volume (V \ fullMelnikovSet V t ωSeq θSeq (fun _ => γ) τ) ≤
          ENNReal.ofReal (C * γ)) := by
  let b : ℝ := min t₀ (1 / (m + 1 : ℝ))
  have hb : 0 < b := lt_min ht₀ (by positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * Real.pi / b)
  let N : ℕ := M + 1
  have hN : 1 ≤ N := Nat.le_add_left 1 M
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hMN : 2 * Real.pi / b < (N : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ M)
  let t : ℝ := 2 * Real.pi / (N : ℝ)
  have ht_pos : 0 < t := div_pos (by positivity) hNpos
  have ht_lt_b : t < b := by
    dsimp [t]
    rw [div_lt_iff₀ hNpos]
    have h1 := (div_lt_iff₀ hb).mp hMN
    linarith
  have ht_lt_inv : t < 1 / (m + 1 : ℝ) := lt_of_lt_of_le ht_lt_b (min_le_right _ _)
  have htm : t * (m + 1 : ℝ) < 1 := (lt_div_iff₀ (by positivity)).mp ht_lt_inv
  have hstrong : IsStrongEllipticNonResonant (stdEllipticAngles (m + 1) t) :=
    isStrongEllipticNonResonant_stdEllipticAngles ht_pos (by simpa using htm)
  have hempty_all : ∀ (γSeq : ℕ → ℝ) (τ : ℝ), 0 < γSeq 0 →
      fullMelnikovSet (unitCube (n + 1)) t (fun _ => resonantOmega n)
        (fun _ _ => stdEllipticAngles (m + 1) t) γSeq τ = ∅ := by
    intro γSeq τ hγ
    have hsub := fullMelnikovSet_subset_firstMelnikovSet (unitCube (n + 1)) t
      (fun _ => resonantOmega n) (fun _ _ => stdEllipticAngles (m + 1) t) γSeq τ
    exact Set.eq_empty_of_subset hsub (firstMelnikovSet_resonantOmega_eq_empty n N hN γSeq τ hγ)
  refine ⟨t, ⟨ht_pos, ht_lt_b⟩, hstrong, hstrong.toWeak,
    isRussmannNondegenerate_resonantOmega n, hasRussmannIndexAmount_resonantOmega n,
    isFreqLipschitzOn_resonantOmega n, ?_, ?_⟩
  · intro γSeq τ hγ
    have hempty := hempty_all γSeq τ hγ
    exact ⟨hempty, by rw [hempty, Set.sdiff_empty, volume_unitCube],
      by rw [hempty, MeasureTheory.measure_empty]; exact lt_irrefl 0⟩
  · intro C τ
    exact exists_gamma_not_volume_le_linear n (fun γ hγ => hempty_all (fun _ => γ) τ hγ) C

end

end Papers.arxiv_2402_14517
