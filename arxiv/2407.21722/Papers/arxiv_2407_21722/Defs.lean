module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ulrich Abel, Ana Maria Acu, Margareta
   Heilmann, Ioan Rasa, "Commutativity and spectral properties for a general class of
   Szasz-Mirakjan-Durrmeyer operators", arXiv:2407.21722, https://arxiv.org/abs/2407.21722.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Durrmeyer.SzaszMirakjan
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Generalized Szász–Mirakjan–Durrmeyer Operators: Core Definitions

Core definitions, integer-indexed basis $s_{n,k}$ ($k \in \mathbb{Z}$), exponential growth union
space $E = \bigcup_{A \ge 0} E_A$, the generalized Szász–Mirakjan–Durrmeyer operators $S_{n,j}$
($j \in \mathbb{Z}$), and the differential operators $\mathcal{D}_j^2$ and $\mathcal{D}_j^{2l}$.

## Main declarations

* `Papers.arxiv_2407_21722.expGrowthUnionSubmodule`: the union space
  $E = \bigcup_{A \ge 0} E_A$ as an $\mathbb{R}$-submodule of $\mathbb{R} \to \mathbb{R}$.
* `Papers.arxiv_2407_21722.szaszBasisZ`: integer-indexed basis $s_{n,k}(x)$ ($k \in \mathbb{Z}$),
  with derivative identity `hasDerivAt_szaszBasisZ` and moment integral
  `integral_szaszBasis_mul_pow_Ici`.
* `Papers.arxiv_2407_21722.szaszMirakjanDurrmeyer`: the operator $S_{n,j}$.
* `Papers.arxiv_2407_21722.diffOp2`, `Papers.arxiv_2407_21722.diffOp2Iter`: the differential
  operators $\mathcal{D}_j^2$ and $\mathcal{D}_j^{2l}$.

## Source correspondence

* `main.tex` Section 1 (Definition at L105–117, formulas at
  L120–165) and Section 3 (`\label{eq.X2}` at L475, `\label{eq.X3}` at L551).

## Formalization Notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set Topology

namespace Papers.arxiv_2407_21722

/-! ### 1. Exponential Growth Union Space $E$ -/

section GrowthSpace

/-- The union space $E = \bigcup_{A \ge 0} E_A$ of locally integrable functions on $[0, \infty)$ of
exponential growth, realized as an $\mathbb{R}$-submodule of $\mathbb{R} \to \mathbb{R}$. -/
def expGrowthUnionSubmodule : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∃ A : ℝ, 0 ≤ A ∧ f ∈ MeasureTheory.expGrowthSubmodule A}
  add_mem' := by
    rintro f g ⟨A₁, hA₁, hf⟩ ⟨A₂, hA₂, hg⟩
    refine ⟨max A₁ A₂, le_max_of_le_left hA₁, ?_⟩
    exact (MeasureTheory.expGrowthSubmodule (max A₁ A₂)).add_mem
      (MeasureTheory.expGrowthSubmodule_mono (le_max_left A₁ A₂) hf)
      (MeasureTheory.expGrowthSubmodule_mono (le_max_right A₁ A₂) hg)
  zero_mem' := ⟨0, le_rfl, (MeasureTheory.expGrowthSubmodule 0).zero_mem⟩
  smul_mem' := by
    rintro c f ⟨A, hA, hf⟩
    exact ⟨A, hA, (MeasureTheory.expGrowthSubmodule A).smul_mem c hf⟩

/-- Carrier set unfolding of `expGrowthUnionSubmodule`. -/
theorem expGrowthUnionSubmodule_def :
    (expGrowthUnionSubmodule : Set (ℝ → ℝ)) =
      {f | ∃ A : ℝ, 0 ≤ A ∧ f ∈ MeasureTheory.expGrowthSubmodule A} := by rfl

@[simp, grind =]
theorem mem_expGrowthUnionSubmodule_iff {f : ℝ → ℝ} :
    f ∈ expGrowthUnionSubmodule ↔ ∃ A : ℝ, 0 ≤ A ∧ f ∈ MeasureTheory.expGrowthSubmodule A := by
  rfl

/-- Every exponential growth space $E_A$ ($A \ge 0$) embeds into $E$. -/
theorem expGrowthSubmodule_le_expGrowthUnionSubmodule {A : ℝ} (hA : 0 ≤ A) :
    MeasureTheory.expGrowthSubmodule A ≤ expGrowthUnionSubmodule :=
  fun _ hf ↦ ⟨A, hA, hf⟩

end GrowthSpace

/-! ### 2. Integer-Indexed Szász–Mirakjan Basis and Moment Identities -/

section SzaszBasisZ

/-- The integer-indexed Szász–Mirakjan basis function $s_{n,k}(x)$, equal to
$\frac{(nx)^k}{k!} e^{-nx}$ for $k \ge 0$ and $0$ for $k < 0$. -/
noncomputable def szaszBasisZ (n : ℝ) (k : ℤ) (x : ℝ) : ℝ :=
  if 0 ≤ k then MeasureTheory.szaszBasis n k.toNat x else 0

/-- Unapplied function unfolding of `szaszBasisZ`. -/
theorem szaszBasisZ_def (n : ℝ) (k : ℤ) :
    szaszBasisZ n k = fun x ↦ if 0 ≤ k then MeasureTheory.szaszBasis n k.toNat x else 0 := by rfl

@[grind =]
theorem szaszBasisZ_apply (n : ℝ) (k : ℤ) (x : ℝ) :
    szaszBasisZ n k x = if 0 ≤ k then MeasureTheory.szaszBasis n k.toNat x else 0 := by rfl

@[simp, grind =]
theorem szaszBasisZ_of_natCast (n : ℝ) (k : ℕ) (x : ℝ) :
    szaszBasisZ n k x = MeasureTheory.szaszBasis n k x := by
  simp [szaszBasisZ_apply]

@[simp, grind =]
theorem szaszBasisZ_of_neg {n : ℝ} {k : ℤ} (hk : k < 0) (x : ℝ) :
    szaszBasisZ n k x = 0 := by
  simp [szaszBasisZ_apply, not_le.mpr hk]

@[simp, grind =]
theorem szaszBasisZ_at_zero (n : ℝ) (k : ℤ) :
    szaszBasisZ n k 0 = if k = 0 then 1 else 0 := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp [MeasureTheory.szaszBasis_zero_right]
  · have hneg : k < 0 := not_le.mp hk
    simp [hneg, hneg.ne]

/-- Nonnegativity of `szaszBasisZ n k x` for $0 \le n$, $0 \le x$, and $k \in \mathbb{Z}$. -/
theorem szaszBasisZ_nonneg {n x : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x) (k : ℤ) :
    0 ≤ szaszBasisZ n k x := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simpa using MeasureTheory.szaszBasis_nonneg hn hx m
  · simp [not_le.mp hk]

/-- Continuity of `szaszBasisZ n k` on $\mathbb{R}$. -/
@[fun_prop]
theorem continuous_szaszBasisZ (n : ℝ) (k : ℤ) : Continuous (szaszBasisZ n k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have heq : szaszBasisZ n m = MeasureTheory.szaszBasis n m := by
      ext x
      exact szaszBasisZ_of_natCast n m x
    rw [heq]
    exact MeasureTheory.continuous_szaszBasis n m
  · have heq : szaszBasisZ n k = fun _ ↦ (0 : ℝ) := by
      ext x
      exact szaszBasisZ_of_neg (not_le.mp hk) x
    rw [heq]
    exact continuous_const

/-- Smoothness ($C^\infty$) of `szaszBasisZ n k` on $\mathbb{R}$. -/
theorem contDiff_szaszBasisZ (n : ℝ) (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (szaszBasisZ n k) := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    have heq : szaszBasisZ n m =
        fun x ↦ (n * x) ^ m / (m.factorial : ℝ) * Real.exp (-(n * x)) := by
      ext x
      rw [szaszBasisZ_of_natCast, MeasureTheory.szaszBasis_apply]
    rw [heq]
    fun_prop
  · have heq : szaszBasisZ n k = fun _ ↦ (0 : ℝ) := by
      ext x
      exact szaszBasisZ_of_neg (not_le.mp hk) x
    rw [heq]
    exact contDiff_const

/-- Smoothness ($C^\infty$) of `MeasureTheory.szaszBasis n k` on $\mathbb{R}$. -/
theorem contDiff_szaszBasis (n : ℝ) (k : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (MeasureTheory.szaszBasis n k) := by
  have heq : MeasureTheory.szaszBasis n k = szaszBasisZ n k := by
    ext x
    exact (szaszBasisZ_of_natCast n k x).symm
  rw [heq]
  exact contDiff_szaszBasisZ n k

/-- Derivative identity for the Szász–Mirakjan basis (equation (1) in Section 1):
$s_{n,k}'(x) = n (s_{n,k-1}(x) - s_{n,k}(x))$ for all $k \in \mathbb{Z}$ and $n, x \in \mathbb{R}$.
-/
theorem hasDerivAt_szaszBasisZ (n : ℝ) (k : ℤ) (x : ℝ) :
    HasDerivAt (szaszBasisZ n k) (n * (szaszBasisZ n (k - 1) x - szaszBasisZ n k x)) x := by
  by_cases hk : 0 ≤ k
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rcases m with _ | m
    · have hneg1 : (0 : ℤ) - 1 < 0 := by omega
      have h0 : szaszBasisZ n (0 : ℤ) = fun t ↦ Real.exp ((-n) * t) := by
        ext t
        simp only [szaszBasisZ_apply, le_refl, ↓reduceIte, Int.toNat_zero,
          MeasureTheory.szaszBasis_zero_index]
        ring_nf
      have h0x : szaszBasisZ n (0 : ℤ) x = Real.exp (-(n * x)) := by
        simp only [szaszBasisZ_apply, le_refl, ↓reduceIte, Int.toNat_zero,
          MeasureTheory.szaszBasis_zero_index]
      change HasDerivAt (szaszBasisZ n (0 : ℤ)) (n * (szaszBasisZ n ((0 : ℤ) - 1) x -
        szaszBasisZ n (0 : ℤ) x)) x
      rw [szaszBasisZ_of_neg hneg1, h0x, h0]
      have hd := (Real.hasDerivAt_exp ((-n) * x)).comp x ((hasDerivAt_id' x).const_mul (-n))
      refine hd.congr_deriv ?_
      ring_nf
    · have hsub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
      rw [hsub, szaszBasisZ_of_natCast, szaszBasisZ_of_natCast,
        MeasureTheory.szaszBasis_apply, MeasureTheory.szaszBasis_apply]
      have heq : szaszBasisZ n ((m + 1 : ℕ) : ℤ) =
          fun t ↦ (n * t) ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-(n * t)) := by
        ext t
        rw [szaszBasisZ_of_natCast, MeasureTheory.szaszBasis_apply]
      rw [heq]
      have hpow : HasDerivAt (fun t ↦ (n * t) ^ (m + 1) / ((m + 1).factorial : ℝ))
          (((m + 1 : ℝ) * (n * x) ^ m * n) / ((m + 1).factorial : ℝ)) x := by
        have h1 := ((hasDerivAt_id' x).const_mul n).pow (m + 1)
        exact (h1.div_const ((m + 1).factorial : ℝ)).congr_deriv (by push_cast; ring)
      have hexp : HasDerivAt (fun t ↦ Real.exp (-(n * t))) (Real.exp (-(n * x)) * (-n)) x := by
        have h1 := (Real.hasDerivAt_exp ((-n) * x)).comp x ((hasDerivAt_id' x).const_mul (-n))
        refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
          dsimp; ring_nf)).congr_deriv ?_
        ring_nf
      refine (hpow.mul hexp).congr_deriv ?_
      have hfac : ((m + 1).factorial : ℝ) = (m + 1 : ℝ) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      rw [hfac]
      field_simp [hm1]
      ring
  · have hkneg : k < 0 := not_le.mp hk
    have hk1 : k - 1 < 0 := by omega
    rw [szaszBasisZ_of_neg hk1, szaszBasisZ_of_neg hkneg, sub_self, mul_zero]
    have heq : szaszBasisZ n k = fun _ ↦ (0 : ℝ) := by
      ext t
      exact szaszBasisZ_of_neg hkneg t
    rw [heq]
    exact hasDerivAt_const x 0

/-- Derivative identity in `deriv` form:
$\mathrm{deriv}(s_{n,k})(x) = n(s_{n,k-1}(x) - s_{n,k}(x))$. -/
theorem deriv_szaszBasisZ (n : ℝ) (k : ℤ) (x : ℝ) :
    deriv (szaszBasisZ n k) x = n * (szaszBasisZ n (k - 1) x - szaszBasisZ n k x) :=
  (hasDerivAt_szaszBasisZ n k x).deriv

/-- Algebraic shift identity $(k + 1) s_{n,k+1}(x) = n x s_{n,k}(x)$ for $k \in \mathbb{N}$. -/
theorem succ_mul_szaszBasis (n : ℝ) (k : ℕ) (x : ℝ) :
    ((k : ℝ) + 1) * MeasureTheory.szaszBasis n (k + 1) x =
      n * x * MeasureTheory.szaszBasis n k x := by
  have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  rw [MeasureTheory.szaszBasis_apply, MeasureTheory.szaszBasis_apply, hfac, pow_succ]
  field_simp [hk1]

/-- Integrability of $t \mapsto s_{n,l}(t) t^r$ on $[0, \infty)$ for $0 < n$ and
$l, r \in \mathbb{N}$. -/
theorem integrableOn_szaszBasis_mul_pow_Ici {n : ℝ} (hn : 0 < n) (l r : ℕ) :
    IntegrableOn (fun t ↦ MeasureTheory.szaszBasis n l t * t ^ r) (Set.Ici (0 : ℝ)) volume := by
  rw [← integrableOn_congr_set_ae Ioi_ae_eq_Ici]
  have heq : (fun t : ℝ ↦ MeasureTheory.szaszBasis n l t * t ^ r) =
      fun t ↦ n ^ l / (l.factorial : ℝ) * (t ^ (l + r) * Real.exp (-(n * t))) := by
    ext t
    rw [MeasureTheory.szaszBasis_apply, mul_pow, pow_add]
    ring
  rw [heq]
  exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi (l + r) hn).const_mul _

/-- Moment formula (equation (2) in Section 1):
$\int_0^\infty s_{n,l}(t) t^r\,dt = \frac{(l + r)!}{l!} n^{-r - 1}$ for $0 < n$ and
$l, r \in \mathbb{N}$. -/
theorem integral_szaszBasis_mul_pow_Ici {n : ℝ} (hn : 0 < n) (l r : ℕ) :
    ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n l t * t ^ r =
      ((l + r).factorial : ℝ) / (l.factorial : ℝ) * n ^ (-((r : ℤ) + 1)) := by
  rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
  have heq : ∀ t : ℝ, MeasureTheory.szaszBasis n l t * t ^ r =
      n ^ l / (l.factorial : ℝ) * (t ^ (l + r) * Real.exp (-(n * t))) := fun t ↦ by
    rw [MeasureTheory.szaszBasis_apply, mul_pow, pow_add]
    ring
  calc ∫ t in Set.Ioi (0 : ℝ), MeasureTheory.szaszBasis n l t * t ^ r
    _ = ∫ t in Set.Ioi (0 : ℝ),
          n ^ l / (l.factorial : ℝ) * (t ^ (l + r) * Real.exp (-(n * t))) :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ heq t
    _ = n ^ l / (l.factorial : ℝ) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (l + r) * Real.exp (-(n * t)) :=
        integral_const_mul _ _
    _ = n ^ l / (l.factorial : ℝ) * (((l + r).factorial : ℝ) / n ^ (l + r + 1)) := by
        rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi (l + r) hn]
    _ = ((l + r).factorial : ℝ) / (l.factorial : ℝ) * n ^ (-((r : ℤ) + 1)) := by
        have hn0 : n ≠ 0 := hn.ne'
        have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr l.factorial_ne_zero
        have hz : n ^ (-((r : ℤ) + 1)) = (n ^ (r + 1))⁻¹ := by
          rw [zpow_neg]
          norm_cast
        rw [hz, pow_add, pow_add, pow_add, pow_one]
        field_simp [hn0, hfac]

/-- Integrability of $t \mapsto s_{n,l}(t) e^{At}$ on $[0, \infty)$ for $A < n$. -/
theorem integrableOn_szaszBasis_mul_exp_Ici {A n : ℝ} (hAn : A < n) (l : ℕ) :
    IntegrableOn (fun t ↦ MeasureTheory.szaszBasis n l t * Real.exp (A * t))
      (Set.Ici (0 : ℝ)) volume := by
  have hsub : 0 < n - A := sub_pos.mpr hAn
  have heq : (fun t : ℝ ↦ MeasureTheory.szaszBasis n l t * Real.exp (A * t)) =
      fun t ↦ (n / (n - A)) ^ l * MeasureTheory.szaszBasis (n - A) l t := by
    ext t
    rw [MeasureTheory.szaszBasis_apply, MeasureTheory.szaszBasis_apply, mul_pow, mul_pow]
    have hexp : Real.exp (-(n * t)) * Real.exp (A * t) = Real.exp (-((n - A) * t)) := by
      rw [← Real.exp_add]; ring_nf
    have hne : n - A ≠ 0 := hsub.ne'
    calc n ^ l * t ^ l / (l.factorial : ℝ) * Real.exp (-(n * t)) * Real.exp (A * t)
      _ = n ^ l * t ^ l / (l.factorial : ℝ) * (Real.exp (-(n * t)) * Real.exp (A * t)) := by ring
      _ = (n / (n - A)) ^ l * ((n - A) ^ l * t ^ l / (l.factorial : ℝ) *
            Real.exp (-((n - A) * t))) := by
          rw [hexp, div_pow]
          field_simp [hne]
  rw [heq]
  exact (MeasureTheory.integrableOn_szaszBasis hsub l).const_mul _

/-- Exponential moment formula: $\int_0^\infty s_{n,l}(t) e^{At}\,dt =
\frac{n^l}{(n - A)^{l+1}}$ for $A < n$ and $l \in \mathbb{N}$. -/
theorem integral_szaszBasis_mul_exp_Ici {A n : ℝ} (hAn : A < n) (l : ℕ) :
    ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n l t * Real.exp (A * t) =
      n ^ l / (n - A) ^ (l + 1) := by
  have hsub : 0 < n - A := sub_pos.mpr hAn
  have heq : (fun t : ℝ ↦ MeasureTheory.szaszBasis n l t * Real.exp (A * t)) =
      fun t ↦ (n / (n - A)) ^ l * MeasureTheory.szaszBasis (n - A) l t := by
    ext t
    rw [MeasureTheory.szaszBasis_apply, MeasureTheory.szaszBasis_apply, mul_pow, mul_pow]
    have hexp : Real.exp (-(n * t)) * Real.exp (A * t) = Real.exp (-((n - A) * t)) := by
      rw [← Real.exp_add]; ring_nf
    have hne : n - A ≠ 0 := hsub.ne'
    calc n ^ l * t ^ l / (l.factorial : ℝ) * Real.exp (-(n * t)) * Real.exp (A * t)
      _ = n ^ l * t ^ l / (l.factorial : ℝ) * (Real.exp (-(n * t)) * Real.exp (A * t)) := by ring
      _ = (n / (n - A)) ^ l * ((n - A) ^ l * t ^ l / (l.factorial : ℝ) *
            Real.exp (-((n - A) * t))) := by
          rw [hexp, div_pow]
          field_simp [hne]
  rw [heq, integral_const_mul, MeasureTheory.integral_szaszBasis_Ici hsub l, div_pow, pow_succ]
  have hne : n - A ≠ 0 := hsub.ne'
  field_simp [hne]

/-- Integrability of $t \mapsto s_{n,l}(t) f(t)$ on $[0, \infty)$ for $f \in E_A$ and $A < n$. -/
theorem integrableOn_szaszBasis_mul_of_mem {A n : ℝ} (hAn : A < n) (l : ℕ) {f : ℝ → ℝ}
    (hf : f ∈ MeasureTheory.expGrowthSubmodule A) :
    IntegrableOn (fun t ↦ MeasureTheory.szaszBasis n l t * f t) (Set.Ici (0 : ℝ)) volume := by
  have hloc := (MeasureTheory.mem_expGrowthSubmodule_iff.mp hf).locallyIntegrableOn
  rcases (MeasureTheory.mem_expGrowthSubmodule_iff.mp hf).exists_bound with ⟨K, _, hbound⟩
  have hsub : 0 < n - A := sub_pos.mpr hAn
  have hmaj : IntegrableOn (fun t ↦ K * (|n| ^ l / (l.factorial : ℝ)) *
      (t ^ l * Real.exp (-((n - A) * t)))) (Set.Ici (0 : ℝ)) volume := by
    rw [← integrableOn_congr_set_ae Ioi_ae_eq_Ici]
    exact (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi l hsub).const_mul _
  refine Integrable.mono' hmaj
    ((MeasureTheory.continuous_szaszBasis n l).aestronglyMeasurable.mul
      hloc.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  have ht0 : 0 ≤ t := ht
  have hfac_abs : |(l.factorial : ℝ)| = l.factorial :=
    abs_of_pos (Nat.cast_pos.mpr l.factorial_pos)
  rw [Real.norm_eq_abs, abs_mul, MeasureTheory.szaszBasis_apply, abs_mul, abs_div, abs_pow,
    hfac_abs, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg ht0, mul_pow]
  have hexp : Real.exp (-(n * t)) * Real.exp (A * t) = Real.exp (-((n - A) * t)) := by
    rw [← Real.exp_add]; ring_nf
  calc |n| ^ l * t ^ l / (l.factorial : ℝ) * Real.exp (-(n * t)) * |f t|
    _ ≤ |n| ^ l * t ^ l / (l.factorial : ℝ) * Real.exp (-(n * t)) * (K * Real.exp (A * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht0) (by positivity)
    _ = K * (|n| ^ l / (l.factorial : ℝ)) * (t ^ l * (Real.exp (-(n * t)) * Real.exp (A * t))) :=
        by ring
    _ = K * (|n| ^ l / (l.factorial : ℝ)) * (t ^ l * Real.exp (-((n - A) * t))) := by rw [hexp]

end SzaszBasisZ

/-! ### 3. The Generalized Operator $S_{n,j}$ -/

section Operator

/-- The generalized Szász–Mirakjan–Durrmeyer operator $S_{n,j}$ (Definition 1):
$$(S_{n,j} f)(x) = f(0) \sum_{k=0}^{j-1} s_{n,k}(x) +
  \sum_{k=j}^{\infty} s_{n,k}(x)\,n \int_0^\infty s_{n,k-j}(t) f(t)\,dt,$$
indexed over the nonvanishing terms $k = \max(0, j) + m$. -/
noncomputable def szaszMirakjanDurrmeyer (n : ℝ) (j : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f 0 * (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x) +
    ∑' m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
      (n * ∫ t in Set.Ici (0 : ℝ),
        MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t)

/-- Unapplied function unfolding of `szaszMirakjanDurrmeyer`. -/
theorem szaszMirakjanDurrmeyer_def (n : ℝ) (j : ℤ) (f : ℝ → ℝ) :
    szaszMirakjanDurrmeyer n j f = fun x ↦
      f 0 * (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x) +
        ∑' m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
          (n * ∫ t in Set.Ici (0 : ℝ),
            MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t) := by rfl

@[grind =]
theorem szaszMirakjanDurrmeyer_apply (n : ℝ) (j : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    szaszMirakjanDurrmeyer n j f x =
      f 0 * (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x) +
        ∑' m : ℕ, MeasureTheory.szaszBasis n ((max 0 j).toNat + m) x *
          (n * ∫ t in Set.Ici (0 : ℝ),
            MeasureTheory.szaszBasis n ((max 0 (-j)).toNat + m) t * f t) := by rfl

/-- Exact equivalence with the $\mathbb{Z}$-indexed formula of Definition 1:
$(S_{n,j} f)(x) = f(0) \sum_{k=0}^{j-1} s_{n,k}(x) +
\sum_{k \ge j} s_{n,k}(x) n \int_0^\infty s_{n,k-j}(t) f(t)\,dt$. -/
theorem szaszMirakjanDurrmeyer_eq_tsum_int (n : ℝ) (j : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    szaszMirakjanDurrmeyer n j f x =
      f 0 * (∑ k ∈ Finset.range j.toNat, szaszBasisZ n k x) +
        ∑' k : ℤ, if j ≤ k then
          szaszBasisZ n k x * (n * ∫ t in Set.Ici (0 : ℝ), szaszBasisZ n (k - j) t * f t)
        else 0 := by
  let g : ℤ → ℝ := fun k ↦ if j ≤ k then
    szaszBasisZ n k x * (n * ∫ t in Set.Ici (0 : ℝ), szaszBasisZ n (k - j) t * f t) else 0
  let ι : ℕ → ℤ := fun m ↦ max 0 j + (m : ℤ)
  have hinj : Function.Injective ι := fun a b hab ↦ by
    dsimp [ι] at hab
    omega
  have hzero : Function.support g ⊆ Set.range ι := by
    intro k hk
    by_contra hmem
    apply hk
    dsimp [g]
    split_ifs with hjk
    · by_cases hk0 : 0 ≤ k
      · exfalso
        refine hmem ⟨(k - max 0 j).toNat, ?_⟩
        dsimp [ι]
        omega
      · rw [szaszBasisZ_of_neg (not_le.mp hk0), zero_mul]
    · rfl
  have hsum : (∑' m : ℕ, g (ι m)) = ∑' k : ℤ, g k :=
    hinj.tsum_eq hzero
  rw [szaszMirakjanDurrmeyer_apply]
  congr 1
  rw [← hsum]
  refine tsum_congr fun m ↦ ?_
  have hk_ge_j : j ≤ ι m := by dsimp [ι]; omega
  have hk_ge_0 : 0 ≤ ι m := by dsimp [ι]; omega
  have hkj_ge_0 : 0 ≤ ι m - j := by dsimp [ι]; omega
  have h1 : (ι m).toNat = (max 0 j).toNat + m := by dsimp [ι]; omega
  have h2 : (ι m - j).toNat = (max 0 (-j)).toNat + m := by dsimp [ι]; omega
  dsimp [g]
  simp only [hk_ge_j, ↓reduceIte, szaszBasisZ_apply, hk_ge_0, h1]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
  simp only [hkj_ge_0, ↓reduceIte, h2]

/-- Simplified representation of $S_{n,j}$ for $j \le 0$ (Section 1):
$(S_{n,j} f)(x) = \sum_{k=0}^\infty s_{n,k}(x)\,n \int_0^\infty s_{n,k-j}(t) f(t)\,dt$. -/
theorem szaszMirakjanDurrmeyer_of_nonpos {n : ℝ} {j : ℤ} (hj : j ≤ 0) (f : ℝ → ℝ) (x : ℝ) :
    szaszMirakjanDurrmeyer n j f x =
      ∑' k : ℕ, MeasureTheory.szaszBasis n k x *
        (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n (k + (-j).toNat) t * f t) := by
  have hj0 : j.toNat = 0 := Int.toNat_of_nonpos hj
  have hmax1 : (max 0 j).toNat = 0 := by omega
  have hmax2 : (max 0 (-j)).toNat = (-j).toNat := by omega
  rw [szaszMirakjanDurrmeyer_apply, hj0, hmax1, hmax2]
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add]
  refine tsum_congr fun k ↦ ?_
  rw [add_comm ((-j).toNat) k]

/-- Simplified representation of $S_{n,j}$ for $j \ge 0$. -/
theorem szaszMirakjanDurrmeyer_of_nonneg {n : ℝ} {j : ℤ} (hj : 0 ≤ j) (f : ℝ → ℝ) (x : ℝ) :
    szaszMirakjanDurrmeyer n j f x =
      f 0 * (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k x) +
        ∑' m : ℕ, MeasureTheory.szaszBasis n (j.toNat + m) x *
          (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n m t * f t) := by
  have hmax1 : (max 0 j).toNat = j.toNat := by omega
  have hmax2 : (max 0 (-j)).toNat = 0 := by omega
  rw [szaszMirakjanDurrmeyer_apply, hmax1, hmax2]
  simp only [zero_add]

/-- Value of $S_{n,j} f$ at $x = 0$ for $j \ge 1$: $(S_{n,j} f)(0) = f(0)$. -/
@[simp]
theorem szaszMirakjanDurrmeyer_at_zero (n : ℝ) {j : ℤ} (hj : 1 ≤ j) (f : ℝ → ℝ) :
    szaszMirakjanDurrmeyer n j f 0 = f 0 := by
  rw [szaszMirakjanDurrmeyer_of_nonneg (by omega)]
  have hj0 : 0 < j.toNat := by omega
  have hsum : (∑ k ∈ Finset.range j.toNat, MeasureTheory.szaszBasis n k 0) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk
      simp [MeasureTheory.szaszBasis_zero_right, hk]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hj0) hmem
  have htsum : (∑' m : ℕ, MeasureTheory.szaszBasis n (j.toNat + m) 0 *
      (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n m t * f t)) = 0 := by
    have h0 : ∀ m : ℕ, MeasureTheory.szaszBasis n (j.toNat + m) 0 *
        (n * ∫ t in Set.Ici (0 : ℝ), MeasureTheory.szaszBasis n m t * f t) = 0 := fun m ↦ by
      have hne : j.toNat + m ≠ 0 := by omega
      rw [MeasureTheory.szaszBasis_zero_right]
      split_ifs with h
      · exact absurd h hne
      · ring
    simp only [h0, tsum_zero]
  rw [hsum, htsum, mul_one, add_zero]

/-- Congruence of $S_{n,j} f$ under agreement of $f$ and $g$ on $[0, \infty)$. -/
theorem szaszMirakjanDurrmeyer_congr (n : ℝ) (j : ℤ) {f g : ℝ → ℝ}
    (hfg : ∀ t ≥ 0, f t = g t) (x : ℝ) :
    szaszMirakjanDurrmeyer n j f x = szaszMirakjanDurrmeyer n j g x := by
  rw [szaszMirakjanDurrmeyer_apply, szaszMirakjanDurrmeyer_apply, hfg 0 le_rfl]
  congr 1
  refine tsum_congr fun m ↦ ?_
  congr 2
  exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by rw [hfg t ht]

end Operator

/-! ### 4. Differential Operators $\mathcal{D}_j^2$ and $\mathcal{D}_j^{2l}$ -/

section DifferentialOperators

/-- On $(0, \infty)$, `iteratedDerivWithin k f (Set.Ici 0)` coincides with `iteratedDeriv k f`. -/
theorem iteratedDerivWithin_Ici_eq_of_pos (k : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    iteratedDerivWithin k f (Set.Ici 0) x = iteratedDeriv k f x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 x :=
      mem_of_superset (Ioi_mem_nhds hx) Ioi_subset_Ici_self
    rw [derivWithin_of_mem_nhds hnhds]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact ih hy

/-- The second-order differential operator $\mathcal{D}_j^2 = (1 - j) D + e_1 D^2$
(equation `eq.X2` in Section 3), using `Set.Ici 0` derivatives so its value on $[0, \infty)$
depends only on the restriction of $f$ to $[0, \infty)$. -/
noncomputable def diffOp2 (j : ℤ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 - (j : ℝ)) * derivWithin f (Set.Ici 0) x + x * iteratedDerivWithin 2 f (Set.Ici 0) x

/-- Unapplied function unfolding of `diffOp2`. -/
theorem diffOp2_def (j : ℤ) (f : ℝ → ℝ) :
    diffOp2 j f = fun x ↦
      (1 - (j : ℝ)) * derivWithin f (Set.Ici 0) x + x * iteratedDerivWithin 2 f (Set.Ici 0) x := by
  rfl

@[grind =]
theorem diffOp2_apply (j : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2 j f x =
      (1 - (j : ℝ)) * derivWithin f (Set.Ici 0) x + x * iteratedDerivWithin 2 f (Set.Ici 0) x := by
  rfl

/-- On $(0, \infty)$, `diffOp2 j f x` agrees with `(1 - j) * deriv f x + x * iteratedDeriv 2 f x`.
-/
theorem diffOp2_eq_deriv_of_pos (j : ℤ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    diffOp2 j f x = (1 - (j : ℝ)) * deriv f x + x * iteratedDeriv 2 f x := by
  have hnhds : Set.Ici (0 : ℝ) ∈ 𝓝 x :=
    mem_of_superset (Ioi_mem_nhds hx) Ioi_subset_Ici_self
  rw [diffOp2_apply, derivWithin_of_mem_nhds hnhds, iteratedDerivWithin_Ici_eq_of_pos 2 f hx]

/-- The iterated differential operator $\mathcal{D}_j^{2l} := e_j D^l(e_{l-j} D^l)$ for
$l \ge 1$, with $\mathcal{D}_j^0 = \mathrm{id}$ (equation `eq.X3` in Section 3). -/
noncomputable def diffOp2Iter (j : ℤ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f, x => f x
  | l + 1, f, x =>
    x ^ j * iteratedDerivWithin (l + 1)
      (fun t ↦ t ^ (((l + 1 : ℕ) : ℤ) - j) * iteratedDerivWithin (l + 1) f (Set.Ici 0) t)
      (Set.Ici 0) x

@[simp, grind =]
theorem diffOp2Iter_zero (j : ℤ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2Iter j 0 f x = f x := by rfl

@[grind =]
theorem diffOp2Iter_succ (j : ℤ) (l : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    diffOp2Iter j (l + 1) f x =
      x ^ j * iteratedDerivWithin (l + 1)
        (fun t ↦ t ^ (((l + 1 : ℕ) : ℤ) - j) * iteratedDerivWithin (l + 1) f (Set.Ici 0) t)
        (Set.Ici 0) x := by rfl

/-- On $(0, \infty)$, `diffOp2Iter j (l + 1) f x` agrees with ordinary `iteratedDeriv`. -/
theorem diffOp2Iter_succ_eq_deriv_of_pos (j : ℤ) (l : ℕ) (f : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    diffOp2Iter j (l + 1) f x =
      x ^ j * iteratedDeriv (l + 1)
        (fun t ↦ t ^ (((l + 1 : ℕ) : ℤ) - j) * iteratedDeriv (l + 1) f t) x := by
  rw [diffOp2Iter_succ]
  congr 1
  rw [iteratedDerivWithin_Ici_eq_of_pos (l + 1) _ hx]
  refine Filter.EventuallyEq.iteratedDeriv_eq (l + 1) ?_
  filter_upwards [Ioi_mem_nhds hx] with y hy
  rw [iteratedDerivWithin_Ici_eq_of_pos (l + 1) f hy]

end DifferentialOperators

end Papers.arxiv_2407_21722
