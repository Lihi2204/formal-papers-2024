module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Itay Londner, Máté
   Matolcsi, Gábor Somlai, "Functional tilings and the Coven-Meyerowitz tiling conditions",
   arXiv:2411.03854, https://arxiv.org/abs/2411.03854. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.IntegerTiling.IntegerBridge
public import PaperLib.Combinatorics.IntegerTiling.RealMask
public import PaperLib.Combinatorics.IntegerTiling.Tijdeman

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.TFAE

/-!
# Section 1: Tilings, Mask Polynomials, pd-Tilings, and Functional pd-Tilings

This module formalizes all core definitions, reductions, and Section 1.1–1.2 theorems from Kiss,
Londner, Matolcsi, and Somlai (*Functional Tilings and the Coven-Meyerowitz Tiling Conditions*,
`arXiv:2411.03854`, *Discrete Analysis* 2025:18, DOI: `10.19086/da.144131`), setting up:

1. **Integer and cyclic tilings, mask polynomials, step functions, and Coven–Meyerowitz**:
   Newman periodicity and cyclic reduction, translation normalization, complex/real mask
   polynomials, total weights, step-closed support of $\hat{\mathbf{1}}_A$, cyclotomic/Fourier
   tiling equivalences, the Coven–Meyerowitz theorem, and real `(T1)`/`(T2)` conditions.
2. **Weak tilings, pd-tilings, and functional pd-tilings**:
   nonnegative real-valued Fourier transforms `IsNonnegReal`, weak-tiling and pd-tiling
   complements, functional pd-tilings, unaveraged and averaged set autocorrelations, the positivity
   threshold $\delta_M = (M \varphi(M))^{-1}$, and the open/refuted problems of Section 1.

## Main declarations

* `Papers.arxiv_2411_03854.newman_periodicity_and_cyclic_reduction`,
  `Papers.arxiv_2411_03854.complexMaskPoly`, `Papers.arxiv_2411_03854.totalWeight`,
  `Papers.arxiv_2411_03854.isTiling_tfae_poly_cyclotomic_fourier`,
  `Papers.arxiv_2411_03854.covenMeyerowitzTheorem`: Section 1.1 integer and cyclic tiling
  equivalences and the Coven–Meyerowitz theorem.
* `Papers.arxiv_2411_03854.realPrimePowCyclotomicDivisors`,
  `Papers.arxiv_2411_03854.RealSatisfiesT1`,
  `Papers.arxiv_2411_03854.RealSatisfiesT2`: real Coven–Meyerowitz conditions `(T1)` and `(T2)`.
* `Papers.arxiv_2411_03854.IsNonnegReal`,
  `Papers.arxiv_2411_03854.IsWeakTilingComplement`, `Papers.arxiv_2411_03854.IsWeakTiling`,
  `Papers.arxiv_2411_03854.IsPdTilingComplement`, `Papers.arxiv_2411_03854.PdTiles`,
  `Papers.arxiv_2411_03854.IsFunctionalPdTiling`: weak, pd-, and functional pd-tiling
  predicates.
* `Papers.arxiv_2411_03854.setAutoCorrUnavg`,
  `Papers.arxiv_2411_03854.setAutoCorrDilate`,
  `Papers.arxiv_2411_03854.setAutoCorrAvg`,
  `Papers.arxiv_2411_03854.deltaLowerBound`: autocorrelation constructions and lower bound.
* `Papers.arxiv_2411_03854.PdTilingImpliesProperTilingProblem`,
  `Papers.arxiv_2411_03854.PdTilingCovenMeyerowitzProblem`,
  `Papers.arxiv_2411_03854.FunctionalPdTilingT2Problem`: the three Section 1 problems.

## Source correspondence

* `Final_version.tex` (`arXiv:2411.03854`):
  - Section 1.1, L187 (Newman periodicity and cyclic reduction):
    `newman_periodicity_and_cyclic_reduction`.
  - `\eqref{maskpoly}` (L196–205): `complexMaskPoly`, `eval_stdAddChar_neg_complexMaskPoly`.
  - `\eqref{fabs}` (L209–211): `totalWeight`, `totalWeight_eq_eval_one_and_dft_zero`.
  - `\label{stepf}` (L215–229): `gcdStratum_self_eq_singleton_zero`,
    `dft_setRealWeight_all_zero_or_all_ne_zero_on_gcdStratum`, `exists_vadd_zero_mem_isTiling`.
  - `\eqref{polytile}`, `\eqref{cycfact}`, `\eqref{fou}` (L232–243):
    `isTiling_tfae_poly_cyclotomic_fourier`.
  - `\eqref{cycfou}`, `\eqref{cycfou2}` (L247–254):
    `cyclotomic_dvd_setMaskPoly_iff_eval_zero`, `cyclotomic_dvd_setMaskPoly_iff_dft_zero`.
  - `\label{CMthm}` (L259–281) & L287: `covenMeyerowitzTheorem`,
    `realPrimePowCyclotomicDivisors`, `RealSatisfiesT1`, `RealSatisfiesT2`.
  - Section 1.2, L296, `\eqref{weaktile}` (L302–319):
    `IsWeakTilingComplement`, `IsWeakTiling`, `isWeakTilingComplement_of_isTiling`,
    `IsPdTilingComplement`, `PdTiles`, `isPdTilingComplement_iff_dft`,
    `cyclotomic_real_dvd_of_isPdTilingComplement`.
  - `\label{prob1}`, `\label{prob2}` (L340–347): `PdTilingImpliesProperTilingProblem`,
    `PdTilingCovenMeyerowitzProblem`.
  - Section 1.3, `\eqref{fweaktile}` (L359–364), `\eqref{avg}` (L374–377),
    `\eqref{eps}` (L397), `\label{prob3}` (L426–428): `IsFunctionalPdTiling`,
    `isFunctionalPdTiling_iff_dft_mul`, `setAutoCorrUnavg`, `setAutoCorrDilate`, `setAutoCorrAvg`,
    `deltaLowerBound`, `FunctionalPdTilingT2Problem`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped BigOperators Pointwise ArithmeticFunction.Moebius

namespace Papers.arxiv_2411_03854

/-! ### Section 1.1: Tilings of `ℤ` and `ℤ_M`, Mask Polynomials, and Coven–Meyerowitz -/

section IntroTilings

/-- **Newman's Periodicity and Cyclic Reduction**: if a finite set $A \subset \mathbb{Z}$ tiles
$\mathbb{Z}$ by translations with complement $T$, then $T$ is $M$-periodic for some $M > 0$,
$A$ injects into $\mathbb{Z}/M\mathbb{Z}$, $|A|\,|B| = M$, and $(A \bmod M) \oplus B =
\mathbb{Z}/M\mathbb{Z}$ is a cyclic tiling. -/
theorem newman_periodicity_and_cyclic_reduction (A : Finset ℤ) {T : Set ℤ}
    (hcomp : AddSubgroup.IsComplement (A : Set ℤ) T) :
    ∃ M : ℕ, 0 < M ∧ ∃ B : Finset (ZMod M),
      T = ZMod.periodicComplement M B ∧
      Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A ∧
      A.card * B.card = M ∧
      ZMod.IsTiling (A.image fun a : ℤ ↦ (a : ZMod M)) B := by
  obtain ⟨M, hper⟩ := AddSubgroup.IsComplement.exists_isPeriod_of_finset hcomp
  have hMpos : 0 < M := Int.isPeriod_pos hper
  have hMne : NeZero M := ⟨hMpos.ne'⟩
  obtain ⟨hinj, B, hTB, htile⟩ :=
    ZMod.exists_isTiling_of_isComplement_periodic (M := M) (Int.isPeriod_add_mem_iff hper) hcomp
  have hcard : A.card * B.card = M := by
    simpa [Finset.card_image_of_injOn hinj] using htile.card_mul_card
  exact ⟨M, hMpos, B, hTB, hinj, hcard, htile⟩

/-- By translation invariance, any cyclic tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ admits
translates $A' = t_1 + A$ and $B' = t_2 + B$ containing $0$ that still tile
$\mathbb{Z}/M\mathbb{Z}$. -/
theorem exists_vadd_zero_mem_isTiling {M : ℕ} {A B : Finset (ZMod M)}
    (h : ZMod.IsTiling A B) :
    ∃ A' B' : Finset (ZMod M),
      (∃ t₁ : ZMod M, A' = t₁ +ᵥ A) ∧
      (∃ t₂ : ZMod M, B' = t₂ +ᵥ B) ∧
      (0 : ZMod M) ∈ A' ∧ (0 : ZMod M) ∈ B' ∧ ZMod.IsTiling A' B' := by
  obtain ⟨a, ha⟩ := h.nonempty_left
  obtain ⟨b, hb⟩ := h.nonempty_right
  refine ⟨(-a) +ᵥ A, (-b) +ᵥ B, ⟨-a, rfl⟩, ⟨-b, rfl⟩, ?_, ?_,
    (h.vadd_left (-a)).vadd_right (-b)⟩
  · exact Finset.mem_vadd_finset.mpr ⟨a, ha, neg_add_cancel a⟩
  · exact Finset.mem_vadd_finset.mpr ⟨b, hb, neg_add_cancel b⟩

/-- Complex mask polynomial $F(X) = \sum_{z \in \mathbb{Z}/M\mathbb{Z}} f(z) X^{\mathrm{val}(z)}$
of a complex-valued function $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{C}$. -/
noncomputable def complexMaskPoly (M : ℕ) [NeZero M] (f : ZMod M → ℂ) : Polynomial ℂ :=
  ∑ z : ZMod M, Polynomial.monomial z.val (f z)

/-- Function-level definitional formula for `complexMaskPoly`. -/
theorem complexMaskPoly_def (M : ℕ) [NeZero M] (f : ZMod M → ℂ) :
    complexMaskPoly M f = ∑ z : ZMod M, Polynomial.monomial z.val (f z) := by rfl

/-- Total weight $|F| := F(1)$ of a real-valued function $f : \mathbb{Z}/M\mathbb{Z} \to
\mathbb{R}$. -/
noncomputable def totalWeight (M : ℕ) [NeZero M] (f : ZMod M → ℝ) : ℝ :=
  (ZMod.realMaskPoly M f).eval 1

/-- Definitional formula for `totalWeight`. -/
theorem totalWeight_def (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    totalWeight M f = (ZMod.realMaskPoly M f).eval 1 := by rfl

variable {M : ℕ} [NeZero M]

@[simp, grind =]
theorem eval_one_complexMaskPoly (f : ZMod M → ℂ) :
    (complexMaskPoly M f).eval 1 = ∑ z : ZMod M, f z := by
  simp [complexMaskPoly_def, eval_finsetSum]

/-- Evaluating `complexMaskPoly M f` at $\eta^{\mathrm{val}(\xi)} = e^{-2\pi i \xi / M}$
recovers the discrete Fourier transform $\hat{f}(\xi)$. -/
theorem eval_stdAddChar_neg_complexMaskPoly (f : ZMod M → ℂ) (ξ : ZMod M) :
    (complexMaskPoly M f).eval (ZMod.stdAddChar (-ξ)) = ZMod.dft f ξ := by
  rw [complexMaskPoly_def, eval_finsetSum, ZMod.dft_apply]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [eval_monomial, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_neg,
    smul_eq_mul, mul_comm]

/-- For $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$, `complexMaskPoly` of `Complex.ofReal ∘ f`
is the base change of `ZMod.realMaskPoly M f` to $\mathbb{C}[X]$. -/
theorem complexMaskPoly_ofReal (f : ZMod M → ℝ) :
    complexMaskPoly M (Complex.ofReal ∘ f) =
      (ZMod.realMaskPoly M f).map (algebraMap ℝ ℂ) := by
  rw [complexMaskPoly_def, ZMod.realMaskPoly_def, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ (Polynomial.map_monomial (algebraMap ℝ ℂ)).symm

@[simp, grind =]
theorem totalWeight_eq_sum (f : ZMod M → ℝ) :
    totalWeight M f = ∑ z : ZMod M, f z := by
  rw [totalWeight_def, ZMod.eval_one_realMaskPoly]

/-- Total-weight identity $|F| = F(1) = \sum_{z \in \mathbb{Z}/M\mathbb{Z}} f(z) =
\hat{f}(0)$. -/
theorem totalWeight_eq_eval_one_and_dft_zero (f : ZMod M → ℝ) :
    totalWeight M f = (ZMod.realMaskPoly M f).eval 1 ∧
      (ZMod.realMaskPoly M f).eval 1 = ∑ z : ZMod M, f z ∧
      ((∑ z : ZMod M, f z : ℝ) : ℂ) = ZMod.dft (Complex.ofReal ∘ f) 0 := by
  refine ⟨totalWeight_def M f, ZMod.eval_one_realMaskPoly f, ?_⟩
  rw [ZMod.dft_apply_zero]
  change ((∑ z : ZMod M, f z : ℝ) : ℂ) = ∑ z : ZMod M, (f z : ℂ)
  exact Complex.ofReal_sum Finset.univ f

@[grind =]
theorem totalWeight_setRealWeight (A : Finset (ZMod M)) :
    totalWeight M (ZMod.setRealWeight A) = (A.card : ℝ) := by
  rw [totalWeight_eq_sum, ZMod.sum_setRealWeight]

/-- The top step class $R_M = \{z \in \mathbb{Z}/M\mathbb{Z} : \gcd(\mathrm{val}(z), M) = M\}$
is the singleton $\{0\}$. -/
theorem gcdStratum_self_eq_singleton_zero :
    ZMod.gcdStratum M M = ({0} : Finset (ZMod M)) := by
  ext z
  simp only [ZMod.mem_gcdStratum_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ ?_, fun hz ↦ by subst hz; simp⟩
  have hdvd : M ∣ z.val := Nat.dvd_trans (dvd_of_eq h.symm) (Nat.gcd_dvd_left z.val M)
  have h0 : z.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt z)
  exact ZMod.val_injective M (by simpa using h0)

/-- For any finite subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ and any $m \mid M$,
$\hat{\mathbf{1}}_A$ is either identically zero on $R_m$ or nowhere zero on $R_m$. -/
theorem dft_setRealWeight_all_zero_or_all_ne_zero_on_gcdStratum (A : Finset (ZMod M)) (m : ℕ) :
    (∀ ξ ∈ ZMod.gcdStratum M m, ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ = 0) ∨
      (∀ ξ ∈ ZMod.gcdStratum M m, ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ ≠ 0) := by
  by_cases h : ∃ ξ ∈ ZMod.gcdStratum M m,
      ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ = 0
  · obtain ⟨ξ₀, hξ₀, hz₀⟩ := h
    refine Or.inl fun ξ hξ ↦ ?_
    have hgcd : Nat.gcd ξ₀.val M = Nat.gcd ξ.val M := by
      rw [ZMod.mem_gcdStratum_iff.mp hξ₀, ZMod.mem_gcdStratum_iff.mp hξ]
    exact ZMod.isStepClosed_iff.mp (ZMod.isStepClosed_zeroSet_dft_setRealWeight A) hgcd hz₀
  · refine Or.inr fun ξ hξ hzero ↦ h ⟨ξ, hξ, hzero⟩

/-- Four-way equivalence of cyclic tilings $A \oplus B = \mathbb{Z}/M\mathbb{Z}$:
1. $A \oplus B = \mathbb{Z}/M\mathbb{Z}$;
2. $A(X) B(X) \equiv \sum_{j = 0}^{M - 1} X^j \pmod{X^M - 1}$ in $\mathbb{Z}[X]$;
3. $|A|\,|B| = M$ and for every $m \mid M$ with $m \ne 1$, $\Phi_m(X) \mid A(X)$ or
   $\Phi_m(X) \mid B(X)$ in $\mathbb{Z}[X]$;
4. $|A|\,|B| = M$ and for every $0 \ne \xi \in \mathbb{Z}/M\mathbb{Z}$,
   $\hat{\mathbf{1}}_A(\xi) = 0$ or $\hat{\mathbf{1}}_B(\xi) = 0$. -/
theorem isTiling_tfae_poly_cyclotomic_fourier (A B : Finset (ZMod M)) :
    [ZMod.IsTiling A B,
      (X ^ M - 1 : Polynomial ℤ) ∣
        ZMod.setMaskPoly A * ZMod.setMaskPoly B - ∑ j ∈ Finset.range M, Polynomial.X ^ j,
      A.card * B.card = M ∧
        ∀ m : ℕ, m ∣ M → m ≠ 1 →
          Polynomial.cyclotomic m ℤ ∣ ZMod.setMaskPoly A ∨
            Polynomial.cyclotomic m ℤ ∣ ZMod.setMaskPoly B,
      A.card * B.card = M ∧
        ∀ ξ : ZMod M, ξ ≠ 0 →
          ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ = 0 ∨
            ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight B) ξ = 0].TFAE := by
  tfae_have 1 ↔ 2 := ZMod.isTiling_iff_setMaskPoly_mul_mod
  tfae_have 1 ↔ 3 := by
    rw [ZMod.isTiling_iff_card_and_cyclotomic_dvd]
    refine and_congr_right fun _ ↦ ⟨fun h m hm hm1 ↦ ?_, fun h m hm hm1 ↦ ?_⟩
    · have hm_mem : m ∈ M.divisors := Nat.mem_divisors.mpr ⟨hm, NeZero.ne M⟩
      exact (ZMod.cyclotomic_dvd_mul_iff (Nat.pos_of_mem_divisors hm_mem) _ _).mp
        (h m hm_mem hm1)
    · rcases h m (Nat.dvd_of_mem_divisors hm) hm1 with hA | hB
      · exact dvd_mul_of_dvd_left hA _
      · exact dvd_mul_of_dvd_right hB _
  tfae_have 1 ↔ 4 := by
    rw [ZMod.isTiling_iff_weightConv_setWeight]
    have hconv_eq :
        (ZMod.weightConv (ZMod.setWeight A) (ZMod.setWeight B) = fun _ ↦ 1) ↔
          ZMod.realConv (ZMod.setRealWeight A) (ZMod.setRealWeight B) = fun _ ↦ 1 := by
      simp only [funext_iff]
      refine forall_congr' fun z ↦ ?_
      have hcast :
          ZMod.realConv (ZMod.setRealWeight A) (ZMod.setRealWeight B) z =
            ((ZMod.weightConv (ZMod.setWeight B) (ZMod.setWeight A) z : ℤ) : ℝ) := by
        rw [ZMod.realConv_apply, ZMod.weightConv_apply, Int.cast_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Int.cast_mul, mul_comm, ZMod.setRealWeight_eq_intCast_setWeight,
          ZMod.setRealWeight_eq_intCast_setWeight]
      rw [ZMod.weightConv_comm, hcast, ← Int.cast_one (R := ℝ), Int.cast_inj]
    rw [hconv_eq, ZMod.realConv_eq_one_iff, ZMod.sum_setRealWeight, ZMod.sum_setRealWeight,
      ← Nat.cast_mul, Nat.cast_inj]
  tfae_finish

/-- Root-of-unity characterization of cyclotomic divisibility: for $m \mid M$ ($m \ne 0$),
$\Phi_m(X) \mid A(X)$ in $\mathbb{Z}[X]$ if and only if $A(\eta^{\mathrm{val}(\xi)}) = 0$
for all $\xi \in R_{M/m}$. -/
theorem cyclotomic_dvd_setMaskPoly_iff_eval_zero {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0)
    (A : Finset (ZMod M)) :
    Polynomial.cyclotomic m ℤ ∣ ZMod.setMaskPoly A ↔
      ∀ ξ ∈ ZMod.gcdStratum M (M / m),
        Polynomial.aeval (ZMod.stdAddChar (-ξ)) (ZMod.setMaskPoly A) = 0 := by
  rw [← ZMod.cyclotomic_real_dvd_realMaskPoly_setRealWeight_iff,
    ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hm hm0]
  refine forall₂_congr fun ξ _ ↦ ?_
  rw [← ZMod.aeval_stdAddChar_neg_realMaskPoly, ZMod.realMaskPoly_setRealWeight,
    Polynomial.aeval_map_algebraMap]

/-- Fourier characterization of cyclotomic divisibility: for $m \mid M$ ($m \ne 0$),
$\Phi_m(X) \mid A(X)$ in $\mathbb{Z}[X]$ if and only if $\hat{\mathbf{1}}_A(\xi) = 0$
for all $\xi \in R_{M/m}$. -/
theorem cyclotomic_dvd_setMaskPoly_iff_dft_zero {m : ℕ} (hm : m ∣ M) (hm0 : m ≠ 0)
    (A : Finset (ZMod M)) :
    Polynomial.cyclotomic m ℤ ∣ ZMod.setMaskPoly A ↔
      ∀ ξ ∈ ZMod.gcdStratum M (M / m),
        ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ = 0 := by
  rw [← ZMod.cyclotomic_real_dvd_realMaskPoly_setRealWeight_iff,
    ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hm hm0]

/-- **Coven–Meyerowitz Theorem**: for any finite subset $A \subset \mathbb{Z}$,
(1) if $A$ satisfies `(T1)` and `(T2)` then $A$ tiles $\mathbb{Z}$ by translations;
(2) if $A$ tiles $\mathbb{Z}$ by translations then $A$ satisfies `(T1)`; and
(3) if $A$ tiles $\mathbb{Z}$ by translations and $|A|$ has at most two distinct prime factors, then
$A$ satisfies `(T2)`. -/
theorem covenMeyerowitzTheorem (A : Finset ℤ) :
    (Finset.IntSatisfiesT1 A ∧ Finset.IntSatisfiesT2 A →
      ∃ T : Set ℤ, AddSubgroup.IsComplement (A : Set ℤ) T) ∧
    ((∃ T : Set ℤ, AddSubgroup.IsComplement (A : Set ℤ) T) → Finset.IntSatisfiesT1 A) ∧
    ((∃ T : Set ℤ, AddSubgroup.IsComplement (A : Set ℤ) T) →
      A.card.primeFactors.card ≤ 2 → Finset.IntSatisfiesT2 A) :=
  ⟨fun ⟨h1, h2⟩ ↦ Finset.coven_meyerowitz_int_sufficient h1 h2,
    fun ⟨_, hcomp⟩ ↦ Finset.coven_meyerowitz_int_t1_of_isComplement hcomp,
    fun ⟨_, hcomp⟩ hpf ↦ Finset.coven_meyerowitz_int_t2_of_card_primeFactors_le_two hcomp hpf⟩

/-- Evaluation of $\Phi_s(X)$ at $1$ in $\mathbb{R}$ for a prime power $s$: equals
`s.minFac` as a real number. -/
theorem eval_one_cyclotomic_real_of_isPrimePow {s : ℕ} (hs : IsPrimePow s) :
    (Polynomial.cyclotomic s ℝ).eval 1 = (s.minFac : ℝ) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff s).mp hs
  have hp' : Fact p.Prime := ⟨hp⟩
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Polynomial.eval_one_cyclotomic_prime_pow k', hp.pow_minFac hk.ne']

end IntroTilings

section RealCovenMeyerowitz

/-- The set $S_F$ of prime powers $s \mid M$ for which $\Phi_s(X)$ divides the real mask
polynomial of $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$. -/
noncomputable def realPrimePowCyclotomicDivisors (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    Finset ℕ :=
  @Finset.filter ℕ (fun s ↦ IsPrimePow s ∧ Polynomial.cyclotomic s ℝ ∣ ZMod.realMaskPoly M f)
    (Classical.decPred _) M.divisors

/-- Definitional formula for `realPrimePowCyclotomicDivisors`. -/
theorem realPrimePowCyclotomicDivisors_def (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    realPrimePowCyclotomicDivisors M f =
      @Finset.filter ℕ
        (fun s ↦ IsPrimePow s ∧ Polynomial.cyclotomic s ℝ ∣ ZMod.realMaskPoly M f)
        (Classical.decPred _) M.divisors := by rfl

@[simp, grind =]
theorem mem_realPrimePowCyclotomicDivisors_iff {M : ℕ} [NeZero M] {f : ZMod M → ℝ} {s : ℕ} :
    s ∈ realPrimePowCyclotomicDivisors M f ↔
      s ∣ M ∧ IsPrimePow s ∧ Polynomial.cyclotomic s ℝ ∣ ZMod.realMaskPoly M f := by
  simp [realPrimePowCyclotomicDivisors_def, Nat.mem_divisors, NeZero.ne M]

/-- For a subset indicator `ZMod.setRealWeight A`, `realPrimePowCyclotomicDivisors` equals
`ZMod.primePowCyclotomicDivisors A`. -/
@[simp, grind =]
theorem realPrimePowCyclotomicDivisors_setRealWeight {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    realPrimePowCyclotomicDivisors M (ZMod.setRealWeight A) =
      ZMod.primePowCyclotomicDivisors A := by
  ext s
  rw [mem_realPrimePowCyclotomicDivisors_iff, ZMod.mem_primePowCyclotomicDivisors_iff,
    ZMod.cyclotomic_real_dvd_realMaskPoly_setRealWeight_iff]

/-- Condition `(T1)` for a real-valued function $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$:
$F(1) = \prod_{s \in S_F} \Phi_s(1)$. -/
def RealSatisfiesT1 (M : ℕ) [NeZero M] (f : ZMod M → ℝ) : Prop :=
  totalWeight M f =
    ∏ s ∈ realPrimePowCyclotomicDivisors M f, (Polynomial.cyclotomic s ℝ).eval 1

/-- Definitional formula for `RealSatisfiesT1`. -/
theorem realSatisfiesT1_def (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    RealSatisfiesT1 M f =
      (totalWeight M f =
        ∏ s ∈ realPrimePowCyclotomicDivisors M f, (Polynomial.cyclotomic s ℝ).eval 1) := by rfl

@[simp, grind =]
theorem realSatisfiesT1_iff {M : ℕ} [NeZero M] {f : ZMod M → ℝ} :
    RealSatisfiesT1 M f ↔
      totalWeight M f =
        ∏ s ∈ realPrimePowCyclotomicDivisors M f, (Polynomial.cyclotomic s ℝ).eval 1 := by rfl

/-- Product-of-base-primes form of `RealSatisfiesT1`:
$\sum_z f(z) = \prod_{s \in S_F} s.\mathrm{minFac}$. -/
theorem realSatisfiesT1_iff_totalWeight_eq_prod_minFac {M : ℕ} [NeZero M] {f : ZMod M → ℝ} :
    RealSatisfiesT1 M f ↔
      totalWeight M f =
        ∏ s ∈ realPrimePowCyclotomicDivisors M f, (s.minFac : ℝ) := by
  have hprod :
      (∏ s ∈ realPrimePowCyclotomicDivisors M f, (Polynomial.cyclotomic s ℝ).eval 1) =
        ∏ s ∈ realPrimePowCyclotomicDivisors M f, (s.minFac : ℝ) :=
    Finset.prod_congr rfl fun s hs ↦
      eval_one_cyclotomic_real_of_isPrimePow
        (mem_realPrimePowCyclotomicDivisors_iff.mp hs).2.1
  rw [realSatisfiesT1_iff, hprod]

/-- For `ZMod.setRealWeight A`, `RealSatisfiesT1` is equivalent to `ZMod.SatisfiesT1 A`. -/
@[grind =]
theorem realSatisfiesT1_setRealWeight_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)} :
    RealSatisfiesT1 M (ZMod.setRealWeight A) ↔ ZMod.SatisfiesT1 A := by
  rw [realSatisfiesT1_iff, totalWeight_setRealWeight,
    realPrimePowCyclotomicDivisors_setRealWeight, ZMod.satisfiesT1_iff]
  have heval : ∀ s : ℕ, (Polynomial.cyclotomic s ℝ).eval 1 =
      (((Polynomial.cyclotomic s ℤ).eval 1 : ℤ) : ℝ) := fun s ↦ by
    rw [← Polynomial.map_cyclotomic s (algebraMap ℤ ℝ), Polynomial.eval_map,
      Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
    simp
  simp_rw [heval, ← Int.cast_prod]
  rw [← Int.cast_natCast (R := ℝ) A.card, Int.cast_inj]

/-- Condition `(T2)` for a real-valued function $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$:
for every nonempty pairwise coprime subset $S \subseteq S_F$, $\Phi_{\prod S}(X) \mid F(X)$. -/
def RealSatisfiesT2 (M : ℕ) [NeZero M] (f : ZMod M → ℝ) : Prop :=
  ∀ S ⊆ realPrimePowCyclotomicDivisors M f,
    (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
      Polynomial.cyclotomic (∏ s ∈ S, s) ℝ ∣ ZMod.realMaskPoly M f

/-- Definitional formula for `RealSatisfiesT2`. -/
theorem realSatisfiesT2_def (M : ℕ) [NeZero M] (f : ZMod M → ℝ) :
    RealSatisfiesT2 M f =
      (∀ S ⊆ realPrimePowCyclotomicDivisors M f,
        (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
          Polynomial.cyclotomic (∏ s ∈ S, s) ℝ ∣ ZMod.realMaskPoly M f) := by rfl

@[simp, grind =]
theorem realSatisfiesT2_iff {M : ℕ} [NeZero M] {f : ZMod M → ℝ} :
    RealSatisfiesT2 M f ↔
      ∀ S ⊆ realPrimePowCyclotomicDivisors M f,
        (S : Set ℕ).Pairwise Nat.Coprime → S.Nonempty →
          Polynomial.cyclotomic (∏ s ∈ S, s) ℝ ∣ ZMod.realMaskPoly M f := by rfl

/-- For `ZMod.setRealWeight A`, `RealSatisfiesT2` is equivalent to `ZMod.SatisfiesT2 A`. -/
@[grind =]
theorem realSatisfiesT2_setRealWeight_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)} :
    RealSatisfiesT2 M (ZMod.setRealWeight A) ↔ ZMod.SatisfiesT2 A := by
  simp only [realSatisfiesT2_iff, realPrimePowCyclotomicDivisors_setRealWeight,
    ZMod.cyclotomic_real_dvd_realMaskPoly_setRealWeight_iff, ZMod.satisfiesT2_iff]

end RealCovenMeyerowitz

/-! ### Section 1.2–1.3: Weak Tilings, pd-Tilings, Functional pd-Tilings, and Autocorrelations -/

section PdAndFunctionalTilings

/-- Predicate asserting that a complex number $z \in \mathbb{C}$ is a nonnegative real number. -/
def IsNonnegReal (z : ℂ) : Prop :=
  0 ≤ z.re ∧ z.im = 0

/-- Definitional formula for `IsNonnegReal`. -/
theorem isNonnegReal_def (z : ℂ) : IsNonnegReal z = (0 ≤ z.re ∧ z.im = 0) := by rfl

@[simp, grind =]
theorem isNonnegReal_iff {z : ℂ} : IsNonnegReal z ↔ 0 ≤ z.re ∧ z.im = 0 := by rfl

theorem isNonnegReal_zero : IsNonnegReal 0 := ⟨le_rfl, rfl⟩

@[grind =]
theorem isNonnegReal_ofReal_iff {r : ℝ} : IsNonnegReal (r : ℂ) ↔ 0 ≤ r := by
  simp [isNonnegReal_iff]

theorem IsNonnegReal.add {z w : ℂ} (hz : IsNonnegReal z) (hw : IsNonnegReal w) :
    IsNonnegReal (z + w) :=
  ⟨add_nonneg hz.1 hw.1, by simp [hz.2, hw.2]⟩

theorem IsNonnegReal.mul {z w : ℂ} (hz : IsNonnegReal z) (hw : IsNonnegReal w) :
    IsNonnegReal (z * w) := by
  rw [isNonnegReal_iff] at hz hw ⊢
  simp [hz.2, hw.2, mul_nonneg hz.1 hw.1]

theorem IsNonnegReal.sum {ι : Type*} (s : Finset ι) {f : ι → ℂ}
    (hf : ∀ i ∈ s, IsNonnegReal (f i)) :
    IsNonnegReal (∑ i ∈ s, f i) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg fun i hi ↦ (hf i hi).1
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun i hi ↦ (hf i hi).2

/-- A function $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$ is a weak-tiling complement of
$A \subseteq \mathbb{Z}/M\mathbb{Z}$ if $f(0) = 1$, $f \ge 0$, and
$\mathbf{1}_A \ast f = \mathbf{1}_{\mathbb{Z}/M\mathbb{Z}}$. -/
def IsWeakTilingComplement (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (f : ZMod M → ℝ) : Prop :=
  f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
    ZMod.realConv (ZMod.setRealWeight A) f = fun _ ↦ 1

/-- Definitional formula for `IsWeakTilingComplement`. -/
theorem isWeakTilingComplement_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (f : ZMod M → ℝ) :
    IsWeakTilingComplement M A f =
      (f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
        ZMod.realConv (ZMod.setRealWeight A) f = fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem isWeakTilingComplement_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    {f : ZMod M → ℝ} :
    IsWeakTilingComplement M A f ↔
      f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
        ZMod.realConv (ZMod.setRealWeight A) f = fun _ ↦ 1 := by rfl

/-- A set $A \subseteq \mathbb{Z}/M\mathbb{Z}$ weakly tiles $\mathbb{Z}/M\mathbb{Z}$ if it admits
a weak-tiling complement. -/
def IsWeakTiling (M : ℕ) [NeZero M] (A : Finset (ZMod M)) : Prop :=
  ∃ f : ZMod M → ℝ, IsWeakTilingComplement M A f

/-- Definitional formula for `IsWeakTiling`. -/
theorem isWeakTiling_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) :
    IsWeakTiling M A = ∃ f : ZMod M → ℝ, IsWeakTilingComplement M A f := by rfl

@[simp, grind =]
theorem isWeakTiling_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)} :
    IsWeakTiling M A ↔ ∃ f : ZMod M → ℝ, IsWeakTilingComplement M A f := by rfl

/-- A proper tiling $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ with $0 \in B$ gives a weak-tiling
complement $\mathbf{1}_B$ of $A$. -/
theorem isWeakTilingComplement_of_isTiling {M : ℕ} [NeZero M] {A B : Finset (ZMod M)}
    (h : ZMod.IsTiling A B) (h0 : (0 : ZMod M) ∈ B) :
    IsWeakTilingComplement M A (ZMod.setRealWeight B) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ZMod.setRealWeight_apply, h0]
  · intro z
    rw [ZMod.setRealWeight_apply]
    split_ifs <;> linarith
  · ext z
    have hwc := congrFun (ZMod.isTiling_iff_weightConv_setWeight.mp h) z
    have hcast :
        ZMod.realConv (ZMod.setRealWeight A) (ZMod.setRealWeight B) z =
          ((ZMod.weightConv (ZMod.setWeight B) (ZMod.setWeight A) z : ℤ) : ℝ) := by
      rw [ZMod.realConv_apply, ZMod.weightConv_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Int.cast_mul, mul_comm, ZMod.setRealWeight_eq_intCast_setWeight,
        ZMod.setRealWeight_eq_intCast_setWeight]
    rw [hcast, ZMod.weightConv_comm, hwc, Int.cast_one]

/-- A function $f : \mathbb{Z}/M\mathbb{Z} \to \mathbb{R}$ is a pd-tiling complement of
$A \subseteq \mathbb{Z}/M\mathbb{Z}$ if $f(0) = 1$, $f \ge 0$, $\hat{f} \ge 0$, and
$\mathbf{1}_A \ast f = \mathbf{1}_{\mathbb{Z}/M\mathbb{Z}}$. -/
def IsPdTilingComplement (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (f : ZMod M → ℝ) : Prop :=
  f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
    (∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ f) ξ)) ∧
    ZMod.realConv (ZMod.setRealWeight A) f = fun _ ↦ 1

/-- Definitional formula for `IsPdTilingComplement`. -/
theorem isPdTilingComplement_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (f : ZMod M → ℝ) :
    IsPdTilingComplement M A f =
      (f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
        (∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ f) ξ)) ∧
        ZMod.realConv (ZMod.setRealWeight A) f = fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem isPdTilingComplement_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {f : ZMod M → ℝ} :
    IsPdTilingComplement M A f ↔
      f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
        (∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ f) ξ)) ∧
        ZMod.realConv (ZMod.setRealWeight A) f = fun _ ↦ 1 := by rfl

/-- A subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ pd-tiles $\mathbb{Z}/M\mathbb{Z}$ if it
admits a pd-tiling complement $f$. -/
def PdTiles (M : ℕ) [NeZero M] (A : Finset (ZMod M)) : Prop :=
  ∃ f : ZMod M → ℝ, IsPdTilingComplement M A f

/-- Definitional formula for `PdTiles`. -/
theorem pdTiles_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) :
    PdTiles M A = ∃ f : ZMod M → ℝ, IsPdTilingComplement M A f := by rfl

@[simp, grind =]
theorem pdTiles_iff {M : ℕ} [NeZero M] {A : Finset (ZMod M)} :
    PdTiles M A ↔ ∃ f : ZMod M → ℝ, IsPdTilingComplement M A f := by rfl

/-- Fourier characterization of pd-tiling complements: $f$ is a pd-tiling complement of $A$ iff
$f(0) = 1$, $f \ge 0$, $\hat{f} \ge 0$, $|A|\,|F| = M$, and for every $\xi \ne 0$, either
$\hat{\mathbf{1}}_A(\xi) = 0$ or $\hat{f}(\xi) = 0$. -/
theorem isPdTilingComplement_iff_dft {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (f : ZMod M → ℝ) :
    IsPdTilingComplement M A f ↔
      f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
        (∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ f) ξ)) ∧
        (A.card : ℝ) * totalWeight M f = (M : ℝ) ∧
        ∀ ξ : ZMod M, ξ ≠ 0 →
          ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ = 0 ∨
            ZMod.dft (Complex.ofReal ∘ f) ξ = 0 := by
  simp only [isPdTilingComplement_iff, ZMod.realConv_eq_one_iff, ZMod.sum_setRealWeight,
    totalWeight_eq_sum]

/-- If $f$ is a pd-tiling complement of $A$, and $\hat{\mathbf{1}}_A$ does not vanish on some
element $\xi \in R_m$ ($m \mid M, m \ne 0$), then $\Phi_{M/m}(X) \mid F(X)$ in
$\mathbb{R}[X]$. -/
theorem cyclotomic_real_dvd_of_isPdTilingComplement {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    {f : ZMod M → ℝ} (hf : IsPdTilingComplement M A f) {m : ℕ} (hm : m ∣ M) (hmM : m ≠ M)
    {ξ : ZMod M} (hξ : ξ ∈ ZMod.gcdStratum M m)
    (hne : ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) ξ ≠ 0) :
    Polynomial.cyclotomic (M / m) ℝ ∣ ZMod.realMaskPoly M f := by
  have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm (NeZero.pos M)
  have hMm_dvd : M / m ∣ M := Nat.div_dvd_of_dvd hm
  have hMm_ne : M / m ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hm) hm_pos).ne'
  rw [ZMod.cyclotomic_real_dvd_realMaskPoly_iff_dft_eq_zero hMm_dvd hMm_ne,
    Nat.div_div_self hm (NeZero.ne M)]
  intro η hη
  have hη0 : η ≠ 0 := by
    intro h0
    subst h0
    simp only [ZMod.mem_gcdStratum_iff, ZMod.val_zero, Nat.gcd_zero_left] at hη
    exact hmM hη.symm
  have hη_ne : ZMod.dft (Complex.ofReal ∘ ZMod.setRealWeight A) η ≠ 0 := by
    intro hzero
    have hgcd : Nat.gcd η.val M = Nat.gcd ξ.val M := by
      rw [ZMod.mem_gcdStratum_iff.mp hη, ZMod.mem_gcdStratum_iff.mp hξ]
    exact hne (ZMod.isStepClosed_iff.mp (ZMod.isStepClosed_zeroSet_dft_setRealWeight A) hgcd hzero)
  have hconj := ((isPdTilingComplement_iff_dft A f).mp hf).2.2.2.2 η hη0
  exact hconj.resolve_left hη_ne

/-- Pair $(f, g)$ is a functional pd-tiling of $\mathbb{Z}/M\mathbb{Z}$ if $f(0) = g(0) = 1$,
$f, g \ge 0$, $\hat{f}, \hat{g} \ge 0$, and $f \ast g = \mathbf{1}_{\mathbb{Z}/M\mathbb{Z}}$. -/
def IsFunctionalPdTiling (M : ℕ) [NeZero M] (f g : ZMod M → ℝ) : Prop :=
  (f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
    ∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ f) ξ)) ∧
  (g 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ g z) ∧
    ∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ g) ξ)) ∧
  ZMod.realConv f g = fun _ ↦ 1

/-- Definitional formula for `IsFunctionalPdTiling`. -/
theorem isFunctionalPdTiling_def (M : ℕ) [NeZero M] (f g : ZMod M → ℝ) :
    IsFunctionalPdTiling M f g =
      ((f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
          ∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ f) ξ)) ∧
        (g 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ g z) ∧
          ∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ g) ξ)) ∧
        ZMod.realConv f g = fun _ ↦ 1) := by rfl

@[simp, grind =]
theorem isFunctionalPdTiling_iff {M : ℕ} [NeZero M] {f g : ZMod M → ℝ} :
    IsFunctionalPdTiling M f g ↔
      (f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
          ∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ f) ξ)) ∧
        (g 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ g z) ∧
          ∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ g) ξ)) ∧
        ZMod.realConv f g = fun _ ↦ 1 := by rfl

/-- Symmetry of `IsFunctionalPdTiling` in `(f, g)`. -/
theorem IsFunctionalPdTiling.symm {M : ℕ} [NeZero M] {f g : ZMod M → ℝ}
    (h : IsFunctionalPdTiling M f g) : IsFunctionalPdTiling M g f :=
  ⟨h.2.1, h.1, by rw [ZMod.realConv_comm]; exact h.2.2⟩

/-- Fourier delta characterization of functional pd-tilings: under conditions (i)–(iii) for
$f$ and $g$, $f \ast g = \mathbf{1}_{\mathbb{Z}/M\mathbb{Z}}$ holds if and only if
$\hat{f}(\xi) \hat{g}(\xi) = M \delta_0(\xi)$ for all $\xi \in \mathbb{Z}/M\mathbb{Z}$. -/
theorem isFunctionalPdTiling_iff_dft_mul {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    IsFunctionalPdTiling M f g ↔
      (f 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ f z) ∧
          ∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ f) ξ)) ∧
        (g 0 = 1 ∧ (∀ z : ZMod M, 0 ≤ g z) ∧
          ∀ ξ : ZMod M, IsNonnegReal (ZMod.dft (Complex.ofReal ∘ g) ξ)) ∧
        ∀ ξ : ZMod M,
          ZMod.dft (Complex.ofReal ∘ f) ξ * ZMod.dft (Complex.ofReal ∘ g) ξ =
            if ξ = 0 then (M : ℂ) else 0 := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [ZMod.realConv_eq_one_iff]
  refine ⟨fun ⟨hsum, hnz⟩ ξ ↦ ?_, fun hmul ↦ ⟨?_, fun ξ hξ ↦ ?_⟩⟩
  · by_cases hξ : ξ = 0
    · subst hξ
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ZMod.dft_apply_zero, ZMod.dft_apply_zero]
      simp only [Function.comp_apply, ← Complex.ofReal_sum, ← Complex.ofReal_mul, hsum,
        Complex.ofReal_natCast]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hξ)]
      exact mul_eq_zero.mpr (hnz ξ hξ)
  · have h0 := hmul 0
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ZMod.dft_apply_zero, ZMod.dft_apply_zero] at h0
    simp only [Function.comp_apply, ← Complex.ofReal_sum, ← Complex.ofReal_mul,
      ← Complex.ofReal_natCast, Complex.ofReal_inj] at h0
    exact h0
  · have hξ' := hmul ξ
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hξ)] at hξ'
    exact mul_eq_zero.mp hξ'

/-- Normalized unaveraged autocorrelation $h^{(1)}_A := |A|^{-1} \mathbf{1}_A \ast
\mathbf{1}_{-A}$ of $A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
noncomputable def setAutoCorrUnavg (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (z : ZMod M) : ℝ :=
  (A.card : ℝ)⁻¹ * ZMod.realConv (ZMod.setRealWeight A) (ZMod.setRealWeight (-A)) z

/-- Function-level definitional formula for `setAutoCorrUnavg`. -/
theorem setAutoCorrUnavg_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) :
    setAutoCorrUnavg M A =
      fun z ↦ (A.card : ℝ)⁻¹ * ZMod.realConv (ZMod.setRealWeight A) (ZMod.setRealWeight (-A)) z :=
  by rfl

@[simp, grind =]
theorem setAutoCorrUnavg_apply (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (z : ZMod M) :
    setAutoCorrUnavg M A z =
      (A.card : ℝ)⁻¹ * ZMod.realConv (ZMod.setRealWeight A) (ZMod.setRealWeight (-A)) z :=
  by rfl

/-- The unit-dilated autocorrelation $h^{(r)}_A(z) = h^{(1)}_A(r z)$ of
$A \subseteq \mathbb{Z}/M\mathbb{Z}$. -/
noncomputable def setAutoCorrDilate (M : ℕ) [NeZero M] (A : Finset (ZMod M))
    (r z : ZMod M) : ℝ :=
  setAutoCorrUnavg M A (r * z)

/-- Function-level definitional formula for `setAutoCorrDilate`. -/
theorem setAutoCorrDilate_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (r : ZMod M) :
    setAutoCorrDilate M A r = fun z ↦ setAutoCorrUnavg M A (r * z) := by rfl

@[simp, grind =]
theorem setAutoCorrDilate_apply (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (r z : ZMod M) :
    setAutoCorrDilate M A r z = setAutoCorrUnavg M A (r * z) := by rfl

/-- The unit-averaged autocorrelation $h_A(z) = \varphi(M)^{-1} \sum_{r \in R_1} h^{(r)}_A(z)$,
defined via `ZMod.unitAverage`. -/
noncomputable def setAutoCorrAvg (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (z : ZMod M) : ℝ :=
  ZMod.unitAverage M (setAutoCorrUnavg M A) z

/-- Function-level definitional formula for `setAutoCorrAvg`. -/
theorem setAutoCorrAvg_def (M : ℕ) [NeZero M] (A : Finset (ZMod M)) :
    setAutoCorrAvg M A = ZMod.unitAverage M (setAutoCorrUnavg M A) := by rfl

@[simp, grind =]
theorem setAutoCorrAvg_apply (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (z : ZMod M) :
    setAutoCorrAvg M A z = ZMod.unitAverage M (setAutoCorrUnavg M A) z := by rfl

/-- The universal positivity threshold $\delta_M := (M \varphi(M))^{-1} > 0$. -/
noncomputable def deltaLowerBound (M : ℕ) : ℝ :=
  ((M : ℝ) * (M.totient : ℝ))⁻¹

/-- Definitional formula for `deltaLowerBound`. -/
theorem deltaLowerBound_def (M : ℕ) :
    deltaLowerBound M = ((M : ℝ) * (M.totient : ℝ))⁻¹ := by rfl

/-- Positivity of $\delta_M = (M \varphi(M))^{-1}$ when $M \ne 0$. -/
theorem deltaLowerBound_pos (M : ℕ) [NeZero M] : 0 < deltaLowerBound M := by
  rw [deltaLowerBound_def]
  exact inv_pos.mpr (mul_pos (Nat.cast_pos.mpr (NeZero.pos M))
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos M))))

/-- Open problem asking whether every set $A \subseteq \mathbb{Z}/M\mathbb{Z}$ that pd-tiles
$\mathbb{Z}/M\mathbb{Z}$ also tiles $\mathbb{Z}/M\mathbb{Z}$ properly. -/
def PdTilingImpliesProperTilingProblem : Prop :=
  ∀ (M : ℕ) [NeZero M] (A : Finset (ZMod M)), PdTiles M A → ∃ B : Finset (ZMod M), ZMod.IsTiling A B

/-- Definitional formula for `PdTilingImpliesProperTilingProblem`. -/
theorem pdTilingImpliesProperTilingProblem_def :
    PdTilingImpliesProperTilingProblem =
      (∀ (M : ℕ) [NeZero M] (A : Finset (ZMod M)),
        PdTiles M A → ∃ B : Finset (ZMod M), ZMod.IsTiling A B) := by rfl

/-- Open problem asking whether every pd-tiling $(A, f)$ of $\mathbb{Z}/M\mathbb{Z}$ satisfies
conditions `(T1)` and `(T2)` for both $A$ and $F$. -/
def PdTilingCovenMeyerowitzProblem : Prop :=
  ∀ (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (f : ZMod M → ℝ),
    IsPdTilingComplement M A f →
      ZMod.SatisfiesT1 A ∧ ZMod.SatisfiesT2 A ∧ RealSatisfiesT1 M f ∧ RealSatisfiesT2 M f

/-- Definitional formula for `PdTilingCovenMeyerowitzProblem`. -/
theorem pdTilingCovenMeyerowitzProblem_def :
    PdTilingCovenMeyerowitzProblem =
      (∀ (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (f : ZMod M → ℝ),
        IsPdTilingComplement M A f →
          ZMod.SatisfiesT1 A ∧ ZMod.SatisfiesT2 A ∧ RealSatisfiesT1 M f ∧ RealSatisfiesT2 M f) :=
  by rfl

/-- Functional variant of the Coven–Meyerowitz problem: for every functional pd-tiling $(f, g)$
of step functions both satisfying `(T1)`, do $F$ and $G$ necessarily satisfy `(T2)`? (Disproved in
the counterexample module.) -/
def FunctionalPdTilingT2Problem : Prop :=
  ∀ (M : ℕ) [NeZero M] (f g : ZMod M → ℝ),
    IsFunctionalPdTiling M f g → ZMod.IsStepFun M f → ZMod.IsStepFun M g →
      RealSatisfiesT1 M f → RealSatisfiesT1 M g →
      RealSatisfiesT2 M f ∧ RealSatisfiesT2 M g

/-- Definitional formula for `FunctionalPdTilingT2Problem`. -/
theorem functionalPdTilingT2Problem_def :
    FunctionalPdTilingT2Problem =
      (∀ (M : ℕ) [NeZero M] (f g : ZMod M → ℝ),
        IsFunctionalPdTiling M f g → ZMod.IsStepFun M f → ZMod.IsStepFun M g →
          RealSatisfiesT1 M f → RealSatisfiesT1 M g →
          RealSatisfiesT2 M f ∧ RealSatisfiesT2 M g) := by rfl

end PdAndFunctionalTilings

end Papers.arxiv_2411_03854
