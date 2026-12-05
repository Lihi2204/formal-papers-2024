module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Differenced Cubic Weyl Sums and Multiplicative Major-Arc Weights

This module formalizes the differenced cubic exponential sums $G(\alpha; X, Y)$ and $F_w(\alpha)$,
the Möbius inversion expansion over divisors of $w$, smooth squarefree reduction of the parameter
$w$, and the multiplicative major-arc weight $\kappa_w(q)$ with its global $q^{-1/3}$ decay bound
from Sections 1 and 3 of Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"*
(`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».dyadicNatInterval`: dyadic integer interval $(X, 2X] \cap \mathbb{N}$.
- `Papers.«arxiv-2409.16795».cubicDiffRawSum`, `Papers.«arxiv-2409.16795».cubicDiffWeylSum`:
  differenced cubic exponential sums $G(\alpha; X, Y)$ and $F_w(\alpha)$.
- `Papers.«arxiv-2409.16795».cubicDiffWeylSum_eq_sum_divisors`: Möbius divisor expansion
  `\eqref{36}`.
- `Papers.«arxiv-2409.16795».smoothSquarefreePart`,
  `Papers.«arxiv-2409.16795».cubicDiffWeylSum_eq_smoothSquarefreePart`: $H$-smooth squarefree
  reduction of the auxiliary modulus $w$.
- `Papers.«arxiv-2409.16795».kappaPrimePow`, `Papers.«arxiv-2409.16795».kappaWeight`,
  `Papers.«arxiv-2409.16795».kappaWeight_le_two_pow_eighteen_mul_rpow`: multiplicative major-arc
  weight $\kappa_w(q)$ and global $q^{-1/3}$ bound `\eqref{kapp}`.
- `Papers.«arxiv-2409.16795».kappaWeight_eq_zero_of_cube_dvd`,
  `Papers.«arxiv-2409.16795».kappaWeight_sq_le_of_cubeFree`: cube-factor vanishing and cube-free
  quadratic bound.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{W}`, `\label{33}`,
  `\label{35}`, `\label{36}`, lines 277–283, 335, 442–451): `cubicDiffRawSum`,
  `cubicDiffWeylSum`, `cubicDiffWeylSum_one`, `cubicDiffWeylSum_eq_sum_divisors`,
  `smoothSquarefreePart`, `cubicDiffWeylSum_eq_smoothSquarefreePart`.
- `expander-accepted-arxiv.tex` (`\label{kapp}`, lines 284–294,
  322–325): `kappaPrimePow`, `kappaWeight`, `kappaWeight_le_two_pow_eighteen_mul_rpow`,
  `kappaWeight_eq_zero_of_cube_dvd`, `kappaWeight_sq_le_of_cubeFree`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset
open scoped ArithmeticFunction.Moebius

/-! ### Differenced cubic exponential sums and Möbius inversion -/

/-- Dyadic integer interval $(X, 2X] \cap \mathbb{N} =
\{x \in \mathbb{N} : \lfloor X \rfloor + 1 \le x \le \lfloor 2X \rfloor\}$. -/
noncomputable def dyadicNatInterval (X : ℝ) : Finset ℕ :=
  Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊

/-- Definitional equality for `dyadicNatInterval`. -/
theorem dyadicNatInterval_def (X : ℝ) : dyadicNatInterval X = Finset.Ioc ⌊X⌋₊ ⌊2 * X⌋₊ := rfl

/-- Membership in `dyadicNatInterval X` for $X \ge 0$ is equivalent to $X < x \le 2X$. -/
theorem mem_dyadicNatInterval_iff {X : ℝ} (hX : 0 ≤ X) {x : ℕ} :
    x ∈ dyadicNatInterval X ↔ X < (x : ℝ) ∧ (x : ℝ) ≤ 2 * X := by
  rw [dyadicNatInterval_def, Finset.mem_Ioc, Nat.floor_lt hX, Nat.le_floor_iff (by positivity)]

/-- Raw differenced cubic exponential sum
$G(\alpha; X, Y) = \sum_{1 \le h \le Y} \sum_{X < x \le 2X} e(\alpha h (3x^2 + 3xh + h^2))$
(`\eqref{35}`). -/
noncomputable def cubicDiffRawSum (X Y α : ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ x ∈ dyadicNatInterval X,
    stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))

/-- Definitional equality for `cubicDiffRawSum`. -/
theorem cubicDiffRawSum_def (X Y α : ℝ) :
    cubicDiffRawSum X Y α =
      ∑ h ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ x ∈ dyadicNatInterval X,
        stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)) := rfl

/-- Coprimality-restricted differenced cubic Weyl sum
$F_w(\alpha) = \sum_{1 \le h \le H} \sum_{\substack{P < x \le 2P \\ \gcd(x, h, w) = 1}}
e(\alpha h (3x^2 + 3xh + h^2))$ (`\eqref{33}`). -/
noncomputable def cubicDiffWeylSum (P H : ℝ) (w : ℕ) (α : ℝ) : ℂ :=
  ∑ h ∈ Finset.Icc 1 ⌊H⌋₊,
    ∑ x ∈ (dyadicNatInterval P).filter (fun x ↦ Nat.gcd (Nat.gcd x h) w = 1),
      stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))

/-- Definitional equality for `cubicDiffWeylSum`. -/
theorem cubicDiffWeylSum_def (P H : ℝ) (w : ℕ) (α : ℝ) :
    cubicDiffWeylSum P H w α =
      ∑ h ∈ Finset.Icc 1 ⌊H⌋₊,
        ∑ x ∈ (dyadicNatInterval P).filter (fun x ↦ Nat.gcd (Nat.gcd x h) w = 1),
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)) := rfl

/-- At $w = 1$, `cubicDiffWeylSum P H 1 α` equals `cubicDiffRawSum P H α` (`\eqref{W}`). -/
theorem cubicDiffWeylSum_one (P H α : ℝ) :
    cubicDiffWeylSum P H 1 α = cubicDiffRawSum P H α := by
  simp [cubicDiffWeylSum_def, cubicDiffRawSum_def]

/-- Möbius inversion identity (`\eqref{36}`): for $P, H \ge 0$ and $w \ge 1$,
$F_w(\alpha) = \sum_{d \mid w} \mu(d) G(\alpha d^3; P/d, H/d)$. -/
theorem cubicDiffWeylSum_eq_sum_divisors {P H : ℝ} (hP : 0 ≤ P) (hH : 0 ≤ H)
    {w : ℕ} (hw : 1 ≤ w) (α : ℝ) :
    cubicDiffWeylSum P H w α =
      ∑ d ∈ w.divisors, (μ d : ℂ) * cubicDiffRawSum (P / d) (H / d) (α * (d : ℝ) ^ 3) := by
  have hw0 : w ≠ 0 := by omega
  rw [cubicDiffWeylSum_def]
  have hmob : ∀ h x : ℕ,
      (if Nat.gcd (Nat.gcd x h) w = 1 then (1 : ℂ) else 0) =
        ∑ d ∈ w.divisors, if d ∣ h ∧ d ∣ x then (μ d : ℂ) else 0 := by
    intro h x
    set g : ℕ := Nat.gcd (Nat.gcd x h) w
    have hg0 : g ≠ 0 := Nat.gcd_ne_zero_right hw0
    have hsum_eq : (∑ d ∈ w.divisors, if d ∣ h ∧ d ∣ x then (μ d : ℂ) else 0) =
        ∑ d ∈ g.divisors, (μ d : ℂ) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, g, Nat.dvd_gcd_iff]
      tauto
    rw [hsum_eq]
    by_cases hg1 : g = 1
    · simp only [hg1, Nat.divisors_one, Finset.sum_singleton, ArithmeticFunction.moebius_apply_one,
        Int.cast_one]
      dsimp only [g] at hg1
      simp [hg1]
    · have hpos : 0 < g := Nat.pos_of_ne_zero hg0
      have h0 : ∑ d ∈ g.divisors, μ d = 0 := by
        have h1 := (ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq
          (R := ℤ) (f := fun n ↦ if n = 1 then (1 : ℤ) else 0)).mp
          (fun n _ ↦ by rw [Finset.sum_ite_eq']) g hpos
        rw [Nat.sum_divisorsAntidiagonal
          (fun a b ↦ μ a • if 1 ∈ b.divisors then (1 : ℤ) else 0)] at h1
        have h2 : ∀ d ∈ g.divisors,
            μ d • (if 1 ∈ (g / d).divisors then (1 : ℤ) else 0) = μ d := by
          intro d hd
          have hgd : g / d ≠ 0 := Nat.div_ne_zero_iff.mpr
            ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd hpos (Nat.mem_divisors.mp hd).1⟩
          simp [Nat.one_mem_divisors.mpr hgd]
        rw [Finset.sum_congr rfl h2] at h1
        simpa [hg1] using h1
      dsimp only [g] at hg1
      simp [hg1, ← Int.cast_sum, h0]
  calc ∑ h ∈ Finset.Icc 1 ⌊H⌋₊,
        ∑ x ∈ (dyadicNatInterval P).filter (fun x ↦ Nat.gcd (Nat.gcd x h) w = 1),
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
      = ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, ∑ x ∈ dyadicNatInterval P,
          (∑ d ∈ w.divisors, if d ∣ h ∧ d ∣ x then (μ d : ℂ) else 0) *
            stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)) := by
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← hmob h x]
        split_ifs <;> simp
    _ = ∑ d ∈ w.divisors, (μ d : ℂ) *
          ∑ h ∈ (Finset.Icc 1 ⌊H⌋₊).filter (d ∣ ·),
            ∑ x ∈ (dyadicNatInterval P).filter (d ∣ ·),
              stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        calc ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, ∑ x ∈ dyadicNatInterval P, ∑ d ∈ w.divisors,
              (if d ∣ h ∧ d ∣ x then (μ d : ℂ) else 0) *
                stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))
            = ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, ∑ d ∈ w.divisors, ∑ x ∈ dyadicNatInterval P,
                (if d ∣ h ∧ d ∣ x then (μ d : ℂ) else 0) *
                  stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          _ = ∑ d ∈ w.divisors, ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, ∑ x ∈ dyadicNatInterval P,
                (if d ∣ h ∧ d ∣ x then (μ d : ℂ) else 0) *
                  stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)) :=
              Finset.sum_comm
          _ = _ := by
              simp_rw [Finset.sum_filter, ite_mul, zero_mul]
              refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
              by_cases hdh : d ∣ h
              · simp only [hdh, true_and, ↓reduceIte]
              · simp [hdh]
    _ = ∑ d ∈ w.divisors, (μ d : ℂ) * cubicDiffRawSum (P / d) (H / d) (α * (d : ℝ) ^ 3) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
        congr 1
        rw [cubicDiffRawSum_def]
        refine Finset.sum_nbij (fun h ↦ h / d) ?_ ?_ ?_ ?_
        · intro h hh
          simp only [Finset.mem_filter, Finset.mem_Icc] at hh ⊢
          rcases hh with ⟨⟨hh1, hhH⟩, k, rfl⟩
          have hk1 : 1 ≤ k := by
            by_contra hk0
            have : k = 0 := by omega
            subst this; simp at hh1
          rw [Nat.mul_div_cancel_left k hd_pos]
          refine ⟨hk1, Nat.le_floor ?_⟩
          rw [le_div_iff₀ hdR]
          have : ((d * k : ℕ) : ℝ) ≤ H := (Nat.le_floor_iff hH).mp hhH
          push_cast at this ⊢; linarith
        · intro h₁ hh₁ h₂ hh₂ heq
          rcases (Finset.mem_filter.mp hh₁).2 with ⟨k₁, rfl⟩
          rcases (Finset.mem_filter.mp hh₂).2 with ⟨k₂, rfl⟩
          dsimp only at heq
          rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos] at heq
          rw [heq]
        · intro k hk
          rw [Set.mem_image]
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          refine ⟨d * k, ⟨⟨Nat.mul_pos hd_pos hk.1, Nat.le_floor ?_⟩, dvd_mul_right d k⟩,
            Nat.mul_div_cancel_left k hd_pos⟩
          have hkH : (k : ℝ) ≤ H / d := (Nat.le_floor_iff (by positivity)).mp hk.2
          rw [le_div_iff₀ hdR] at hkH
          push_cast; linarith
        · intro h hh
          rcases (Finset.mem_filter.mp hh).2 with ⟨k, rfl⟩
          rw [Nat.mul_div_cancel_left k hd_pos]
          refine Finset.sum_nbij (fun x ↦ x / d) ?_ ?_ ?_ ?_
          · intro x hx
            simp only [Finset.mem_filter] at hx ⊢
            rcases hx with ⟨hxI, y, rfl⟩
            rw [Nat.mul_div_cancel_left y hd_pos]
            rw [mem_dyadicNatInterval_iff hP] at hxI
            rw [mem_dyadicNatInterval_iff (by positivity)]
            push_cast at hxI
            rw [div_lt_iff₀ hdR, show 2 * (P / (d : ℝ)) = (2 * P) / d by ring,
              le_div_iff₀ hdR, mul_comm (y : ℝ) (d : ℝ)]
            exact hxI
          · intro x₁ hx₁ x₂ hx₂ heq
            rcases (Finset.mem_filter.mp hx₁).2 with ⟨y₁, rfl⟩
            rcases (Finset.mem_filter.mp hx₂).2 with ⟨y₂, rfl⟩
            dsimp only at heq
            rw [Nat.mul_div_cancel_left _ hd_pos, Nat.mul_div_cancel_left _ hd_pos] at heq
            rw [heq]
          · intro y hy
            rw [Set.mem_image]
            simp only [Finset.mem_coe, Finset.mem_filter] at hy ⊢
            rw [mem_dyadicNatInterval_iff (by positivity)] at hy
            refine ⟨d * y, ⟨?_, dvd_mul_right d y⟩, Nat.mul_div_cancel_left y hd_pos⟩
            rw [mem_dyadicNatInterval_iff hP]
            push_cast
            rw [div_lt_iff₀ hdR, mul_comm (y : ℝ) (d : ℝ)] at hy
            have hy2 : (d : ℝ) * (y : ℝ) ≤ 2 * P := by
              have h1 : (y : ℝ) ≤ (2 * P) / d := by
                linarith [hy.2, show 2 * (P / (d : ℝ)) = (2 * P) / d by ring]
              rw [le_div_iff₀ hdR, mul_comm (y : ℝ) (d : ℝ)] at h1
              exact h1
            exact ⟨hy.1, hy2⟩
          · intro x hx
            rcases (Finset.mem_filter.mp hx).2 with ⟨y, rfl⟩
            rw [Nat.mul_div_cancel_left y hd_pos]
            congr 1; push_cast; ring

/-- The $B$-smooth squarefree part of $w$, consisting of the product of primes $p \mid w$ with
$p \le B$. -/
noncomputable def smoothSquarefreePart (B : ℝ) (w : ℕ) : ℕ :=
  ∏ p ∈ w.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ B), p

/-- Definitional equality for `smoothSquarefreePart`. -/
theorem smoothSquarefreePart_def (B : ℝ) (w : ℕ) :
    smoothSquarefreePart B w = ∏ p ∈ w.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) ≤ B), p := rfl

/-- `smoothSquarefreePart B w` is always squarefree and positive. -/
theorem squarefree_smoothSquarefreePart (B : ℝ) (w : ℕ) :
    Squarefree (smoothSquarefreePart B w) := by
  rw [smoothSquarefreePart_def]
  have hsq : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hS
      rw [Finset.prod_insert ha, Nat.squarefree_mul]
      · exact ⟨(hS a (Finset.mem_insert_self a s)).squarefree,
          ih (fun p hp ↦ hS p (Finset.mem_insert_of_mem hp))⟩
      · refine Nat.Coprime.prod_right fun p hp ↦ ?_
        have hap : a ≠ p := fun h ↦ ha (h ▸ hp)
        exact (Nat.coprime_primes (hS a (Finset.mem_insert_self a s))
          (hS p (Finset.mem_insert_of_mem hp))).mpr hap
  exact hsq _ fun p hp ↦ Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1

private lemma prime_dvd_finset_prod {p : ℕ} (hp : p.Prime) (S : Finset ℕ) (f : ℕ → ℕ)
    (hdvd : p ∣ ∏ q ∈ S, f q) :
    ∃ q ∈ S, p ∣ f q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at hdvd
    exact absurd hdvd hp.not_dvd_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with hpa | hps
    · exact ⟨a, Finset.mem_insert_self a s, hpa⟩
    · rcases ih hps with ⟨q, hq, hpq⟩
      exact ⟨q, Finset.mem_insert_of_mem hq, hpq⟩

/-- Every prime factor of `smoothSquarefreePart B w` divides $w$ and does not exceed $B$. -/
theorem dvd_and_le_of_prime_dvd_smoothSquarefreePart {B : ℝ} {w p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ smoothSquarefreePart B w) :
    p ∣ w ∧ (p : ℝ) ≤ B := by
  rw [smoothSquarefreePart_def] at hpdvd
  rcases prime_dvd_finset_prod hp _ _ hpdvd with ⟨q, hq, hpq⟩
  simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq
  obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp hq.1.1).mp hpq
  exact ⟨hq.1.2.1, hq.2⟩

/-- Reduction of $w$ to its $H$-smooth squarefree part in `cubicDiffWeylSum` (line 450). -/
theorem cubicDiffWeylSum_eq_smoothSquarefreePart {P H : ℝ} (hH : 0 ≤ H) {w : ℕ} (hw : 1 ≤ w)
    (α : ℝ) :
    cubicDiffWeylSum P H w α = cubicDiffWeylSum P H (smoothSquarefreePart H w) α := by
  rw [cubicDiffWeylSum_def, cubicDiffWeylSum_def]
  refine Finset.sum_congr rfl fun h hh ↦ ?_
  rw [Finset.mem_Icc] at hh
  have hh_pos : 0 < h := by omega
  have hh_le : (h : ℝ) ≤ H := (Nat.le_floor_iff hH).mp hh.2
  congr 1
  ext x
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ ↦ ?_
  have hw0 : w ≠ 0 := by omega
  constructor
  · intro hcop
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    rw [Nat.dvd_gcd_iff] at hpdvd
    have ⟨hpw, _⟩ := dvd_and_le_of_prime_dvd_smoothSquarefreePart hp hpdvd.2
    have hpdvd_w : p ∣ Nat.gcd (Nat.gcd x h) w :=
      Nat.dvd_gcd (Nat.dvd_gcd hpdvd.1.1 hpdvd.1.2) hpw
    rw [hcop] at hpdvd_w
    exact hp.not_dvd_one hpdvd_w
  · intro hcop
    by_contra hne
    obtain ⟨p, hp, hpdvd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hne
    rw [Nat.dvd_gcd_iff] at hpdvd
    have hp_le_h : p ≤ h := Nat.le_of_dvd hh_pos hpdvd.1.2
    have hp_le_H : (p : ℝ) ≤ H := (Nat.cast_le.mpr hp_le_h).trans hh_le
    have hps : p ∣ smoothSquarefreePart H w := by
      rw [smoothSquarefreePart_def]
      refine Finset.dvd_prod_of_mem _ ?_
      simp [hp, hw0, hpdvd.2, hp_le_H]
    have hpdvd_s : p ∣ Nat.gcd (Nat.gcd x h) (smoothSquarefreePart H w) :=
      Nat.dvd_gcd (Nat.dvd_gcd hpdvd.1.1 hpdvd.1.2) hps
    rw [hcop] at hpdvd_s
    exact hp.not_dvd_one hpdvd_s

/-! ### Multiplicative major-arc weight $\kappa_w$ -/

/-- Prime-power factor $\kappa_w(p^l)$ of the multiplicative weight $\kappa_w$ (`\eqref{kapp}`,
lines 285–291). -/
noncomputable def kappaPrimePow (p l w : ℕ) : ℝ :=
  if l = 0 then 1
  else if p ∣ w then
    if p = 3 then
      if l = 1 then 2 else if l = 2 then 1 else 0
    else
      if l = 1 then 2 * (p : ℝ) ^ (-(1 / 2 : ℝ)) else 0
  else
    let m : ℕ := (l - 1) / 3
    if l % 3 = 1 then 2 * (p : ℝ) ^ (-(m : ℝ) - 1 / 2)
    else (p : ℝ) ^ (-(m : ℝ) - 1)

/-- Definitional equality for `kappaPrimePow`. -/
theorem kappaPrimePow_def (p l w : ℕ) :
    kappaPrimePow p l w =
      if l = 0 then 1
      else if p ∣ w then
        if p = 3 then
          if l = 1 then 2 else if l = 2 then 1 else 0
        else
          if l = 1 then 2 * (p : ℝ) ^ (-(1 / 2 : ℝ)) else 0
      else
        let m : ℕ := (l - 1) / 3
        if l % 3 = 1 then 2 * (p : ℝ) ^ (-(m : ℝ) - 1 / 2)
        else (p : ℝ) ^ (-(m : ℝ) - 1) := rfl

@[simp, grind =]
theorem kappaPrimePow_zero (p w : ℕ) : kappaPrimePow p 0 w = 1 := by simp [kappaPrimePow_def]

theorem kappaPrimePow_nonneg (p l w : ℕ) : 0 ≤ kappaPrimePow p l w := by
  rw [kappaPrimePow_def]
  split_ifs <;> positivity

/-- Periodicity recurrence $\kappa_w(p^{l+3}) = p^{-1}\kappa_w(p^l)$ when $p \nmid w$ and
$l \ge 1$. -/
theorem kappaPrimePow_add_three_of_not_dvd {p l w : ℕ} (hp : p.Prime) (hpw : ¬ p ∣ w)
    (hl : 1 ≤ l) :
    kappaPrimePow p (l + 3) w = (p : ℝ)⁻¹ * kappaPrimePow p l w := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  rw [kappaPrimePow_def, kappaPrimePow_def]
  have hl0 : l ≠ 0 := by omega
  have hl30 : l + 3 ≠ 0 := by omega
  have hmod : (l + 3) % 3 = l % 3 := by omega
  have hdiv : (l + 3 - 1) / 3 = (l - 1) / 3 + 1 := by omega
  simp only [hl0, hl30, hpw, ↓reduceIte, hmod, hdiv]
  split_ifs with hm
  · rw [show -((((l - 1) / 3 + 1 : ℕ) : ℝ)) - 1 / 2 =
        (-(((l - 1) / 3 : ℕ) : ℝ) - 1 / 2) + (-1) by push_cast; ring,
      Real.rpow_add hp_pos, Real.rpow_neg_one]
    ring
  · rw [show -((((l - 1) / 3 + 1 : ℕ) : ℝ)) - 1 =
        (-(((l - 1) / 3 : ℕ) : ℝ) - 1) + (-1) by push_cast; ring,
      Real.rpow_add hp_pos, Real.rpow_neg_one]
    ring

/-- Prime-power upper bound $\kappa_w(p^l) \le 2 p^{-l/3}$ for $p \ne 3$ and $l \ge 1$. -/
theorem kappaPrimePow_le_two_mul_rpow_of_ne_three {p l w : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (hl : 1 ≤ l) :
    kappaPrimePow p l w ≤ 2 * (p : ℝ) ^ (-(l : ℝ) / 3) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [kappaPrimePow_def]
  have hl0 : l ≠ 0 := by omega
  simp only [hl0, hp3, ↓reduceIte]
  split_ifs with hpw hl1 hm
  · subst hl1; simp only [Nat.cast_one]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) zero_le_two
  · positivity
  · set m : ℕ := (l - 1) / 3
    have hm_eq : l = 3 * m + 1 := by omega
    have hexp : -(m : ℝ) - 1 / 2 ≤ -(l : ℝ) / 3 := by
      rw [hm_eq]; push_cast; linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp) zero_le_two
  · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, l = 3 * m + 2 ∨ l = 3 * m + 3 := ⟨(l - 1) / 3, by omega⟩
    have hdiv : (l - 1) / 3 = m := by omega
    rw [hdiv]
    have hexp : -(m : ℝ) - 1 ≤ -(l : ℝ) / 3 := by
      rcases hm_eq with rfl | rfl <;> push_cast <;> linarith
    calc (p : ℝ) ^ (-(m : ℝ) - 1)
        ≤ (p : ℝ) ^ (-(l : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ ≤ 2 * (p : ℝ) ^ (-(l : ℝ) / 3) := by
          linarith [show 0 < (p : ℝ) ^ (-(l : ℝ) / 3) by positivity]

/-- At $p = 3$ and $l \ge 1$, $\kappa_w(3^l) \le 4 \cdot 3^{-l/3}$. -/
theorem kappaPrimePow_three_le_four_mul_rpow {l w : ℕ} (hl : 1 ≤ l) :
    kappaPrimePow 3 l w ≤ 4 * (3 : ℝ) ^ (-(l : ℝ) / 3) := by
  by_cases h3w : 3 ∣ w
  · rw [kappaPrimePow_def]
    have hl0 : l ≠ 0 := by omega
    simp only [hl0, h3w, ↓reduceIte]
    split_ifs with hl1 hl2
    · subst hl1; simp only [Nat.cast_one]
      have hpow : (3 : ℝ) ^ (-(1 / 3 : ℝ)) * (3 : ℝ) ^ (1 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      have h3 : (3 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        rw [← Real.rpow_le_rpow_iff (by positivity) zero_le_two (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hpos : 0 < (3 : ℝ) ^ (-(1 / 3 : ℝ)) := by positivity
      calc (2 : ℝ) = 2 * ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * (3 : ℝ) ^ (1 / 3 : ℝ)) := by rw [hpow, mul_one]
        _ ≤ 2 * ((3 : ℝ) ^ (-(1 / 3 : ℝ)) * 2) := by gcongr
        _ = 4 * (3 : ℝ) ^ (-(1 : ℝ) / 3) := by ring_nf
    · subst hl2; simp only [Nat.cast_ofNat]
      have hpow : (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 : ℝ) ^ (2 / 3 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      have h3 : (3 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
        rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num) (by norm_num : (0 : ℝ) < 3),
          ← Real.rpow_mul (by norm_num)]
        norm_num
      have hpos : 0 < (3 : ℝ) ^ (-(2 / 3 : ℝ)) := by positivity
      calc (1 : ℝ) = (3 : ℝ) ^ (-(2 / 3 : ℝ)) * (3 : ℝ) ^ (2 / 3 : ℝ) := hpow.symm
        _ ≤ (3 : ℝ) ^ (-(2 / 3 : ℝ)) * 4 := by gcongr
        _ = 4 * (3 : ℝ) ^ (-(2 : ℝ) / 3) := by ring_nf
    · positivity
  · rw [kappaPrimePow_def]
    have hl0 : l ≠ 0 := by omega
    simp only [hl0, h3w, ↓reduceIte]
    split_ifs with hm
    · set m : ℕ := (l - 1) / 3
      have hm_eq : l = 3 * m + 1 := by omega
      have hexp : -(m : ℝ) - 1 / 2 ≤ -(l : ℝ) / 3 := by rw [hm_eq]; push_cast; linarith
      calc 2 * (3 : ℝ) ^ (-(m : ℝ) - 1 / 2)
          ≤ 2 * (3 : ℝ) ^ (-(l : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) zero_le_two
        _ ≤ 4 * (3 : ℝ) ^ (-(l : ℝ) / 3) := by
            linarith [show 0 < (3 : ℝ) ^ (-(l : ℝ) / 3) by positivity]
    · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, l = 3 * m + 2 ∨ l = 3 * m + 3 := ⟨(l - 1) / 3, by omega⟩
      have hdiv : (l - 1) / 3 = m := by omega
      rw [hdiv]
      have hexp : -(m : ℝ) - 1 ≤ -(l : ℝ) / 3 := by
        rcases hm_eq with rfl | rfl <;> push_cast <;> linarith
      calc (3 : ℝ) ^ (-(m : ℝ) - 1)
          ≤ (3 : ℝ) ^ (-(l : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ ≤ 4 * (3 : ℝ) ^ (-(l : ℝ) / 3) := by
            linarith [show 0 < (3 : ℝ) ^ (-(l : ℝ) / 3) by positivity]

/-- Sharper prime-power upper bound $\kappa_w(p^l) \le p^{-l/3}$ for $p \ge 67$
(`2^6 = 64 < 67`). -/
theorem kappaPrimePow_le_rpow_of_ge {p l w : ℕ} (hp : p.Prime) (hp67 : 67 ≤ p) (hl : 1 ≤ l) :
    kappaPrimePow p l w ≤ (p : ℝ) ^ (-(l : ℝ) / 3) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge67 : (67 : ℝ) ≤ p := by exact_mod_cast hp67
  have h2_le_p6 : (2 : ℝ) ≤ (p : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff zero_le_two (by positivity) (by norm_num : (0 : ℝ) < 6),
      ← Real.rpow_mul hp_pos.le]
    norm_num; linarith
  rw [kappaPrimePow_def]
  have hl0 : l ≠ 0 := by omega
  have hp3 : p ≠ 3 := by omega
  simp only [hl0, hp3, ↓reduceIte]
  split_ifs with hpw hl1 hm
  · subst hl1; simp only [Nat.cast_one]
    calc 2 * (p : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (p : ℝ) ^ (1 / 6 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le_p6 (by positivity)
      _ = (p : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [← Real.rpow_add hp_pos]; congr 1; norm_num
  · positivity
  · set m : ℕ := (l - 1) / 3
    have hm_eq : l = 3 * m + 1 := by omega
    have hexp : 1 / 6 + (-(m : ℝ) - 1 / 2) = -(l : ℝ) / 3 := by
      rw [hm_eq]; push_cast; ring
    calc 2 * (p : ℝ) ^ (-(m : ℝ) - 1 / 2)
        ≤ (p : ℝ) ^ (1 / 6 : ℝ) * (p : ℝ) ^ (-(m : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right h2_le_p6 (by positivity)
      _ = (p : ℝ) ^ (-(l : ℝ) / 3) := by rw [← Real.rpow_add hp_pos, hexp]
  · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, l = 3 * m + 2 ∨ l = 3 * m + 3 := ⟨(l - 1) / 3, by omega⟩
    have hdiv : (l - 1) / 3 = m := by omega
    rw [hdiv]
    have hexp : -(m : ℝ) - 1 ≤ -(l : ℝ) / 3 := by
      rcases hm_eq with rfl | rfl <;> push_cast <;> linarith
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hexp

/-- Multiplicative major-arc weight $\kappa_w(q) = \prod_{p \mid q} \kappa_w(p^{v_p(q)})$
(`0` at $q = 0$, `1` at $q = 1$). -/
noncomputable def kappaWeight (w q : ℕ) : ℝ :=
  if q = 0 then 0 else ∏ p ∈ q.primeFactors, kappaPrimePow p (q.factorization p) w

/-- Definitional equality for `kappaWeight`. -/
theorem kappaWeight_def (w q : ℕ) :
    kappaWeight w q =
      if q = 0 then 0 else ∏ p ∈ q.primeFactors, kappaPrimePow p (q.factorization p) w :=
  rfl

@[simp, grind =] theorem kappaWeight_zero (w : ℕ) : kappaWeight w 0 = 0 := by simp [kappaWeight_def]
@[simp, grind =] theorem kappaWeight_one (w : ℕ) : kappaWeight w 1 = 1 := by simp [kappaWeight_def]

theorem kappaWeight_nonneg (w q : ℕ) : 0 ≤ kappaWeight w q := by
  rw [kappaWeight_def]
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun p _ ↦ kappaPrimePow_nonneg p _ w

/-- Coprime multiplicativity of `kappaWeight w`. -/
theorem kappaWeight_mul_of_coprime (w : ℕ) {q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂) :
    kappaWeight w (q₁ * q₂) = kappaWeight w q₁ * kappaWeight w q₂ := by
  rcases eq_or_ne q₁ 0 with rfl | hq₁
  · simp
  rcases eq_or_ne q₂ 0 with rfl | hq₂
  · simp
  rw [kappaWeight_def, kappaWeight_def, kappaWeight_def]
  simp only [mul_eq_zero, hq₁, hq₂, or_self, ↓reduceIte, Nat.primeFactors_mul hq₁ hq₂,
    Nat.factorization_mul hq₁ hq₂, Finsupp.add_apply]
  rw [Finset.prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : q₂.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hcop.disjoint_primeFactors hp)
    simp [hnot]
  · refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hnot : q₁.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hcop.disjoint_primeFactors hp)
    simp [hnot]

/-- Evaluation of `kappaWeight w` at prime powers $p^l$. -/
theorem kappaWeight_prime_pow (w : ℕ) {p : ℕ} (hp : p.Prime) (l : ℕ) :
    kappaWeight w (p ^ l) = kappaPrimePow p l w := by
  rcases eq_or_ne l 0 with rfl | hl
  · simp
  have hpl : p ^ l ≠ 0 := pow_ne_zero l hp.ne_zero
  have hpf : (p ^ l).primeFactors = {p} := by
    ext r
    simp only [Nat.mem_primeFactors, ne_eq, hpl, not_false_eq_true, and_true,
      Finset.mem_singleton]
    exact ⟨fun ⟨hr, hrp⟩ ↦ (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrp),
      fun h ↦ by subst h; exact ⟨hp, dvd_pow_self r hl⟩⟩
  rw [kappaWeight_def]
  simp only [hpl, ↓reduceIte, hpf, Finset.prod_singleton, hp.factorization_pow,
    Finsupp.single_eq_same]

private lemma prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma kappaPrimePow_le_three_halves_mul_rpow {p l w : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hl : 1 ≤ l) :
    kappaPrimePow p l w ≤ (3 / 2 : ℝ) * (p : ℝ) ^ (-(l : ℝ) / 3) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
  have hp_ge11 : (11 : ℝ) ≤ p := by exact_mod_cast hp11
  have h43_le : (4 / 3 : ℝ) ≤ (p : ℝ) ^ (1 / 6 : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num : (0 : ℝ) < 6),
      ← Real.rpow_mul hp_pos.le]
    norm_num; linarith
  have h2_le : (2 : ℝ) ≤ (3 / 2 : ℝ) * (p : ℝ) ^ (1 / 6 : ℝ) := by linarith
  rw [kappaPrimePow_def]
  have hl0 : l ≠ 0 := by omega
  have hp3 : p ≠ 3 := by omega
  simp only [hl0, hp3, ↓reduceIte]
  split_ifs with hpw hl1 hm
  · subst hl1; simp only [Nat.cast_one]
    calc 2 * (p : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ ((3 / 2 : ℝ) * (p : ℝ) ^ (1 / 6 : ℝ)) * (p : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = (3 / 2 : ℝ) * ((p : ℝ) ^ (1 / 6 : ℝ) * (p : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
      _ = (3 / 2 : ℝ) * (p : ℝ) ^ (-(1 : ℝ) / 3) := by
          rw [← Real.rpow_add hp_pos]; congr 2; norm_num
  · positivity
  · set m : ℕ := (l - 1) / 3
    have hm_eq : l = 3 * m + 1 := by omega
    have hexp : 1 / 6 + (-(m : ℝ) - 1 / 2) = -(l : ℝ) / 3 := by rw [hm_eq]; push_cast; ring
    calc 2 * (p : ℝ) ^ (-(m : ℝ) - 1 / 2)
        ≤ ((3 / 2 : ℝ) * (p : ℝ) ^ (1 / 6 : ℝ)) * (p : ℝ) ^ (-(m : ℝ) - 1 / 2) :=
          mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = (3 / 2 : ℝ) * ((p : ℝ) ^ (1 / 6 : ℝ) * (p : ℝ) ^ (-(m : ℝ) - 1 / 2)) := by ring
      _ = (3 / 2 : ℝ) * (p : ℝ) ^ (-(l : ℝ) / 3) := by rw [← Real.rpow_add hp_pos, hexp]
  · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, l = 3 * m + 2 ∨ l = 3 * m + 3 := ⟨(l - 1) / 3, by omega⟩
    have hdiv : (l - 1) / 3 = m := by omega
    rw [hdiv]
    have hexp : -(m : ℝ) - 1 ≤ -(l : ℝ) / 3 := by
      rcases hm_eq with rfl | rfl <;> push_cast <;> linarith
    calc (p : ℝ) ^ (-(m : ℝ) - 1)
        ≤ (p : ℝ) ^ (-(l : ℝ) / 3) := Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
      _ ≤ (3 / 2 : ℝ) * (p : ℝ) ^ (-(l : ℝ) / 3) := by
          linarith [show 0 < (p : ℝ) ^ (-(l : ℝ) / 3) by positivity]

/-- Global decay estimate (`\eqref{kapp}`, line 293): $\kappa_w(q) \le 2^{18} q^{-1/3}$ for all
$q \ge 1$ and $w \in \mathbb{N}$. -/
theorem kappaWeight_le_two_pow_eighteen_mul_rpow (w : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    kappaWeight w q ≤ (2 : ℝ) ^ 18 * (q : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  rw [kappaWeight_def]
  simp only [hq0, ↓reduceIte]
  have hq_eq : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
    (Nat.prod_factorization_pow_eq_self hq0).symm
  have hq_fac : (q : ℝ) ^ (-(1 / 3 : ℝ)) =
      ∏ p ∈ q.primeFactors, (p : ℝ) ^ (-(q.factorization p : ℝ) / 3) := by
    have hprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) ^ (q.factorization p : ℝ) := by
      conv_lhs => rw [hq_eq]
      push_cast
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [Real.rpow_natCast]
    rw [hprod, prod_rpow _ _ _ (fun p _ ↦ by positivity)]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Real.rpow_mul (by positivity)]
    congr 1; ring
  rw [← Finset.prod_filter_mul_prod_filter_not q.primeFactors (· < 67)]
  let c : ℕ → ℝ := fun p ↦ if p = 3 then 4 else if p < 11 then 2 else 3 / 2
  have hsmall : ∏ p ∈ q.primeFactors.filter (· < 67), kappaPrimePow p (q.factorization p) w ≤
      (2 : ℝ) ^ 18 *
        ∏ p ∈ q.primeFactors.filter (· < 67), (p : ℝ) ^ (-(q.factorization p : ℝ) / 3) := by
    have hpt : ∏ p ∈ q.primeFactors.filter (· < 67), kappaPrimePow p (q.factorization p) w ≤
        ∏ p ∈ q.primeFactors.filter (· < 67),
          (c p * (p : ℝ) ^ (-(q.factorization p : ℝ) / 3)) :=
      prod_le_prod_of_nonneg _ _ _ (fun p _ ↦ kappaPrimePow_nonneg p _ w) fun p hp ↦ by
        simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
        have hv := hp.1.1.factorization_pos_of_dvd hq0 hp.1.2.1
        dsimp only [c]
        split_ifs with hp3 hp11
        · subst hp3; exact kappaPrimePow_three_le_four_mul_rpow hv
        · exact kappaPrimePow_le_two_mul_rpow_of_ne_three hp.1.1 hp3 hv
        · exact kappaPrimePow_le_three_halves_mul_rpow hp.1.1 (by omega) hv
    have hconst : ∏ p ∈ q.primeFactors.filter (· < 67), c p ≤ (2 : ℝ) ^ 18 := by
      rw [← Finset.prod_filter_mul_prod_filter_not (q.primeFactors.filter (· < 67)) (· < 11)]
      have hcard1 : ((q.primeFactors.filter (· < 67)).filter (· < 11)).card ≤ 4 := by
        refine (Finset.card_le_card (s := (q.primeFactors.filter (· < 67)).filter (· < 11))
          (t := (Finset.range 11).filter Nat.Prime) fun p hp ↦ ?_).trans (by decide)
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range] at hp ⊢
        exact ⟨hp.2, hp.1.1.1⟩
      have hcard2 :
          ((q.primeFactors.filter (· < 67)).filter (fun p ↦ ¬ p < 11)).card ≤ 14 := by
        refine (Finset.card_le_card
          (s := (q.primeFactors.filter (· < 67)).filter (fun p ↦ ¬ p < 11))
          (t := ((Finset.range 67).filter Nat.Prime).filter (fun p ↦ ¬ p < 11)) fun p hp ↦ ?_
          ).trans (by decide)
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1.1⟩, hp.2⟩
      have hp1 : ∏ p ∈ (q.primeFactors.filter (· < 67)).filter (· < 11), c p ≤ 4 ^ 4 := by
        refine (prod_le_prod_of_nonneg _ _ (fun _ ↦ (4 : ℝ))
          (fun p _ ↦ by dsimp only [c]; split_ifs <;> norm_num)
          (fun p _ ↦ by dsimp only [c]; split_ifs <;> norm_num)).trans ?_
        rw [Finset.prod_const]; exact pow_le_pow_right₀ (by norm_num) hcard1
      have hp2 : ∏ p ∈ (q.primeFactors.filter (· < 67)).filter (fun p ↦ ¬ p < 11), c p ≤
          (3 / 2 : ℝ) ^ 14 := by
        refine (prod_le_prod_of_nonneg _ _ (fun _ ↦ (3 / 2 : ℝ))
          (fun p _ ↦ by dsimp only [c]; split_ifs <;> norm_num)
          (fun p hp ↦ by
            simp only [Finset.mem_filter] at hp
            have hp11 : ¬ p < 11 := hp.2
            have hp3 : p ≠ 3 := by omega
            dsimp only [c]; simp [hp3, hp11])).trans ?_
        rw [Finset.prod_const]; exact pow_le_pow_right₀ (by norm_num) hcard2
      exact (mul_le_mul hp1 hp2
        (Finset.prod_nonneg fun p _ ↦ by dsimp only [c]; split_ifs <;> norm_num)
        (by norm_num)).trans (by norm_num)
    calc ∏ p ∈ q.primeFactors.filter (· < 67), kappaPrimePow p (q.factorization p) w
        ≤ ∏ p ∈ q.primeFactors.filter (· < 67),
            (c p * (p : ℝ) ^ (-(q.factorization p : ℝ) / 3)) := hpt
      _ = (∏ p ∈ q.primeFactors.filter (· < 67), c p) *
            ∏ p ∈ q.primeFactors.filter (· < 67), (p : ℝ) ^ (-(q.factorization p : ℝ) / 3) :=
          Finset.prod_mul_distrib
      _ ≤ (2 : ℝ) ^ 18 *
            ∏ p ∈ q.primeFactors.filter (· < 67), (p : ℝ) ^ (-(q.factorization p : ℝ) / 3) :=
          mul_le_mul_of_nonneg_right hconst (Finset.prod_nonneg fun p _ ↦ by positivity)
  have hlarge : ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p < 67),
        kappaPrimePow p (q.factorization p) w ≤
      ∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p < 67),
        (p : ℝ) ^ (-(q.factorization p : ℝ) / 3) := by
    exact prod_le_prod_of_nonneg _ _ _ (fun p _ ↦ kappaPrimePow_nonneg p _ w) fun p hp ↦ by
      simp only [Finset.mem_filter, Nat.mem_primeFactors, not_lt] at hp
      exact kappaPrimePow_le_rpow_of_ge hp.1.1 hp.2
        (hp.1.1.factorization_pos_of_dvd hq0 hp.1.2.1)
  calc (∏ p ∈ q.primeFactors.filter (· < 67), kappaPrimePow p (q.factorization p) w) *
        (∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p < 67), kappaPrimePow p (q.factorization p) w)
      ≤ ((2 : ℝ) ^ 18 * ∏ p ∈ q.primeFactors.filter (· < 67),
          (p : ℝ) ^ (-(q.factorization p : ℝ) / 3)) *
        (∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p < 67),
          (p : ℝ) ^ (-(q.factorization p : ℝ) / 3)) :=
        mul_le_mul hsmall hlarge (Finset.prod_nonneg fun p _ ↦ kappaPrimePow_nonneg p _ w)
          (by positivity)
    _ = (2 : ℝ) ^ 18 *
          ((∏ p ∈ q.primeFactors.filter (· < 67), (p : ℝ) ^ (-(q.factorization p : ℝ) / 3)) *
           (∏ p ∈ q.primeFactors.filter (fun p ↦ ¬ p < 67),
             (p : ℝ) ^ (-(q.factorization p : ℝ) / 3))) := by ring
    _ = (2 : ℝ) ^ 18 * (q : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [Finset.prod_filter_mul_prod_filter_not, ← hq_fac]

/-- Vanishing of $\kappa_w(q)$ when $p^3 \mid q$ and $p \mid w$ (line 323). -/
theorem kappaWeight_eq_zero_of_cube_dvd {w q p : ℕ} (hq : 1 ≤ q) (hp : p.Prime)
    (hpw : p ∣ w) (hp3 : p ^ 3 ∣ q) :
    kappaWeight w q = 0 := by
  have hq0 : q ≠ 0 := by omega
  rw [kappaWeight_def]
  simp only [hq0, ↓reduceIte]
  have hp_mem : p ∈ q.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_pow_self p (by decide)) hp3, hq0⟩
  refine Finset.prod_eq_zero hp_mem ?_
  have hv3 : 3 ≤ q.factorization p := by
    have hfac := (Nat.factorization_le_iff_dvd (pow_ne_zero 3 hp.ne_zero) hq0).mpr hp3 p
    simpa [hp.factorization_pow] using hfac
  rw [kappaPrimePow_def]
  have hv0 : q.factorization p ≠ 0 := by omega
  have hv1 : q.factorization p ≠ 1 := by omega
  have hv2 : q.factorization p ≠ 2 := by omega
  simp [hv0, hpw, hv1, hv2]

/-- Cube-free quadratic bound $\kappa_w(q)^2 \le 3 \cdot 4^{\omega(q)} q^{-1}$ when $q$ is cube-free
(line 324; the extra factor $3$ accounts for $p = 3$ when $3 \mid w$, where
$\kappa_w(3)^2 = 4 \le 12 \cdot 3^{-1}$). -/
theorem kappaWeight_sq_le_of_cubeFree (w : ℕ) {q : ℕ} (hq : 1 ≤ q)
    (hcf : ∀ p : ℕ, p.Prime → ¬ p ^ 3 ∣ q) :
    kappaWeight w q ^ 2 ≤ 3 * (4 : ℝ) ^ q.primeFactors.card * (q : ℝ)⁻¹ := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [kappaWeight_def]
  simp only [hq0, ↓reduceIte, ← Finset.prod_pow]
  have hq_eq : q = ∏ p ∈ q.primeFactors, p ^ q.factorization p :=
    (Nat.prod_factorization_pow_eq_self hq0).symm
  have hq_inv : (q : ℝ)⁻¹ = ∏ p ∈ q.primeFactors, ((p : ℝ) ^ q.factorization p)⁻¹ := by
    conv_lhs => rw [hq_eq]
    push_cast
    rw [Finset.prod_inv_distrib]
  have hpt : ∏ p ∈ q.primeFactors, kappaPrimePow p (q.factorization p) w ^ 2 ≤
      ∏ p ∈ q.primeFactors, (if p = 3 then (12 : ℝ) else 4) * ((p : ℝ) ^ q.factorization p)⁻¹ := by
    exact prod_le_prod_of_nonneg _ _ _ (fun p _ ↦ sq_nonneg _) fun p hp ↦ by
      simp only [Nat.mem_primeFactors] at hp
      have hv_pos : 1 ≤ q.factorization p := hp.1.factorization_pos_of_dvd hq0 hp.2.1
      have hv_lt3 : q.factorization p < 3 := by
        by_contra! hge
        exact hcf p hp.1 ((Nat.factorization_le_iff_dvd (pow_ne_zero 3 hp.1.ne_zero) hq0).mp
          (fun r ↦ by
            by_cases hrp : r = p
            · subst hrp; simp [hp.1.factorization_pow, hge]
            · simp [hp.1.factorization_pow, hrp]))
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.1.pos
      have hp_ge2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.1.two_le
      rcases (by omega : q.factorization p = 1 ∨ q.factorization p = 2) with hv1 | hv2
      · rw [hv1, pow_one]
        by_cases hpw : p ∣ w
        · by_cases hp3 : p = 3
          · subst hp3; simp [kappaPrimePow_def, hpw]; norm_num
          · simp only [kappaPrimePow_def, one_ne_zero, hpw, hp3, ↓reduceIte]
            rw [mul_pow, show ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num [Real.rpow_neg_one]]
            ring_nf; linarith [inv_nonneg.mpr hp_pos.le]
        · have hval : kappaPrimePow p 1 w = 2 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
            simp [kappaPrimePow_def, hpw]
          rw [hval]
          by_cases hp3 : p = 3
          · subst hp3; simp only [↓reduceIte, Nat.cast_ofNat]
            rw [mul_pow, show ((3 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (3 : ℝ)⁻¹ by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num [Real.rpow_neg_one]]
            norm_num
          · simp only [hp3, ↓reduceIte]
            rw [mul_pow, show ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (p : ℝ)⁻¹ by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; norm_num [Real.rpow_neg_one]]
            ring_nf; linarith [inv_nonneg.mpr hp_pos.le]
      · rw [hv2]
        by_cases hpw : p ∣ w
        · by_cases hp3 : p = 3
          · subst hp3; simp [kappaPrimePow_def, hpw]; norm_num
          · simp only [kappaPrimePow_def, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, hpw, hp3,
              ↓reduceIte, ne_eq, not_false_eq_true, zero_pow]
            positivity
        · have hval : kappaPrimePow p 2 w = (p : ℝ) ^ (-(1 : ℝ)) := by
            simp [kappaPrimePow_def, hpw]
          rw [hval]
          by_cases hp3 : p = 3
          · subst hp3; simp only [↓reduceIte]; norm_num
          · simp only [hp3, ↓reduceIte]
            have hsq : ((p : ℝ) ^ (-(1 : ℝ))) ^ 2 = ((p : ℝ) ^ 2)⁻¹ := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
                show -(1 : ℝ) * (2 : ℕ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le,
                Real.rpow_natCast]
            rw [hsq]
            nlinarith [inv_nonneg.mpr (sq_nonneg (p : ℝ))]
  have hconst : ∏ p ∈ q.primeFactors, (if p = 3 then (12 : ℝ) else 4) ≤
      3 * (4 : ℝ) ^ q.primeFactors.card := by
    by_cases h3 : 3 ∈ q.primeFactors
    · rw [← Finset.mul_prod_erase _ _ h3]
      simp only [↓reduceIte]
      have herase : ∏ p ∈ q.primeFactors.erase 3, (if p = 3 then (12 : ℝ) else 4) =
          (4 : ℝ) ^ (q.primeFactors.erase 3).card := by
        calc ∏ p ∈ q.primeFactors.erase 3, (if p = 3 then (12 : ℝ) else 4)
            = ∏ _p ∈ q.primeFactors.erase 3, (4 : ℝ) := by
              refine Finset.prod_congr rfl fun p hp ↦ ?_
              simp only [Finset.ne_of_mem_erase hp, ↓reduceIte]
          _ = (4 : ℝ) ^ (q.primeFactors.erase 3).card := Finset.prod_const _
      rw [herase, Finset.card_erase_of_mem h3]
      have hcard1 : 1 ≤ q.primeFactors.card := Finset.card_pos.mpr ⟨3, h3⟩
      have hpow : (4 : ℝ) ^ q.primeFactors.card = (4 : ℝ) ^ (q.primeFactors.card - 1) * 4 := by
        conv_lhs => rw [show q.primeFactors.card = (q.primeFactors.card - 1) + 1 by omega, pow_succ]
      linarith
    · calc ∏ p ∈ q.primeFactors, (if p = 3 then (12 : ℝ) else 4)
          = ∏ _p ∈ q.primeFactors, (4 : ℝ) := by
            refine Finset.prod_congr rfl fun p hp ↦ ?_
            have hp3 : p ≠ 3 := fun h ↦ h3 (by subst h; exact hp)
            simp only [hp3, ↓reduceIte]
        _ = (4 : ℝ) ^ q.primeFactors.card := Finset.prod_const _
        _ ≤ 3 * (4 : ℝ) ^ q.primeFactors.card := by
            linarith [show 0 < (4 : ℝ) ^ q.primeFactors.card by positivity]
  calc ∏ p ∈ q.primeFactors, kappaPrimePow p (q.factorization p) w ^ 2
      ≤ ∏ p ∈ q.primeFactors, (if p = 3 then (12 : ℝ) else 4) * ((p : ℝ) ^ q.factorization p)⁻¹ :=
        hpt
    _ = (∏ p ∈ q.primeFactors, (if p = 3 then (12 : ℝ) else 4)) *
          ∏ p ∈ q.primeFactors, ((p : ℝ) ^ q.factorization p)⁻¹ := Finset.prod_mul_distrib
    _ ≤ (3 * (4 : ℝ) ^ q.primeFactors.card) * (q : ℝ)⁻¹ := by
        rw [← hq_inv]
        exact mul_le_mul_of_nonneg_right hconst (inv_nonneg.mpr hq_pos.le)

end Papers.arxiv_2409_16795
