module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Porter, "An Infinite Family of
   Real Quadratic Fields with Three Classes of Perfect Unary Forms", arXiv:2404.01538,
   https://arxiv.org/abs/2404.01538. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01538.Defs
public import TauCeti.NumberTheory.NumberField.Quadratic.Basic
public import TauCeti.NumberTheory.NumberField.Quadratic.RingOfIntegers
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Prime.Basic

/-!
# Total Positivity and Gauss Reduction for $a_3$

This module formalizes the third perfect unary form $a_3 x^2$ with
$a_3 = \alpha + \beta \sqrt{d}$ from Section 2 of Christian Porter's
*An Infinite Family of Real Quadratic Fields with Three Classes of Perfect Unary Forms*
(`arXiv:2404.01538`):

- Definition of `formA3` ($\alpha + \beta \theta$) and the reduced form parameter `gaussEps`
  ($k ((m + 1)^2 + 1) + \delta \frac{m + 1}{2}$).
- Arithmetic proof that when $\beta = m(m + 2)$ with odd $m \ge 1$, some prime $p \equiv 3 \pmod 4$
  divides $\beta$, forcing a unit $\alpha + \beta \theta \in \mathcal{O}_K^\times$ to have norm
  $\alpha^2 - d\beta^2 = +1$ and hence $a_3 \in K_{>>0}$ (`norm_unit_eq_one_of_beta_eq`,
  `formA3_isTotallyPositive`).
- Explicit rational trace quadratic form identity for $a_3$ and unified Gauss reduction covering
  both Case 1 ($\delta = 1, k \ge 0$) and Case 2 ($\delta = -1, k \ge 1$)
  (`trace_formA3_mul_sq`, `unaryTraceForm_formA3_gaussReduced`).
- Determination of the minimum $\mu(a_3) = 2\varepsilon$, the four minimal vectors
  $\mathcal{M}(a_3) = \{\pm(n - \theta), \pm(\alpha - \beta\theta)(n + \theta)\}$, and perfection
  of $a_3 x^2$ via Koecher's trace-orthogonality criterion (`unaryMin_formA3`,
  `minimalVectors_formA3`, `formA3_isPerfectUnaryForm`).

## Main declarations

- `Papers.«arxiv-2404.01538».formA3`
- `Papers.«arxiv-2404.01538».gaussEps`
- `Papers.«arxiv-2404.01538».exists_prime_dvd_mod_four_eq_three_of_odd_mul_add_two`
- `Papers.«arxiv-2404.01538».norm_unit_eq_one_of_beta_eq`
- `Papers.«arxiv-2404.01538».formA3_isTotallyPositive`
- `Papers.«arxiv-2404.01538».trace_formA3_mul_sq`
- `Papers.«arxiv-2404.01538».gaussEps_pos`
- `Papers.«arxiv-2404.01538».unaryTraceForm_formA3_gaussReduced`
- `Papers.«arxiv-2404.01538».unaryMin_formA3`
- `Papers.«arxiv-2404.01538».minimalVectors_formA3`
- `Papers.«arxiv-2404.01538».formA3_isPerfectUnaryForm`

## Source correspondence

- `main.tex` (Section 2, lines 137–231): total positivity of $a_3$,
  Gauss reduction in Cases 1 and 2, computation of $\mu(a_3)$ and $\mathcal{M}(a_3)$, and
  perfection of $a_3 x^2$.
-/

@[expose] public section

open Polynomial NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2404_01538

section Definitions

/-- The form coefficient $a_3 = \alpha + \beta \theta \in K$ for integers $\alpha, \beta$. -/
noncomputable def formA3 {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (α β : ℤ) : K :=
  algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K)

/-- Definitional formula for `formA3`. -/
lemma formA3_def {K : Type*} [Field K] [NumberField K] (θ : 𝓞 K) (α β : ℤ) :
    formA3 θ α β = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K) :=
  rfl

/-- The reduced quadratic form parameter
$\varepsilon = k((m + 1)^2 + 1) + \delta \frac{m + 1}{2}$. -/
def gaussEps (k m δ : ℤ) : ℤ :=
  k * ((m + 1) ^ 2 + 1) + δ * ((m + 1) / 2)

/-- Definitional formula for `gaussEps`. -/
lemma gaussEps_def (k m δ : ℤ) :
    gaussEps k m δ = k * ((m + 1) ^ 2 + 1) + δ * ((m + 1) / 2) :=
  rfl

end Definitions

section NormAndTotalPositivity

/-- Any natural number congruent to $3 \pmod 4$ has a prime factor congruent to $3 \pmod 4$. -/
private lemma exists_prime_dvd_mod_four_eq_three {N : ℕ} (hN : N % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ p % 4 = 3 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    have hN2 : 2 ≤ N := by omega
    let p : ℕ := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpdvd : p ∣ N := Nat.minFac_dvd N
    have hp2 : p ≠ 2 := by intro h2; rw [h2] at hpdvd; omega
    have hp_mod : p % 4 = 1 ∨ p % 4 = 3 := by
      rcases hp.eq_two_or_odd with h2 | _ <;> [exact absurd h2 hp2; omega]
    rcases hp_mod with hp1 | hp3
    · let k : ℕ := N / p
      have hk_lt : k < N := Nat.div_lt_self (by omega) hp.one_lt
      have hpk : p * k = N := Nat.mul_div_cancel' hpdvd
      have hk3 : k % 4 = 3 := by
        have hmul : (p * k) % 4 = 3 := by rw [hpk, hN]
        rwa [Nat.mul_mod, hp1, one_mul, Nat.mod_mod] at hmul
      obtain ⟨q, hq, hqk, hq3⟩ := ih k hk_lt hk3
      exact ⟨q, hq, hqk.trans (Dvd.intro_left p hpk), hq3⟩
    · exact ⟨p, hp, hpdvd, hp3⟩

/-- If $m \ge 1$ is odd and $\beta = m(m + 2)$, then there exists a prime $p \equiv 3 \pmod 4$
dividing $\beta$. -/
theorem exists_prime_dvd_mod_four_eq_three_of_odd_mul_add_two {m β : ℤ}
    (hm_odd : Odd m) (hm_ge : 1 ≤ m) (hβ : β = m * (m + 2)) :
    ∃ p : ℕ, p.Prime ∧ (p : ℤ) ∣ β ∧ p % 4 = 3 := by
  obtain ⟨t, rfl⟩ := hm_odd
  rcases (by omega : (2 * t + 1) % 4 = 1 ∨ (2 * t + 1) % 4 = 3) with hm1 | hm3
  · obtain ⟨p, hp, hpN, hp3⟩ := exists_prime_dvd_mod_four_eq_three (N := (2 * t + 3).natAbs)
      (by omega)
    have hpdvd : (p : ℤ) ∣ (2 * t + 1 + 2) := by
      have hcast : ((2 * t + 3).natAbs : ℤ) = 2 * t + 1 + 2 := by omega
      exact hcast ▸ Int.natCast_dvd_natCast.mpr hpN
    exact ⟨p, hp, hβ ▸ dvd_mul_of_dvd_right hpdvd _, hp3⟩
  · obtain ⟨p, hp, hpN, hp3⟩ := exists_prime_dvd_mod_four_eq_three (N := (2 * t + 1).natAbs)
      (by omega)
    have hpdvd : (p : ℤ) ∣ (2 * t + 1) := by
      have hcast : ((2 * t + 1).natAbs : ℤ) = 2 * t + 1 := by omega
      exact hcast ▸ Int.natCast_dvd_natCast.mpr hpN
    exact ⟨p, hp, hβ ▸ dvd_mul_of_dvd_left hpdvd _, hp3⟩

/-- A unit $\alpha + \beta \theta \in \mathcal{O}_K^\times$ with $\beta = m(m + 2)$ for odd
$m \ge 1$ satisfies $\alpha^2 - d \beta^2 = 1$. -/
theorem norm_unit_eq_one_of_beta_eq {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d α β m : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (u : (𝓞 K)ˣ)
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hm_odd : Odd m) (hm_ge : 1 ≤ m) (hβ : β = m * (m + 2)) :
    α ^ 2 - d * β ^ 2 = 1 := by
  have hu_eq : (u : 𝓞 K) = (α : 𝓞 K) + (β : 𝓞 K) * θ := by
    apply RingOfIntegers.coe_injective
    simpa [RingOfIntegers.coe_eq_algebraMap] using hu
  have hnorm_pm : Algebra.norm ℤ (u : 𝓞 K) = 1 ∨ Algebra.norm ℤ (u : 𝓞 K) = -1 :=
    Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ))
  rw [hu_eq, TauCeti.NumberField.norm_int_add_mul_gen hmin hgen β α] at hnorm_pm
  rcases hnorm_pm with h1 | hneg1
  · exact h1
  · exfalso
    obtain ⟨p, hp, hpβ, hp3⟩ :=
      exists_prime_dvd_mod_four_eq_three_of_odd_mul_add_two hm_odd hm_ge hβ
    have : Fact p.Prime := ⟨hp⟩
    have hpdvd : (p : ℤ) ∣ α ^ 2 + 1 := by
      have heq : α ^ 2 + 1 = d * β ^ 2 := by linarith
      rw [heq, sq]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpβ β) d
    have hsq : (α : ZMod p) ^ 2 = -1 := by
      have hz : ((α ^ 2 + 1 : ℤ) : ZMod p) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (α ^ 2 + 1) p).mpr hpdvd
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨(α : ZMod p), by rw [← sq, hsq]⟩ hp3

/-- If $\alpha > 0$, $\beta > 0$, and $\alpha^2 - d \beta^2 = 1$, then
$a_3 = \alpha + \beta \theta$ is totally positive. -/
theorem formA3_isTotallyPositive {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d α β : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hα : 0 < α) (hβ : 0 < β) (hpell : α ^ 2 - d * β ^ 2 = 1) :
    NumberField.IsTotallyPositive (formA3 θ α β) := by
  rw [NumberField.isTotallyPositive_iff]
  intro w hw
  let φ := embedding_of_isReal hw
  have hθ2 : (φ (θ : K)) ^ 2 = (d : ℝ) := by
    rw [← map_pow, NumberField.coe_gen_sq hmin]; simp
  have hval : φ (formA3 θ α β) = (α : ℝ) + (β : ℝ) * φ (θ : K) := by
    simp [formA3_def]
  rw [hval]
  have hαR : (0 : ℝ) < (α : ℝ) := by exact_mod_cast hα
  have hβR : (0 : ℝ) < (β : ℝ) := by exact_mod_cast hβ
  rcases le_or_gt 0 (φ (θ : K)) with hθ_nonneg | hθ_neg
  · nlinarith
  · have hpellR : (α : ℝ) ^ 2 - (d : ℝ) * (β : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
    have hv : 0 < (α : ℝ) - (β : ℝ) * φ (θ : K) := by nlinarith
    have huv : ((α : ℝ) + (β : ℝ) * φ (θ : K)) * ((α : ℝ) - (β : ℝ) * φ (θ : K)) = 1 := by
      linear_combination hpellR - (β : ℝ) ^ 2 * hθ2
    nlinarith

end NormAndTotalPositivity

section TraceAndAlgebraicIdentities

/-- General trace identity for `c * (p₀ + p₁ * θ) ^ 2` when `c = c₀ + c₁ * θ`. -/
private lemma trace_quadratic_coords {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (c₀ c₁ p₀ p₁ : ℚ) :
    Algebra.trace ℚ K
      ((algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * (θ : K)) *
        (algebraMap ℚ K p₀ + algebraMap ℚ K p₁ * (θ : K)) ^ 2) =
      2 * (c₀ * (p₀ ^ 2 + (d : ℚ) * p₁ ^ 2) + (d : ℚ) * c₁ * (2 * p₀ * p₁)) := by
  have hθ2 : (θ : K) ^ 2 = algebraMap ℚ K (d : ℚ) := NumberField.coe_gen_sq_ratCast hmin
  have hθ3 : (θ : K) ^ 3 = algebraMap ℚ K (d : ℚ) * (θ : K) := by
    calc (θ : K) ^ 3 = (θ : K) ^ 2 * (θ : K) := by ring
      _ = algebraMap ℚ K (d : ℚ) * (θ : K) := by rw [hθ2]
  let u₀ : ℚ := p₀ ^ 2 + (d : ℚ) * p₁ ^ 2
  let u₁ : ℚ := 2 * p₀ * p₁
  let w₀ : ℚ := c₀ * u₀ + (d : ℚ) * c₁ * u₁
  let w₁ : ℚ := c₀ * u₁ + c₁ * u₀
  have hexpand :
      (algebraMap ℚ K c₀ + algebraMap ℚ K c₁ * (θ : K)) *
        (algebraMap ℚ K p₀ + algebraMap ℚ K p₁ * (θ : K)) ^ 2 =
        algebraMap ℚ K w₀ + algebraMap ℚ K w₁ * (θ : K) := by
    simp only [w₀, w₁, u₀, u₁, map_add, map_mul, map_pow, map_ofNat]
    linear_combination (algebraMap ℚ K c₀ * algebraMap ℚ K p₁ ^ 2 +
      2 * algebraMap ℚ K c₁ * algebraMap ℚ K p₀ * algebraMap ℚ K p₁) * hθ2 +
      (algebraMap ℚ K c₁ * algebraMap ℚ K p₁ ^ 2) * hθ3
  rw [hexpand, map_add, ← Algebra.smul_def, map_smul, Algebra.trace_algebraMap,
    NumberField.finrank_rat_eq_two hmin hgen, NumberField.trace_gen_eq_zero hmin, smul_zero,
    add_zero, nsmul_eq_mul, Nat.cast_ofNat]

/-- Trace identity for the unary quadratic form $a_3 x^2$ evaluated at $x_0 + x_1 \theta$. -/
theorem trace_formA3_mul_sq {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (α β : ℤ) (x₀ x₁ : ℚ) :
    Algebra.trace ℚ K
      (formA3 θ α β * (algebraMap ℚ K x₀ + algebraMap ℚ K x₁ * (θ : K)) ^ 2) =
      2 * ((α : ℚ) * x₀ ^ 2 + (d : ℚ) * (α : ℚ) * x₁ ^ 2 +
        2 * (d : ℚ) * (β : ℚ) * x₀ * x₁) := by
  rw [formA3_def, trace_quadratic_coords hmin hgen]
  ring

/-- `unaryTraceForm (formA3 θ α β)` evaluated at an integral element $x_0 + x_1 \theta$. -/
lemma unaryTraceForm_formA3_add_mul_gen {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (α β x₀ x₁ : ℤ) :
    unaryTraceForm (formA3 θ α β) ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) =
      2 * ((α : ℚ) * (x₀ : ℚ) ^ 2 + (d : ℚ) * (α : ℚ) * (x₁ : ℚ) ^ 2 +
        2 * (d : ℚ) * (β : ℚ) * (x₀ : ℚ) * (x₁ : ℚ)) := by
  have hcoe : (((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ : 𝓞 K) : K) =
      algebraMap ℚ K (x₀ : ℚ) + algebraMap ℚ K (x₁ : ℚ) * (θ : K) := by
    simp [RingOfIntegers.coe_eq_algebraMap]
  rw [unaryTraceForm_def, hcoe, trace_formA3_mul_sq hmin hgen]

/-- Algebraic identities linking $\alpha, \beta, n, r, d, \varepsilon$ in both Case 1 ($\delta = 1$)
and Case 2 ($\delta = -1$). -/
private lemma gauss_int_identities {k m δ α β n r d : ℤ}
    (hm_odd : Odd m) (hβ : β = m * (m + 2)) (hδ : δ = 1 ∨ δ = -1)
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hn : n = k * β + δ * ((m + 1) / 2))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hd_eq : d = n ^ 2 + r) :
    let ε : ℤ := gaussEps k m δ
    (d * α + n ^ 2 * α - 2 * n * d * β = ε) ∧
    (α + (m + 1) ^ 2 * ε + 2 * δ * (m + 1) * (d * β - n * α) = ε) ∧
    ((d * β - n * α) + δ * (m + 1) * ε = δ * (2 * k * (m + 1) + δ)) ∧
    (α - n * β = -δ * (m + 1)) ∧
    (α * n - d * β = δ * (m + 1) * n - 1) ∧
    ((n ^ 2 + d) * (2 * (α * n - d * β) * (α - n * β)) -
      (-2 * n) * ((α * n - d * β) ^ 2 + d * (α - n * β) ^ 2) = -2 * ε) := by
  obtain ⟨t, ht⟩ := hm_odd
  have hm1 : (m - 1) / 2 = t := by omega
  have hm2 : (m + 1) / 2 = t + 1 := by omega
  dsimp only
  rw [gaussEps_def, hd_eq, hr, hα, hn, hβ, hm1, hm2, ht]
  rcases hδ with rfl | rfl <;>
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

end TraceAndAlgebraicIdentities

section GaussReduction

/-- Every element of $\mathcal{O}_K$ is of the form $x_0 + x_1 \theta$ when $d$ is squarefree and
$d \not\equiv 1 \pmod 4$. -/
private lemma exists_int_add_mul_gen {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hsf : Squarefree d)
    (hd4 : d % 4 ≠ 1) (z : 𝓞 K) :
    ∃ x₀ x₁ : ℤ, z = (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ := by
  let S : Subalgebra ℤ (𝓞 K) :=
    { carrier := {w : 𝓞 K | ∃ a b : ℤ, w = (a : 𝓞 K) + (b : 𝓞 K) * θ}
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + d * b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
        have hθ2 : θ ^ 2 = (d : 𝓞 K) := by simpa using NumberField.gen_sq hmin
        push_cast
        linear_combination (b₁ : 𝓞 K) * (b₂ : 𝓞 K) * hθ2
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        exact ⟨a₁ + a₂, b₁ + b₂, by push_cast; ring⟩
      algebraMap_mem' := fun a => ⟨a, 0, by simp⟩ }
  have htop : (⊤ : Subalgebra ℤ (𝓞 K)) ≤ S := by
    rw [← NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hsf hd4]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨0, 1, by simp⟩)
  exact htop (by trivial)

/-- Positivity of the reduced form parameter $\varepsilon = \mathrm{gaussEps}(k, m, \delta)$ in both
Case 1 ($\delta = 1, k \ge 0$) and Case 2 ($\delta = -1, k \ge 1$). -/
theorem gaussEps_pos {k m δ : ℤ} (hm_odd : Odd m) (hm_ge : 3 ≤ m)
    (hδ : δ = 1 ∨ δ = -1) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k)) :
    0 < gaussEps k m δ := by
  obtain ⟨t, ht⟩ := hm_odd
  have hm2 : (m + 1) / 2 = t + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  rw [gaussEps_def, hm2, ht]
  rcases hδ with rfl | rfl
  · have hk0 : 0 ≤ k := hk.1 rfl
    nlinarith
  · have hk1 : 1 ≤ k := hk.2 rfl
    nlinarith

/-- Positivity of the cross-term ratio $s = (2k(m + 1) + \delta) / \varepsilon$. -/
theorem gaussReduced_s_pos {k m δ : ℤ} (hm_odd : Odd m) (hm_ge : 3 ≤ m)
    (hδ : δ = 1 ∨ δ = -1) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k)) :
    0 < ((2 * k * (m + 1) + δ : ℤ) : ℚ) / (gaussEps k m δ : ℚ) := by
  have hε : (0 : ℚ) < (gaussEps k m δ : ℚ) := by
    exact_mod_cast gaussEps_pos hm_odd hm_ge hδ hk
  have hnum : 0 < 2 * k * (m + 1) + δ := by
    rcases hδ with rfl | rfl
    · have hk0 : 0 ≤ k := hk.1 rfl; nlinarith
    · have hk1 : 1 ≤ k := hk.2 rfl; nlinarith
  exact div_pos (by exact_mod_cast hnum) hε

/-- Strict Gauss reduction bound $s < 1 / 2$ when $r \neq -1$. -/
theorem gaussReduced_s_lt_half {k m δ r : ℤ} (hm_odd : Odd m) (hm_ge : 3 ≤ m)
    (hδ : δ = 1 ∨ δ = -1) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hr_ne_neg_one : r ≠ -1) :
    ((2 * k * (m + 1) + δ : ℤ) : ℚ) / (gaussEps k m δ : ℚ) < 1 / 2 := by
  have hε_pos : (0 : ℚ) < (gaussEps k m δ : ℚ) := by
    exact_mod_cast gaussEps_pos hm_odd hm_ge hδ hk
  have hk_ne : k ≠ 0 := by rintro rfl; exact hr_ne_neg_one (by simpa using hr)
  have hk1 : 1 ≤ k := by
    rcases hδ with rfl | rfl
    · have := hk.1 rfl; omega
    · exact hk.2 rfl
  obtain ⟨t, ht⟩ := hm_odd
  have hm2 : (m + 1) / 2 = t + 1 := by omega
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hk' : 0 ≤ k' := by omega
  have ht' : 0 ≤ t' := by omega
  have hdiff : 2 * (2 * (k' + 1) * (m + 1) + δ) < gaussEps (k' + 1) m δ := by
    rw [gaussEps_def, hm2, ht]
    rcases hδ with rfl | rfl <;>
      nlinarith [mul_nonneg hk' ht', mul_nonneg hk' (sq_nonneg t'), sq_nonneg t']
  have hdiffQ : 2 * ((2 * (k' + 1) * (m + 1) + δ : ℤ) : ℚ) < (gaussEps (k' + 1) m δ : ℚ) := by
    exact_mod_cast hdiff
  rw [div_lt_div_iff₀ hε_pos (by norm_num)]
  linarith

/-- Unimodular change of variables reducing `unaryTraceForm (formA3 θ α β)` to a Gauss-reduced
binary quadratic form $2\varepsilon (y_0^2 + y_1^2 + 2\delta s y_0 y_1)$. -/
theorem unaryTraceForm_formA3_gaussReduced {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d α β m δ k n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hm_odd : Odd m) (hβ : β = m * (m + 2)) (hδ : δ = 1 ∨ δ = -1)
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hn : n = k * β + δ * ((m + 1) / 2))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hd_eq : d = n ^ 2 + r)
    (hm_ge : 3 ≤ m) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k)) (x₀ x₁ : ℤ) :
    let ε : ℤ := gaussEps k m δ
    let s : ℚ := ((2 * k * (m + 1) + δ : ℤ) : ℚ) / (ε : ℚ)
    let y₀ : ℤ := x₀ + n * x₁
    let y₁ : ℤ := x₁ - δ * (m + 1) * y₀
    unaryTraceForm (formA3 θ α β) ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) =
      2 * (ε : ℚ) * ((y₀ : ℚ) ^ 2 + (y₁ : ℚ) ^ 2 +
        2 * (δ : ℚ) * s * (y₀ : ℚ) * (y₁ : ℚ)) := by
  dsimp only
  have hid := gauss_int_identities hm_odd hβ hδ hα hn hr hd_eq
  dsimp only at hid
  obtain ⟨hid1, hid2, hid3, -, -, -⟩ := hid
  have hε_ne : (gaussEps k m δ : ℚ) ≠ 0 := by
    exact_mod_cast (gaussEps_pos hm_odd hm_ge hδ hk).ne'
  have hid1Q : (d : ℚ) * (α : ℚ) + (n : ℚ) ^ 2 * (α : ℚ) -
      2 * (n : ℚ) * (d : ℚ) * (β : ℚ) = (gaussEps k m δ : ℚ) := by exact_mod_cast hid1
  have hid2Q : (α : ℚ) + ((m : ℚ) + 1) ^ 2 * (gaussEps k m δ : ℚ) +
      2 * (δ : ℚ) * ((m : ℚ) + 1) * ((d : ℚ) * (β : ℚ) - (n : ℚ) * (α : ℚ)) =
      (gaussEps k m δ : ℚ) := by exact_mod_cast hid2
  have hid3Q : (d : ℚ) * (β : ℚ) - (n : ℚ) * (α : ℚ) +
      (δ : ℚ) * ((m : ℚ) + 1) * (gaussEps k m δ : ℚ) =
      (δ : ℚ) * (2 * (k : ℚ) * ((m : ℚ) + 1) + (δ : ℚ)) := by exact_mod_cast hid3
  have hδ2 : (δ : ℚ) ^ 2 = 1 := by rcases hδ with rfl | rfl <;> norm_num
  rw [unaryTraceForm_formA3_add_mul_gen hmin hgen]
  set y₀Q : ℚ := (x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ)
  set y₁Q : ℚ := (x₁ : ℚ) - (δ : ℚ) * ((m : ℚ) + 1) * y₀Q
  have hx1 : (x₁ : ℚ) = y₁Q + (δ : ℚ) * ((m : ℚ) + 1) * y₀Q := by dsimp only [y₁Q]; ring
  have hx0 : (x₀ : ℚ) = y₀Q - (n : ℚ) * (x₁ : ℚ) := by dsimp only [y₀Q]; ring
  have step1 : (α : ℚ) * (x₀ : ℚ) ^ 2 + (d : ℚ) * (α : ℚ) * (x₁ : ℚ) ^ 2 +
      2 * (d : ℚ) * (β : ℚ) * (x₀ : ℚ) * (x₁ : ℚ) =
      (α : ℚ) * y₀Q ^ 2 + (gaussEps k m δ : ℚ) * (x₁ : ℚ) ^ 2 +
        2 * ((d : ℚ) * (β : ℚ) - (n : ℚ) * (α : ℚ)) * y₀Q * (x₁ : ℚ) := by
    rw [hx0, ← hid1Q]; ring
  have step2 : (α : ℚ) * y₀Q ^ 2 + (gaussEps k m δ : ℚ) * (x₁ : ℚ) ^ 2 +
      2 * ((d : ℚ) * (β : ℚ) - (n : ℚ) * (α : ℚ)) * y₀Q * (x₁ : ℚ) =
      (gaussEps k m δ : ℚ) * (y₀Q ^ 2 + y₁Q ^ 2) +
        2 * (δ : ℚ) * (2 * (k : ℚ) * ((m : ℚ) + 1) + (δ : ℚ)) * y₀Q * y₁Q := by
    rw [hx1]
    linear_combination y₀Q ^ 2 * hid2Q + 2 * y₀Q * y₁Q * hid3Q +
      y₀Q ^ 2 * ((m : ℚ) + 1) ^ 2 * (gaussEps k m δ : ℚ) * hδ2
  have hcast : ((x₀ + n * x₁ : ℤ) : ℚ) = y₀Q ∧
      ((x₁ - δ * (m + 1) * (x₀ + n * x₁) : ℤ) : ℚ) = y₁Q := by
    push_cast [y₀Q, y₁Q]; exact ⟨rfl, rfl⟩
  rw [hcast.1, hcast.2, step1, step2]
  field_simp [hε_ne]
  push_cast
  ring

/-- Lower bound and equality characterization for the Gauss-reduced binary quadratic form
$y_0^2 + y_1^2 + 2\delta s y_0 y_1$ on $\mathbb{Z}^2$ when $0 < s < 1/2$ and $\delta = \pm 1$. -/
private lemma reduced_quad_ge_one_and_eq_iff {s : ℚ} {δ : ℤ}
    (hs_pos : 0 < s) (hs_lt : s < 1 / 2) (hδ : δ = 1 ∨ δ = -1) (y₀ y₁ : ℤ) :
    (y₀ ≠ 0 ∨ y₁ ≠ 0 →
      1 ≤ (y₀ : ℚ) ^ 2 + (y₁ : ℚ) ^ 2 + 2 * (δ : ℚ) * s * (y₀ : ℚ) * (y₁ : ℚ)) ∧
    ((y₀ : ℚ) ^ 2 + (y₁ : ℚ) ^ 2 + 2 * (δ : ℚ) * s * (y₀ : ℚ) * (y₁ : ℚ) = 1 ↔
      (y₀ = 0 ∧ y₁ = -1) ∨ (y₀ = 0 ∧ y₁ = 1) ∨
        (y₀ = -1 ∧ y₁ = 0) ∨ (y₀ = 1 ∧ y₁ = 0)) := by
  have int_sq_ge_one : ∀ z : ℤ, z ≠ 0 → (1 : ℚ) ≤ (z : ℚ) ^ 2 := by
    intro z hz
    have : (1 : ℤ) ≤ z ^ 2 := by
      rcases lt_or_gt_of_ne hz with h | h <;> nlinarith
    exact_mod_cast this
  have hboth : y₀ ≠ 0 → y₁ ≠ 0 →
      1 < (y₀ : ℚ) ^ 2 + (y₁ : ℚ) ^ 2 + 2 * (δ : ℚ) * s * (y₀ : ℚ) * (y₁ : ℚ) := by
    intro hy₀ hy₁
    have hprod_ne : y₀ * y₁ ≠ 0 := mul_ne_zero hy₀ hy₁
    have hy₀_sq := int_sq_ge_one y₀ hy₀
    have hy₁_sq := int_sq_ge_one y₁ hy₁
    rcases lt_or_gt_of_ne hprod_ne with hneg | hpos
    · have hprodQ : (y₀ : ℚ) * (y₁ : ℚ) ≤ -1 := by
        have : y₀ * y₁ ≤ -1 := by omega
        exact_mod_cast this
      rcases hδ with rfl | rfl <;> norm_num
      · have hsq := sq_nonneg ((y₀ : ℚ) + (y₁ : ℚ))
        have hmul : 0 < (1 - 2 * s) * (-(y₀ : ℚ) * (y₁ : ℚ)) :=
          mul_pos (by linarith) (by linarith)
        linarith
      · have hmul : 0 < 2 * s * (-(y₀ : ℚ) * (y₁ : ℚ)) :=
          mul_pos (by linarith) (by linarith)
        linarith
    · have hprodQ : (1 : ℚ) ≤ (y₀ : ℚ) * (y₁ : ℚ) := by
        have : 1 ≤ y₀ * y₁ := by omega
        exact_mod_cast this
      rcases hδ with rfl | rfl <;> norm_num
      · have hmul : 0 < 2 * s * ((y₀ : ℚ) * (y₁ : ℚ)) :=
          mul_pos (by linarith) (by linarith)
        linarith
      · have hsq := sq_nonneg ((y₀ : ℚ) - (y₁ : ℚ))
        have hmul : 0 < (1 - 2 * s) * ((y₀ : ℚ) * (y₁ : ℚ)) :=
          mul_pos (by linarith) (by linarith)
        linarith
  constructor
  · intro hne
    by_cases hy₀ : y₀ = 0
    · subst hy₀
      simpa using int_sq_ge_one y₁ (hne.resolve_left (not_not.mpr rfl))
    · by_cases hy₁ : y₁ = 0
      · subst hy₁
        simpa using int_sq_ge_one y₀ hy₀
      · exact (hboth hy₀ hy₁).le
  · constructor
    · intro hQ
      by_cases hy₀ : y₀ = 0
      · subst hy₀
        have hQ1 : (y₁ : ℚ) ^ 2 = 1 := by simpa using hQ
        have hy₁_sq : y₁ ^ 2 = 1 := by exact_mod_cast hQ1
        rcases sq_eq_one_iff.mp hy₁_sq with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
      · by_cases hy₁ : y₁ = 0
        · subst hy₁
          have hQ1 : (y₀ : ℚ) ^ 2 = 1 := by simpa using hQ
          have hy₀_sq : y₀ ^ 2 = 1 := by exact_mod_cast hQ1
          rcases sq_eq_one_iff.mp hy₀_sq with rfl | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · exact False.elim ((hboth hy₀ hy₁).ne' hQ)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- Evaluating `unaryTraceForm (formA3 θ α β)` at $n - \theta$ gives $2\varepsilon$. -/
private lemma unaryTraceForm_formA3_v1 {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d α β m δ k n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hm_odd : Odd m) (hβ : β = m * (m + 2)) (hδ : δ = 1 ∨ δ = -1)
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hn : n = k * β + δ * ((m + 1) / 2))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hd_eq : d = n ^ 2 + r)
    (hm_ge : 3 ≤ m) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k)) :
    unaryTraceForm (formA3 θ α β) ((n : 𝓞 K) - θ) = ((2 * gaussEps k m δ : ℤ) : ℚ) := by
  have hsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
  rw [hsub, unaryTraceForm_formA3_gaussReduced hmin hgen hm_odd hβ hδ hα hn hr hd_eq hm_ge hk]
  have hy₀ : n + n * (-1) = 0 := by ring
  have hy₁ : (-1 : ℤ) - δ * (m + 1) * 0 = -1 := by ring
  rw [hy₀, hy₁]
  push_cast
  ring

/-- Evaluating `unaryTraceForm (formA3 θ α β)` at $(\alpha - \beta \theta)(n + \theta)$ gives
$2\varepsilon$. -/
private lemma unaryTraceForm_formA3_v2 {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d α β m δ k n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hm_odd : Odd m) (hβ : β = m * (m + 2)) (hδ : δ = 1 ∨ δ = -1)
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hn : n = k * β + δ * ((m + 1) / 2))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hd_eq : d = n ^ 2 + r)
    (hm_ge : 3 ≤ m) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k)) :
    unaryTraceForm (formA3 θ α β) (((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)) =
      ((2 * gaussEps k m δ : ℤ) : ℚ) := by
  have hid := gauss_int_identities hm_odd hβ hδ hα hn hr hd_eq
  dsimp only at hid
  obtain ⟨-, -, -, hid4, hid5, -⟩ := hid
  have hθ2 : θ ^ 2 = (d : 𝓞 K) := by simpa using NumberField.gen_sq hmin
  have hv2_eq : ((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ) =
      ((δ * (m + 1) * n - 1 : ℤ) : 𝓞 K) + ((-δ * (m + 1) : ℤ) : 𝓞 K) * θ := by
    have hid4O : ((α - n * β : ℤ) : 𝓞 K) = ((-δ * (m + 1) : ℤ) : 𝓞 K) := by exact_mod_cast hid4
    have hid5O : ((α * n - d * β : ℤ) : 𝓞 K) = ((δ * (m + 1) * n - 1 : ℤ) : 𝓞 K) := by
      exact_mod_cast hid5
    calc ((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)
        = ((α : 𝓞 K) * (n : 𝓞 K) - (β : 𝓞 K) * θ ^ 2) +
            ((α : 𝓞 K) - (n : 𝓞 K) * (β : 𝓞 K)) * θ := by ring
      _ = ((α * n - d * β : ℤ) : 𝓞 K) + ((α - n * β : ℤ) : 𝓞 K) * θ := by
          rw [hθ2]; push_cast; ring
      _ = ((δ * (m + 1) * n - 1 : ℤ) : 𝓞 K) + ((-δ * (m + 1) : ℤ) : 𝓞 K) * θ := by
          rw [hid4O, hid5O]
  rw [hv2_eq, unaryTraceForm_formA3_gaussReduced hmin hgen hm_odd hβ hδ hα hn hr hd_eq hm_ge hk]
  have hy₀ : (δ * (m + 1) * n - 1) + n * (-δ * (m + 1)) = -1 := by ring
  have hy₁ : (-δ * (m + 1)) - δ * (m + 1) * (-1) = 0 := by ring
  rw [hy₀, hy₁]
  push_cast
  ring

/-- The minimum $\mu(a_3)$ of `unaryTraceForm (formA3 θ α β)` over $\mathcal{O}_K \setminus \{0\}$
equals $2\varepsilon = 2\,\mathrm{gaussEps}(k, m, \delta)$. -/
theorem unaryMin_formA3 {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d α β m δ k n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2))
    (hδ : δ = 1 ∨ δ = -1) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k))
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hn : n = k * β + δ * ((m + 1) / 2))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hd_eq : d = n ^ 2 + r)
    (hr_ne_neg_one : r ≠ -1) :
    unaryMin (formA3 θ α β) = ((2 * gaussEps k m δ : ℤ) : ℚ) := by
  have hd4 : d % 4 ≠ 1 := by omega
  have hε_pos : (0 : ℚ) < (gaussEps k m δ : ℚ) := by
    exact_mod_cast gaussEps_pos hm_odd hm_ge hδ hk
  have hs_pos := gaussReduced_s_pos hm_odd hm_ge hδ hk
  have hs_lt := gaussReduced_s_lt_half hm_odd hm_ge hδ hk hr hr_ne_neg_one
  refine unaryMin_eq_of_le ?_ ?_
  · refine ⟨(n : 𝓞 K) - θ, ?_,
        unaryTraceForm_formA3_v1 hmin hgen hm_odd hβ hδ hα hn hr hd_eq hm_ge hk⟩
    intro h0
    apply NumberField.gen_notMem_range hmin
    refine ⟨(n : ℚ), ?_⟩
    have hcoe0 : (((n : 𝓞 K) - θ : 𝓞 K) : K) = 0 := by rw [h0]; simp
    simp only [map_sub, map_intCast, ← RingOfIntegers.coe_eq_algebraMap] at hcoe0
    rw [eq_ratCast (algebraMap ℚ K), Rat.cast_intCast]
    exact sub_eq_zero.mp hcoe0
  · intro x hx
    obtain ⟨x₀, x₁, rfl⟩ := exists_int_add_mul_gen hmin hgen hd_sf hd4 x
    let y₀ : ℤ := x₀ + n * x₁
    let y₁ : ℤ := x₁ - δ * (m + 1) * y₀
    have hy_ne : y₀ ≠ 0 ∨ y₁ ≠ 0 := by
      by_contra hzero
      rw [not_or, not_not, not_not] at hzero
      have hx1 : x₁ = 0 := by
        have := hzero.2; dsimp only [y₁] at this
        rwa [hzero.1, mul_zero, sub_zero] at this
      have hx0 : x₀ = 0 := by
        have := hzero.1; dsimp only [y₀] at this
        rwa [hx1, mul_zero, add_zero] at this
      exact hx (by rw [hx0, hx1]; simp)
    have hq := (reduced_quad_ge_one_and_eq_iff hs_pos hs_lt hδ y₀ y₁).1 hy_ne
    dsimp only [y₀, y₁] at hq
    rw [unaryTraceForm_formA3_gaussReduced hmin hgen hm_odd hβ hδ hα hn hr hd_eq hm_ge hk]
    push_cast at hq ⊢
    nlinarith

/-- Exact characterization of the four minimal vectors of $a_3 x^2$:
$\mathcal{M}(a_3) = \{\pm(n - \theta), \pm(\alpha - \beta \theta)(n + \theta)\}$. -/
theorem minimalVectors_formA3 {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d α β m δ k n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2))
    (hδ : δ = 1 ∨ δ = -1) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k))
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hn : n = k * β + δ * ((m + 1) / 2))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hd_eq : d = n ^ 2 + r)
    (hr_ne_neg_one : r ≠ -1) :
    minimalVectors (formA3 θ α β) =
      {x : 𝓞 K | x = (n : 𝓞 K) - θ ∨ x = -((n : 𝓞 K) - θ) ∨
        x = ((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ) ∨
        x = -(((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ))} := by
  have hd4 : d % 4 ≠ 1 := by omega
  have hε_pos : (0 : ℚ) < (gaussEps k m δ : ℚ) := by
    exact_mod_cast gaussEps_pos hm_odd hm_ge hδ hk
  have hs_pos := gaussReduced_s_pos hm_odd hm_ge hδ hk
  have hs_lt := gaussReduced_s_lt_half hm_odd hm_ge hδ hk hr hr_ne_neg_one
  have hid := gauss_int_identities hm_odd hβ hδ hα hn hr hd_eq
  dsimp only at hid
  obtain ⟨-, -, -, hid4, hid5, -⟩ := hid
  have hv2_eq : ((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ) =
      ((δ * (m + 1) * n - 1 : ℤ) : 𝓞 K) + ((-δ * (m + 1) : ℤ) : 𝓞 K) * θ := by
    have hθ2 : θ ^ 2 = (d : 𝓞 K) := by simpa using NumberField.gen_sq hmin
    have hid4O : ((α - n * β : ℤ) : 𝓞 K) = ((-δ * (m + 1) : ℤ) : 𝓞 K) := by exact_mod_cast hid4
    have hid5O : ((α * n - d * β : ℤ) : 𝓞 K) = ((δ * (m + 1) * n - 1 : ℤ) : 𝓞 K) := by
      exact_mod_cast hid5
    calc ((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)
        = ((α : 𝓞 K) * (n : 𝓞 K) - (β : 𝓞 K) * θ ^ 2) +
            ((α : 𝓞 K) - (n : 𝓞 K) * (β : 𝓞 K)) * θ := by ring
      _ = ((α * n - d * β : ℤ) : 𝓞 K) + ((α - n * β : ℤ) : 𝓞 K) * θ := by
          rw [hθ2]; push_cast; ring
      _ = ((δ * (m + 1) * n - 1 : ℤ) : 𝓞 K) + ((-δ * (m + 1) : ℤ) : 𝓞 K) * θ := by
          rw [hid4O, hid5O]
  have hmin_eq := unaryMin_formA3 hmin hgen hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα hn hr hd_eq
    hr_ne_neg_one
  ext x
  simp only [mem_minimalVectors_iff, hmin_eq, Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨x₀, x₁, rfl⟩ := exists_int_add_mul_gen hmin hgen hd_sf hd4 x
    rw [unaryTraceForm_formA3_gaussReduced hmin hgen hm_odd hβ hδ hα hn hr hd_eq hm_ge hk] at hx
    let y₀ : ℤ := x₀ + n * x₁
    let y₁ : ℤ := x₁ - δ * (m + 1) * y₀
    have hQ : (y₀ : ℚ) ^ 2 + (y₁ : ℚ) ^ 2 + 2 * (δ : ℚ) *
        (((2 * k * (m + 1) + δ : ℤ) : ℚ) / (gaussEps k m δ : ℚ)) *
          (y₀ : ℚ) * (y₁ : ℚ) = 1 := by
      have hcast : ((2 * gaussEps k m δ : ℤ) : ℚ) = 2 * (gaussEps k m δ : ℚ) := by push_cast; ring
      rw [hcast] at hx
      exact mul_left_cancel₀ (by positivity : (2 * (gaussEps k m δ : ℚ)) ≠ 0)
        (hx.trans (mul_one _).symm)
    have hcases := (reduced_quad_ge_one_and_eq_iff hs_pos hs_lt hδ y₀ y₁).2.mp hQ
    rcases hcases with ⟨hy₀, hy₁⟩ | ⟨hy₀, hy₁⟩ | ⟨hy₀, hy₁⟩ | ⟨hy₀, hy₁⟩
    · have hx1 : x₁ = -1 := by dsimp only [y₁] at hy₁; rw [hy₀] at hy₁; linarith
      have hx0 : x₀ = n := by dsimp only [y₀] at hy₀; rw [hx1] at hy₀; linarith
      left; rw [hx0, hx1]; push_cast; ring
    · have hx1 : x₁ = 1 := by dsimp only [y₁] at hy₁; rw [hy₀] at hy₁; linarith
      have hx0 : x₀ = -n := by dsimp only [y₀] at hy₀; rw [hx1] at hy₀; linarith
      right; left; rw [hx0, hx1]; push_cast; ring
    · have hx1 : x₁ = -δ * (m + 1) := by dsimp only [y₁] at hy₁; rw [hy₀] at hy₁; linarith
      have hx0 : x₀ = δ * (m + 1) * n - 1 := by
        dsimp only [y₀] at hy₀; rw [hx1] at hy₀; linarith
      right; right; left; rw [hv2_eq, hx0, hx1]
    · have hx1 : x₁ = δ * (m + 1) := by dsimp only [y₁] at hy₁; rw [hy₀] at hy₁; linarith
      have hx0 : x₀ = -(δ * (m + 1) * n - 1) := by
        dsimp only [y₀] at hy₀; rw [hx1] at hy₀; linarith
      right; right; right; rw [hv2_eq, hx0, hx1]; push_cast; ring
  · have hv1 := unaryTraceForm_formA3_v1 hmin hgen hm_odd hβ hδ hα hn hr hd_eq hm_ge hk
    have hv2 := unaryTraceForm_formA3_v2 hmin hgen hm_odd hβ hδ hα hn hr hd_eq hm_ge hk
    rintro (rfl | rfl | rfl | rfl)
    · exact hv1
    · rw [unaryTraceForm_neg]; exact hv1
    · exact hv2
    · rw [unaryTraceForm_neg]; exact hv2

/-- The unary quadratic form $a_3 x^2$ is a perfect unary form over $K$. -/
theorem formA3_isPerfectUnaryForm {K : Type*} [Field K] [NumberField K]
    {θ : 𝓞 K} {d α β m δ k n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2))
    (hδ : δ = 1 ∨ δ = -1) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k))
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hn : n = k * β + δ * ((m + 1) / 2))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hd_eq : d = n ^ 2 + r)
    (hr_ne_neg_one : r ≠ -1) :
    IsPerfectUnaryForm (formA3 θ α β) := by
  have hβ_pos : 0 < β := by rw [hβ]; nlinarith
  have hα_pos : 0 < α := by
    obtain ⟨t, ht⟩ := hm_odd
    have hm1 : (m - 1) / 2 = t := by omega
    have ht1 : 1 ≤ t := by omega
    rw [hα, hm1, hβ, ht]
    rcases hδ with rfl | rfl
    · have hk0 : 0 ≤ k := hk.1 rfl; nlinarith
    · have hk1 : 1 ≤ k := hk.2 rfl
      have hA : 8 ≤ (2 * t + 1) ^ 2 - t := by nlinarith
      have hB : 25 ≤ (2 * t + 3) ^ 2 := by nlinarith
      have hAB : 200 ≤ ((2 * t + 1) ^ 2 - t) * (2 * t + 3) ^ 2 := by nlinarith
      have hC : ((2 * t + 1) * (2 * t + 3)) ^ 2 ≤ k * ((2 * t + 1) * (2 * t + 3)) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hk1
      linarith
  have htp : NumberField.IsTotallyPositive (formA3 θ α β) :=
    formA3_isTotallyPositive hmin hα_pos hβ_pos hpell
  have : IsTotallyReal K :=
    NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd_pos.le
  refine (isPerfectUnaryForm_iff_trace_orthogonal_eq_zero htp).mpr fun c hc => ?_
  have hM := minimalVectors_formA3 hmin hgen hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα hn hr hd_eq
    hr_ne_neg_one
  let v₁ : 𝓞 K := (n : 𝓞 K) - θ
  let v₂ : 𝓞 K := ((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)
  have hv₁ : v₁ ∈ minimalVectors (formA3 θ α β) := by rw [hM]; left; rfl
  have hv₂ : v₂ ∈ minimalVectors (formA3 θ α β) := by rw [hM]; right; right; left; rfl
  obtain ⟨c₁, c₀, hc_eq⟩ := NumberField.exists_eq_add_mul_gen hmin hgen c
  have hv₁_coe : (v₁ : K) = algebraMap ℚ K (n : ℚ) + algebraMap ℚ K (-1 : ℚ) * (θ : K) := by
    simp [v₁, RingOfIntegers.coe_eq_algebraMap, sub_eq_add_neg]
  have hv₂_coe : (v₂ : K) =
      algebraMap ℚ K ((α * n - d * β : ℤ) : ℚ) +
        algebraMap ℚ K ((α - n * β : ℤ) : ℚ) * (θ : K) := by
    have hθ2 : (θ : K) ^ 2 = (d : K) := by rw [NumberField.coe_gen_sq hmin]; simp
    have h1 : (v₂ : K) = ((α : K) - (β : K) * (θ : K)) * ((n : K) + (θ : K)) := by
      simp [v₂]
    rw [h1]
    simp only [eq_ratCast, Rat.cast_intCast]
    push_cast
    linear_combination -(β : K) * hθ2
  have heq1 : c₀ * ((n : ℚ) ^ 2 + (d : ℚ)) + (d : ℚ) * c₁ * (-2 * (n : ℚ)) = 0 := by
    have h := hc v₁ hv₁
    rw [hv₁_coe, hc_eq, trace_quadratic_coords hmin hgen] at h
    linarith
  have heq2 : c₀ * (((α * n - d * β : ℤ) : ℚ) ^ 2 + (d : ℚ) * ((α - n * β : ℤ) : ℚ) ^ 2) +
      (d : ℚ) * c₁ * (2 * ((α * n - d * β : ℤ) : ℚ) * ((α - n * β : ℤ) : ℚ)) = 0 := by
    have h := hc v₂ hv₂
    rw [hv₂_coe, hc_eq, trace_quadratic_coords hmin hgen] at h
    linarith
  have hid := gauss_int_identities hm_odd hβ hδ hα hn hr hd_eq
  dsimp only at hid
  obtain ⟨-, -, -, -, -, hdet_int⟩ := hid
  have hdetQ :
      ((n : ℚ) ^ 2 + (d : ℚ)) *
          (2 * ((α * n - d * β : ℤ) : ℚ) * ((α - n * β : ℤ) : ℚ)) -
        (-2 * (n : ℚ)) *
          (((α * n - d * β : ℤ) : ℚ) ^ 2 + (d : ℚ) * ((α - n * β : ℤ) : ℚ) ^ 2) =
        -2 * (gaussEps k m δ : ℚ) := by
    exact_mod_cast hdet_int
  have hε_pos : (0 : ℚ) < (gaussEps k m δ : ℚ) := by
    exact_mod_cast gaussEps_pos hm_odd hm_ge hδ hk
  have hd_ne : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hε2_ne : -2 * (gaussEps k m δ : ℚ) ≠ 0 := by linarith
  have hc0 : c₀ = 0 := by
    have hmul : c₀ * (-2 * (gaussEps k m δ : ℚ)) = 0 := by
      linear_combination (2 * ((α * n - d * β : ℤ) : ℚ) * ((α - n * β : ℤ) : ℚ)) * heq1 -
        (-2 * (n : ℚ)) * heq2 - c₀ * hdetQ
    exact (mul_eq_zero.mp hmul).resolve_right hε2_ne
  have hc1 : c₁ = 0 := by
    have hmul : (d : ℚ) * c₁ * (-2 * (gaussEps k m δ : ℚ)) = 0 := by
      linear_combination ((n : ℚ) ^ 2 + (d : ℚ)) * heq2 -
        (((α * n - d * β : ℤ) : ℚ) ^ 2 + (d : ℚ) * ((α - n * β : ℤ) : ℚ) ^ 2) * heq1 -
        (d : ℚ) * c₁ * hdetQ
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hε2_ne)).resolve_left hd_ne
  rw [hc_eq, hc0, hc1, map_zero, zero_mul, add_zero]

end GaussReduction

end Papers.arxiv_2404_01538
