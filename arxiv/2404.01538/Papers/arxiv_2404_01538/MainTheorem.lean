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
public import Papers.arxiv_2404_01538.QuadraticFieldSetup
public import Papers.arxiv_2404_01538.BaseForms
public import Papers.arxiv_2404_01538.GaussReduction

/-!
# Main Theorem: Real Quadratic Fields with Three Classes of Perfect Unary Forms

This module completes the proof of Theorem 1 (`\label{maintheorem}`) in
Section 2 of Christian Porter's *An Infinite Family of Real Quadratic Fields with Three Classes of
Perfect Unary Forms* (`arXiv:2404.01538`), covering both the second bullet (proved in `main.tex`)
and the first bullet (`theorem_1_first_part`, cited in `main.tex` line 99 from Leibak, Porter, and
Ling 2024, Theorem 1.3):

Note on the fundamental unit hypothesis: `main.tex` line 86 (Theorem 1) omits the qualifier that
$u = \alpha + \beta\sqrt{d}$ is a fundamental unit of $K$, which is supplied in Section 2
(`main.tex` line 134). Both `theorem_1_first_part` and `theorem_1_second_part` restore this
hypothesis via `hfu : IsFundamentalUnit u`.

1. **Arithmetic parameter recovery** (`recover_family_params`): given $K = \mathbb{Q}(\sqrt{d})$
   with $d > 0$ squarefree, $d \equiv 2, 3 \pmod 4$, $d = n^2 + r$ ($-n < r \le n$, $r \neq \pm 1$),
   and fundamental unit $u = \alpha + \beta\theta \in \mathcal{O}_K^\times$ with $\beta = m(m + 2)$
   ($m \ge 3$ odd) and $\alpha \equiv \pm (\frac{m-1}{2}(m+2)^2 + 1) \pmod{\beta^2}$,
   recovers $\alpha > 0$, $\alpha^2 - d\beta^2 = 1$, $\delta \in \{1, -1\}$, and $k \in \mathbb{Z}$
   ($k \ge 0$ for $\delta = 1$; $k \ge 1$ for $\delta = -1$) with
   $n = k\beta + \delta\frac{m+1}{2}$, $r = -2\delta k(m + 1) - 1$, and $-(n - 1) < r$.
2. **Minimal vectors, neighbours, and conjugate form** (`mainTheorem_minimalVectors_formA1`,
   `mainTheorem_minimalVectors_formA2`, `mainTheorem_minimalVectors_formA3`,
   `formA1_formA3_isUnnormalizedNeighbour`, `formA4`, `unitEquiv_formA4_formA3`): establishes the
   exact 4-element minimal vector sets of $a_1, a_2, a_3$, proves that $a_1$ and $a_3$ are
   neighbours sharing $\pm(n - \theta)$, and proves that the conjugate $a_4 = \alpha - \beta\theta$
   satisfies $a_3 = a_4 u^2$.
3. **Pairwise inequivalence and fundamental-domain exhaustion**
   (`formA1_not_perfectFormEquiv_formA2`, `formA1_not_perfectFormEquiv_formA3`,
   `formA2_not_perfectFormEquiv_formA3`, `exists_perfectFormEquiv_three_forms`): proves that
   $a_1, a_2, a_3$ lie in distinct homothety and $GL_1(\mathcal{O}_K)$-equivalence classes, and
   uses the one-dimensional fundamental interval
   $[t_4, t_3] = [-\frac{\beta}{2\alpha}, \frac{\beta}{2\alpha}]$ to show that every perfect unary
   form over $K$ is equivalent to $a_1, a_2,$ or $a_3$.
4. **Main Theorem** (`perfectFormClassCount_eq_three`, `theorem_1_second_part`): deduces
   $n_K = 3$ together with the complete classification of perfect unary forms up to homothety and
   $GL_1(\mathcal{O}_K)$-equivalence.

## Source correspondence

- `main.tex` (Section 1, lines 85–99; Section 2, lines 128–231):
  Theorem 1 (second bullet) and its complete proof.
-/

@[expose] public section

open Polynomial NumberField NumberField.InfinitePlace

namespace Papers.arxiv_2404_01538

section ParameterRecovery

/-- Arithmetic parameter recovery from the congruence on $\alpha \pmod{\beta^2}$ and $\alpha > 0$:
recovers $\delta \in \{1, -1\}$ and $k \in \mathbb{Z}$ ($k \ge 0$ when $\delta = 1$; $k \ge 1$ when
$\delta = -1$) matching the Gauss-reduction parameters $n$ and $r$. -/
theorem recover_family_params {d n r α β m : ℤ}
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2)) (hα_pos : 0 < α)
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1)) :
    ∃ (δ k : ℤ), (δ = 1 ∨ δ = -1) ∧
      ((δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k)) ∧
      α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∧
      n = k * β + δ * ((m + 1) / 2) ∧
      r = -2 * δ * k * (m + 1) - 1 ∧
      -(n - 1) < r := by
  obtain ⟨t, ht⟩ := hm_odd
  have hm1 : (m - 1) / 2 = t := by omega
  have hm2 : (m + 1) / 2 = t + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  set C : ℤ := (m - 1) / 2 * (m + 2) ^ 2 + 1
  have hC_pos : 0 < C := by dsimp [C]; rw [hm1, ht]; nlinarith
  have hC_lt_β2 : C < β ^ 2 := by
    dsimp [C]
    rw [hm1, hβ, ht]
    nlinarith [sq_nonneg t]
  have hex : ∃ (δ k : ℤ), (δ = 1 ∨ δ = -1) ∧ α = k * β ^ 2 + δ * C := by
    rcases hcong with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨1, k, Or.inl rfl, by linarith⟩
    · exact ⟨-1, k, Or.inr rfl, by linarith⟩
  obtain ⟨δ, k, hδ, hα_eq⟩ := hex
  have hk_bound : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k) := by
    have hβ2_pos : 0 < β ^ 2 := by
      have hβ_pos : 0 < β := by rw [hβ, ht]; nlinarith
      positivity
    refine ⟨?_, ?_⟩
    · rintro rfl
      by_contra hlt
      have hk_le : k ≤ -1 := by omega
      have hprod : k * β ^ 2 ≤ -β ^ 2 := by nlinarith
      linarith
    · rintro rfl
      by_contra hlt
      have hk_le : k ≤ 0 := by omega
      have hprod : k * β ^ 2 ≤ 0 := by nlinarith
      linarith
  let n₀ : ℤ := k * β + δ * ((m + 1) / 2)
  let r₀ : ℤ := -2 * δ * k * (m + 1) - 1
  have hd_eq₀ : d = n₀ ^ 2 + r₀ := by
    have hβ2_ne : β ^ 2 ≠ 0 := by rw [hβ, ht]; positivity
    have hmul : (d - (n₀ ^ 2 + r₀)) * β ^ 2 = 0 := by
      have hid : (n₀ ^ 2 + r₀) * β ^ 2 = α ^ 2 - 1 := by
        dsimp [n₀, r₀]
        rw [hα_eq]
        dsimp [C]
        rw [hm1, hm2, hβ, ht]
        rcases hδ with rfl | rfl <;> ring
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hβ2_ne)
  have hβ_gt_2m2 : 2 * (m + 1) < β := by rw [hβ, ht]; nlinarith
  have hn₀_pos : 0 < n₀ := by
    dsimp [n₀]
    rw [hm2]
    rcases hδ with rfl | rfl
    · have hk0 : 0 ≤ k := hk_bound.1 rfl
      have hβ_pos : 0 < β := by rw [hβ, ht]; nlinarith
      nlinarith
    · have hk1 : 1 ≤ k := hk_bound.2 rfl
      nlinarith
  have hr₀_lt : r₀ < n₀ := by
    dsimp [n₀, r₀]
    rw [hm2]
    rcases hδ with rfl | rfl
    · have hk0 : 0 ≤ k := hk_bound.1 rfl
      nlinarith
    · have hk1 : 1 ≤ k := hk_bound.2 rfl
      nlinarith
  have hn_pos : 0 < n := pos_of_sq_add_rem hd_pos hd_eq hr_gt hr_le
  have hr₀_ge_neg : -n₀ < r₀ := by
    dsimp [n₀, r₀]
    rw [hm2]
    rcases hδ with rfl | rfl
    · have hk0 : 0 ≤ k := hk_bound.1 rfl
      rw [hβ, ht]
      have hnonneg : 0 ≤ k * (4 * t ^ 2 + 4 * t - 1) := mul_nonneg hk0 (by nlinarith)
      have hid : k * ((2 * t + 1) * (2 * t + 1 + 2)) =
          2 * 1 * k * (2 * t + 1 + 1) + k * (4 * t ^ 2 + 4 * t - 1) := by ring
      linarith
    · have hk1 : 1 ≤ k := hk_bound.2 rfl
      nlinarith
  have huniq := sq_add_rem_unique hn_pos hn₀_pos hr_gt hr_le hr₀_ge_neg hr₀_lt.le
    (hd_eq.symm.trans hd_eq₀)
  obtain ⟨rfl, rfl⟩ := huniq
  have hr₀_gt : -(n₀ - 1) < r₀ := by
    dsimp [n₀, r₀] at hr_ne_neg_one ⊢
    rw [hm2]
    rcases hδ with rfl | rfl
    · have hk0 : 0 ≤ k := hk_bound.1 rfl
      rw [hβ, ht]
      have hnonneg : 0 ≤ k * (4 * t ^ 2 + 4 * t - 1) := mul_nonneg hk0 (by nlinarith)
      have hid : k * ((2 * t + 1) * (2 * t + 1 + 2)) =
          2 * 1 * k * (2 * t + 1 + 1) + k * (4 * t ^ 2 + 4 * t - 1) := by ring
      by_contra hle
      push Not at hle
      have hkt1 : k * (4 * t ^ 2 + 4 * t - 1) + t ≤ 1 := by linarith
      have hk_zero : k = 0 := by
        by_contra hk_ne
        have hk1 : 1 ≤ k := by omega
        have : 7 ≤ k * (4 * t ^ 2 + 4 * t - 1) := by nlinarith
        linarith
      have ht_one : t = 1 := by
        subst hk_zero
        simp at hkt1
        omega
      subst hk_zero ht_one
      norm_num at hr_ne_neg_one
    · have hk1 : 1 ≤ k := hk_bound.2 rfl
      nlinarith
  exact ⟨δ, k, hδ, hk_bound, hα_eq, rfl, rfl, hr₀_gt⟩

end ParameterRecovery

section FormsAndNeighbours

variable {K : Type*} [Field K] [NumberField K]

/-- Under the hypotheses of Theorem 1, $\mathcal{M}(a_1) = \{\pm 1, \pm(n - \theta)\}$. -/
theorem mainTheorem_minimalVectors_formA1 {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2)) (hα_pos : 0 < α)
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1)) :
    minimalVectors (formA1 θ n r) =
      {x : 𝓞 K | x = 1 ∨ x = -1 ∨ x = (n : 𝓞 K) - θ ∨ x = -((n : 𝓞 K) - θ)} := by
  obtain ⟨_, _, _, _, _, _, _, hr⟩ :=
    recover_family_params hd_pos hd_eq hr_gt hr_le hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ
      hα_pos hpell hcong
  exact minimalVectors_formA1_of_gt hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr

/-- Under the hypotheses of Theorem 1, $\mathcal{M}(a_2) = \{\pm 1, \pm(n + \theta)\}$. -/
theorem mainTheorem_minimalVectors_formA2 {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2)) (hα_pos : 0 < α)
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1)) :
    minimalVectors (formA2 θ n r) =
      {x : 𝓞 K | x = 1 ∨ x = -1 ∨ x = (n : 𝓞 K) + θ ∨ x = -((n : 𝓞 K) + θ)} := by
  obtain ⟨_, _, _, _, _, _, _, hr⟩ :=
    recover_family_params hd_pos hd_eq hr_gt hr_le hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ
      hα_pos hpell hcong
  exact minimalVectors_formA2_of_gt hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr

/-- The forms $a_1$ and $a_3$ are unnormalized neighbouring perfect unary forms sharing
$\pm(n - \theta)$. -/
theorem formA1_formA3_isUnnormalizedNeighbour {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2)) (hα_pos : 0 < α)
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1)) :
    IsUnnormalizedNeighbour (formA1 θ n r) (formA3 θ α β) := by
  obtain ⟨δ, k, hδ, hk, hα, hn, hr, _⟩ :=
    recover_family_params hd_pos hd_eq hr_gt hr_le hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ
      hα_pos hpell hcong
  refine ⟨formA1_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_ne_one,
    formA3_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα hpell
      hn hr hd_eq hr_ne_neg_one,
    ⟨(n : 𝓞 K) - θ, ?_, ?_⟩⟩
  · rw [mem_minimalVectors_formA1_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le]
    exact Or.inr (Or.inr (Or.inl rfl))
  · rw [minimalVectors_formA3 hmin hgen hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα hn hr hd_eq
      hr_ne_neg_one]
    exact Or.inl rfl

/-- The conjugate fourth form $a_4 = \alpha - \beta \theta \in K$. -/
noncomputable def formA4 (θ : 𝓞 K) (α β : ℤ) : K :=
  algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (-β : ℚ) * (θ : K)

/-- Definitional formula for `formA4`. -/
lemma formA4_def (θ : 𝓞 K) (α β : ℤ) :
    formA4 θ α β = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (-β : ℚ) * (θ : K) :=
  rfl

/-- Quadratic conjugation sends `formA3 θ α β` to `formA4 θ α β`. -/
@[simp]
lemma quadraticConj_formA3 {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (α β : ℤ) :
    quadraticConj hmin hgen (formA3 θ α β) = formA4 θ α β := by
  simp only [formA3_def, formA4_def, map_add, map_mul, AlgEquiv.commutes, quadraticConj_gen,
    map_neg, mul_neg, neg_mul]

private lemma formA3_eq_formA4_mul_unit_sq {θ : 𝓞 K} {d α β : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (u : (𝓞 K)ˣ)
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hpell : α ^ 2 - d * β ^ 2 = 1) :
    formA3 θ α β = formA4 θ α β * ((u : 𝓞 K) : K) ^ 2 := by
  have hθ2 : (θ : K) ^ 2 = (d : K) := by rw [coe_gen_sq hmin]; simp
  have hθ3 : (θ : K) ^ 3 = (d : K) * (θ : K) := by
    calc (θ : K) ^ 3 = (θ : K) ^ 2 * (θ : K) := by ring
      _ = (d : K) * (θ : K) := by rw [hθ2]
  have hpellK : (α : K) ^ 2 - (d : K) * (β : K) ^ 2 = 1 := by exact_mod_cast hpell
  rw [formA4_def, formA3_def, hu]
  simp only [eq_ratCast, Rat.cast_intCast]
  push_cast
  linear_combination -((α : K) + (β : K) * (θ : K)) * hpellK +
    (α : K) * (β : K) ^ 2 * hθ2 + (β : K) ^ 3 * hθ3

/-- When $\alpha^2 - d\beta^2 = 1$, $a_3 = a_4 u^2$ for $u = \alpha + \beta\theta$, so $a_4$ and
$a_3$ are $GL_1(\mathcal{O}_K)$-equivalent. -/
theorem unitEquiv_formA4_formA3 {θ : 𝓞 K} {d α β : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (u : (𝓞 K)ˣ)
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hpell : α ^ 2 - d * β ^ 2 = 1) :
    UnitEquiv (formA4 θ α β) (formA3 θ α β) :=
  ⟨u, formA3_eq_formA4_mul_unit_sq hmin u hu hpell⟩

/-- Exact minimal vectors of $a_4 = \alpha - \beta\theta$:
$\mathcal{M}(a_4) = \{\pm(n + \theta), \pm(\alpha + \beta\theta)(n - \theta)\}$. -/
theorem minimalVectors_formA4 {θ : 𝓞 K} {d α β m δ k n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2))
    (hδ : δ = 1 ∨ δ = -1) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k))
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hn : n = k * β + δ * ((m + 1) / 2))
    (hr : r = -2 * δ * k * (m + 1) - 1) (hd_eq : d = n ^ 2 + r)
    (hr_ne_neg_one : r ≠ -1) :
    minimalVectors (formA4 θ α β) =
      {x : 𝓞 K | x = (n : 𝓞 K) + θ ∨ x = -((n : 𝓞 K) + θ) ∨
        x = ((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ) ∨
        x = -(((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ))} := by
  set σ := ringOfIntegersQuadraticConj hmin hgen
  have hσθ : σ θ = -θ := ringOfIntegersQuadraticConj_gen hmin hgen
  rw [← quadraticConj_formA3 hmin hgen, minimalVectors_quadraticConj]
  ext x
  simp only [Set.mem_image, minimalVectors_formA3 hmin hgen hd_sf hd_mod hm_odd hm_ge hβ hδ hk
    hα hn hr hd_eq hr_ne_neg_one, Set.mem_ofPred_eq]
  have h1 : σ ((n : 𝓞 K) - θ) = (n : 𝓞 K) + θ := by
    rw [map_sub, map_intCast, hσθ, sub_neg_eq_add]
  have h2 : σ (-((n : 𝓞 K) - θ)) = -((n : 𝓞 K) + θ) := by rw [map_neg, h1]
  have h3 : σ (((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)) =
      ((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ) := by
    simp only [map_mul, map_sub, map_add, map_intCast, hσθ]
    ring
  have h4 : σ (-(((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ))) =
      -(((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ)) := by rw [map_neg, h3]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(n : 𝓞 K) - θ, Or.inl rfl, h1⟩
    · exact ⟨-((n : 𝓞 K) - θ), Or.inr (Or.inl rfl), h2⟩
    · exact ⟨((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ), Or.inr (Or.inr (Or.inl rfl)), h3⟩
    · exact ⟨-(((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)),
        Or.inr (Or.inr (Or.inr rfl)), h4⟩

end FormsAndNeighbours

section PairwiseInequivalence

variable {K : Type*} [Field K] [NumberField K]

private lemma not_isUnit_int_add_mul_gen {θ : 𝓞 K} {d n r s : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_eq : d = n ^ 2 + r) (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    (hs : s = 1 ∨ s = -1) :
    ¬ IsUnit ((n : 𝓞 K) + (s : 𝓞 K) * θ) := by
  intro hu
  have hnorm_pm : Algebra.norm ℤ ((n : 𝓞 K) + (s : 𝓞 K) * θ) = 1 ∨
      Algebra.norm ℤ ((n : 𝓞 K) + (s : 𝓞 K) * θ) = -1 :=
    Int.isUnit_iff.mp (hu.map (Algebra.norm ℤ))
  rw [TauCeti.NumberField.norm_int_add_mul_gen hmin hgen s n] at hnorm_pm
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hcalc : n ^ 2 - d * s ^ 2 = -r := by rw [hs2, hd_eq]; ring
  rw [hcalc] at hnorm_pm
  omega

private lemma formA1_not_perfectFormEquiv_formA2_of_gt {θ : 𝓞 K} {d n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1) (hr : -(n - 1) < r) :
    ¬ PerfectFormEquiv (formA1 θ n r) (formA2 θ n r) := by
  rintro ⟨q, u, hq, heq⟩
  have h1_mem : (1 : 𝓞 K) ∈ minimalVectors (formA2 θ n r) :=
    (mem_minimalVectors_formA2_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le 1).mpr
      (Or.inl rfl)
  rw [heq, minimalVectors_unit_mul, Set.mem_ofPred_eq, minimalVectors_ratCast_mul hq, mul_one,
    minimalVectors_formA1_of_gt hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr,
    Set.mem_ofPred_eq] at h1_mem
  have hu_pm : (u : 𝓞 K) = 1 ∨ (u : 𝓞 K) = -1 := by
    rcases h1_mem with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      have hnsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
      exact not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inr rfl)
        (hnsub ▸ h ▸ u.isUnit)
    · exfalso
      have hnsub : -((n : 𝓞 K) - θ) = -((n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ) := by push_cast; ring
      have hunit_neg : IsUnit ((n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ) := by
        rw [← neg_neg ((n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ)]
        exact IsUnit.neg (hnsub ▸ h ▸ u.isUnit)
      exact not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one
        (Or.inr rfl) hunit_neg
  have hu_sq : ((u : 𝓞 K) : K) ^ 2 = 1 := by
    rcases hu_pm with h | h <;> simp [h]
  rw [hu_sq, mul_one] at heq
  have htr : Algebra.trace ℚ K (formA2 θ n r) = Algebra.trace ℚ K (formA1 θ n r) := by
    rw [formA1_def, formA2_def, trace_add_mul_gen hmin hgen, trace_add_mul_gen hmin hgen]
  have htr_eq : Algebra.trace ℚ K (formA2 θ n r) = q * Algebra.trace ℚ K (formA1 θ n r) := by
    rw [heq, ← Algebra.smul_def, map_smul, smul_eq_mul]
  have htr1 : Algebra.trace ℚ K (formA1 θ n r) = 1 := by
    rw [formA1_def, trace_add_mul_gen hmin hgen]
    ring
  rw [htr, htr1, mul_one] at htr_eq
  have hq1 : q = 1 := htr_eq.symm
  subst hq1
  rw [map_one, one_mul] at heq
  exact formA1_ne_formA2 hmin hd_pos hd_eq hr_gt hr_le heq.symm

/-- $a_1$ and $a_2$ are not `PerfectFormEquiv`. -/
theorem formA1_not_perfectFormEquiv_formA2 {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2)) (hα_pos : 0 < α)
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1)) :
    ¬ PerfectFormEquiv (formA1 θ n r) (formA2 θ n r) := by
  obtain ⟨_, _, _, _, _, _, _, hr⟩ :=
    recover_family_params hd_pos hd_eq hr_gt hr_le hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ
      hα_pos hpell hcong
  exact formA1_not_perfectFormEquiv_formA2_of_gt hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le
    hr_ne_one hr_ne_neg_one hr

/-- $a_1$ and $a_3$ are not `PerfectFormEquiv`. -/
theorem formA1_not_perfectFormEquiv_formA3 {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2)) (hα_pos : 0 < α)
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1)) :
    ¬ PerfectFormEquiv (formA1 θ n r) (formA3 θ α β) := by
  obtain ⟨δ, k, hδ, hk, hα, hn, hr, _⟩ :=
    recover_family_params hd_pos hd_eq hr_gt hr_le hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ
      hα_pos hpell hcong
  rintro ⟨q, u, hq, heq⟩
  have h1_mem : (1 : 𝓞 K) ∈ minimalVectors (formA1 θ n r) :=
    (mem_minimalVectors_formA1_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le 1).mpr
      (Or.inl rfl)
  have huinv_mem : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ minimalVectors (formA3 θ α β) := by
    rw [heq, minimalVectors_unit_mul, Set.mem_ofPred_eq, minimalVectors_ratCast_mul hq,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact h1_mem
  rw [minimalVectors_formA3 hmin hgen hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα hn hr hd_eq
    hr_ne_neg_one, Set.mem_ofPred_eq] at huinv_mem
  have hu_unit : IsUnit ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := u⁻¹.isUnit
  have hnsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
  have hnadd : (n : 𝓞 K) + θ = (n : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
  have hnot_nsub : ¬ IsUnit ((n : 𝓞 K) - θ) :=
    hnsub ▸ not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inr rfl)
  have hnot_nadd : ¬ IsUnit ((n : 𝓞 K) + θ) :=
    hnadd ▸ not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inl rfl)
  rcases huinv_mem with h | h | h | h
  · exact hnot_nsub (h ▸ hu_unit)
  · have h1 : IsUnit ((n : 𝓞 K) - θ) := by
      rw [← neg_neg ((n : 𝓞 K) - θ)]
      exact IsUnit.neg (h ▸ hu_unit)
    exact hnot_nsub h1
  · rw [h] at hu_unit
    exact hnot_nadd (isUnit_of_mul_isUnit_right hu_unit)
  · have h1 : IsUnit (((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)) := by
      rw [← neg_neg (((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ))]
      exact IsUnit.neg (h ▸ hu_unit)
    exact hnot_nadd (isUnit_of_mul_isUnit_right h1)

/-- $a_2$ and $a_3$ are not `PerfectFormEquiv`. -/
theorem formA2_not_perfectFormEquiv_formA3 {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2)) (hα_pos : 0 < α)
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1)) :
    ¬ PerfectFormEquiv (formA2 θ n r) (formA3 θ α β) := by
  obtain ⟨δ, k, hδ, hk, hα, hn, hr, _⟩ :=
    recover_family_params hd_pos hd_eq hr_gt hr_le hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ
      hα_pos hpell hcong
  rintro ⟨q, u, hq, heq⟩
  have h1_mem : (1 : 𝓞 K) ∈ minimalVectors (formA2 θ n r) :=
    (mem_minimalVectors_formA2_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le 1).mpr
      (Or.inl rfl)
  have huinv_mem : ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) ∈ minimalVectors (formA3 θ α β) := by
    rw [heq, minimalVectors_unit_mul, Set.mem_ofPred_eq, minimalVectors_ratCast_mul hq,
      ← Units.val_mul, mul_inv_cancel, Units.val_one]
    exact h1_mem
  rw [minimalVectors_formA3 hmin hgen hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα hn hr hd_eq
    hr_ne_neg_one, Set.mem_ofPred_eq] at huinv_mem
  have hu_unit : IsUnit ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K) := u⁻¹.isUnit
  have hnsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
  have hnadd : (n : 𝓞 K) + θ = (n : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
  have hnot_nsub : ¬ IsUnit ((n : 𝓞 K) - θ) :=
    hnsub ▸ not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inr rfl)
  have hnot_nadd : ¬ IsUnit ((n : 𝓞 K) + θ) :=
    hnadd ▸ not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inl rfl)
  rcases huinv_mem with h | h | h | h
  · exact hnot_nsub (h ▸ hu_unit)
  · have h1 : IsUnit ((n : 𝓞 K) - θ) := by
      rw [← neg_neg ((n : 𝓞 K) - θ)]
      exact IsUnit.neg (h ▸ hu_unit)
    exact hnot_nsub h1
  · rw [h] at hu_unit
    exact hnot_nadd (isUnit_of_mul_isUnit_right hu_unit)
  · have h1 : IsUnit (((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)) := by
      rw [← neg_neg (((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ))]
      exact IsUnit.neg (h ▸ hu_unit)
    exact hnot_nadd (isUnit_of_mul_isUnit_right h1)

end PairwiseInequivalence

section ClassificationAndMainTheorem

variable {K : Type*} [Field K] [NumberField K]

private lemma tCoeff_lt_half_div_radicand {d n r α β m δ k : ℤ}
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2))
    (hδ : δ = 1 ∨ δ = -1) (hk : (δ = 1 → 0 ≤ k) ∧ (δ = -1 → 1 ≤ k))
    (hα : α = k * β ^ 2 + δ * ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    (hn : n = k * β + δ * ((m + 1) / 2)) (hr : r = -2 * δ * k * (m + 1) - 1) :
    tCoeff n r < (β : ℚ) / (2 * (α : ℚ)) := by
  obtain ⟨t, ht⟩ := hm_odd
  have hm1 : (m - 1) / 2 = t := by omega
  have hm2 : (m + 1) / 2 = t + 1 := by omega
  have ht1 : 1 ≤ t := by omega
  have hn_pos : 0 < n := pos_of_sq_add_rem hd_pos hd_eq hr_gt hr_le
  have hα_pos : 0 < α := by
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
  have hnum : (2 * n ^ 2 + r - 1) * α < 2 * n * (n ^ 2 + r) * β := by
    rw [hα, hn, hr, hm1, hm2, hβ, ht]
    rcases hδ with rfl | rfl
    · have hk0 : 0 ≤ k := hk.1 rfl
      nlinarith [sq_nonneg t, sq_nonneg k, mul_nonneg hk0 (sq_nonneg t),
        mul_nonneg (sq_nonneg k) (sq_nonneg t)]
    · have hk1 : 1 ≤ k := hk.2 rfl
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      have hk' : 0 ≤ k' := by omega
      have ht' : 0 ≤ t' := by omega
      nlinarith [sq_nonneg k', sq_nonneg t', mul_nonneg hk' ht',
        mul_nonneg hk' (sq_nonneg t'), mul_nonneg (sq_nonneg k') ht',
        mul_nonneg (sq_nonneg k') (sq_nonneg t')]
  have hden1 : (0 : ℚ) < 4 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ)) := by
    exact_mod_cast (show 0 < 4 * n * (n ^ 2 + r) by nlinarith)
  have hden2 : (0 : ℚ) < 2 * (α : ℚ) := by exact_mod_cast (show 0 < 2 * α by omega)
  rw [tCoeff_def, div_lt_div_iff₀ hden1 hden2]
  push_cast
  have hnumQ : ((2 * n ^ 2 + r - 1) * α : ℚ) < (2 * n * (n ^ 2 + r) * β : ℚ) := by
    exact_mod_cast hnum
  linarith

/-- Exhaustion theorem: under the hypotheses of Theorem 1, every perfect unary form over $K$ is
homothetically and/or $GL_1(\mathcal{O}_K)$-equivalent to $a_1, a_2,$ or $a_3$. -/
theorem exists_perfectFormEquiv_three_forms {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    {u : (𝓞 K)ˣ}
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hfu : IsFundamentalUnit u)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2))
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1))
    {a : K} (ha : IsPerfectUnaryForm a) :
    PerfectFormEquiv a (formA1 θ n r) ∨
      PerfectFormEquiv a (formA2 θ n r) ∨
      PerfectFormEquiv a (formA3 θ α β) := by
  have hβ_pos : 0 < β := by rw [hβ]; nlinarith
  have hα_pos : 0 < α := pos_of_isFundamentalUnit_of_pos_im hmin hgen hd_pos hu hβ_pos hfu
  have hpell : α ^ 2 - d * β ^ 2 = 1 :=
    norm_unit_eq_one_of_beta_eq hmin hgen u hu hm_odd (by omega) hβ
  obtain ⟨δ, k, hδ, hk, hα, hn, hr, _⟩ :=
    recover_family_params hd_pos hd_eq hr_gt hr_le hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ
      hα_pos hpell hcong
  let t₁ : ℚ := tCoeff n r
  let t₂ : ℚ := -t₁
  let t₃ : ℚ := (β : ℚ) / (2 * (α : ℚ))
  let t₄ : ℚ := -t₃
  have ht₁_pos : 0 < t₁ := tCoeff_pos hd_pos hd_eq hr_gt hr_le
  have ht₁_lt_t₃ : t₁ < t₃ :=
    tCoeff_lt_half_div_radicand hd_pos hd_eq hr_gt hr_le hm_odd hm_ge hβ hδ hk hα hn hr
  have ht₄_lt_t₂ : t₄ < t₂ := by dsimp [t₄, t₂]; linarith
  have ht₂_lt_t₁ : t₂ < t₁ := by dsimp [t₂]; linarith
  have hq1 : quadFormAt θ t₁ = formA1 θ n r := rfl
  have hq2 : quadFormAt θ t₂ = formA2 θ n r := rfl
  have hhom3 : HomotheticEquiv (formA3 θ α β) (quadFormAt θ t₃) := by
    refine ⟨(2 * (α : ℚ))⁻¹, inv_pos.mpr (by exact_mod_cast (show 0 < 2 * α by omega)), ?_⟩
    have hα_ne : (α : ℚ) ≠ 0 := by exact_mod_cast hα_pos.ne'
    simp only [quadFormAt_def, formA3_def, t₃, mul_add]
    congr 1
    · rw [← map_mul]; congr 1; field_simp
    · rw [← mul_assoc, ← map_mul]; congr 2; field_simp
  have hhom4 : HomotheticEquiv (formA4 θ α β) (quadFormAt θ t₄) := by
    refine ⟨(2 * (α : ℚ))⁻¹, inv_pos.mpr (by exact_mod_cast (show 0 < 2 * α by omega)), ?_⟩
    have hα_ne : (α : ℚ) ≠ 0 := by exact_mod_cast hα_pos.ne'
    simp only [quadFormAt_def, formA4_def, t₄, t₃, mul_add]
    congr 1
    · rw [← map_mul]; congr 1; field_simp
    · rw [← mul_assoc, ← map_mul]; congr 2; field_simp
  have htp3 : NumberField.IsTotallyPositive (quadFormAt θ t₃) :=
    hhom3.perfectFormEquiv.isTotallyPositive (formA3_isTotallyPositive hmin hα_pos hβ_pos hpell)
  have htp4 : NumberField.IsTotallyPositive (quadFormAt θ t₄) :=
    hhom4.perfectFormEquiv.isTotallyPositive
      (quadraticConj_formA3 hmin hgen α β ▸
        (formA3_isTotallyPositive hmin hα_pos hβ_pos hpell).map
          (quadraticConj hmin hgen).toRingHom)
  have hb3 : 4 * (d : ℚ) * t₃ ^ 2 < 1 :=
    (quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₃).mp htp3
  have hb4 : 4 * (d : ℚ) * t₄ ^ 2 < 1 :=
    (quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₄).mp htp4
  have hglue : HomotheticEquiv (quadFormAt θ t₃) (quadFormAt θ t₄ * ((u : 𝓞 K) : K) ^ 2) := by
    obtain ⟨q3, hq3, h3eq⟩ := hhom3
    obtain ⟨q4, hq4, h4eq⟩ := hhom4
    have hq_eq : q3 = q4 := by
      have hα_ne : (α : ℚ) ≠ 0 := by exact_mod_cast hα_pos.ne'
      have : q3 = (2 * (α : ℚ))⁻¹ := by
        have htr3 := congrArg (Algebra.trace ℚ K) h3eq
        rw [← Algebra.smul_def, map_smul, smul_eq_mul, quadFormAt_def,
          trace_add_mul_gen hmin hgen, formA3_def, trace_add_mul_gen hmin hgen] at htr3
        field_simp at htr3
        exact eq_inv_of_mul_eq_one_left (by linear_combination -htr3)
      have h4' : q4 = (2 * (α : ℚ))⁻¹ := by
        have htr4 := congrArg (Algebra.trace ℚ K) h4eq
        rw [← Algebra.smul_def, map_smul, smul_eq_mul, quadFormAt_def,
          trace_add_mul_gen hmin hgen, formA4_def, trace_add_mul_gen hmin hgen] at htr4
        field_simp at htr4
        exact eq_inv_of_mul_eq_one_left (by linear_combination -htr4)
      exact this.trans h4'.symm
    have ha3_eq : formA3 θ α β = formA4 θ α β * ((u : 𝓞 K) : K) ^ 2 :=
      formA3_eq_formA4_mul_unit_sq hmin u hu hpell
    refine ⟨1, zero_lt_one, ?_⟩
    rw [map_one, one_mul, h3eq, h4eq, hq_eq, ha3_eq]
    ring
  obtain ⟨t, htIcc, ha_eqv⟩ :=
    exists_mem_Icc_perfectFormEquiv_quadFormAt hmin hgen hd_pos hu hα_pos hβ_pos hpell hb4 hb3
      (by linarith) hglue ha.1
  have hqt_perf : IsPerfectUnaryForm (quadFormAt θ t) := ha_eqv.isPerfectUnaryForm ha
  have hM1 := mainTheorem_minimalVectors_formA1 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le
    hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ hα_pos hpell hcong
  have hM2 := mainTheorem_minimalVectors_formA2 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le
    hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ hα_pos hpell hcong
  have hM3 := minimalVectors_formA3 hmin hgen hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα hn hr hd_eq
    hr_ne_neg_one
  have hM4 := minimalVectors_formA4 hmin hgen hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα hn hr hd_eq
    hr_ne_neg_one
  have hMq3 : minimalVectors (quadFormAt θ t₃) = minimalVectors (formA3 θ α β) := by
    obtain ⟨q, hq, h3eq⟩ := hhom3
    rw [h3eq, minimalVectors_ratCast_mul hq]
  have hMq4 : minimalVectors (quadFormAt θ t₄) = minimalVectors (formA4 θ α β) := by
    obtain ⟨q, hq, h4eq⟩ := hhom4
    rw [h4eq, minimalVectors_ratCast_mul hq]
  have hnot_Ioo42 : t ∉ Set.Ioo t₄ t₂ := by
    intro ht
    have hv : (n : 𝓞 K) + θ ≠ 0 := by
      have : (n : 𝓞 K) + θ = (n : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
      rw [this]
      intro h0
      have := (int_coords_eq_zero_iff hmin n 1).mp h0
      omega
    have hM := minimalVectors_quadFormAt_eq_inter_of_mem_Ioo hmin hgen hd_pos.le ht₄_lt_t₂ hb4
      ((quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₂).mp
        (hq2 ▸ formA2_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le))
      hv (by rw [hMq4, hM4]; exact Or.inl rfl)
      (by rw [hq2, hM2]; exact Or.inr (Or.inr (Or.inl rfl))) ht
    refine not_isPerfectUnaryForm_of_minimalVectors_subset_pair hmin hgen hd_pos.le hqt_perf.1 hv
      ?_ hqt_perf
    intro x hx
    rw [hM, hMq4, hM4, hq2, hM2] at hx
    rcases hx with ⟨hx4, hx2⟩
    simp only [Set.mem_ofPred_eq] at hx4 hx2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx2 with rfl | rfl | rfl | rfl
    · exfalso
      rcases hx4 with h | h | h | h
      · have := (int_coords_eq_zero_iff hmin (n - 1) 1).mp (by
          have : (n : 𝓞 K) + θ - 1 = ((n - 1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, h, sub_self])
        omega
      · have := (int_coords_eq_zero_iff hmin (-n - 1) (-1)).mp (by
          have : -((n : 𝓞 K) + θ) - 1 = ((-n - 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, h, sub_self])
        omega
      · have hu_unit : IsUnit ((n : 𝓞 K) - θ) := by
          have h1 : (1 : 𝓞 K) = ((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ) := h
          exact isUnit_of_mul_isUnit_right (h1 ▸ isUnit_one)
        have hnsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
        exact not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inr rfl)
          (hnsub ▸ hu_unit)
      · have hu_unit : IsUnit ((n : 𝓞 K) - θ) := by
          have h1 : IsUnit (((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ)) := by
            have h2 : IsUnit (-(((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ))) := h ▸ isUnit_one
            simpa using h2
          exact isUnit_of_mul_isUnit_right h1
        have hnsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
        exact not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inr rfl)
          (hnsub ▸ hu_unit)
    · exfalso
      rcases hx4 with h | h | h | h
      · have := (int_coords_eq_zero_iff hmin (n + 1) 1).mp (by
          have : (n : 𝓞 K) + θ + 1 = ((n + 1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, ← h, neg_add_cancel])
        omega
      · have := (int_coords_eq_zero_iff hmin (-n + 1) (-1)).mp (by
          have : -((n : 𝓞 K) + θ) + 1 = ((-n + 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, ← h, neg_add_cancel])
        omega
      · have hu_unit : IsUnit ((n : 𝓞 K) - θ) := by
          have h1 : IsUnit (((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ)) :=
            h ▸ isUnit_one.neg
          exact isUnit_of_mul_isUnit_right h1
        have hnsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
        exact not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inr rfl)
          (hnsub ▸ hu_unit)
      · have hu_unit : IsUnit ((n : 𝓞 K) - θ) := by
          have h1 : IsUnit (((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ)) := by
            have h2 : IsUnit (-(((α : 𝓞 K) + (β : 𝓞 K) * θ) * ((n : 𝓞 K) - θ))) :=
              h ▸ isUnit_one.neg
            simpa using h2
          exact isUnit_of_mul_isUnit_right h1
        have hnsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
        exact not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inr rfl)
          (hnsub ▸ hu_unit)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hnot_Ioo21 : t ∉ Set.Ioo t₂ t₁ := by
    intro ht
    have hM := minimalVectors_quadFormAt_eq_inter_of_mem_Ioo hmin hgen hd_pos.le ht₂_lt_t₁
      ((quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₂).mp
        (hq2 ▸ formA2_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le))
      ((quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₁).mp
        (hq1 ▸ formA1_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le))
      (one_ne_zero (α := 𝓞 K))
      (by rw [hq2, hM2]; exact Or.inl rfl) (by rw [hq1, hM1]; exact Or.inl rfl) ht
    refine not_isPerfectUnaryForm_of_minimalVectors_subset_pair hmin hgen hd_pos.le hqt_perf.1
      (one_ne_zero (α := 𝓞 K)) ?_ hqt_perf
    intro x hx
    rw [hM, hq2, hM2, hq1, hM1] at hx
    rcases hx with ⟨hx2, hx1⟩
    simp only [Set.mem_ofPred_eq] at hx2 hx1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso
      rcases hx2 with h | h | h | h
      · have := (int_coords_eq_zero_iff hmin (n - 1) (-1)).mp (by
          have : (n : 𝓞 K) - θ - 1 = ((n - 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, h, sub_self])
        omega
      · have := (int_coords_eq_zero_iff hmin (n + 1) (-1)).mp (by
          have : (n : 𝓞 K) - θ + 1 = ((n + 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, h, neg_add_cancel])
        omega
      · have := (int_coords_eq_zero_iff hmin 0 (-2)).mp (by
          have : ((n : 𝓞 K) - θ) - ((n : 𝓞 K) + θ) =
              ((0 : ℤ) : 𝓞 K) + ((-2 : ℤ) : 𝓞 K) * θ := by push_cast; ring
          rw [← this, h, sub_self])
        omega
      · have hn_pos := pos_of_sq_add_rem hd_pos hd_eq hr_gt hr_le
        have := (int_coords_eq_zero_iff hmin (2 * n) 0).mp (by
          have : ((n : 𝓞 K) - θ) + ((n : 𝓞 K) + θ) =
              ((2 * n : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ := by push_cast; ring
          rw [← this, h, neg_add_cancel])
        omega
    · exfalso
      rcases hx2 with h | h | h | h
      · have := (int_coords_eq_zero_iff hmin (-n - 1) 1).mp (by
          have : -((n : 𝓞 K) - θ) - 1 = ((-n - 1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, h, sub_self])
        omega
      · have := (int_coords_eq_zero_iff hmin (-n + 1) 1).mp (by
          have : -((n : 𝓞 K) - θ) + 1 = ((-n + 1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, h, neg_add_cancel])
        omega
      · have hn_pos := pos_of_sq_add_rem hd_pos hd_eq hr_gt hr_le
        have := (int_coords_eq_zero_iff hmin (-2 * n) 0).mp (by
          have : -((n : 𝓞 K) - θ) - ((n : 𝓞 K) + θ) =
              ((-2 * n : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ := by push_cast; ring
          rw [← this, h, sub_self])
        omega
      · have := (int_coords_eq_zero_iff hmin 0 2).mp (by
          have : -((n : 𝓞 K) - θ) + ((n : 𝓞 K) + θ) =
              ((0 : ℤ) : 𝓞 K) + ((2 : ℤ) : 𝓞 K) * θ := by push_cast; ring
          rw [← this, h, neg_add_cancel])
        omega
  have hnot_Ioo13 : t ∉ Set.Ioo t₁ t₃ := by
    intro ht
    have hv : (n : 𝓞 K) - θ ≠ 0 := by
      have : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
      rw [this]
      intro h0
      have := (int_coords_eq_zero_iff hmin n (-1)).mp h0
      omega
    have hM := minimalVectors_quadFormAt_eq_inter_of_mem_Ioo hmin hgen hd_pos.le ht₁_lt_t₃
      ((quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₁).mp
        (hq1 ▸ formA1_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le))
      hb3 hv (by rw [hq1, hM1]; exact Or.inr (Or.inr (Or.inl rfl)))
      (by rw [hMq3, hM3]; exact Or.inl rfl) ht
    refine not_isPerfectUnaryForm_of_minimalVectors_subset_pair hmin hgen hd_pos.le hqt_perf.1 hv
      ?_ hqt_perf
    intro x hx
    rw [hM, hq1, hM1, hMq3, hM3] at hx
    rcases hx with ⟨hx1, hx3⟩
    simp only [Set.mem_ofPred_eq] at hx1 hx3
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx1 with rfl | rfl | rfl | rfl
    · exfalso
      have hnadd : (n : 𝓞 K) + θ = (n : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
      have hnot_nadd : ¬ IsUnit ((n : 𝓞 K) + θ) :=
        hnadd ▸ not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inl rfl)
      rcases hx3 with h | h | h | h
      · have := (int_coords_eq_zero_iff hmin (n - 1) (-1)).mp (by
          have : (n : 𝓞 K) - θ - 1 = ((n - 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, h, sub_self])
        omega
      · have := (int_coords_eq_zero_iff hmin (-n - 1) 1).mp (by
          have : -((n : 𝓞 K) - θ) - 1 = ((-n - 1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, h, sub_self])
        omega
      · exact hnot_nadd (isUnit_of_mul_isUnit_right (h ▸ isUnit_one))
      · have h1 : IsUnit (((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)) := by
          have h2 : IsUnit (-(((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ))) := h ▸ isUnit_one
          simpa using h2
        exact hnot_nadd (isUnit_of_mul_isUnit_right h1)
    · exfalso
      have hnadd : (n : 𝓞 K) + θ = (n : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
      have hnot_nadd : ¬ IsUnit ((n : 𝓞 K) + θ) :=
        hnadd ▸ not_isUnit_int_add_mul_gen hmin hgen hd_eq hr_ne_one hr_ne_neg_one (Or.inl rfl)
      rcases hx3 with h | h | h | h
      · have := (int_coords_eq_zero_iff hmin (n + 1) (-1)).mp (by
          have : (n : 𝓞 K) - θ + 1 = ((n + 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, ← h, neg_add_cancel])
        omega
      · have := (int_coords_eq_zero_iff hmin (-n + 1) 1).mp (by
          have : -((n : 𝓞 K) - θ) + 1 = ((-n + 1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
            push_cast; ring
          rw [← this, ← h, neg_add_cancel])
        omega
      · exact hnot_nadd (isUnit_of_mul_isUnit_right (h ▸ isUnit_one.neg))
      · have h1 : IsUnit (((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ)) := by
          have h2 : IsUnit (-(((α : 𝓞 K) - (β : 𝓞 K) * θ) * ((n : 𝓞 K) + θ))) :=
            h ▸ isUnit_one.neg
          simpa using h2
        exact hnot_nadd (isUnit_of_mul_isUnit_right h1)
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases htIcc with ⟨ht4_le, ht_le3⟩
  have hcases : t = t₄ ∨ t = t₂ ∨ t = t₁ ∨ t = t₃ := by
    by_cases h4 : t = t₄
    · exact Or.inl h4
    · have ht4_lt : t₄ < t := lt_of_le_of_ne ht4_le (Ne.symm h4)
      by_cases h2 : t = t₂
      · exact Or.inr (Or.inl h2)
      · have ht2_lt : t₂ < t := by
          by_contra hlt
          push Not at hlt
          exact hnot_Ioo42 ⟨ht4_lt, lt_of_le_of_ne hlt h2⟩
        by_cases h1 : t = t₁
        · exact Or.inr (Or.inr (Or.inl h1))
        · have ht1_lt : t₁ < t := by
            by_contra hlt
            push Not at hlt
            exact hnot_Ioo21 ⟨ht2_lt, lt_of_le_of_ne hlt h1⟩
          by_cases h3 : t = t₃
          · exact Or.inr (Or.inr (Or.inr h3))
          · exact False.elim (hnot_Ioo13 ⟨ht1_lt, lt_of_le_of_ne ht_le3 h3⟩)
  rcases hcases with rfl | rfl | rfl | rfl
  · right; right
    have heqv43 : PerfectFormEquiv (formA4 θ α β) (formA3 θ α β) :=
      (unitEquiv_formA4_formA3 hmin u hu hpell).perfectFormEquiv
    exact perfectFormEquiv_equivalence.trans ha_eqv
      (perfectFormEquiv_equivalence.trans (perfectFormEquiv_equivalence.symm hhom4.perfectFormEquiv)
        heqv43)
  · right; left
    simpa [hq2] using ha_eqv
  · left
    simpa [hq1] using ha_eqv
  · right; right
    exact perfectFormEquiv_equivalence.trans ha_eqv
      (perfectFormEquiv_equivalence.symm hhom3.perfectFormEquiv)

/-- **Main Theorem (`maintheorem`, second bullet)**: for $K = \mathbb{Q}(\sqrt{d})$ with $d > 0$
squarefree, $d \equiv 2, 3 \pmod 4$, $d = n^2 + r$ ($-n < r \le n$, $r \neq \pm 1$), and
fundamental unit $u = \alpha + \beta\theta \in \mathcal{O}_K^\times$ satisfying
$\beta = m(m + 2)$ ($m \ge 3$ odd) and
$\alpha \equiv \pm (\frac{m-1}{2}(m+2)^2 + 1) \pmod{\beta^2}$, we have $n_K = 3$ and every
perfect unary form over $K$ is homothetically and/or $GL_1(\mathcal{O}_K)$-equivalent to
$a_1 x^2, a_2 x^2,$ or $a_3 x^2$.

Note: `hfu : IsFundamentalUnit u` restores the "fundamental unit" qualifier from Section 2
(`main.tex` line 134) into the statement of Theorem 1 (`main.tex` line 86). -/
theorem theorem_1_second_part {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    {u : (𝓞 K)ˣ}
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hfu : IsFundamentalUnit u)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2))
    (hcong : β ^ 2 ∣ α - ((m - 1) / 2 * (m + 2) ^ 2 + 1) ∨
      β ^ 2 ∣ α + ((m - 1) / 2 * (m + 2) ^ 2 + 1)) :
    perfectFormClassCount K = 3 ∧
      ∀ a : K, IsPerfectUnaryForm a →
        PerfectFormEquiv a (formA1 θ n r) ∨
          PerfectFormEquiv a (formA2 θ n r) ∨
          PerfectFormEquiv a (formA3 θ α β) := by
  have hβ_pos : 0 < β := by rw [hβ]; nlinarith
  have hα_pos : 0 < α := pos_of_isFundamentalUnit_of_pos_im hmin hgen hd_pos hu hβ_pos hfu
  have hpell : α ^ 2 - d * β ^ 2 = 1 :=
    norm_unit_eq_one_of_beta_eq hmin hgen u hu hm_odd (by omega) hβ
  obtain ⟨δ, k, hδ, hk, hα, hn, hr, _⟩ :=
    recover_family_params hd_pos hd_eq hr_gt hr_le hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ
      hα_pos hpell hcong
  have hperf1 := formA1_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_ne_one
  have hperf2 := formA2_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_ne_one
  have hperf3 := formA3_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hm_odd hm_ge hβ hδ hk hα
    hpell hn hr hd_eq hr_ne_neg_one
  have hneq12 := formA1_not_perfectFormEquiv_formA2 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le
    hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ hα_pos hpell hcong
  have hneq13 := formA1_not_perfectFormEquiv_formA3 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le
    hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ hα_pos hpell hcong
  have hneq23 := formA2_not_perfectFormEquiv_formA3 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le
    hr_ne_one hr_ne_neg_one hm_odd hm_ge hβ hα_pos hpell hcong
  have hcover : ∀ a : K, IsPerfectUnaryForm a →
      PerfectFormEquiv a (formA1 θ n r) ∨
        PerfectFormEquiv a (formA2 θ n r) ∨
        PerfectFormEquiv a (formA3 θ α β) := fun a ha =>
    exists_perfectFormEquiv_three_forms hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_ne_one
      hr_ne_neg_one hu hfu hm_odd hm_ge hβ hcong ha
  let fs : Fin 3 → K := ![formA1 θ n r, formA2 θ n r, formA3 θ α β]
  have hcount : perfectFormClassCount K = 3 := by
    refine perfectFormClassCount_eq_of_equiv_fin fs ?_ ?_ ?_
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at hij ⊢
      · exact hneq12
      · exact hneq13
      · exact fun h => hneq12 (perfectFormEquiv_equivalence.symm h)
      · exact hneq23
      · exact fun h => hneq13 (perfectFormEquiv_equivalence.symm h)
      · exact fun h => hneq23 (perfectFormEquiv_equivalence.symm h)
    · intro a ha
      rcases hcover a ha with h1 | h2 | h3
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
      · exact ⟨2, h3⟩
  exact ⟨hcount, hcover⟩

private lemma recover_bullet1_params {d n r α β m : ℤ}
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2)) (hα_pos : 0 < α)
    (hpell : α ^ 2 - d * β ^ 2 = 1)
    (hcong : β ^ 2 ∣ α - 1 ∨ β ^ 2 ∣ α + 1) :
    ∃ (δ k : ℤ), (δ = 1 ∨ δ = -1) ∧ 1 ≤ k ∧ 15 ≤ β ∧
      α = k * β ^ 2 + δ ∧
      n = k * β ∧
      r = 2 * δ * k ∧
      -(n - 1) < r := by
  obtain ⟨t, ht⟩ := hm_odd
  have hβ_ge : 15 ≤ β := by rw [hβ, ht]; nlinarith
  have hβ_pos : 0 < β := by omega
  have hex : ∃ (δ k : ℤ), (δ = 1 ∨ δ = -1) ∧ α = k * β ^ 2 + δ := by
    rcases hcong with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨1, k, Or.inl rfl, by linarith⟩
    · exact ⟨-1, k, Or.inr rfl, by linarith⟩
  obtain ⟨δ, k, hδ, hα_eq⟩ := hex
  have hk_ge : 1 ≤ k := by
    by_contra hlt
    have hk_le : k ≤ 0 := by omega
    rcases eq_or_lt_of_le hk_le with rfl | hk_neg
    · simp only [zero_mul, zero_add] at hα_eq
      have hα2 : α ^ 2 = 1 := by rcases hδ with rfl | rfl <;> rw [hα_eq] <;> norm_num
      have hdβ : d * β ^ 2 = 0 := by linarith
      exact (mul_ne_zero hd_pos.ne' (pow_ne_zero 2 hβ_pos.ne')) hdβ
    · have hk_m1 : k ≤ -1 := by omega
      have hβ2 : 225 ≤ β ^ 2 := by nlinarith
      have hprod : k * β ^ 2 ≤ -225 := by nlinarith
      rcases hδ with rfl | rfl <;> omega
  let n₀ : ℤ := k * β
  let r₀ : ℤ := 2 * δ * k
  have hd_eq₀ : d = n₀ ^ 2 + r₀ := by
    have hβ2_ne : β ^ 2 ≠ 0 := pow_ne_zero 2 hβ_pos.ne'
    have hmul : (d - (n₀ ^ 2 + r₀)) * β ^ 2 = 0 := by
      have hid : (n₀ ^ 2 + r₀) * β ^ 2 = α ^ 2 - 1 := by
        dsimp [n₀, r₀]
        rw [hα_eq]
        rcases hδ with rfl | rfl <;> ring
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hβ2_ne)
  have hn₀_pos : 0 < n₀ := mul_pos hk_ge hβ_pos
  have hr₀_gt_neg : -n₀ < r₀ := by
    dsimp [n₀, r₀]; rcases hδ with rfl | rfl <;> nlinarith
  have hr₀_le : r₀ ≤ n₀ := by
    dsimp [n₀, r₀]; rcases hδ with rfl | rfl <;> nlinarith
  have hn_pos : 0 < n := pos_of_sq_add_rem hd_pos hd_eq hr_gt hr_le
  obtain ⟨rfl, rfl⟩ :=
    sq_add_rem_unique hn_pos hn₀_pos hr_gt hr_le hr₀_gt_neg hr₀_le (hd_eq.symm.trans hd_eq₀)
  have hr₀_gt : -(n₀ - 1) < r₀ := by
    dsimp [n₀, r₀]; rcases hδ with rfl | rfl <;> nlinarith
  exact ⟨δ, k, hδ, hk_ge, hβ_ge, hα_eq, rfl, rfl, hr₀_gt⟩

private lemma unaryTraceForm_formA3_bullet1 {θ : 𝓞 K} {d α β δ k n : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hδ : δ = 1 ∨ δ = -1) (hα : α = k * β ^ 2 + δ) (hn : n = k * β)
    (hd_eq : d = n ^ 2 + 2 * δ * k) (x₀ x₁ : ℤ) :
    unaryTraceForm (formA3 θ α β) ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) =
      4 * (k : ℚ) *
          ((x₁ : ℚ) + (δ : ℚ) * (β : ℚ) / 2 * ((x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ))) ^ 2 +
        ((k : ℚ) * (β : ℚ) ^ 2 + 2 * (δ : ℚ)) * ((x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ)) ^ 2 := by
  rw [unaryTraceForm_formA3_add_mul_gen hmin hgen]
  have hαQ : (α : ℚ) = (k : ℚ) * (β : ℚ) ^ 2 + (δ : ℚ) := by exact_mod_cast hα
  have hnQ : (n : ℚ) = (k : ℚ) * (β : ℚ) := by exact_mod_cast hn
  have hdQ : (d : ℚ) = (n : ℚ) ^ 2 + 2 * (δ : ℚ) * (k : ℚ) := by exact_mod_cast hd_eq
  rw [hdQ, hαQ, hnQ]
  rcases hδ with rfl | rfl <;> push_cast <;> ring

private lemma minimalVectors_formA3_bullet1 {θ : 𝓞 K} {d α β δ k n : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hβ_ge : 15 ≤ β) (hδ : δ = 1 ∨ δ = -1) (hk : 1 ≤ k)
    (hα : α = k * β ^ 2 + δ) (hn : n = k * β) (hd_eq : d = n ^ 2 + 2 * δ * k) :
    unaryMin (formA3 θ α β) = 4 * (k : ℚ) ∧
      minimalVectors (formA3 θ α β) =
        {x : 𝓞 K | x = (n : 𝓞 K) - θ ∨ x = -((n : 𝓞 K) - θ)} := by
  have hd4 : d % 4 ≠ 1 := by omega
  have hv_val : unaryTraceForm (formA3 θ α β) ((n : 𝓞 K) - θ) = 4 * (k : ℚ) := by
    have hsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
    rw [hsub, unaryTraceForm_formA3_bullet1 hmin hgen hδ hα hn hd_eq]
    have hy₀ : (n : ℚ) + (n : ℚ) * ((-1 : ℤ) : ℚ) = 0 := by push_cast; ring
    rw [hy₀]
    push_cast
    ring
  have hv_ne : (n : 𝓞 K) - θ ≠ 0 := by
    have hsub : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
    rw [hsub]
    intro h0
    have := (int_coords_eq_zero_iff hmin n (-1)).mp h0
    omega
  have hge : ∀ x : 𝓞 K, x ≠ 0 → 4 * (k : ℚ) ≤ unaryTraceForm (formA3 θ α β) x := by
    intro x hx
    obtain ⟨x₀, x₁, rfl⟩ := exists_int_coords_of_mod_four_ne_one hmin hgen hd_sf hd4 x
    rw [unaryTraceForm_formA3_bullet1 hmin hgen hδ hα hn hd_eq]
    by_cases hy₀ : x₀ + n * x₁ = 0
    · have hy₀Q : (x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ) = 0 := by exact_mod_cast hy₀
      have hx₁ : x₁ ≠ 0 := by
        intro hx₁0
        subst hx₁0
        have hx₀ : x₀ = 0 := by omega
        exact hx ((int_coords_eq_zero_iff hmin x₀ 0).mpr ⟨hx₀, rfl⟩)
      have hx₁sq : (1 : ℚ) ≤ (x₁ : ℚ) ^ 2 := by
        have hZ : (1 : ℤ) ≤ x₁ ^ 2 := by rcases lt_or_gt_of_ne hx₁ with h | h <;> nlinarith
        exact_mod_cast hZ
      have hkQ : (0 : ℚ) < 4 * (k : ℚ) := by exact_mod_cast (by omega : 0 < 4 * k)
      rw [hy₀Q, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero]
      nlinarith
    · have hy₀sq : (1 : ℚ) ≤ ((x₀ + n * x₁ : ℤ) : ℚ) ^ 2 := by
        have hZ : (1 : ℤ) ≤ (x₀ + n * x₁) ^ 2 := by
          rcases lt_or_gt_of_ne hy₀ with h | h <;> nlinarith
        exact_mod_cast hZ
      have hy₀sq' : (1 : ℚ) ≤ ((x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ)) ^ 2 := by
        exact_mod_cast hy₀sq
      have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have hβQ : (15 : ℚ) ≤ (β : ℚ) := by exact_mod_cast hβ_ge
      have hβ2Q : (225 : ℚ) ≤ (β : ℚ) ^ 2 := by nlinarith
      have hcoeff : 4 * (k : ℚ) < (k : ℚ) * (β : ℚ) ^ 2 + 2 * (δ : ℚ) := by
        rcases hδ with rfl | rfl <;> push_cast <;> nlinarith
      have hsq1 :
          0 ≤ 4 * (k : ℚ) *
            ((x₁ : ℚ) + (δ : ℚ) * (β : ℚ) / 2 * ((x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ))) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith
  have hmin_eq : unaryMin (formA3 θ α β) = 4 * (k : ℚ) :=
    unaryMin_eq_of_le ⟨(n : 𝓞 K) - θ, hv_ne, hv_val⟩ hge
  refine ⟨hmin_eq, ?_⟩
  ext x
  simp only [mem_minimalVectors_iff, hmin_eq, Set.mem_ofPred_eq]
  constructor
  · intro hx
    obtain ⟨x₀, x₁, rfl⟩ := exists_int_coords_of_mod_four_ne_one hmin hgen hd_sf hd4 x
    rw [unaryTraceForm_formA3_bullet1 hmin hgen hδ hα hn hd_eq] at hx
    by_cases hy₀ : x₀ + n * x₁ = 0
    · have hy₀Q : (x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ) = 0 := by exact_mod_cast hy₀
      rw [hy₀Q, mul_zero, add_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hx
      have hk_ne : 4 * (k : ℚ) ≠ 0 := by
        exact_mod_cast (by omega : 4 * k ≠ 0)
      have hx₁sqQ : (x₁ : ℚ) ^ 2 = 1 :=
        mul_left_cancel₀ hk_ne (hx.trans (mul_one _).symm)
      have hx₁sq : x₁ ^ 2 = 1 := by exact_mod_cast hx₁sqQ
      rcases sq_eq_one_iff.mp hx₁sq with rfl | rfl
      · right; have hx₀ : x₀ = -n := by omega
        rw [hx₀]; push_cast; ring
      · left; have hx₀ : x₀ = n := by omega
        rw [hx₀]; push_cast; ring
    · exfalso
      have hy₀sq : (1 : ℚ) ≤ ((x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ)) ^ 2 := by
        have hZ : (1 : ℤ) ≤ (x₀ + n * x₁) ^ 2 := by
          rcases lt_or_gt_of_ne hy₀ with h | h <;> nlinarith
        exact_mod_cast hZ
      have hkQ : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
      have hβQ : (15 : ℚ) ≤ (β : ℚ) := by exact_mod_cast hβ_ge
      have hβ2Q : (225 : ℚ) ≤ (β : ℚ) ^ 2 := by nlinarith
      have hcoeff : 4 * (k : ℚ) < (k : ℚ) * (β : ℚ) ^ 2 + 2 * (δ : ℚ) := by
        rcases hδ with rfl | rfl <;> push_cast <;> nlinarith
      have hsq1 :
          0 ≤ 4 * (k : ℚ) *
            ((x₁ : ℚ) + (δ : ℚ) * (β : ℚ) / 2 * ((x₀ : ℚ) + (n : ℚ) * (x₁ : ℚ))) ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      nlinarith
  · rintro (rfl | rfl)
    · exact hv_val
    · rw [unaryTraceForm_neg]; exact hv_val

private lemma tCoeff_lt_half_div_radicand_bullet1 {d n r α β δ k : ℤ}
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hβ_ge : 15 ≤ β) (hδ : δ = 1 ∨ δ = -1) (hk : 1 ≤ k)
    (hα : α = k * β ^ 2 + δ) (hn : n = k * β) (hr : r = 2 * δ * k) :
    tCoeff n r < (β : ℚ) / (2 * (α : ℚ)) := by
  have hn_pos : 0 < n := pos_of_sq_add_rem hd_pos hd_eq hr_gt hr_le
  have hα_pos : 0 < α := by
    have : 225 ≤ β ^ 2 := by nlinarith
    rcases hδ with rfl | rfl <;> rw [hα] <;> nlinarith
  have hnum : (2 * n ^ 2 + r - 1) * α < 2 * n * (n ^ 2 + r) * β := by
    have hid : 2 * n * (n ^ 2 + r) * β - (2 * n ^ 2 + r - 1) * α = k * β ^ 2 - 2 * k + δ := by
      rw [hα, hn, hr]
      rcases hδ with rfl | rfl <;> ring
    have hpos : 0 < k * β ^ 2 - 2 * k + δ := by
      have : 225 ≤ β ^ 2 := by nlinarith
      rcases hδ with rfl | rfl <;> nlinarith
    linarith
  have hden1 : (0 : ℚ) < 4 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ)) := by
    exact_mod_cast (show 0 < 4 * n * (n ^ 2 + r) by nlinarith)
  have hden2 : (0 : ℚ) < 2 * (α : ℚ) := by exact_mod_cast (show 0 < 2 * α by omega)
  rw [tCoeff_def, div_lt_div_iff₀ hden1 hden2]
  push_cast
  have hnumQ : ((2 * n ^ 2 + r - 1) * α : ℚ) < (2 * n * (n ^ 2 + r) * β : ℚ) := by
    exact_mod_cast hnum
  linarith

/-- **Main Theorem (`maintheorem`, first bullet)**: for $K = \mathbb{Q}(\sqrt{d})$ with $d > 0$
squarefree, $d \equiv 2, 3 \pmod 4$, $d = n^2 + r$ ($-n < r \le n$, $r \neq \pm 1$), and
fundamental unit $u = \alpha + \beta\theta \in \mathcal{O}_K^\times$ satisfying
$\beta = m(m + 2)$ ($m \ge 3$ odd) and $\alpha \equiv \pm 1 \pmod{\beta^2}$, we have $n_K = 2$
and every perfect unary form over $K$ is homothetically and/or $GL_1(\mathcal{O}_K)$-equivalent to
$a_1 x^2$ or $a_2 x^2$.

Note: Cited in `main.tex` line 99 from Leibak, Porter, and Ling (2024), Theorem 1.3; proved here
directly in standard Lean axioms. As in `theorem_1_second_part`, `hfu : IsFundamentalUnit u`
restores the "fundamental unit" qualifier from Section 2 (`main.tex` line 134) into the statement
of Theorem 1 (`main.tex` line 86). -/
theorem theorem_1_first_part {θ : 𝓞 K} {d n r α β m : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) (hr_ne_neg_one : r ≠ -1)
    {u : (𝓞 K)ˣ}
    (hu : ((u : 𝓞 K) : K) = algebraMap ℚ K (α : ℚ) + algebraMap ℚ K (β : ℚ) * (θ : K))
    (hfu : IsFundamentalUnit u)
    (hm_odd : Odd m) (hm_ge : 3 ≤ m) (hβ : β = m * (m + 2))
    (hcong : β ^ 2 ∣ α - 1 ∨ β ^ 2 ∣ α + 1) :
    perfectFormClassCount K = 2 ∧
      ∀ a : K, IsPerfectUnaryForm a →
        PerfectFormEquiv a (formA1 θ n r) ∨
          PerfectFormEquiv a (formA2 θ n r) := by
  have hβ_pos : 0 < β := by rw [hβ]; nlinarith
  have hα_pos : 0 < α := pos_of_isFundamentalUnit_of_pos_im hmin hgen hd_pos hu hβ_pos hfu
  have hpell : α ^ 2 - d * β ^ 2 = 1 :=
    norm_unit_eq_one_of_beta_eq hmin hgen u hu hm_odd (by omega) hβ
  obtain ⟨δ, k, hδ, hk, hβ_ge, hα, hn, hr, hr_gt_neg⟩ :=
    recover_bullet1_params hd_pos hd_eq hr_gt hr_le hm_odd hm_ge hβ hα_pos hpell hcong
  have hperf1 := formA1_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_ne_one
  have hperf2 := formA2_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_ne_one
  have hneq12 := formA1_not_perfectFormEquiv_formA2_of_gt hmin hgen hd_pos hd_sf hd_mod hd_eq
    hr_gt hr_le hr_ne_one hr_ne_neg_one hr_gt_neg
  have hcover : ∀ a : K, IsPerfectUnaryForm a →
      PerfectFormEquiv a (formA1 θ n r) ∨ PerfectFormEquiv a (formA2 θ n r) := by
    intro a ha
    let t₁ : ℚ := tCoeff n r
    let t₂ : ℚ := -t₁
    let t₃ : ℚ := (β : ℚ) / (2 * (α : ℚ))
    let t₄ : ℚ := -t₃
    have ht₁_pos : 0 < t₁ := tCoeff_pos hd_pos hd_eq hr_gt hr_le
    have ht₁_lt_t₃ : t₁ < t₃ :=
      tCoeff_lt_half_div_radicand_bullet1 hd_pos hd_eq hr_gt hr_le hβ_ge hδ hk hα hn hr
    have ht₄_lt_t₂ : t₄ < t₂ := by dsimp [t₄, t₂]; linarith
    have ht₂_lt_t₁ : t₂ < t₁ := by dsimp [t₂]; linarith
    have hq1 : quadFormAt θ t₁ = formA1 θ n r := rfl
    have hq2 : quadFormAt θ t₂ = formA2 θ n r := rfl
    have hhom3 : HomotheticEquiv (formA3 θ α β) (quadFormAt θ t₃) := by
      refine ⟨(2 * (α : ℚ))⁻¹, inv_pos.mpr (by exact_mod_cast (show 0 < 2 * α by omega)), ?_⟩
      have hα_ne : (α : ℚ) ≠ 0 := by exact_mod_cast hα_pos.ne'
      simp only [quadFormAt_def, formA3_def, t₃, mul_add]
      congr 1
      · rw [← map_mul]; congr 1; field_simp
      · rw [← mul_assoc, ← map_mul]; congr 2; field_simp
    have hhom4 : HomotheticEquiv (formA4 θ α β) (quadFormAt θ t₄) := by
      refine ⟨(2 * (α : ℚ))⁻¹, inv_pos.mpr (by exact_mod_cast (show 0 < 2 * α by omega)), ?_⟩
      have hα_ne : (α : ℚ) ≠ 0 := by exact_mod_cast hα_pos.ne'
      simp only [quadFormAt_def, formA4_def, t₄, t₃, mul_add]
      congr 1
      · rw [← map_mul]; congr 1; field_simp
      · rw [← mul_assoc, ← map_mul]; congr 2; field_simp
    have htp3 : NumberField.IsTotallyPositive (quadFormAt θ t₃) :=
      hhom3.perfectFormEquiv.isTotallyPositive (formA3_isTotallyPositive hmin hα_pos hβ_pos hpell)
    have htp4 : NumberField.IsTotallyPositive (quadFormAt θ t₄) :=
      hhom4.perfectFormEquiv.isTotallyPositive
        (quadraticConj_formA3 hmin hgen α β ▸
          (formA3_isTotallyPositive hmin hα_pos hβ_pos hpell).map
            (quadraticConj hmin hgen).toRingHom)
    have hb3 : 4 * (d : ℚ) * t₃ ^ 2 < 1 :=
      (quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₃).mp htp3
    have hb4 : 4 * (d : ℚ) * t₄ ^ 2 < 1 :=
      (quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₄).mp htp4
    have hglue : HomotheticEquiv (quadFormAt θ t₃) (quadFormAt θ t₄ * ((u : 𝓞 K) : K) ^ 2) := by
      obtain ⟨q3, hq3, h3eq⟩ := hhom3
      obtain ⟨q4, hq4, h4eq⟩ := hhom4
      have hq_eq : q3 = q4 := by
        have hα_ne : (α : ℚ) ≠ 0 := by exact_mod_cast hα_pos.ne'
        have : q3 = (2 * (α : ℚ))⁻¹ := by
          have htr3 := congrArg (Algebra.trace ℚ K) h3eq
          rw [← Algebra.smul_def, map_smul, smul_eq_mul, quadFormAt_def,
            trace_add_mul_gen hmin hgen, formA3_def, trace_add_mul_gen hmin hgen] at htr3
          field_simp at htr3
          exact eq_inv_of_mul_eq_one_left (by linear_combination -htr3)
        have h4' : q4 = (2 * (α : ℚ))⁻¹ := by
          have htr4 := congrArg (Algebra.trace ℚ K) h4eq
          rw [← Algebra.smul_def, map_smul, smul_eq_mul, quadFormAt_def,
            trace_add_mul_gen hmin hgen, formA4_def, trace_add_mul_gen hmin hgen] at htr4
          field_simp at htr4
          exact eq_inv_of_mul_eq_one_left (by linear_combination -htr4)
        exact this.trans h4'.symm
      have ha3_eq : formA3 θ α β = formA4 θ α β * ((u : 𝓞 K) : K) ^ 2 :=
        formA3_eq_formA4_mul_unit_sq hmin u hu hpell
      refine ⟨1, zero_lt_one, ?_⟩
      rw [map_one, one_mul, h3eq, h4eq, hq_eq, ha3_eq]
      ring
    obtain ⟨t, htIcc, ha_eqv⟩ :=
      exists_mem_Icc_perfectFormEquiv_quadFormAt hmin hgen hd_pos hu hα_pos hβ_pos hpell hb4 hb3
        (by linarith) hglue ha.1
    have hqt_perf : IsPerfectUnaryForm (quadFormAt θ t) := ha_eqv.isPerfectUnaryForm ha
    have hM1 :=
      minimalVectors_formA1_of_gt hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_gt_neg
    have hM2 :=
      minimalVectors_formA2_of_gt hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_gt_neg
    have hM3 : minimalVectors (formA3 θ α β) =
        {x : 𝓞 K | x = (n : 𝓞 K) - θ ∨ x = -((n : 𝓞 K) - θ)} :=
      (minimalVectors_formA3_bullet1 hmin hgen hd_sf hd_mod hβ_ge hδ hk hα hn
        (hr ▸ hd_eq)).2
    have hM4 : minimalVectors (formA4 θ α β) =
        {x : 𝓞 K | x = (n : 𝓞 K) + θ ∨ x = -((n : 𝓞 K) + θ)} := by
      set σ := ringOfIntegersQuadraticConj hmin hgen
      have hσθ : σ θ = -θ := ringOfIntegersQuadraticConj_gen hmin hgen
      rw [← quadraticConj_formA3 hmin hgen, minimalVectors_quadraticConj, hM3]
      ext x
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      have h1 : σ ((n : 𝓞 K) - θ) = (n : 𝓞 K) + θ := by
        rw [map_sub, map_intCast, hσθ, sub_neg_eq_add]
      have h2 : σ (-((n : 𝓞 K) - θ)) = -((n : 𝓞 K) + θ) := by rw [map_neg, h1]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩
        · exact Or.inl h1
        · exact Or.inr h2
      · rintro (rfl | rfl)
        · exact ⟨(n : 𝓞 K) - θ, Or.inl rfl, h1⟩
        · exact ⟨-((n : 𝓞 K) - θ), Or.inr rfl, h2⟩
    have hMq3 : minimalVectors (quadFormAt θ t₃) = minimalVectors (formA3 θ α β) := by
      obtain ⟨q, hq, h3eq⟩ := hhom3
      rw [h3eq, minimalVectors_ratCast_mul hq]
    have hMq4 : minimalVectors (quadFormAt θ t₄) = minimalVectors (formA4 θ α β) := by
      obtain ⟨q, hq, h4eq⟩ := hhom4
      rw [h4eq, minimalVectors_ratCast_mul hq]
    have hv_sub : (n : 𝓞 K) - θ ≠ 0 := by
      have : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
      rw [this]
      intro h0
      have := (int_coords_eq_zero_iff hmin n (-1)).mp h0
      omega
    have hv_add : (n : 𝓞 K) + θ ≠ 0 := by
      have : (n : 𝓞 K) + θ = (n : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
      rw [this]
      intro h0
      have := (int_coords_eq_zero_iff hmin n 1).mp h0
      omega
    have hnot_t4 : t ≠ t₄ := by
      rintro rfl
      refine not_isPerfectUnaryForm_of_minimalVectors_subset_pair hmin hgen hd_pos.le hqt_perf.1
        hv_add ?_ hqt_perf
      intro x hx
      rw [hMq4, hM4] at hx
      simpa using hx
    have hnot_t3 : t ≠ t₃ := by
      rintro rfl
      refine not_isPerfectUnaryForm_of_minimalVectors_subset_pair hmin hgen hd_pos.le hqt_perf.1
        hv_sub ?_ hqt_perf
      intro x hx
      rw [hMq3, hM3] at hx
      simpa using hx
    have hnot_Ioo42 : t ∉ Set.Ioo t₄ t₂ := by
      intro ht
      have hM := minimalVectors_quadFormAt_eq_inter_of_mem_Ioo hmin hgen hd_pos.le ht₄_lt_t₂ hb4
        ((quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₂).mp
          (hq2 ▸ formA2_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le))
        hv_add (by rw [hMq4, hM4]; exact Or.inl rfl)
        (by rw [hq2, hM2]; exact Or.inr (Or.inr (Or.inl rfl))) ht
      refine not_isPerfectUnaryForm_of_minimalVectors_subset_pair hmin hgen hd_pos.le hqt_perf.1
        hv_add ?_ hqt_perf
      intro x hx
      rw [hM, hMq4, hM4] at hx
      simpa using hx.1
    have hnot_Ioo21 : t ∉ Set.Ioo t₂ t₁ := by
      intro ht
      have hM := minimalVectors_quadFormAt_eq_inter_of_mem_Ioo hmin hgen hd_pos.le ht₂_lt_t₁
        ((quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₂).mp
          (hq2 ▸ formA2_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le))
        ((quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₁).mp
          (hq1 ▸ formA1_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le))
        (one_ne_zero (α := 𝓞 K))
        (by rw [hq2, hM2]; exact Or.inl rfl) (by rw [hq1, hM1]; exact Or.inl rfl) ht
      refine not_isPerfectUnaryForm_of_minimalVectors_subset_pair hmin hgen hd_pos.le hqt_perf.1
        (one_ne_zero (α := 𝓞 K)) ?_ hqt_perf
      intro x hx
      rw [hM, hq2, hM2, hq1, hM1] at hx
      rcases hx with ⟨hx2, hx1⟩
      simp only [Set.mem_ofPred_eq] at hx2 hx1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases hx1 with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        rcases hx2 with h | h | h | h
        · have := (int_coords_eq_zero_iff hmin (n - 1) (-1)).mp (by
            have : (n : 𝓞 K) - θ - 1 = ((n - 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
              push_cast; ring
            rw [← this, h, sub_self])
          omega
        · have := (int_coords_eq_zero_iff hmin (n + 1) (-1)).mp (by
            have : (n : 𝓞 K) - θ + 1 = ((n + 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
              push_cast; ring
            rw [← this, h, neg_add_cancel])
          omega
        · have := (int_coords_eq_zero_iff hmin 0 (-2)).mp (by
            have : ((n : 𝓞 K) - θ) - ((n : 𝓞 K) + θ) =
                ((0 : ℤ) : 𝓞 K) + ((-2 : ℤ) : 𝓞 K) * θ := by push_cast; ring
            rw [← this, h, sub_self])
          omega
        · have hn_pos := pos_of_sq_add_rem hd_pos hd_eq hr_gt hr_le
          have := (int_coords_eq_zero_iff hmin (2 * n) 0).mp (by
            have : ((n : 𝓞 K) - θ) + ((n : 𝓞 K) + θ) =
                ((2 * n : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ := by push_cast; ring
            rw [← this, h, neg_add_cancel])
          omega
      · exfalso
        rcases hx2 with h | h | h | h
        · have := (int_coords_eq_zero_iff hmin (-n - 1) 1).mp (by
            have : -((n : 𝓞 K) - θ) - 1 = ((-n - 1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
              push_cast; ring
            rw [← this, h, sub_self])
          omega
        · have := (int_coords_eq_zero_iff hmin (-n + 1) 1).mp (by
            have : -((n : 𝓞 K) - θ) + 1 = ((-n + 1 : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
              push_cast; ring
            rw [← this, h, neg_add_cancel])
          omega
        · have hn_pos := pos_of_sq_add_rem hd_pos hd_eq hr_gt hr_le
          have := (int_coords_eq_zero_iff hmin (-2 * n) 0).mp (by
            have : -((n : 𝓞 K) - θ) - ((n : 𝓞 K) + θ) =
                ((-2 * n : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ := by push_cast; ring
            rw [← this, h, sub_self])
          omega
        · have := (int_coords_eq_zero_iff hmin 0 2).mp (by
            have : -((n : 𝓞 K) - θ) + ((n : 𝓞 K) + θ) =
                ((0 : ℤ) : 𝓞 K) + ((2 : ℤ) : 𝓞 K) * θ := by push_cast; ring
            rw [← this, h, neg_add_cancel])
          omega
    have hnot_Ioo13 : t ∉ Set.Ioo t₁ t₃ := by
      intro ht
      have hM := minimalVectors_quadFormAt_eq_inter_of_mem_Ioo hmin hgen hd_pos.le ht₁_lt_t₃
        ((quadFormAt_isTotallyPositive_iff hmin hgen hd_pos t₁).mp
          (hq1 ▸ formA1_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le))
        hb3 hv_sub (by rw [hq1, hM1]; exact Or.inr (Or.inr (Or.inl rfl)))
        (by rw [hMq3, hM3]; exact Or.inl rfl) ht
      refine not_isPerfectUnaryForm_of_minimalVectors_subset_pair hmin hgen hd_pos.le hqt_perf.1
        hv_sub ?_ hqt_perf
      intro x hx
      rw [hM, hMq3, hM3] at hx
      simpa using hx.2
    rcases htIcc with ⟨ht4_le, ht_le3⟩
    have hcases : t = t₂ ∨ t = t₁ := by
      have ht4_lt : t₄ < t := lt_of_le_of_ne ht4_le (Ne.symm hnot_t4)
      by_cases h2 : t = t₂
      · exact Or.inl h2
      · have ht2_lt : t₂ < t := by
          by_contra hlt
          push Not at hlt
          exact hnot_Ioo42 ⟨ht4_lt, lt_of_le_of_ne hlt h2⟩
        by_cases h1 : t = t₁
        · exact Or.inr h1
        · have ht1_lt : t₁ < t := by
            by_contra hlt
            push Not at hlt
            exact hnot_Ioo21 ⟨ht2_lt, lt_of_le_of_ne hlt h1⟩
          exact False.elim (hnot_Ioo13 ⟨ht1_lt, lt_of_le_of_ne ht_le3 hnot_t3⟩)
    rcases hcases with rfl | rfl
    · right; simpa [hq2] using ha_eqv
    · left; simpa [hq1] using ha_eqv
  let fs : Fin 2 → K := ![formA1 θ n r, formA2 θ n r]
  have hcount : perfectFormClassCount K = 2 := by
    refine perfectFormClassCount_eq_of_equiv_fin fs ?_ ?_ ?_
    · intro i
      fin_cases i <;> assumption
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, ne_eq, not_true_eq_false] at hij ⊢
      · exact hneq12
      · exact fun h => hneq12 (perfectFormEquiv_equivalence.symm h)
    · intro a ha
      rcases hcover a ha with h1 | h2
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
  exact ⟨hcount, hcover⟩

end ClassificationAndMainTheorem

end Papers.arxiv_2404_01538
