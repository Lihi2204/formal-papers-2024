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
public import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.Basic

/-!
# Base Perfect Unary Forms $a_1$ and $a_2$

This module constructs and analyzes the two base perfect unary forms $a_1 x^2$ and $a_2 x^2$ over a
real quadratic field $K = \mathbb{Q}(\sqrt{d})$ with $d > 0$ squarefree, $d \equiv 2, 3 \pmod{4}$,
and $d = n^2 + r$ where $-n < r \le n$ and $r \neq \pm 1$:
$$a_1 = \frac{1}{2} + \frac{2n^2 + r - 1}{4n(n^2 + r)} \theta, \qquad
  a_2 = \frac{1}{2} - \frac{2n^2 + r - 1}{4n(n^2 + r)} \theta,$$
where $\theta \in \mathcal{O}_K$ satisfies $\theta^2 = d$.

## Main declarations

- `Papers.«arxiv-2404.01538».gammaCoeff`, `Papers.«arxiv-2404.01538».tCoeff`: the rational
  coefficients $\gamma = \frac{2n^2 + r - 1}{2n(n^2 + r)}$ and $t = \gamma / 2$.
- `Papers.«arxiv-2404.01538».formA1`, `Papers.«arxiv-2404.01538».formA2`: the base unary form
  coefficients $a_1$ and $a_2$, which are quadratic conjugates (`quadraticConj_formA1`,
  `quadraticConj_formA2`).
- `Papers.«arxiv-2404.01538».exists_int_coords_of_mod_four_ne_one`: every element of
  $\mathcal{O}_K$ has integer coordinates $x_0 + x_1 \theta$ when $d \not\equiv 1 \pmod 4$.
- `Papers.«arxiv-2404.01538».trace_formA1_mul_sq`, `Papers.«arxiv-2404.01538».trace_formA2_mul_sq`:
  the completed-square trace identities for $a_1$ and $a_2$.
- `Papers.«arxiv-2404.01538».formA1_isTotallyPositive`,
  `Papers.«arxiv-2404.01538».formA2_isTotallyPositive`: total positivity of $a_1$ and $a_2$.
- `Papers.«arxiv-2404.01538».unaryMin_formA1`, `Papers.«arxiv-2404.01538».unaryMin_formA2`:
  $\mu(a_1) = \mu(a_2) = 1$.
- `Papers.«arxiv-2404.01538».minimalVectors_formA1_of_gt`,
  `Papers.«arxiv-2404.01538».minimalVectors_formA1_of_eq`,
  `Papers.«arxiv-2404.01538».minimalVectors_formA2_of_gt`,
  `Papers.«arxiv-2404.01538».minimalVectors_formA2_of_eq`: exact minimal vector sets
  $\mathcal{M}(a_1)$ and $\mathcal{M}(a_2)$ in both regimes $r > -(n - 1)$ and $r = -(n - 1)$.
- `Papers.«arxiv-2404.01538».formA1_isPerfectUnaryForm`,
  `Papers.«arxiv-2404.01538».formA2_isPerfectUnaryForm`: perfection of $a_1 x^2$ and $a_2 x^2$.
- `Papers.«arxiv-2404.01538».formA1_formA2_isNeighbouringForm`: $a_1 x^2$ and $a_2 x^2$ are
  normalized neighbours sharing $\pm 1$.

## Source correspondence

- `main.tex` (Section 2, lines 102–135): Lemma 2, equation `(1)`,
  equation `(2)`, and the minimal vector sets $\mathcal{M}(a_1)$, $\mathcal{M}(a_2)$. While
  Lemma 2 in `main.tex` states $-n < r \neq \pm 1 \le n$, perfection and the neighbouring property
  hold for all $-n < r \le n$ (`two_le_of_radicand_eq_sq_add` also records $2 \le n$ when
  $r \neq 1$). Moreover, in `main.tex` line 133, the expression for $\mathcal{M}(a_2)$ in the
  boundary case $r = -(n - 1)$ contains a typographical sign error writing $n - \sqrt{d}$ instead
  of $n + \sqrt{d}$; this module proves the mathematically valid set
  $\{\pm 1, \pm(n + \theta), \pm(n - 1 + \theta)\}$.
-/

@[expose] public section

open Polynomial NumberField

namespace Papers.arxiv_2404_01538

section Coefficients

/-- The rational parameter $\gamma = \frac{2n^2 + r - 1}{2n(n^2 + r)}$. -/
def gammaCoeff (n r : ℤ) : ℚ :=
  ((2 * n ^ 2 + r - 1 : ℤ) : ℚ) / (2 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ)))

/-- Definitional formula for `gammaCoeff`. -/
lemma gammaCoeff_def (n r : ℤ) :
    gammaCoeff n r =
      ((2 * n ^ 2 + r - 1 : ℤ) : ℚ) / (2 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ))) :=
  rfl

/-- The rational $\theta$-coefficient $t = \frac{2n^2 + r - 1}{4n(n^2 + r)} = \gamma / 2$. -/
def tCoeff (n r : ℤ) : ℚ :=
  ((2 * n ^ 2 + r - 1 : ℤ) : ℚ) / (4 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ)))

/-- Definitional formula for `tCoeff`. -/
lemma tCoeff_def (n r : ℤ) :
    tCoeff n r =
      ((2 * n ^ 2 + r - 1 : ℤ) : ℚ) / (4 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ))) :=
  rfl

/-- Doubling `tCoeff` yields `gammaCoeff`. -/
lemma two_mul_tCoeff (n r : ℤ) : 2 * tCoeff n r = gammaCoeff n r := by
  rw [tCoeff_def, gammaCoeff_def, div_eq_mul_inv, div_eq_mul_inv]
  have hden : 4 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ)) =
      2 * (2 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ))) := by ring
  rw [hden, mul_inv]
  ring

private lemma pos_of_radicand_eq_sq_add {n r : ℤ} (hr_gt : -n < r) (hr_le : r ≤ n) : 0 < n := by
  omega

/-- Under the quadratic representation hypotheses with $d \equiv 2, 3 \pmod{4}$ and $r \ne 1$,
we have $2 \le n$. -/
lemma two_le_of_radicand_eq_sq_add {d n r : ℤ} (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) (hr_ne_one : r ≠ 1) : 2 ≤ n := by
  have hn_pos : 0 < n := pos_of_radicand_eq_sq_add hr_gt hr_le
  by_contra hlt
  have hn_one : n = 1 := by omega
  subst hn_one
  have hr_zero : r = 0 := by omega
  omega

/-- Positivity of `tCoeff n r` when $d = n^2 + r > 0$ and $-n < r \le n$. -/
lemma tCoeff_pos {d n r : ℤ} (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r)
    (hr_gt : -n < r) (hr_le : r ≤ n) : 0 < tCoeff n r := by
  have hn_pos : 0 < n := pos_of_radicand_eq_sq_add hr_gt hr_le
  have hnum : 0 < 2 * n ^ 2 + r - 1 := by nlinarith
  have hden_int : 0 < 4 * n * (n ^ 2 + r) := by nlinarith
  have hnum_q : (0 : ℚ) < ((2 * n ^ 2 + r - 1 : ℤ) : ℚ) := by exact_mod_cast hnum
  have hden_q : (0 : ℚ) < 4 * (n : ℚ) * ((n : ℚ) ^ 2 + (r : ℚ)) := by exact_mod_cast hden_int
  rw [tCoeff_def]
  exact div_pos hnum_q hden_q

/-- Positivity of `gammaCoeff n r` when $d = n^2 + r > 0$ and $-n < r \le n$. -/
lemma gammaCoeff_pos {d n r : ℤ} (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r)
    (hr_gt : -n < r) (hr_le : r ≤ n) : 0 < gammaCoeff n r := by
  rw [← two_mul_tCoeff]
  exact mul_pos two_pos (tCoeff_pos hd_pos hd_eq hr_gt hr_le)

/-- Identity $d - d^2 \gamma^2 = 1 - \frac{(r - 1)^2}{4n^2}$. -/
lemma radicand_sub_sq_mul_gammaCoeff_sq {d n r : ℤ} (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r)
    (hr_gt : -n < r) (hr_le : r ≤ n) :
    (d : ℚ) - (d : ℚ) ^ 2 * (gammaCoeff n r) ^ 2 =
      1 - ((r - 1 : ℤ) : ℚ) ^ 2 / (4 * (n : ℚ) ^ 2) := by
  have hn_pos : 0 < n := pos_of_radicand_eq_sq_add hr_gt hr_le
  have hn_q : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hnr_q : (n : ℚ) ^ 2 + (r : ℚ) = (d : ℚ) := by exact_mod_cast hd_eq.symm
  rw [gammaCoeff_def, hnr_q]
  field_simp
  rw [← hnr_q]
  push_cast
  ring

/-- Lower bound $\frac{3}{4} \le d - d^2 \gamma^2$. -/
lemma three_quarters_le_radicand_sub_sq_mul_gammaCoeff_sq {d n r : ℤ} (hd_pos : 0 < d)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) :
    3 / 4 ≤ (d : ℚ) - (d : ℚ) ^ 2 * (gammaCoeff n r) ^ 2 := by
  rw [radicand_sub_sq_mul_gammaCoeff_sq hd_pos hd_eq hr_gt hr_le]
  have hn_pos : 0 < n := pos_of_radicand_eq_sq_add hr_gt hr_le
  have hsq_le : ((r - 1 : ℤ) : ℚ) ^ 2 ≤ (n : ℚ) ^ 2 := by
    have hZ : (r - 1) ^ 2 ≤ n ^ 2 := by nlinarith
    exact_mod_cast hZ
  have h4n2 : (0 : ℚ) < 4 * (n : ℚ) ^ 2 := by positivity
  have hdiv : ((r - 1 : ℤ) : ℚ) ^ 2 / (4 * (n : ℚ) ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ h4n2]
    linarith
  linarith

/-- Strict bound $\frac{1}{4} < d - d^2 \gamma^2$. -/
lemma one_quarter_lt_radicand_sub_sq_mul_gammaCoeff_sq {d n r : ℤ} (hd_pos : 0 < d)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) :
    1 / 4 < (d : ℚ) - (d : ℚ) ^ 2 * (gammaCoeff n r) ^ 2 := by
  have h := three_quarters_le_radicand_sub_sq_mul_gammaCoeff_sq hd_pos hd_eq hr_gt hr_le
  linarith

/-- Positivity of $1 - d \gamma^2$, which witnesses total positivity of $a_1$ and $a_2$. -/
lemma one_sub_radicand_mul_gammaCoeff_sq_pos {d n r : ℤ} (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r)
    (hr_gt : -n < r) (hr_le : r ≤ n) :
    0 < 1 - (d : ℚ) * (gammaCoeff n r) ^ 2 := by
  have h1 : 0 < (d : ℚ) - (d : ℚ) ^ 2 * (gammaCoeff n r) ^ 2 :=
    lt_trans (by norm_num)
      (one_quarter_lt_radicand_sub_sq_mul_gammaCoeff_sq hd_pos hd_eq hr_gt hr_le)
  have hd_q : (0 : ℚ) < (d : ℚ) := by exact_mod_cast hd_pos
  have hfac : (d : ℚ) * (1 - (d : ℚ) * (gammaCoeff n r) ^ 2) =
      (d : ℚ) - (d : ℚ) ^ 2 * (gammaCoeff n r) ^ 2 := by ring
  nlinarith

end Coefficients

section FormDefinitions

variable {K : Type*} [Field K] [NumberField K]

/-- The first base unary form coefficient $a_1 = \frac{1}{2} + t \theta \in K$. -/
noncomputable def formA1 (θ : 𝓞 K) (n r : ℤ) : K :=
  algebraMap ℚ K (1 / 2) + algebraMap ℚ K (tCoeff n r) * (θ : K)

/-- Definitional formula for `formA1`. -/
lemma formA1_def (θ : 𝓞 K) (n r : ℤ) :
    formA1 θ n r = algebraMap ℚ K (1 / 2) + algebraMap ℚ K (tCoeff n r) * (θ : K) :=
  rfl

/-- The second base unary form coefficient $a_2 = \frac{1}{2} - t \theta \in K$. -/
noncomputable def formA2 (θ : 𝓞 K) (n r : ℤ) : K :=
  algebraMap ℚ K (1 / 2) + algebraMap ℚ K (-tCoeff n r) * (θ : K)

/-- Definitional formula for `formA2`. -/
lemma formA2_def (θ : 𝓞 K) (n r : ℤ) :
    formA2 θ n r = algebraMap ℚ K (1 / 2) + algebraMap ℚ K (-tCoeff n r) * (θ : K) :=
  rfl

/-- Quadratic conjugation sends `formA1 θ n r` to `formA2 θ n r`. -/
@[simp]
lemma quadraticConj_formA1 {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (n r : ℤ) :
    NumberField.quadraticConj hmin hgen (formA1 θ n r) = formA2 θ n r := by
  simp only [formA1_def, formA2_def, map_add, map_mul, AlgEquiv.commutes,
    NumberField.quadraticConj_gen, map_neg, mul_neg, neg_mul]

/-- Quadratic conjugation sends `formA2 θ n r` to `formA1 θ n r`. -/
@[simp]
lemma quadraticConj_formA2 {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (n r : ℤ) :
    NumberField.quadraticConj hmin hgen (formA2 θ n r) = formA1 θ n r := by
  simp only [formA2_def, formA1_def, map_add, map_mul, AlgEquiv.commutes,
    NumberField.quadraticConj_gen, map_neg, mul_neg, neg_mul, neg_neg]

/-- The forms `formA1` and `formA2` are distinct when $d = n^2 + r > 0$ and $-n < r \le n$. -/
lemma formA1_ne_formA2 {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) :
    formA1 θ n r ≠ formA2 θ n r := by
  intro heq
  rw [formA1_def, formA2_def] at heq
  have hθ0 : (θ : K) ≠ 0 := NumberField.coe_gen_ne_zero hmin
  have ht0 : tCoeff n r ≠ 0 := (tCoeff_pos hd_pos hd_eq hr_gt hr_le).ne'
  have hdiff : (algebraMap ℚ K (tCoeff n r) + algebraMap ℚ K (tCoeff n r)) * (θ : K) = 0 := by
    rw [map_neg] at heq
    linear_combination heq
  have htwo : algebraMap ℚ K (tCoeff n r) + algebraMap ℚ K (tCoeff n r) =
      algebraMap ℚ K (2 * tCoeff n r) := by
    rw [map_mul, map_ofNat]
    ring
  rw [htwo] at hdiff
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · have h2t : 2 * tCoeff n r = 0 := (map_eq_zero (algebraMap ℚ K)).mp h1
    exact ht0 (by linarith)
  · exact hθ0 h2

end FormDefinitions

section IntegralCoordinates

variable {K : Type*} [Field K] [NumberField K]

/-- Every algebraic integer in $\mathbb{Q}(\sqrt{d})$ with squarefree $d \not\equiv 1 \pmod 4$
has integer coordinates $x_0 + x_1 \theta$. -/
theorem exists_int_coords_of_mod_four_ne_one {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_sf : Squarefree d) (hd4 : d % 4 ≠ 1) :
    ∀ x : 𝓞 K, ∃ x₀ x₁ : ℤ, x = (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ := by
  have hadj : Algebra.adjoin ℤ {θ} = (⊤ : Subalgebra ℤ (𝓞 K)) :=
    NumberField.adjoin_gen_eq_top_of_mod_four_ne_one hmin hgen hd_sf hd4
  have hθ2 : θ ^ 2 = algebraMap ℤ (𝓞 K) d := NumberField.gen_sq hmin
  intro x
  have hx : x ∈ Algebra.adjoin ℤ {θ} := by rw [hadj]; trivial
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ⟨0, 1, by simp⟩
  · intro r
    exact ⟨r, 0, by simp [algebraMap_int_eq]⟩
  · rintro y z _ _ ⟨y₀, y₁, rfl⟩ ⟨z₀, z₁, rfl⟩
    refine ⟨y₀ + z₀, y₁ + z₁, ?_⟩
    push_cast
    ring
  · rintro y z _ _ ⟨y₀, y₁, rfl⟩ ⟨z₀, z₁, rfl⟩
    refine ⟨y₀ * z₀ + d * y₁ * z₁, y₀ * z₁ + y₁ * z₀, ?_⟩
    have hmul : ((y₀ : 𝓞 K) + (y₁ : 𝓞 K) * θ) * ((z₀ : 𝓞 K) + (z₁ : 𝓞 K) * θ) =
        (y₀ : 𝓞 K) * (z₀ : 𝓞 K) + (y₁ : 𝓞 K) * (z₁ : 𝓞 K) * θ ^ 2 +
          ((y₀ : 𝓞 K) * (z₁ : 𝓞 K) + (y₁ : 𝓞 K) * (z₀ : 𝓞 K)) * θ := by ring
    rw [hmul, hθ2, algebraMap_int_eq, eq_intCast]
    push_cast
    ring

/-- Integer coordinates $(x_0, x_1)$ represent $0$ in $\mathcal{O}_K$ if and only if
$x_0 = 0$ and $x_1 = 0$. -/
lemma int_coords_eq_zero_iff {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (x₀ x₁ : ℤ) :
    (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = 0 ↔ x₀ = 0 ∧ x₁ = 0 := by
  refine ⟨fun h => ?_, fun ⟨h0, h1⟩ => by simp [h0, h1]⟩
  have hK : (x₀ : K) + (x₁ : K) * (θ : K) = 0 := by
    have hcoe := congrArg (algebraMap (𝓞 K) K) h
    simpa [RingOfIntegers.coe_eq_algebraMap] using hcoe
  have hx₁ : x₁ = 0 := by
    by_contra hx₁0
    have hx₁K : (x₁ : K) ≠ 0 := Int.cast_ne_zero.mpr hx₁0
    apply NumberField.gen_notMem_range hmin
    refine ⟨-(x₀ : ℚ) / (x₁ : ℚ), ?_⟩
    have hθ : (θ : K) = -(x₀ : K) / (x₁ : K) :=
      eq_div_of_mul_eq hx₁K (by linear_combination hK)
    rw [eq_ratCast]
    push_cast
    exact hθ.symm
  subst hx₁
  simp only [Int.cast_zero, zero_mul, add_zero] at hK
  have hx₀ : x₀ = 0 := by
    by_contra hx₀0
    exact (Int.cast_ne_zero.mpr hx₀0) hK
  exact ⟨hx₀, rfl⟩

private lemma eq_int_coords_iff {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (a₀ a₁ b₀ b₁ : ℤ) :
    (a₀ : 𝓞 K) + (a₁ : 𝓞 K) * θ = (b₀ : 𝓞 K) + (b₁ : 𝓞 K) * θ ↔ a₀ = b₀ ∧ a₁ = b₁ := by
  have hsub : (a₀ : 𝓞 K) + (a₁ : 𝓞 K) * θ = (b₀ : 𝓞 K) + (b₁ : 𝓞 K) * θ ↔
      ((a₀ - b₀ : ℤ) : 𝓞 K) + ((a₁ - b₁ : ℤ) : 𝓞 K) * θ = 0 := by
    push_cast
    exact ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  rw [hsub, int_coords_eq_zero_iff hmin]
  omega

end IntegralCoordinates

section TraceAndTotalPositivity

variable {K : Type*} [Field K] [NumberField K]

private lemma trace_ratCast_add_mul_gen {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (a b : ℚ) :
    Algebra.trace ℚ K (algebraMap ℚ K a + algebraMap ℚ K b * (θ : K)) = 2 * a := by
  have hfin : Module.finrank ℚ K = 2 := NumberField.finrank_rat_eq_two hmin hgen
  have htr1 : Algebra.trace ℚ K (algebraMap ℚ K a) = 2 * a := by
    rw [Algebra.trace_algebraMap, hfin, nsmul_eq_mul]
    ring
  have htrθ : Algebra.trace ℚ K (algebraMap ℚ K b * (θ : K)) = 0 := by
    rw [← Algebra.smul_def, map_smul, NumberField.trace_gen_eq_zero hmin, smul_zero]
  rw [map_add, htr1, htrθ, add_zero]

private lemma trace_half_add_mul_gen_mul_sq {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (t x₀ x₁ : ℚ) :
    Algebra.trace ℚ K
        ((algebraMap ℚ K (1 / 2) + algebraMap ℚ K t * (θ : K)) *
          (algebraMap ℚ K x₀ + algebraMap ℚ K x₁ * (θ : K)) ^ 2) =
      x₀ ^ 2 + (d : ℚ) * x₁ ^ 2 + 4 * t * (d : ℚ) * x₀ * x₁ := by
  have hθ2 : (θ : K) ^ 2 = (d : K) := by
    rw [NumberField.coe_gen_sq hmin, algebraMap_int_eq, eq_intCast]
  have hprod :
      (algebraMap ℚ K (1 / 2) + algebraMap ℚ K t * (θ : K)) *
          (algebraMap ℚ K x₀ + algebraMap ℚ K x₁ * (θ : K)) ^ 2 =
        algebraMap ℚ K (1 / 2 * (x₀ ^ 2 + (d : ℚ) * x₁ ^ 2) + 2 * t * (d : ℚ) * x₀ * x₁) +
          algebraMap ℚ K (t * (x₀ ^ 2 + (d : ℚ) * x₁ ^ 2) + x₀ * x₁) * (θ : K) := by
    simp only [eq_ratCast]
    push_cast
    linear_combination
      ((1 / 2 : K) * (x₁ : K) ^ 2 + (t : K) * (x₁ : K) ^ 2 * (θ : K) +
        2 * (t : K) * (x₀ : K) * (x₁ : K)) * hθ2
  rw [hprod, trace_ratCast_add_mul_gen hmin hgen]
  ring

/-- Completed-square trace identity for `formA1` on arbitrary rational coordinates
$x_0 + x_1 \theta$. -/
theorem trace_formA1_mul_sq {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (n r : ℤ) (x₀ x₁ : ℚ) :
    Algebra.trace ℚ K
        (formA1 θ n r * (algebraMap ℚ K x₀ + algebraMap ℚ K x₁ * (θ : K)) ^ 2) =
      (x₀ + x₁ * (d : ℚ) * gammaCoeff n r) ^ 2 +
        ((d : ℚ) - (d : ℚ) ^ 2 * (gammaCoeff n r) ^ 2) * x₁ ^ 2 := by
  rw [formA1_def, trace_half_add_mul_gen_mul_sq hmin hgen]
  have h2t : 2 * tCoeff n r = gammaCoeff n r := two_mul_tCoeff n r
  linear_combination 2 * (d : ℚ) * x₀ * x₁ * h2t

/-- Completed-square trace identity for `formA2` on arbitrary rational coordinates
$x_0 + x_1 \theta$. -/
theorem trace_formA2_mul_sq {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (n r : ℤ) (x₀ x₁ : ℚ) :
    Algebra.trace ℚ K
        (formA2 θ n r * (algebraMap ℚ K x₀ + algebraMap ℚ K x₁ * (θ : K)) ^ 2) =
      (x₀ + x₁ * (d : ℚ) * (-gammaCoeff n r)) ^ 2 +
        ((d : ℚ) - (d : ℚ) ^ 2 * (-gammaCoeff n r) ^ 2) * x₁ ^ 2 := by
  rw [formA2_def, trace_half_add_mul_gen_mul_sq hmin hgen]
  have h2t : 2 * tCoeff n r = gammaCoeff n r := two_mul_tCoeff n r
  linear_combination -2 * (d : ℚ) * x₀ * x₁ * h2t

/-- Specialization of `trace_formA1_mul_sq` to `unaryTraceForm` at integer coordinates
$x_0 + x_1 \theta$. -/
lemma unaryTraceForm_formA1_int {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (n r x₀ x₁ : ℤ) :
    unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) =
      ((x₀ : ℚ) + (x₁ : ℚ) * (d : ℚ) * gammaCoeff n r) ^ 2 +
        ((d : ℚ) - (d : ℚ) ^ 2 * (gammaCoeff n r) ^ 2) * (x₁ : ℚ) ^ 2 := by
  rw [unaryTraceForm_def]
  have hcoe : (((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ : 𝓞 K) : K) =
      algebraMap ℚ K (x₀ : ℚ) + algebraMap ℚ K (x₁ : ℚ) * (θ : K) := by
    simp [RingOfIntegers.coe_eq_algebraMap]
  rw [hcoe]
  exact trace_formA1_mul_sq hmin hgen n r (x₀ : ℚ) (x₁ : ℚ)

/-- Specialization of `trace_formA2_mul_sq` to `unaryTraceForm` at integer coordinates
$x_0 + x_1 \theta$. -/
lemma unaryTraceForm_formA2_int {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (n r x₀ x₁ : ℤ) :
    unaryTraceForm (formA2 θ n r) ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) =
      ((x₀ : ℚ) + (x₁ : ℚ) * (d : ℚ) * (-gammaCoeff n r)) ^ 2 +
        ((d : ℚ) - (d : ℚ) ^ 2 * (-gammaCoeff n r) ^ 2) * (x₁ : ℚ) ^ 2 := by
  rw [unaryTraceForm_def]
  have hcoe : (((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ : 𝓞 K) : K) =
      algebraMap ℚ K (x₀ : ℚ) + algebraMap ℚ K (x₁ : ℚ) * (θ : K) := by
    simp [RingOfIntegers.coe_eq_algebraMap]
  rw [hcoe]
  exact trace_formA2_mul_sq hmin hgen n r (x₀ : ℚ) (x₁ : ℚ)

/-- `unaryTraceForm (formA2 θ n r) x` equals `unaryTraceForm (formA1 θ n r)` evaluated at the
quadratic conjugate of $x$. -/
lemma unaryTraceForm_formA2_eq_conj {θ : 𝓞 K} {d : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_sf : Squarefree d) (hd4 : d % 4 ≠ 1)
    (n r : ℤ) (x : 𝓞 K) :
    unaryTraceForm (formA2 θ n r) x =
      unaryTraceForm (formA1 θ n r) (NumberField.ringOfIntegersQuadraticConj hmin hgen x) := by
  obtain ⟨x₀, x₁, rfl⟩ := exists_int_coords_of_mod_four_ne_one hmin hgen hd_sf hd4 x
  have hconj : NumberField.ringOfIntegersQuadraticConj hmin hgen ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) =
      (x₀ : 𝓞 K) + ((-x₁ : ℤ) : 𝓞 K) * θ := by
    simp only [map_add, map_mul, map_intCast, NumberField.ringOfIntegersQuadraticConj_gen]
    push_cast
    ring
  rw [hconj, unaryTraceForm_formA2_int hmin hgen, unaryTraceForm_formA1_int hmin hgen]
  push_cast
  ring

private lemma pos_embedding_formA1_and_formA2 {θ : 𝓞 K} {d n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r)
    (hr_gt : -n < r) (hr_le : r ≤ n) (w : NumberField.InfinitePlace K) (hw : w.IsReal) :
    0 < NumberField.InfinitePlace.embedding_of_isReal hw (formA1 θ n r) ∧
      0 < NumberField.InfinitePlace.embedding_of_isReal hw (formA2 θ n r) := by
  set φ := NumberField.InfinitePlace.embedding_of_isReal hw
  set u : ℝ := φ (formA1 θ n r)
  set v : ℝ := φ (formA2 θ n r)
  have hsum : u + v = 1 := by
    change φ (formA1 θ n r) + φ (formA2 θ n r) = 1
    rw [← map_add, formA1_def, formA2_def]
    have h1 : algebraMap ℚ K (1 / 2) + algebraMap ℚ K (tCoeff n r) * (θ : K) +
        (algebraMap ℚ K (1 / 2) + algebraMap ℚ K (-tCoeff n r) * (θ : K)) = 1 := by
      rw [map_neg]
      have hhalf : algebraMap ℚ K (1 / 2) + algebraMap ℚ K (1 / 2) = 1 := by
        rw [← map_add]
        norm_num
      linear_combination hhalf
    rw [h1, map_one]
  have hθ2 : (φ (θ : K)) ^ 2 = (d : ℝ) := by
    rw [← map_pow, NumberField.coe_gen_sq_ratCast hmin, eq_ratCast, map_ratCast]
    norm_cast
  have hmul : u * v = (1 - (d : ℝ) * (gammaCoeff n r : ℝ) ^ 2) / 4 := by
    have ht : 2 * (tCoeff n r : ℝ) = (gammaCoeff n r : ℝ) := by
      exact_mod_cast two_mul_tCoeff n r
    have hu : u = 1 / 2 + (tCoeff n r : ℝ) * φ (θ : K) := by
      dsimp only [u]
      rw [formA1_def, map_add, map_mul, eq_ratCast, eq_ratCast, map_ratCast, map_ratCast]
      norm_num
    have hv : v = 1 / 2 - (tCoeff n r : ℝ) * φ (θ : K) := by
      dsimp only [v]
      rw [formA2_def, map_add, map_mul, eq_ratCast, eq_ratCast, map_ratCast, map_ratCast]
      push_cast
      ring
    rw [hu, hv]
    linear_combination -((tCoeff n r : ℝ) ^ 2) * hθ2 +
      (1 / 4 : ℝ) * (d : ℝ) * (2 * (tCoeff n r : ℝ) + (gammaCoeff n r : ℝ)) * ht.symm
  have hpos_q : (0 : ℚ) < 1 - (d : ℚ) * (gammaCoeff n r) ^ 2 :=
    one_sub_radicand_mul_gammaCoeff_sq_pos hd_pos hd_eq hr_gt hr_le
  have hpos_r : (0 : ℝ) < (1 - (d : ℝ) * (gammaCoeff n r : ℝ) ^ 2) / 4 := by
    have hpos_r' : (0 : ℝ) < 1 - (d : ℝ) * (gammaCoeff n r : ℝ) ^ 2 := by exact_mod_cast hpos_q
    linarith
  have huv_pos : 0 < u * v := hmul ▸ hpos_r
  have hv_eq : v = 1 - u := by linarith
  have hu_pos : 0 < u := by
    have h : u = u * v + u ^ 2 := by rw [hv_eq]; ring
    nlinarith [sq_nonneg u]
  have hv_pos : 0 < v := by
    have hu_eq : u = 1 - v := by linarith
    have h : v = u * v + v ^ 2 := by rw [hu_eq]; ring
    nlinarith [sq_nonneg v]
  exact ⟨hu_pos, hv_pos⟩

/-- The base form `formA1 θ n r` is totally positive when $d = n^2 + r > 0$ and $-n < r \le n$. -/
theorem formA1_isTotallyPositive {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) :
    NumberField.IsTotallyPositive (formA1 θ n r) :=
  NumberField.isTotallyPositive_iff.mpr fun w hw =>
    (pos_embedding_formA1_and_formA2 hmin hd_pos hd_eq hr_gt hr_le w hw).1

/-- The base form `formA2 θ n r` is totally positive when $d = n^2 + r > 0$ and $-n < r \le n$. -/
theorem formA2_isTotallyPositive {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) :
    NumberField.IsTotallyPositive (formA2 θ n r) :=
  NumberField.isTotallyPositive_iff.mpr fun w hw =>
    (pos_embedding_formA1_and_formA2 hmin hd_pos hd_eq hr_gt hr_le w hw).2

end TraceAndTotalPositivity

section MinimalVectorsAndPerfection

variable {K : Type*} [Field K] [NumberField K]

private lemma unaryTraceForm_formA1_sub_one_eq {θ : 𝓞 K} {d n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) (x₀ : ℤ) :
    (n : ℚ) ^ 2 * (unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) - θ) - 1) =
      ((n * (x₀ - n) * (n * (x₀ - n) - (r - 1)) : ℤ) : ℚ) := by
  have hsub : (x₀ : 𝓞 K) - θ = (x₀ : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
    push_cast
    ring
  rw [hsub, unaryTraceForm_formA1_int hmin hgen]
  have hn_pos : 0 < n := pos_of_radicand_eq_sq_add hr_gt hr_le
  have hn_q : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hnr_q : (n : ℚ) ^ 2 + (r : ℚ) = (d : ℚ) := by exact_mod_cast hd_eq.symm
  rw [gammaCoeff_def, hnr_q]
  field_simp
  rw [← hnr_q]
  push_cast
  ring

private lemma int_poly_sub_nonneg_and_eq_zero_iff {n r x₀ : ℤ} (hn_pos : 0 < n)
    (hr_gt : -n < r) (hr_le : r ≤ n) :
    0 ≤ n * (x₀ - n) * (n * (x₀ - n) - (r - 1)) ∧
      (n * (x₀ - n) * (n * (x₀ - n) - (r - 1)) = 0 ↔
        x₀ = n ∨ (x₀ = n - 1 ∧ r = -(n - 1))) := by
  set u : ℤ := x₀ - n
  have hnonneg : 0 ≤ n * u * (n * u - (r - 1)) := by
    rcases le_or_gt u (-2) with hu | hu
    · have h1 : n * u < 0 := by nlinarith
      have h2 : n * u - (r - 1) ≤ 0 := by nlinarith
      nlinarith
    · rcases le_or_gt 1 u with hu1 | hu1
      · have h1 : 0 < n * u := by nlinarith
        have h2 : 0 ≤ n * u - (r - 1) := by nlinarith
        nlinarith
      · have hcases : u = -1 ∨ u = 0 := by omega
        rcases hcases with h | h
        · rw [h]
          have hr1 : 0 ≤ n + r - 1 := by omega
          nlinarith
        · rw [h]
          simp
  refine ⟨hnonneg, ?_⟩
  constructor
  · intro heq
    rcases mul_eq_zero.mp heq with h1 | h2
    · rcases mul_eq_zero.mp h1 with hn0 | hu0
      · omega
      · exact Or.inl (by omega)
    · have hnr : n * u = r - 1 := sub_eq_zero.mp h2
      have hcases : u = -1 ∨ u = 0 := by
        by_contra h
        rcases lt_or_gt_of_ne (fun hu => h (Or.inl hu)) with hu_lt | hu_gt
        · have : n * u ≤ -2 * n := by nlinarith
          omega
        · have hu1 : 1 ≤ u := by omega
          have : n ≤ n * u := by nlinarith
          omega
      rcases hcases with hu1 | hu0
      · rw [hu1] at hnr
        exact Or.inr ⟨by omega, by omega⟩
      · exact Or.inl (by omega)
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp [u]
    · simp only [u]
      ring

private lemma unaryTraceForm_formA1_sub_ge_one {θ : 𝓞 K} {d n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) (x₀ : ℤ) :
    1 ≤ unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) - θ) ∧
      (unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) - θ) = 1 ↔
        x₀ = n ∨ (x₀ = n - 1 ∧ r = -(n - 1))) := by
  have hn_pos : 0 < n := pos_of_radicand_eq_sq_add hr_gt hr_le
  have hmain := int_poly_sub_nonneg_and_eq_zero_iff hn_pos hr_gt hr_le (x₀ := x₀)
  have hid := unaryTraceForm_formA1_sub_one_eq hmin hgen hd_pos hd_eq hr_gt hr_le x₀
  have hn2 : (0 : ℚ) < (n : ℚ) ^ 2 := by positivity
  constructor
  · have hq : (0 : ℚ) ≤ ((n * (x₀ - n) * (n * (x₀ - n) - (r - 1)) : ℤ) : ℚ) := by
      exact_mod_cast hmain.1
    nlinarith
  · constructor
    · intro heq
      rw [heq, sub_self, mul_zero] at hid
      have hz : ((n * (x₀ - n) * (n * (x₀ - n) - (r - 1)) : ℤ) : ℚ) = 0 := hid.symm
      have hz' : n * (x₀ - n) * (n * (x₀ - n) - (r - 1)) = 0 := by exact_mod_cast hz
      exact hmain.2.mp hz'
    · intro hdisj
      have hz' : n * (x₀ - n) * (n * (x₀ - n) - (r - 1)) = 0 := hmain.2.mpr hdisj
      have hz : ((n * (x₀ - n) * (n * (x₀ - n) - (r - 1)) : ℤ) : ℚ) = 0 := by exact_mod_cast hz'
      rw [hz] at hid
      rcases mul_eq_zero.mp hid with h0 | hsub
      · exact absurd h0 hn2.ne'
      · exact sub_eq_zero.mp hsub

private lemma coords_mem_candidates_iff {θ : 𝓞 K} {d n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (x₀ x₁ : ℤ) :
    ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = 1 ∨ (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = -1 ∨
        (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = (n : 𝓞 K) - θ ∨
        (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = -((n : 𝓞 K) - θ) ∨
        (r = -(n - 1) ∧ ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = ((n - 1 : ℤ) : 𝓞 K) - θ ∨
          (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = -(((n - 1 : ℤ) : 𝓞 K) - θ)))) ↔
      (x₁ = 0 ∧ (x₀ = 1 ∨ x₀ = -1)) ∨
        (x₁ = -1 ∧ (x₀ = n ∨ (x₀ = n - 1 ∧ r = -(n - 1)))) ∨
        (x₁ = 1 ∧ (x₀ = -n ∨ (x₀ = -(n - 1) ∧ r = -(n - 1)))) := by
  have h1 : (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = 1 ↔ x₀ = 1 ∧ x₁ = 0 := by
    have heq : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ := by simp
    rw [heq]
    exact eq_int_coords_iff hmin x₀ x₁ 1 0
  have hm1 : (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = -1 ↔ x₀ = -1 ∧ x₁ = 0 := by
    have heq : (-1 : 𝓞 K) = ((-1 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ := by simp
    rw [heq]
    exact eq_int_coords_iff hmin x₀ x₁ (-1) 0
  have hsub : (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = (n : 𝓞 K) - θ ↔ x₀ = n ∧ x₁ = -1 := by
    have heq : (n : 𝓞 K) - θ = (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
    rw [heq]
    exact eq_int_coords_iff hmin x₀ x₁ n (-1)
  have hnegsub : (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = -((n : 𝓞 K) - θ) ↔ x₀ = -n ∧ x₁ = 1 := by
    have heq : -((n : 𝓞 K) - θ) = ((-n : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by push_cast; ring
    rw [heq]
    exact eq_int_coords_iff hmin x₀ x₁ (-n) 1
  have hsub1 :
      (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = ((n - 1 : ℤ) : 𝓞 K) - θ ↔ x₀ = n - 1 ∧ x₁ = -1 := by
    have heq : ((n - 1 : ℤ) : 𝓞 K) - θ = ((n - 1 : ℤ) : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ := by
      push_cast; ring
    rw [heq]
    exact eq_int_coords_iff hmin x₀ x₁ (n - 1) (-1)
  have hnegsub1 :
      (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = -(((n - 1 : ℤ) : 𝓞 K) - θ) ↔
        x₀ = -(n - 1) ∧ x₁ = 1 := by
    have heq : -(((n - 1 : ℤ) : 𝓞 K) - θ) =
        ((-(n - 1) : ℤ) : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ := by
      push_cast; ring
    rw [heq]
    exact eq_int_coords_iff hmin x₀ x₁ (-(n - 1)) 1
  rw [h1, hm1, hsub, hnegsub, hsub1, hnegsub1]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ | ⟨rfl, rfl | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩)))

private lemma unaryTraceForm_formA1_coords_dichotomy {θ : 𝓞 K} {d n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (x₀ x₁ : ℤ) (hne : x₀ ≠ 0 ∨ x₁ ≠ 0) :
    1 ≤ unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) ∧
      (unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) = 1 ↔
        ((x₁ = 0 ∧ (x₀ = 1 ∨ x₀ = -1)) ∨
          (x₁ = -1 ∧ (x₀ = n ∨ (x₀ = n - 1 ∧ r = -(n - 1)))) ∨
          (x₁ = 1 ∧ (x₀ = -n ∨ (x₀ = -(n - 1) ∧ r = -(n - 1)))))) := by
  by_cases hx₁0 : x₁ = 0
  · subst hx₁0
    have hx₀ : x₀ ≠ 0 := hne.elim id (fun h => absurd rfl h)
    have hval : unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) + (0 : ℤ) * θ) = (x₀ : ℚ) ^ 2 := by
      rw [unaryTraceForm_formA1_int hmin hgen]
      simp
    have hx₀sq : (1 : ℚ) ≤ (x₀ : ℚ) ^ 2 := by
      have hZ : (1 : ℤ) ≤ x₀ ^ 2 := by
        rcases lt_trichotomy x₀ 0 with hlt | rfl | hgt
        · nlinarith
        · exact absurd rfl hx₀
        · nlinarith
      exact_mod_cast hZ
    rw [hval]
    refine ⟨hx₀sq, ⟨fun hsq => ?_, ?_⟩⟩
    · have hx₀pm : x₀ = 1 ∨ x₀ = -1 := by
        have hZ : x₀ ^ 2 = 1 := by exact_mod_cast hsq
        exact sq_eq_one_iff.mp hZ
      exact Or.inl ⟨rfl, hx₀pm⟩
    · rintro (⟨_, rfl | rfl⟩ | ⟨h, _⟩ | ⟨h, _⟩)
      · norm_num
      · norm_num
      · omega
      · omega
  · by_cases hx₁m1 : x₁ = -1
    · subst hx₁m1
      have hx_eq : (x₀ : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ = (x₀ : 𝓞 K) - θ := by
        push_cast; ring
      rw [hx_eq]
      have hsub := unaryTraceForm_formA1_sub_ge_one hmin hgen hd_pos hd_eq hr_gt hr_le x₀
      refine ⟨hsub.1, ⟨fun heq => Or.inr (Or.inl ⟨rfl, hsub.2.mp heq⟩), ?_⟩⟩
      rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
      · omega
      · exact hsub.2.mpr h
      · omega
    · by_cases hx₁p1 : x₁ = 1
      · subst hx₁p1
        have hx_neg : -((x₀ : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ) = ((-x₀ : ℤ) : 𝓞 K) - θ := by
          push_cast; ring
        have htr : unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ) =
            unaryTraceForm (formA1 θ n r) (((-x₀ : ℤ) : 𝓞 K) - θ) := by
          rw [← hx_neg, unaryTraceForm_neg]
        rw [htr]
        have hsub := unaryTraceForm_formA1_sub_ge_one hmin hgen hd_pos hd_eq hr_gt hr_le (-x₀)
        refine ⟨hsub.1, ⟨fun heq => ?_, ?_⟩⟩
        · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
          rcases hsub.2.mp heq with hnx | ⟨hnx, rfl⟩
          · exact Or.inl (by omega)
          · exact Or.inr ⟨by omega, rfl⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩)
          · omega
          · omega
          · rcases h with rfl | ⟨rfl, rfl⟩
            · exact hsub.2.mpr (Or.inl (by omega))
            · exact hsub.2.mpr (Or.inr ⟨by omega, rfl⟩)
      · have hx₁_sq : (4 : ℚ) ≤ (x₁ : ℚ) ^ 2 := by
          have h2 : x₁ ≤ -2 ∨ 2 ≤ x₁ := by omega
          have hZ : (4 : ℤ) ≤ x₁ ^ 2 := by rcases h2 with h | h <;> nlinarith
          exact_mod_cast hZ
        have hlt_coeff := one_quarter_lt_radicand_sub_sq_mul_gammaCoeff_sq hd_pos hd_eq hr_gt hr_le
        have hgt1 : 1 < unaryTraceForm (formA1 θ n r) ((x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ) := by
          rw [unaryTraceForm_formA1_int hmin hgen]
          nlinarith [sq_nonneg ((x₀ : ℚ) + (x₁ : ℚ) * (d : ℚ) * gammaCoeff n r)]
        refine ⟨hgt1.le, ⟨fun heq => absurd heq hgt1.ne', ?_⟩⟩
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega

/-- The minimum of the unary form `formA1 θ n r` over $\mathcal{O}_K \setminus \{0\}$ is $1$. -/
theorem unaryMin_formA1 {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) :
    unaryMin (formA1 θ n r) = 1 := by
  refine unaryMin_eq_of_le ⟨1, one_ne_zero, ?_⟩ fun x hx => ?_
  · have h1 : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ := by simp
    rw [h1, unaryTraceForm_formA1_int hmin hgen]
    simp
  · obtain ⟨x₀, x₁, rfl⟩ := exists_int_coords_of_mod_four_ne_one hmin hgen hd_sf (by omega) x
    have hne : x₀ ≠ 0 ∨ x₁ ≠ 0 := by
      by_contra h
      push Not at h
      exact hx ((int_coords_eq_zero_iff hmin x₀ x₁).mpr h)
    exact (unaryTraceForm_formA1_coords_dichotomy hmin hgen hd_pos hd_eq hr_gt hr_le x₀ x₁ hne).1

/-- The minimum of the unary form `formA2 θ n r` over $\mathcal{O}_K \setminus \{0\}$ is $1$. -/
theorem unaryMin_formA2 {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n) :
    unaryMin (formA2 θ n r) = 1 := by
  have htr : NumberField.IsTotallyReal K :=
    NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd_pos.le
  have hd4 : d % 4 ≠ 1 := by omega
  have h1 : unaryTraceForm (formA2 θ n r) 1 = 1 := by
    rw [unaryTraceForm_formA2_eq_conj hmin hgen hd_sf hd4, map_one]
    have h1' : (1 : 𝓞 K) = ((1 : ℤ) : 𝓞 K) + ((0 : ℤ) : 𝓞 K) * θ := by simp
    rw [h1', unaryTraceForm_formA1_int hmin hgen]
    simp
  refine unaryMin_eq_of_le ⟨1, one_ne_zero, h1⟩ fun x hx => ?_
  rw [unaryTraceForm_formA2_eq_conj hmin hgen hd_sf hd4,
    ← unaryMin_formA1 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le]
  refine unaryMin_le_of_ne_zero (formA1_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le) ?_
  intro h0
  apply hx
  have hinv := NumberField.ringOfIntegersQuadraticConj_involutive hmin hgen x
  rw [h0, map_zero] at hinv
  exact hinv.symm

/-- Complete characterization of membership in `minimalVectors (formA1 θ n r)`. -/
lemma mem_minimalVectors_formA1_iff {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (x : 𝓞 K) :
    x ∈ minimalVectors (formA1 θ n r) ↔
      x = 1 ∨ x = -1 ∨ x = (n : 𝓞 K) - θ ∨ x = -((n : 𝓞 K) - θ) ∨
        (r = -(n - 1) ∧ (x = ((n - 1 : ℤ) : 𝓞 K) - θ ∨ x = -(((n - 1 : ℤ) : 𝓞 K) - θ))) := by
  rw [mem_minimalVectors_iff, unaryMin_formA1 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le]
  obtain ⟨x₀, x₁, rfl⟩ := exists_int_coords_of_mod_four_ne_one hmin hgen hd_sf (by omega) x
  rw [coords_mem_candidates_iff hmin]
  by_cases h0 : x₀ = 0 ∧ x₁ = 0
  · have hzero : (x₀ : 𝓞 K) + (x₁ : 𝓞 K) * θ = 0 :=
      (int_coords_eq_zero_iff hmin x₀ x₁).mpr h0
    rw [hzero, unaryTraceForm_zero]
    rcases h0 with ⟨rfl, rfl⟩
    constructor
    · intro h; exact absurd h zero_ne_one
    · rintro (⟨_, h | h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
  · have hne : x₀ ≠ 0 ∨ x₁ ≠ 0 := by tauto
    exact (unaryTraceForm_formA1_coords_dichotomy hmin hgen hd_pos hd_eq hr_gt hr_le x₀ x₁ hne).2

/-- Complete characterization of membership in `minimalVectors (formA2 θ n r)`. -/
lemma mem_minimalVectors_formA2_iff {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (x : 𝓞 K) :
    x ∈ minimalVectors (formA2 θ n r) ↔
      x = 1 ∨ x = -1 ∨ x = (n : 𝓞 K) + θ ∨ x = -((n : 𝓞 K) + θ) ∨
        (r = -(n - 1) ∧ (x = ((n - 1 : ℤ) : 𝓞 K) + θ ∨ x = -(((n - 1 : ℤ) : 𝓞 K) + θ))) := by
  set σ := NumberField.ringOfIntegersQuadraticConj hmin hgen
  have hσθ : σ θ = -θ := NumberField.ringOfIntegersQuadraticConj_gen hmin hgen
  have hσ_mem : x ∈ minimalVectors (formA2 θ n r) ↔ σ x ∈ minimalVectors (formA1 θ n r) := by
    rw [mem_minimalVectors_iff, mem_minimalVectors_iff,
      unaryTraceForm_formA2_eq_conj hmin hgen hd_sf (by omega),
      unaryMin_formA2 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le,
      unaryMin_formA1 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le]
  have hσ_eq : ∀ y : 𝓞 K, σ x = y ↔ x = σ y := fun y =>
    ⟨fun h => by rw [← NumberField.ringOfIntegersQuadraticConj_involutive hmin hgen x, h],
      fun h => by rw [h, NumberField.ringOfIntegersQuadraticConj_involutive hmin hgen]⟩
  have hσ_1 : σ 1 = 1 := map_one σ
  have hσ_neg1 : σ (-1) = -1 := by rw [map_neg, map_one]
  have hσ_nsub : σ ((n : 𝓞 K) - θ) = (n : 𝓞 K) + θ := by
    rw [map_sub, map_intCast, hσθ, sub_neg_eq_add]
  have hσ_neg_nsub : σ (-((n : 𝓞 K) - θ)) = -((n : 𝓞 K) + θ) := by
    rw [map_neg, hσ_nsub]
  have hσ_n1sub : σ (((n - 1 : ℤ) : 𝓞 K) - θ) = ((n - 1 : ℤ) : 𝓞 K) + θ := by
    rw [map_sub, map_intCast, hσθ, sub_neg_eq_add]
  have hσ_neg_n1sub : σ (-(((n - 1 : ℤ) : 𝓞 K) - θ)) = -(((n - 1 : ℤ) : 𝓞 K) + θ) := by
    rw [map_neg, hσ_n1sub]
  rw [hσ_mem, mem_minimalVectors_formA1_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le,
    hσ_eq 1, hσ_eq (-1), hσ_eq ((n : 𝓞 K) - θ), hσ_eq (-((n : 𝓞 K) - θ)),
    hσ_eq (((n - 1 : ℤ) : 𝓞 K) - θ), hσ_eq (-(((n - 1 : ℤ) : 𝓞 K) - θ)),
    hσ_1, hσ_neg1, hσ_nsub, hσ_neg_nsub, hσ_n1sub, hσ_neg_n1sub]

/-- Exact set of minimal vectors of `formA1 θ n r` when $r > -(n - 1)$. -/
theorem minimalVectors_formA1_of_gt {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr : -(n - 1) < r) :
    minimalVectors (formA1 θ n r) =
      {x : 𝓞 K | x = 1 ∨ x = -1 ∨ x = (n : 𝓞 K) - θ ∨ x = -((n : 𝓞 K) - θ)} := by
  ext x
  rw [mem_minimalVectors_formA1_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le,
    Set.mem_ofPred_eq]
  have hne : r ≠ 1 - n := by omega
  simp [hne]

/-- Exact set of minimal vectors of `formA1 θ n r` when $r = -(n - 1)$. -/
theorem minimalVectors_formA1_of_eq {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr : r = -(n - 1)) :
    minimalVectors (formA1 θ n r) =
      {x : 𝓞 K | x = 1 ∨ x = -1 ∨ x = (n : 𝓞 K) - θ ∨ x = -((n : 𝓞 K) - θ) ∨
        x = ((n - 1 : ℤ) : 𝓞 K) - θ ∨ x = -(((n - 1 : ℤ) : 𝓞 K) - θ)} := by
  ext x
  rw [mem_minimalVectors_formA1_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le,
    Set.mem_ofPred_eq, hr]
  simp

/-- Exact set of minimal vectors of `formA2 θ n r` when $r > -(n - 1)$. -/
theorem minimalVectors_formA2_of_gt {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr : -(n - 1) < r) :
    minimalVectors (formA2 θ n r) =
      {x : 𝓞 K | x = 1 ∨ x = -1 ∨ x = (n : 𝓞 K) + θ ∨ x = -((n : 𝓞 K) + θ)} := by
  ext x
  rw [mem_minimalVectors_formA2_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le,
    Set.mem_ofPred_eq]
  have hne : r ≠ 1 - n := by omega
  simp [hne]

/-- Exact set of minimal vectors of `formA2 θ n r` when $r = -(n - 1)$. -/
theorem minimalVectors_formA2_of_eq {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr : r = -(n - 1)) :
    minimalVectors (formA2 θ n r) =
      {x : 𝓞 K | x = 1 ∨ x = -1 ∨ x = (n : 𝓞 K) + θ ∨ x = -((n : 𝓞 K) + θ) ∨
        x = ((n - 1 : ℤ) : 𝓞 K) + θ ∨ x = -(((n - 1 : ℤ) : 𝓞 K) + θ)} := by
  ext x
  rw [mem_minimalVectors_formA2_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le,
    Set.mem_ofPred_eq, hr]
  simp

private lemma trace_mul_gen_mul_int_add_gen_sq {θ : 𝓞 K} {d : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (c₁ : ℚ) (n k : ℤ) :
    Algebra.trace ℚ K
        ((algebraMap ℚ K c₁ * (θ : K)) * (((n : 𝓞 K) + (k : 𝓞 K) * θ : 𝓞 K) : K) ^ 2) =
      4 * (n : ℚ) * (k : ℚ) * (d : ℚ) * c₁ := by
  have hθ2 : (θ : K) ^ 2 = (d : K) := by
    rw [NumberField.coe_gen_sq hmin, algebraMap_int_eq, eq_intCast]
  have hcoe : (((n : 𝓞 K) + (k : 𝓞 K) * θ : 𝓞 K) : K) = (n : K) + (k : K) * (θ : K) := by
    simp [RingOfIntegers.coe_eq_algebraMap]
  have hprod : (algebraMap ℚ K c₁ * (θ : K)) * ((n : K) + (k : K) * (θ : K)) ^ 2 =
      algebraMap ℚ K (2 * (n : ℚ) * (k : ℚ) * (d : ℚ) * c₁) +
        algebraMap ℚ K (c₁ * ((n : ℚ) ^ 2 + (k : ℚ) ^ 2 * (d : ℚ))) * (θ : K) := by
    simp only [eq_ratCast]
    push_cast
    linear_combination
      (2 * (c₁ : K) * (n : K) * (k : K) + (c₁ : K) * (k : K) ^ 2 * (θ : K)) * hθ2
  rw [hcoe, hprod, trace_ratCast_add_mul_gen hmin hgen]
  ring

private lemma isPerfectUnaryForm_of_one_and_vec_mem {a : K} {θ : 𝓞 K} {d n k : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hn_pos : 0 < n) (hk_ne : k ≠ 0) (ha : IsTotallyPositive a)
    (h1 : (1 : 𝓞 K) ∈ minimalVectors a)
    (h2 : (n : 𝓞 K) + (k : 𝓞 K) * θ ∈ minimalVectors a) :
    IsPerfectUnaryForm a := by
  have htr : NumberField.IsTotallyReal K :=
    NumberField.isTotallyReal_of_minpoly_eq_X_sq_sub_C_of_nonneg hmin hgen hd_pos.le
  rw [isPerfectUnaryForm_iff_trace_orthogonal_eq_zero ha]
  intro c hc
  obtain ⟨c₁, c₀, rfl⟩ := NumberField.exists_eq_add_mul_gen hmin hgen c
  have hc₀_eq := hc 1 h1
  simp only [RingOfIntegers.coe_eq_algebraMap, map_one, one_pow, mul_one] at hc₀_eq
  rw [trace_ratCast_add_mul_gen hmin hgen] at hc₀_eq
  have hc₀ : c₀ = 0 := by linarith
  subst hc₀
  simp only [map_zero, zero_add] at hc ⊢
  have hc₁_eq := hc ((n : 𝓞 K) + (k : 𝓞 K) * θ) h2
  rw [trace_mul_gen_mul_int_add_gen_sq hmin hgen c₁ n k] at hc₁_eq
  have hn_q : (n : ℚ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hk_q : (k : ℚ) ≠ 0 := by exact_mod_cast hk_ne
  have hd_q : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hprod_ne : 4 * (n : ℚ) * (k : ℚ) * (d : ℚ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn_q) hk_q) hd_q
  have hc₁ : c₁ = 0 := (mul_eq_zero.mp hc₁_eq).resolve_left hprod_ne
  subst hc₁
  simp

/-- The base form `formA1 θ n r` defines a perfect unary form (holding for all $-n < r \le n$
with $r \neq 1$, generalizing Lemma 2 of `main.tex`). -/
theorem formA1_isPerfectUnaryForm {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) :
    IsPerfectUnaryForm (formA1 θ n r) := by
  have hn_ge2 : 2 ≤ n := two_le_of_radicand_eq_sq_add hd_mod hd_eq hr_gt hr_le hr_ne_one
  have h1_mem : (1 : 𝓞 K) ∈ minimalVectors (formA1 θ n r) :=
    (mem_minimalVectors_formA1_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le 1).mpr
      (Or.inl rfl)
  have h2_mem : (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ ∈ minimalVectors (formA1 θ n r) := by
    have heq : (n : 𝓞 K) + ((-1 : ℤ) : 𝓞 K) * θ = (n : 𝓞 K) - θ := by push_cast; ring
    rw [heq]
    exact (mem_minimalVectors_formA1_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le
      ((n : 𝓞 K) - θ)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  exact isPerfectUnaryForm_of_one_and_vec_mem hmin hgen hd_pos (by omega) (by decide)
    (formA1_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le) h1_mem h2_mem

/-- The base form `formA2 θ n r` defines a perfect unary form (holding for all $-n < r \le n$
with $r \neq 1$, generalizing Lemma 2 of `main.tex`). -/
theorem formA2_isPerfectUnaryForm {θ : 𝓞 K} {d n r : ℤ} (hmin : minpoly ℤ θ = X ^ 2 - C d)
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) (hd_pos : 0 < d) (hd_sf : Squarefree d)
    (hd_mod : d % 4 = 2 ∨ d % 4 = 3) (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) :
    IsPerfectUnaryForm (formA2 θ n r) := by
  have hn_ge2 : 2 ≤ n := two_le_of_radicand_eq_sq_add hd_mod hd_eq hr_gt hr_le hr_ne_one
  have h1_mem : (1 : 𝓞 K) ∈ minimalVectors (formA2 θ n r) :=
    (mem_minimalVectors_formA2_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le 1).mpr
      (Or.inl rfl)
  have h2_mem : (n : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ ∈ minimalVectors (formA2 θ n r) := by
    have heq : (n : 𝓞 K) + ((1 : ℤ) : 𝓞 K) * θ = (n : 𝓞 K) + θ := by push_cast; ring
    rw [heq]
    exact (mem_minimalVectors_formA2_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le
      ((n : 𝓞 K) + θ)).mpr (Or.inr (Or.inr (Or.inl rfl)))
  exact isPerfectUnaryForm_of_one_and_vec_mem hmin hgen hd_pos (by omega) (by decide)
    (formA2_isTotallyPositive hmin hd_pos hd_eq hr_gt hr_le) h1_mem h2_mem

/-- The base forms `formA1 θ n r` and `formA2 θ n r` are normalized neighbouring perfect unary
forms. -/
theorem formA1_formA2_isNeighbouringForm {θ : 𝓞 K} {d n r : ℤ}
    (hmin : minpoly ℤ θ = X ^ 2 - C d) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hd_pos : 0 < d) (hd_sf : Squarefree d) (hd_mod : d % 4 = 2 ∨ d % 4 = 3)
    (hd_eq : d = n ^ 2 + r) (hr_gt : -n < r) (hr_le : r ≤ n)
    (hr_ne_one : r ≠ 1) :
    IsNeighbouringForm (formA1 θ n r) (formA2 θ n r) := by
  rw [isNeighbouringForm_iff]
  refine ⟨formA1_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_ne_one,
    formA2_isPerfectUnaryForm hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le hr_ne_one,
    formA1_ne_formA2 hmin hd_pos hd_eq hr_gt hr_le,
    ?_,
    ⟨1, ?_, ?_⟩⟩
  · rw [unaryMin_formA1 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le,
      unaryMin_formA2 hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le]
  · exact (mem_minimalVectors_formA1_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le 1).mpr
      (Or.inl rfl)
  · exact (mem_minimalVectors_formA2_iff hmin hgen hd_pos hd_sf hd_mod hd_eq hr_gt hr_le 1).mpr
      (Or.inl rfl)

end MinimalVectorsAndPerfection

end Papers.arxiv_2404_01538
