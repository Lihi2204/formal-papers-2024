module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.PolynomialHull.DegreeHull
public import PaperLib.Analysis.Complex.PolynomialHull.DegreeOne
public import PaperLib.Analysis.Complex.PolynomialHull.Stolzenberg
public import Papers.arxiv_2403_14529.TorusKnotGeometry

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Section 2: Results in $\mathbb{C}^2$

Formalization of Section 2 of Marko Slapar, *"Polynomial convexity with degree bounds"*
(`arXiv:2403.14529v1`): quadratic polynomial convexity of compact subsets of $\mathbb{R}^2 \subset
\mathbb{C}^2$, sharp degree $p + q$ polynomial convexity of $(p, -q)$-torus knots in
$S^1 \times S^1 \subset \mathbb{C}^2$, and explicit degree-$2$ level-set avoidance for $K_2, K_3,
K_4$ witnessing $(0, 0) \notin \mathcal{P}^g_2(K_p)$ while $(0, 0) \in \mathcal{P}_2(K_p)$.

## Main declarations

* `Papers.arxiv_2403_14529.exists_deg_two_sep_of_compact_realPlane`: Proposition 5
  (`main.tex:225`) — for any compact $K \subseteq \mathbb{R}^2 \subseteq \mathbb{C}^2$ and
  $z_0 \notin K$, there exists a polynomial $P$ of total degree $2$ with $P(z_0) = 1$ and
  $\|P\|_K < 1$.
* `Papers.arxiv_2403_14529.polyHullDeg_two_eq_self_of_compact_realPlane`:
  $K = \mathcal{P}(K) = \mathcal{P}_2(K)$ for compact $K \subseteq \mathbb{R}^2 \subseteq
  \mathbb{C}^2$.
* `Papers.arxiv_2403_14529.torusKnot_degree_lower_bound`,
  `Papers.arxiv_2403_14529.polyHullDeg_torusKnot_eq_self`,
  `Papers.arxiv_2403_14529.torusKnot_strict_ssubset_polyHullDeg`: Proposition 6 (`main.tex:261`) —
  sharp degree bound $p + q$ for $(p, -q)$-torus knots ($1 \le p, 1 \le q, \gcd(p, q) = 1$).
* `Papers.arxiv_2403_14529.torusKnot_two_levelSet_disjoint`,
  `Papers.arxiv_2403_14529.torusKnot_three_levelSet_disjoint`,
  `Papers.arxiv_2403_14529.torusKnot_four_levelSet_disjoint`,
  `Papers.arxiv_2403_14529.zero_notMem_geomPolyHullDeg_two_torusKnot_two`,
  `Papers.arxiv_2403_14529.zero_notMem_geomPolyHullDeg_two_torusKnot_three`,
  `Papers.arxiv_2403_14529.zero_notMem_geomPolyHullDeg_two_torusKnot_four`: Example 7
  (`main.tex:289`) — quadratic level-set avoidance and $(0, 0) \notin \mathcal{P}^g_2(K_p)$ for
  $p = 2, 3, 4$, demonstrating strict inclusion
  $\mathcal{P}^g_2(K_p) \subsetneq \mathcal{P}_2(K_p)$.

## Source correspondence

In `main.tex` (Section 2, `arXiv:2403.14529v1`):
* Proposition 5 (`main.tex:225–228`):
  `Papers.arxiv_2403_14529.exists_deg_two_sep_of_compact_realPlane`,
  `Papers.arxiv_2403_14529.polyHullDeg_two_eq_self_of_compact_realPlane`.
* Proposition 6 (`main.tex:261–265`): `Papers.arxiv_2403_14529.torusKnot_degree_lower_bound`,
  `Papers.arxiv_2403_14529.polyHullDeg_torusKnot_eq_self`,
  `Papers.arxiv_2403_14529.torusKnot_strict_ssubset_polyHullDeg`.
* Example 7 (`main.tex:289–298`): `Papers.arxiv_2403_14529.torusKnot_two_levelSet_disjoint`,
  `Papers.arxiv_2403_14529.torusKnot_three_levelSet_disjoint`,
  `Papers.arxiv_2403_14529.torusKnot_four_levelSet_disjoint`,
  `Papers.arxiv_2403_14529.zero_notMem_geomPolyHullDeg_two_torusKnot_two`,
  `Papers.arxiv_2403_14529.zero_notMem_geomPolyHullDeg_two_torusKnot_three`,
  `Papers.arxiv_2403_14529.zero_notMem_geomPolyHullDeg_two_torusKnot_four`,
  `Papers.arxiv_2403_14529.geomPolyHullDeg_two_ssubset_polyHullDeg_two_torusKnot`.

## Formalization Notes

None (following standard knot-theory convention, $\mathbb{N} = \{1, 2, \dots\}$ in Proposition 6 so
$1 \le p$ and $1 \le q$; for $p = 1, q = 0$, $K_{1,0} = S^1 \times \{1\}$ has polynomial hull
$\overline{\mathbb{D}} \times \{1\} \neq K_{1,0}$).
-/

public section

namespace Papers.arxiv_2403_14529

open Complex Metric MvPolynomial Set TorusKnot

/-- The totally real plane $\mathbb{R}^2 \subset \mathbb{C}^2$. -/
@[expose] def realPlane : Set (Fin 2 → ℂ) :=
  {z | ∀ i : Fin 2, (z i).im = 0}

theorem realPlane_def : realPlane = {z : Fin 2 → ℂ | ∀ i : Fin 2, (z i).im = 0} :=
  rfl

@[simp, grind =]
theorem mem_realPlane_iff {z : Fin 2 → ℂ} :
    z ∈ realPlane ↔ ∀ i : Fin 2, (z i).im = 0 :=
  Iff.rfl

/-- **Proposition 5** (`main.tex:225–228`): let $K \subseteq \mathbb{R}^2 \subseteq \mathbb{C}^2$
be compact. For every $z_0 \in \mathbb{C}^2 \setminus K$, there exists a polynomial
$P \in \mathbb{C}[z_0, z_1]$ of exact total degree $2$ such that $P(z_0) = 1$ and $|P(w)| < 1$ for
all $w \in K$ (so $\|P\|_K < 1$ when $K \neq \emptyset$). -/
theorem exists_deg_two_sep_of_compact_realPlane {K : Set (Fin 2 → ℂ)} (hK : IsCompact K)
    (hreal : K ⊆ realPlane) {z₀ : Fin 2 → ℂ} (hz₀ : z₀ ∉ K) :
    ∃ P : MvPolynomial (Fin 2) ℂ, P.totalDegree = 2 ∧ eval z₀ P = 1 ∧
      ∀ w ∈ K, ‖eval w P‖ < 1 := by
  let S : MvPolynomial (Fin 2) ℂ := ∑ i : Fin 2, (X i - C ((z₀ i).re : ℂ)) ^ 2
  have hS_real : ∀ w ∈ K, eval w S = ((∑ i : Fin 2, ((w i).re - (z₀ i).re) ^ 2 : ℝ) : ℂ) := by
    intro w hw
    simp only [S, map_sum, map_pow, map_sub, eval_X, eval_C, Complex.ofReal_sum,
      Complex.ofReal_pow, Complex.ofReal_sub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have him0 : (w i).im = 0 := hreal hw i
    have hw_eq : w i = ((w i).re : ℂ) := by
      apply Complex.ext <;> simp [him0]
    congr 2
  have hS_z₀ : eval z₀ S = ((-∑ i : Fin 2, (z₀ i).im ^ 2 : ℝ) : ℂ) := by
    simp only [S, map_sum, map_pow, map_sub, eval_X, eval_C, Complex.ofReal_neg,
      Complex.ofReal_sum, Complex.ofReal_pow, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    apply Complex.ext <;> simp [sq]
  set g : ℝ := ∑ i : Fin 2, (z₀ i).im ^ 2
  have hg_nn : 0 ≤ g := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  set f : (Fin 2 → ℂ) → ℝ := fun w ↦ ∑ i : Fin 2, ((w i).re - (z₀ i).re) ^ 2
  obtain ⟨M, hM⟩ := hK.bddAbove_image (by fun_prop : Continuous f).continuousOn
  set ε : ℝ := (|M| + 1)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hεf : ∀ w ∈ K, ε * f w < 1 := fun w hw ↦ by
    have hle : f w ≤ |M| := (hM (mem_image_of_mem f hw)).trans (le_abs_self M)
    calc ε * f w ≤ ε * |M| := mul_le_mul_of_nonneg_left hle hε_pos.le
      _ < ε * (|M| + 1) := by gcongr; linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  set c : ℝ := (1 + ε * g)⁻¹
  have hc_pos : 0 < c := by positivity
  let P : MvPolynomial (Fin 2) ℂ := C (c : ℂ) * (1 - C (ε : ℂ) * S)
  have hP_z₀ : eval z₀ P = 1 := by
    simp only [P, map_mul, map_sub, map_one, eval_C, hS_z₀]
    have h1 : (1 : ℂ) - (ε : ℂ) * ((-g : ℝ) : ℂ) = ((1 + ε * g : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_mul, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  have hP_K : ∀ w ∈ K, ‖eval w P‖ < 1 := fun w hw ↦ by
    have hfw_nn : 0 ≤ f w := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpw : eval w P = ((c * (1 - ε * f w) : ℝ) : ℂ) := by
      simp only [P, map_mul, map_sub, map_one, eval_C, hS_real w hw]
      push_cast [f]; ring
    rw [hpw, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc_pos.le (by linarith [hεf w hw]))]
    have hlt_sum : 1 - ε * f w < 1 + ε * g := by
      by_contra! hge
      have hfw0 : f w = 0 := by nlinarith
      have hg0 : g = 0 := by nlinarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hfw0 hg0
      refine hz₀ ((funext fun i ↦ Complex.ext ?_ ?_ : w = z₀) ▸ hw)
      · simpa [sub_eq_zero] using hfw0 i (Finset.mem_univ i)
      · simpa [hreal hw i, eq_comm] using hg0 i (Finset.mem_univ i)
    calc c * (1 - ε * f w) < c * (1 + ε * g) := mul_lt_mul_of_pos_left hlt_sum hc_pos
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have hP_deg : P.totalDegree = 2 := by
    have hle : P.totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      have : (X i - C ((z₀ i).re : ℂ)).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
      omega
    refine le_antisymm hle ?_
    by_contra! hlt_deg
    have h1 : eval ![1, 0] P + eval ![-1, 0] P - 2 * eval 0 P = 0 := by
      have hdeg1 : P.totalDegree ≤ 1 := by omega
      have hsub : P.support ⊆ {0, Finsupp.single 0 1, Finsupp.single 1 1} := by
        intro m hm
        have hm_sum : m 0 + m 1 ≤ 1 := by
          have hs : m 0 + m 1 = m.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
          exact hs ▸ (MvPolynomial.le_totalDegree hm).trans hdeg1
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hm0 : m 0 = 0
        · by_cases hm1 : m 1 = 0
          · left; ext j; fin_cases j <;> assumption
          · right; right; ext j; fin_cases j <;> simp [hm0]; omega
        · right; left; ext j; fin_cases j <;> simp <;> omega
      have hev : ∀ w : Fin 2 → ℂ, eval w P =
          P.coeff 0 + P.coeff (Finsupp.single 0 1) * w 0 +
            P.coeff (Finsupp.single 1 1) * w 1 := fun w ↦ by
        rw [MvPolynomial.eval_eq']
        rw [Finset.sum_subset hsub (fun m _ hm ↦ by simp [MvPolynomial.notMem_support_iff.mp hm])]
        have h01 : (0 : Fin 2 →₀ ℕ) ∉ ({Finsupp.single 0 1, Finsupp.single 1 1} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h ↦ by have := Finsupp.ext_iff.mp h 0; simp at this,
            fun h ↦ by have := Finsupp.ext_iff.mp h 1; simp at this⟩
        have h12 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 1 1 := by
          intro h; have := Finsupp.ext_iff.mp h 0; simp at this
        rw [Finset.sum_insert h01, Finset.sum_pair h12]
        simp only [Fin.prod_univ_two, Finsupp.coe_zero, Pi.zero_apply, pow_zero, mul_one,
          Finsupp.single_eq_same]
        rw [Finsupp.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        ring
      rw [hev, hev, hev]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
      ring
    have h2 : eval ![1, 0] P + eval ![-1, 0] P - 2 * eval 0 P = ((-2 * c * ε : ℝ) : ℂ) := by
      simp only [P, S, Fin.sum_univ_two, map_mul, map_sub, map_add, map_pow, map_one,
        eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.zero_apply]
      push_cast
      ring
    rw [h2] at h1
    have hne : (-2 * c * ε : ℝ) ≠ 0 := by linarith [mul_pos hc_pos hε_pos]
    exact hne (Complex.ofReal_eq_zero.mp h1)
  exact ⟨P, hP_deg, hP_z₀, hP_K⟩

/-- **Proposition 5** (`main.tex:227`): for any compact subset $K \subseteq \mathbb{R}^2 \subseteq
\mathbb{C}^2$, $K = \mathcal{P}(K) = \mathcal{P}_2(K)$. -/
theorem polyHullDeg_two_eq_self_of_compact_realPlane {K : Set (Fin 2 → ℂ)} (hK : IsCompact K)
    (hreal : K ⊆ realPlane) :
    K = TauCeti.polynomialHull K ∧ TauCeti.polynomialHull K = polyHullDeg 2 K := by
  have hsub2 : polyHullDeg 2 K ⊆ K := by
    intro z₀ hz₀
    by_contra hz₀K
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp at hz₀
    obtain ⟨P, hP_deg, hP_z₀, hP_K⟩ := exists_deg_two_sep_of_compact_realPlane hK hreal hz₀K
    obtain ⟨w₀, hw₀, hmax⟩ :=
      hK.exists_isMaxOn hKne (MvPolynomial.continuous_eval P).norm.continuousOn
    have hle := hz₀ P (by exact_mod_cast hP_deg.le) ‖eval w₀ P‖ fun w hw ↦ hmax hw
    rw [hP_z₀, norm_one] at hle
    exact hle.not_gt (hP_K w₀ hw₀)
  have h2eq : polyHullDeg 2 K = K := Subset.antisymm hsub2 (subset_polyHullDeg 2 K)
  have htop_sub : TauCeti.polynomialHull K ⊆ polyHullDeg 2 K := by
    rw [← polyHullDeg_top]
    exact polyHullDeg_anti le_top K
  have htop_eq : TauCeti.polynomialHull K = K :=
    Subset.antisymm (htop_sub.trans hsub2) (TauCeti.subset_polynomialHull K)
  exact ⟨htop_eq.symm, htop_eq.trans h2eq.symm⟩

/-- **Proposition 6** (`main.tex:261–263`): for coprime positive integers $p, q \ge 1$, every
polynomial $P \in \mathbb{C}[z_0, z_1]$ with $P(0, 0) = 1$ and $\|P\|_{K_{p,-q}} < 1$ has total
degree at least $p + q$. -/
theorem torusKnot_degree_lower_bound {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    {P : MvPolynomial (Fin 2) ℂ} (hP0 : eval 0 P = 1)
    (hPK : ∀ z ∈ torusKnot p q, ‖eval z P‖ < 1) :
    p + q ≤ P.totalDegree :=
  add_le_totalDegree_of_eval_zero_eq_one hp hq hcop hP0 hPK

/-- **Proposition 6** (`main.tex:263`): for coprime positive integers $p, q \ge 1$, the
$(p, -q)$-torus knot $K_{p,-q}$ is $(p + q)$-polynomially convex:
$\mathcal{P}_{p+q}(K_{p,-q}) = K_{p,-q}$. -/
theorem polyHullDeg_torusKnot_eq_self {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) :
    polyHullDeg ((p + q : ℕ) : ℕ∞) (torusKnot p q) = torusKnot p q := by
  refine Subset.antisymm (fun z hz ↦ ?_) (subset_polyHullDeg _ _)
  have h1_le : (1 : ℕ∞) ≤ ((p + q : ℕ) : ℕ∞) := Nat.cast_le.mpr (by omega)
  have hz0 : ‖z 0‖ ≤ 1 := by
    have hX0_deg : ((X 0 : MvPolynomial (Fin 2) ℂ).totalDegree : ℕ∞) ≤ (p + q : ℕ) := by
      simpa using h1_le
    simpa using hz (X 0) hX0_deg 1 fun w hw ↦ by
      simpa using (norm_coord_eq_one_of_mem_torusKnot hw 0).le
  have hz1 : ‖z 1‖ ≤ 1 := by
    have hX1_deg : ((X 1 : MvPolynomial (Fin 2) ℂ).totalDegree : ℕ∞) ≤ (p + q : ℕ) := by
      simpa using h1_le
    simpa using hz (X 1) hX1_deg 1 fun w hw ↦ by
      simpa using (norm_coord_eq_one_of_mem_torusKnot hw 1).le
  let Q : MvPolynomial (Fin 2) ℂ := X 0 ^ q * X 1 ^ p - 1
  have hQ_deg : (Q.totalDegree : ℕ∞) ≤ (p + q : ℕ) := by
    refine Nat.cast_le.mpr ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp)))
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [Nat.add_comm]
  have hQ_K : ∀ w ∈ torusKnot p q, ‖eval w Q‖ ≤ 0 := fun w hw ↦ by
    obtain ⟨θ, -, hw0, hw1⟩ := mem_torusKnot_iff.mp hw
    have heval : eval w Q = 0 := by
      simp only [Q, map_sub, map_mul, map_pow, eval_X, map_one, hw0, hw1, ← Complex.exp_nat_mul,
        ← Complex.exp_add]
      have harg : (q : ℂ) * ((p : ℂ) * θ * I) + (p : ℂ) * (-(q : ℂ) * θ * I) = 0 := by ring
      rw [harg, Complex.exp_zero, sub_self]
    simp [heval]
  have hQ_z : eval z Q = 0 := norm_le_zero_iff.mp (hz Q hQ_deg 0 hQ_K)
  have hpow : z 0 ^ q * z 1 ^ p = 1 := sub_eq_zero.mp (by simpa [Q] using hQ_z)
  have hz_eq : ![z 0, z 1] = z := by
    ext i; fin_cases i <;> rfl
  exact hz_eq ▸ mem_torusKnot_of_pow_mul_pow_eq_one hp hq hcop hz0 hz1 hpow

/-- For coprime positive integers $p, q \ge 1$ and any $d < p + q$, the origin $(0, 0)$ lies in
$\mathcal{P}_d(K_{p,-q}) \setminus K_{p,-q}$. -/
theorem zero_mem_polyHullDeg_torusKnot_of_lt {p q d : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hd : d < p + q) :
    (0 : Fin 2 → ℂ) ∈ polyHullDeg (d : ℕ∞) (torusKnot p q) := by
  intro P hP c hc
  have hc0 : 0 ≤ c := by
    obtain ⟨w, hw⟩ := nonempty_torusKnot p q
    exact (norm_nonneg _).trans (hc w hw)
  by_contra! hlt
  have hP0_ne : eval 0 P ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hlt; linarith
  set s := ‖eval 0 P‖
  have hs_pos : 0 < s := norm_pos_iff.mpr hP0_ne
  let Q : MvPolynomial (Fin 2) ℂ := C (eval 0 P)⁻¹ * P
  have hQ0 : eval 0 Q = 1 := by
    rw [show eval 0 Q = (eval 0 P)⁻¹ * eval 0 P by simp [Q], inv_mul_cancel₀ hP0_ne]
  have hQK : ∀ z ∈ torusKnot p q, ‖eval z Q‖ < 1 := fun z hz ↦ by
    simp only [Q, map_mul, eval_C, norm_mul, norm_inv]
    rw [inv_mul_lt_iff₀ hs_pos, mul_one]
    exact (hc z hz).trans_lt hlt
  have hdeg_ge : p + q ≤ Q.totalDegree :=
    add_le_totalDegree_of_eval_zero_eq_one hp hq hcop hQ0 hQK
  have hQ_le : Q.totalDegree ≤ d := by
    have hP' : P.totalDegree ≤ d := by exact_mod_cast hP
    exact ((MvPolynomial.totalDegree_mul _ _).trans (by simp)).trans hP'
  omega

/-- **Proposition 6** (`main.tex:263–264`): for coprime positive integers $p, q \ge 1$ and any
$d < p + q$, $\mathcal{P}_d(K_{p,-q})$ strictly contains $K_{p,-q}$. -/
theorem torusKnot_strict_ssubset_polyHullDeg {p q d : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) (hd : d < p + q) :
    torusKnot p q ⊂ polyHullDeg (d : ℕ∞) (torusKnot p q) :=
  (subset_polyHullDeg (d : ℕ∞) (torusKnot p q)).ssubset_of_ne fun heq ↦
    zero_notMem_torusKnot p q (heq ▸ zero_mem_polyHullDeg_torusKnot_of_lt hp hq hcop hd)

/-! ### Example 7: Quadratic Level-Set Avoidance for $K_2, K_3, K_4$ -/

/-- **Example 7, bullet 1** (`main.tex:293`): for
$H_\lambda = \{(z, w) : zw - z - w = \lambda\}$, $(0, 0) \in H_0$ and $K_2 \cap H_\lambda =
\emptyset$ for all $\lambda \in [0, \infty)$. -/
theorem torusKnot_two_levelSet_disjoint :
    (0 : Fin 2 → ℂ) ∈ {z : Fin 2 → ℂ | z 0 * z 1 - z 0 - z 1 = 0} ∧
      ∀ r : ℝ, 0 ≤ r → torusKnot 2 1 ∩ {z | z 0 * z 1 - z 0 - z 1 = (r : ℂ)} = ∅ :=
  ⟨by simp, fun r hr ↦ eq_empty_iff_forall_notMem.mpr fun z ⟨hzK, hzH⟩ ↦
    torusKnot_two_avoid hzK hr hzH⟩

/-- **Example 7, bullet 2** (`main.tex:294`): for
$H_\lambda = \{(z, w) : -2zw + z - 2w = \lambda\}$, $(0, 0) \in H_0$ and $K_3 \cap H_\lambda =
\emptyset$ for all $\lambda \in [0, \infty)$. -/
theorem torusKnot_three_levelSet_disjoint :
    (0 : Fin 2 → ℂ) ∈ {z : Fin 2 → ℂ | -2 * z 0 * z 1 + z 0 - 2 * z 1 = 0} ∧
      ∀ r : ℝ, 0 ≤ r → torusKnot 3 1 ∩ {z | -2 * z 0 * z 1 + z 0 - 2 * z 1 = (r : ℂ)} = ∅ :=
  ⟨by simp, fun r hr ↦ eq_empty_iff_forall_notMem.mpr fun z ⟨hzK, hzH⟩ ↦
    torusKnot_three_avoid hzK hr hzH⟩

/-- **Example 7, bullet 3** (`main.tex:295`): for
$H_\lambda = \{(z, w) : 3zw - 3z - 5w = \lambda\}$, $(0, 0) \in H_0$ and $K_4 \cap H_\lambda =
\emptyset$ for all $\lambda \in [0, \infty)$. -/
theorem torusKnot_four_levelSet_disjoint :
    (0 : Fin 2 → ℂ) ∈ {z : Fin 2 → ℂ | 3 * z 0 * z 1 - 3 * z 0 - 5 * z 1 = 0} ∧
      ∀ r : ℝ, 0 ≤ r → torusKnot 4 1 ∩ {z | 3 * z 0 * z 1 - 3 * z 0 - 5 * z 1 = (r : ℂ)} = ∅ :=
  ⟨by simp, fun r hr ↦ eq_empty_iff_forall_notMem.mpr fun z ⟨hzK, hzH⟩ ↦
    torusKnot_four_avoid hzK hr hzH⟩

private lemma totalDegree_mul_X0_X1_le :
    (X (0 : Fin 2) * X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ).totalDegree ≤ 2 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

/-- **Example 7** (`main.tex:297`): $(0, 0) \notin \mathcal{P}^g_2(K_2)$. -/
theorem zero_notMem_geomPolyHullDeg_two_torusKnot_two :
    (0 : Fin 2 → ℂ) ∉ geomPolyHullDeg 2 (torusKnot 2 1) := by
  intro hz
  let P : MvPolynomial (Fin 2) ℂ := X 0 * X 1 - X 0 - X 1
  have hP_deg : (P.totalDegree : ℕ∞) ≤ 2 := by
    refine Nat.cast_le.mpr ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (by simp)))
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le totalDegree_mul_X0_X1_le (by simp))
  obtain ⟨r, hr0, z, hzP, hzK⟩ := hz P hP_deg (by simp [P])
  exact torusKnot_two_avoid hzK hr0 (by simpa [P] using hzP)

/-- **Example 7** (`main.tex:297`): $(0, 0) \notin \mathcal{P}^g_2(K_3)$. -/
theorem zero_notMem_geomPolyHullDeg_two_torusKnot_three :
    (0 : Fin 2 → ℂ) ∉ geomPolyHullDeg 2 (torusKnot 3 1) := by
  intro hz
  let P : MvPolynomial (Fin 2) ℂ := C (-2) * (X 0 * X 1) + X 0 - C 2 * X 1
  have hP_deg : (P.totalDegree : ℕ∞) ≤ 2 := by
    refine Nat.cast_le.mpr ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_))
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using totalDegree_mul_X0_X1_le)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  obtain ⟨r, hr0, z, hzP, hzK⟩ := hz P hP_deg (by simp [P])
  have hzP' : -2 * z 0 * z 1 + z 0 - 2 * z 1 = (r : ℂ) := by
    have : (-2 : ℂ) * (z 0 * z 1) + z 0 - 2 * z 1 = (r : ℂ) := by simpa [P] using hzP
    linear_combination this
  exact torusKnot_three_avoid hzK hr0 hzP'

/-- **Example 7** (`main.tex:297`): $(0, 0) \notin \mathcal{P}^g_2(K_4)$. -/
theorem zero_notMem_geomPolyHullDeg_two_torusKnot_four :
    (0 : Fin 2 → ℂ) ∉ geomPolyHullDeg 2 (torusKnot 4 1) := by
  intro hz
  let P : MvPolynomial (Fin 2) ℂ := C 3 * (X 0 * X 1) - C 3 * X 0 - C 5 * X 1
  have hP_deg : (P.totalDegree : ℕ∞) ≤ 2 := by
    refine Nat.cast_le.mpr ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_))
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simpa using totalDegree_mul_X0_X1_le)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  obtain ⟨r, hr0, z, hzP, hzK⟩ := hz P hP_deg (by simp [P])
  have hzP' : 3 * z 0 * z 1 - 3 * z 0 - 5 * z 1 = (r : ℂ) := by
    have : (3 : ℂ) * (z 0 * z 1) - 3 * z 0 - 5 * z 1 = (r : ℂ) := by simpa [P] using hzP
    linear_combination this
  exact torusKnot_four_avoid hzK hr0 hzP'

/-- Strict inclusion witness (`main.tex:207` & Example 7): for $K_2 = K_{2,-1}$,
$\mathcal{P}^g_2(K_2) \subsetneq \mathcal{P}_2(K_2)$, since $(0, 0) \in \mathcal{P}_2(K_2)$ by
Proposition 6 ($2 < 2 + 1$) whereas $(0, 0) \notin \mathcal{P}^g_2(K_2)$ by Example 7. -/
theorem geomPolyHullDeg_two_ssubset_polyHullDeg_two_torusKnot :
    geomPolyHullDeg 2 (torusKnot 2 1) ⊂ polyHullDeg 2 (torusKnot 2 1) :=
  have hmem : (0 : Fin 2 → ℂ) ∈ polyHullDeg ((2 : ℕ) : ℕ∞) (torusKnot 2 1) :=
    zero_mem_polyHullDeg_torusKnot_of_lt (by omega) (by omega) (by decide) (by omega)
  (geomPolyHullDeg_subset_polyHullDeg 2 (torusKnot 2 1)).ssubset_of_ne fun heq ↦
    zero_notMem_geomPolyHullDeg_two_torusKnot_two (heq.symm ▸ hmem)

end Papers.arxiv_2403_14529
