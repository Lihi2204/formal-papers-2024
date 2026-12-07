module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhao-Rong Lai, Xiaotian Wu, Liangda Fang, Ziliang Chen, and Cheng Li,
   "De-singularity Subgradient for the $q$-th-Powered $\ell_p$-Norm Weber Location Problem",
   arXiv:2412.15546 (v2), https://arxiv.org/abs/2412.15546.
   Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_15546.NonLipschitzGradient
public import Papers.arxiv_2412_15546.NonsingularWeiszfeld
public import Papers.arxiv_2412_15546.SingularDescent

/-!
# Source Statement Discrepancies and Intended-Domain Non-Vacuity Witnesses

Explicit counterexamples on `EuclideanSpace ℝ (Fin d)` verifying the four statement discrepancies
documented for `arXiv:2412.15546v2`, together with joint intended-domain non-vacuity witnesses for
the standing problem hypotheses in both the smooth ($1 < q \le p < 2$) and nonsmooth
($q = 1 < p < 2$) regimes.

## Main declarations

- `Papers.arxiv_2412_15546.exists_unitWeight_counterexample_desingDir_one_one`: five-point
  non-collinear unit-weight counterexample in $\mathbb{R}^2$ at $p = q = 1$ where
  `-desingDir 1 1` strictly increases `weberCost 1 1` for every positive step size.
- `Papers.arxiv_2412_15546.exists_counterexample_lemma6_limit`: three-point non-collinear
  counterexample in $\mathbb{R}^2$ with $p = 3 / 2$, $q = 1$, and a non-data singular point
  $z \in \mathcal{S}_p \setminus \mathrm{range}(x)$ where `weiszfeldOp` fails to converge to $z$.
- `Papers.arxiv_2412_15546.exists_infinite_levelSet_counterexample_dim2`,
  `Papers.arxiv_2412_15546.exists_infinite_singular_levelSet_counterexample_dim3`: non-collinear
  counterexamples showing that level sets $\{y \mid C_{p,q}(y) = a\}$ (in $\mathbb{R}^2$) and
  their intersections with $\mathcal{S}_p$ (in $\mathbb{R}^3$) can be infinite for $1 < p < 2$.
- `Papers.arxiv_2412_15546.weberGrad_single_origin_diag_diff_tendsto_zero_of_q_one`:
  verification that the gradient difference quotient along the diagonal ray at $q = 1$ vanishes
  identically for $\varepsilon > 0$ and tends to $0$ rather than $+\infty$ as
  $\varepsilon \to 0^+$.
- `Papers.arxiv_2412_15546.intendedDomain_nonvacuity_witness_one_lt_q`,
  `Papers.arxiv_2412_15546.intendedDomain_nonvacuity_witness_q_eq_one`: joint non-vacuity
  witnesses showing that all standing assumptions hold simultaneously with strict convexity, unique
  global minimizers, non-minimal singular points, and strict backtracking descent steps.

## Source correspondence

- `arXiv:2412.15546v2` (`AAAI_qppnwaws.tex`):
  - Section 3.2 & Supplementary Section B.4:
    `exists_unitWeight_counterexample_desingDir_one_one`.
  - Section 3.3 & Supplementary Section B.5: `exists_counterexample_lemma6_limit`.
  - Section 3.3 & Supplementary Section B.7:
    `exists_infinite_levelSet_counterexample_dim2`,
    `exists_infinite_singular_levelSet_counterexample_dim3`.
  - Section 3.3:
    `weberGrad_single_origin_diag_diff_tendsto_zero_of_q_one`.

## Formalization Notes

- For $p = q = 1$, Eq. (11) sets $\mathscr{D}_{1,1}(y) =
  \nabla D_{1,1}(y)$, which can fail to define a descent direction even with unit weights
  (`exists_unitWeight_counterexample_desingDir_one_one`).
- Lemma 6 (`\label{lem:contintheorem}`, Eq. (12)) asserts $\mathbf{T}_{p,q}(y) \to z$ for every
  $z \in \mathcal{S}_p$; at $z \in \mathcal{S}_p \setminus \mathrm{range}(x)$ with
  $V_t(z) = \emptyset$ on some coordinate $t$, the $t$-th coordinate converges to
  $(\mathbf{T}_{p,q}(z))^{(t)}$ rather than $z^{(t)}$ (`exists_counterexample_lemma6_limit`).
- Supplementary Section B.7 (`\label{sm_lem:limitfini}`, lines 1476--1499) claims that every
  level set $\mathcal{C}_a = \{y \mid C_{p,q}(y) = a\}$ (and hence
  $\mathcal{S}_p \cap \mathcal{C}_a$) is finite of cardinality at most $d + 1$ for $1 < p < 2$;
  both sets are uncountably infinite for levels $a$ above the minimum when $d \ge 2$ and $d \ge 3$,
  respectively (`exists_infinite_levelSet_counterexample_dim2`,
  `exists_infinite_singular_levelSet_counterexample_dim3`).
- Section 3.3 (`\label{eqn:counter}`, line 946) asserts that the diagonal gradient difference
  quotient diverges to $+\infty$ as $\varepsilon \to 0^+$ for all $q < 2$, whereas at $q = 1$ the
  factor $2 - 2^{2-q}$ vanishes and the quotient is identically $0$
  (`weberGrad_single_origin_diag_diff_tendsto_zero_of_q_one`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2412_15546

/-! ### Geometric and Algebraic Helpers -/

section Helpers

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun t ↦ if t = 0 then a else b

@[simp]
private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := by rfl

@[simp]
private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := by
  simp [vec2]

private lemma vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := by
  ext t; fin_cases t <;> simp

private lemma vec2_smul (r a b : ℝ) : r • vec2 a b = vec2 (r * a) (r * b) := by
  ext t; fin_cases t <;> simp

private lemma lpNorm_three_halves_vec2 (a b : ℝ) :
    lpNorm (3 / 2) (vec2 a b) = (|a| ^ (3 / 2 : ℝ) + |b| ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
  rw [lpNorm_eq_sum (by norm_num), Fin.sum_univ_two]
  norm_num

private def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun t ↦ if t = 0 then a else if t = 1 then b else c

@[simp]
private lemma vec3_zero (a b c : ℝ) : vec3 a b c 0 = a := by rfl

@[simp]
private lemma vec3_one (a b c : ℝ) : vec3 a b c 1 = b := by
  simp [vec3]

@[simp]
private lemma vec3_two (a b c : ℝ) : vec3 a b c 2 = c := by
  simp [vec3]

private lemma not_collinear_of_det_ne_zero {m d : ℕ} {x : Fin m → EuclideanSpace ℝ (Fin d)}
    (i j k : Fin m) (t₀ t₁ : Fin d)
    (hdet : (x j t₀ - x i t₀) * (x k t₁ - x i t₁) -
      (x j t₁ - x i t₁) * (x k t₀ - x i t₀) ≠ 0) :
    ¬ Collinear ℝ (Set.range x) := by
  intro hcol
  obtain ⟨p₀, v, hv⟩ := (collinear_iff_exists_forall_eq_smul_vadd (Set.range x)).1 hcol
  obtain ⟨ri, hri⟩ := hv (x i) ⟨i, rfl⟩
  obtain ⟨rj, hrj⟩ := hv (x j) ⟨j, rfl⟩
  obtain ⟨rk, hrk⟩ := hv (x k) ⟨k, rfl⟩
  apply hdet
  have hi0 : x i t₀ = ri * v t₀ + p₀ t₀ := by rw [hri]; simp [vadd_eq_add]
  have hj0 : x j t₀ = rj * v t₀ + p₀ t₀ := by rw [hrj]; simp [vadd_eq_add]
  have hk0 : x k t₀ = rk * v t₀ + p₀ t₀ := by rw [hrk]; simp [vadd_eq_add]
  have hi1 : x i t₁ = ri * v t₁ + p₀ t₁ := by rw [hri]; simp [vadd_eq_add]
  have hj1 : x j t₁ = rj * v t₁ + p₀ t₁ := by rw [hrj]; simp [vadd_eq_add]
  have hk1 : x k t₁ = rk * v t₁ + p₀ t₁ := by rw [hrk]; simp [vadd_eq_add]
  rw [hi0, hj0, hk0, hi1, hj1, hk1]
  ring

private lemma rpow_three_halves_self {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    lpNorm (3 / 2) v ^ (3 / 2 : ℝ) = ∑ t : Fin d, |v t| ^ (3 / 2 : ℝ) := by
  rw [lpNorm_eq_sum (by norm_num), ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ by positivity),
    show (1 / (3 / 2 : ℝ)) * (3 / 2) = 1 by norm_num, Real.rpow_one]

private def triangleX : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
  if i = 0 then vec2 0 0 else if i = 1 then vec2 1 0 else vec2 0 1

private lemma triangle_inj : Function.Injective triangleX := by
  intro i j hij
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
  fin_cases i <;> fin_cases j <;> simp [triangleX] at h0 h1 ⊢

private lemma triangle_not_collinear : ¬ Collinear ℝ (Set.range triangleX) :=
  not_collinear_of_det_ne_zero 0 1 2 0 1 (by simp [triangleX])

private lemma lpNorm_three_halves_vec2_unit10 :
    lpNorm (3 / 2) (vec2 0 0 - vec2 1 0) = 1 := by
  rw [lpNorm_eq_sum (by norm_num), Fin.sum_univ_two]; simp [vec2]

private lemma lpNorm_three_halves_vec2_unit01 :
    lpNorm (3 / 2) (vec2 0 0 - vec2 0 1) = 1 := by
  rw [lpNorm_eq_sum (by norm_num), Fin.sum_univ_two]; simp [vec2]

private lemma rpow_three_halves_le_one_of_mem_Ioo {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    |s| ^ (3 / 2 : ℝ) ≤ 1 ∧ |s - 1| ^ (3 / 2 : ℝ) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [abs_of_pos hs.1]
    exact Real.rpow_le_one hs.1.le hs.2.le (by norm_num)
  · rw [abs_of_neg (sub_neg.2 hs.2), neg_sub]
    exact Real.rpow_le_one (sub_nonneg.2 hs.2.le) (by linarith [hs.1]) (by norm_num)

private lemma hundred_le_rpow_three_halves : (100 : ℝ) ≤ (100 : ℝ) ^ (3 / 2 : ℝ) := by
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 100) (by norm_num : (1 : ℝ) ≤ 3 / 2)

private lemma infinite_of_slice {d : ℕ} (g : ℝ → ℝ → EuclideanSpace ℝ (Fin d))
    (hg : ∀ s₁ t₁ s₂ t₂, g s₁ t₁ = g s₂ t₂ → s₁ = s₂) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hslice : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ t : ℝ, g s t ∈ S) : S.Infinite := by
  let φ : Ioo (0 : ℝ) 1 → EuclideanSpace ℝ (Fin d) := fun s ↦
    g s.1 (Classical.choose (hslice s.1 s.2))
  have hinf : Infinite (Ioo (0 : ℝ) 1) := (Set.Ioo_infinite zero_lt_one).to_subtype
  have hinj : Function.Injective φ := fun s₁ s₂ h ↦ Subtype.ext (hg _ _ _ _ h)
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨s, rfl⟩
  exact Classical.choose_spec (hslice s.1 s.2)

private lemma rpow_two_thirds_lt_of_sq_lt_cube {u b : ℝ} (hu : 0 ≤ u) (hb : 0 ≤ b)
    (hlt : u ^ 2 < b ^ 3) : u ^ (2 / 3 : ℝ) < b := by
  have h3 : (u ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < b ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu, show (2 / 3 : ℝ) * (3 : ℕ) = 2 by norm_num,
      Real.rpow_two]
    exact hlt
  exact lt_of_pow_lt_pow_left₀ 3 hb h3

end Helpers

/-! ### Erratum 1: Unit-Weight Counterexample to `thm:singmin` at `p = q = 1` -/

section Erratum1

/-- Five distinct non-collinear points in `ℝ^2` with unit weights `ξ = 1` and a non-minimal
singular point `y = 0` where moving along `-desingDir 1 1 x ξ y` strictly increases
`weberCost 1 1 x ξ` for every positive step size `lam > 0`. -/
theorem exists_unitWeight_counterexample_desingDir_one_one :
    ∃ (x : Fin 5 → EuclideanSpace ℝ (Fin 2)) (ξ : Fin 5 → ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      Function.Injective x ∧ ¬ Collinear ℝ (Set.range x) ∧
      (∀ i, ξ i = 1) ∧ (∀ i, 0 < ξ i) ∧ y ∈ singularSet x ∧
      ¬ IsMinOn (weberCost 1 1 x ξ) Set.univ y ∧
      ∀ lam : ℝ, 0 < lam →
        weberCost 1 1 x ξ y < weberCost 1 1 x ξ (y - lam • desingDir 1 1 x ξ y) := by
  let x : Fin 5 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then vec2 (-2) 0
    else if i = 1 then vec2 (-1) 0
    else if i = 2 then vec2 1 0
    else if i = 3 then vec2 2 0
    else vec2 3 (-1)
  let ξ : Fin 5 → ℝ := fun _ ↦ 1
  let y : EuclideanSpace ℝ (Fin 2) := 0
  refine ⟨x, ξ, y, ?_, ?_, fun _ ↦ rfl, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | (simp only [x] at h0; norm_num at h0)
  · exact not_collinear_of_det_ne_zero 0 1 4 0 1 (by simp [x]; norm_num)
  · exact mem_singularSet_iff.2 ⟨0, 1, by simp [x, y]⟩
  · intro hmin
    have hle := isMinOn_iff.1 hmin (vec2 1 0) (mem_univ _)
    simp only [weberCost_def, Real.rpow_one, lpNorm_one, Fin.sum_univ_two, Fin.sum_univ_five,
      PiLp.sub_apply, PiLp.zero_apply, ξ, one_mul, x, y] at hle
    norm_num at hle
  · intro lam hlam
    have hdir_eq : desingDir 1 1 x ξ y = desingSubgrad 1 1 x ξ y :=
      desingDir_of_not_data_or_ne_one ξ (Or.inl fun ⟨i, hi⟩ ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
        fin_cases i <;> (simp only [x, y, PiLp.zero_apply] at h0; norm_num at h0))
    have hsing0 : singularPoints x y 0 = ∅ := by
      ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, y]
    have hsing1 : (singularPoints x y 1)ᶜ = ({4} : Finset (Fin 5)) := by
      ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, y]
    have hg0 : desingSubgrad 1 1 x ξ y 0 = -1 := by
      rw [desingSubgrad_apply, hsing0, Finset.compl_empty, Fin.sum_univ_five]
      simp [ξ, x, y]
      norm_num [show (1 - 2 : ℝ) = -1 by norm_num]
    have hg1 : desingSubgrad 1 1 x ξ y 1 = 1 := by
      rw [desingSubgrad_apply, hsing1, Finset.sum_singleton]
      simp [ξ, x, y]
    have hy_val : weberCost 1 1 x ξ y = 10 := by
      simp only [weberCost_def, Real.rpow_one, lpNorm_one, Fin.sum_univ_two, Fin.sum_univ_five,
        PiLp.sub_apply, PiLp.zero_apply, ξ, one_mul, x, y]
      norm_num
    rw [hy_val, hdir_eq, weberCost_def]
    simp only [Real.rpow_one, lpNorm_one, Fin.sum_univ_two, Fin.sum_univ_five, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, hg0, hg1, ξ, one_mul, x, y, PiLp.zero_apply]
    norm_num
    have h1 : |lam + 2| = lam + 2 := abs_of_pos (by linarith)
    have h2 : |lam + 1| = lam + 1 := abs_of_pos (by linarith)
    have h3 : 1 - lam ≤ |lam - 1| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    have h4 : 2 - lam ≤ |lam - 2| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    have h5 : 3 - lam ≤ |lam - 3| := by
      rw [← abs_neg, neg_sub]; exact le_abs_self _
    have h6 : 1 - lam ≤ |-lam + 1| := by
      rw [show -lam + 1 = 1 - lam by ring]; exact le_abs_self _
    have h7 : |lam| = lam := abs_of_pos hlam
    linarith

end Erratum1

/-! ### Erratum 2: Non-Data Singular Counterexample to Lemma 6 (`lem:contintheorem`) -/

section Erratum2

/-- Three distinct non-collinear points in `ℝ^2` with unit weights, `p = 3 / 2`, `q = 1`, and
a non-data singular point `z ∈ singularSet x \ Set.range x` where `weiszfeldOp p q x ξ` does not
tend to `z` along `𝓝[(singularSet x)ᶜ] z`. -/
theorem exists_counterexample_lemma6_limit :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) (z : EuclideanSpace ℝ (Fin 2)),
      Function.Injective x ∧ ¬ Collinear ℝ (Set.range x) ∧ (∀ i, 0 < ξ i) ∧
      z ∈ singularSet x ∧ z ∉ Set.range x ∧
      ¬ Tendsto (weiszfeldOp (3 / 2) 1 x ξ) (𝓝[(singularSet x)ᶜ] z) (𝓝 z) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then vec2 0 0 else if i = 1 then vec2 0 2 else vec2 1 1
  let ξ : Fin 3 → ℝ := fun _ ↦ 1
  let z : EuclideanSpace ℝ (Fin 2) := vec2 0 10
  refine ⟨x, ξ, z, ?_, ?_, fun _ ↦ zero_lt_one, ?_, ?_, ?_⟩
  · intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 h1 ⊢
  · exact not_collinear_of_det_ne_zero 0 1 2 0 1 (by simp [x])
  · exact mem_singularSet_iff.2 ⟨0, 0, by simp [x, z]⟩
  · rintro ⟨i, hi⟩
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hi
    fin_cases i <;> simp [x, z] at h1
  · rw [tendsto_weiszfeldOp_self_iff (le_rfl) (by norm_num) (by norm_num) (by norm_num) x
      (fun _ ↦ zero_lt_one) z]
    intro heq
    have hcoord1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    have hsp1 : ¬ (singularPoints x z 1).Nonempty := by
      rintro ⟨i, hi⟩
      rw [mem_singularPoints_iff] at hi
      fin_cases i <;> simp [x, z] at hi
    simp only [weiszfeldPartialExt_apply, hsp1, ↓reduceIte, weiszfeldOp_apply] at hcoord1
    have hwpos : ∀ i : Fin 3, 0 < weiszfeldCoordWeight (3 / 2) 1 x ξ z 1 i := fun i ↦
      weiszfeldCoordWeight_pos (by norm_num) 1 zero_lt_one fun h ↦
        hsp1 ⟨i, mem_singularPoints_iff.2 h⟩
    have hden : 0 < ∑ i : Fin 3, weiszfeldCoordWeight (3 / 2) 1 x ξ z 1 i :=
      Finset.sum_pos (fun i _ ↦ hwpos i) ⟨0, Finset.mem_univ _⟩
    have hle_num : ∑ i : Fin 3, weiszfeldCoordWeight (3 / 2) 1 x ξ z 1 i * x i 1 ≤
        2 * ∑ i : Fin 3, weiszfeldCoordWeight (3 / 2) 1 x ξ z 1 i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hxle : x i 1 ≤ 2 := by fin_cases i <;> simp [x]
      nlinarith [hwpos i]
    have hle2 : weiszfeldOp (3 / 2) 1 x ξ z 1 ≤ 2 := by
      rw [weiszfeldOp_apply, div_le_iff₀ hden]
      linarith
    have hz1 : z 1 = 10 := by simp [z]
    rw [weiszfeldOp_apply] at hle2
    linarith

end Erratum2

/-! ### Erratum 3: Infinite Level Sets Counterexample to Lemma 8 Proof (`lem:limitfini`) -/

section Erratum3

/-- Three distinct non-collinear points in `ℝ^2` with unit weights, `p = q = 3 / 2`, and `a = 100`
above `weberCost (3/2) (3/2) x ξ 0`, whose level set `{y | weberCost (3/2) (3/2) x ξ y = a}` is
infinite. -/
theorem exists_infinite_levelSet_counterexample_dim2 :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ) (a : ℝ),
      Function.Injective x ∧ ¬ Collinear ℝ (Set.range x) ∧ (∀ i, 0 < ξ i) ∧
      weberCost (3 / 2) (3 / 2) x ξ 0 < a ∧
      Set.Infinite {y : EuclideanSpace ℝ (Fin 2) | weberCost (3 / 2) (3 / 2) x ξ y = a} := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := triangleX
  let ξ : Fin 3 → ℝ := fun _ ↦ 1
  refine ⟨x, ξ, 100, triangle_inj, triangle_not_collinear, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · simp only [weberCost_def, Fin.sum_univ_three, rpow_three_halves_self, Fin.sum_univ_two,
      PiLp.sub_apply, PiLp.zero_apply, ξ, one_mul, x, triangleX]
    norm_num
  · refine infinite_of_slice vec2 (fun s₁ t₁ s₂ t₂ h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      simpa using h0) fun s hs ↦ ?_
    let f : ℝ → ℝ := fun t ↦ weberCost (3 / 2) (3 / 2) x ξ (vec2 s t)
    have hf_cont : Continuous f :=
      (continuous_weberCost (by norm_num) (by norm_num) x ξ).comp <|
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun t ↦ by
          fin_cases t <;> [exact continuous_const; exact continuous_id])
    have hf0 : f 0 ≤ 100 := by
      simp only [f, weberCost_def, Fin.sum_univ_three, rpow_three_halves_self, Fin.sum_univ_two,
        PiLp.sub_apply, ξ, one_mul, x, triangleX, vec2_zero, vec2_one]
      obtain ⟨hs0, hs1⟩ := rpow_three_halves_le_one_of_mem_Ioo hs
      norm_num; linarith
    have hf100 : 100 ≤ f 100 := by
      have hterm0 : (100 : ℝ) ≤ ξ 0 * lpNorm (3 / 2) (vec2 s 100 - x 0) ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_self, Fin.sum_univ_two, show x 0 = vec2 0 0 from rfl]
        simp only [ξ, one_mul, PiLp.sub_apply, vec2_zero, vec2_one, sub_zero,
          abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        linarith [hundred_le_rpow_three_halves, Real.rpow_nonneg (abs_nonneg s) (3 / 2 : ℝ)]
      have hle := Finset.single_le_sum
        (f := fun i : Fin 3 ↦ ξ i * lpNorm (3 / 2) (vec2 s 100 - x i) ^ (3 / 2 : ℝ))
        (fun i _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (lpNorm_nonneg _ _) _))
        (Finset.mem_univ (0 : Fin 3))
      exact hterm0.trans (by simpa only [f, weberCost_def] using hle)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num) hf_cont.continuousOn ⟨hf0, hf100⟩
    exact ⟨t, ht⟩

/-- Four distinct non-collinear points in `ℝ^3` with unit weights, `p = q = 3 / 2`, and `a = 100`
above `weberCost (3/2) (3/2) x ξ 0`, whose singular level set
`singularSet x ∩ {y | weberCost (3/2) (3/2) x ξ y = a}` is infinite. -/
theorem exists_infinite_singular_levelSet_counterexample_dim3 :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 3)) (ξ : Fin 4 → ℝ) (a : ℝ),
      Function.Injective x ∧ ¬ Collinear ℝ (Set.range x) ∧ (∀ i, 0 < ξ i) ∧
      weberCost (3 / 2) (3 / 2) x ξ 0 < a ∧
      Set.Infinite
        (singularSet x ∩
          {y : EuclideanSpace ℝ (Fin 3) | weberCost (3 / 2) (3 / 2) x ξ y = a}) := by
  let x : Fin 4 → EuclideanSpace ℝ (Fin 3) := fun i ↦
    if i = 0 then vec3 0 0 0
    else if i = 1 then vec3 1 0 0
    else if i = 2 then vec3 0 1 0
    else vec3 0 0 1
  let ξ : Fin 4 → ℝ := fun _ ↦ 1
  refine ⟨x, ξ, 100, ?_, ?_, fun _ ↦ zero_lt_one, ?_, ?_⟩
  · intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hij
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hij
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hij
    fin_cases i <;> fin_cases j <;> simp [x] at h0 h1 h2 ⊢
  · exact not_collinear_of_det_ne_zero 0 1 2 0 1 (by simp [x])
  · simp only [weberCost_def, Fin.sum_univ_four, rpow_three_halves_self, Fin.sum_univ_three,
      PiLp.sub_apply, PiLp.zero_apply, ξ, one_mul, x]
    norm_num
  · refine infinite_of_slice (fun s t ↦ vec3 s t 0) (fun s₁ t₁ s₂ t₂ h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simpa using h0) fun s hs ↦ ?_
    let f : ℝ → ℝ := fun t ↦ weberCost (3 / 2) (3 / 2) x ξ (vec3 s t 0)
    have hf_cont : Continuous f :=
      (continuous_weberCost (by norm_num) (by norm_num) x ξ).comp <|
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun t ↦ by
          fin_cases t <;> [exact continuous_const; exact continuous_id; exact continuous_const])
    have hf0 : f 0 ≤ 100 := by
      simp only [f, weberCost_def, Fin.sum_univ_four, rpow_three_halves_self, Fin.sum_univ_three,
        PiLp.sub_apply, ξ, one_mul, x, vec3_zero, vec3_one, vec3_two]
      obtain ⟨hs0, hs1⟩ := rpow_three_halves_le_one_of_mem_Ioo hs
      norm_num; linarith
    have hf100 : 100 ≤ f 100 := by
      have hterm0 : (100 : ℝ) ≤ ξ 0 * lpNorm (3 / 2) (vec3 s 100 0 - x 0) ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_self, Fin.sum_univ_three, show x 0 = vec3 0 0 0 from rfl]
        simp only [ξ, one_mul, PiLp.sub_apply, vec3_zero, vec3_one, vec3_two, sub_zero,
          abs_of_pos (by norm_num : (0 : ℝ) < 100)]
        linarith [hundred_le_rpow_three_halves, Real.rpow_nonneg (abs_nonneg s) (3 / 2 : ℝ)]
      have hle := Finset.single_le_sum
        (f := fun i : Fin 4 ↦ ξ i * lpNorm (3 / 2) (vec3 s 100 0 - x i) ^ (3 / 2 : ℝ))
        (fun i _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (lpNorm_nonneg _ _) _))
        (Finset.mem_univ (0 : Fin 4))
      exact hterm0.trans (by simpa only [f, weberCost_def] using hle)
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by norm_num) hf_cont.continuousOn ⟨hf0, hf100⟩
    exact ⟨t, mem_singularSet_iff.2 ⟨0, 2, by simp [x]⟩, ht⟩

end Erratum3

/-! ### Erratum 4: Vanishing Diagonal Difference Quotient at `q = 1` (`eqn:counter`) -/

section Erratum4

/-- For `d = 2`, `p = 3 / 2`, and `q = 1`, the diagonal gradient difference quotient between
`ε • 1` and `(ε / 2) • 1` vanishes identically for every `ε > 0`, and hence converges to `0`
(not `+∞`) as `ε → 0⁺`. -/
theorem weberGrad_single_origin_diag_diff_tendsto_zero_of_q_one :
    (∀ ε : ℝ, 0 < ε →
      ‖weberGrad (3 / 2) 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
            (ε • WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) -
          weberGrad (3 / 2) 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
            ((ε / 2) • WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))‖ /
        ‖ε • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) -
          (ε / 2) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖ = 0) ∧
    Tendsto
      (fun ε : ℝ ↦
        ‖weberGrad (3 / 2) 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
              (ε • WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) -
            weberGrad (3 / 2) 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
              ((ε / 2) • WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))‖ /
          ‖ε • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) -
            (ε / 2) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖)
      (𝓝[>] 0) (𝓝 0) ∧
    ¬ Tendsto
      (fun ε : ℝ ↦
        ‖weberGrad (3 / 2) 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
              (ε • WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) -
            weberGrad (3 / 2) 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
              ((ε / 2) • WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))‖ /
          ‖ε • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) -
            (ε / 2) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖)
      (𝓝[>] 0) atTop := by
  let f : ℝ → ℝ := fun ε ↦
    ‖weberGrad (3 / 2) 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
          (ε • WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ)) -
        weberGrad (3 / 2) 1 (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 1)
          ((ε / 2) • WithLp.toLp 2 fun _ : Fin 2 ↦ (1 : ℝ))‖ /
      ‖ε • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) -
        (ε / 2) • WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))‖
  have hzero : ∀ ε : ℝ, 0 < ε → f ε = 0 := fun ε hε ↦ by
    dsimp only [f]
    rw [weberGrad_single_origin_diag_diff_norm_div (d := 2) (by norm_num) (by norm_num) le_rfl hε]
    norm_num
  have htend : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hzero ε hε).symm
  refine ⟨hzero, htend, fun htop ↦ ?_⟩
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsGT_neBot 0
  obtain ⟨ε, hε0, hε1⟩ :=
    ((htend.eventually (gt_mem_nhds zero_lt_one)).and
      (htop.eventually (eventually_gt_atTop (1 : ℝ)))).exists
  linarith

end Erratum4

/-! ### Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

/-- Joint intended-domain non-vacuity witness for the smooth regime `1 < q ≤ p < 2`: exhibits
three distinct non-collinear points in `ℝ^2` with positive weights and `p = q = 3 / 2`, together
with a non-minimal singular starting point `y₀ = x 0`, showing strict convexity, unique global
minimizer existence, and a concrete backtracking step strictly reducing `weberCost`. -/
theorem intendedDomain_nonvacuity_witness_one_lt_q :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ)
      (y₀ : EuclideanSpace ℝ (Fin 2)),
      Function.Injective x ∧ ¬ Collinear ℝ (Set.range x) ∧ (∀ i, 0 < ξ i) ∧
      StrictConvexOn ℝ Set.univ (weberCost (3 / 2) (3 / 2) x ξ) ∧
      (∃! y_star, IsMinOn (weberCost (3 / 2) (3 / 2) x ξ) Set.univ y_star) ∧
      y₀ ∈ singularSet x ∧ y₀ = x 0 ∧
      ¬ IsMinOn (weberCost (3 / 2) (3 / 2) x ξ) Set.univ y₀ ∧
      ∃ lam : ℝ, 0 < lam ∧
        weberCost (3 / 2) (3 / 2) x ξ (y₀ - lam • desingDir (3 / 2) (3 / 2) x ξ y₀) <
          weberCost (3 / 2) (3 / 2) x ξ y₀ := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := triangleX
  let ξ : Fin 3 → ℝ := fun _ ↦ 1
  let y₀ : EuclideanSpace ℝ (Fin 2) := x 0
  have hξ : ∀ i, 0 < ξ i := fun _ ↦ zero_lt_one
  have hsc : StrictConvexOn ℝ Set.univ (weberCost (3 / 2) (3 / 2) x ξ) :=
    strictConvexOn_weberCost_of_one_lt_q (by norm_num) (by norm_num) (by norm_num) x hξ
  have huniq : ∃! y_star, IsMinOn (weberCost (3 / 2) (3 / 2) x ξ) Set.univ y_star :=
    existsUnique_isMinOn_weberCost (by norm_num) (by norm_num) (by norm_num) x hξ
      (Or.inl (by norm_num))
  have hsing0 : (singularPoints x y₀ 0)ᶜ = ({1} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, y₀, triangleX]
  have hsing1 : (singularPoints x y₀ 1)ᶜ = ({2} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, y₀, triangleX]
  have hg0 : desingSubgrad (3 / 2) (3 / 2) x ξ y₀ 0 = -(3 / 2) := by
    rw [desingSubgrad_apply, hsing0, Finset.sum_singleton]
    simp only [x, y₀, triangleX, ξ, mul_one, sub_self, Real.rpow_zero]
    norm_num [lpNorm_three_halves_vec2_unit10]
  have hg1 : desingSubgrad (3 / 2) (3 / 2) x ξ y₀ 1 = -(3 / 2) := by
    rw [desingSubgrad_apply, hsing1, Finset.sum_singleton]
    simp only [x, y₀, triangleX, ξ, mul_one, sub_self, Real.rpow_zero]
    norm_num [lpNorm_three_halves_vec2_unit01]
  have hdes : desingSubgrad (3 / 2) (3 / 2) x ξ y₀ = vec2 (-(3 / 2)) (-(3 / 2)) := by
    ext t; fin_cases t <;> [exact hg0; exact hg1]
  have hg_ne : desingSubgrad (3 / 2) (3 / 2) x ξ y₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    rw [hg0, PiLp.zero_apply] at h0; norm_num at h0
  have hnmin : ¬ IsMinOn (weberCost (3 / 2) (3 / 2) x ξ) Set.univ y₀ := by
    rw [isMinOn_weberCost_of_one_lt_q_iff (by norm_num) (by norm_num) x (fun _ ↦ by norm_num) y₀]
    exact hg_ne
  refine ⟨x, ξ, y₀, triangle_inj, triangle_not_collinear, hξ, hsc, huniq,
    data_mem_singularSet (by norm_num) x 0, rfl, hnmin, 1 / 24, by norm_num, ?_⟩
  have hdir : desingDir (3 / 2) (3 / 2) x ξ y₀ = vec2 (-(3 / 2)) (-(3 / 2)) :=
    (desingDir_of_not_data_or_ne_one ξ (Or.inr (by norm_num))).trans hdes
  have hy0_val : weberCost (3 / 2) (3 / 2) x ξ y₀ = 2 := by
    simp only [weberCost_def, Fin.sum_univ_three, rpow_three_halves_self, Fin.sum_univ_two,
      PiLp.sub_apply, ξ, one_mul, x, y₀, triangleX]
    norm_num
  have hp1 : (1 / 16 : ℝ) ^ (3 / 2 : ℝ) = 1 / 64 := by
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hp2 : (15 / 16 : ℝ) ^ (3 / 2 : ℝ) ≤ 15 / 16 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (by norm_num : (0 : ℝ) < 15 / 16) (by norm_num) (by norm_num : (1 : ℝ) ≤ 3 / 2)
  rw [hy0_val, hdir, weberCost_def]
  simp only [Fin.sum_univ_three, rpow_three_halves_self, Fin.sum_univ_two, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, ξ, one_mul, x, y₀, triangleX]
  norm_num [hp1]; linarith

/-- Joint intended-domain non-vacuity witness for the nonsmooth regime `q = 1 < p < 2`: exhibits
three distinct non-collinear points in `ℝ^2` with positive weights and `p = 3 / 2`, `q = 1`,
together with both a non-minimal data point `y₀ = x 0` and a non-minimal non-data singular point
`y₁ ∈ singularSet x \ Set.range x`, verifying strict convexity, unique global minimizer existence,
and concrete backtracking steps strictly reducing `weberCost`. -/
theorem intendedDomain_nonvacuity_witness_q_eq_one :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (ξ : Fin 3 → ℝ)
      (y₀ y₁ : EuclideanSpace ℝ (Fin 2)),
      Function.Injective x ∧ ¬ Collinear ℝ (Set.range x) ∧ (∀ i, 0 < ξ i) ∧
      StrictConvexOn ℝ Set.univ (weberCost (3 / 2) 1 x ξ) ∧
      (∃! y_star, IsMinOn (weberCost (3 / 2) 1 x ξ) Set.univ y_star) ∧
      y₀ ∈ singularSet x ∧ y₀ = x 0 ∧
      ¬ IsMinOn (weberCost (3 / 2) 1 x ξ) Set.univ y₀ ∧
      (∃ lam₀ : ℝ, 0 < lam₀ ∧
        weberCost (3 / 2) 1 x ξ (y₀ - lam₀ • desingDir (3 / 2) 1 x ξ y₀) <
          weberCost (3 / 2) 1 x ξ y₀) ∧
      y₁ ∈ singularSet x ∧ y₁ ∉ Set.range x ∧
      ¬ IsMinOn (weberCost (3 / 2) 1 x ξ) Set.univ y₁ ∧
      (∃ lam₁ : ℝ, 0 < lam₁ ∧
        weberCost (3 / 2) 1 x ξ (y₁ - lam₁ • desingDir (3 / 2) 1 x ξ y₁) <
          weberCost (3 / 2) 1 x ξ y₁) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := triangleX
  let ξ : Fin 3 → ℝ := fun _ ↦ 1
  let y₀ : EuclideanSpace ℝ (Fin 2) := x 0
  let y₁ : EuclideanSpace ℝ (Fin 2) := vec2 1 1
  have hξ : ∀ i, 0 < ξ i := fun _ ↦ zero_lt_one
  have hsc : StrictConvexOn ℝ Set.univ (weberCost (3 / 2) 1 x ξ) :=
    strictConvexOn_weberCost_of_not_collinear (by norm_num) le_rfl x hξ triangle_not_collinear
  have huniq : ∃! y_star, IsMinOn (weberCost (3 / 2) 1 x ξ) Set.univ y_star :=
    existsUnique_isMinOn_weberCost (by norm_num) le_rfl (by norm_num) x hξ
      (Or.inr triangle_not_collinear)
  have hsing0_0 : (singularPoints x y₀ 0)ᶜ = ({1} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, y₀, triangleX]
  have hsing0_1 : (singularPoints x y₀ 1)ᶜ = ({2} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, y₀, triangleX]
  have hg0_0 : desingSubgrad (3 / 2) 1 x ξ y₀ 0 = -1 := by
    rw [desingSubgrad_apply, hsing0_0, Finset.sum_singleton]
    simp [x, y₀, triangleX, ξ, lpNorm_three_halves_vec2_unit10]
  have hg0_1 : desingSubgrad (3 / 2) 1 x ξ y₀ 1 = -1 := by
    rw [desingSubgrad_apply, hsing0_1, Finset.sum_singleton]
    simp [x, y₀, triangleX, ξ, lpNorm_three_halves_vec2_unit01]
  have hconj : (3 / 2 : ℝ).HolderConjugate 3 :=
    (Real.holderConjugate_iff_eq_conjExponent (by norm_num)).2 (by norm_num)
  have hnmin0 : ¬ IsMinOn (weberCost (3 / 2) 1 x ξ) Set.univ y₀ := by
    rw [isMinOn_weberCost_one_at_dataPoint_iff hconj x triangle_inj hξ 0]
    have hnorm : lpNorm 3 (desingSubgrad (3 / 2) 1 x ξ y₀) = (2 : ℝ) ^ (1 / 3 : ℝ) := by
      rw [lpNorm_eq_sum (by norm_num), Fin.sum_univ_two, hg0_0, hg0_1]; norm_num
    rw [hnorm]; simp only [ξ, not_le]
    simpa only [Real.one_rpow] using
      Real.rpow_lt_rpow (by norm_num) (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 3)
  have hdes0 : desingSubgrad (3 / 2) 1 x ξ y₀ = vec2 (-1) (-1) := by
    ext t; fin_cases t <;> [exact hg0_0; exact hg0_1]
  have hdir0 : desingDir (3 / 2) 1 x ξ y₀ = vec2 (-1) (-1) := by
    rw [desingDir_of_data rfl (by norm_num) (by norm_num) x ξ ⟨0, rfl⟩,
      show x 0 = y₀ from rfl, hdes0]
    ext t; rw [signedRpowVec_apply]
    fin_cases t <;> simp [signedRpow_of_neg (by norm_num : (-1 : ℝ) < 0)]
  have hx0 : x 0 = vec2 0 0 := by rfl
  have hx1 : x 1 = vec2 1 0 := by rfl
  have hx2 : x 2 = vec2 0 1 := by rfl
  have hstep0 : weberCost (3 / 2) 1 x ξ (y₀ - (1 / 64 : ℝ) • desingDir (3 / 2) 1 x ξ y₀) <
      weberCost (3 / 2) 1 x ξ y₀ := by
    have hy0_val : weberCost (3 / 2) 1 x ξ y₀ = 2 := by
      rw [weberCost_def, Fin.sum_univ_three]
      simp [ξ, x, y₀, triangleX, lpNorm_three_halves_vec2_unit10, lpNorm_three_halves_vec2_unit01]
      norm_num
    have h2_23 : (2 : ℝ) ^ (2 / 3 : ℝ) < 13 / 8 :=
      rpow_two_thirds_lt_of_sq_lt_cube (by norm_num) (by norm_num) (by norm_num)
    have h63_sq : (63 / 64 : ℝ) ^ (3 / 2 : ℝ) < 8001 / 8192 := by
      have hsqrt : (63 / 64 : ℝ) ^ (1 / 2 : ℝ) < 127 / 128 := by
        have hsq : ((63 / 64 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) < (127 / 128 : ℝ) ^ (2 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num), show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
          norm_num
        exact (Real.rpow_lt_rpow_iff (by positivity) (by norm_num)
          (by norm_num : (0 : ℝ) < 2)).1 hsq
      calc (63 / 64 : ℝ) ^ (3 / 2 : ℝ)
          = (63 / 64 : ℝ) ^ (1 : ℝ) * (63 / 64 : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add (by norm_num)]; norm_num
        _ < (63 / 64) * (127 / 128) := by rw [Real.rpow_one]; gcongr
        _ = 8001 / 8192 := by norm_num
    have h1_64 : (1 / 64 : ℝ) ^ (3 / 2 : ℝ) = 1 / 512 := by
      rw [show (1 / 64 : ℝ) = (1 / 8 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    have hu_lt : ((63 / 64 : ℝ) ^ (3 / 2 : ℝ) + (1 / 64 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) <
        505 / 512 := rpow_two_thirds_lt_of_sq_lt_cube (by positivity) (by norm_num) <| by
      have hu8 : (63 / 64 : ℝ) ^ (3 / 2 : ℝ) + (1 / 64 : ℝ) ^ (3 / 2 : ℝ) < 8017 / 8192 := by
        linarith
      have hu_nn : 0 ≤ (63 / 64 : ℝ) ^ (3 / 2 : ℝ) + (1 / 64 : ℝ) ^ (3 / 2 : ℝ) := by positivity
      calc ((63 / 64 : ℝ) ^ (3 / 2 : ℝ) + (1 / 64 : ℝ) ^ (3 / 2 : ℝ)) ^ 2
          < (8017 / 8192 : ℝ) ^ 2 := by nlinarith [hu_nn]
        _ < (505 / 512 : ℝ) ^ 3 := by norm_num
    rw [hy0_val, hdir0, weberCost_def, Fin.sum_univ_three]
    simp only [Real.rpow_one, ξ, one_mul, y₀, hx0, hx1, hx2, vec2_smul, vec2_sub]
    have hterm0 : lpNorm (3 / 2) (vec2 (0 - 1 / 64 * -1 - 0) (0 - 1 / 64 * -1 - 0)) =
        (1 / 64) * (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [lpNorm_three_halves_vec2]
      norm_num [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 64)]
      rw [show (1 / 256 : ℝ) = (1 / 64 : ℝ) ^ (3 / 2 : ℝ) * 2 by norm_num [h1_64],
        Real.mul_rpow (by positivity) (by norm_num), ← Real.rpow_mul (by norm_num)]
      norm_num
    have hterm1 : lpNorm (3 / 2) (vec2 (0 - 1 / 64 * -1 - 1) (0 - 1 / 64 * -1 - 0)) =
        ((63 / 64 : ℝ) ^ (3 / 2 : ℝ) + (1 / 64 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [lpNorm_three_halves_vec2]; norm_num [abs_of_neg (by norm_num : (-63 / 64 : ℝ) < 0)]
    have hterm2 : lpNorm (3 / 2) (vec2 (0 - 1 / 64 * -1 - 0) (0 - 1 / 64 * -1 - 1)) =
        ((63 / 64 : ℝ) ^ (3 / 2 : ℝ) + (1 / 64 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [lpNorm_three_halves_vec2]
      norm_num [abs_of_neg (by norm_num : (-63 / 64 : ℝ) < 0), add_comm]
    rw [hterm0, hterm1, hterm2]; linarith
  have hy1_not_range : y₁ ∉ Set.range x := by
    rintro ⟨i, hi⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hi
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hi
    fin_cases i <;> simp [x, triangleX, y₁] at h0 h1
  have hsing1_0 : (singularPoints x y₁ 0)ᶜ = ({0, 2} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, triangleX, y₁]
  have hsing1_1 : (singularPoints x y₁ 1)ᶜ = ({0, 1} : Finset (Fin 3)) := by
    ext i; fin_cases i <;> simp [mem_singularPoints_iff, x, triangleX, y₁]
  have hnorm11 : lpNorm (3 / 2) (y₁ - vec2 0 0) = (2 : ℝ) ^ (2 / 3 : ℝ) := by
    dsimp only [y₁]; rw [vec2_sub, lpNorm_three_halves_vec2]; norm_num
  have hnorm10 : lpNorm (3 / 2) (y₁ - vec2 0 1) = 1 := by
    dsimp only [y₁]; rw [vec2_sub, lpNorm_three_halves_vec2]; norm_num
  have hnorm01 : lpNorm (3 / 2) (y₁ - vec2 1 0) = 1 := by
    dsimp only [y₁]; rw [vec2_sub, lpNorm_three_halves_vec2]; norm_num
  have hg1_0 : desingSubgrad (3 / 2) 1 x ξ y₁ 0 = (2 : ℝ) ^ (-(1 / 3 : ℝ)) + 1 := by
    rw [desingSubgrad_apply, hsing1_0, Finset.sum_pair (by decide)]
    simp [x, triangleX, y₁, ξ, hnorm11, hnorm10]
    norm_num [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hg1_1 : desingSubgrad (3 / 2) 1 x ξ y₁ 1 = (2 : ℝ) ^ (-(1 / 3 : ℝ)) + 1 := by
    rw [desingSubgrad_apply, hsing1_1, Finset.sum_pair (by decide)]
    simp [x, triangleX, y₁, ξ, hnorm11, hnorm01]
    norm_num [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hnmin1 : ¬ IsMinOn (weberCost (3 / 2) 1 x ξ) Set.univ y₁ := by
    rw [isMinOn_weberCost_one_of_notMem_range_iff (by norm_num) x (fun _ ↦ by norm_num)
      hy1_not_range]
    intro h0
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [hg1_0, PiLp.zero_apply] at hval
    linarith [show (0 : ℝ) < (2 : ℝ) ^ (-(1 / 3 : ℝ)) + 1 by positivity]
  have hdes1 : desingSubgrad (3 / 2) 1 x ξ y₁ = vec2 ((2 : ℝ) ^ (-(1 / 3 : ℝ)) + 1)
      ((2 : ℝ) ^ (-(1 / 3 : ℝ)) + 1) := by ext t; fin_cases t <;> [exact hg1_0; exact hg1_1]
  have hstep1 : weberCost (3 / 2) 1 x ξ (y₁ - (1 / 4 : ℝ) • desingDir (3 / 2) 1 x ξ y₁) <
      weberCost (3 / 2) 1 x ξ y₁ := by
    have hdir1 : desingDir (3 / 2) 1 x ξ y₁ =
        vec2 ((2 : ℝ) ^ (-(1 / 3 : ℝ)) + 1) ((2 : ℝ) ^ (-(1 / 3 : ℝ)) + 1) :=
      (desingDir_of_not_data_or_ne_one ξ (Or.inl hy1_not_range)).trans hdes1
    set g := (2 : ℝ) ^ (-(1 / 3 : ℝ)) + 1
    set c := (1 / 4 : ℝ) * g
    have hg_gt : 1 < g := lt_add_of_pos_left 1 (by positivity)
    have hg_lt : g < 2 := by
      have hlt1 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) < 1 := by
        simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
          (by norm_num : (1 : ℝ) < 2) (by norm_num : -(1 / 3 : ℝ) < 0)
      linarith
    have hc0 : 0 < c := by dsimp [c]; linarith
    have hc1 : c < 1 := by dsimp [c]; linarith
    have hsub_pos : 0 < 1 - c := sub_pos.2 hc1
    have hsub_lt : 1 - c < 1 := sub_lt_self 1 hc0
    have hsum_lt : c ^ (3 / 2 : ℝ) + (1 - c) ^ (3 / 2 : ℝ) < 1 := by
      have h1 : c ^ (3 / 2 : ℝ) < c := by
        simpa only [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_gt hc0 hc1 (by norm_num : (1 : ℝ) < 3 / 2)
      have h2 : (1 - c) ^ (3 / 2 : ℝ) < 1 - c := by
        simpa only [Real.rpow_one] using
          Real.rpow_lt_rpow_of_exponent_gt hsub_pos hsub_lt (by norm_num : (1 : ℝ) < 3 / 2)
      linarith
    have hpow_lt : (c ^ (3 / 2 : ℝ) + (1 - c) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) < 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_lt_rpow (by positivity) hsum_lt (by norm_num : (0 : ℝ) < 2 / 3)
    have hy1_val : weberCost (3 / 2) 1 x ξ y₁ = (2 : ℝ) ^ (2 / 3 : ℝ) + 2 := by
      rw [weberCost_def, Fin.sum_univ_three]
      simp [ξ, x, triangleX, hnorm11, hnorm01, hnorm10]; ring
    have hc_eq : 1 / 4 * g = c := by rfl
    rw [hy1_val, hdir1, weberCost_def, Fin.sum_univ_three]
    simp only [Real.rpow_one, ξ, one_mul, y₁, hx0, hx1, hx2, vec2_smul, vec2_sub, hc_eq, sub_zero]
    have hterm0 : lpNorm (3 / 2) (vec2 (1 - c) (1 - c)) = (1 - c) * (2 : ℝ) ^ (2 / 3 : ℝ) := by
      rw [lpNorm_three_halves_vec2, abs_of_pos hsub_pos, ← two_mul,
        Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hsub_pos.le,
        show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, Real.rpow_one, mul_comm]
    have hterm1 : lpNorm (3 / 2) (vec2 (1 - c - 1) (1 - c)) =
        (c ^ (3 / 2 : ℝ) + (1 - c) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [lpNorm_three_halves_vec2, show (1 - c - 1 : ℝ) = -c by ring, abs_neg,
        abs_of_pos hc0, abs_of_pos hsub_pos]
    have hterm2 : lpNorm (3 / 2) (vec2 (1 - c) (1 - c - 1)) =
        (c ^ (3 / 2 : ℝ) + (1 - c) ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by
      rw [lpNorm_three_halves_vec2, show (1 - c - 1 : ℝ) = -c by ring, abs_neg,
        abs_of_pos hc0, abs_of_pos hsub_pos, add_comm]
    rw [hterm0, hterm1, hterm2]
    have hmul : (1 - c) * (2 : ℝ) ^ (2 / 3 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) :=
      mul_lt_of_lt_one_left (by positivity) hsub_lt
    linarith
  exact ⟨x, ξ, y₀, y₁, triangle_inj, triangle_not_collinear, hξ, hsc, huniq,
    data_mem_singularSet (by norm_num) x 0, rfl, hnmin0, ⟨1 / 64, by norm_num, hstep0⟩,
    mem_singularSet_iff.2 ⟨1, 0, by simp [x, triangleX, y₁]⟩, hy1_not_range, hnmin1,
    ⟨1 / 4, by norm_num, hstep1⟩⟩

end NonVacuity

end Papers.arxiv_2412_15546
