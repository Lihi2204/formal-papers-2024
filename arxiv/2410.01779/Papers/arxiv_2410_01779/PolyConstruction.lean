module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v4),
   https://arxiv.org/abs/2410.01779v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2410_01779.WeightSemiring

/-!
# Polynomial Construction of Partial Solutions, Third Roots of Unity, and Pseudo-Unit

This module formalizes Theorem 4 (`thm:polyconstruct`), concrete cubic offsets and expanded
polynomial weights, the primitive third root of unity $\omega_3 = e^{2\pi i / 3}$, and the global
pseudo-unit $\tilde{\mathbf{1}}$ (`neurips2025.tex:1029`) from Section 5 and Appendices D.1 and I
of `arXiv:2410.01779v4` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01779.evalOmega`, `Papers.arxiv_2410_01779.polyConstruct`,
  `Papers.arxiv_2410_01779.polyConstruct_hasZeroSet`,
  `Papers.arxiv_2410_01779.polyConstruct_eval_on_oneSet`,
  `Papers.arxiv_2410_01779.polyConstruct_hasZeroOneSets_of_scale`,
  `Papers.arxiv_2410_01779.polyConstruct_exists_scale_hasZeroOneSets`,
  `Papers.arxiv_2410_01779.polyConstruct_cubic_exists_hasZeroOneSets`,
  `Papers.arxiv_2410_01779.polyConstruct_ord`: Factored polynomial construction.
* `Papers.arxiv_2410_01779.cubicOffset`, `Papers.arxiv_2410_01779.evalSP_cubicOffset`,
  `Papers.arxiv_2410_01779.exists_complex_cube_root`, `Papers.arxiv_2410_01779.polyExpanded`,
  `Papers.arxiv_2410_01779.polyExpanded_ord`,
  `Papers.arxiv_2410_01779.polyExpanded_eval_cubic`,
  `Papers.arxiv_2410_01779.polyExpanded_evalOmega`: Cubic offset witness and
  order-$(\deg P + 1)$ expanded polynomial construction.
* `Papers.arxiv_2410_01779.omega3`, `Papers.arxiv_2410_01779.omega3_re`,
  `Papers.arxiv_2410_01779.omega3_im`, `Papers.arxiv_2410_01779.norm_omega3`: Primitive third
  root of unity $\omega_3 = e^{2\pi i / 3}$.
* `Papers.arxiv_2410_01779.paramTriple`, `Papers.arxiv_2410_01779.pseudoOne`,
  `Papers.arxiv_2410_01779.pseudoOne_eval_eq_one`,
  `Papers.arxiv_2410_01779.spectralLoss_add_pseudoOne_mul`: Parameter triples and global
  pseudo-unit $\tilde{\mathbf{1}}$.

## Source correspondence

* Section 5, Theorem 4 (`thm:polyconstruct`) and Appendix D.1: `evalOmega`, `polyConstruct`,
  `polyConstruct_eval_eq_prod`, `polyConstruct_hasZeroSet`, `polyConstruct_eval_on_oneSet`,
  `polyConstruct_hasZeroOneSets_of_scale`, `polyConstruct_exists_scale_hasZeroOneSets`,
  `polyConstruct_cubic_exists_hasZeroOneSets`, `cubicOffset`, `evalSP_cubicOffset`,
  `exists_complex_cube_root`, `polyConstruct_ord`, `polyExpanded`, `polyExpanded_ord`,
  `polyExpanded_eval_cubic`, `polyExpanded_evalOmega`.
* Appendix I (`neurips2025.tex:1029`, pseudo-$1$ property): `pseudoOne`, `pseudoOne_eval_eq_one`,
  `eval_add_pseudoOne_mul`, `spectralLoss_add_pseudoOne_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_01779

open scoped BigOperators

/-! ### Polynomial Construction of Partial Solutions -/

/-- The finite set of complex values $\Omega_R(\mathbf{u}) = \{ r(\mathbf{u}) \mid r \in R \}$
obtained by evaluating a finite collection $R$ of sum potentials on $\mathbf{u}$. -/
noncomputable def evalOmega {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (u : WeightSpace K) : Finset ℂ := by classical exact R.image (fun r => r u)
@[simp] theorem mem_evalOmega {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (s : ℂ) : s ∈ evalOmega R u ↔ ∃ r ∈ R, r u = s := by
  classical simp [evalOmega]
/-- The factored polynomial weight $\boldsymbol{\rho}_R(\mathbf{u}) := \prod_{s \in
\Omega_R(\mathbf{u})} (\mathbf{u} + \hat{\mathbf{s}}(s))$ in $\mathcal{Z}$. -/
noncomputable def polyConstruct {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (sHat : ℂ → WeightSpace K) : WeightSpace K :=
  ∏ s ∈ evalOmega R u, (u + sHat s)
theorem polyConstruct_def {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (sHat : ℂ → WeightSpace K) :
    polyConstruct R u sHat = ∏ s ∈ evalOmega R u, (u + sHat s) := by rfl
/-- Evaluating $r$ on $\boldsymbol{\rho}_R(\mathbf{u})$ yields
$\prod_{s \in \Omega_R(\mathbf{u})} (r(\mathbf{u}) - s)$ whenever $r(\hat{\mathbf{s}}(s)) = -s$.
-/
theorem polyConstruct_eval_eq_prod {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (sHat : ℂ → WeightSpace K) (r : WeightSpace K →+* ℂ)
    (hs : ∀ s ∈ evalOmega R u, r (sHat s) = -s) :
    r (polyConstruct R u sHat) = ∏ s ∈ evalOmega R u, (r u - s) := by
  rw [polyConstruct_def, map_prod]
  exact Finset.prod_congr rfl fun s hs_mem => by rw [map_add, hs s hs_mem, sub_eq_add_neg]
/-- If $r(\hat{\mathbf{s}}(s)) = -s$ for all $r \in R$ and $s \in \Omega_R(\mathbf{u})$, then
$\boldsymbol{\rho}_R(\mathbf{u})$ has $0$-set $R$. -/
theorem polyConstruct_hasZeroSet {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (sHat : ℂ → WeightSpace K)
    (hs : ∀ r ∈ R, ∀ s ∈ evalOmega R u, r (sHat s) = -s) :
    HasZeroSet (polyConstruct R u sHat) (R : Set (WeightSpace K →+* ℂ)) := by
  intro r hr; have hr' : r ∈ R := hr
  rw [polyConstruct_eval_eq_prod R u sHat r (hs r hr')]
  exact Finset.prod_eq_zero ((mem_evalOmega R u (r u)).mpr ⟨r, hr', rfl⟩) (sub_self (r u))
/-- If $\mathbf{u}$ has $1$-set $R_1$ and $r(\hat{\mathbf{s}}(s)) = -s$ on $R_1$, then every
$r \in R_1$ evaluates on $\boldsymbol{\rho}_R(\mathbf{u})$ to $\prod_{s \in \Omega_R(\mathbf{u})}
(1 - s)$, which is nonzero when $1 \notin \Omega_R(\mathbf{u})$. -/
theorem polyConstruct_eval_on_oneSet {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (R₁ : Set (WeightSpace K →+* ℂ)) (u : WeightSpace K) (sHat : ℂ → WeightSpace K)
    (hu : HasOneSet u R₁) (hs : ∀ r ∈ R₁, ∀ s ∈ evalOmega R u, r (sHat s) = -s) :
    (∀ r ∈ R₁, r (polyConstruct R u sHat) = ∏ s ∈ evalOmega R u, (1 - s)) ∧
      ((1 : ℂ) ∉ evalOmega R u → ∏ s ∈ evalOmega R u, (1 - s) ≠ 0) := by
  refine ⟨fun r hr => by rw [polyConstruct_eval_eq_prod R u sHat r (hs r hr), hu r hr], ?_⟩
  intro hnotmem; rw [Finset.prod_ne_zero_iff]
  exact fun s hs_mem hzero => hnotmem ((sub_eq_zero.mp hzero).symm ▸ hs_mem)
/-- Polynomial construction of partial solutions: scaling $\boldsymbol{\rho}_R(\mathbf{u})$ by a
cube root of $(\prod_{s \in \Omega_R(\mathbf{u})} (1 - s))^{-1}$ yields $0/1$-sets $(R, R_1)$. -/
theorem polyConstruct_hasZeroOneSets_of_scale {K : Type*}
    (R : Finset (WeightSpace K →+* ℂ)) (R₁ : Set (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (sHat : ℂ → WeightSpace K) (scale : ℂ) (hu : HasOneSet u R₁)
    (hs : ∀ r ∈ (R : Set (WeightSpace K →+* ℂ)) ∪ R₁, ∀ s ∈ evalOmega R u, r (sHat s) = -s)
    (hscale_hom : ∀ r ∈ (R : Set (WeightSpace K →+* ℂ)) ∪ R₁,
      r (scale • polyConstruct R u sHat) = scale ^ 3 * r (polyConstruct R u sHat))
    (hscale_val : scale ^ 3 * (∏ s ∈ evalOmega R u, (1 - s)) = 1) :
    HasZeroOneSets (scale • polyConstruct R u sHat) (R : Set (WeightSpace K →+* ℂ)) R₁ := by
  have hzero := polyConstruct_hasZeroSet R u sHat (fun r hr => hs r (Or.inl hr))
  have hone := (polyConstruct_eval_on_oneSet R R₁ u sHat hu (fun r hr => hs r (Or.inr hr))).1
  exact ⟨fun r hr => by rw [hscale_hom r (Or.inl hr), hzero r hr, mul_zero],
    fun r hr => by rw [hscale_hom r (Or.inr hr), hone r hr, hscale_val]⟩
/-- Concrete order-$1$ cubic offset weight $\hat{\mathbf{s}}(s) = -c(s)\mathbf{1} \in \mathcal{Z}$
associated to a cube-root map $c : \mathbb{C} \to \mathbb{C}$. -/
def cubicOffset (K : Type*) (c : ℂ → ℂ) (s : ℂ) : WeightSpace K := (-c s) • (1 : WeightSpace K)
theorem cubicOffset_def (K : Type*) (c : ℂ → ℂ) (s : ℂ) :
    cubicOffset K c s = (-c s) • (1 : WeightSpace K) := by rfl
@[simp] theorem cubicOffset_ord (K : Type*) (c : ℂ → ℂ) (s : ℂ) :
    (cubicOffset K c s).ord = 1 := by
  rw [cubicOffset_def, WeightSpace.ord_smul, WeightSpace.ord_one]
/-- Every cubic sum potential evaluates on `cubicOffset K c s` to $-s$ when $c(s)^3 = s$. -/
theorem evalSP_cubicOffset {K : Type*} (c : ℂ → ℂ) (s : ℂ) (hc : (c s) ^ 3 = s)
    (idx : SumPotentialIdx K) (hidx : idx.length = 3) :
    sumPotentialHom idx (cubicOffset K c s) = -s := by
  rw [cubicOffset_def, sumPotentialHom_smul, hidx, map_one, mul_one]; linear_combination -hc
theorem spCross_cubicOffset {K : Type*} (c : ℂ → ℂ) (s : ℂ) (hc : (c s) ^ 3 = s)
    (k₁ k₂ k : K) : spCross k₁ k₂ k (cubicOffset K c s) = -s :=
  evalSP_cubicOffset c s hc (spCrossIdx k₁ k₂ k) rfl
theorem spSelf_cubicOffset {K : Type*} (c : ℂ → ℂ) (s : ℂ) (hc : (c s) ^ 3 = s)
    (p : ParamIndex) (k₁ k₂ k : K) : spSelf p k₁ k₂ k (cubicOffset K c s) = -s :=
  evalSP_cubicOffset c s hc (spSelfIdx p k₁ k₂ k) rfl
/-- Every complex number admits a complex cube root. -/
theorem exists_complex_cube_root : ∃ c : ℂ → ℂ, ∀ s : ℂ, (c s) ^ 3 = s := by
  classical
  refine ⟨fun s => if s = 0 then 0 else Complex.exp (Complex.log s / 3), fun s => ?_⟩
  by_cases hs : s = 0
  · simp [hs]
  · simp only [hs, ↓reduceIte]; rw [← Complex.exp_nat_mul,
      show (3 : ℕ) * (Complex.log s / 3) = Complex.log s by push_cast; ring, Complex.exp_log hs]
/-- The factored construction $\boldsymbol{\rho}_R(\mathbf{u})$ has order
$2^{|\Omega_R(\mathbf{u})|}$ when $\mathbf{u}$ and each $\hat{\mathbf{s}}(s)$ have order $1$. -/
theorem polyConstruct_ord {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (sHat : ℂ → WeightSpace K)
    (hu : u.ord = 1) (hs : ∀ s ∈ evalOmega R u, (sHat s).ord = 1) :
    (polyConstruct R u sHat).ord = 2 ^ (evalOmega R u).card := by
  rw [polyConstruct_def, ← ordHom_apply, map_prod]
  have hterm : ∀ s ∈ evalOmega R u, ordHom K (u + sHat s) = 2 := fun s hs_mem => by
    rw [ordHom_apply, WeightSpace.ord_add, hu, hs s hs_mem]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]
/-- Standalone Theorem 4 (`thm:polyconstruct`): if $1 \notin \Omega_R(\mathbf{u})$ and every
$r \in R \cup R_1$ is cubic homogeneous, there exists a nonzero scale factor making
$\boldsymbol{\rho}_R(\mathbf{u})$ have $0/1$-sets $(R, R_1)$. -/
theorem polyConstruct_exists_scale_hasZeroOneSets {K : Type*}
    (R : Finset (WeightSpace K →+* ℂ)) (R₁ : Set (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (sHat : ℂ → WeightSpace K) (hu : HasOneSet u R₁)
    (h1 : (1 : ℂ) ∉ evalOmega R u)
    (hs : ∀ r ∈ (R : Set (WeightSpace K →+* ℂ)) ∪ R₁, ∀ s ∈ evalOmega R u, r (sHat s) = -s)
    (hcubic : ∀ r ∈ (R : Set (WeightSpace K →+* ℂ)) ∪ R₁,
      ∀ (a : ℂ) (z : WeightSpace K), r (a • z) = a ^ 3 * r z) :
    ∃ scale : ℂ, scale ≠ 0 ∧
      HasZeroOneSets (scale • polyConstruct R u sHat) (R : Set (WeightSpace K →+* ℂ)) R₁ := by
  obtain ⟨c, hc⟩ := exists_complex_cube_root
  let scale : ℂ := c (∏ s ∈ evalOmega R u, (1 - s))⁻¹
  have hcube : scale ^ 3 * (∏ s ∈ evalOmega R u, (1 - s)) = 1 := by
    dsimp [scale]; rw [hc, inv_mul_cancel₀
      ((polyConstruct_eval_on_oneSet R R₁ u sHat hu fun r hr => hs r (Or.inr hr)).2 h1)]
  exact ⟨scale, fun h0 => by rw [h0] at hcube; norm_num at hcube,
    polyConstruct_hasZeroOneSets_of_scale R R₁ u sHat scale hu hs
      (fun r hr => hcubic r hr scale _) hcube⟩
/-- Canonical cubic witness form of Theorem 4 (`thm:polyconstruct`) with
$\hat{\mathbf{s}}(s) = -s^{1/3} \mathbf{1}$ (`cubicOffset`). -/
theorem polyConstruct_cubic_exists_hasZeroOneSets {K : Type*}
    (R : Finset (WeightSpace K →+* ℂ)) (R₁ : Set (WeightSpace K →+* ℂ))
    (u : WeightSpace K) (hu : HasOneSet u R₁) (h1 : (1 : ℂ) ∉ evalOmega R u)
    (hcubic : ∀ r ∈ (R : Set (WeightSpace K →+* ℂ)) ∪ R₁,
      ∃ idx : SumPotentialIdx K, idx.length = 3 ∧ r = sumPotentialHom idx) :
    ∃ (c : ℂ → ℂ) (scale : ℂ), scale ≠ 0 ∧
      HasZeroOneSets (scale • polyConstruct R u (cubicOffset K c))
        (R : Set (WeightSpace K →+* ℂ)) R₁ ∧
      (u.ord = 1 →
        (scale • polyConstruct R u (cubicOffset K c)).ord = 2 ^ (evalOmega R u).card) := by
  obtain ⟨c, hc⟩ := exists_complex_cube_root
  have hs : ∀ r ∈ (R : Set (WeightSpace K →+* ℂ)) ∪ R₁, ∀ s ∈ evalOmega R u,
      r (cubicOffset K c s) = -s := fun r hr s _ => by
    obtain ⟨idx, hlen, rfl⟩ := hcubic r hr; exact evalSP_cubicOffset c s (hc s) idx hlen
  have hsmul : ∀ r ∈ (R : Set (WeightSpace K →+* ℂ)) ∪ R₁,
      ∀ (a : ℂ) (z : WeightSpace K), r (a • z) = a ^ 3 * r z := fun r hr a z => by
    obtain ⟨idx, hlen, rfl⟩ := hcubic r hr; rw [sumPotentialHom_smul, hlen]
  obtain ⟨scale, hne, hzos⟩ := polyConstruct_exists_scale_hasZeroOneSets R R₁ u _ hu h1 hs hsmul
  exact ⟨c, scale, hne, hzos, fun hu1 => by
    rw [WeightSpace.ord_smul, polyConstruct_ord R u (cubicOffset K c) hu1 fun s _ =>
      cubicOffset_ord K c s]⟩
/-- Expanded polynomial weight $\sum_{i=0}^{\deg P} c_i \bullet
(\mathbf{u}^i * \mathbf{1}_k^{\deg P - i})$ using cube roots $c_i^3 = [X^i] P$. -/
noncomputable def polyExpanded {K : Type*} (P : Polynomial ℂ) (c : ℂ → ℂ)
    (u oneK : WeightSpace K) : WeightSpace K :=
  ∑ i ∈ Finset.range (P.natDegree + 1), c (P.coeff i) • (u ^ i * oneK ^ (P.natDegree - i))
theorem polyExpanded_def {K : Type*} (P : Polynomial ℂ) (c : ℂ → ℂ) (u oneK : WeightSpace K) :
    polyExpanded P c u oneK =
      ∑ i ∈ Finset.range (P.natDegree + 1),
        c (P.coeff i) • (u ^ i * oneK ^ (P.natDegree - i)) := by rfl
/-- The expanded polynomial weight has hidden-node order $\deg P + 1$ when
$\mathrm{ord}(\mathbf{u}) = \mathrm{ord}(\mathbf{1}_k) = 1$. -/
theorem polyExpanded_ord {K : Type*} (P : Polynomial ℂ) (c : ℂ → ℂ)
    (u oneK : WeightSpace K) (hu : u.ord = 1) (h1 : oneK.ord = 1) :
    (polyExpanded P c u oneK).ord = P.natDegree + 1 := by
  rw [polyExpanded_def, ← ordHom_apply, map_sum]
  have hterm : ∀ i ∈ Finset.range (P.natDegree + 1),
      ordHom K (c (P.coeff i) • (u ^ i * oneK ^ (P.natDegree - i))) = 1 := fun i _ => by
    rw [ordHom_apply, WeightSpace.ord_smul, ← ordHom_apply, map_mul, map_pow, map_pow,
      ordHom_apply, ordHom_apply, hu, h1, one_pow, one_pow, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
/-- Every cubic homomorphism $r$ with $r(\mathbf{1}_k) = 1$ evaluates `polyExpanded P c u oneK` to
$P(r(\mathbf{u}))$ whenever $c(a)^3 = a$ for all $a \in \mathbb{C}$. -/
theorem polyExpanded_eval_cubic {K : Type*} (P : Polynomial ℂ) (c : ℂ → ℂ)
    (hc : ∀ a : ℂ, (c a) ^ 3 = a) (u oneK : WeightSpace K) (r : WeightSpace K →+* ℂ)
    (hr_one : r oneK = 1) (hr_cubic : ∀ (a : ℂ) (z : WeightSpace K), r (a • z) = a ^ 3 * r z) :
    r (polyExpanded P c u oneK) = P.eval (r u) := by
  rw [polyExpanded_def, map_sum, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hr_cubic, hc, map_mul, map_pow, map_pow, hr_one, one_pow, mul_one]
/-- For $P = \prod_{s \in \Omega_R(\mathbf{u})} (X - s)$, `polyExpanded P c u oneK` has order
$|\Omega_R(\mathbf{u})| + 1$ and evaluates under every cubic $r$ with $r(\mathbf{1}_k) = 1$ to
$\prod_{s \in \Omega_R(\mathbf{u})} (r(\mathbf{u}) - s)$. -/
theorem polyExpanded_evalOmega {K : Type*} (R : Finset (WeightSpace K →+* ℂ))
    (c : ℂ → ℂ) (hc : ∀ a : ℂ, (c a) ^ 3 = a) (u oneK : WeightSpace K)
    (hu : u.ord = 1) (h1 : oneK.ord = 1) :
    let P : Polynomial ℂ := ∏ s ∈ evalOmega R u, (Polynomial.X - Polynomial.C s)
    (polyExpanded P c u oneK).ord = (evalOmega R u).card + 1 ∧
      ∀ r : WeightSpace K →+* ℂ, r oneK = 1 →
        (∀ (a : ℂ) (z : WeightSpace K), r (a • z) = a ^ 3 * r z) →
        r (polyExpanded P c u oneK) = ∏ s ∈ evalOmega R u, (r u - s) := by
  intro P
  have hdeg : P.natDegree = (evalOmega R u).card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun s _ => Polynomial.monic_X_sub_C s)]; simp
  refine ⟨by rw [polyExpanded_ord P c u oneK hu h1, hdeg], fun r hr1 hrc => ?_⟩
  rw [polyExpanded_eval_cubic P c hc u oneK r hr1 hrc, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun s _ => by simp

/-! ### Primitive Third Root of Unity $\omega_3$ -/

/-- The primitive third root of unity $\omega_3 := e^{2\pi i / 3} \in \mathbb{C}$. -/
noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
theorem omega3_def : omega3 = Complex.exp (2 * Real.pi * Complex.I / 3) := by rfl
@[simp] theorem omega3_cubed : omega3 ^ 3 = 1 := by
  rw [omega3_def, ← Complex.exp_nat_mul, show (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) =
    2 * Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]
theorem omega3_ne_one : omega3 ≠ 1 := by
  rw [omega3_def, Ne, Complex.exp_eq_one_iff]; rintro ⟨n, hn⟩
  have h1 : (2 * (Real.pi : ℂ) * Complex.I) * (1 - 3 * (n : ℂ)) = 0 := by
    linear_combination 3 * hn
  rcases mul_eq_zero.mp h1 with hpi0 | hn0
  · simp [Real.pi_ne_zero, Complex.I_ne_zero] at hpi0
  · have hcast : ((1 - 3 * n : ℤ) : ℂ) = 0 := by push_cast; exact hn0
    have : (1 - 3 * n : ℤ) = 0 := Int.cast_eq_zero.mp hcast; omega
theorem omega3_mul_star : omega3 * star omega3 = 1 := by
  rw [omega3_def, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  convert Complex.exp_zero; simp [map_ofNat]; ring
theorem star_omega3_mul : star omega3 * omega3 = 1 := by rw [mul_comm, omega3_mul_star]
theorem star_omega3 : star omega3 = omega3 ^ 2 := by
  calc star omega3 = omega3 ^ 3 * star omega3 := by rw [omega3_cubed, one_mul]
    _ = omega3 ^ 2 * (omega3 * star omega3) := by ring
    _ = omega3 ^ 2 := by rw [omega3_mul_star, mul_one]
theorem star_omega3_sq : (star omega3) ^ 2 = omega3 := by
  calc (star omega3) ^ 2 = omega3 ^ 3 * omega3 := by rw [star_omega3]; ring
    _ = omega3 := by rw [omega3_cubed, one_mul]
theorem star_omega3_cubed : (star omega3) ^ 3 = 1 := by
  rw [← star_pow, omega3_cubed, star_one]
theorem one_add_omega3_add_omega3_sq : 1 + omega3 + omega3 ^ 2 = 0 := by
  have hfac : (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = 0 := by
    calc (omega3 - 1) * (1 + omega3 + omega3 ^ 2) = omega3 ^ 3 - 1 := by ring
      _ = 0 := by rw [omega3_cubed, sub_self]
  exact (mul_eq_zero.mp hfac).resolve_left fun h1 => omega3_ne_one (sub_eq_zero.mp h1)
theorem one_add_omega3_add_star_omega3 : 1 + omega3 + star omega3 = 0 := by
  rw [star_omega3]; exact one_add_omega3_add_omega3_sq
theorem omega3_eq_exp_ofReal :
    omega3 = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  rw [omega3_def]; congr 1; push_cast; ring
@[simp] theorem omega3_re : omega3.re = -1 / 2 := by
  rw [omega3_eq_exp_ofReal, Complex.exp_ofReal_mul_I_re]
  have harg : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
@[simp] theorem omega3_im : omega3.im = Real.sqrt 3 / 2 := by
  rw [omega3_eq_exp_ofReal, Complex.exp_ofReal_mul_I_im]
  have harg : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
theorem star_omega3_re : (star omega3).re = -1 / 2 := by
  rw [Complex.star_def, Complex.conj_re, omega3_re]
theorem star_omega3_im : (star omega3).im = -(Real.sqrt 3 / 2) := by
  rw [Complex.star_def, Complex.conj_im, omega3_im]
@[simp] theorem norm_omega3 : ‖omega3‖ = 1 := by
  rw [omega3_eq_exp_ofReal, Complex.norm_exp_ofReal_mul_I]
theorem norm_star_omega3 : ‖star omega3‖ = 1 := by rw [norm_star, norm_omega3]
/-- Any unit-modulus complex number $z$ satisfies $z \bar{z} = 1$. -/
theorem norm_one_mul_star {z : ℂ} (hz : ‖z‖ = 1) : z * star z = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz, one_pow,
    Complex.ofReal_one]

/-! ### Parameter Triples and Global Pseudo-Unit -/

/-- Helper mapping a triple $(a, b, c) \in \mathbb{C}^3$ to a function on `ParamIndex`. -/
def paramTriple (a b c : ℂ) : ParamIndex → ℂ | .a => a | .b => b | .c => c
@[simp] theorem paramTriple_a (a b c : ℂ) : paramTriple a b c .a = a := by rfl
@[simp] theorem paramTriple_b (a b c : ℂ) : paramTriple a b c .b = b := by rfl
@[simp] theorem paramTriple_c (a b c : ℂ) : paramTriple a b c .c = c := by rfl
@[simp] theorem star_paramTriple (a b c : ℂ) (p : ParamIndex) :
    star (paramTriple a b c p) = paramTriple (star a) (star b) (star c) p := by cases p <;> rfl
/-- The global pseudo-unit $\tilde{\mathbf{1}} \in \mathcal{Z}$ of order $1$ with entries
$(-1, -1, 1)$ across all frequencies. -/
def pseudoOne (K : Type*) : WeightSpace K :=
  WeightSpace.ofRaw (fun p _ (_ : Fin 1) => paramTriple (-1) (-1) 1 p)
theorem pseudoOne_def (K : Type*) :
    pseudoOne K = WeightSpace.ofRaw (fun p _ (_ : Fin 1) => paramTriple (-1) (-1) 1 p) := by rfl
@[simp] theorem pseudoOne_ord (K : Type*) : (pseudoOne K).ord = 1 := by rfl
theorem pseudoOne_isHermitian (K : Type*) [Neg K] : (pseudoOne K).IsHermitian := by
  intro p _ _; cases p <;> simp
@[simp] theorem spCross_pseudoOne {K : Type*} (k₁ k₂ k : K) :
    spCross k₁ k₂ k (pseudoOne K) = 1 := by rw [pseudoOne_def, spCross_ofRaw]; simp
@[simp] theorem spSelf_pseudoOne {K : Type*} (p : ParamIndex) (k₁ k₂ k : K) :
    spSelf p k₁ k₂ k (pseudoOne K) = 1 := by rw [pseudoOne_def, spSelf_ofRaw]; cases p <;> simp
/-- Every sum potential $r \in R_{\mathrm{g}} \cup R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$
evaluates to $1$ on the global pseudo-unit $\tilde{\mathbf{1}}$. -/
theorem pseudoOne_eval_eq_one {K : Type*} [AddCommGroup K] (r : WeightSpace K →+* ℂ)
    (hr : r ∈ setRg K ∪ setRc K ∪ setRn K ∪ setRstar K) : r (pseudoOne K) = 1 := by
  rcases hr with ((⟨k, _, rfl⟩ | ⟨k₁, k₂, k, _, rfl⟩) | ⟨p, _, k', k, rfl⟩) |
    ⟨p, _, m, k', k, _, rfl⟩
  · exact spCross_pseudoOne k k k
  · exact spCross_pseudoOne k₁ k₂ k
  · exact spSelf_pseudoOne p k' (-k') k
  · exact spSelf_pseudoOne p k' (m - k') k
/-- Replacing $\mathbf{z}_2$ by $\tilde{\mathbf{1}} * \mathbf{z}_2$ inside a sum leaves every
potential $r \in R_{\mathrm{g}} \cup R_{\mathrm{c}} \cup R_{\mathrm{n}} \cup R_*$ unchanged. -/
theorem eval_add_pseudoOne_mul {K : Type*} [AddCommGroup K] (z₁ z₂ : WeightSpace K)
    (r : WeightSpace K →+* ℂ) (hr : r ∈ setRg K ∪ setRc K ∪ setRn K ∪ setRstar K) :
    r (z₁ + pseudoOne K * z₂) = r (z₁ + z₂) := by
  rw [map_add, map_mul, pseudoOne_eval_eq_one r hr, one_mul, map_add]
/-- The spectral loss is invariant under replacing $\mathbf{z}_2$ by
$\tilde{\mathbf{1}} * \mathbf{z}_2$ in $\mathbf{z}_1 + \mathbf{z}_2$. -/
theorem spectralLoss_add_pseudoOne_mul {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    (z₁ z₂ : WeightSpace K) : spectralLoss (z₁ + pseudoOne K * z₂) = spectralLoss (z₁ + z₂) := by
  have hcross : ∀ k₁ k₂ k : K,
      spCross k₁ k₂ k (z₁ + pseudoOne K * z₂) = spCross k₁ k₂ k (z₁ + z₂) :=
    fun k₁ k₂ k => by simp [map_add, map_mul]
  have hself : ∀ (p : ParamIndex) (k₁ k₂ k : K),
      spSelf p k₁ k₂ k (z₁ + pseudoOne K * z₂) = spSelf p k₁ k₂ k (z₁ + z₂) :=
    fun p k₁ k₂ k => by simp [map_add, map_mul]
  have hat : ∀ k : K, spectralLossAt (z₁ + pseudoOne K * z₂) k = spectralLossAt (z₁ + z₂) k := by
    intro k
    change -2 * spCross k k k _ + (∑ k₁ : K, ∑ k₂ : K, (‖spCross k₁ k₂ k _‖ : ℂ) ^ 2) +
        (1 / 4 : ℂ) * (‖∑ k' : K, (spSelf .a k' (-k') k _ + spSelf .b k' (-k') k _)‖ : ℂ) ^ 2 +
        (1 / 4 : ℂ) * ∑ m ∈ Finset.univ.erase (0 : K),
          ((‖∑ k' : K, spSelf .a k' (m - k') k _‖ : ℂ) ^ 2 +
            (‖∑ k' : K, spSelf .b k' (m - k') k _‖ : ℂ) ^ 2) = _
    simp only [hcross, hself]; rfl
  change ((Fintype.card K : ℂ)⁻¹) * (∑ k ∈ Finset.univ.erase (0 : K), spectralLossAt _ k) +
      ((Fintype.card K : ℂ) - 1) / (Fintype.card K : ℂ) = _
  simp only [hat]; rfl

end Papers.arxiv_2410_01779
