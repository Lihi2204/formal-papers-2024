module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ognyan Kounchev, Hermann Render, and Tsvetomir Tsachev, "Inequalities for exponential polynomials
with applications to moment sequences", arXiv:2409.18136 (arXiv:2409.18136v1),
https://arxiv.org/abs/2409.18136v1 (DOI: https://doi.org/10.4310/arkiv.2026.v64.n2.a5).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2409_18136.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Data.Finset.Max
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Set.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2409_18136.Basis

/-!
# Conjugation Closure, Extended Chebyshev Spaces, and Fundamental Inequalities

Formalization of Section 3 (first half) of `arXiv:2409.18136v1`:
- Characterization of conjugation-closed $E_{\Lambda_n}$ via permutation symmetry
  $\overline{\lambda_j} = \lambda_{\sigma(j)}$.
- `Prop1`: conjugate-symmetric exponent vectors $\Lambda_n$ yield real-valued $\Phi_{\Lambda_n}$.
- `Prop2`: real exponent vectors $\Lambda_n \in \mathbb{R}^{n+1}$ yield extended Chebyshev spaces
  $E_{\Lambda_n}$ on $\mathbb{R}$ and strictly positive $\Phi_{\Lambda_n}(t) > 0$ for $t > 0$.
- `ThmMicc`: extended Chebyshev spaces on $[0, B)$ yield $\Phi_{\Lambda_n} > 0$, monotonicity of
  $\Phi_{\Lambda_n}' / \Phi_{\Lambda_n}$, and $\Phi_{\Lambda_n}'' \Phi_{\Lambda_n} \le
  (\Phi_{\Lambda_n}')^2$ on $(0, B)$.

## Main declarations

- `Papers.arxiv_2409_18136.star_comp_mem_expPolySpace_iff`
- `Papers.arxiv_2409_18136.fundamentalFun_im_eq_zero_of_conj`,
  `Papers.arxiv_2409_18136.fundamentalFun_im_eq_zero_iff_conj` (`Prop1` and its converse)
- `Papers.arxiv_2409_18136.IsExtendedChebyshevSpace`,
  `Papers.arxiv_2409_18136.isExtendedChebyshevSpace_def`,
  `Papers.arxiv_2409_18136.IsExtendedChebyshevSpace.mono`,
  `Papers.arxiv_2409_18136.finite_zeros_of_isExtendedChebyshevSpace`
- `Papers.arxiv_2409_18136.isExtendedChebyshevSpace_of_real`,
  `Papers.arxiv_2409_18136.isExtendedChebyshevSpace_Ico_of_real`,
  `Papers.arxiv_2409_18136.fundamentalFun_pos_of_real` (`Prop2`)
- `Papers.arxiv_2409_18136.fundamentalFun_pos_of_chebyshev`,
  `Papers.arxiv_2409_18136.deriv_div_fundamentalFun_antitoneOn`,
  `Papers.arxiv_2409_18136.deriv_div_fundamentalFun_strictAntiOn`,
  `Papers.arxiv_2409_18136.secondDeriv_mul_le_deriv_sq_of_chebyshev`,
  `Papers.arxiv_2409_18136.secondDeriv_mul_lt_deriv_sq_of_chebyshev` (`ThmMicc`)

## Source correspondence

- `main.tex` (`arXiv:2409.18136v1`):
  - Section 3 (lines 588–681): conjugation-closure characterization, `Prop1`, `Prop2`, `ThmMicc`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2409_18136

open scoped BigOperators

private theorem contDiff_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv'

private theorem contDiff_iteratedDeriv_real {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) (k : ℕ) :
    ContDiff ℝ ⊤ (iteratedDeriv k f) := by
  induction k with
  | zero => simpa using hf
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv'

/-! ### Conjugation closure and `Prop1` -/

section Prop1

/-- $E_{\Lambda_n}$ is closed under pointwise complex conjugation iff $\Lambda_n$ equals
$\overline{\Lambda_n}$ up to a permutation of indices (`main.tex`, Section 3). -/
theorem star_comp_mem_expPolySpace_iff {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    (∀ f ∈ expPolySpace Λ, (star ∘ f) ∈ expPolySpace Λ) ↔
      ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j) := by
  classical
  constructor
  · intro hclosed
    have hle : ∀ μ : ℂ, freqMult Λ μ ≤ freqMult Λ (star μ) := by
      intro μ
      rcases Nat.eq_zero_or_pos (freqMult Λ μ) with hc | hc
      · rw [hc]; exact Nat.zero_le _
      · set s := freqMult Λ μ - 1
        have hs_lt : s < freqMult Λ μ := Nat.sub_lt hc zero_lt_one
        have hf : monomExpFun μ s ∈ expPolySpace Λ :=
          (monomExpFun_mem_expPolySpace_iff Λ μ s).mpr hs_lt
        have hf_star : (star ∘ monomExpFun μ s) ∈ expPolySpace Λ := hclosed _ hf
        have hstar_eq : (star ∘ monomExpFun μ s) = monomExpFun (star μ) s := by
          ext t
          simp [monomExpFun_def, map_pow, Complex.conj_ofReal, ← Complex.exp_conj]
        rw [hstar_eq] at hf_star
        have hlt_star := (monomExpFun_mem_expPolySpace_iff Λ (star μ) s).mp hf_star
        omega
    have hcard : ∀ c : ℂ,
        Fintype.card { j : Fin (n + 1) // star (Λ j) = c } =
          Fintype.card { j : Fin (n + 1) // Λ j = c } := fun c ↦ by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have hfilt : (Finset.univ.filter fun j : Fin (n + 1) ↦ star (Λ j) = c) =
          Finset.univ.filter fun j : Fin (n + 1) ↦ Λ j = star c := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ by rw [← h, star_star], fun h ↦ by rw [h, star_star]⟩
      rw [hfilt, ← freqMult_def Λ (star c), ← freqMult_def Λ c]
      exact le_antisymm (by simpa using hle (star c)) (hle c)
    refine ⟨Equiv.ofFiberEquiv fun c ↦ Fintype.equivOfCardEq (hcard c), fun j ↦ ?_⟩
    exact (Equiv.ofFiberEquiv_map (fun c ↦ Fintype.equivOfCardEq (hcard c)) j).symm
  · intro hconj _ hf
    exact star_comp_mem_expPolySpace hconj hf

/-- Conjugate symmetry of $\Lambda_n$ implies $\Phi_{\Lambda_n}(t)$ is real-valued for all
$t \in \mathbb{R}$ (`Prop1`). -/
theorem fundamentalFun_im_eq_zero_of_conj {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j)) (t : ℝ) :
    (fundamentalFun Λ t).im = 0 := by
  obtain ⟨σ, hσ⟩ := hconj
  have hstar_eq : star ∘ Λ = Λ ∘ σ := funext hσ
  have hconj_val := fundamentalFun_conj Λ t
  rw [hstar_eq, fundamentalFun_perm Λ σ] at hconj_val
  exact Complex.conj_eq_iff_im.mp hconj_val.symm

/-- Sharp equivalence upgrading `Prop1`: $\Phi_{\Lambda_n}(t)$ is real-valued for all
$t \in \mathbb{R}$ iff $\Lambda_n$ equals $\overline{\Lambda_n}$ up to a permutation. -/
theorem fundamentalFun_im_eq_zero_iff_conj {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    (∀ t : ℝ, (fundamentalFun Λ t).im = 0) ↔
      ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j) := by
  refine ⟨fun hreal ↦ (star_comp_mem_expPolySpace_iff Λ).mp fun f hf ↦ ?_,
    fun hconj t ↦ fundamentalFun_im_eq_zero_of_conj hconj t⟩
  let u : expPolySpace Λ := ⟨f, hf⟩
  have hu := ((expPolyBasis Λ).sum_repr u).symm
  have hstar_basis : ∀ (k : Fin (n + 1)) (t : ℝ), star (basisFun Λ k t) = basisFun Λ k t := by
    intro k t
    rw [basisFun_def, star_mul', star_natCast, Complex.star_def,
      Complex.conj_eq_iff_im.mpr (iteratedDeriv_fundamentalFun_im_eq_zero hreal (n - k.val) t)]
  have hf_star : (star ∘ f) =
      ∑ k : Fin (n + 1), star ((expPolyBasis Λ).repr u k) • basisFun Λ k := by
    ext t
    have ht : star (f t) =
        star (((∑ k : Fin (n + 1), (expPolyBasis Λ).repr u k • expPolyBasis Λ k :
          expPolySpace Λ) : ℝ → ℂ) t) :=
      congrArg (fun w : expPolySpace Λ ↦ star ((w : ℝ → ℂ) t)) hu
    simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
      smul_eq_mul, expPolyBasis_apply] at ht ⊢
    rw [Function.comp_apply, ht, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [star_mul', hstar_basis]
  rw [hf_star]
  exact Submodule.sum_mem _ fun k _ ↦
    (expPolySpace Λ).smul_mem _ (basisFun_mem_expPolySpace Λ k)

end Prop1

/-! ### `Prop2`: extended Chebyshev spaces and positivity for real exponents -/

section Prop2

/-- An exponential polynomial space $E_{\Lambda_n}$ is an *extended Chebyshev space* over an
interval $I \subseteq \mathbb{R}$ if every nonzero $f \in E_{\Lambda_n}$ has at most $n$ zeros
in $I$ counted with multiplicity. -/
@[expose] def IsExtendedChebyshevSpace {n : ℕ} (Λ : Fin (n + 1) → ℂ) (I : Set ℝ) : Prop :=
  ∀ f ∈ expPolySpace Λ, f ≠ 0 →
    ∀ (S : Finset ℝ) (m : ℝ → ℕ),
      (∀ x ∈ S, x ∈ I ∧ 1 ≤ m x ∧ ∀ j < m x, iteratedDeriv j f x = 0) →
      ∑ x ∈ S, m x ≤ n

/-- Unfolding equivalence for `IsExtendedChebyshevSpace`. -/
theorem isExtendedChebyshevSpace_def {n : ℕ} (Λ : Fin (n + 1) → ℂ) (I : Set ℝ) :
    IsExtendedChebyshevSpace Λ I ↔
      ∀ f ∈ expPolySpace Λ, f ≠ 0 →
        ∀ (S : Finset ℝ) (m : ℝ → ℕ),
          (∀ x ∈ S, x ∈ I ∧ 1 ≤ m x ∧ ∀ j < m x, iteratedDeriv j f x = 0) →
          ∑ x ∈ S, m x ≤ n := Iff.rfl

/-- `IsExtendedChebyshevSpace` is monotone under shrinking the domain $I$. -/
theorem IsExtendedChebyshevSpace.mono {n : ℕ} {Λ : Fin (n + 1) → ℂ} {I J : Set ℝ}
    (hIJ : I ⊆ J) (hJ : IsExtendedChebyshevSpace Λ J) :
    IsExtendedChebyshevSpace Λ I :=
  fun f hf hf0 S m hm ↦ hJ f hf hf0 S m fun x hx ↦ ⟨hIJ (hm x hx).1, (hm x hx).2⟩

/-- In an extended Chebyshev space $E_{\Lambda_n}$ over $I$, every nonzero $f \in E_{\Lambda_n}$
has a finite zero set in $I$ of cardinality at most $n$. -/
theorem finite_zeros_of_isExtendedChebyshevSpace {n : ℕ} {Λ : Fin (n + 1) → ℂ} {I : Set ℝ}
    (hcheb : IsExtendedChebyshevSpace Λ I) {f : ℝ → ℂ} (hf : f ∈ expPolySpace Λ)
    (hf0 : f ≠ 0) :
    {x ∈ I | f x = 0}.Finite ∧ Set.ncard {x ∈ I | f x = 0} ≤ n := by
  have hfin : {x ∈ I | f x = 0}.Finite := by
    by_contra hinf
    obtain ⟨S, hSsub, hScard⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 1)
    have hle := hcheb f hf hf0 S (fun _ ↦ 1) fun x hx ↦ by
      obtain ⟨hxI, hfx0⟩ := hSsub hx
      refine ⟨hxI, le_rfl, fun j hj ↦ ?_⟩
      rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]
      exact hfx0
    simp only [Finset.sum_const, smul_eq_mul, mul_one, hScard] at hle
    omega
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hle := hcheb f hf hf0 hfin.toFinset (fun _ ↦ 1) fun x hx ↦ by
    obtain ⟨hxI, hfx0⟩ := hfin.mem_toFinset.mp hx
    refine ⟨hxI, le_rfl, fun j hj ↦ ?_⟩
    rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]
    exact hfx0
  simpa using hle

private theorem iteratedDeriv_ofReal_comp {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ (g t : ℂ)) x = ((iteratedDeriv j g x : ℝ) : ℂ) := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hfun : iteratedDeriv j (fun t : ℝ ↦ (g t : ℂ)) =
        fun t : ℝ ↦ ((iteratedDeriv j g t : ℝ) : ℂ) := funext ih
    rw [hfun]
    have hd : DifferentiableAt ℝ (iteratedDeriv j g) x :=
      ((contDiff_iteratedDeriv_real hg j).differentiable (by simp)).differentiableAt
    have hdc : HasDerivAt (fun t : ℝ ↦ ((iteratedDeriv j g t : ℝ) : ℂ))
        ((deriv (iteratedDeriv j g) x : ℝ) : ℂ) x :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt
    exact hdc.deriv

private theorem expDiffStep_real_ofReal (μ : ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g) :
    expDiffStep (μ : ℂ) (fun t : ℝ ↦ (g t : ℂ)) =
      fun t : ℝ ↦ ((deriv g t - μ * g t : ℝ) : ℂ) := by
  ext t
  rw [expDiffStep_def]
  have hd : DifferentiableAt ℝ g t := (hg.differentiable (by simp)).differentiableAt
  have hdc : HasDerivAt (fun s : ℝ ↦ (g s : ℂ)) ((deriv g t : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  rw [hdc.deriv]
  push_cast
  ring

private theorem expDiffOp_ofReal_re_im :
    ∀ {m : ℕ} (Λ : Fin m → ℝ) {f : ℝ → ℂ}, ContDiff ℝ ⊤ f →
      expDiffOp (Complex.ofReal ∘ Λ) f = 0 →
      expDiffOp (Complex.ofReal ∘ Λ) (fun t : ℝ ↦ ((f t).re : ℂ)) = 0 ∧
        expDiffOp (Complex.ofReal ∘ Λ) (fun t : ℝ ↦ ((f t).im : ℂ)) = 0
  | 0, _, f, _, hf0 => by
    simp only [expDiffOp_zero] at hf0 ⊢
    refine ⟨?_, ?_⟩ <;> ext t <;> simp [congrFun hf0 t]
  | m + 1, Λ, f, hfc, hf0 => by
    simp only [expDiffOp_succ] at hf0 ⊢
    have hinit : Fin.init (Complex.ofReal ∘ Λ) = Complex.ofReal ∘ Fin.init Λ := rfl
    have hlast : (Complex.ofReal ∘ Λ) (Fin.last m) = (Λ (Fin.last m) : ℂ) := rfl
    rw [hinit, hlast] at hf0 ⊢
    have hstep_re : expDiffStep (Λ (Fin.last m) : ℂ) (fun t : ℝ ↦ ((f t).re : ℂ)) =
        fun t : ℝ ↦ (((expDiffStep (Λ (Fin.last m) : ℂ) f t).re : ℝ) : ℂ) := by
      ext t
      have hd : DifferentiableAt ℝ f t := (hfc.differentiable (by simp)).differentiableAt
      have hd_re : HasDerivAt (fun u : ℝ ↦ (f u).re) (deriv f t).re t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      have hd_c : HasDerivAt (fun u : ℝ ↦ ((f u).re : ℂ)) (((deriv f t).re : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_re
      rw [expDiffStep_def, expDiffStep_def, hd_c.deriv]
      simp
    have hstep_im : expDiffStep (Λ (Fin.last m) : ℂ) (fun t : ℝ ↦ ((f t).im : ℂ)) =
        fun t : ℝ ↦ (((expDiffStep (Λ (Fin.last m) : ℂ) f t).im : ℝ) : ℂ) := by
      ext t
      have hd : DifferentiableAt ℝ f t := (hfc.differentiable (by simp)).differentiableAt
      have hd_im : HasDerivAt (fun u : ℝ ↦ (f u).im) (deriv f t).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      have hd_c : HasDerivAt (fun u : ℝ ↦ ((f u).im : ℂ)) (((deriv f t).im : ℝ) : ℂ) t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd_im
      rw [expDiffStep_def, expDiffStep_def, hd_c.deriv]
      simp
    have ih := expDiffOp_ofReal_re_im (Fin.init Λ) (contDiff_expDiffStep hfc) hf0
    rw [hstep_re, hstep_im]
    exact ih

private def HasZeroMultiplicityAt (g : ℝ → ℝ) (x : ℝ) (k : ℕ) : Prop :=
  ∀ j < k, iteratedDeriv j g x = 0

private theorem HasZeroMultiplicityAt.apply_eq_zero {g : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (h : HasZeroMultiplicityAt g x k) (hk : 1 ≤ k) : g x = 0 := by
  simpa [iteratedDeriv_zero] using h 0 (by omega)

private theorem hasZeroMultiplicityAt_deriv {g : ℝ → ℝ} {x : ℝ} {k : ℕ}
    (h : HasZeroMultiplicityAt g x k) : HasZeroMultiplicityAt (deriv g) x (k - 1) := by
  intro j hj
  rw [← iteratedDeriv_succ']
  exact h (j + 1) (by omega)

private theorem hasZeroMultiplicityAt_exp_mul_of {c x : ℝ} :
    ∀ {k : ℕ} {g : ℝ → ℝ}, ContDiff ℝ ⊤ g → HasZeroMultiplicityAt g x k →
      HasZeroMultiplicityAt (fun t ↦ Real.exp (c * t) * g t) x k
  | 0, _, _, _ => fun _ hj ↦ absurd hj (Nat.not_lt_zero _)
  | k + 1, g, hg, h => by
    let u : ℝ → ℝ := fun t ↦ c * g t + deriv g t
    have hu_cont : ContDiff ℝ ⊤ u := (contDiff_const.mul hg).add hg.deriv'
    have hderiv : deriv (fun t ↦ Real.exp (c * t) * g t) = fun t ↦ Real.exp (c * t) * u t := by
      ext t
      have hd_g : HasDerivAt g (deriv g t) t :=
        ((hg.differentiable (by simp)).differentiableAt).hasDerivAt
      have hd_e : HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp
      have hd := (hd_e.mul hd_g).deriv
      change deriv (fun t ↦ Real.exp (c * t) * g t) t = _ at hd
      rw [hd]
      simp only [u]
      ring
    have hu_zero : HasZeroMultiplicityAt u x k := by
      intro j hj
      have h1 : ContDiffAt ℝ j (fun t ↦ c * g t) x :=
        ((contDiff_const.mul hg).of_le le_top).contDiffAt
      have h2 : ContDiffAt ℝ j (deriv g) x := (hg.deriv'.of_le le_top).contDiffAt
      have hadd := iteratedDeriv_fun_add h1 h2
      have hgj : iteratedDeriv j g x = 0 := h j (by omega)
      have hdgj : iteratedDeriv j (deriv g) x = 0 := by
        rw [← iteratedDeriv_succ']
        exact h (j + 1) (by omega)
      change iteratedDeriv j (fun t ↦ c * g t + deriv g t) x = 0
      rw [hadd, iteratedDeriv_const_mul_field, hgj, hdgj]
      ring
    have ih := hasZeroMultiplicityAt_exp_mul_of (c := c) hu_cont hu_zero
    intro j hj
    cases j with
    | zero =>
      simp [iteratedDeriv_zero, h.apply_eq_zero (Nat.succ_le_succ (Nat.zero_le k))]
    | succ j =>
      rw [iteratedDeriv_succ', hderiv]
      exact ih j (by omega)

private theorem hasZeroMultiplicityAt_exp_mul_iff {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    (c x : ℝ) (k : ℕ) :
    HasZeroMultiplicityAt (fun t ↦ Real.exp (c * t) * g t) x k ↔
      HasZeroMultiplicityAt g x k := by
  refine ⟨fun h ↦ ?_, hasZeroMultiplicityAt_exp_mul_of hg⟩
  have hh_cont : ContDiff ℝ ⊤ (fun t ↦ Real.exp (c * t) * g t) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hg
  have hback := hasZeroMultiplicityAt_exp_mul_of (c := -c) hh_cont h
  have heq : (fun t ↦ Real.exp (-c * t) * (Real.exp (c * t) * g t)) = g := by
    ext t
    rw [← mul_assoc, ← Real.exp_add]
    simp
  rwa [heq] at hback

private theorem exists_finset_zeroMultiplicity_deriv_aux {h : ℝ → ℝ} (hh : ContDiff ℝ ⊤ h)
    {S : Finset ℝ} (hS : S.Nonempty) {m : ℝ → ℕ}
    (hm : ∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt h x (m x)) :
    ∃ (S' : Finset ℝ) (m' : ℝ → ℕ),
      (∀ y ∈ S', y ≤ S.max' hS) ∧
      (∀ y ∈ S', 1 ≤ m' y ∧ HasZeroMultiplicityAt (deriv h) y (m' y)) ∧
      ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact absurd hS Finset.not_nonempty_empty
  | insert b S₀ hb ih =>
    have hbS₀ : b ∉ S₀ := fun hmem ↦ lt_irrefl b (hb b hmem)
    have hmax_eq : (insert b S₀).max' hS = b := by
      refine le_antisymm ?_ (Finset.le_max' _ b (Finset.mem_insert_self b S₀))
      refine Finset.max'_le _ _ _ fun x hx ↦ ?_
      rcases Finset.mem_insert.mp hx with rfl | hx₀
      · exact le_rfl
      · exact (hb x hx₀).le
    have hmb := hm b (Finset.mem_insert_self b S₀)
    have hmb_pos : 1 ≤ m b := hmb.1
    rcases S₀.eq_empty_or_nonempty with rfl | hS₀
    · by_cases hmb1 : m b = 1
      · refine ⟨∅, fun _ ↦ 0, by simp, by simp, ?_⟩
        simp [hmb1]
      · refine ⟨{b}, fun x ↦ m x - 1, ?_, ?_, ?_⟩
        · intro y hy
          rw [Finset.mem_singleton.mp hy, hmax_eq]
        · intro y hy
          rw [Finset.mem_singleton.mp hy]
          exact ⟨by dsimp only; omega, hasZeroMultiplicityAt_deriv hmb.2⟩
        · rw [Finset.sum_insert hbS₀, Finset.sum_empty, Finset.sum_singleton]
          omega
    · obtain ⟨S₀', m₀', hle₀, hm₀', hsum₀⟩ := ih hS₀ fun x hx ↦
        hm x (Finset.mem_insert_of_mem hx)
      let a := S₀.max' hS₀
      have ha_mem : a ∈ S₀ := S₀.max'_mem hS₀
      have hab : a < b := hb a ha_mem
      have hha : h a = 0 := (hm a (Finset.mem_insert_of_mem ha_mem)).2.apply_eq_zero
        (hm a (Finset.mem_insert_of_mem ha_mem)).1
      have hhb : h b = 0 := hmb.2.apply_eq_zero hmb.1
      obtain ⟨c, ⟨hac, hcb⟩, hdc⟩ := exists_deriv_eq_zero hab hh.continuous.continuousOn
        (hha.trans hhb.symm)
      have hc_not_mem : c ∉ S₀' := fun hc ↦ not_lt_of_ge (hle₀ c hc) hac
      have hb_not_mem : b ∉ S₀' := fun hbm ↦ not_lt_of_ge (hle₀ b hbm) hab
      have hcb_ne : b ≠ c := hcb.ne'
      have hmul_c : HasZeroMultiplicityAt (deriv h) c 1 := by
        intro j hj
        rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]
        exact hdc
      by_cases hmb1 : m b = 1
      · refine ⟨insert c S₀', Function.update m₀' c 1, ?_, ?_, ?_⟩
        · intro y hy
          rw [hmax_eq]
          rcases Finset.mem_insert.mp hy with rfl | hy₀
          · exact hcb.le
          · exact (hle₀ y hy₀).trans hab.le
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy₀
          · simp [hmul_c]
          · have hyc : y ≠ c := fun h ↦ hc_not_mem (h ▸ hy₀)
            simpa [Function.update_of_ne hyc] using hm₀' y hy₀
        · rw [Finset.sum_insert hbS₀, Finset.sum_insert hc_not_mem, Function.update_self]
          have hsum_eq : ∑ y ∈ S₀', Function.update m₀' c 1 y = ∑ y ∈ S₀', m₀' y := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hyc : y ≠ c := fun h ↦ hc_not_mem (h ▸ hy)
            exact Function.update_of_ne hyc _ _
          rw [hsum_eq]
          omega
      · let m' := Function.update (Function.update m₀' c 1) b (m b - 1)
        have hb_not_cS₀' : b ∉ insert c S₀' := by
          simp [hcb_ne, hb_not_mem]
        refine ⟨insert b (insert c S₀'), m', ?_, ?_, ?_⟩
        · intro y hy
          rw [hmax_eq]
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · exact le_rfl
          · rcases Finset.mem_insert.mp hy1 with rfl | hy₀
            · exact hcb.le
            · exact (hle₀ y hy₀).trans hab.le
        · intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy1
          · simp only [m', Function.update_self]
            exact ⟨by omega, hasZeroMultiplicityAt_deriv hmb.2⟩
          · rcases Finset.mem_insert.mp hy1 with rfl | hy₀
            · simp only [m', Function.update_of_ne hcb_ne.symm, Function.update_self]
              exact ⟨le_rfl, hmul_c⟩
            · have hyb : y ≠ b := fun h ↦ hb_not_mem (h ▸ hy₀)
              have hyc : y ≠ c := fun h ↦ hc_not_mem (h ▸ hy₀)
              simpa [m', Function.update_of_ne hyb, Function.update_of_ne hyc] using hm₀' y hy₀
        · rw [Finset.sum_insert hbS₀, Finset.sum_insert hb_not_cS₀',
            Finset.sum_insert hc_not_mem]
          have hmb' : m' b = m b - 1 := by simp [m']
          have hmc' : m' c = 1 := by simp [m', Function.update_of_ne hcb_ne.symm]
          have hsum_eq : ∑ y ∈ S₀', m' y = ∑ y ∈ S₀', m₀' y := by
            refine Finset.sum_congr rfl fun y hy ↦ ?_
            have hyb : y ≠ b := fun h ↦ hb_not_mem (h ▸ hy)
            have hyc : y ≠ c := fun h ↦ hc_not_mem (h ▸ hy)
            simp [m', Function.update_of_ne hyb, Function.update_of_ne hyc]
          rw [hmb', hmc', hsum_eq]
          omega

private theorem exists_finset_zeroMultiplicity_deriv_of_contDiff {h : ℝ → ℝ}
    (hh : ContDiff ℝ ⊤ h) {S : Finset ℝ} (hS : S.Nonempty) {m : ℝ → ℕ}
    (hm : ∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt h x (m x)) :
    ∃ (S' : Finset ℝ) (m' : ℝ → ℕ),
      (∀ y ∈ S', 1 ≤ m' y ∧ HasZeroMultiplicityAt (deriv h) y (m' y)) ∧
      ∑ x ∈ S, m x ≤ (∑ y ∈ S', m' y) + 1 := by
  obtain ⟨S', m', _, hm', hsum⟩ := exists_finset_zeroMultiplicity_deriv_aux hh hS hm
  exact ⟨S', m', hm', hsum⟩

private theorem hasZeroMultiplicityAt_of_ofReal {g : ℝ → ℝ} (hg : ContDiff ℝ ⊤ g)
    {x : ℝ} {k : ℕ} (h : ∀ j < k, iteratedDeriv j (fun t : ℝ ↦ (g t : ℂ)) x = 0) :
    HasZeroMultiplicityAt g x k := by
  intro j hj
  have h1 := h j hj
  rw [iteratedDeriv_ofReal_comp hg j x] at h1
  exact Complex.ofReal_eq_zero.mp h1

private theorem sum_zeroMultiplicity_le_of_real_expDiffOp :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℝ) {g : ℝ → ℝ},
      ContDiff ℝ ⊤ g → g ≠ 0 →
      expDiffOp (Complex.ofReal ∘ Λ) (fun t : ℝ ↦ (g t : ℂ)) = 0 →
      ∀ (S : Finset ℝ) (m : ℝ → ℕ),
        (∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt g x (m x)) →
        ∑ x ∈ S, m x ≤ n
  | 0, Λ, g, hg, hg0, hLop, S, m, hm => by
    have hstep0 : ∀ t : ℝ, deriv g t - Λ 0 * g t = 0 := fun t ↦ by
      have h1 := congrFun hLop t
      rw [expDiffOp_succ, expDiffOp_zero] at h1
      have hlast : (Complex.ofReal ∘ Λ) (Fin.last 0) = (Λ 0 : ℂ) := rfl
      rw [hlast, expDiffStep_real_ofReal (Λ 0) hg] at h1
      exact Complex.ofReal_eq_zero.mp h1
    let h : ℝ → ℝ := fun t ↦ Real.exp (-Λ 0 * t) * g t
    have hder0 : ∀ t : ℝ, deriv h t = 0 := fun t ↦ by
      have hd_g : HasDerivAt g (deriv g t) t :=
        ((hg.differentiable (by simp)).differentiableAt).hasDerivAt
      have hd_e : HasDerivAt (fun u : ℝ ↦ Real.exp (-Λ 0 * u))
          (-Λ 0 * Real.exp (-Λ 0 * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-Λ 0)).exp
      have hd := (hd_e.mul hd_g).deriv
      change deriv h t = _ at hd
      rw [hd]
      linear_combination Real.exp (-Λ 0 * t) * hstep0 t
    have hc := is_const_of_deriv_eq_zero
      (fun t ↦ (((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hg).differentiable
        (by simp)).differentiableAt) hder0
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hgx : g x = 0 := (hm x hx).2.apply_eq_zero (hm x hx).1
      apply hg0
      ext t
      have ht := hc t x
      simp only [hgx, mul_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)
    subst hS_empty
    simp
  | n + 1, Λ, g, hg, hg0, hLop, S, m, hm => by
    by_cases hS : S.Nonempty
    · let μ := Λ (Fin.last (n + 1))
      let u : ℝ → ℝ := fun t ↦ deriv g t - μ * g t
      have hu_cont : ContDiff ℝ ⊤ u := hg.deriv'.sub (contDiff_const.mul hg)
      have hu_Lop : expDiffOp (Complex.ofReal ∘ Fin.init Λ) (fun t : ℝ ↦ (u t : ℂ)) = 0 := by
        have h1 := hLop
        rw [expDiffOp_succ] at h1
        have hinit : Fin.init (Complex.ofReal ∘ Λ) = Complex.ofReal ∘ Fin.init Λ := rfl
        have hlast : (Complex.ofReal ∘ Λ) (Fin.last (n + 1)) = (μ : ℂ) := rfl
        rwa [hinit, hlast, expDiffStep_real_ofReal μ hg] at h1
      let h : ℝ → ℝ := fun t ↦ Real.exp (-μ * t) * g t
      have hh_cont : ContDiff ℝ ⊤ h :=
        (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hg
      have hh_deriv : deriv h = fun t ↦ Real.exp (-μ * t) * u t := by
        ext t
        have hd_g : HasDerivAt g (deriv g t) t :=
          ((hg.differentiable (by simp)).differentiableAt).hasDerivAt
        have hd_e : HasDerivAt (fun s : ℝ ↦ Real.exp (-μ * s))
            (-μ * Real.exp (-μ * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-μ)).exp
        have hd := (hd_e.mul hd_g).deriv
        change deriv h t = _ at hd
        rw [hd]
        simp only [u]
        ring
      by_cases hu0 : u = 0
      · have hh_der0 : ∀ t : ℝ, deriv h t = 0 := fun t ↦ by
          rw [hh_deriv]; simp [hu0]
        have hc := is_const_of_deriv_eq_zero
          (fun t ↦ (hh_cont.differentiable (by simp)).differentiableAt) hh_der0
        obtain ⟨x, hx⟩ := hS
        have hgx : g x = 0 := (hm x hx).2.apply_eq_zero (hm x hx).1
        exfalso
        apply hg0
        ext t
        have ht := hc t x
        simp only [h, hgx, mul_zero] at ht
        exact (mul_eq_zero.mp ht).resolve_left (Real.exp_ne_zero _)
      · have hm_h : ∀ x ∈ S, 1 ≤ m x ∧ HasZeroMultiplicityAt h x (m x) := fun x hx ↦
          ⟨(hm x hx).1, (hasZeroMultiplicityAt_exp_mul_iff hg (-μ) x (m x)).mpr (hm x hx).2⟩
        obtain ⟨S', m', hm', hsum⟩ :=
          exists_finset_zeroMultiplicity_deriv_of_contDiff hh_cont hS hm_h
        have hm_u : ∀ y ∈ S', 1 ≤ m' y ∧ HasZeroMultiplicityAt u y (m' y) := by
          intro y hy
          refine ⟨(hm' y hy).1, ?_⟩
          have hz := (hm' y hy).2
          rw [hh_deriv] at hz
          exact (hasZeroMultiplicityAt_exp_mul_iff hu_cont (-μ) y (m' y)).mp hz
        have ih := sum_zeroMultiplicity_le_of_real_expDiffOp (Fin.init Λ) hu_cont hu0 hu_Lop
          S' m' hm_u
        omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp

/-- For real exponents $\Lambda_n \in \mathbb{R}^{n+1}$, $E_{\Lambda_n}$ is an extended
Chebyshev space over $\mathbb{R}$ (`Prop2`, part 1). -/
theorem isExtendedChebyshevSpace_of_real {n : ℕ} (Λ : Fin (n + 1) → ℝ) :
    IsExtendedChebyshevSpace (Complex.ofReal ∘ Λ) Set.univ := by
  intro f hf hf0 S m hm
  have hre_im := expDiffOp_ofReal_re_im Λ (mem_expPolySpace_iff.mp hf).1
    (mem_expPolySpace_iff.mp hf).2
  have hf_re : ContDiff ℝ ⊤ (fun t : ℝ ↦ (f t).re) :=
    Complex.reCLM.contDiff.comp (mem_expPolySpace_iff.mp hf).1
  have hf_im : ContDiff ℝ ⊤ (fun t : ℝ ↦ (f t).im) :=
    Complex.imCLM.contDiff.comp (mem_expPolySpace_iff.mp hf).1
  have hzero_re_im : ∀ x ∈ S, ∀ j < m x,
      iteratedDeriv j (fun t : ℝ ↦ ((f t).re : ℂ)) x = 0 ∧
        iteratedDeriv j (fun t : ℝ ↦ ((f t).im : ℂ)) x = 0 := by
    intro x hx j hj
    have hder := (hm x hx).2.2 j hj
    have hre_eq : iteratedDeriv j (fun t : ℝ ↦ ((f t).re : ℂ)) x =
        ((iteratedDeriv j (fun t : ℝ ↦ (f t).re) x : ℝ) : ℂ) :=
      iteratedDeriv_ofReal_comp hf_re j x
    have him_eq : iteratedDeriv j (fun t : ℝ ↦ ((f t).im : ℂ)) x =
        ((iteratedDeriv j (fun t : ℝ ↦ (f t).im) x : ℝ) : ℂ) :=
      iteratedDeriv_ofReal_comp hf_im j x
    have hre0 : iteratedDeriv j (fun t : ℝ ↦ (f t).re) x = 0 := by
      have hcomm : (iteratedDeriv j f x).re = iteratedDeriv j (fun t : ℝ ↦ (f t).re) x := by
        clear hder hre_eq him_eq hx hj
        induction j generalizing x with
        | zero => simp
        | succ j ih =>
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hfn : (fun t : ℝ ↦ (iteratedDeriv j f t).re) =
              iteratedDeriv j (fun t : ℝ ↦ (f t).re) := funext ih
          rw [← hfn]
          have hd : DifferentiableAt ℝ (iteratedDeriv j f) x :=
            ((contDiff_iteratedDeriv (mem_expPolySpace_iff.mp hf).1 j).differentiable
              (by simp)).differentiableAt
          exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv.symm
      rw [← hcomm, hder, Complex.zero_re]
    have him0 : iteratedDeriv j (fun t : ℝ ↦ (f t).im) x = 0 := by
      have hcomm : (iteratedDeriv j f x).im = iteratedDeriv j (fun t : ℝ ↦ (f t).im) x := by
        clear hder hre_eq him_eq hre0 hx hj
        induction j generalizing x with
        | zero => simp
        | succ j ih =>
          rw [iteratedDeriv_succ, iteratedDeriv_succ]
          have hfn : (fun t : ℝ ↦ (iteratedDeriv j f t).im) =
              iteratedDeriv j (fun t : ℝ ↦ (f t).im) := funext ih
          rw [← hfn]
          have hd : DifferentiableAt ℝ (iteratedDeriv j f) x :=
            ((contDiff_iteratedDeriv (mem_expPolySpace_iff.mp hf).1 j).differentiable
              (by simp)).differentiableAt
          exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd.hasDerivAt).deriv.symm
      rw [← hcomm, hder, Complex.zero_im]
    rw [hre_eq, him_eq, hre0, him0]
    simp
  by_cases hre0 : (fun t : ℝ ↦ (f t).re) = 0
  · have him0 : (fun t : ℝ ↦ (f t).im) ≠ 0 := by
      intro him
      apply hf0
      funext t
      refine Complex.ext ?_ ?_
      · simpa using congrFun hre0 t
      · simpa using congrFun him t
    refine sum_zeroMultiplicity_le_of_real_expDiffOp Λ hf_im him0 hre_im.2 S m fun x hx ↦ ?_
    exact ⟨(hm x hx).2.1,
      hasZeroMultiplicityAt_of_ofReal hf_im fun j hj ↦ (hzero_re_im x hx j hj).2⟩
  · refine sum_zeroMultiplicity_le_of_real_expDiffOp Λ hf_re hre0 hre_im.1 S m fun x hx ↦ ?_
    exact ⟨(hm x hx).2.1,
      hasZeroMultiplicityAt_of_ofReal hf_re fun j hj ↦ (hzero_re_im x hx j hj).1⟩

/-- Real exponents $\Lambda_n \in \mathbb{R}^{n+1}$ give an extended Chebyshev space on any
half-open interval $[0, B)$. -/
theorem isExtendedChebyshevSpace_Ico_of_real {n : ℕ} (Λ : Fin (n + 1) → ℝ) (B : ℝ) :
    IsExtendedChebyshevSpace (Complex.ofReal ∘ Λ) (Set.Ico 0 B) :=
  (isExtendedChebyshevSpace_of_real Λ).mono (Set.subset_univ _)

private theorem fundamentalFun_real_im_zero {n : ℕ} (Λ : Fin (n + 1) → ℝ) (t : ℝ) :
    (fundamentalFun (Complex.ofReal ∘ Λ) t).im = 0 :=
  fundamentalFun_im_eq_zero_of_conj ⟨Equiv.refl _, fun j ↦ by simp⟩ t

/-- For real exponents $\Lambda_n \in \mathbb{R}^{n+1}$, $\Phi_{\Lambda_n}(t) > 0$ for all
$t > 0$ (`Prop2`, part 2). -/
theorem fundamentalFun_pos_of_real :
    ∀ {n : ℕ} (Λ : Fin (n + 1) → ℝ) {t : ℝ}, 0 < t →
      0 < (fundamentalFun (Complex.ofReal ∘ Λ) t).re
  | 0, Λ, t, _ => by
    have hexp : Complex.exp ((Λ 0 : ℂ) * (t : ℂ)) = ((Real.exp (Λ 0 * t) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Complex.ofReal_exp]
    rw [fundamentalFun_zero_dim]
    simp only [Function.comp_apply, hexp, Complex.ofReal_re]
    exact Real.exp_pos _
  | n + 1, Λ, t, ht => by
    have hre : (fundamentalFun (Complex.ofReal ∘ Λ) t).re =
        ∫ s in (0 : ℝ)..t, Real.exp (Λ (Fin.last (n + 1)) * (t - s)) *
          (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) s).re := by
      rw [fundamentalFun_succ_dim]
      have hlast : (Complex.ofReal ∘ Λ) (Fin.last (n + 1)) = (Λ (Fin.last (n + 1)) : ℂ) := rfl
      have hinit : Fin.init (Complex.ofReal ∘ Λ) = Complex.ofReal ∘ Fin.init Λ := rfl
      rw [hlast, hinit]
      have hfun : (fun s : ℝ ↦ Complex.exp ((Λ (Fin.last (n + 1)) : ℂ) * ((t - s : ℝ) : ℂ)) *
            fundamentalFun (Complex.ofReal ∘ Fin.init Λ) s) =
          fun s : ℝ ↦ ((Real.exp (Λ (Fin.last (n + 1)) * (t - s)) *
            (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) s).re : ℝ) : ℂ) := by
        ext s
        have him := fundamentalFun_real_im_zero (Fin.init Λ) s
        have hexp : Complex.exp ((Λ (Fin.last (n + 1)) : ℂ) * ((t - s : ℝ) : ℂ)) =
            ((Real.exp (Λ (Fin.last (n + 1)) * (t - s)) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Complex.ofReal_exp]
        rw [hexp]
        apply Complex.ext
        · simp [Complex.mul_re, him]
        · simp [Complex.mul_im, him]
      rw [hfun, intervalIntegral.integral_ofReal, Complex.ofReal_re]
    rw [hre]
    have hcont : ContinuousOn
        (fun s : ℝ ↦ Real.exp (Λ (Fin.last (n + 1)) * (t - s)) *
          (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) s).re)
        (Set.Icc 0 t) :=
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
        (Complex.continuous_re.comp
          (contDiff_fundamentalFun (Complex.ofReal ∘ Fin.init Λ)).continuous)).continuousOn
    have hnonneg : ∀ s ∈ Set.Ioc 0 t,
        0 ≤ Real.exp (Λ (Fin.last (n + 1)) * (t - s)) *
          (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) s).re := fun s hs ↦
      mul_nonneg (Real.exp_pos _).le (fundamentalFun_pos_of_real (Fin.init Λ) hs.1).le
    have hpos_mid : 0 < Real.exp (Λ (Fin.last (n + 1)) * (t - t / 2)) *
        (fundamentalFun (Complex.ofReal ∘ Fin.init Λ) (t / 2)).re :=
      mul_pos (Real.exp_pos _) (fundamentalFun_pos_of_real (Fin.init Λ) (half_pos ht))
    exact intervalIntegral.integral_pos ht hcont hnonneg
      ⟨t / 2, ⟨by linarith, by linarith⟩, hpos_mid⟩

end Prop2

/-! ### `ThmMicc`: positivity and log-concavity on extended Chebyshev spaces -/

section ThmMicc

private theorem pos_near_zero_of_taylor {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ∀ m : ℕ, (∀ j < m, iteratedDeriv j f 0 = 0) → 0 < iteratedDeriv m f 0 →
      ∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ, 0 < f x
  | 0, _, hm => by
    have hm' : 0 < f 0 := by simpa using hm
    obtain ⟨δ, hδpos, hδ⟩ :=
      Metric.continuousAt_iff.mp hf.continuous.continuousAt (f 0) hm'
    refine ⟨δ, hδpos, fun x hx ↦ ?_⟩
    have hx_ball : dist x 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hx.1] using hx.2
    have hdist : |f x - f 0| < f 0 := by simpa [Real.dist_eq] using hδ hx_ball
    linarith [(abs_lt.mp hdist).1]
  | m + 1, h0, hm => by
    have h0_der : ∀ j < m, iteratedDeriv j (deriv f) 0 = 0 := fun j hj ↦ by
      rw [← iteratedDeriv_succ']; exact h0 (j + 1) (Nat.succ_lt_succ hj)
    have hm_der : 0 < iteratedDeriv m (deriv f) 0 := by
      rw [← iteratedDeriv_succ']; exact hm
    obtain ⟨δ, hδpos, hδ⟩ := pos_near_zero_of_taylor hf.deriv' m h0_der hm_der
    refine ⟨δ, hδpos, fun x hx ↦ ?_⟩
    have hmvt := exists_hasDerivAt_eq_slope f (deriv f) hx.1 hf.continuous.continuousOn
      fun t _ ↦ ((hf.differentiable (by simp)).differentiableAt).hasDerivAt
    obtain ⟨c, hc, hslope⟩ := hmvt
    have hf0 : f 0 = 0 := by simpa using h0 0 (Nat.zero_lt_succ m)
    have hfc : 0 < deriv f c := hδ c ⟨hc.1, hc.2.trans hx.2⟩
    rw [hf0, sub_zero, sub_zero, eq_div_iff hx.1.ne'] at hslope
    nlinarith [hx.1]

private theorem neg_near_zero_of_taylor {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f)
    {m : ℕ} (h0 : ∀ j < m, iteratedDeriv j f 0 = 0) (hm : iteratedDeriv m f 0 < 0) :
    ∃ δ > 0, ∀ x ∈ Set.Ioo 0 δ, f x < 0 := by
  have h0' : ∀ j < m, iteratedDeriv j (-f) 0 = 0 := fun j hj ↦ by
    have heq : (-f) = fun t ↦ -f t := rfl
    rw [heq, iteratedDeriv_fun_neg, h0 j hj, neg_zero]
  have hm' : 0 < iteratedDeriv m (-f) 0 := by
    have heq : (-f) = fun t ↦ -f t := rfl
    rw [heq, iteratedDeriv_fun_neg]
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := pos_near_zero_of_taylor hf.neg m h0' hm'
  exact ⟨δ, hδpos, fun x hx ↦ by linarith [hδ x hx]⟩

private theorem fundamentalFun_real_iteratedDeriv_zero_lt {n : ℕ} (Λ : Fin (n + 1) → ℂ)
    {j : ℕ} (hj : j < n) :
    iteratedDeriv j (fun t : ℝ ↦ (fundamentalFun Λ t).re) 0 = 0 := by
  rw [← re_iteratedDeriv_fundamentalFun Λ j 0, iteratedDeriv_fundamentalFun_zero_lt Λ hj,
    Complex.zero_re]

private theorem fundamentalFun_real_iteratedDeriv_zero_self {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    iteratedDeriv n (fun t : ℝ ↦ (fundamentalFun Λ t).re) 0 = 1 := by
  rw [← re_iteratedDeriv_fundamentalFun Λ n 0, iteratedDeriv_fundamentalFun_zero_self Λ,
    Complex.one_re]

private theorem fundamentalFun_ne_zero {n : ℕ} (Λ : Fin (n + 1) → ℂ) :
    fundamentalFun Λ ≠ 0 := fun h0 ↦ by
  have h1 := iteratedDeriv_fundamentalFun_zero_self Λ
  rw [h0] at h1
  have h0' : iteratedDeriv n (0 : ℝ → ℂ) 0 = 0 := by
    rw [show (0 : ℝ → ℂ) = fun _ ↦ (0 : ℂ) * 1 from by ext; simp,
      iteratedDeriv_const_mul_field, zero_mul]
  rw [h0'] at h1
  exact zero_ne_one h1

private theorem deriv_fundamentalFun_ne_zero {n : ℕ} (hn : 1 ≤ n) (Λ : Fin (n + 1) → ℂ) :
    deriv (fundamentalFun Λ) ≠ 0 := fun h0 ↦ by
  have h1 := iteratedDeriv_fundamentalFun_zero_self Λ
  have h1' : iteratedDeriv n (fundamentalFun Λ) 0 =
      iteratedDeriv (n - 1) (deriv (fundamentalFun Λ)) 0 := by
    rw [← iteratedDeriv_succ', show n - 1 + 1 = n by omega]
  rw [h1', h0] at h1
  have h0' : iteratedDeriv (n - 1) (0 : ℝ → ℂ) 0 = 0 := by
    rw [show (0 : ℝ → ℂ) = fun _ ↦ (0 : ℂ) * 1 from by ext; simp,
      iteratedDeriv_const_mul_field, zero_mul]
  rw [h0'] at h1
  exact zero_ne_one h1

/-- If $\Lambda_n$ is conjugate-symmetric and $E_{\Lambda_n}$ is an extended Chebyshev space on
$[0, B)$, then $\Phi_{\Lambda_n}(x) > 0$ for all $x \in (0, B)$ (`ThmMicc`, part 1). -/
theorem fundamentalFun_pos_of_chebyshev {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {B : ℝ} (hcheb : IsExtendedChebyshevSpace Λ (Set.Ico 0 B))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 B) :
    0 < (fundamentalFun Λ x).re := by
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fundamentalFun_im_eq_zero_of_conj hconj
  let φ : ℝ → ℝ := fun t ↦ (fundamentalFun Λ t).re
  have hφ_cont : ContDiff ℝ ⊤ φ := Complex.reCLM.contDiff.comp (contDiff_fundamentalFun Λ)
  have hφ_nz : fundamentalFun Λ ≠ 0 := fundamentalFun_ne_zero Λ
  have hne0 : ∀ y ∈ Set.Ioo 0 B, φ y ≠ 0 := by
    intro y hy hy0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hcheb0 := hcheb (fundamentalFun Λ) (fundamentalFun_mem_expPolySpace Λ) hφ_nz {y}
        (fun _ ↦ 1) (fun z hz ↦ by
          rw [Finset.mem_singleton.mp hz]
          refine ⟨⟨hy.1.le, hy.2⟩, le_rfl, fun j hj ↦ ?_⟩
          rw [Nat.lt_one_iff.mp hj, iteratedDeriv_zero]
          exact Complex.ext hy0 (hreal y))
      simp at hcheb0
    · have hy_ne : y ≠ 0 := hy.1.ne'
      have hcheb_n := hcheb (fundamentalFun Λ) (fundamentalFun_mem_expPolySpace Λ) hφ_nz {0, y}
        (fun z ↦ if z = 0 then n else 1) (fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · refine ⟨⟨le_rfl, hy.1.trans hy.2⟩, by simp; omega, fun j hj ↦ ?_⟩
            simp only [↓reduceIte] at hj
            exact iteratedDeriv_fundamentalFun_zero_lt Λ hj
          · rw [Finset.mem_singleton.mp hz']
            refine ⟨⟨hy.1.le, hy.2⟩, by simp [hy_ne], fun j hj ↦ ?_⟩
            simp only [hy_ne, ↓reduceIte, Nat.lt_one_iff] at hj
            subst hj
            simpa using Complex.ext hy0 (hreal y))
      rw [Finset.sum_pair hy_ne.symm] at hcheb_n
      simp only [↓reduceIte, hy_ne] at hcheb_n
      omega
  obtain ⟨δ, hδpos, hδ⟩ := pos_near_zero_of_taylor hφ_cont n
    (fun j hj ↦ fundamentalFun_real_iteratedDeriv_zero_lt Λ hj)
    (fundamentalFun_real_iteratedDeriv_zero_self Λ ▸ zero_lt_one)
  let x₀ := min x (δ / 2)
  have hx₀_Ioo : x₀ ∈ Set.Ioo 0 B :=
    ⟨lt_min hx.1 (half_pos hδpos), (min_le_left _ _).trans_lt hx.2⟩
  have hx₀_pos : 0 < φ x₀ :=
    hδ x₀ ⟨hx₀_Ioo.1, (min_le_right _ _).trans_lt (half_lt_self hδpos)⟩
  by_contra hle
  push Not at hle
  have hlt : φ x < 0 := lt_of_le_of_ne hle (hne0 x hx)
  have hle_x : x₀ ≤ x := min_le_left _ _
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc' hle_x
    hφ_cont.continuous.continuousOn ⟨hlt.le, hx₀_pos.le⟩
  exact hne0 z ⟨hx₀_Ioo.1.trans_le hz_mem.1, hz_mem.2.trans_lt hx.2⟩ hz0

private theorem wronskian_ne_zero_of_chebyshev {n : ℕ} (hn : 1 ≤ n) {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {B : ℝ} (hcheb : IsExtendedChebyshevSpace Λ (Set.Ico 0 B))
    {y : ℝ} (hy : y ∈ Set.Ioo 0 B) :
    (iteratedDeriv 2 (fun t : ℝ ↦ (fundamentalFun Λ t).re) y) * (fundamentalFun Λ y).re -
      (iteratedDeriv 1 (fun t : ℝ ↦ (fundamentalFun Λ t).re) y) ^ 2 ≠ 0 := by
  intro hy0
  have hreal : ∀ t : ℝ, (fundamentalFun Λ t).im = 0 := fundamentalFun_im_eq_zero_of_conj hconj
  let φ : ℝ → ℝ := fun t ↦ (fundamentalFun Λ t).re
  let c₁ : ℂ := iteratedDeriv 2 (fundamentalFun Λ) y
  let c₂ : ℂ := iteratedDeriv 1 (fundamentalFun Λ) y
  let f : ℝ → ℂ := c₁ • fundamentalFun Λ - c₂ • deriv (fundamentalFun Λ)
  have hf_mem : f ∈ expPolySpace Λ :=
    (expPolySpace Λ).sub_mem
      ((expPolySpace Λ).smul_mem c₁ (fundamentalFun_mem_expPolySpace Λ))
      ((expPolySpace Λ).smul_mem c₂ (deriv_mem_expPolySpace (fundamentalFun_mem_expPolySpace Λ)))
  have hre_deriv : ∀ k : ℕ, ∀ t : ℝ,
      iteratedDeriv k (fundamentalFun Λ) t = ((iteratedDeriv k φ t : ℝ) : ℂ) := fun k t ↦ by
    apply Complex.ext
    · rw [re_iteratedDeriv_fundamentalFun]; rfl
    · rw [iteratedDeriv_fundamentalFun_im_eq_zero hreal k t]; simp
  have hfy : f y = 0 := by
    simp only [f, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c₁, c₂]
    rw [iteratedDeriv_one]
    have h2' : iteratedDeriv 2 (fundamentalFun Λ) y = ((iteratedDeriv 2 φ y : ℝ) : ℂ) :=
      hre_deriv 2 y
    have h1' : deriv (fundamentalFun Λ) y = ((iteratedDeriv 1 φ y : ℝ) : ℂ) := by
      rw [← iteratedDeriv_one]; exact hre_deriv 1 y
    have h0' : fundamentalFun Λ y = ((φ y : ℝ) : ℂ) := by
      simpa [iteratedDeriv_zero] using hre_deriv 0 y
    rw [h2', h1', h0']
    have hw0 : iteratedDeriv 2 φ y * φ y - iteratedDeriv 1 φ y * iteratedDeriv 1 φ y = 0 := by
      simpa [φ, sq] using hy0
    exact_mod_cast hw0
  have hΦ_der1_cont : ContDiff ℝ ⊤ (deriv (fundamentalFun Λ)) := by
    simpa [iteratedDeriv_one] using contDiff_iteratedDeriv (contDiff_fundamentalFun Λ) 1
  have hc1 : ContDiff ℝ ⊤ (c₁ • fundamentalFun Λ) :=
    contDiff_const.smul (contDiff_fundamentalFun Λ)
  have hc2 : ContDiff ℝ ⊤ (c₂ • deriv (fundamentalFun Λ)) := contDiff_const.smul hΦ_der1_cont
  have hf_eq : f = (c₁ • fundamentalFun Λ) - (c₂ • deriv (fundamentalFun Λ)) := rfl
  have hf'y : deriv f y = 0 := by
    rw [hf_eq, deriv_sub ((hc1.differentiable (by simp)).differentiableAt)
        ((hc2.differentiable (by simp)).differentiableAt)]
    have hd1 : deriv (c₁ • fundamentalFun Λ) y = c₁ * deriv (fundamentalFun Λ) y := by
      change deriv (fun t ↦ c₁ * fundamentalFun Λ t) y = _
      exact deriv_const_mul c₁
        ((contDiff_fundamentalFun Λ).differentiable (by simp)).differentiableAt
    have hd2 : deriv (c₂ • deriv (fundamentalFun Λ)) y =
        c₂ * deriv (deriv (fundamentalFun Λ)) y := by
      change deriv (fun t ↦ c₂ * deriv (fundamentalFun Λ) t) y = _
      exact deriv_const_mul c₂ (hΦ_der1_cont.differentiable (by simp)).differentiableAt
    have hc2_eq : deriv (fundamentalFun Λ) y = c₂ := by
      change deriv (fundamentalFun Λ) y = iteratedDeriv 1 (fundamentalFun Λ) y
      rw [iteratedDeriv_one]
    have hc1_eq : deriv (deriv (fundamentalFun Λ)) y = c₁ := by
      change deriv (deriv (fundamentalFun Λ)) y = iteratedDeriv 2 (fundamentalFun Λ) y
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd1, hd2, hc2_eq, hc1_eq]
    ring
  have hf_zeros_0 : ∀ j < n - 1, iteratedDeriv j f 0 = 0 := fun j hj ↦ by
    rw [hf_eq, iteratedDeriv_sub (hc1.contDiffAt.of_le le_top) (hc2.contDiffAt.of_le le_top),
      iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field, ← iteratedDeriv_succ',
      iteratedDeriv_fundamentalFun_zero_lt Λ (by omega),
      iteratedDeriv_fundamentalFun_zero_lt Λ (by omega), smul_zero, smul_zero, sub_self]
  have hf0 : f = 0 := by
    by_contra hfnz
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · have hcheb1 := hcheb f hf_mem hfnz {y} (fun _ ↦ 2) fun z hz ↦ by
        rw [Finset.mem_singleton.mp hz]
        refine ⟨⟨hy.1.le, hy.2⟩, by omega, fun j hj ↦ ?_⟩
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · simpa using hfy
        · simpa [iteratedDeriv_one] using hf'y
      simp at hcheb1
    · have hy_ne : y ≠ 0 := hy.1.ne'
      have hcheb_n := hcheb f hf_mem hfnz {0, y} (fun z ↦ if z = 0 then n - 1 else 2)
        fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz'
          · refine ⟨⟨le_rfl, hy.1.trans hy.2⟩, by simp; omega, fun j hj ↦ ?_⟩
            simp only [↓reduceIte] at hj
            exact hf_zeros_0 j hj
          · rw [Finset.mem_singleton.mp hz']
            refine ⟨⟨hy.1.le, hy.2⟩, by simp [hy_ne], fun j hj ↦ ?_⟩
            simp only [hy_ne, ↓reduceIte] at hj
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
            · simpa using hfy
            · simpa [iteratedDeriv_one] using hf'y
      rw [Finset.sum_pair hy_ne.symm] at hcheb_n
      simp only [↓reduceIte, hy_ne] at hcheb_n
      omega
  have hc2_0 : c₂ = 0 := by
    have hder_nm1 := congrArg (fun g : ℝ → ℂ ↦ iteratedDeriv (n - 1) g 0) hf0
    rw [hf_eq, iteratedDeriv_sub (hc1.contDiffAt.of_le le_top) (hc2.contDiffAt.of_le le_top),
      iteratedDeriv_const_smul_field, iteratedDeriv_const_smul_field, ← iteratedDeriv_succ',
      iteratedDeriv_fundamentalFun_zero_lt Λ (by omega),
      show n - 1 + 1 = n by omega, iteratedDeriv_fundamentalFun_zero_self Λ, smul_zero,
      smul_eq_mul, mul_one, zero_sub] at hder_nm1
    have h0' : iteratedDeriv (n - 1) (0 : ℝ → ℂ) 0 = 0 := by
      rw [show (0 : ℝ → ℂ) = fun _ ↦ (0 : ℂ) * 1 from by ext; simp,
        iteratedDeriv_const_mul_field, zero_mul]
    rw [h0'] at hder_nm1
    exact neg_eq_zero.mp hder_nm1
  have hc1_0 : c₁ = 0 := by
    have hder_n := congrArg (fun g : ℝ → ℂ ↦ iteratedDeriv n g 0) hf0
    rw [hf_eq, hc2_0, zero_smul, sub_zero, iteratedDeriv_const_smul_field,
      iteratedDeriv_fundamentalFun_zero_self Λ, smul_eq_mul, mul_one] at hder_n
    have h0' : iteratedDeriv n (0 : ℝ → ℂ) 0 = 0 := by
      rw [show (0 : ℝ → ℂ) = fun _ ↦ (0 : ℂ) * 1 from by ext; simp,
        iteratedDeriv_const_mul_field, zero_mul]
    rw [h0'] at hder_n
    exact hder_n
  have hc2_0' : deriv (fundamentalFun Λ) y = 0 := by simpa [c₂, iteratedDeriv_one] using hc2_0
  have hc1_0' : deriv (deriv (fundamentalFun Λ)) y = 0 := by
    have hsucc : deriv (deriv (fundamentalFun Λ)) y = c₁ := by
      change deriv (deriv (fundamentalFun Λ)) y = iteratedDeriv 2 (fundamentalFun Λ) y
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hsucc, hc1_0]
  have hΦ'_mem : deriv (fundamentalFun Λ) ∈ expPolySpace Λ :=
    deriv_mem_expPolySpace (fundamentalFun_mem_expPolySpace Λ)
  have hΦ'_nz : deriv (fundamentalFun Λ) ≠ 0 := deriv_fundamentalFun_ne_zero hn Λ
  have hΦ'_zeros_0 : ∀ j < n - 1, iteratedDeriv j (deriv (fundamentalFun Λ)) 0 = 0 := fun j hj ↦ by
    rw [← iteratedDeriv_succ']
    exact iteratedDeriv_fundamentalFun_zero_lt Λ (by omega)
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · have hcheb1 := hcheb (deriv (fundamentalFun Λ)) hΦ'_mem hΦ'_nz {y} (fun _ ↦ 2) fun z hz ↦ by
      rw [Finset.mem_singleton.mp hz]
      refine ⟨⟨hy.1.le, hy.2⟩, by omega, fun j hj ↦ ?_⟩
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
      · simpa using hc2_0'
      · simpa [iteratedDeriv_one] using hc1_0'
    simp at hcheb1
  · have hy_ne : y ≠ 0 := hy.1.ne'
    have hcheb_n := hcheb (deriv (fundamentalFun Λ)) hΦ'_mem hΦ'_nz {0, y}
      (fun z ↦ if z = 0 then n - 1 else 2) fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · refine ⟨⟨le_rfl, hy.1.trans hy.2⟩, by simp; omega, fun j hj ↦ ?_⟩
          simp only [↓reduceIte] at hj
          exact hΦ'_zeros_0 j hj
        · rw [Finset.mem_singleton.mp hz']
          refine ⟨⟨hy.1.le, hy.2⟩, by simp [hy_ne], fun j hj ↦ ?_⟩
          simp only [hy_ne, ↓reduceIte] at hj
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · simpa using hc2_0'
          · simpa [iteratedDeriv_one] using hc1_0'
    rw [Finset.sum_pair hy_ne.symm] at hcheb_n
    simp only [↓reduceIte, hy_ne] at hcheb_n
    omega

private theorem iteratedDeriv_comp_iteratedDeriv_real (f : ℝ → ℝ) (j k : ℕ) :
    iteratedDeriv j (iteratedDeriv k f) = iteratedDeriv (j + k) f := by
  induction j with
  | zero => simp
  | succ j ih => rw [iteratedDeriv_succ, ih, Nat.succ_add, ← iteratedDeriv_succ]

private theorem wronskian_taylor_lt_eq_zero {n : ℕ} (Λ : Fin (n + 1) → ℂ) {k : ℕ}
    (hk : k < 2 * n - 2) :
    iteratedDeriv k
      (fun t : ℝ ↦ iteratedDeriv 2 (fun u : ℝ ↦ (fundamentalFun Λ u).re) t *
          (fundamentalFun Λ t).re -
        (iteratedDeriv 1 (fun u : ℝ ↦ (fundamentalFun Λ u).re) t) ^ 2) 0 = 0 := by
  let φ : ℝ → ℝ := fun t ↦ (fundamentalFun Λ t).re
  have hφ_cont : ContDiff ℝ ⊤ φ := Complex.reCLM.contDiff.comp (contDiff_fundamentalFun Λ)
  have hw_eq : (fun t : ℝ ↦ iteratedDeriv 2 φ t * φ t - (iteratedDeriv 1 φ t) ^ 2) =
      fun t ↦ iteratedDeriv 2 φ t * φ t - iteratedDeriv 1 φ t * iteratedDeriv 1 φ t := by
    ext t; simp [sq]
  rw [hw_eq, iteratedDeriv_fun_sub
      (((contDiff_iteratedDeriv_real hφ_cont 2).mul hφ_cont).contDiffAt.of_le le_top)
      (((contDiff_iteratedDeriv_real hφ_cont 1).mul
        (contDiff_iteratedDeriv_real hφ_cont 1)).contDiffAt.of_le le_top),
    iteratedDeriv_fun_mul ((contDiff_iteratedDeriv_real hφ_cont 2).contDiffAt.of_le le_top)
      (hφ_cont.contDiffAt.of_le le_top),
    iteratedDeriv_fun_mul ((contDiff_iteratedDeriv_real hφ_cont 1).contDiffAt.of_le le_top)
      ((contDiff_iteratedDeriv_real hφ_cont 1).contDiffAt.of_le le_top)]
  have hsum1 : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
      iteratedDeriv i (iteratedDeriv 2 φ) 0 * iteratedDeriv (k - i) φ 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDeriv_comp_iteratedDeriv_real]
    by_cases h1 : i + 2 < n
    · rw [fundamentalFun_real_iteratedDeriv_zero_lt Λ h1, mul_zero, zero_mul]
    · have h2 : k - i < n := by omega
      rw [fundamentalFun_real_iteratedDeriv_zero_lt Λ h2, mul_zero]
  have hsum2 : ∑ i ∈ Finset.range (k + 1), (Nat.choose k i : ℝ) *
      iteratedDeriv i (iteratedDeriv 1 φ) 0 *
        iteratedDeriv (k - i) (iteratedDeriv 1 φ) 0 = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedDeriv_comp_iteratedDeriv_real, iteratedDeriv_comp_iteratedDeriv_real]
    by_cases h1 : i + 1 < n
    · rw [fundamentalFun_real_iteratedDeriv_zero_lt Λ h1, mul_zero, zero_mul]
    · have h2 : k - i + 1 < n := by omega
      rw [fundamentalFun_real_iteratedDeriv_zero_lt Λ h2, mul_zero]
  rw [hsum1, hsum2, sub_zero]

private theorem wronskian_taylor_self_neg {n : ℕ} (hn : 1 ≤ n) (Λ : Fin (n + 1) → ℂ) :
    iteratedDeriv (2 * n - 2)
      (fun t : ℝ ↦ iteratedDeriv 2 (fun u : ℝ ↦ (fundamentalFun Λ u).re) t *
          (fundamentalFun Λ t).re -
        (iteratedDeriv 1 (fun u : ℝ ↦ (fundamentalFun Λ u).re) t) ^ 2) 0 < 0 := by
  let φ : ℝ → ℝ := fun t ↦ (fundamentalFun Λ t).re
  have hφ_cont : ContDiff ℝ ⊤ φ := Complex.reCLM.contDiff.comp (contDiff_fundamentalFun Λ)
  rcases Nat.eq_or_lt_of_le hn with rfl | hn2
  · simp only [Nat.mul_one, Nat.sub_self, iteratedDeriv_zero]
    have h0 : φ 0 = 0 := fundamentalFun_real_iteratedDeriv_zero_lt Λ (j := 0) Nat.zero_lt_one
    have h1 : iteratedDeriv 1 φ 0 = 1 := fundamentalFun_real_iteratedDeriv_zero_self Λ
    change iteratedDeriv 2 φ 0 * φ 0 - (iteratedDeriv 1 φ 0) ^ 2 < 0
    rw [h0, h1]
    norm_num
  · have hw_eq : (fun t : ℝ ↦ iteratedDeriv 2 φ t * φ t - (iteratedDeriv 1 φ t) ^ 2) =
        fun t ↦ iteratedDeriv 2 φ t * φ t - iteratedDeriv 1 φ t * iteratedDeriv 1 φ t := by
      ext t; simp [sq]
    rw [hw_eq, iteratedDeriv_fun_sub
        (((contDiff_iteratedDeriv_real hφ_cont 2).mul hφ_cont).contDiffAt.of_le le_top)
        (((contDiff_iteratedDeriv_real hφ_cont 1).mul
          (contDiff_iteratedDeriv_real hφ_cont 1)).contDiffAt.of_le le_top),
      iteratedDeriv_fun_mul ((contDiff_iteratedDeriv_real hφ_cont 2).contDiffAt.of_le le_top)
        (hφ_cont.contDiffAt.of_le le_top),
      iteratedDeriv_fun_mul ((contDiff_iteratedDeriv_real hφ_cont 1).contDiffAt.of_le le_top)
        ((contDiff_iteratedDeriv_real hφ_cont 1).contDiffAt.of_le le_top)]
    have hsum1 : ∑ i ∈ Finset.range (2 * n - 2 + 1),
        (Nat.choose (2 * n - 2) i : ℝ) * iteratedDeriv i (iteratedDeriv 2 φ) 0 *
          iteratedDeriv (2 * n - 2 - i) φ 0 = (Nat.choose (2 * n - 2) (n - 2) : ℝ) := by
      rw [Finset.sum_eq_single (n - 2)]
      · rw [iteratedDeriv_comp_iteratedDeriv_real, show n - 2 + 2 = n by omega,
          show 2 * n - 2 - (n - 2) = n by omega,
          fundamentalFun_real_iteratedDeriv_zero_self Λ]
        ring
      · intro i hi hne
        have hle : i ≤ 2 * n - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedDeriv_comp_iteratedDeriv_real]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [fundamentalFun_real_iteratedDeriv_zero_lt Λ (by omega), mul_zero, zero_mul]
        · have h2 : 2 * n - 2 - i < n := by omega
          rw [fundamentalFun_real_iteratedDeriv_zero_lt Λ h2, mul_zero]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
    have hsum2 : ∑ i ∈ Finset.range (2 * n - 2 + 1),
        (Nat.choose (2 * n - 2) i : ℝ) * iteratedDeriv i (iteratedDeriv 1 φ) 0 *
          iteratedDeriv (2 * n - 2 - i) (iteratedDeriv 1 φ) 0 =
          (Nat.choose (2 * n - 2) (n - 1) : ℝ) := by
      rw [Finset.sum_eq_single (n - 1)]
      · rw [iteratedDeriv_comp_iteratedDeriv_real, iteratedDeriv_comp_iteratedDeriv_real,
          show n - 1 + 1 = n by omega, show 2 * n - 2 - (n - 1) + 1 = n by omega,
          fundamentalFun_real_iteratedDeriv_zero_self Λ]
        ring
      · intro i hi hne
        have hle : i ≤ 2 * n - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [iteratedDeriv_comp_iteratedDeriv_real, iteratedDeriv_comp_iteratedDeriv_real]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [fundamentalFun_real_iteratedDeriv_zero_lt Λ (by omega), mul_zero, zero_mul]
        · have h2 : 2 * n - 2 - i + 1 < n := by omega
          rw [fundamentalFun_real_iteratedDeriv_zero_lt Λ h2, mul_zero]
      · intro hnot; exfalso; apply hnot; exact Finset.mem_range.mpr (by omega)
    rw [hsum1, hsum2, sub_lt_zero]
    have hmul_eq : Nat.choose (2 * n - 2) (n - 2) * n =
        Nat.choose (2 * n - 2) (n - 1) * (n - 1) := by
      have h1 := Nat.choose_succ_right_eq (2 * n - 2) (n - 2)
      have h2 : n - 2 + 1 = n - 1 := by omega
      have h3 : 2 * n - 2 - (n - 2) = n := by omega
      rw [h2, h3] at h1
      linarith
    have hlt_nat : Nat.choose (2 * n - 2) (n - 2) < Nat.choose (2 * n - 2) (n - 1) := by
      have hpos_ch : 0 < Nat.choose (2 * n - 2) (n - 1) := Nat.choose_pos (by omega)
      have hsucc_n : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
      nlinarith [hmul_eq, hsucc_n]
    exact_mod_cast hlt_nat

private theorem w_deriv_neg_of_chebyshev {n : ℕ} (hn : 1 ≤ n) {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {B : ℝ} (hcheb : IsExtendedChebyshevSpace Λ (Set.Ico 0 B))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 B) :
    (iteratedDeriv 2 (fun t : ℝ ↦ (fundamentalFun Λ t).re) x) * (fundamentalFun Λ x).re -
      (iteratedDeriv 1 (fun t : ℝ ↦ (fundamentalFun Λ t).re) x) ^ 2 < 0 := by
  let φ : ℝ → ℝ := fun t ↦ (fundamentalFun Λ t).re
  have hφ_cont : ContDiff ℝ ⊤ φ := Complex.reCLM.contDiff.comp (contDiff_fundamentalFun Λ)
  let w : ℝ → ℝ := fun t ↦ iteratedDeriv 2 φ t * φ t - (iteratedDeriv 1 φ t) ^ 2
  have hw_cont : ContDiff ℝ ⊤ w :=
    ((contDiff_iteratedDeriv_real hφ_cont 2).mul hφ_cont).sub
      ((contDiff_iteratedDeriv_real hφ_cont 1).pow 2)
  have hw_ne0 : ∀ y ∈ Set.Ioo 0 B, w y ≠ 0 := fun y hy ↦
    wronskian_ne_zero_of_chebyshev hn hconj hcheb hy
  obtain ⟨δ, hδpos, hδ⟩ := neg_near_zero_of_taylor hw_cont
    (fun k hk ↦ wronskian_taylor_lt_eq_zero Λ hk) (wronskian_taylor_self_neg hn Λ)
  let x₀ := min x (δ / 2)
  have hx₀_Ioo : x₀ ∈ Set.Ioo 0 B :=
    ⟨lt_min hx.1 (half_pos hδpos), (min_le_left _ _).trans_lt hx.2⟩
  have hx₀_neg : w x₀ < 0 :=
    hδ x₀ ⟨hx₀_Ioo.1, (min_le_right _ _).trans_lt (half_lt_self hδpos)⟩
  by_contra hge
  push Not at hge
  have hgt : 0 < w x := lt_of_le_of_ne hge (hw_ne0 x hx).symm
  have hle_x : x₀ ≤ x := min_le_left _ _
  obtain ⟨z, hz_mem, hz0⟩ := intermediate_value_Icc hle_x
    hw_cont.continuous.continuousOn ⟨hx₀_neg.le, hgt.le⟩
  exact hw_ne0 z ⟨hx₀_Ioo.1.trans_le hz_mem.1, hz_mem.2.trans_lt hx.2⟩ hz0

/-- If $\Lambda_n$ is conjugate-symmetric and $E_{\Lambda_n}$ is an extended Chebyshev space on
$[0, B)$, then $\Phi_{\Lambda_n}' / \Phi_{\Lambda_n}$ is decreasing (`AntitoneOn`) on $(0, B)$
(`ThmMicc`, part 2). -/
theorem deriv_div_fundamentalFun_antitoneOn {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {B : ℝ} (hcheb : IsExtendedChebyshevSpace Λ (Set.Ico 0 B)) :
    AntitoneOn
      (fun x : ℝ ↦ (iteratedDeriv 1 (fundamentalFun Λ) x).re / (fundamentalFun Λ x).re)
      (Set.Ioo 0 B) := by
  let φ : ℝ → ℝ := fun t ↦ (fundamentalFun Λ t).re
  have hφ_cont : ContDiff ℝ ⊤ φ := Complex.reCLM.contDiff.comp (contDiff_fundamentalFun Λ)
  have hφ1_cont : ContDiff ℝ ⊤ (deriv φ) := by
    simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_real hφ_cont 1
  have heq_fun : (fun x : ℝ ↦ (iteratedDeriv 1 (fundamentalFun Λ) x).re / (fundamentalFun Λ x).re) =
      fun x : ℝ ↦ deriv φ x / φ x := by
    ext x
    rw [re_iteratedDeriv_fundamentalFun, iteratedDeriv_one]
  rw [heq_fun]
  have hderiv_quo : ∀ x ∈ Set.Ioo 0 B,
      HasDerivAt (fun t : ℝ ↦ deriv φ t / φ t)
        ((iteratedDeriv 2 φ x * φ x - (iteratedDeriv 1 φ x) ^ 2) / (φ x) ^ 2) x := by
    intro x hx
    have hφ_pos : φ x ≠ 0 := (fundamentalFun_pos_of_chebyshev hconj hcheb hx).ne'
    have hd1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hφ1_cont.differentiable (by simp)).differentiableAt).hasDerivAt
    have hd0 : HasDerivAt φ (iteratedDeriv 1 φ x) x := by
      rw [iteratedDeriv_one]
      exact ((hφ_cont.differentiable (by simp)).differentiableAt).hasDerivAt
    simpa [iteratedDeriv_one, sq] using hd1.fun_div hd0 hφ_pos
  refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 B)
    (fun x hx ↦ ((hderiv_quo x hx).continuousAt).continuousWithinAt)
    (fun x hx ↦ (hderiv_quo x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  have hx' : x ∈ Set.Ioo 0 B := interior_subset hx
  rw [(hderiv_quo x hx').deriv]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hre : (Λ 0).im = 0 := by
      obtain ⟨σ, hσ⟩ := hconj
      have h0 := hσ 0
      rw [Fin.eq_zero (σ 0), Fin.eq_zero (0 : Fin 1)] at h0
      exact Complex.conj_eq_iff_im.mp h0
    have hΛ0 : Λ 0 = ((Λ 0).re : ℂ) := Complex.ext rfl hre
    have hφ_eq : φ = fun s : ℝ ↦ Real.exp ((Λ 0).re * s) := by
      ext s
      dsimp only [φ]
      rw [fundamentalFun_zero_dim, hΛ0]
      have hexp : Complex.exp (((Λ 0).re : ℂ) * (s : ℂ)) =
          ((Real.exp ((Λ 0).re * s) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_exp]
      rw [hexp, Complex.ofReal_re]
      simp
    have hstep : ∀ t : ℝ, deriv φ t = (Λ 0).re * φ t := fun t ↦ by
      rw [hφ_eq]
      exact HasDerivAt.deriv (by simpa [mul_comm] using ((hasDerivAt_id t).const_mul (Λ 0).re).exp)
    have hd_eq : deriv φ = fun t ↦ (Λ 0).re * φ t := funext hstep
    have hder2 : iteratedDeriv 2 φ x = (Λ 0).re * deriv φ x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      nth_rw 1 [hd_eq]
      exact ((((hφ_cont.differentiable (by simp)).differentiableAt).hasDerivAt).const_mul
        (Λ 0).re).deriv
    have h1_eq : iteratedDeriv 1 φ x = deriv φ x := congrFun (iteratedDeriv_one (f := φ)) x
    rw [hder2, h1_eq, hstep x]
    linarith
  · exact (w_deriv_neg_of_chebyshev hn hconj hcheb hx').le

/-- If $\Lambda_n$ is conjugate-symmetric and $E_{\Lambda_n}$ is an extended Chebyshev space on
$[0, B)$, then $\Phi_{\Lambda_n}''(x)\,\Phi_{\Lambda_n}(x) \le (\Phi_{\Lambda_n}'(x))^2$
for all $x \in (0, B)$ (`ThmMicc`, part 3). -/
theorem secondDeriv_mul_le_deriv_sq_of_chebyshev {n : ℕ} {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {B : ℝ} (hcheb : IsExtendedChebyshevSpace Λ (Set.Ico 0 B))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 B) :
    (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re ≤
      ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 := by
  rw [re_iteratedDeriv_fundamentalFun, re_iteratedDeriv_fundamentalFun]
  rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · have hre : (Λ 0).im = 0 := by
      obtain ⟨σ, hσ⟩ := hconj
      have h0 := hσ 0
      rw [Fin.eq_zero (σ 0), Fin.eq_zero (0 : Fin 1)] at h0
      exact Complex.conj_eq_iff_im.mp h0
    have hΛ0 : Λ 0 = ((Λ 0).re : ℂ) := Complex.ext rfl hre
    let φ : ℝ → ℝ := fun t ↦ (fundamentalFun Λ t).re
    have hφ_eq : φ = fun s : ℝ ↦ Real.exp ((Λ 0).re * s) := by
      ext s
      dsimp only [φ]
      rw [fundamentalFun_zero_dim, hΛ0]
      have hexp : Complex.exp (((Λ 0).re : ℂ) * (s : ℂ)) =
          ((Real.exp ((Λ 0).re * s) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Complex.ofReal_exp]
      rw [hexp, Complex.ofReal_re]
      simp
    have h1_fun : iteratedDeriv 1 φ = fun s : ℝ ↦ (Λ 0).re * Real.exp ((Λ 0).re * s) := by
      ext s
      rw [iteratedDeriv_one, hφ_eq]
      exact HasDerivAt.deriv (by simpa [mul_comm] using ((hasDerivAt_id s).const_mul (Λ 0).re).exp)
    have h1 : iteratedDeriv 1 φ x = (Λ 0).re * Real.exp ((Λ 0).re * x) := congrFun h1_fun x
    have h2 : iteratedDeriv 2 φ x = (Λ 0).re ^ 2 * Real.exp ((Λ 0).re * x) := by
      rw [iteratedDeriv_succ, h1_fun]
      have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp ((Λ 0).re * s))
          ((Λ 0).re * Real.exp ((Λ 0).re * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (Λ 0).re).exp
      rw [(hd_exp.const_mul (Λ 0).re).deriv]
      ring
    change iteratedDeriv 2 φ x * φ x ≤ (iteratedDeriv 1 φ x) ^ 2
    rw [h1, h2, hφ_eq]
    linarith
  · exact sub_nonpos.mp (w_deriv_neg_of_chebyshev hn hconj hcheb hx).le

/-- Strict monotonicity refinement of `ThmMicc` for $n \ge 1$ (`main.tex` lines 645–680):
if $n \ge 1$, $\Lambda_n$ is conjugate-symmetric, and $E_{\Lambda_n}$ is an extended Chebyshev
space on $[0, B)$, then $\Phi_{\Lambda_n}' / \Phi_{\Lambda_n}$ is strictly decreasing
(`StrictAntiOn`) on $(0, B)$. -/
theorem deriv_div_fundamentalFun_strictAntiOn {n : ℕ} (hn : 1 ≤ n) {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {B : ℝ} (hcheb : IsExtendedChebyshevSpace Λ (Set.Ico 0 B)) :
    StrictAntiOn
      (fun x : ℝ ↦ (iteratedDeriv 1 (fundamentalFun Λ) x).re / (fundamentalFun Λ x).re)
      (Set.Ioo 0 B) := by
  let φ : ℝ → ℝ := fun t ↦ (fundamentalFun Λ t).re
  have hφ_cont : ContDiff ℝ ⊤ φ := Complex.reCLM.contDiff.comp (contDiff_fundamentalFun Λ)
  have hφ1_cont : ContDiff ℝ ⊤ (deriv φ) := by
    simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_real hφ_cont 1
  have heq_fun : (fun x : ℝ ↦ (iteratedDeriv 1 (fundamentalFun Λ) x).re / (fundamentalFun Λ x).re) =
      fun x : ℝ ↦ deriv φ x / φ x := by
    ext x
    rw [re_iteratedDeriv_fundamentalFun, iteratedDeriv_one]
  rw [heq_fun]
  have hderiv_quo : ∀ x ∈ Set.Ioo 0 B,
      HasDerivAt (fun t : ℝ ↦ deriv φ t / φ t)
        ((iteratedDeriv 2 φ x * φ x - (iteratedDeriv 1 φ x) ^ 2) / (φ x) ^ 2) x := by
    intro x hx
    have hφ_pos : φ x ≠ 0 := (fundamentalFun_pos_of_chebyshev hconj hcheb hx).ne'
    have hd1 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ x) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact ((hφ1_cont.differentiable (by simp)).differentiableAt).hasDerivAt
    have hd0 : HasDerivAt φ (iteratedDeriv 1 φ x) x := by
      rw [iteratedDeriv_one]
      exact ((hφ_cont.differentiable (by simp)).differentiableAt).hasDerivAt
    simpa [iteratedDeriv_one, sq] using hd1.fun_div hd0 hφ_pos
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 B)
    (fun x hx ↦ ((hderiv_quo x hx).continuousAt).continuousWithinAt)
    fun x hx ↦ ?_
  have hx' : x ∈ Set.Ioo 0 B := interior_subset hx
  rw [(hderiv_quo x hx').deriv]
  exact div_neg_of_neg_of_pos (w_deriv_neg_of_chebyshev hn hconj hcheb hx')
    (sq_pos_of_pos (fundamentalFun_pos_of_chebyshev hconj hcheb hx'))

/-- Strict log-concavity refinement of `ThmMicc` for $n \ge 1$ (`main.tex` lines 645–680):
if $n \ge 1$, $\Lambda_n$ is conjugate-symmetric, and $E_{\Lambda_n}$ is an extended Chebyshev
space on $[0, B)$, then $\Phi_{\Lambda_n}''(x)\,\Phi_{\Lambda_n}(x) < (\Phi_{\Lambda_n}'(x))^2$
for all $x \in (0, B)$. -/
theorem secondDeriv_mul_lt_deriv_sq_of_chebyshev {n : ℕ} (hn : 1 ≤ n) {Λ : Fin (n + 1) → ℂ}
    (hconj : ∃ σ : Equiv.Perm (Fin (n + 1)), ∀ j, star (Λ j) = Λ (σ j))
    {B : ℝ} (hcheb : IsExtendedChebyshevSpace Λ (Set.Ico 0 B))
    {x : ℝ} (hx : x ∈ Set.Ioo 0 B) :
    (iteratedDeriv 2 (fundamentalFun Λ) x).re * (fundamentalFun Λ x).re <
      ((iteratedDeriv 1 (fundamentalFun Λ) x).re) ^ 2 := by
  rw [re_iteratedDeriv_fundamentalFun, re_iteratedDeriv_fundamentalFun]
  exact sub_neg.mp (w_deriv_neg_of_chebyshev hn hconj hcheb hx)

end ThmMicc

end Papers.arxiv_2409_18136
