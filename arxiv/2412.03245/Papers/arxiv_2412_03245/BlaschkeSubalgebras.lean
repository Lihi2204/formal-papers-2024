module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanha Behera, Rahul Maurya, P. Muthukumar,
   "Automorphisms of subalgebras of bounded analytic functions", arXiv:2412.03245,
   https://arxiv.org/abs/2412.03245v2, DOI: https://doi.org/10.1016/j.jmaa.2025.129804. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Title: Automorphisms of subalgebras of bounded analytic functions
Authors: Kanha Behera, Rahul Maurya, P. Muthukumar
Source: arXiv:2412.03245 (v2), https://arxiv.org/abs/2412.03245v2
Journal / DOI: J. Math. Anal. Appl. (2025), https://doi.org/10.1016/j.jmaa.2025.129804
Copyright © 2024–2025 Kanha Behera, Rahul Maurya, P. Muthukumar (retained under CC BY 4.0).
Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
Disclaimer of warranties: provided without warranties per Section 5 of CC BY 4.0.
Adaptation notice: this Lean 4 module is an AI-generated formalization adapted from the source
paper above; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2412_03245.PrincipalSubalgebras

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

open scoped NonUnitalAlgEquiv

/-!
# Blaschke Principal Subalgebras, Riesz Division, and Automorphism Classifications

This module formalizes the Blaschke principal subalgebra theory from Section 3, the unlabelled
Blaschke corollary in Section 4, and
the finite-Blaschke automorphism classifications from Section 6 of Behera,
Maurya, and Muthukumar (`arXiv:2412.03245v2`):

1. **Finite Blaschke elements and bundled $\tau_a \in H^\infty(\mathbb{D})$**:
   `IsFiniteBlaschkeElement`, continuous extension to $\overline{B(0, 1)}$ and lifting to
   $A(\mathbb{D})$, finiteness of interior zero sets, exact multiset-count zero multiplicities,
   nonconstancy characterization via nonempty interior zero sets, closure under products and powers,
   and `specialDiscAutHInfty` ($\tau_a \in H^\infty(\mathbb{D})$).
2. **Riesz Blaschke division in $H^\infty(\mathbb{D})$**: if $B$ is a finite or infinite Blaschke
   element and $\mathrm{mult}_B(w) \le \mathrm{mult}_f(w)$ for all $w \in B(0, 1)$, then
   $f \in B H^\infty$.
3. **Automorphisms of $B H^\infty$ for finite and general Blaschke products**: for a finite
   Blaschke element $B$ and analytic self-map $\varphi : B(0, 1) \to B(0, 1)$, $C_\varphi$ is an
   automorphism of $B H^\infty$ iff $\varphi \in \mathrm{Aut}(\mathbb{D})$ and
   $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ on $Z(B)$; for an arbitrary Blaschke element
   $B$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ is an automorphism of $B H^\infty$
   iff $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ for all $w \in B(0, 1)$ (equivalently,
   $\varphi$ maps $Z(B)$ bijectively onto $Z(B)$ while preserving multiplicities on $Z(B)$).
4. **Infinite-Blaschke counterexample and non-Blaschke boundary witness**: the hyperbolic shift
   $\varphi(z) = (z + 1/2)/(1 + z/2)$ and its forward orbit Blaschke product $B$ with simple zeros
   $z_n = (3^n - 1)/(3^n + 1)$ ($n \in \mathbb{N}$) satisfy
   $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w) = 1$ for all $w \in Z(B)$ while
   $C_\varphi(B H^\infty) \subsetneq B H^\infty$; similarly, $\psi(z) = 1 + z$ and
   $\varphi = \tau_{1/2}$ show failure for non-Blaschke generators with empty interior zero set.
5. **Explicit finite-Blaschke subalgebra classifications**: full descriptions of the composition
   automorphisms and algebra automorphisms of $\tau_a^n H^\infty$, $(\tau_a \tau_b)^m H^\infty$,
   and $\tau_a^m \tau_b^n H^\infty$ ($a \ne b$, $m \ne n$).

## Main declarations

* `IsFiniteBlaschkeElement`,
  `IsFiniteBlaschkeElement.exists_continuousOn_closedBall`,
  `finite_hInftyZeroSet_of_isFiniteBlaschkeElement`,
  `hInftyZeroMult_finiteBlaschkeHInfty`,
  `IsFiniteBlaschkeElement.nonempty_hInftyZeroSet_iff_not_exists_algebraMap`,
  `specialDiscAutHInfty`, `isFiniteBlaschkeElement_specialDiscAutHInfty`.
* `mem_hInftyPrincipalSubalgebra_of_isBlaschkeElement_of_le_hInftyZeroMult`:
  Riesz Blaschke division in $H^\infty(\mathbb{D})$.
* `bijOn_hInftyCompAut_isBlaschkeElement_iff`,
  `bijOn_hInftyCompAut_isBlaschkeElement_iff_bijOn_zeroSet`,
  `bijOn_hInftyCompHom_finiteBlaschke_iff`,
  `bijOn_hInftyCompAut_finiteBlaschke_iff`:
  automorphism criteria for general and finite Blaschke principal subalgebras.
* `hyperbolicShiftDiscAut`, `hyperbolicOrbitSeq`,
  `hyperbolicOrbitBlaschke`,
  `exists_isBlaschkeElement_not_bijOn_of_mult_eq_on_zeroSet`:
  infinite-Blaschke counterexample when zero-set surjectivity is omitted.
* `hInftyZeroSet_one_add_hInftyCoord`,
  `hInftyCompAut_specialDiscAut_half_notMem_one_add_hInftyCoord`,
  `not_bijOn_hInftyCompAut_specialDiscAut_half_one_add_hInftyCoord`:
  non-Blaschke failure witness $\psi(z) = 1 + z$, $\varphi = \tau_{1/2}$.
* `bijOn_hInftyCompAut_specialDiscAutHInfty_pow_iff`,
  `exists_nonUnitalAlgEquiv_specialDiscAutHInfty_pow_iff`,
  `bijOn_hInftyCompAut_mul_specialDiscAutHInfty_pow_iff`,
  `exists_nonUnitalAlgEquiv_mul_specialDiscAutHInfty_pow_iff`,
  `bijOn_hInftyCompAut_specialDiscAutHInfty_pow_mul_pow_iff`,
  `exists_nonUnitalAlgEquiv_specialDiscAutHInfty_pow_mul_pow_iff`:
  finite-Blaschke automorphism classifications for $\tau_a^n H^\infty$,
  $(\tau_a \tau_b)^m H^\infty$, and $\tau_a^m \tau_b^n H^\infty$.

## Source correspondence

* `KRM_JMAA_Final.tex` (`arXiv:2412.03245v2`):
  - Blaschke products in $H^\infty(\mathbb{D})$ and Riesz Blaschke division
    (`\cite[Corollary 1.4]{Pmuthu}`, lines 403–415, 527):
    `IsFiniteBlaschkeElement`, `specialDiscAutHInfty`,
    `mem_hInftyPrincipalSubalgebra_of_isBlaschkeElement_of_le_hInftyZeroMult`.
  - Theorem 3.3 (`\label{finiteblascke}`, lines 450–496):
    `bijOn_hInftyCompHom_finiteBlaschke_iff`,
    `bijOn_hInftyCompAut_finiteBlaschke_iff`.
  - Corollary 3.4 (`\label{anyblaschke}`, lines 503–529) and unlabelled Corollary in Section 4
    (lines 645–651):
    `bijOn_hInftyCompAut_isBlaschkeElement_iff`,
    `bijOn_hInftyCompAut_isBlaschkeElement_iff_bijOn_zeroSet`,
    `hyperbolicShiftDiscAut`, `hyperbolicOrbitBlaschke`,
    `exists_isBlaschkeElement_not_bijOn_of_mult_eq_on_zeroSet`.
  - Remark 3.5 (lines 532–535):
    `halfUnitDisc`, `hInftyZeroSet_one_add_hInftyCoord`,
    `hInftyZeroMult_eq_on_zeroSet_one_add_hInftyCoord`,
    `hInftyCompAut_specialDiscAut_half_notMem_one_add_hInftyCoord`,
    `not_bijOn_hInftyCompAut_specialDiscAut_half_one_add_hInftyCoord`.
  - Proposition 6.10 (`\label{cor2}`, lines 1017–1023):
    `bijOn_hInftyCompAut_specialDiscAutHInfty_pow_iff`,
    `bijOn_hInftyCompAut_specialDiscAutHInfty_pow_iff_existsUnique_circle`,
    `existsUnique_circle_of_specialDiscAutHInfty_pow_aut`,
    `exists_nonUnitalAlgEquiv_specialDiscAutHInfty_pow_iff`.
  - Proposition 6.11 (`\label{cor4}`, lines 1029–1039):
    `bijOn_hInftyCompAut_mul_specialDiscAutHInfty_pow_iff`,
    `exists_discAut_of_mul_specialDiscAutHInfty_pow_aut`,
    `exists_nonUnitalAlgEquiv_mul_specialDiscAutHInfty_pow_iff`.
  - Corollary 6.12 (`\label{cor5}`, lines 1042–1044):
    `bijOn_hInftyCompAut_specialDiscAutHInfty_pow_mul_pow_iff`,
    `eq_refl_of_specialDiscAutHInfty_pow_mul_pow_aut`,
    `exists_nonUnitalAlgEquiv_specialDiscAutHInfty_pow_mul_pow_iff`.

## Formalization Notes

* **Statement discrepancy in Corollary 3.4 (`\label{anyblaschke}`, lines 503–529) and the
  unlabelled Corollary in Section 4 (lines 645–647) of `arXiv:2412.03245v2`**:
  Both statements assert that for $\varphi \in \mathrm{Aut}(\mathbb{D})$ and an arbitrary Blaschke
  product $B$, $C_\varphi$ is an automorphism of $B H^\infty$ if and only if
  $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ for all $w \in Z(B)$. While this condition
  suffices when $Z(B)$ is finite (where injectivity of $\varphi$ forces $\varphi(Z(B)) = Z(B)$),
  for an infinite Blaschke product $\varphi$ can map $Z(B)$ strictly into a proper subset of $Z(B)$
  while preserving multiplicities at every point of $Z(B)$; in that case $B H^\infty$ is invariant
  under $C_\varphi$ (`mapsTo_hInftyCompAut_hyperbolicOrbitBlaschke`) but not under
  $C_{\varphi^{-1}}$, so $C_\varphi$ is not surjective onto $B H^\infty$. Specifically, for the
  hyperbolic shift $\varphi(z) = \frac{z + 1/2}{1 + z/2}$ (`hyperbolicShiftDiscAut`) and
  the Blaschke product $B$ (`hyperbolicOrbitBlaschke`) with simple zeros along the forward
  orbit $z_n = \varphi^{[n]}(0) = \frac{3^n - 1}{3^n + 1}$ ($n \in \mathbb{N}$), every
  $w \in Z(B)$ satisfies $\mathrm{mult}_B(\varphi(w)) = 1 = \mathrm{mult}_B(w)$, yet
  $\varphi(-1/2) = 0 = z_0 \in Z(B)$ while $-1/2 \notin Z(B)$, refuting bijectivity of $C_\varphi$
  on $B H^\infty$ (`exists_isBlaschkeElement_not_bijOn_of_mult_eq_on_zeroSet`). Requiring
  either $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ for all $w \in \mathbb{D}$
  (`bijOn_hInftyCompAut_isBlaschkeElement_iff`) or $\varphi(Z(B)) = Z(B)$ alongside
  multiplicity preservation on $Z(B)$
  (`bijOn_hInftyCompAut_isBlaschkeElement_iff_bijOn_zeroSet`) restores equivalence for all
  Blaschke products.
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

open Complex Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

/-! ### 1. Finite Blaschke products and bundled $\tau_a \in H^\infty(\mathbb{D})$ -/

section FiniteBlaschkeAndSpecialDiscAut

/-- An element $B \in H^\infty(\mathbb{D})$ is a *finite Blaschke element* if it equals
`finiteBlaschkeHInfty u hA` for some unimodular phase $u \in \mathbb{T}$ and finite multiset $A$ of
zeros in $B(0, 1)$. -/
def IsFiniteBlaschkeElement (B : HInftyBanachAlg (ball (0 : ℂ) 1)) : Prop :=
  ∃ (u : Circle) (A : Multiset ℂ) (hA : ∀ a ∈ A, ‖a‖ < 1), B = finiteBlaschkeHInfty u hA

lemma isFiniteBlaschkeElement_def (B : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    IsFiniteBlaschkeElement B =
      (∃ (u : Circle) (A : Multiset ℂ) (hA : ∀ a ∈ A, ‖a‖ < 1),
        B = finiteBlaschkeHInfty u hA) := rfl

@[simp, grind =]
lemma isFiniteBlaschkeElement_iff {B : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    IsFiniteBlaschkeElement B ↔
      ∃ (u : Circle) (A : Multiset ℂ) (hA : ∀ a ∈ A, ‖a‖ < 1),
        B = finiteBlaschkeHInfty u hA := Iff.rfl

/-- Every `finiteBlaschkeHInfty u hA` satisfies `IsFiniteBlaschkeElement`. -/
theorem isFiniteBlaschkeElement_finiteBlaschkeHInfty (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) :
    IsFiniteBlaschkeElement (finiteBlaschkeHInfty u hA) := ⟨u, A, hA, rfl⟩

/-- Every finite Blaschke element is a Blaschke element. -/
theorem IsFiniteBlaschkeElement.isBlaschkeElement {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsFiniteBlaschkeElement B) : IsBlaschkeElement B :=
  isBlaschkeElement_iff.mpr (Or.inl hB)

/-- Every finite Blaschke element is an inner element of $H^\infty(\mathbb{D})$. -/
theorem IsFiniteBlaschkeElement.isInnerElement {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsFiniteBlaschkeElement B) : IsInnerElement B := hB.isBlaschkeElement.isInnerElement

/-- Every finite Blaschke element is nonzero in $H^\infty(\mathbb{D})$. -/
theorem IsFiniteBlaschkeElement.ne_zero {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsFiniteBlaschkeElement B) : B ≠ 0 := hB.isBlaschkeElement.ne_zero

/-- Every unimodular constant `algebraMap ℂ _ (u : ℂ)` ($u \in \mathbb{T}$) is a finite Blaschke
element. -/
theorem isFiniteBlaschkeElement_algebraMap (u : Circle) :
    IsFiniteBlaschkeElement (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (u : ℂ)) :=
  ⟨u, 0, by simp, Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ by
    simp [coe_finiteBlaschkeHInfty_apply, Algebra.algebraMap_eq_smul_one]⟩

/-- The multiplicative unit `1` is a finite Blaschke element. -/
theorem isFiniteBlaschkeElement_one :
    IsFiniteBlaschkeElement (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  simpa using isFiniteBlaschkeElement_algebraMap 1

/-- Multiplication formula for bundled finite Blaschke products in $H^\infty(\mathbb{D})$. -/
theorem finiteBlaschkeHInfty_mul (u v : Circle) {A B : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) (hB : ∀ b ∈ B, ‖b‖ < 1) :
    finiteBlaschkeHInfty u hA * finiteBlaschkeHInfty v hB =
      finiteBlaschkeHInfty (u * v)
        (fun c hc ↦ (Multiset.mem_add.mp hc).elim (hA c) (hB c)) :=
  Subtype.ext <| BoundedContinuousFunction.ext fun z ↦
    blaschkeProduct_mul_blaschkeProduct u v A B z.1

/-- Finite Blaschke elements are closed under multiplication in $H^\infty(\mathbb{D})$. -/
theorem IsFiniteBlaschkeElement.mul {B₁ B₂ : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (h₁ : IsFiniteBlaschkeElement B₁) (h₂ : IsFiniteBlaschkeElement B₂) :
    IsFiniteBlaschkeElement (B₁ * B₂) := by
  rcases h₁ with ⟨u, A, hA, rfl⟩; rcases h₂ with ⟨v, B, hB, rfl⟩
  rw [finiteBlaschkeHInfty_mul u v hA hB]
  exact isFiniteBlaschkeElement_finiteBlaschkeHInfty _ _

/-- Finite Blaschke elements are closed under natural-number powers in $H^\infty(\mathbb{D})$. -/
theorem IsFiniteBlaschkeElement.pow {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsFiniteBlaschkeElement B) (n : ℕ) : IsFiniteBlaschkeElement (B ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isFiniteBlaschkeElement_one
  | succ k ih => rw [pow_succ]; exact ih.mul hB

/-- Every finite Blaschke element extends continuously to the closed unit disc
$\overline{B(0, 1)}$. -/
theorem IsFiniteBlaschkeElement.exists_continuousOn_closedBall
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall (0 : ℂ) 1) ∧
      EqOn F (bcfZeroExtend B.1) (ball (0 : ℂ) 1) := by
  rcases hB with ⟨u, A, hA, rfl⟩
  exact ⟨blaschkeProduct u A,
    (differentiableOn_blaschkeProduct_closedBall u
      (isUnitDiscBlaschkeZeros_iff.mpr hA)).continuousOn,
    fun _ hz ↦ by rw [bcfZeroExtend_of_mem _ hz, coe_finiteBlaschkeHInfty_apply]⟩

/-- Every finite Blaschke element lifts to an element of the disc algebra $A(\mathbb{D})$. -/
theorem IsFiniteBlaschkeElement.exists_diskAlgebra_eq
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B) :
    ∃ f : DiskAlgebra, diskAlgebraToHInfty f = B := by
  rcases hB with ⟨u, A, hA, rfl⟩
  have hA' : IsUnitDiscBlaschkeZeros A := isUnitDiscBlaschkeZeros_iff.mpr hA
  let f₀ : C(closedBall (0 : ℂ) 1, ℂ) :=
    ⟨(closedBall (0 : ℂ) 1).domRestrict (blaschkeProduct u A),
      continuousOn_iff_continuous_domRestrict.mp
        (differentiableOn_blaschkeProduct_closedBall u hA').continuousOn⟩
  have hf_mem : f₀ ∈ DiskAlgebra := mem_diskAlgebra_iff.mpr <|
    (differentiableOn_blaschkeProduct_ball u hA').congr fun _ hz ↦
      diskZeroExtend_of_mem f₀ (ball_subset_closedBall hz)
  refine ⟨⟨f₀, hf_mem⟩, Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ ?_⟩
  rw [coe_diskAlgebraToHInfty_apply, coe_finiteBlaschkeHInfty_apply]; rfl

private lemma isUnit_one_sub_conj_mul_hInftyCoord {a : ℂ} (ha : ‖a‖ < 1) :
    IsUnit (1 - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (starRingEnd ℂ a) * hInftyCoord) :=
  isUnit_one_sub_of_norm_lt_one <| by
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, norm_smul, norm_conj,
      norm_hInftyCoord, mul_one]; exact ha

private lemma single_finiteBlaschkeHInfty_mul_denom {a : ℂ} (ha : ‖a‖ < 1) :
    finiteBlaschkeHInfty 1 (show ∀ x ∈ ({a} : Multiset ℂ), ‖x‖ < 1 from
      fun _ hx ↦ Multiset.mem_singleton.mp hx ▸ ha) *
      (1 - algebraMap ℂ _ (starRingEnd ℂ a) * hInftyCoord) =
      hInftyCoord - algebraMap ℂ _ a := by
  apply Subtype.ext; ext z
  have hden := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_ball_zero_iff.mp z.2).le ha
  change blaschkeProduct 1 {a} z.1 *
    ((1 - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (starRingEnd ℂ a) * hInftyCoord).1 z) =
    (hInftyCoord - algebraMap ℂ _ a).1 z
  rw [blaschkeProduct_singleton, Circle.coe_one, one_mul, blaschkeFactor_def]
  have hrhs : (1 - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) (starRingEnd ℂ a) *
      hInftyCoord).1 z = 1 - starRingEnd ℂ a * z.1 := by simp [Algebra.algebraMap_eq_smul_one]
  have hlhs : (hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) a).1 z = z.1 - a := by
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hrhs, hlhs, div_mul_cancel₀ _ hden]

/-- Pointwise interior zero-set membership for `finiteBlaschkeHInfty u hA`: $w \in Z(B_{u, A})$ if
and only if $w \in A$. -/
@[grind =]
theorem mem_hInftyZeroSet_finiteBlaschkeHInfty_iff (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) {w : ℂ} :
    w ∈ hInftyZeroSet (finiteBlaschkeHInfty u hA) ↔ w ∈ A := by
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · rw [mem_hInftyZeroSet_iff, and_iff_right hw, bcfZeroExtend_of_mem _ hw,
      coe_finiteBlaschkeHInfty_apply,
      blaschkeProduct_eq_zero_iff u (isUnitDiscBlaschkeZeros_iff.mpr hA) hw]
  · exact ⟨fun h ↦ False.elim (hw h.1),
      fun hwA ↦ False.elim (hw (mem_ball_zero_iff.mpr (hA w hwA)))⟩

/-- Every finite Blaschke element has a finite interior zero set $Z(B)$. -/
theorem finite_hInftyZeroSet_of_isFiniteBlaschkeElement {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsFiniteBlaschkeElement B) : (hInftyZeroSet B).Finite := by
  classical
  rcases hB with ⟨u, A, hA, rfl⟩
  exact A.toFinset.finite_toSet.subset fun _ hw ↦
    Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
      ((mem_hInftyZeroSet_finiteBlaschkeHInfty_iff u hA).mp hw))

/-- Exact analytic zero multiplicity of `finiteBlaschkeHInfty u hA`: at every $w \in \mathbb{C}$,
`hInftyZeroMult (finiteBlaschkeHInfty u hA) w = A.count w`. -/
@[simp, grind =]
theorem hInftyZeroMult_finiteBlaschkeHInfty (u : Circle) {A : Multiset ℂ}
    (hA : ∀ a ∈ A, ‖a‖ < 1) (w : ℂ) :
    hInftyZeroMult (finiteBlaschkeHInfty u hA) w = A.count w := by
  classical
  induction A using Multiset.induction_on generalizing u with
  | empty =>
    have heq : finiteBlaschkeHInfty u hA = algebraMap ℂ _ (u : ℂ) :=
      Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ by
        simp [coe_finiteBlaschkeHInfty_apply, Algebra.algebraMap_eq_smul_one]
    rw [heq, Multiset.count_zero]
    exact hInftyZeroMult_eq_zero_of_isUnit
      ((isUnit_iff_ne_zero.mpr u.coe_ne_zero).map (algebraMap ℂ _)) w
  | cons a s ih =>
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    have hs : ∀ b ∈ s, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have ha_sing : ∀ x ∈ ({a} : Multiset ℂ), ‖x‖ < 1 := fun _ hx ↦ Multiset.mem_singleton.mp hx ▸ ha
    have hsplit : finiteBlaschkeHInfty u hA =
        finiteBlaschkeHInfty 1 ha_sing * finiteBlaschkeHInfty u hs := by
      rw [finiteBlaschkeHInfty_mul 1 u ha_sing hs, one_mul]
      exact Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ by simp
    rw [hsplit, hInftyZeroMult_mul
      (isFiniteBlaschkeElement_finiteBlaschkeHInfty 1 ha_sing).ne_zero
      (isFiniteBlaschkeElement_finiteBlaschkeHInfty u hs).ne_zero, ih u hs]
    have hsingle : hInftyZeroMult (finiteBlaschkeHInfty 1 ha_sing) w =
        if w = a then 1 else 0 := by
      by_cases hw : w ∈ ball (0 : ℂ) 1
      · rw [← hInftyZeroMult_mul_of_isUnit_right _ (isUnit_one_sub_conj_mul_hInftyCoord ha),
          single_finiteBlaschkeHInfty_mul_denom ha, hInftyZeroMult_coord_sub a hw]
      · rw [hInftyZeroMult_of_notMem_ball _ hw, ite_eq_right_iff.mpr fun hwa ↦
          False.elim (hw (mem_ball_zero_iff.mpr (by rw [hwa]; exact ha)))]
    rw [hsingle, Multiset.count_cons, add_comm]

/-- A Blaschke element $B \in H^\infty(\mathbb{D})$ has a nonempty interior zero set $Z(B)$ if and
only if $B$ is not a constant scalar multiple of $1$. -/
theorem nonempty_hInftyZeroSet_iff_not_exists_algebraMap_of_isBlaschkeElement
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B) :
    (hInftyZeroSet B).Nonempty ↔
      ¬ ∃ c : ℂ, B = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c := by
  refine ⟨fun ⟨w, hw⟩ ⟨c, hc⟩ ↦ ?_, fun hnc ↦ ?_⟩
  · have hc_ne : c ≠ 0 := fun h0 ↦ hB.ne_zero (by rw [hc, h0, map_zero])
    have hu : IsUnit B := hc ▸ (isUnit_iff_ne_zero.mpr hc_ne).map (algebraMap ℂ _)
    rw [hInftyZeroSet_eq_empty_of_isUnit hu] at hw; exact notMem_empty w hw
  · by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    rcases isBlaschkeElement_iff.mp hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
    · have hA0 : A = 0 := by
        by_contra hne; obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have hmem := (mem_hInftyZeroSet_finiteBlaschkeHInfty_iff u hA).mpr ha
        rw [hemp] at hmem; exact notMem_empty a hmem
      refine hnc ⟨(u : ℂ), Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ ?_⟩
      simp [coe_finiteBlaschkeHInfty_apply, hA0, Algebra.algebraMap_eq_smul_one]
    · refine hnc ⟨(u : ℂ), blaschkeSeqHInfty_eq_algebraMap_of_forall_ne_zero u hz fun w hw0 ↦ ?_⟩
      have hmem := (mem_hInftyZeroSet_coe_iff w).mpr hw0
      rw [hemp] at hmem; exact notMem_empty w.1 hmem

/-- A finite Blaschke element $B \in H^\infty(\mathbb{D})$ has a nonempty interior zero set $Z(B)$
if and only if $B$ is not a constant scalar multiple of $1$. -/
theorem IsFiniteBlaschkeElement.nonempty_hInftyZeroSet_iff_not_exists_algebraMap
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B) :
    (hInftyZeroSet B).Nonempty ↔
      ¬ ∃ c : ℂ, B = algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c :=
  nonempty_hInftyZeroSet_iff_not_exists_algebraMap_of_isBlaschkeElement hB.isBlaschkeElement

/-- The special involutive disc automorphism $\tau_a(z) = (a - z) / (1 - \bar{a} z)$
($a \in \mathbb{D}$) bundled as an element of $H^\infty(\mathbb{D})$. -/
noncomputable def specialDiscAutHInfty (a : Complex.UnitDisc) :
    HInftyBanachAlg (ball (0 : ℂ) 1) :=
  hInftyCompAut (specialDiscAut a) hInftyCoord

lemma specialDiscAutHInfty_def (a : Complex.UnitDisc) :
    specialDiscAutHInfty a = hInftyCompAut (specialDiscAut a) hInftyCoord := rfl

@[simp, grind =]
lemma coe_specialDiscAutHInfty_apply (a : Complex.UnitDisc) (z : ball (0 : ℂ) 1) :
    (specialDiscAutHInfty a).1 z = discAutMap (specialDiscAut a) z.1 := by
  rw [specialDiscAutHInfty_def, coe_hInftyCompAut_apply, coe_hInftyCoord_apply]

/-- `specialDiscAutHInfty a` equals the single-factor finite Blaschke product with phase `-1` and
zero `(a : ℂ)`. -/
theorem specialDiscAutHInfty_eq_finiteBlaschkeHInfty (a : Complex.UnitDisc) :
    specialDiscAutHInfty a =
      finiteBlaschkeHInfty (-1) (show ∀ x ∈ ({(a : ℂ)} : Multiset ℂ), ‖x‖ < 1 from
        fun _ hx ↦ Multiset.mem_singleton.mp hx ▸ a.norm_lt_one) := by
  apply Subtype.ext; ext z
  rw [coe_specialDiscAutHInfty_apply, coe_finiteBlaschkeHInfty_apply, blaschkeProduct_singleton,
    Circle.coe_neg, Circle.coe_one, blaschkeFactor_def, discAutMap_specialDiscAut]; ring

/-- Every `specialDiscAutHInfty a` ($a \in \mathbb{D}$) is a finite Blaschke element. -/
theorem isFiniteBlaschkeElement_specialDiscAutHInfty (a : Complex.UnitDisc) :
    IsFiniteBlaschkeElement (specialDiscAutHInfty a) := by
  rw [specialDiscAutHInfty_eq_finiteBlaschkeHInfty a]
  exact isFiniteBlaschkeElement_finiteBlaschkeHInfty _ _

/-- `specialDiscAutHInfty a` is nonzero in $H^\infty(\mathbb{D})$. -/
theorem specialDiscAutHInfty_ne_zero (a : Complex.UnitDisc) : specialDiscAutHInfty a ≠ 0 :=
  (isFiniteBlaschkeElement_specialDiscAutHInfty a).ne_zero

/-- The interior zero set of $\tau_a \in H^\infty(\mathbb{D})$ is the singleton
$\{(a : \mathbb{C})\}$. -/
@[simp, grind =]
theorem hInftyZeroSet_specialDiscAutHInfty (a : Complex.UnitDisc) :
    hInftyZeroSet (specialDiscAutHInfty a) = {(a : ℂ)} := by
  ext w; rw [specialDiscAutHInfty_eq_finiteBlaschkeHInfty a,
    mem_hInftyZeroSet_finiteBlaschkeHInfty_iff, Multiset.mem_singleton, mem_singleton_iff]

/-- The analytic zero multiplicity of $\tau_a \in H^\infty(\mathbb{D})$ is $1$ at $a$ and $0$
elsewhere. -/
@[simp, grind =]
theorem hInftyZeroMult_specialDiscAutHInfty (a : Complex.UnitDisc) (w : ℂ) :
    hInftyZeroMult (specialDiscAutHInfty a) w = if w = (a : ℂ) then 1 else 0 := by
  classical
  rw [specialDiscAutHInfty_eq_finiteBlaschkeHInfty a, hInftyZeroMult_finiteBlaschkeHInfty,
    Multiset.count_singleton]

end FiniteBlaschkeAndSpecialDiscAut

/-! ### 2. Riesz Blaschke division in $H^\infty(\mathbb{D})$ -/

section RieszBlaschkeDivision

/-- Multiplication by any inner element in $H^\infty(\mathbb{D})$ preserves supremum norms:
$\|B g\| = \|g\|$. -/
theorem norm_mul_of_isInnerElement_left {B : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hB : IsInnerElement B) (g : HInftyBanachAlg (ball (0 : ℂ) 1)) : ‖B * g‖ = ‖g‖ := by
  refine le_antisymm ((norm_mul_le B g).trans (by nlinarith [hB.norm_le_one, norm_nonneg g])) ?_
  refine norm_hInfty_le_of_ae_norm_radialBoundaryValue_le (norm_nonneg (B * g)) ?_
  filter_upwards [hB.2, fatouRadialLimitProperty g] with t ⟨LB, hLB, hnB⟩ ⟨Lg, hLg⟩
  have hmul : HasRadialBoundaryLimitAt (B * g) t (LB * Lg) := hLB.mul hLg
  have heq : ‖radialBoundaryValue g t‖ = ‖radialBoundaryValue (B * g) t‖ := by
    rw [hLg.radialBoundaryValue_eq, hmul.radialBoundaryValue_eq, norm_mul, hnB, one_mul]
  rw [heq]
  exact norm_radialBoundaryValue_le_norm (B * g) t

private lemma exists_mul_of_finiteBlaschkeHInfty_of_le_hInftyZeroMult (u : Circle)
    {A : Multiset ℂ} (hA : ∀ a ∈ A, ‖a‖ < 1) {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hle : ∀ w ∈ ball (0 : ℂ) 1,
      hInftyZeroMult (finiteBlaschkeHInfty u hA) w ≤ hInftyZeroMult f w) :
    ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), f = finiteBlaschkeHInfty u hA * g := by
  classical
  induction A using Multiset.induction_on generalizing u f with
  | empty =>
    have heq : finiteBlaschkeHInfty u hA = algebraMap ℂ _ (u : ℂ) :=
      Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ by
        simp [coe_finiteBlaschkeHInfty_apply, Algebra.algebraMap_eq_smul_one]
    refine ⟨algebraMap ℂ _ ((u⁻¹ : Circle) : ℂ) * f, ?_⟩
    rw [heq, ← mul_assoc, ← map_mul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, map_one,
      one_mul]
  | cons a s ih =>
    rcases eq_or_ne f 0 with rfl | hf; · exact ⟨0, (mul_zero _).symm⟩
    have ha : ‖a‖ < 1 := hA a (Multiset.mem_cons_self a s)
    have ha_ball : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr ha
    have hs : ∀ b ∈ s, ‖b‖ < 1 := fun b hb ↦ hA b (Multiset.mem_cons_of_mem hb)
    have ha_sing : ∀ x ∈ ({a} : Multiset ℂ), ‖x‖ < 1 := fun _ hx ↦ Multiset.mem_singleton.mp hx ▸ ha
    have hsplit : finiteBlaschkeHInfty u hA =
        finiteBlaschkeHInfty 1 ha_sing * finiteBlaschkeHInfty u hs := by
      rw [finiteBlaschkeHInfty_mul 1 u ha_sing hs, one_mul]
      exact Subtype.ext <| BoundedContinuousFunction.ext fun _ ↦ by simp
    have hpos_a : 0 < hInftyZeroMult f a := by
      have h1 := hle a ha_ball
      rw [hInftyZeroMult_finiteBlaschkeHInfty, Multiset.count_cons_self] at h1; omega
    have hfa0 : f.1 ⟨a, ha_ball⟩ = 0 :=
      (mem_hInftyZeroSet_coe_iff ⟨a, ha_ball⟩).mp ((hInftyZeroMult_pos_iff hf).mp hpos_a)
    obtain ⟨k, hk⟩ := exists_hInfty_sub_eq_coord_sub_mul f ha_ball
    rw [hfa0, map_zero, sub_zero, ← single_finiteBlaschkeHInfty_mul_denom ha, mul_assoc] at hk
    set f₁ : HInftyBanachAlg (ball (0 : ℂ) 1) :=
      (1 - algebraMap ℂ _ (starRingEnd ℂ a) * hInftyCoord) * k
    have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf (by rw [hk, h0, mul_zero])
    have hle₁ : ∀ w ∈ ball (0 : ℂ) 1,
        hInftyZeroMult (finiteBlaschkeHInfty u hs) w ≤ hInftyZeroMult f₁ w := fun w hw ↦ by
      have hw_le := hle w hw
      rw [hsplit, hk,
        hInftyZeroMult_mul (isFiniteBlaschkeElement_finiteBlaschkeHInfty 1 ha_sing).ne_zero
          (isFiniteBlaschkeElement_finiteBlaschkeHInfty u hs).ne_zero,
        hInftyZeroMult_mul (isFiniteBlaschkeElement_finiteBlaschkeHInfty 1 ha_sing).ne_zero
          hf₁_ne] at hw_le
      omega
    obtain ⟨g, hg⟩ := ih u hs hle₁
    exact ⟨g, by rw [hk, hg, hsplit, mul_assoc]⟩

/-- **Riesz Blaschke division in $H^\infty(\mathbb{D})$**: if $B \in H^\infty(\mathbb{D})$ is a
Blaschke element and $f \in H^\infty(\mathbb{D})$ satisfies
$\mathrm{mult}_B(w) \le \mathrm{mult}_f(w)$ at every $w \in B(0, 1)$, then
$f \in B H^\infty(\mathbb{D})$. -/
theorem mem_hInftyPrincipalSubalgebra_of_isBlaschkeElement_of_le_hInftyZeroMult
    {B f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B)
    (hle : ∀ w ∈ ball (0 : ℂ) 1, hInftyZeroMult B w ≤ hInftyZeroMult f w) :
    f ∈ hInftyPrincipalSubalgebra B := by
  classical
  rcases eq_or_ne f 0 with rfl | hf; · exact zero_mem _
  rw [mem_hInftyPrincipalSubalgebra_iff]
  rcases isBlaschkeElement_iff.mp hB with ⟨u, A, hA, rfl⟩ | ⟨u, z, hz, rfl⟩
  · exact exists_mul_of_finiteBlaschkeHInfty_of_le_hInftyZeroMult u hA hle
  · have hB₀_ne : blaschkeSeqHInfty u hz ≠ 0 := hB.ne_zero
    let F : ℂ → ℂ := bcfZeroExtend f.1
    let B_ext : ℂ → ℂ := bcfZeroExtend (blaschkeSeqHInfty u hz).1
    have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) := f.2.analyticOnNhd isOpen_ball
    have hB_an : AnalyticOnNhd ℂ B_ext (ball (0 : ℂ) 1) :=
      (blaschkeSeqHInfty u hz).2.analyticOnNhd isOpen_ball
    have hloc : ∀ a ∈ ball (0 : ℂ) 1,
        ∃ q : ℂ → ℂ, AnalyticAt ℂ q a ∧ ∀ᶠ w in 𝓝 a, F w = B_ext w * q w := fun a ha ↦ by
      obtain ⟨qf, hqf_an, -, hqf_ev⟩ := (hF_an a ha).analyticOrderAt_eq_natCast.mp
        (analyticOrderAt_bcfZeroExtend_eq_hInftyZeroMult hf ha)
      obtain ⟨qB, hqB_an, hqB_ne, hqB_ev⟩ := (hB_an a ha).analyticOrderAt_eq_natCast.mp
        (analyticOrderAt_bcfZeroExtend_eq_hInftyZeroMult hB₀_ne ha)
      let d : ℕ := hInftyZeroMult f a - hInftyZeroMult (blaschkeSeqHInfty u hz) a
      have hd_add : hInftyZeroMult (blaschkeSeqHInfty u hz) a + d = hInftyZeroMult f a :=
        Nat.add_sub_of_le (hle a ha)
      refine ⟨fun w ↦ ((w - a) ^ d * qf w) / qB w,
        (((analyticAt_id.sub analyticAt_const).pow d).mul hqf_an).div hqB_an hqB_ne, ?_⟩
      filter_upwards [hqf_ev, hqB_ev, hqB_an.continuousAt.eventually_ne hqB_ne] with w hwf hwB hne
      rw [hwf, hwB, smul_eq_mul, smul_eq_mul, ← hd_add, pow_add]; field_simp [hne]
    choose q_loc hq_an hq_ev using hloc
    let Q : ℂ → ℂ := fun w ↦ if hw : w ∈ ball (0 : ℂ) 1 then q_loc w hw w else 0
    have hQ_mul : ∀ w ∈ ball (0 : ℂ) 1, F w = B_ext w * Q w := fun w hw ↦ by
      simp only [Q, hw, ↓reduceDIte]; exact (hq_ev w hw).self_of_nhds
    have hB_ev_ne : ∀ a ∈ ball (0 : ℂ) 1, ∀ᶠ w in 𝓝[≠] a, B_ext w ≠ 0 := fun a ha ↦
      ((hB_an a ha).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h ↦
        analyticOrderAt_bcfZeroExtend_ne_top hB₀_ne ha (analyticOrderAt_eq_top.mpr h)
    have hQ_eq_loc : ∀ a (ha : a ∈ ball (0 : ℂ) 1), Q =ᶠ[𝓝 a] q_loc a ha := fun a ha ↦ by
      have hQ_punct : ∀ᶠ w in 𝓝[≠] a, Q w = q_loc a ha w := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds ha),
          nhdsWithin_le_nhds (hq_ev a ha), hB_ev_ne a ha] with w hw hFeq hBne
        exact mul_left_cancel₀ hBne ((hQ_mul w hw).symm.trans hFeq)
      have hQ_at_a : Q a = q_loc a ha a := by simp only [Q, ha, ↓reduceDIte]
      rw [Filter.EventuallyEq, _root_.eventually_nhds_iff]
      rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hQ_punct
      rcases hQ_punct with ⟨U, hU, hU_open, haU⟩
      refine ⟨U, fun w hwU ↦ ?_, hU_open, haU⟩
      by_cases hwa : w = a
      · exact hwa ▸ hQ_at_a
      · exact hU w hwU hwa
    have hQ_hol : DifferentiableOn ℂ Q (ball (0 : ℂ) 1) := fun a ha ↦
      ((hq_an a ha).congr (hQ_eq_loc a ha).symm).differentiableAt.differentiableWithinAt
    have hfin_div : ∀ s : Finset ℕ, ∃ gs : HInftyBanachAlg (ball (0 : ℂ) 1),
        f = blaschkeSubProd u hz (s : Set ℕ) * gs ∧ ‖gs‖ ≤ ‖f‖ := fun s ↦ by
      have hcomp := blaschkeSubProd_compl u hz (s : Set ℕ)
      have hBs_ne : blaschkeSubProd u hz (s : Set ℕ) ≠ 0 :=
        (isBlaschkeElement_blaschkeSubProd u hz _).ne_zero
      have hRs_ne : blaschkeSubProd 1 hz (s : Set ℕ)ᶜ ≠ 0 :=
        (isBlaschkeElement_blaschkeSubProd 1 hz _).ne_zero
      obtain ⟨u', hA', hBs_eq⟩ :=
        blaschkeSeqHInfty_eq_finiteBlaschkeHInfty u (hz.subtype (s : Set ℕ))
      have hBs_eq' : blaschkeSubProd u hz (s : Set ℕ) = finiteBlaschkeHInfty u' hA' :=
        (blaschkeSubProd_def u hz (s : Set ℕ)).trans hBs_eq
      have hBs_le : ∀ w ∈ ball (0 : ℂ) 1,
          hInftyZeroMult (finiteBlaschkeHInfty u' hA') w ≤ hInftyZeroMult f w := fun w hw ↦ by
        have hw_le := hle w hw
        rw [hcomp, hInftyZeroMult_mul hBs_ne hRs_ne, hBs_eq'] at hw_le; omega
      obtain ⟨gs, hgs⟩ := exists_mul_of_finiteBlaschkeHInfty_of_le_hInftyZeroMult u' hA' hBs_le
      rw [← hBs_eq'] at hgs
      refine ⟨gs, hgs, ?_⟩
      rw [hgs, norm_mul_of_isInnerElement_left
        (hBs_eq' ▸ isInnerElement_finiteBlaschkeHInfty u' hA')]
    have hQ_le_of_ne : ∀ w ∈ ball (0 : ℂ) 1, B_ext w ≠ 0 → ‖Q w‖ ≤ ‖f‖ := fun w hw hBw_ne ↦ by
      have hm := multipliable_normalizedBlaschkeFactor hz hw
      let L := SummationFilter.unconditional ℕ
      have : L.filter.NeBot := inferInstance
      have hBs_val : ∀ s : Finset ℕ,
          (blaschkeSubProd u hz (s : Set ℕ)).1 ⟨w, hw⟩ =
            (u : ℂ) * ∏ k ∈ s, normalizedBlaschkeFactor (z k) w := fun s ↦ by
        simp only [blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
          tprod_fintype]
        congr 1; exact Finset.prod_coe_sort s (fun k ↦ normalizedBlaschkeFactor (z k) w)
      have hBs_lim : Tendsto (fun s : Finset ℕ ↦ (blaschkeSubProd u hz (s : Set ℕ)).1 ⟨w, hw⟩)
          L.filter (𝓝 (B_ext w)) := by
        have hBw_eq : B_ext w = (u : ℂ) * ∏' k : ℕ, normalizedBlaschkeFactor (z k) w := by
          dsimp only [B_ext]
          rw [bcfZeroExtend_of_mem _ hw, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def]
        rw [hBw_eq]
        simpa only [hBs_val] using hm.hasProd.const_mul (u : ℂ)
      have hquot_lim : Tendsto (fun s : Finset ℕ ↦
          ‖F w / (blaschkeSubProd u hz (s : Set ℕ)).1 ⟨w, hw⟩‖) L.filter (𝓝 ‖Q w‖) := by
        have hQ_eq : F w / B_ext w = Q w := by rw [hQ_mul w hw, mul_div_cancel_left₀ _ hBw_ne]
        rw [← hQ_eq]
        exact continuous_norm.continuousAt.tendsto.comp (tendsto_const_nhds.div hBs_lim hBw_ne)
      refine le_of_tendsto hquot_lim ?_
      filter_upwards [hBs_lim.eventually_ne hBw_ne] with s hs_ne
      obtain ⟨gs, hgs, hgs_norm⟩ := hfin_div s
      have heval : F w = (blaschkeSubProd u hz (s : Set ℕ)).1 ⟨w, hw⟩ * gs.1 ⟨w, hw⟩ := by
        dsimp only [F]; rw [bcfZeroExtend_of_mem f.1 hw, hgs]; rfl
      rw [heval, mul_div_cancel_left₀ _ hs_ne]
      exact (BoundedContinuousFunction.norm_coe_le_norm gs.1 ⟨w, hw⟩).trans hgs_norm
    have hQ_le : ∀ w ∈ ball (0 : ℂ) 1, ‖Q w‖ ≤ ‖f‖ := fun w hw ↦ by
      by_cases hBw : B_ext w ≠ 0
      · exact hQ_le_of_ne w hw hBw
      · have hQ_cont : ContinuousAt (fun z' ↦ ‖Q z'‖) w :=
          continuous_norm.continuousAt.comp
            (hQ_hol.continuousOn.continuousAt (isOpen_ball.mem_nhds hw))
        have hlim : Tendsto (fun z' ↦ ‖Q z'‖) (𝓝[≠] w) (𝓝 ‖Q w‖) :=
          hQ_cont.tendsto.mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hlim ?_
        filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hw), hB_ev_ne w hw]
          with z' hz' hBz'
        exact hQ_le_of_ne z' hz' hBz'
    refine ⟨toHInftyBanachAlg ⟨hQ_hol, ‖f‖, norm_nonneg f, hQ_le⟩,
      Subtype.ext <| BoundedContinuousFunction.ext fun w ↦ ?_⟩
    have h1 := hQ_mul w.1 w.2; dsimp only [F, B_ext] at h1
    rw [bcfZeroExtend_of_mem f.1 w.2, bcfZeroExtend_of_mem _ w.2] at h1; exact h1

end RieszBlaschkeDivision

/-! ### 3. Automorphism criteria for general and finite Blaschke principal subalgebras -/

section BlaschkeAutomorphismCriteria

/-- **Blaschke subalgebra automorphism criterion (all interior points)**: for a disc automorphism
$\varphi \in \mathrm{Aut}(\mathbb{D})$ and a Blaschke element $B \in H^\infty(\mathbb{D})$, the
composition operator $C_\varphi$ restricts to an automorphism of $B H^\infty$ if and only if
$\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ for every $w \in B(0, 1)$. -/
theorem bijOn_hInftyCompAut_isBlaschkeElement_iff
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra B) (hInftyPrincipalSubalgebra B) ↔
      ∀ w ∈ ball (0 : ℂ) 1, hInftyZeroMult B (discAutMap φ w) = hInftyZeroMult B w := by
  refine ⟨fun h w hw ↦ hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal h hw, fun hall ↦ ?_⟩
  have hmem₁ : hInftyCompAut φ B ∈ hInftyPrincipalSubalgebra B :=
    mem_hInftyPrincipalSubalgebra_of_isBlaschkeElement_of_le_hInftyZeroMult hB fun w hw ↦ by
      rw [hInftyZeroMult_hInftyCompAut φ B hw, hall w hw]
  have hmem₂ : hInftyCompAut φ⁻¹ B ∈ hInftyPrincipalSubalgebra B :=
    mem_hInftyPrincipalSubalgebra_of_isBlaschkeElement_of_le_hInftyZeroMult hB fun w hw ↦ by
      rw [hInftyZeroMult_hInftyCompAut φ⁻¹ B hw]
      have hinv := hall (discAutMap φ⁻¹ w) (mapsTo_discAutMap_ball φ⁻¹ hw)
      rw [discAutMap_apply_inv_of_mem_ball φ hw] at hinv; exact hinv.le
  obtain ⟨g₁, hg₁⟩ := mem_hInftyPrincipalSubalgebra_iff.mp hmem₁
  obtain ⟨g₂, hg₂⟩ := mem_hInftyPrincipalSubalgebra_iff.mp hmem₂
  have hunit : g₁ * hInftyCompAut φ g₂ = 1 := mul_left_cancel₀ hB.ne_zero <| by
    calc B * (g₁ * hInftyCompAut φ g₂)
        = (B * g₁) * hInftyCompAut φ g₂ := (mul_assoc _ _ _).symm
      _ = hInftyCompAut φ (B * g₂) := by rw [← hg₁, ← map_mul]
      _ = hInftyCompAut φ (hInftyCompAut φ⁻¹ B) := by rw [← hg₂]
      _ = B * 1 := by rw [← hInftyCompAut_symm, AlgEquiv.apply_symm_apply, mul_one]
  exact bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit B φ
    ⟨g₁, .of_mul_eq_one _ hunit, hg₁⟩

/-- **Blaschke subalgebra automorphism criterion (zero-set bijection form)**: for
$\varphi \in \mathrm{Aut}(\mathbb{D})$ and a Blaschke element $B \in H^\infty(\mathbb{D})$,
$C_\varphi$ restricts to an automorphism of $B H^\infty$ if and only if $\varphi$ maps the
interior zero set $Z(B)$ bijectively onto itself and preserves zero multiplicities on $Z(B)$. -/
theorem bijOn_hInftyCompAut_isBlaschkeElement_iff_bijOn_zeroSet
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra B) (hInftyPrincipalSubalgebra B) ↔
      BijOn (discAutMap φ) (hInftyZeroSet B) (hInftyZeroSet B) ∧
        ∀ w ∈ hInftyZeroSet B, hInftyZeroMult B (discAutMap φ w) = hInftyZeroMult B w := by
  rw [bijOn_hInftyCompAut_isBlaschkeElement_iff hB φ]
  refine ⟨fun hall ↦ ⟨⟨fun w hw ↦ ?_,
      (bijOn_discAutMap_ball φ).injOn.mono (hInftyZeroSet_subset_ball B), fun w hw ↦ ?_⟩,
      fun w hw ↦ hall w (hInftyZeroSet_subset_ball B hw)⟩,
    fun ⟨hBijZ, hmultZ⟩ w hw ↦ ?_⟩
  · rw [← hInftyZeroMult_pos_iff hB.ne_zero, hall w (hInftyZeroSet_subset_ball B hw)]
    exact (hInftyZeroMult_pos_iff hB.ne_zero).mpr hw
  · have hw_ball := hInftyZeroSet_subset_ball B hw
    refine ⟨discAutMap φ⁻¹ w, ?_, discAutMap_apply_inv_of_mem_ball φ hw_ball⟩
    rw [← hInftyZeroMult_pos_iff hB.ne_zero,
      ← hall (discAutMap φ⁻¹ w) (mapsTo_discAutMap_ball φ⁻¹ hw_ball),
      discAutMap_apply_inv_of_mem_ball φ hw_ball]
    exact (hInftyZeroMult_pos_iff hB.ne_zero).mpr hw
  · by_cases hwZ : w ∈ hInftyZeroSet B
    · exact hmultZ w hwZ
    · have hφwZ : discAutMap φ w ∉ hInftyZeroSet B := fun hmem ↦ by
        obtain ⟨z, hzZ, heq⟩ := hBijZ.surjOn hmem
        exact hwZ (((bijOn_discAutMap_ball φ).injOn (hInftyZeroSet_subset_ball B hzZ) hw heq) ▸ hzZ)
      rw [(hInftyZeroMult_eq_zero_iff hB.ne_zero).mpr hφwZ,
        (hInftyZeroMult_eq_zero_iff hB.ne_zero).mpr hwZ]

/-- **Finite-Blaschke subalgebra automorphism criterion for $\varphi \in
\mathrm{Aut}(\mathbb{D})$**: for a finite Blaschke element $B \in H^\infty(\mathbb{D})$ and
$\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an automorphism of $B H^\infty$
if and only if $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ for all $w \in Z(B)$. -/
theorem bijOn_hInftyCompAut_finiteBlaschke_iff
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra B) (hInftyPrincipalSubalgebra B) ↔
      ∀ w ∈ hInftyZeroSet B, hInftyZeroMult B (discAutMap φ w) = hInftyZeroMult B w := by
  classical
  rw [bijOn_hInftyCompAut_isBlaschkeElement_iff_bijOn_zeroSet hB.isBlaschkeElement φ]
  refine ⟨fun h ↦ h.2, fun hmult ↦ ⟨?_, hmult⟩⟩
  have hfin := finite_hInftyZeroSet_of_isFiniteBlaschkeElement hB
  have hmaps : MapsTo (discAutMap φ) (hInftyZeroSet B) (hInftyZeroSet B) := fun w hw ↦ by
    rw [← hInftyZeroMult_pos_iff hB.ne_zero, hmult w hw]
    exact (hInftyZeroMult_pos_iff hB.ne_zero).mpr hw
  have hinj : InjOn (discAutMap φ) (hInftyZeroSet B) :=
    (bijOn_discAutMap_ball φ).injOn.mono (hInftyZeroSet_subset_ball B)
  let S : Finset ℂ := hfin.toFinset
  have hinj_S : InjOn (discAutMap φ) (S : Set ℂ) := by rwa [Set.Finite.coe_toFinset]
  have hS_img : S.image (discAutMap φ) = S := Finset.eq_of_subset_of_card_le
    (fun v hv ↦ by
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
      exact hfin.mem_toFinset.mpr (hmaps (hfin.mem_toFinset.mp hu)))
    (by rw [Finset.card_image_of_injOn hinj_S])
  refine ⟨hmaps, hinj, fun w hw ↦ ?_⟩
  have hwS : w ∈ S.image (discAutMap φ) := by
    rw [hS_img]; exact hfin.mem_toFinset.mpr hw
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hwS
  exact ⟨u, hfin.mem_toFinset.mp hu, rfl⟩

private lemma hInftyCompHom_eq_hInftyCompAut_of_eqOn {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {ψ : TauCeti.unitDiscAut} (heq : EqOn φ (discAutMap ψ) (ball (0 : ℂ) 1)) :
    ⇑(hInftyCompHom hφ hm) = ⇑(hInftyCompAut ψ) := by
  ext f : 1; apply Subtype.ext; ext z
  rw [coe_hInftyCompHom_apply, coe_hInftyCompAut_apply]
  congr 1; exact Subtype.ext (heq z.2)

/-- **Characterization of composition automorphisms of $B H^\infty$ for finite Blaschke products**:
for any holomorphic self-map $\varphi : B(0, 1) \to B(0, 1)$ and finite Blaschke element
$B \in H^\infty(\mathbb{D})$, the composition operator $C_\varphi$ maps $B H^\infty$ bijectively
onto itself if and only if $\varphi$ agrees on $B(0, 1)$ with a disc automorphism
$\psi \in \mathrm{Aut}(\mathbb{D})$ and $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ for
every $w \in Z(B)$. -/
theorem bijOn_hInftyCompHom_finiteBlaschke_iff
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B) :
    BijOn (hInftyCompHom hφ hm) (hInftyPrincipalSubalgebra B) (hInftyPrincipalSubalgebra B) ↔
      (∃ ψ : TauCeti.unitDiscAut, EqOn φ (discAutMap ψ) (ball (0 : ℂ) 1)) ∧
        ∀ w ∈ hInftyZeroSet B, hInftyZeroMult B (φ w) = hInftyZeroMult B w := by
  refine ⟨fun hBij ↦ ?_, fun ⟨⟨ψ, heq⟩, hmult⟩ ↦ ?_⟩
  · obtain ⟨ψ, heq, -⟩ :=
      existsUnique_discAut_of_bijOn_hInftyCompHom_principal hB.ne_zero hφ hm hBij
    rw [hInftyCompHom_eq_hInftyCompAut_of_eqOn hφ hm heq] at hBij
    exact ⟨⟨ψ, heq⟩, fun w hw ↦ by
      rw [heq (hInftyZeroSet_subset_ball B hw)]
      exact (bijOn_hInftyCompAut_finiteBlaschke_iff hB ψ).mp hBij w hw⟩
  · rw [hInftyCompHom_eq_hInftyCompAut_of_eqOn hφ hm heq,
      bijOn_hInftyCompAut_finiteBlaschke_iff hB ψ]
    exact fun w hw ↦ by rw [← heq (hInftyZeroSet_subset_ball B hw)]; exact hmult w hw

end BlaschkeAutomorphismCriteria

/-! ### 4. Infinite-Blaschke counterexample when zero-set surjectivity is omitted -/

section InfiniteBlaschkeCounterexample

/-- The hyperbolic disc automorphism $\varphi(z) = \frac{z + 1/2}{1 + z/2} \in
\mathrm{Aut}(\mathbb{D})$. -/
noncomputable def hyperbolicShiftDiscAut : TauCeti.unitDiscAut :=
  let a : Complex.UnitDisc := Complex.UnitDisc.mk (-1 / 2 : ℂ) (by norm_num)
  ⟨TauCeti.unitDiscStandardAutomorphismEquiv 1 a,
    TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut 1 a⟩

lemma hyperbolicShiftDiscAut_def :
    hyperbolicShiftDiscAut =
      let a : Complex.UnitDisc := Complex.UnitDisc.mk (-1 / 2 : ℂ) (by norm_num)
      ⟨TauCeti.unitDiscStandardAutomorphismEquiv 1 a,
        TauCeti.unitDiscStandardAutomorphismEquiv_mem_unitDiscAut 1 a⟩ := rfl

/-- Explicit planar formula $\varphi(z) = \frac{z + 1/2}{1 + z/2}$ for
`hyperbolicShiftDiscAut`. -/
@[simp, grind =]
theorem discAutMap_hyperbolicShiftDiscAut (z : ℂ) :
    discAutMap hyperbolicShiftDiscAut z = (z + 1 / 2) / (1 + z / 2) := by
  rw [discAutMap_eq_of_eq_standard (φ := hyperbolicShiftDiscAut) rfl, Circle.coe_one, one_mul,
    Complex.UnitDisc.coe_mk, map_div₀, map_neg, map_one, map_ofNat]; ring

/-- Forward orbit $z_n = \varphi^{[n]}(0) = \frac{3^n - 1}{3^n + 1} \in B(0, 1)$
($n \in \mathbb{N}$) of the origin under `hyperbolicShiftDiscAut`. -/
noncomputable def hyperbolicOrbitSeq (n : ℕ) : ℂ :=
  ((((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1) : ℝ) : ℂ)

lemma hyperbolicOrbitSeq_def (n : ℕ) :
    hyperbolicOrbitSeq n = ((((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1) : ℝ) : ℂ) := rfl

@[simp, grind =]
lemma hyperbolicOrbitSeq_zero : hyperbolicOrbitSeq 0 = 0 := by simp [hyperbolicOrbitSeq_def]

/-- `hyperbolicShiftDiscAut` shifts `hyperbolicOrbitSeq n` to `hyperbolicOrbitSeq (n + 1)`. -/
@[grind =]
theorem discAutMap_hyperbolicShiftDiscAut_orbit (n : ℕ) :
    discAutMap hyperbolicShiftDiscAut (hyperbolicOrbitSeq n) = hyperbolicOrbitSeq (n + 1) := by
  rw [discAutMap_hyperbolicShiftDiscAut, hyperbolicOrbitSeq_def, hyperbolicOrbitSeq_def]
  have hpos : (0 : ℝ) < (3 : ℝ) ^ n + 1 := by positivity
  have hpos_c : ((3 : ℂ) ^ n + 1) ≠ 0 := by exact_mod_cast hpos.ne'
  have hden2 : (1 : ℂ) + ((3 : ℂ) ^ n - 1) / ((3 : ℂ) ^ n + 1) / 2 ≠ 0 := by
    have hr : (0 : ℝ) < 1 + ((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1) / 2 := by
      have hge : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      linarith [div_nonneg (by linarith : (0 : ℝ) ≤ (3 : ℝ) ^ n - 1) hpos.le]
    exact_mod_cast hr.ne'
  push_cast; rw [pow_succ]; field_simp [hpos_c, hden2]; ring

/-- The $n$-th iterate of `discAutMap hyperbolicShiftDiscAut` at $0$ equals
`hyperbolicOrbitSeq n`. -/
theorem iterate_discAutMap_hyperbolicShiftDiscAut_zero (n : ℕ) :
    (discAutMap hyperbolicShiftDiscAut)^[n] 0 = hyperbolicOrbitSeq n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, discAutMap_hyperbolicShiftDiscAut_orbit]

private lemma real_hyperbolicOrbit_nonneg_and_lt_one (n : ℕ) :
    0 ≤ ((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1) ∧
      ((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1) < 1 := by
  have hge : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hpos : (0 : ℝ) < (3 : ℝ) ^ n + 1 := by positivity
  exact ⟨div_nonneg (by linarith) hpos.le, (div_lt_one hpos).mpr (by linarith)⟩

/-- The forward hyperbolic orbit $z_n = \frac{3^n - 1}{3^n + 1}$ is a Blaschke sequence in
$B(0, 1)$. -/
theorem isBlaschkeSeq_hyperbolicOrbitSeq : IsBlaschkeSeq hyperbolicOrbitSeq := by
  have hnorm : ∀ n : ℕ, ‖hyperbolicOrbitSeq n‖ = ((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1) := fun n ↦ by
    rw [hyperbolicOrbitSeq_def, Complex.norm_of_nonneg (real_hyperbolicOrbit_nonneg_and_lt_one n).1]
  refine ⟨fun n ↦ by
      rw [mem_ball_zero_iff, hnorm]; exact (real_hyperbolicOrbit_nonneg_and_lt_one n).2, ?_⟩
  refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left
    2).of_nonneg_of_le (fun n ↦ by
      rw [hnorm]; linarith [(real_hyperbolicOrbit_nonneg_and_lt_one n).2])
    fun n ↦ ?_
  rw [hnorm]
  have hpos : (0 : ℝ) < (3 : ℝ) ^ n + 1 := by positivity
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  rw [show 1 - ((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1) = 2 / ((3 : ℝ) ^ n + 1) by
      field_simp [hpos.ne']; ring,
    show 2 * (1 / 3 : ℝ) ^ n = 2 / (3 : ℝ) ^ n by rw [one_div, inv_pow, div_eq_mul_inv]]
  exact div_le_div_of_nonneg_left zero_le_two hpow_pos (by linarith)

/-- `hyperbolicOrbitSeq` is injective on $\mathbb{N}$. -/
theorem hyperbolicOrbitSeq_injective : Function.Injective hyperbolicOrbitSeq := by
  have hstrict : StrictMono (fun n : ℕ ↦ ((3 : ℝ) ^ n - 1) / ((3 : ℝ) ^ n + 1)) := fun m n hmn ↦ by
    have hlt : (3 : ℝ) ^ m < (3 : ℝ) ^ n := pow_lt_pow_right₀ (by norm_num) hmn
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact fun _ _ h ↦ hstrict.injective (Complex.ofReal_injective h)

/-- Infinite Blaschke product $B(z) = \prod_{n=0}^\infty b_{z_n}^{\mathrm{norm}}(z)$ over the
forward orbit $z_n = \frac{3^n - 1}{3^n + 1}$ of $0$ under `hyperbolicShiftDiscAut`. -/
noncomputable def hyperbolicOrbitBlaschke : HInftyBanachAlg (ball (0 : ℂ) 1) :=
  blaschkeSeqHInfty 1 isBlaschkeSeq_hyperbolicOrbitSeq

lemma hyperbolicOrbitBlaschke_def :
    hyperbolicOrbitBlaschke = blaschkeSeqHInfty 1 isBlaschkeSeq_hyperbolicOrbitSeq := rfl

@[simp, grind =]
lemma coe_hyperbolicOrbitBlaschke_apply (w : ball (0 : ℂ) 1) :
    hyperbolicOrbitBlaschke.1 w = blaschkeSeqMap 1 hyperbolicOrbitSeq w.1 := rfl

/-- `hyperbolicOrbitBlaschke` is a Blaschke element in $H^\infty(\mathbb{D})$. -/
theorem isBlaschkeElement_hyperbolicOrbitBlaschke :
    IsBlaschkeElement hyperbolicOrbitBlaschke :=
  isBlaschkeElement_iff.mpr (Or.inr ⟨1, hyperbolicOrbitSeq, isBlaschkeSeq_hyperbolicOrbitSeq, rfl⟩)

/-- The interior zero set of `hyperbolicOrbitBlaschke` is the forward orbit
`Set.range hyperbolicOrbitSeq`. -/
theorem hInftyZeroSet_hyperbolicOrbitBlaschke :
    hInftyZeroSet hyperbolicOrbitBlaschke = Set.range hyperbolicOrbitSeq := by
  ext w
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · rw [mem_hInftyZeroSet_iff, and_iff_right hw, bcfZeroExtend_of_mem _ hw,
      hyperbolicOrbitBlaschke_def, coe_blaschkeSeqHInfty_eq_zero_iff]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  · exact ⟨fun h ↦ False.elim (hw h.1),
      fun ⟨k, hk⟩ ↦ False.elim (hw (hk ▸ isBlaschkeSeq_hyperbolicOrbitSeq.1 k))⟩

private lemma hInftyZeroMult_blaschkeSeqHInfty_of_injective (u : Circle) {z : ℕ → ℂ}
    (hz : IsBlaschkeSeq z) (hinj : Function.Injective z) (n : ℕ) :
    hInftyZeroMult (blaschkeSeqHInfty u hz) (z n) = 1 := by
  classical
  have hcomp := blaschkeSubProd_compl u hz ({n} : Set ℕ)
  let B₁ := blaschkeSubProd u hz ({n} : Set ℕ)
  let R₁ := blaschkeSubProd 1 hz ({n} : Set ℕ)ᶜ
  have hB₁_ne : B₁ ≠ 0 := (isBlaschkeElement_blaschkeSubProd u hz _).ne_zero
  have hR₁_ne : R₁ ≠ 0 := (isBlaschkeElement_blaschkeSubProd 1 hz _).ne_zero
  rw [hcomp, hInftyZeroMult_mul hB₁_ne hR₁_ne]
  obtain ⟨u', hA', hB₁_eq⟩ :=
    blaschkeSeqHInfty_eq_finiteBlaschkeHInfty u (hz.subtype ({n} : Set ℕ))
  have hB₁_mult : hInftyZeroMult B₁ (z n) = 1 := by
    change hInftyZeroMult (blaschkeSeqHInfty u (hz.subtype ({n} : Set ℕ))) (z n) = 1
    rw [hB₁_eq, hInftyZeroMult_finiteBlaschkeHInfty]
    have hcard : (Finset.univ.val.map fun j : ↑({n} : Set ℕ) ↦ z j.1) = {z n} := by
      have huniv : (Finset.univ : Finset ↑({n} : Set ℕ)) = {⟨n, mem_singleton n⟩} := by
        ext ⟨k, hk⟩; simp [mem_singleton_iff.mp hk]
      rw [huniv]; simp
    rw [hcard, Multiset.count_singleton_self]
  have hR₁_mult : hInftyZeroMult R₁ (z n) = 0 := by
    rw [hInftyZeroMult_eq_zero_iff hR₁_ne]
    intro hmem
    have h0 : R₁.1 ⟨z n, hz.1 n⟩ = 0 := (mem_hInftyZeroSet_coe_iff ⟨z n, hz.1 n⟩).mp hmem
    obtain ⟨⟨k, hk⟩, hzk⟩ :=
      (coe_blaschkeSeqHInfty_eq_zero_iff 1 (hz.subtype _) ⟨z n, hz.1 n⟩).mp h0
    exact hk (mem_singleton_iff.mpr (hinj hzk).symm)
  rw [hB₁_mult, hR₁_mult]

/-- Every orbit point $z_n = \frac{3^n - 1}{3^n + 1}$ is a simple zero of
`hyperbolicOrbitBlaschke`. -/
@[simp, grind =]
theorem hInftyZeroMult_hyperbolicOrbitBlaschke_orbit (n : ℕ) :
    hInftyZeroMult hyperbolicOrbitBlaschke (hyperbolicOrbitSeq n) = 1 :=
  hInftyZeroMult_blaschkeSeqHInfty_of_injective 1 isBlaschkeSeq_hyperbolicOrbitSeq
    hyperbolicOrbitSeq_injective n

/-- `hyperbolicShiftDiscAut` preserves zero multiplicities of `hyperbolicOrbitBlaschke` at every
point of its interior zero set $Z(B)$. -/
theorem hInftyZeroMult_eq_on_zeroSet_hyperbolicOrbitBlaschke :
    ∀ w ∈ hInftyZeroSet hyperbolicOrbitBlaschke,
      hInftyZeroMult hyperbolicOrbitBlaschke (discAutMap hyperbolicShiftDiscAut w) =
        hInftyZeroMult hyperbolicOrbitBlaschke w := by
  intro w hw; rw [hInftyZeroSet_hyperbolicOrbitBlaschke] at hw; rcases hw with ⟨n, rfl⟩
  rw [discAutMap_hyperbolicShiftDiscAut_orbit, hInftyZeroMult_hyperbolicOrbitBlaschke_orbit,
    hInftyZeroMult_hyperbolicOrbitBlaschke_orbit]

/-- The principal subalgebra generated by `hyperbolicOrbitBlaschke` is forward-invariant under
`hInftyCompAut hyperbolicShiftDiscAut`. -/
theorem mapsTo_hInftyCompAut_hyperbolicOrbitBlaschke :
    MapsTo (hInftyCompAut hyperbolicShiftDiscAut)
      (hInftyPrincipalSubalgebra hyperbolicOrbitBlaschke)
      (hInftyPrincipalSubalgebra hyperbolicOrbitBlaschke) := by
  rintro _ ⟨g, rfl⟩
  have hB_ne := isBlaschkeElement_hyperbolicOrbitBlaschke.ne_zero
  have hBmem : hInftyCompAut hyperbolicShiftDiscAut hyperbolicOrbitBlaschke ∈
      hInftyPrincipalSubalgebra hyperbolicOrbitBlaschke :=
    mem_hInftyPrincipalSubalgebra_of_isBlaschkeElement_of_le_hInftyZeroMult
      isBlaschkeElement_hyperbolicOrbitBlaschke fun w hw ↦ by
        rw [hInftyZeroMult_hInftyCompAut _ _ hw]
        by_cases hwZ : w ∈ hInftyZeroSet hyperbolicOrbitBlaschke
        · exact (hInftyZeroMult_eq_on_zeroSet_hyperbolicOrbitBlaschke w hwZ).ge
        · rw [(hInftyZeroMult_eq_zero_iff hB_ne).mpr hwZ]; exact Nat.zero_le _
  obtain ⟨k, hk⟩ := mem_hInftyPrincipalSubalgebra_iff.mp hBmem
  rw [SetLike.mem_coe, mem_hInftyPrincipalSubalgebra_iff, map_mul, hk, mul_assoc]
  exact ⟨k * hInftyCompAut hyperbolicShiftDiscAut g, rfl⟩

/-- `hInftyCompAut hyperbolicShiftDiscAut` does not map the principal subalgebra of
`hyperbolicOrbitBlaschke` bijectively onto itself, because $\varphi(-1/2) = 0 \in Z(B)$ while
$-1/2 \notin Z(B)$. -/
theorem not_bijOn_hInftyCompAut_hyperbolicOrbitBlaschke :
    ¬ BijOn (hInftyCompAut hyperbolicShiftDiscAut)
        (hInftyPrincipalSubalgebra hyperbolicOrbitBlaschke)
        (hInftyPrincipalSubalgebra hyperbolicOrbitBlaschke) := by
  intro hBij
  have hball : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have hmult := hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal hBij hball
  have hφ_val : discAutMap hyperbolicShiftDiscAut (-1 / 2 : ℂ) = hyperbolicOrbitSeq 0 := by
    rw [discAutMap_hyperbolicShiftDiscAut, hyperbolicOrbitSeq_zero]; norm_num
  have hnotZ : (-1 / 2 : ℂ) ∉ hInftyZeroSet hyperbolicOrbitBlaschke := by
    rw [hInftyZeroSet_hyperbolicOrbitBlaschke]; rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    rw [hyperbolicOrbitSeq_def, Complex.ofReal_re] at hre; norm_num at hre
    linarith [(real_hyperbolicOrbit_nonneg_and_lt_one n).1]
  rw [hφ_val, hInftyZeroMult_hyperbolicOrbitBlaschke_orbit,
    (hInftyZeroMult_eq_zero_iff isBlaschkeElement_hyperbolicOrbitBlaschke.ne_zero).mpr hnotZ]
    at hmult
  exact one_ne_zero hmult

/-- **Infinite-Blaschke counterexample**: there exist an infinite Blaschke element
$B \in H^\infty(\mathbb{D})$ and a disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ such
that $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ holds for every $w \in Z(B)$, yet
$C_\varphi$ does not restrict to an automorphism of $B H^\infty$. -/
theorem exists_isBlaschkeElement_not_bijOn_of_mult_eq_on_zeroSet :
    ∃ (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (φ : TauCeti.unitDiscAut),
      IsBlaschkeElement B ∧
        (∀ w ∈ hInftyZeroSet B, hInftyZeroMult B (discAutMap φ w) = hInftyZeroMult B w) ∧
        ¬ BijOn (hInftyCompAut φ)
            (hInftyPrincipalSubalgebra B) (hInftyPrincipalSubalgebra B) :=
  ⟨hyperbolicOrbitBlaschke, hyperbolicShiftDiscAut, isBlaschkeElement_hyperbolicOrbitBlaschke,
    hInftyZeroMult_eq_on_zeroSet_hyperbolicOrbitBlaschke,
    not_bijOn_hInftyCompAut_hyperbolicOrbitBlaschke⟩

end InfiniteBlaschkeCounterexample

/-! ### 5. Non-Blaschke generator witness $\psi(z) = 1 + z$ and $\varphi = \tau_{1/2}$ -/

section NonBlaschkeRemark

/-- The non-Blaschke outer generator $1 + z \in H^\infty(\mathbb{D})$ has no zeros inside the open
unit disc $B(0, 1)$. -/
@[simp, grind =]
theorem hInftyZeroSet_one_add_hInftyCoord : hInftyZeroSet (1 + hInftyCoord) = ∅ := by
  ext w; simp only [mem_hInftyZeroSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hw h0; rw [bcfZeroExtend_of_mem _ hw] at h0
  have hw_eq : w = -1 := eq_neg_of_add_eq_zero_right h0
  have hlt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  rw [hw_eq, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt

/-- Because $Z(1 + z) = \emptyset$, zero-multiplicity equality on $Z(1 + z)$ holds vacuously for
every $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem hInftyZeroMult_eq_on_zeroSet_one_add_hInftyCoord (φ : TauCeti.unitDiscAut) :
    ∀ w ∈ hInftyZeroSet (1 + hInftyCoord),
      hInftyZeroMult (1 + hInftyCoord) (discAutMap φ w) =
        hInftyZeroMult (1 + hInftyCoord) w := by simp

/-- For $\psi(z) = 1 + z$ and $\varphi = \tau_{1/2}$, $C_\varphi(\psi) \notin \psi H^\infty$. -/
theorem hInftyCompAut_specialDiscAut_half_notMem_one_add_hInftyCoord :
    hInftyCompAut (specialDiscAut halfUnitDisc) (1 + hInftyCoord) ∉
      hInftyPrincipalSubalgebra (1 + hInftyCoord) := by
  rintro ⟨g, hg⟩
  let δ : ℝ := 1 / (2 * (‖g‖ + 1))
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le : δ ≤ 1 / 2 := by
    dsimp only [δ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [norm_nonneg g]
  let x : ℝ := -1 + δ
  have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    dsimp only [x]; constructor <;> linarith
  have heval := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ F.1 ⟨(x : ℂ), hx_ball⟩) hg
  have hlhs : (hInftyCompAut (specialDiscAut halfUnitDisc) (1 + hInftyCoord)).1 ⟨(x : ℂ), hx_ball⟩ =
      (((6 - 3 * δ) / (3 - δ) : ℝ) : ℂ) := by
    change 1 + discAutMap (specialDiscAut halfUnitDisc) (x : ℂ) = _
    rw [discAutMap_specialDiscAut, coe_halfUnitDisc]
    have h1 : (1 : ℂ) + ((1 / 2 : ℂ) - (x : ℂ)) / (1 - starRingEnd ℂ (1 / 2 : ℂ) * (x : ℂ)) =
        (((1 + (1 / 2 - x) / (1 - 1 / 2 * x)) : ℝ) : ℂ) := by
      rw [map_div₀, map_one, map_ofNat]; push_cast; rfl
    rw [h1]
    refine congrArg Complex.ofReal ?_
    dsimp only [x]
    have hden2 : (3 : ℝ) - δ ≠ 0 := by linarith
    have hden_eq : (1 : ℝ) - 1 / 2 * (-1 + δ) = (3 - δ) / 2 := by ring
    rw [hden_eq, div_div_eq_mul_div, one_add_div hden2]
    congr 1; ring
  have hrhs_norm : ‖((1 + hInftyCoord) * g).1 ⟨(x : ℂ), hx_ball⟩‖ ≤ 1 / 2 := by
    change ‖(1 + (x : ℂ)) * g.1 ⟨(x : ℂ), hx_ball⟩‖ ≤ 1 / 2
    rw [show 1 + (x : ℂ) = (δ : ℂ) by dsimp only [x]; push_cast; ring, norm_mul,
      Complex.norm_of_nonneg hδ_pos.le]
    calc δ * ‖g.1 ⟨(x : ℂ), hx_ball⟩‖
        ≤ δ * ‖g‖ := mul_le_mul_of_nonneg_left
          (BoundedContinuousFunction.norm_coe_le_norm g.1 _) hδ_pos.le
      _ ≤ (1 / (2 * (‖g‖ + 1))) * (‖g‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      _ = 1 / 2 := by field_simp [(by positivity : (0 : ℝ) < ‖g‖ + 1).ne']
  have hlhs_norm : 1 < ‖(((6 - 3 * δ) / (3 - δ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_of_nonneg (div_nonneg (by linarith) (by linarith)), one_lt_div (by linarith)]
    linarith
  have heq_norm := congrArg norm heval
  rw [hlhs] at heq_norm; linarith

/-- For $\psi(z) = 1 + z$ and $\varphi = \tau_{1/2}$, $C_\varphi$ does not restrict to an
automorphism of $(1 + z) H^\infty$. -/
theorem not_bijOn_hInftyCompAut_specialDiscAut_half_one_add_hInftyCoord :
    ¬ BijOn (hInftyCompAut (specialDiscAut halfUnitDisc))
        (hInftyPrincipalSubalgebra (1 + hInftyCoord))
        (hInftyPrincipalSubalgebra (1 + hInftyCoord)) :=
  fun hBij ↦ hInftyCompAut_specialDiscAut_half_notMem_one_add_hInftyCoord
    (hBij.mapsTo (self_mem_hInftyPrincipalSubalgebra _))

end NonBlaschkeRemark

/-! ### 6. Finite-Blaschke automorphism classifications (Section 6) -/

section FiniteBlaschkeClassifications

private lemma exists_nonUnitalAlgEquiv_hInftyPrincipal_iff_bijOn
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ → hInftyPrincipalSubalgebra ψ) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ φ : TauCeti.unitDiscAut,
      BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) ∧
        ∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_eq_iff,
    ← bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff]

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ fixes an interior point
$a \in \mathbb{D}$ if and only if $\varphi = \tau_a \circ (u z) \circ \tau_a$ for a unique
rotation $u \in \mathbb{T}$. -/
theorem discAutMap_coe_eq_self_iff_existsUnique_circle (a : Complex.UnitDisc)
    (φ : TauCeti.unitDiscAut) :
    discAutMap φ (a : ℂ) = (a : ℂ) ↔
      ∃! u : Circle, φ = specialDiscAut a * discRotation u * specialDiscAut a := by
  have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr a.norm_lt_one
  have hconj0 : discAutMap (specialDiscAut a * φ * specialDiscAut a) 0 =
      discAutMap (specialDiscAut a) (discAutMap φ (a : ℂ)) := by
    rw [mul_assoc, discAutMap_mul_of_mem_ball _ _ (mem_ball_self zero_lt_one),
      discAutMap_mul_of_mem_ball _ _ (mem_ball_self zero_lt_one), discAutMap_specialDiscAut_zero]
  have hzero_iff : discAutMap (specialDiscAut a * φ * specialDiscAut a) 0 = 0 ↔
      discAutMap φ (a : ℂ) = (a : ℂ) := by
    rw [hconj0, ← discAutMap_specialDiscAut_self a]
    exact ⟨fun h ↦ (bijOn_discAutMap_ball (specialDiscAut a)).injOn
      (mapsTo_discAutMap_ball φ ha_ball) ha_ball h, fun h ↦ congrArg _ h⟩
  have hconj_eq : ∀ u : Circle,
      specialDiscAut a * φ * specialDiscAut a = discRotation u ↔
        φ = specialDiscAut a * discRotation u * specialDiscAut a := fun u ↦
    ⟨fun h ↦ by
      calc φ = (specialDiscAut a * specialDiscAut a) * φ *
              (specialDiscAut a * specialDiscAut a) := by
            rw [specialDiscAut_mul_self, one_mul, mul_one]
        _ = specialDiscAut a * (specialDiscAut a * φ * specialDiscAut a) * specialDiscAut a := by
            group
        _ = specialDiscAut a * discRotation u * specialDiscAut a := by rw [h],
      fun h ↦ by
        calc specialDiscAut a * φ * specialDiscAut a
            = (specialDiscAut a * specialDiscAut a) * discRotation u *
                (specialDiscAut a * specialDiscAut a) := by rw [h]; group
          _ = discRotation u := by rw [specialDiscAut_mul_self, one_mul, mul_one]⟩
  refine ⟨fun hfix ↦ ?_, fun ⟨u, hu, _⟩ ↦ ?_⟩
  · obtain ⟨u, hu⟩ := discAutMap_zero_eq_zero_iff.mp (hzero_iff.mpr hfix)
    refine ⟨u, (hconj_eq u).mp hu, fun v hv ↦ discRotation_injective ?_⟩
    rw [← hu, (hconj_eq v).mpr hv]
  · exact hzero_iff.mp (discAutMap_zero_eq_zero_iff.mpr ⟨u, (hconj_eq u).mpr hu⟩)

/-- Real-angle characterization of interior fixed points in $\mathrm{Aut}(\mathbb{D})$:
$\varphi(a) = a$ if and only if $\varphi = \tau_a \circ (e^{i\theta} z) \circ \tau_a$ for some
$\theta \in \mathbb{R}$. -/
theorem discAutMap_coe_eq_self_iff_exists_real (a : Complex.UnitDisc) (φ : TauCeti.unitDiscAut) :
    discAutMap φ (a : ℂ) = (a : ℂ) ↔
      ∃ θ : ℝ, φ = specialDiscAut a * discRotation (Circle.exp θ) * specialDiscAut a := by
  rw [discAutMap_coe_eq_self_iff_existsUnique_circle]
  refine ⟨fun ⟨u, hu, _⟩ ↦ ⟨arg u, by rw [Circle.exp_arg, hu]⟩, fun ⟨θ, hθ⟩ ↦ ?_⟩
  refine ⟨Circle.exp θ, hθ, fun v hv ↦ discRotation_injective ?_⟩
  have h1 : (specialDiscAut a * specialDiscAut a) * discRotation v *
      (specialDiscAut a * specialDiscAut a) =
      (specialDiscAut a * specialDiscAut a) * discRotation (Circle.exp θ) *
      (specialDiscAut a * specialDiscAut a) := by
    calc (specialDiscAut a * specialDiscAut a) * discRotation v *
          (specialDiscAut a * specialDiscAut a)
        = specialDiscAut a * φ * specialDiscAut a := by rw [hv]; group
      _ = (specialDiscAut a * specialDiscAut a) * discRotation (Circle.exp θ) *
          (specialDiscAut a * specialDiscAut a) := by rw [hθ]; group
  simpa only [specialDiscAut_mul_self, one_mul, mul_one] using h1

/-- **Automorphism criterion for $\tau_a^n H^\infty$ (real-angle form)**: for $a \in \mathbb{D}$,
$n \ge 1$, and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an automorphism of
$\tau_a^n H^\infty$ if and only if $\varphi = \tau_a \circ (e^{i\theta} z) \circ \tau_a$ for some
$\theta \in \mathbb{R}$. -/
theorem bijOn_hInftyCompAut_specialDiscAutHInfty_pow_iff (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ n))
      (hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ n)) ↔
      ∃ θ : ℝ, φ = specialDiscAut a * discRotation (Circle.exp θ) * specialDiscAut a := by
  have hB : IsFiniteBlaschkeElement (specialDiscAutHInfty a ^ n) :=
    (isFiniteBlaschkeElement_specialDiscAutHInfty a).pow n
  rw [bijOn_hInftyCompAut_finiteBlaschke_iff hB φ, ← discAutMap_coe_eq_self_iff_exists_real]
  have haZ : (a : ℂ) ∈ hInftyZeroSet (specialDiscAutHInfty a ^ n) := by
    rw [← hInftyZeroMult_pos_iff hB.ne_zero, hInftyZeroMult_pow,
      hInftyZeroMult_specialDiscAutHInfty, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]; omega
  refine ⟨fun h ↦ ?_, fun hfix w hw ↦ ?_⟩
  · have h1 := h (a : ℂ) haZ
    rw [hInftyZeroMult_pow, hInftyZeroMult_pow, hInftyZeroMult_specialDiscAutHInfty,
      hInftyZeroMult_specialDiscAutHInfty, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one] at h1
    split_ifs at h1 with heq
    · exact heq
    · omega
  · have hw_eq : w = (a : ℂ) := by
      have hpos := (hInftyZeroMult_pos_iff hB.ne_zero).mpr hw
      rw [hInftyZeroMult_pow, hInftyZeroMult_specialDiscAutHInfty] at hpos
      split_ifs at hpos with heq
      · exact heq
      · simp at hpos
    rw [hw_eq, hfix]

/-- **Automorphism criterion for $\tau_a^n H^\infty$ (unique-circle form)**: for
$a \in \mathbb{D}$, $n \ge 1$, and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to
an automorphism of $\tau_a^n H^\infty$ if and only if
$\varphi = \tau_a \circ (u z) \circ \tau_a$ for a unique $u \in \mathbb{T}$. -/
theorem bijOn_hInftyCompAut_specialDiscAutHInfty_pow_iff_existsUnique_circle
    (a : Complex.UnitDisc) {n : ℕ} (hn : 1 ≤ n) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ n))
      (hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ n)) ↔
      ∃! u : Circle, φ = specialDiscAut a * discRotation u * specialDiscAut a :=
  (bijOn_hInftyCompAut_specialDiscAutHInfty_pow_iff a hn φ).trans <|
    (discAutMap_coe_eq_self_iff_exists_real a φ).symm.trans
      (discAutMap_coe_eq_self_iff_existsUnique_circle a φ)

/-- Every algebra automorphism $T$ of $\tau_a^n H^\infty$ ($n \ge 1$) is induced by
$\tau_a \circ (u z) \circ \tau_a$ for a unique $u \in \mathbb{T}$. -/
theorem existsUnique_circle_of_specialDiscAutHInfty_pow_aut (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ n) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ n)) :
    ∃! u : Circle, ∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompAut (specialDiscAut a * discRotation u * specialDiscAut a) f.1 := by
  have hB := (isFiniteBlaschkeElement_specialDiscAutHInfty a).pow n
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  obtain ⟨_, _, huniq_φ⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hB.ne_zero T
  obtain ⟨u, rfl, huniq_u⟩ :=
    (bijOn_hInftyCompAut_specialDiscAutHInfty_pow_iff_existsUnique_circle a hn φ).mp
      (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit)
  exact ⟨u, hT, fun v hv ↦ huniq_u v ((huniq_φ _ hT).trans (huniq_φ _ hv).symm)⟩

/-- **Full automorphism classification of $\tau_a^n H^\infty$**: for $a \in \mathbb{D}$ and
$n \ge 1$, a self-map $T$ of $\tau_a^n H^\infty$ is an algebra automorphism if and only if $T$ is
precomposition with $\tau_a \circ (e^{i\theta} z) \circ \tau_a$ for some $\theta \in \mathbb{R}$. -/
theorem exists_nonUnitalAlgEquiv_specialDiscAutHInfty_pow_iff (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ n) →
      hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ n)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ ∃ θ : ℝ, ∀ f,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (specialDiscAut a * discRotation (Circle.exp θ) * specialDiscAut a) f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipal_iff_bijOn,
    bijOn_hInftyCompAut_specialDiscAutHInfty_pow_iff a hn]
  exact ⟨fun ⟨_, ⟨θ, rfl⟩, hT⟩ ↦ ⟨θ, hT⟩, fun ⟨θ, hT⟩ ↦ ⟨_, ⟨θ, rfl⟩, hT⟩⟩

/-- Any disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ fixing two distinct interior
points $a \ne b \in \mathbb{D}$ is the identity. -/
theorem eq_one_of_discAutMap_fixed_two {a b : Complex.UnitDisc} (hab : a ≠ b)
    {φ : TauCeti.unitDiscAut} (ha : discAutMap φ (a : ℂ) = (a : ℂ))
    (hb : discAutMap φ (b : ℂ) = (b : ℂ)) : φ = 1 :=
  Subtype.ext <| TauCeti.eq_one_of_mem_unitDiscAut_of_isFixedPt φ.2 hab
    (Complex.UnitDisc.coe_injective ((discAutMap_coe_unitDisc φ a).symm.trans ha))
    (Complex.UnitDisc.coe_injective ((discAutMap_coe_unitDisc φ b).symm.trans hb))

/-- A disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ swaps two distinct interior points
$a \ne b \in \mathbb{D}$ if and only if $\varphi = \tau_a \circ \tau_c \circ \tau_a$ where
$c = \tau_a(b)$. -/
theorem discAutMap_swap_two_iff {a b : Complex.UnitDisc} (hab : a ≠ b)
    (φ : TauCeti.unitDiscAut) :
    (discAutMap φ (a : ℂ) = (b : ℂ) ∧ discAutMap φ (b : ℂ) = (a : ℂ)) ↔
      φ = specialDiscAut a *
        specialDiscAut ((specialDiscAut a : Equiv.Perm Complex.UnitDisc) b) *
        specialDiscAut a := by
  let c : Complex.UnitDisc := (specialDiscAut a : Equiv.Perm Complex.UnitDisc) b
  let ψ : TauCeti.unitDiscAut := specialDiscAut a * specialDiscAut c * specialDiscAut a
  have ha_ball : (a : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr a.norm_lt_one
  have hb_ball : (b : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr b.norm_lt_one
  have hψ_sq : ψ * ψ = 1 := by
    dsimp only [ψ]
    calc (specialDiscAut a * specialDiscAut c * specialDiscAut a) *
          (specialDiscAut a * specialDiscAut c * specialDiscAut a)
        = specialDiscAut a * specialDiscAut c * (specialDiscAut a * specialDiscAut a) *
            specialDiscAut c * specialDiscAut a := by group
      _ = specialDiscAut a * (specialDiscAut c * specialDiscAut c) * specialDiscAut a := by
            rw [specialDiscAut_mul_self, mul_one, mul_assoc (specialDiscAut a)]
      _ = 1 := by rw [specialDiscAut_mul_self, mul_one, specialDiscAut_mul_self]
  have hψ_a : discAutMap ψ (a : ℂ) = (b : ℂ) := by
    dsimp only [ψ, c]
    rw [mul_assoc, discAutMap_mul_of_mem_ball _ _ ha_ball,
      discAutMap_mul_of_mem_ball _ _ ha_ball, discAutMap_specialDiscAut_self,
      discAutMap_specialDiscAut_zero, ← discAutMap_coe_unitDisc,
      ← discAutMap_mul_of_mem_ball _ _ hb_ball, specialDiscAut_mul_self, discAutMap_one]
  have hψ_b : discAutMap ψ (b : ℂ) = (a : ℂ) := by
    rw [← hψ_a, ← discAutMap_mul_of_mem_ball ψ ψ ha_ball, hψ_sq, discAutMap_one]
  refine ⟨fun ⟨hφ_a, hφ_b⟩ ↦ ?_, fun h ↦ by rw [h]; exact ⟨hψ_a, hψ_b⟩⟩
  have h1 : ψ * φ = 1 := eq_one_of_discAutMap_fixed_two hab
    (by rw [discAutMap_mul_of_mem_ball ψ φ ha_ball, hφ_a, hψ_b])
    (by rw [discAutMap_mul_of_mem_ball ψ φ hb_ball, hφ_b, hψ_a])
  calc φ = (ψ * ψ) * φ := by rw [hψ_sq, one_mul]
    _ = ψ * (ψ * φ) := mul_assoc ψ ψ φ
    _ = ψ := by rw [h1, mul_one]

/-- **Automorphism criterion for $(\tau_a \tau_b)^m H^\infty$**: for distinct points
$a \ne b \in \mathbb{D}$, $m \ge 1$, and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$
restricts to an automorphism of $(\tau_a \tau_b)^m H^\infty$ if and only if $\varphi = 1$ or
$\varphi = \tau_a \circ \tau_c \circ \tau_a$ with $c = \tau_a(b)$. -/
theorem bijOn_hInftyCompAut_mul_specialDiscAutHInfty_pow_iff {a b : Complex.UnitDisc}
    (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
      (hInftyPrincipalSubalgebra ((specialDiscAutHInfty a * specialDiscAutHInfty b) ^ m))
      (hInftyPrincipalSubalgebra ((specialDiscAutHInfty a * specialDiscAutHInfty b) ^ m)) ↔
      φ = 1 ∨
        φ = specialDiscAut a *
          specialDiscAut ((specialDiscAut a : Equiv.Perm Complex.UnitDisc) b) *
          specialDiscAut a := by
  let B := (specialDiscAutHInfty a * specialDiscAutHInfty b) ^ m
  have hB : IsFiniteBlaschkeElement B :=
    ((isFiniteBlaschkeElement_specialDiscAutHInfty a).mul
      (isFiniteBlaschkeElement_specialDiscAutHInfty b)).pow m
  have hab_c : (a : ℂ) ≠ (b : ℂ) := fun h ↦ hab (Complex.UnitDisc.coe_injective h)
  have hmult_B : ∀ w : ℂ, hInftyZeroMult B w =
      m * ((if w = (a : ℂ) then 1 else 0) + (if w = (b : ℂ) then 1 else 0)) := fun w ↦ by
    dsimp only [B]
    rw [hInftyZeroMult_pow, hInftyZeroMult_mul (specialDiscAutHInfty_ne_zero a)
      (specialDiscAutHInfty_ne_zero b), hInftyZeroMult_specialDiscAutHInfty,
      hInftyZeroMult_specialDiscAutHInfty]
  have hZ : hInftyZeroSet B = {(a : ℂ), (b : ℂ)} := by
    ext w
    rw [← hInftyZeroMult_pos_iff hB.ne_zero, hmult_B, mem_insert_iff, mem_singleton_iff]
    by_cases hwa : w = (a : ℂ); · rw [hwa]; simp [hab_c]; omega
    by_cases hwb : w = (b : ℂ); · rw [hwb]; simp [hab_c.symm]; omega
    simp [hwa, hwb]
  have heq_m_iff : ∀ u : ℂ, hInftyZeroMult B u = m ↔ u = (a : ℂ) ∨ u = (b : ℂ) := fun u ↦ by
    rw [hmult_B]
    by_cases hua : u = (a : ℂ); · rw [hua]; simp [hab_c]
    by_cases hub : u = (b : ℂ); · rw [hub]; simp [hab_c.symm]
    simp only [hua, hub, ↓reduceIte, add_zero, mul_zero, or_self, iff_false]; omega
  rw [show ((specialDiscAutHInfty a * specialDiscAutHInfty b) ^ m) = B from rfl,
    bijOn_hInftyCompAut_finiteBlaschke_iff hB φ, hZ, forall_mem_insert, forall_mem_singleton,
    (heq_m_iff (a : ℂ)).mpr (Or.inl rfl), (heq_m_iff (b : ℂ)).mpr (Or.inr rfl),
    heq_m_iff, heq_m_iff]
  have hne_img : discAutMap φ (a : ℂ) ≠ discAutMap φ (b : ℂ) := fun heq ↦
    hab_c ((bijOn_discAutMap_ball φ).injOn (mem_ball_zero_iff.mpr a.norm_lt_one)
      (mem_ball_zero_iff.mpr b.norm_lt_one) heq)
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne_img
    · exact Or.inl (eq_one_of_discAutMap_fixed_two hab h1 h2)
    · exact Or.inr ((discAutMap_swap_two_iff hab φ).mp ⟨h1, h2⟩)
    · exact absurd (h1.trans h2.symm) hne_img
  · rcases h with rfl | hswap
    · simp
    · obtain ⟨h1, h2⟩ := (discAutMap_swap_two_iff hab φ).mpr hswap
      exact ⟨Or.inr h1, Or.inl h2⟩

/-- Every algebra automorphism $T$ of $(\tau_a \tau_b)^m H^\infty$ ($a \ne b$, $m \ge 1$) is either
the identity or precomposition with $\tau_a \circ \tau_{\tau_a(b)} \circ \tau_a$. -/
theorem exists_discAut_of_mul_specialDiscAutHInfty_pow_aut {a b : Complex.UnitDisc}
    (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (T : hInftyPrincipalSubalgebra ((specialDiscAutHInfty a * specialDiscAutHInfty b) ^ m) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra ((specialDiscAutHInfty a * specialDiscAutHInfty b) ^ m)) :
    T = NonUnitalAlgEquiv.refl ℂ _ ∨
      ∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut (specialDiscAut a *
          specialDiscAut ((specialDiscAut a : Equiv.Perm Complex.UnitDisc) b) *
          specialDiscAut a) f.1 := by
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  obtain rfl | rfl := (bijOn_hInftyCompAut_mul_specialDiscAutHInfty_pow_iff hab hm φ).mp
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit)
  · left; exact NonUnitalAlgEquiv.ext fun f ↦ Subtype.ext (by simpa using hT f)
  · exact Or.inr hT

/-- **Full automorphism classification of $(\tau_a \tau_b)^m H^\infty$**: for distinct points
$a \ne b \in \mathbb{D}$ and $m \ge 1$, a self-map $T$ of $(\tau_a \tau_b)^m H^\infty$ is an
algebra automorphism if and only if $T$ is either the identity map or precomposition with
$\tau_a \circ \tau_{\tau_a(b)} \circ \tau_a$. -/
theorem exists_nonUnitalAlgEquiv_mul_specialDiscAutHInfty_pow_iff {a b : Complex.UnitDisc}
    (hab : a ≠ b) {m : ℕ} (hm : 1 ≤ m)
    (T : hInftyPrincipalSubalgebra ((specialDiscAutHInfty a * specialDiscAutHInfty b) ^ m) →
      hInftyPrincipalSubalgebra ((specialDiscAutHInfty a * specialDiscAutHInfty b) ^ m)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔
      T = id ∨
        ∀ f, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
          hInftyCompAut (specialDiscAut a *
            specialDiscAut ((specialDiscAut a : Equiv.Perm Complex.UnitDisc) b) *
            specialDiscAut a) f.1 := by
  simp_rw [exists_nonUnitalAlgEquiv_hInftyPrincipal_iff_bijOn,
    bijOn_hInftyCompAut_mul_specialDiscAutHInfty_pow_iff hab hm]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, rfl | rfl, hT⟩
    · left; funext f; apply Subtype.ext; simpa using hT f
    · exact Or.inr hT
  · rintro (rfl | hT)
    · exact ⟨1, Or.inl rfl, fun f ↦ by simp⟩
    · exact ⟨_, Or.inr rfl, hT⟩

/-- **Automorphism criterion for $\tau_a^m \tau_b^n H^\infty$ with distinct multiplicities**: for
distinct points $a \ne b \in \mathbb{D}$, $m, n \ge 1$ with $m \ne n$, and
$\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an automorphism of
$\tau_a^m \tau_b^n H^\infty$ if and only if $\varphi = 1$. -/
theorem bijOn_hInftyCompAut_specialDiscAutHInfty_pow_mul_pow_iff {a b : Complex.UnitDisc}
    (hab : a ≠ b) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
      (hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ m * specialDiscAutHInfty b ^ n))
      (hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ m * specialDiscAutHInfty b ^ n)) ↔
      φ = 1 := by
  let B := specialDiscAutHInfty a ^ m * specialDiscAutHInfty b ^ n
  have hB : IsFiniteBlaschkeElement B :=
    ((isFiniteBlaschkeElement_specialDiscAutHInfty a).pow m).mul
      ((isFiniteBlaschkeElement_specialDiscAutHInfty b).pow n)
  have hab_c : (a : ℂ) ≠ (b : ℂ) := fun h ↦ hab (Complex.UnitDisc.coe_injective h)
  have hmult_B : ∀ w : ℂ, hInftyZeroMult B w =
      (if w = (a : ℂ) then m else 0) + (if w = (b : ℂ) then n else 0) := fun w ↦ by
    dsimp only [B]
    rw [hInftyZeroMult_mul (pow_ne_zero m (specialDiscAutHInfty_ne_zero a))
      (pow_ne_zero n (specialDiscAutHInfty_ne_zero b)),
      hInftyZeroMult_pow, hInftyZeroMult_pow, hInftyZeroMult_specialDiscAutHInfty,
      hInftyZeroMult_specialDiscAutHInfty]
    split_ifs <;> simp
  have hZ : hInftyZeroSet B = {(a : ℂ), (b : ℂ)} := by
    ext w
    rw [← hInftyZeroMult_pos_iff hB.ne_zero, hmult_B, mem_insert_iff, mem_singleton_iff]
    by_cases hwa : w = (a : ℂ); · rw [hwa]; simp [hab_c]; omega
    by_cases hwb : w = (b : ℂ); · rw [hwb]; simp [hab_c.symm]; omega
    simp [hwa, hwb]
  rw [show (specialDiscAutHInfty a ^ m * specialDiscAutHInfty b ^ n) = B from rfl,
    bijOn_hInftyCompAut_finiteBlaschke_iff hB φ, hZ, forall_mem_insert, forall_mem_singleton]
  refine ⟨fun ⟨h1, h2⟩ ↦ eq_one_of_discAutMap_fixed_two hab ?_ ?_,
    fun h ↦ by subst h; simp⟩
  · rw [hmult_B, hmult_B] at h1
    by_cases hua : discAutMap φ (a : ℂ) = (a : ℂ)
    · exact hua
    · by_cases hub : discAutMap φ (a : ℂ) = (b : ℂ)
      · rw [hub] at h1
        simp only [hab_c, hab_c.symm, ↓reduceIte, add_zero, zero_add] at h1
        exact absurd h1.symm hmn
      · simp only [hua, hub, hab_c, ↓reduceIte, add_zero] at h1; omega
  · rw [hmult_B, hmult_B] at h2
    by_cases hub : discAutMap φ (b : ℂ) = (b : ℂ)
    · exact hub
    · by_cases hua : discAutMap φ (b : ℂ) = (a : ℂ)
      · rw [hua] at h2
        simp only [hab_c, hab_c.symm, ↓reduceIte, add_zero, zero_add] at h2
        exact absurd h2 hmn
      · simp only [hua, hub, hab_c.symm, ↓reduceIte, zero_add] at h2; omega

/-- Every algebra automorphism of $\tau_a^m \tau_b^n H^\infty$ ($a \ne b$, $m, n \ge 1$, $m \ne n$)
is the identity automorphism. -/
theorem eq_refl_of_specialDiscAutHInfty_pow_mul_pow_aut {a b : Complex.UnitDisc}
    (hab : a ≠ b) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (T : hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ m * specialDiscAutHInfty b ^ n) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ m * specialDiscAutHInfty b ^ n)) :
    T = NonUnitalAlgEquiv.refl ℂ _ := by
  obtain ⟨φ, hunit, hT⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut _ T
  obtain rfl := (bijOn_hInftyCompAut_specialDiscAutHInfty_pow_mul_pow_iff hab hm hn hmn φ).mp
    (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit _ φ hunit)
  exact NonUnitalAlgEquiv.ext fun f ↦ Subtype.ext (by simpa using hT f)

/-- **Full automorphism classification of $\tau_a^m \tau_b^n H^\infty$** ($a \ne b$, $m, n \ge 1$,
$m \ne n$): a self-map $T$ is an algebra automorphism if and only if $T$ is the identity map. -/
theorem exists_nonUnitalAlgEquiv_specialDiscAutHInfty_pow_mul_pow_iff {a b : Complex.UnitDisc}
    (hab : a ≠ b) {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : m ≠ n)
    (T : hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ m * specialDiscAutHInfty b ^ n) →
      hInftyPrincipalSubalgebra (specialDiscAutHInfty a ^ m * specialDiscAutHInfty b ^ n)) :
    (∃ e : _ ≃ₙₐ[ℂ] _, ⇑e = T) ↔ T = id := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun h ↦ ⟨NonUnitalAlgEquiv.refl ℂ _, h.symm⟩⟩
  rw [← he, eq_refl_of_specialDiscAutHInfty_pow_mul_pow_aut hab hm hn hmn e]; rfl

end FiniteBlaschkeClassifications

end Papers.arxiv_2412_03245
