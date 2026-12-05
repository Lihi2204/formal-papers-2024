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

public import Papers.arxiv_2412_03245.BlaschkeSubalgebras
public import Papers.arxiv_2412_03245.BoundaryPolynomials
public import Papers.arxiv_2412_03245.InnerSubalgebras

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

open scoped NonUnitalAlgEquiv

/-!
# Factored Principal Subalgebras, Rigidity Corollaries, and the Concluding Conjecture

This module completes Section 5 and resolves the Concluding Remarks
Conjecture at the end of Section 6 of Behera, Maurya, and Muthukumar
(`arXiv:2412.03245v2`):

1. **Blaschke–outer factorization criterion**: for $\psi = B g \in H^\infty(\mathbb{D})$ with $B$ a
   Blaschke product and $g \in H^\infty(\mathbb{D})$ nonvanishing on $\mathbb{D}$, $C_\varphi$
   ($\varphi \in \mathrm{Aut}(\mathbb{D})$) restricts to an automorphism of $\psi H^\infty$ if and
   only if $C_\varphi$ restricts to automorphisms of both $B H^\infty$ and $g H^\infty$.
2. **Mixed interior-Blaschke and boundary-polynomial criterion**: when $B$ is a Blaschke product
   and $g(z) = \prod_{j=1}^k (z - w_j)^{n_j}$ ($|w_j| = 1$, $n_j \ge 1$), $C_\varphi$ restricts to
   an automorphism of $(B g) H^\infty$ if and only if $\mathrm{mult}_B(\varphi(z)) =
   \mathrm{mult}_B(z)$ for all $z \in \mathbb{D}$ (or on $Z(B)$ when $B$ is a finite Blaschke
   product) and $\mathrm{mult}_g(\varphi(w_j)) = \mathrm{mult}_g(w_j)$ for all $j$.
3. **Identity-rigidity corollaries**:
   - When $B$ is a nonconstant finite Blaschke product ($Z(B) \ne \emptyset$) and one boundary root
     of $g$ has multiplicity distinct from all other boundary roots of $g$, the identity is the
     unique algebra automorphism of $(B g) H^\infty$; a concrete counterexample with $B = 1$ and
     $g(z) = (z - 1)(z + 1)^2$ demonstrates that nonconstancy of $B$ is essential.
   - When $\psi \in H^\infty(\mathbb{D})$ has two interior zeros $a, b \in Z(\psi)$ with
     $\mathrm{mult}_\psi(a) \ne \mathrm{mult}_\psi(b)$ and no other interior zero shares either
     multiplicity, the identity is the unique algebra automorphism of $\psi H^\infty$.
4. **Resolution of the Concluding Remarks Conjecture**: on the norm-closed unital subalgebra
   $\mathcal{A}_{\mathrm{even}} = \{f(z^2) : f \in H^\infty(\mathbb{D})\} \subseteq
   H^\infty(\mathbb{D})$, conjugating $C_{\tau_{1/2}}$ across the isometric embedding
   $f \mapsto f \circ z^2$ yields an isometric $\mathbb{C}$-algebra automorphism of
   $\mathcal{A}_{\mathrm{even}}$ that is not induced by any analytic self-map of $\mathbb{D}$,
   resolving the Concluding Remarks Conjecture negatively.

## Main declarations

* `bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff`,
  `bijOn_hInftyCompAut_of_eq_blaschke_mul_nonvanishing_iff`.
* `bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff`,
  `bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff_bijOn_zeroSet`,
  `bijOn_hInftyCompAut_finiteBlaschke_mul_boundaryRootHInfty_iff`,
  `exists_blaschke_mul_boundaryRoot_not_bijOn_of_mult_eq_on_zeroSet`.
* `eq_refl_of_nonconstant_finiteBlaschke_mul_boundaryRoot_aut`,
  `eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut`,
  `exists_finiteBlaschke_one_mul_boundaryRoot_aut_ne_refl`,
  `eq_refl_of_two_unique_zeroMult_aut`.
* `hInftySqCompHom`, `evenHInftySubalgebra`, `isClosed_evenHInftySubalgebra`,
  `evenHInftySwapAut`, `not_exists_hInftyCompHom_eq_evenHInftySwapAut`,
  `not_forall_subalgebra_aut_eq_hInftyCompAut`,
  `not_forall_nonUnitalSubalgebra_aut_eq_hInftyCompAut`.

## Source correspondence

* `KRM_JMAA_Final.tex` (`arXiv:2412.03245v2`):
  - Proposition 5.1 (`\label{psiBg}`, lines 687–711):
    `bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff`,
    `bijOn_hInftyCompAut_of_eq_blaschke_mul_nonvanishing_iff`.
  - Corollary 5.4 (`\label{zeroinDclos}`, lines 804–809):
    `bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff`,
    `bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff_bijOn_zeroSet`,
    `bijOn_hInftyCompAut_finiteBlaschke_mul_boundaryRootHInfty_iff`,
    `exists_blaschke_mul_boundaryRoot_not_bijOn_of_mult_eq_on_zeroSet`.
  - Unlabelled Corollary after Corollary 5.4 (lines 812–820):
    `bijOn_hInftyCompAut_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_iff`,
    `eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut`,
    `eq_refl_of_nonconstant_finiteBlaschke_mul_boundaryRoot_aut`,
    `eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_inj_boundaryRoot_aut`,
    `exists_finiteBlaschke_one_mul_boundaryRoot_aut_ne_refl`,
    `exists_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_witness`.
  - Second unlabelled Corollary in Section 5 (lines 823–833):
    `bijOn_hInftyCompAut_iff_eq_one_of_two_unique_zeroMult`,
    `eq_refl_of_two_unique_zeroMult_aut`,
    `exists_two_unique_zeroMult_witness`.
  - Concluding Remarks Conjecture (lines 1105–1106):
    `hInftySqCompHom`, `evenHInftySubalgebra`, `isClosed_evenHInftySubalgebra`,
    `evenHInftySwapAut`, `not_exists_hInftyCompHom_eq_evenHInftySwapAut`,
    `not_exists_discAut_eq_evenHInftySwapAut`,
    `not_forall_subalgebra_aut_eq_hInftyCompAut`,
    `not_forall_nonUnitalSubalgebra_aut_eq_hInftyCompAut`.

## Formalization Notes

* **Infinite-Blaschke zero-set surjectivity in Corollary 5.4 (`\label{zeroinDclos}`,
  lines 804–809)**:
  Because Corollary 5.4 invokes Corollary 3.4, quantifying
  $\mathrm{mult}_B(\varphi(w)) = \mathrm{mult}_B(w)$ solely over $w \in Z(B)$ fails for infinite
  Blaschke products when $\varphi(Z(B)) \subsetneq Z(B)$: taking $B =
  \mathrm{hyperbolicOrbitBlaschke}$, $g(z) = z - 1$, and $\varphi = \mathrm{hyperbolicShiftDiscAut}$
  (which fixes $1 \in \mathbb{T}$) refutes the literal converse
  (`exists_blaschke_mul_boundaryRoot_not_bijOn_of_mult_eq_on_zeroSet`). Quantifying over
  $z \in \mathbb{D}$ (`bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff`), adding
  $\varphi(Z(B)) = Z(B)$
  (`bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff_bijOn_zeroSet`), or restricting to
  finite Blaschke products (`bijOn_hInftyCompAut_finiteBlaschke_mul_boundaryRootHInfty_iff`)
  restores exact equivalence.
* **Nonconstancy of the finite Blaschke factor in the first unlabelled Corollary of Section 5
  (lines 812–820)**:
  Under the Section 3 Blaschke-product definition allowing $m = 0$ and an empty zero sequence
  (lines 403–407), unimodular constants such as $B = 1$ are finite Blaschke products, whereas step
  819 of the proof invokes elliptic rigidity, which explicitly requires a
  nonconstant inner factor. Taking $B = 1$, $g(z) = (z - 1)(z + 1)^2$ (two boundary zeros of
  distinct multiplicities $1 \ne 2$), and $\varphi = -\tau_{1/2} \ne \mathrm{id}$ yields a
  non-identity algebra automorphism of $(B g) H^\infty$
  (`exists_finiteBlaschke_one_mul_boundaryRoot_aut_ne_refl`). Requiring $Z(B) \ne \emptyset$
  (equivalently, $B$ nonconstant) restores identity rigidity
  (`eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut`,
  `eq_refl_of_nonconstant_finiteBlaschke_mul_boundaryRoot_aut`).
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

/-! ### 1. Blaschke–nonvanishing factorization criterion (Proposition 5.1) -/

section BlaschkeMulNonvanishing

private lemma ne_zero_of_forall_ball_ne_zero {g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hg : ∀ z : ball (0 : ℂ) 1, g.1 z ≠ 0) : g ≠ 0 :=
  fun h0 ↦ hg ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h0]; rfl)

/-- **Blaschke–nonvanishing factorization criterion**: if $B \in H^\infty(\mathbb{D})$ is a Blaschke
element and $g \in H^\infty(\mathbb{D})$ is nonvanishing on $B(0, 1)$, then for any disc
automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$, the composition operator $C_\varphi$ restricts
to an automorphism of $(B g) H^\infty$ if and only if $C_\varphi$ restricts to automorphisms of
both $B H^\infty$ and $g H^\infty$. -/
theorem bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff
    {B g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B)
    (hg : ∀ z : ball (0 : ℂ) 1, g.1 z ≠ 0) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra (B * g))
        (hInftyPrincipalSubalgebra (B * g)) ↔
      BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra B) (hInftyPrincipalSubalgebra B) ∧
        BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra g) (hInftyPrincipalSubalgebra g) := by
  refine ⟨fun hBij ↦ ?_, fun ⟨hBijB, hBijg⟩ ↦ ?_⟩
  · have hBijB : BijOn (hInftyCompAut φ)
        (hInftyPrincipalSubalgebra B) (hInftyPrincipalSubalgebra B) := by
      rw [bijOn_hInftyCompAut_isBlaschkeElement_iff hB φ]
      intro w hw
      have hmw := hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal hBij hw
      rwa [hInftyZeroMult_mul_of_forall_ne_zero B hg,
        hInftyZeroMult_mul_of_forall_ne_zero B hg] at hmw
    refine ⟨hBijB, ?_⟩
    obtain ⟨g₃, hg₃_unit, hBg_eq⟩ := (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff
      (B * g) φ).mp hBij
    obtain ⟨α, hB_eq⟩ := (bijOn_hInftyCompAut_of_isInnerElement_iff hB.isInnerElement φ).mp hBijB
    have hB_alg : hInftyCompAut φ B = B * algebraMap ℂ _ (α : ℂ) := by
      rw [hB_eq, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
    have hmul_eq : B * (algebraMap ℂ _ (α : ℂ) * hInftyCompAut φ g) = B * (g * g₃) := by
      calc B * (algebraMap ℂ _ (α : ℂ) * hInftyCompAut φ g)
          = (B * algebraMap ℂ _ (α : ℂ)) * hInftyCompAut φ g := (mul_assoc _ _ _).symm
        _ = hInftyCompAut φ (B * g) := by rw [← hB_alg, ← map_mul]
        _ = B * (g * g₃) := by rw [hBg_eq, mul_assoc]
    have hcancel := mul_left_cancel₀ hB.ne_zero hmul_eq
    have hα_inv_unit :
        IsUnit (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) ((α⁻¹ : Circle) : ℂ)) :=
      (isUnit_iff_ne_zero.mpr (α⁻¹).coe_ne_zero).map (algebraMap ℂ _)
    have hg_eq : hInftyCompAut φ g =
        g * (algebraMap ℂ _ ((α⁻¹ : Circle) : ℂ) * g₃) := by
      calc hInftyCompAut φ g
          = algebraMap ℂ _ ((α⁻¹ * α : Circle) : ℂ) * hInftyCompAut φ g := by
              rw [inv_mul_cancel, Circle.coe_one, map_one, one_mul]
        _ = algebraMap ℂ _ ((α⁻¹ : Circle) : ℂ) *
              (algebraMap ℂ _ (α : ℂ) * hInftyCompAut φ g) := by
              rw [Circle.coe_mul, map_mul, mul_assoc]
        _ = algebraMap ℂ _ ((α⁻¹ : Circle) : ℂ) * (g * g₃) := by rw [hcancel]
        _ = g * (algebraMap ℂ _ ((α⁻¹ : Circle) : ℂ) * g₃) := by ring
    exact bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit g φ
      ⟨_, hα_inv_unit.mul hg₃_unit, hg_eq⟩
  · obtain ⟨g₁, hg₁_unit, hB_eq⟩ :=
      (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff B φ).mp hBijB
    obtain ⟨g₂, hg₂_unit, hg_eq⟩ :=
      (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff g φ).mp hBijg
    refine bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit (B * g) φ
      ⟨g₁ * g₂, hg₁_unit.mul hg₂_unit, ?_⟩
    rw [map_mul, hB_eq, hg_eq]
    ring

/-- Explicit $\psi = B g$ form of `bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff`: for
$\psi = B g \in H^\infty(\mathbb{D})$ with $B$ a Blaschke element and $g$ nonvanishing on
$B(0, 1)$, $C_\varphi$ ($\varphi \in \mathrm{Aut}(\mathbb{D})$) restricts to an automorphism of
$\psi H^\infty$ if and only if it restricts to automorphisms of both $B H^\infty$ and
$g H^\infty$. -/
theorem bijOn_hInftyCompAut_of_eq_blaschke_mul_nonvanishing_iff
    {ψ B g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : ψ = B * g) (hB : IsBlaschkeElement B)
    (hg : ∀ z : ball (0 : ℂ) 1, g.1 z ≠ 0) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) ↔
      BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra B) (hInftyPrincipalSubalgebra B) ∧
        BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra g) (hInftyPrincipalSubalgebra g) := by
  subst hψ
  exact bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff hB hg φ

end BlaschkeMulNonvanishing

/-! ### 2. Mixed Blaschke and boundary-root polynomial criterion (Corollary 5.4) -/

section BlaschkeMulBoundaryRoot

/-- A polynomial $\prod_{j=1}^k (z - w_j)^{n_j}$ whose roots $w_j$ all lie on the unit circle
$\partial\mathbb{D}$ never vanishes inside the open unit disc $B(0, 1)$. -/
theorem boundaryRootHInfty_apply_ne_zero {k : ℕ} {w : Fin k → ℂ}
    (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1) (n : Fin k → ℕ) (z : ball (0 : ℂ) 1) :
    (boundaryRootHInfty w n).1 z ≠ 0 := by
  rw [coe_boundaryRootHInfty_apply, Finset.prod_ne_zero_iff]
  intro j _
  refine pow_ne_zero (n j) (sub_ne_zero.mpr fun hzw ↦ ?_)
  have hz_lt : ‖z.1‖ < 1 := mem_ball_zero_iff.mp z.2
  rw [hzw, mem_sphere_zero_iff_norm.mp (hw j)] at hz_lt
  exact lt_irrefl 1 hz_lt

/-- **Mixed Blaschke and boundary-polynomial criterion (all interior points)**: for a Blaschke
element $B \in H^\infty(\mathbb{D})$, boundary roots $w_j \in \partial\mathbb{D}$ with exponents
$n_j \ge 1$, and $\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an automorphism of
$(B g) H^\infty$ ($g = \prod_{j=1}^k (z - w_j)^{n_j}$) if and only if
$\mathrm{mult}_B(\varphi(z)) = \mathrm{mult}_B(z)$ for all $z \in B(0, 1)$ and
$\mathrm{mult}_g(\varphi(w_j)) = \mathrm{mult}_g(w_j)$ for all $j$. -/
theorem bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B)
    {k : ℕ} {w : Fin k → ℂ} (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
        (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n))
        (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) ↔
      (∀ z ∈ ball (0 : ℂ) 1, hInftyZeroMult B (discAutMap φ z) = hInftyZeroMult B z) ∧
        (∀ j : Fin k, (boundaryRootPoly w n).rootMultiplicity (discAutMap φ (w j)) =
          (boundaryRootPoly w n).rootMultiplicity (w j)) := by
  rw [bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff hB
      (boundaryRootHInfty_apply_ne_zero hw n) φ,
    bijOn_hInftyCompAut_isBlaschkeElement_iff hB φ,
    bijOn_hInftyCompAut_boundaryRootHInfty_iff hw hn φ]

/-- **Mixed Blaschke and boundary-polynomial criterion (zero-set bijection form)**: $C_\varphi$
restricts to an automorphism of $(B g) H^\infty$ if and only if $\varphi$ maps $Z(B)$ bijectively
onto $Z(B)$, preserves interior multiplicities on $Z(B)$, and preserves boundary root multiplicities
of $g$. -/
theorem bijOn_hInftyCompAut_blaschke_mul_boundaryRootHInfty_iff_bijOn_zeroSet
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsBlaschkeElement B)
    {k : ℕ} {w : Fin k → ℂ} (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
        (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n))
        (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) ↔
      BijOn (discAutMap φ) (hInftyZeroSet B) (hInftyZeroSet B) ∧
        (∀ z ∈ hInftyZeroSet B, hInftyZeroMult B (discAutMap φ z) = hInftyZeroMult B z) ∧
        (∀ j : Fin k, (boundaryRootPoly w n).rootMultiplicity (discAutMap φ (w j)) =
          (boundaryRootPoly w n).rootMultiplicity (w j)) := by
  rw [bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff hB
      (boundaryRootHInfty_apply_ne_zero hw n) φ,
    bijOn_hInftyCompAut_isBlaschkeElement_iff_bijOn_zeroSet hB φ,
    bijOn_hInftyCompAut_boundaryRootHInfty_iff hw hn φ, and_assoc]

/-- **Finite-Blaschke and boundary-polynomial criterion**: when $B$ is a finite Blaschke element,
$C_\varphi$ restricts to an automorphism of $(B g) H^\infty$ if and only if
$\mathrm{mult}_B(\varphi(z)) = \mathrm{mult}_B(z)$ for all $z \in Z(B)$ and
$\mathrm{mult}_g(\varphi(w_j)) = \mathrm{mult}_g(w_j)$ for all $j$. -/
theorem bijOn_hInftyCompAut_finiteBlaschke_mul_boundaryRootHInfty_iff
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B)
    {k : ℕ} {w : Fin k → ℂ} (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
        (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n))
        (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) ↔
      (∀ z ∈ hInftyZeroSet B, hInftyZeroMult B (discAutMap φ z) = hInftyZeroMult B z) ∧
        (∀ j : Fin k, (boundaryRootPoly w n).rootMultiplicity (discAutMap φ (w j)) =
          (boundaryRootPoly w n).rootMultiplicity (w j)) := by
  rw [bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff hB.isBlaschkeElement
      (boundaryRootHInfty_apply_ne_zero hw n) φ,
    bijOn_hInftyCompAut_finiteBlaschke_iff hB φ,
    bijOn_hInftyCompAut_boundaryRootHInfty_iff hw hn φ]

/-- **Infinite-Blaschke counterexample for $(B g) H^\infty$**: with
$B = \mathrm{hyperbolicOrbitBlaschke}$, $g(z) = z - 1$ ($k = 1$, $w_1 = 1 \in \partial\mathbb{D}$,
$n_1 = 1$), and $\varphi = \mathrm{hyperbolicShiftDiscAut}$, $\varphi$ preserves interior
multiplicities at every $z \in Z(B)$ and fixes $1 \in \partial\mathbb{D}$, yet $C_\varphi$ does not
restrict to an automorphism of $(B g) H^\infty$. -/
theorem exists_blaschke_mul_boundaryRoot_not_bijOn_of_mult_eq_on_zeroSet :
    ∃ (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : Fin 1 → ℂ) (n : Fin 1 → ℕ)
      (φ : TauCeti.unitDiscAut),
      IsBlaschkeElement B ∧ (∀ j, w j ∈ sphere (0 : ℂ) 1) ∧ (∀ j, 1 ≤ n j) ∧
        (∀ z ∈ hInftyZeroSet B, hInftyZeroMult B (discAutMap φ z) = hInftyZeroMult B z) ∧
        (∀ j : Fin 1, (boundaryRootPoly w n).rootMultiplicity (discAutMap φ (w j)) =
          (boundaryRootPoly w n).rootMultiplicity (w j)) ∧
        ¬ BijOn (hInftyCompAut φ)
            (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n))
            (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) := by
  refine ⟨hyperbolicOrbitBlaschke, fun _ ↦ 1, fun _ ↦ 1, hyperbolicShiftDiscAut,
    isBlaschkeElement_hyperbolicOrbitBlaschke, fun _ ↦ by simp, fun _ ↦ le_rfl,
    hInftyZeroMult_eq_on_zeroSet_hyperbolicOrbitBlaschke, fun _ ↦ ?_, fun hBij ↦ ?_⟩
  · have hfix : discAutMap hyperbolicShiftDiscAut 1 = 1 := by
      rw [discAutMap_hyperbolicShiftDiscAut]; norm_num
    rw [hfix]
  · have hBijB := ((bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff
      isBlaschkeElement_hyperbolicOrbitBlaschke
      (boundaryRootHInfty_apply_ne_zero (fun _ : Fin 1 ↦ by simp) (fun _ ↦ 1))
      hyperbolicShiftDiscAut).mp hBij).1
    exact not_bijOn_hInftyCompAut_hyperbolicOrbitBlaschke hBijB

end BlaschkeMulBoundaryRoot

/-! ### 3. Identity rigidity for nonconstant finite Blaschke × boundary polynomial -/

section FiniteBlaschkeBoundaryRigidity

private lemma eq_one_of_fixedPt_ball_and_sphere {φ : TauCeti.unitDiscAut} {z₀ u : ℂ}
    (hz₀ : z₀ ∈ ball (0 : ℂ) 1) (hu : u ∈ sphere (0 : ℂ) 1)
    (hφz₀ : discAutMap φ z₀ = z₀) (hφu : discAutMap φ u = u) : φ = 1 := by
  let a : Complex.UnitDisc := Complex.UnitDisc.mk z₀ (mem_ball_zero_iff.mp hz₀)
  have ha_coe : (a : ℂ) = z₀ := Complex.UnitDisc.coe_mk z₀ _
  let ψ : TauCeti.unitDiscAut := specialDiscAut a * φ * specialDiscAut a
  have h0_cl : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  have hz₀_cl : z₀ ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz₀
  have hu_cl : u ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hu
  have hψ0 : discAutMap ψ 0 = 0 := by
    dsimp only [ψ]
    rw [mul_assoc, discAutMap_mul_of_mem_closedBall _ _ h0_cl,
      discAutMap_mul_of_mem_closedBall _ _ h0_cl, discAutMap_specialDiscAut_zero, ha_coe, hφz₀,
      ← ha_coe, discAutMap_specialDiscAut_self]
  obtain ⟨c, hc⟩ := discAutMap_zero_eq_zero_iff.mp hψ0
  let v : ℂ := discAutMap (specialDiscAut a) u
  have hv_sph : v ∈ sphere (0 : ℂ) 1 := mapsTo_discAutMap_sphere (specialDiscAut a) hu
  have hv_cl : v ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall hv_sph
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have hv1 := mem_sphere_zero_iff_norm.mp hv_sph
    simp [hv0] at hv1
  have hτv : discAutMap (specialDiscAut a) v = u := by
    dsimp only [v]
    rw [← discAutMap_mul_of_mem_closedBall _ _ hu_cl, specialDiscAut_mul_self, discAutMap_one]
  have hψv : discAutMap ψ v = v := by
    dsimp only [ψ]
    rw [mul_assoc, discAutMap_mul_of_mem_closedBall _ _ hv_cl,
      discAutMap_mul_of_mem_closedBall _ _ hv_cl, hτv, hφu]
  rw [hc, discAutMap_discRotation] at hψv
  have hc1 : c = 1 := Circle.ext <| mul_right_cancel₀ hv_ne (hψv.trans (one_mul v).symm)
  have hψ1 : ψ = 1 := by rw [hc, hc1, discRotation_one]
  calc φ = 1 * φ * 1 := by group
    _ = (specialDiscAut a * specialDiscAut a) * φ * (specialDiscAut a * specialDiscAut a) := by
          rw [specialDiscAut_mul_self]
    _ = specialDiscAut a * ψ * specialDiscAut a := by dsimp only [ψ]; group
    _ = 1 := by rw [hψ1, mul_one, specialDiscAut_mul_self]

/-- **Composition-automorphism rigidity for nonconstant finite Blaschke × boundary polynomial**:
if $B$ is a finite Blaschke element with $Z(B) \ne \emptyset$ and $g(z) = \prod_{j=1}^k
(z - w_j)^{n_j}$ ($|w_j| = 1$, $n_j \ge 1$) has a root $w_{j_0}$ whose multiplicity differs from
that of every other root of $g$, then $C_\varphi$ ($\varphi \in \mathrm{Aut}(\mathbb{D})$) restricts
to an automorphism of $(B g) H^\infty$ if and only if $\varphi = 1$. -/
theorem bijOn_hInftyCompAut_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_iff
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B)
    (hB_nc : (hInftyZeroSet B).Nonempty)
    {k : ℕ} {w : Fin k → ℂ} (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j)
    (huniq_root : ∃ j₀ : Fin k, ∀ j : Fin k, w j ≠ w j₀ →
      (boundaryRootPoly w n).rootMultiplicity (w j) ≠
        (boundaryRootPoly w n).rootMultiplicity (w j₀))
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ)
        (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n))
        (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) ↔
      φ = 1 := by
  refine ⟨fun hBij ↦ ?_, fun h1 ↦ ?_⟩
  · obtain ⟨hBijB, hBijg⟩ := (bijOn_hInftyCompAut_blaschke_mul_nonvanishing_iff
      hB.isBlaschkeElement (boundaryRootHInfty_apply_ne_zero hw n) φ).mp hBij
    have hnc_B : ¬ ∃ c : ℂ, B = algebraMap ℂ _ c :=
      hB.nonempty_hInftyZeroSet_iff_not_exists_algebraMap.mp hB_nc
    obtain ⟨F, hF_cont, hF_eq⟩ := hB.exists_continuousOn_closedBall
    let TB : hInftyPrincipalSubalgebra B ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra B := equivOfBijOn hBijB
    obtain ⟨ψ, ⟨hTB_ψ, hell⟩, hψ_uniq⟩ := existsUnique_elliptic_discAut_of_continuous_inner_aut
      hB.isInnerElement hnc_B ⟨F, hF_cont, fun z ↦ by
        rw [← bcfZeroExtend_of_mem B.1 z.2, hF_eq z.2]⟩ TB
    have hφ_eq_ψ : φ = ψ := hψ_uniq φ ⟨fun _ ↦ rfl, by
      have hsame := hψ_uniq φ
      rcases hell with rfl | hfix
      · left; exact (existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hB.ne_zero TB).unique
          (fun _ ↦ rfl) hTB_ψ
      · have hφψ : φ = ψ :=
          (existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hB.ne_zero TB).unique
            (fun _ ↦ rfl) hTB_ψ
        exact hφψ ▸ Or.inr hfix⟩
    subst hφ_eq_ψ
    rcases hell with rfl | ⟨_, z₀, hz₀_ball, hφz₀⟩
    · rfl
    · obtain ⟨j₀, hj₀⟩ := huniq_root
      have hmult_all := (bijOn_hInftyCompAut_boundaryRootHInfty_iff hw hn φ).mp hBijg
      have hmj₀ := hmult_all j₀
      have hpos_j₀ : 0 < (boundaryRootPoly w n).rootMultiplicity (w j₀) := by
        rw [rootMultiplicity_boundaryRootPoly]
        exact lt_of_lt_of_le (Nat.pos_of_ne_zero (by have := hn j₀; omega))
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩))
      have hpos_img : 0 < (boundaryRootPoly w n).rootMultiplicity (discAutMap φ (w j₀)) := by
        rwa [hmj₀]
      rw [rootMultiplicity_boundaryRootPoly] at hpos_img
      obtain ⟨j, hj_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos_img.ne'
      have hwj_eq : w j = discAutMap φ (w j₀) := (Finset.mem_filter.mp hj_mem).2
      have hfix_wj₀ : discAutMap φ (w j₀) = w j₀ := by
        rw [← hwj_eq]
        by_contra hne
        exact hj₀ j hne (by rw [hwj_eq, hmj₀])
      exact eq_one_of_fixedPt_ball_and_sphere hz₀_ball (hw j₀) hφz₀ hfix_wj₀
  · rw [h1, hInftyCompAut_one]
    exact bijOn_id _

/-- **Identity-automorphism rigidity for $(B g) H^\infty$ ($Z(B) \ne \emptyset$)**: when $B$ is a
finite Blaschke element with $Z(B) \ne \emptyset$ and $g(z) = \prod_{j=1}^k (z - w_j)^{n_j}$
($|w_j| = 1$, $n_j \ge 1$) has a root whose multiplicity differs from that of every other root of
$g$, the identity is the unique algebra automorphism of $(B g) H^\infty$. -/
theorem eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B)
    (hB_nc : (hInftyZeroSet B).Nonempty)
    {k : ℕ} {w : Fin k → ℂ} (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j)
    (huniq_root : ∃ j₀ : Fin k, ∀ j : Fin k, w j ≠ w j₀ →
      (boundaryRootPoly w n).rootMultiplicity (w j) ≠
        (boundaryRootPoly w n).rootMultiplicity (w j₀))
    (T : hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) :
    T = NonUnitalAlgEquiv.refl ℂ _ := by
  have hψ_ne : B * boundaryRootHInfty w n ≠ 0 :=
    mul_ne_zero hB.ne_zero (boundaryRootHInfty_ne_zero w n)
  obtain ⟨φ, hφ_eq, _⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hψ_ne T
  have hBij : BijOn (hInftyCompAut φ)
      (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n))
      (hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) :=
    (exists_nonUnitalAlgEquiv_eq_iff _ _ (hInftyCompAut φ)).mp ⟨T, hφ_eq⟩
  have hφ1 : φ = 1 :=
    (bijOn_hInftyCompAut_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_iff
      hB hB_nc hw hn huniq_root φ).mp hBij
  apply NonUnitalAlgEquiv.ext; intro f; apply Subtype.ext
  simpa [hφ1] using hφ_eq f

/-- Nonconstant-form alias of `eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut`
assuming $\neg \exists c \in \mathbb{C},\, B = c \cdot 1$. -/
theorem eq_refl_of_nonconstant_finiteBlaschke_mul_boundaryRoot_aut
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B)
    (hB_nc : ¬ ∃ c : ℂ, B = algebraMap ℂ _ c)
    {k : ℕ} {w : Fin k → ℂ} (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j)
    (huniq_root : ∃ j₀ : Fin k, ∀ j : Fin k, w j ≠ w j₀ →
      (boundaryRootPoly w n).rootMultiplicity (w j) ≠
        (boundaryRootPoly w n).rootMultiplicity (w j₀))
    (T : hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) :
    T = NonUnitalAlgEquiv.refl ℂ _ :=
  eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut hB
    (hB.nonempty_hInftyZeroSet_iff_not_exists_algebraMap.mpr hB_nc) hw hn huniq_root T

/-- Distinct-boundary-roots specialization: when $w : \mathrm{Fin}\,k \to \partial\mathbb{D}$ is
injective and some index $j_0$ satisfies $n_j \ne n_{j_0}$ for all $j \ne j_0$, every algebra
automorphism of $(B g) H^\infty$ ($B$ a finite Blaschke product with $Z(B) \ne \emptyset$) is the
identity. -/
theorem eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_inj_boundaryRoot_aut
    {B : HInftyBanachAlg (ball (0 : ℂ) 1)} (hB : IsFiniteBlaschkeElement B)
    (hB_nc : (hInftyZeroSet B).Nonempty)
    {k : ℕ} {w : Fin k → ℂ} (hw : ∀ j, w j ∈ sphere (0 : ℂ) 1) (hw_inj : Function.Injective w)
    {n : Fin k → ℕ} (hn : ∀ j, 1 ≤ n j)
    (huniq_exp : ∃ j₀ : Fin k, ∀ j : Fin k, j ≠ j₀ → n j ≠ n j₀)
    (T : hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n) ≃ₙₐ[ℂ]
      hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n)) :
    T = NonUnitalAlgEquiv.refl ℂ _ := by
  have hrm : ∀ i : Fin k, (boundaryRootPoly w n).rootMultiplicity (w i) = n i := fun i ↦ by
    rw [rootMultiplicity_boundaryRootPoly]
    have hflt : Finset.univ.filter (fun j : Fin k ↦ w j = w i) = {i} := by
      ext j; simp [hw_inj.eq_iff]
    rw [hflt, Finset.sum_singleton]
  obtain ⟨j₀, hj₀⟩ := huniq_exp
  refine eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut hB hB_nc hw hn
    ⟨j₀, fun j hj_ne ↦ ?_⟩ T
  rw [hrm j, hrm j₀]
  exact hj₀ j fun hjeq ↦ hj_ne (hjeq ▸ rfl)

/-- **Constant-Blaschke counterexample when $Z(B) = \emptyset$**: taking the constant finite
Blaschke element $B = 1$ and $g(z) = (z - 1)(z + 1)^2$ ($k = 2$, $w = (1, -1) \in \mathbb{T}^2$,
$n = (1, 2)$ with distinct multiplicities $1 \ne 2$), the hyperbolic involution $-\tau_{1/2}$
induces a non-identity algebra automorphism of $(B g) H^\infty$. -/
theorem exists_finiteBlaschke_one_mul_boundaryRoot_aut_ne_refl :
    ∃ (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : Fin 2 → ℂ) (n : Fin 2 → ℕ),
      IsFiniteBlaschkeElement B ∧ (∀ j, w j ∈ sphere (0 : ℂ) 1) ∧ (∀ j, 1 ≤ n j) ∧
        (∃ j₀ : Fin 2, ∀ j : Fin 2, w j ≠ w j₀ →
          (boundaryRootPoly w n).rootMultiplicity (w j) ≠
            (boundaryRootPoly w n).rootMultiplicity (w j₀)) ∧
        ∃ T : hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n) ≃ₙₐ[ℂ]
            hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n),
          T ≠ NonUnitalAlgEquiv.refl ℂ _ := by
  let w : Fin 2 → ℂ := ![(1 : ℂ), -1]
  let n : Fin 2 → ℕ := ![1, 2]
  have hw : ∀ j : Fin 2, w j ∈ sphere (0 : ℂ) 1 :=
    Fin.forall_fin_two.mpr ⟨by simp [w], by simp [w]⟩
  have hn : ∀ j : Fin 2, 1 ≤ n j := Fin.forall_fin_two.mpr ⟨le_rfl, by norm_num [n]⟩
  have hw_inj : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢ <;> norm_num at hij
  have hrm : ∀ i : Fin 2, (boundaryRootPoly w n).rootMultiplicity (w i) = n i := fun i ↦ by
    rw [rootMultiplicity_boundaryRootPoly]
    have hflt : Finset.univ.filter (fun j : Fin 2 ↦ w j = w i) = {i} := by
      ext j; simp [hw_inj.eq_iff]
    rw [hflt, Finset.sum_singleton]
  refine ⟨1, w, n, isFiniteBlaschkeElement_one, hw, hn, ⟨0, fun j hj ↦ ?_⟩, ?_⟩
  · rw [hrm j, hrm 0]
    fin_cases j
    · exact False.elim (hj rfl)
    · norm_num [n]
  · have hhalf : (1 / 2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num
    let φ : TauCeti.unitDiscAut := discRotation (-1) * specialDiscAut (realUnitDisc hhalf)
    have hprod_eq : (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) * boundaryRootHInfty w n =
        (hInftyCoord - 1) ^ 1 * (hInftyCoord + 1) ^ 2 := by
      rw [one_mul, boundaryRootHInfty_eq_prod, Fin.prod_univ_two]
      simp [w, n, sub_neg_eq_add]
    have hBij : BijOn (hInftyCompAut φ)
        (hInftyPrincipalSubalgebra (1 * boundaryRootHInfty w n))
        (hInftyPrincipalSubalgebra (1 * boundaryRootHInfty w n)) := by
      rw [hprod_eq]
      exact (bijOn_hInftyCompAut_sub_one_pow_mul_add_one_pow_iff
        (m := 1) (n := 2) le_rfl (by norm_num) (by norm_num) φ).mpr ⟨1 / 2, hhalf, rfl⟩
    refine ⟨equivOfBijOn hBij, fun hrefl ↦ ?_⟩
    let ψ₀ := (1 : HInftyBanachAlg (ball (0 : ℂ) 1)) * boundaryRootHInfty w n
    have hself := congrArg
      (fun E : hInftyPrincipalSubalgebra ψ₀ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ₀ ↦
        (E ⟨ψ₀, self_mem_hInftyPrincipalSubalgebra ψ₀⟩).1.1 ⟨0, mem_ball_self zero_lt_one⟩) hrefl
    change (hInftyCompAut φ ψ₀).1 ⟨0, mem_ball_self zero_lt_one⟩ =
      ψ₀.1 ⟨0, mem_ball_self zero_lt_one⟩ at hself
    have hφ0 : discAutMap φ 0 = -1 / 2 := by
      dsimp only [φ]
      rw [discAutMap_mul_of_mem_ball _ _ (mem_ball_self zero_lt_one),
        discAutMap_specialDiscAut_zero, coe_realUnitDisc, discAutMap_discRotation]
      norm_num
    rw [coe_hInftyCompAut_apply] at hself
    dsimp only [ψ₀] at hself
    rw [one_mul, coe_boundaryRootHInfty_apply, coe_boundaryRootHInfty_apply, Fin.prod_univ_two,
      Fin.prod_univ_two] at hself
    simp only [w, n, Matrix.cons_val_zero, Matrix.cons_val_one, hφ0] at hself
    norm_num at hself

/-- Concrete non-degenerate intended-domain witness $\psi(z) = \tau_0(z) (z - 1)(z + 1)^2$
inhabiting all hypotheses of `eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_aut`
simultaneously. -/
theorem exists_nonempty_zeroSet_finiteBlaschke_mul_boundaryRoot_witness :
    ∃ (B : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : Fin 2 → ℂ) (n : Fin 2 → ℕ),
      IsFiniteBlaschkeElement B ∧ (hInftyZeroSet B).Nonempty ∧
        (∀ j, w j ∈ sphere (0 : ℂ) 1) ∧ Function.Injective w ∧ (∀ j, 1 ≤ n j) ∧
        (∃ j₀ : Fin 2, ∀ j : Fin 2, j ≠ j₀ → n j ≠ n j₀) ∧
        ∀ T : hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n) ≃ₙₐ[ℂ]
            hInftyPrincipalSubalgebra (B * boundaryRootHInfty w n),
          T = NonUnitalAlgEquiv.refl ℂ _ := by
  let B := specialDiscAutHInfty 0
  let w : Fin 2 → ℂ := ![(1 : ℂ), -1]
  let n : Fin 2 → ℕ := ![1, 2]
  have hB : IsFiniteBlaschkeElement B := isFiniteBlaschkeElement_specialDiscAutHInfty 0
  have hB_nc : (hInftyZeroSet B).Nonempty := ⟨0, by
    rw [← hInftyZeroMult_pos_iff hB.ne_zero, hInftyZeroMult_specialDiscAutHInfty]
    simp⟩
  have hw : ∀ j : Fin 2, w j ∈ sphere (0 : ℂ) 1 :=
    Fin.forall_fin_two.mpr ⟨by simp [w], by simp [w]⟩
  have hw_inj : Function.Injective w := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢ <;> norm_num at hij
  have hn : ∀ j : Fin 2, 1 ≤ n j := Fin.forall_fin_two.mpr ⟨le_rfl, by norm_num [n]⟩
  have huniq : ∃ j₀ : Fin 2, ∀ j : Fin 2, j ≠ j₀ → n j ≠ n j₀ := ⟨0, fun j hj ↦ by
    fin_cases j
    · exact False.elim (hj rfl)
    · norm_num [n]⟩
  exact ⟨B, w, n, hB, hB_nc, hw, hw_inj, hn, huniq,
    eq_refl_of_nonempty_zeroSet_finiteBlaschke_mul_inj_boundaryRoot_aut hB hB_nc hw hw_inj hn huniq⟩

end FiniteBlaschkeBoundaryRigidity

/-! ### 4. Identity rigidity from two interior zeros of unique distinct multiplicities -/

section TwoUniqueInteriorZeros

/-- **Composition-automorphism rigidity from two uniquely-weighted interior zeros**: if
$\psi \in H^\infty(\mathbb{D})$ has two interior zeros $a, b \in Z(\psi)$ with
$\mathrm{mult}_\psi(a) \ne \mathrm{mult}_\psi(b)$ and every other interior zero of $\psi$ has
multiplicity distinct from both $\mathrm{mult}_\psi(a)$ and $\mathrm{mult}_\psi(b)$, then for
$\varphi \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an automorphism of $\psi H^\infty$
if and only if $\varphi = 1$. -/
theorem bijOn_hInftyCompAut_iff_eq_one_of_two_unique_zeroMult
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} {a b : ℂ}
    (ha : a ∈ hInftyZeroSet ψ) (hb : b ∈ hInftyZeroSet ψ)
    (hab_mult : hInftyZeroMult ψ a ≠ hInftyZeroMult ψ b)
    (hother : ∀ w ∈ hInftyZeroSet ψ, w ≠ a → w ≠ b →
      hInftyZeroMult ψ w ≠ hInftyZeroMult ψ a ∧ hInftyZeroMult ψ w ≠ hInftyZeroMult ψ b)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) ↔
      φ = 1 := by
  have hψ : ψ ≠ 0 := fun h0 ↦ hab_mult (by simp [h0])
  refine ⟨fun hBij ↦ ?_, fun h1 ↦ by rw [h1, hInftyCompAut_one]; exact bijOn_id _⟩
  have hma := hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal_of_mem_zeroSet hBij ha
  have hmb := hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal_of_mem_zeroSet hBij hb
  have hφa_mem : discAutMap φ a ∈ hInftyZeroSet ψ := by
    rw [← hInftyZeroMult_pos_iff hψ, hma]
    exact (hInftyZeroMult_pos_iff hψ).mpr ha
  have hφb_mem : discAutMap φ b ∈ hInftyZeroSet ψ := by
    rw [← hInftyZeroMult_pos_iff hψ, hmb]
    exact (hInftyZeroMult_pos_iff hψ).mpr hb
  have hφa_eq : discAutMap φ a = a := by
    by_contra hnea
    have hneb : discAutMap φ a ≠ b := fun heqb ↦ hab_mult (by rw [← hma, heqb])
    exact (hother (discAutMap φ a) hφa_mem hnea hneb).1 hma
  have hφb_eq : discAutMap φ b = b := by
    by_contra hneb
    have hnea : discAutMap φ b ≠ a := fun heqa ↦ hab_mult (by rw [← heqa, hmb])
    exact (hother (discAutMap φ b) hφb_mem hnea hneb).2 hmb
  let aD : Complex.UnitDisc :=
    Complex.UnitDisc.mk a (mem_ball_zero_iff.mp (hInftyZeroSet_subset_ball ψ ha))
  let bD : Complex.UnitDisc :=
    Complex.UnitDisc.mk b (mem_ball_zero_iff.mp (hInftyZeroSet_subset_ball ψ hb))
  have habD : aD ≠ bD := fun heq ↦ hab_mult <| by
    have hcoe : a = b := by
      simpa [aD, bD] using congrArg (fun x : Complex.UnitDisc ↦ (x : ℂ)) heq
    rw [hcoe]
  exact eq_one_of_discAutMap_fixed_two habD (by simpa [aD] using hφa_eq)
    (by simpa [bD] using hφb_eq)

/-- **Identity-automorphism rigidity from two uniquely-weighted interior zeros**: if
$\psi \in H^\infty(\mathbb{D})$ has two interior zeros $a, b \in Z(\psi)$ with
$\mathrm{mult}_\psi(a) \ne \mathrm{mult}_\psi(b)$ and every other interior zero of $\psi$ has
multiplicity distinct from both $\mathrm{mult}_\psi(a)$ and $\mathrm{mult}_\psi(b)$, then the
identity is the only algebra automorphism of $\psi H^\infty$. -/
theorem eq_refl_of_two_unique_zeroMult_aut
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} {a b : ℂ}
    (ha : a ∈ hInftyZeroSet ψ) (hb : b ∈ hInftyZeroSet ψ)
    (hab_mult : hInftyZeroMult ψ a ≠ hInftyZeroMult ψ b)
    (hother : ∀ w ∈ hInftyZeroSet ψ, w ≠ a → w ≠ b →
      hInftyZeroMult ψ w ≠ hInftyZeroMult ψ a ∧ hInftyZeroMult ψ w ≠ hInftyZeroMult ψ b)
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ) :
    T = NonUnitalAlgEquiv.refl ℂ _ := by
  have hψ : ψ ≠ 0 := fun h0 ↦ hab_mult (by simp [h0])
  obtain ⟨φ, hφ_eq, _⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hψ T
  have hBij : BijOn (hInftyCompAut φ)
      (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) :=
    (exists_nonUnitalAlgEquiv_eq_iff _ _ (hInftyCompAut φ)).mp ⟨T, hφ_eq⟩
  have hφ1 : φ = 1 :=
    (bijOn_hInftyCompAut_iff_eq_one_of_two_unique_zeroMult ha hb hab_mult hother φ).mp hBij
  apply NonUnitalAlgEquiv.ext; intro f; apply Subtype.ext
  simpa [hφ1] using hφ_eq f

/-- Concrete intended-domain witness $\psi = \tau_0 \cdot \tau_{1/2}^2 \in H^\infty(\mathbb{D})$
with $Z(\psi) = \{0, 1/2\}$, $\mathrm{mult}_\psi(0) = 1$, and $\mathrm{mult}_\psi(1/2) = 2$,
inhabiting all hypotheses of `eq_refl_of_two_unique_zeroMult_aut` simultaneously. -/
theorem exists_two_unique_zeroMult_witness :
    ∃ (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) (a b : ℂ),
      a ∈ hInftyZeroSet ψ ∧ b ∈ hInftyZeroSet ψ ∧
        hInftyZeroMult ψ a ≠ hInftyZeroMult ψ b ∧
        (∀ w ∈ hInftyZeroSet ψ, w ≠ a → w ≠ b →
          hInftyZeroMult ψ w ≠ hInftyZeroMult ψ a ∧ hInftyZeroMult ψ w ≠ hInftyZeroMult ψ b) ∧
        ∀ T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ,
          T = NonUnitalAlgEquiv.refl ℂ _ := by
  let ψ := specialDiscAutHInfty 0 * specialDiscAutHInfty halfUnitDisc ^ 2
  have h0_ne : specialDiscAutHInfty 0 ≠ 0 :=
    (isFiniteBlaschkeElement_specialDiscAutHInfty 0).ne_zero
  have hhalf_ne : specialDiscAutHInfty halfUnitDisc ^ 2 ≠ 0 :=
    pow_ne_zero 2 (isFiniteBlaschkeElement_specialDiscAutHInfty halfUnitDisc).ne_zero
  have hψ_ne : ψ ≠ 0 := mul_ne_zero h0_ne hhalf_ne
  have hmult : ∀ w : ℂ, hInftyZeroMult ψ w =
      (if w = 0 then 1 else 0) + 2 * (if w = (1 / 2 : ℂ) then 1 else 0) := fun w ↦ by
    dsimp only [ψ]
    rw [hInftyZeroMult_mul h0_ne hhalf_ne, hInftyZeroMult_specialDiscAutHInfty, hInftyZeroMult_pow,
      hInftyZeroMult_specialDiscAutHInfty, Complex.UnitDisc.coe_zero, coe_halfUnitDisc]
  have ha : (0 : ℂ) ∈ hInftyZeroSet ψ := by
    rw [← hInftyZeroMult_pos_iff hψ_ne, hmult 0]; norm_num
  have hb : (1 / 2 : ℂ) ∈ hInftyZeroSet ψ := by
    rw [← hInftyZeroMult_pos_iff hψ_ne, hmult (1 / 2)]; norm_num
  have hab : hInftyZeroMult ψ 0 ≠ hInftyZeroMult ψ (1 / 2) := by
    rw [hmult 0, hmult (1 / 2)]; norm_num
  have hother : ∀ w ∈ hInftyZeroSet ψ, w ≠ 0 → w ≠ (1 / 2 : ℂ) →
      hInftyZeroMult ψ w ≠ hInftyZeroMult ψ 0 ∧
        hInftyZeroMult ψ w ≠ hInftyZeroMult ψ (1 / 2) := by
    intro w hw hwa hwb
    have hw_pos := (hInftyZeroMult_pos_iff hψ_ne).mpr hw
    rw [hmult w, ite_eq_right hwa, ite_eq_right hwb] at hw_pos
    norm_num at hw_pos
  exact ⟨ψ, 0, 1 / 2, ha, hb, hab, hother, eq_refl_of_two_unique_zeroMult_aut ha hb hab hother⟩

end TwoUniqueInteriorZeros

/-! ### 5. Concluding Remarks Conjecture and negative resolution -/

section ConcludingConjecture

/-- The unital $\mathbb{C}$-algebra endomorphism $C_{z^2}(f)(z) = f(z^2)$ on
$H^\infty(\mathbb{D})$. -/
noncomputable def hInftySqCompHom :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1) :=
  hInftyCompHom (differentiable_id.pow 2).differentiableOn mapsTo_sq_ball

lemma hInftySqCompHom_def :
    hInftySqCompHom =
      hInftyCompHom (differentiable_id.pow 2).differentiableOn mapsTo_sq_ball := rfl

@[simp, grind =]
lemma coe_hInftySqCompHom_apply (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (z : ball (0 : ℂ) 1) :
    (hInftySqCompHom f).1 z = f.1 ⟨z.1 ^ 2, mapsTo_sq_ball z.2⟩ := rfl

/-- The composition endomorphism $C_{z^2}$ on $H^\infty(\mathbb{D})$ is injective. -/
theorem hInftySqCompHom_injective : Function.Injective hInftySqCompHom := by
  refine hInftyCompHom_injective_of_not_const (differentiable_id.pow 2).differentiableOn
    mapsTo_sq_ball ?_
  rintro ⟨c, hc⟩
  have h0 := hc (mem_ball_self zero_lt_one)
  have hhalf := hc (show (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 by rw [mem_ball_zero_iff]; norm_num)
  norm_num [← h0] at hhalf

/-- Every point $w \in B(0, 1)$ is the square of a point $z \in B(0, 1)$. -/
private lemma surjOn_sq_ball : SurjOn (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro w hw
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  by_cases hw0 : w = 0
  · exact ⟨0, mem_ball_self zero_lt_one, by simp [hw0]⟩
  · let z : ℂ := Complex.exp (Complex.log w / 2)
    have hsq : z ^ 2 = w := by
      dsimp only [z]
      rw [sq, ← Complex.exp_add, add_halves, Complex.exp_log hw0]
    have hz_sq_lt : ‖z‖ ^ 2 < 1 ^ 2 := by
      rw [← norm_pow, hsq, one_pow]
      exact hw_lt
    exact ⟨z, mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ 2 zero_le_one hz_sq_lt), hsq⟩

/-- The composition endomorphism $C_{z^2}$ on $H^\infty(\mathbb{D})$ is an isometry. -/
theorem isometry_hInftySqCompHom : Isometry hInftySqCompHom := by
  refine AddMonoidHomClass.isometry_of_norm hInftySqCompHom fun f ↦ le_antisymm ?_ ?_
  · exact BoundedContinuousFunction.norm_le (norm_nonneg f) |>.mpr fun z ↦
      BoundedContinuousFunction.norm_coe_le_norm f.1 ⟨z.1 ^ 2, mapsTo_sq_ball z.2⟩
  · refine BoundedContinuousFunction.norm_le (norm_nonneg (hInftySqCompHom f)) |>.mpr fun w ↦ ?_
    obtain ⟨z, hz, hzw⟩ := surjOn_sq_ball w.2
    have heq : (hInftySqCompHom f).1 ⟨z, hz⟩ = f.1 w := by
      rw [coe_hInftySqCompHom_apply]
      congr 1; exact Subtype.ext hzw
    exact (congrArg norm heq).symm.trans_le
      (BoundedContinuousFunction.norm_coe_le_norm (hInftySqCompHom f).1 ⟨z, hz⟩)

/-- The unital $\mathbb{C}$-subalgebra $\mathcal{A}_{\mathrm{even}} =
\{f \circ (z \mapsto z^2) : f \in H^\infty(\mathbb{D})\}$ of $H^\infty(\mathbb{D})$. -/
noncomputable def evenHInftySubalgebra : Subalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  hInftySqCompHom.range

lemma evenHInftySubalgebra_def : evenHInftySubalgebra = hInftySqCompHom.range := rfl

/-- The subalgebra $\mathcal{A}_{\mathrm{even}} \subseteq H^\infty(\mathbb{D})$ is norm-closed. -/
theorem isClosed_evenHInftySubalgebra :
    IsClosed (evenHInftySubalgebra : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) := by
  change IsClosed (Set.range hInftySqCompHom)
  exact isometry_hInftySqCompHom.isClosedEmbedding.isClosed_range

/-- The unital $\mathbb{C}$-algebra isomorphism $H^\infty(\mathbb{D}) \simeq_{\mathbb{C}}
\mathcal{A}_{\mathrm{even}}$ induced by $C_{z^2}$. -/
noncomputable def evenHInftyEquiv : HInftyBanachAlg (ball (0 : ℂ) 1) ≃ₐ[ℂ] evenHInftySubalgebra :=
  AlgEquiv.ofInjective hInftySqCompHom hInftySqCompHom_injective

@[simp, grind =]
lemma coe_evenHInftyEquiv_apply (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (evenHInftyEquiv f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftySqCompHom f := rfl

/-- The algebra automorphism $T(f \circ z^2) = (f \circ \tau_{1/2}) \circ z^2$ of
$\mathcal{A}_{\mathrm{even}}$ obtained by conjugating $C_{\tau_{1/2}}$ across `evenHInftyEquiv`. -/
noncomputable def evenHInftySwapAut : evenHInftySubalgebra ≃ₐ[ℂ] evenHInftySubalgebra :=
  evenHInftyEquiv.symm.trans ((hInftyCompAut (specialDiscAut halfUnitDisc)).trans evenHInftyEquiv)

lemma evenHInftySwapAut_def :
    evenHInftySwapAut =
      evenHInftyEquiv.symm.trans
        ((hInftyCompAut (specialDiscAut halfUnitDisc)).trans evenHInftyEquiv) := rfl

@[simp, grind =]
lemma evenHInftySwapAut_evenHInftyEquiv (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (evenHInftySwapAut (evenHInftyEquiv f) : HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftySqCompHom (hInftyCompAut (specialDiscAut halfUnitDisc) f) := by
  simp [evenHInftySwapAut_def]

/-- **No composition endomorphism induces `evenHInftySwapAut`**: for every holomorphic self-map
$\varphi : B(0, 1) \to B(0, 1)$, the composition operator $C_\varphi$ fails to agree with
`evenHInftySwapAut` on $\mathcal{A}_{\mathrm{even}}$ (evaluated at $z^2$, $T(z^2)$ equals
$\tau_{1/2}(z^2)$, which vanishes to odd order $1$ at $z = 1/\sqrt{2}$ whereas $\varphi(z)^2$ has
even analytic order everywhere). -/
theorem not_exists_hInftyCompHom_eq_evenHInftySwapAut :
    ¬ ∃ (φ : ℂ → ℂ) (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
        (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)),
        ∀ f : evenHInftySubalgebra,
          (evenHInftySwapAut f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompHom hφ hm f.1 := by
  rintro ⟨φ, hφ, hm, hT⟩
  have hsq_coord : hInftySqCompHom hInftyCoord = hInftyCoord ^ 2 := by
    apply Subtype.ext; ext z; rw [sq]
    change (hInftySqCompHom hInftyCoord).1 z = hInftyCoord.1 z * hInftyCoord.1 z
    simp [sq]
  have heq_f := hT (evenHInftyEquiv hInftyCoord)
  rw [evenHInftySwapAut_evenHInftyEquiv, coe_evenHInftyEquiv_apply, hsq_coord, map_pow] at heq_f
  let w₀ : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]
    dsimp only [w₀]
    rw [Complex.norm_of_nonneg (by positivity)]
    exact div_lt_one (by positivity) |>.mpr hsqrt2_gt
  have hw₀_sq : w₀ ^ 2 = (1 / 2 : ℂ) := by
    dsimp only [w₀]
    rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let G := hInftySqCompHom (hInftyCompAut (specialDiscAut halfUnitDisc) hInftyCoord)
  let F := hInftyCompHom hφ hm hInftyCoord
  have hderiv_G : deriv (bcfZeroExtend G.1) w₀ ≠ 0 := by
    let g : ℂ → ℂ := fun z ↦ discAutMap (specialDiscAut halfUnitDisc) (z ^ 2)
    have hev : bcfZeroExtend G.1 =ᶠ[𝓝 w₀] g := by
      filter_upwards [isOpen_ball.mem_nhds hw₀_ball] with z hz
      rw [bcfZeroExtend_of_mem G.1 hz]
      dsimp only [G, g]
      rw [coe_hInftySqCompHom_apply, coe_hInftyCompAut_apply, coe_hInftyCoord_apply]
    rw [hev.deriv_eq]
    have hd_aut : HasDerivAt (discAutMap (specialDiscAut halfUnitDisc))
        (deriv (discAutMap (specialDiscAut halfUnitDisc)) (1 / 2)) (w₀ ^ 2) := by
      rw [hw₀_sq]
      exact (analyticOnNhd_discAutMap_closedBall (specialDiscAut halfUnitDisc) (1 / 2)
        (by rw [mem_closedBall_zero_iff]; norm_num)).differentiableAt.hasDerivAt
    have hd_sq : HasDerivAt (fun z : ℂ ↦ z ^ 2) (((2 : ℕ) : ℂ) * w₀ ^ (2 - 1)) w₀ :=
      hasDerivAt_pow 2 w₀
    have hd_g : HasDerivAt g
        (deriv (discAutMap (specialDiscAut halfUnitDisc)) (1 / 2) *
          (((2 : ℕ) : ℂ) * w₀ ^ (2 - 1))) w₀ :=
      HasDerivAt.comp (h := fun z : ℂ ↦ z ^ 2) w₀ hd_aut hd_sq
    rw [hd_g.deriv, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
    refine mul_ne_zero
      (deriv_discAutMap_ne_zero_of_mem_closedBall (specialDiscAut halfUnitDisc)
        (by rw [mem_closedBall_zero_iff]; norm_num))
      (mul_ne_zero two_ne_zero ?_)
    dsimp only [w₀]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hF_w₀ : F.1 ⟨w₀, hw₀_ball⟩ = 0 := by
    have hGw₀ : G.1 ⟨w₀, hw₀_ball⟩ = 0 := by
      dsimp only [G]
      rw [coe_hInftySqCompHom_apply, coe_hInftyCompAut_apply, coe_hInftyCoord_apply]
      dsimp only
      rw [hw₀_sq, ← coe_halfUnitDisc, discAutMap_specialDiscAut_self]
    have hFw₀_sq : (F ^ 2).1 ⟨w₀, hw₀_ball⟩ = 0 := by rw [← heq_f, hGw₀]
    rw [sq] at hFw₀_sq
    change F.1 ⟨w₀, hw₀_ball⟩ * F.1 ⟨w₀, hw₀_ball⟩ = 0 at hFw₀_sq
    exact mul_self_eq_zero.mp hFw₀_sq
  have hderiv_F2 : deriv (bcfZeroExtend (F ^ 2).1) w₀ = 0 := by
    have hev : bcfZeroExtend (F ^ 2).1 =ᶠ[𝓝 w₀] fun z ↦ (bcfZeroExtend F.1 z) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds hw₀_ball] with z hz
      rw [sq, bcfZeroExtend_mul_of_mem F F hz, ← sq]
    rw [hev.deriv_eq]
    have hdF : HasDerivAt (bcfZeroExtend F.1) (deriv (bcfZeroExtend F.1) w₀) w₀ :=
      (F.2.analyticOnNhd isOpen_ball w₀ hw₀_ball).differentiableAt.hasDerivAt
    have hdF2 : HasDerivAt (fun z ↦ (bcfZeroExtend F.1 z) ^ 2)
        (((2 : ℕ) : ℂ) * bcfZeroExtend F.1 w₀ ^ 1 * deriv (bcfZeroExtend F.1) w₀) w₀ := hdF.pow 2
    rw [hdF2.deriv, pow_one, bcfZeroExtend_of_mem F.1 hw₀_ball, hF_w₀, mul_zero, zero_mul]
  exact hderiv_G (by rw [show G = F ^ 2 from heq_f, hderiv_F2])

/-- No disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ induces `evenHInftySwapAut` via
$C_\varphi$. -/
theorem not_exists_discAut_eq_evenHInftySwapAut :
    ¬ ∃ φ : TauCeti.unitDiscAut, ∀ f : evenHInftySubalgebra,
      (evenHInftySwapAut f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := by
  rintro ⟨φ, hφ⟩
  refine not_exists_hInftyCompHom_eq_evenHInftySwapAut
    ⟨discAutMap φ, differentiableOn_discAutMap_ball φ, mapsTo_discAutMap_ball φ, fun f ↦ ?_⟩
  rw [hφ f]
  apply Subtype.ext; ext z; rfl

/-- **Norm-closed subalgebra counterexample to the Concluding Remarks Conjecture**: there exist a
norm-closed unital $\mathbb{C}$-subalgebra $\mathcal{A} \subseteq H^\infty(\mathbb{D})$ and a unital
$\mathbb{C}$-algebra automorphism $T$ of $\mathcal{A}$ not induced by $C_\varphi$ for any
$\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem exists_isClosed_subalgebra_aut_not_eq_hInftyCompAut :
    ∃ (A : Subalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) (T : A ≃ₐ[ℂ] A),
      IsClosed (A : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) ∧
        ¬ ∃ φ : TauCeti.unitDiscAut,
          ∀ f : A, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 :=
  ⟨evenHInftySubalgebra, evenHInftySwapAut, isClosed_evenHInftySubalgebra,
    not_exists_discAut_eq_evenHInftySwapAut⟩

/-- **Negative resolution of the Concluding Remarks Conjecture (unital subalgebras)**: it is not the
case that every algebra automorphism of every unital $\mathbb{C}$-subalgebra of
$H^\infty(\mathbb{D})$ is induced by a composition operator $C_\varphi$ for some
$\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem not_forall_subalgebra_aut_eq_hInftyCompAut :
    ¬ ∀ (A : Subalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) (T : A ≃ₐ[ℂ] A),
        ∃ φ : TauCeti.unitDiscAut,
          ∀ f : A, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 :=
  fun hall ↦ not_exists_discAut_eq_evenHInftySwapAut (hall evenHInftySubalgebra evenHInftySwapAut)

/-- **Negative resolution of the Concluding Remarks Conjecture (general subalgebras)**: it is not
the case that every algebra automorphism of every subalgebra of $H^\infty(\mathbb{D})$ is a
composition operator induced by some $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem not_forall_nonUnitalSubalgebra_aut_eq_hInftyCompAut :
    ¬ ∀ (A : NonUnitalSubalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1))) (T : A ≃ₙₐ[ℂ] A),
        ∃ φ : TauCeti.unitDiscAut,
          ∀ f : A, (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 :=
  fun hall ↦ not_exists_discAut_eq_evenHInftySwapAut <|
    hall evenHInftySubalgebra.toNonUnitalSubalgebra (toNonUnitalAlgEquiv evenHInftySwapAut)

end ConcludingConjecture

end Papers.arxiv_2412_03245
