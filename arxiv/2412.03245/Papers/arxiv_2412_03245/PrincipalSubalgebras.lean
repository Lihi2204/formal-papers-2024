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

public import Mathlib.Analysis.Analytic.Order
public import Papers.arxiv_2412_03245.CompositionAutomorphisms

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor

open scoped NonUnitalAlgEquiv

/-!
# Principal Subalgebras, Zero Multiplicities, and Automorphism Characterizations

This module develops the zero-multiplicity toolkit from Section 3, the
algebraic characterization of automorphisms of principal subalgebras $\psi H^\infty$ and
$\psi A(\mathbb{D})$ from Section 4, closed-disc linear-factor division for
disc automorphisms from Section 5, and conjugation invariance from
Section 6 of Behera, Maurya, and Muthukumar (`arXiv:2412.03245v2`).

## Main declarations

* `hInftyPrincipalSubalgebra`, `diskAlgebraPrincipalSubalgebra`:
  principal non-unital subalgebras $\psi H^\infty$ and $\psi A(\mathbb{D})$.
* `hInftyZeroSet`, `hInftyZeroMult`,
  `exists_hInfty_blaschke_factorization`, `hInftyZeroMult_hInftyCompAut`,
  `hInftyZeroMult_hInftyCompAut_of_mem_zeroSet`,
  `hInftyZeroMult_comp_sq_coord_zero_ne`:
  interior zero sets, analytic zero multiplicities, F. Riesz Blaschke factorization, composition
  invariance under $\mathrm{Aut}(\mathbb{D})$, and failure for non-automorphic self-maps.
* `exists_isUnit_of_hInftyPrincipalSubalgebra_aut`,
  `not_nonUnitalAlgEquiv_two_smul_hInftyPrincipalSubalgebra`,
  `bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit`,
  `bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff`,
  `existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut`,
  `exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_eq_iff`,
  `existsUnique_discAut_of_bijOn_hInftyCompHom_principal`,
  `norm_hInftyPrincipalSubalgebra_aut`:
  characterization and isometricity of algebra automorphisms of $\psi H^\infty$.
* `bijOn_diskAlgebraCompAut_diskAlgebraPrincipalSubalgebra_iff`,
  `existsUnique_discAut_of_diskAlgebraPrincipalSubalgebra_aut`,
  `exists_nonUnitalAlgEquiv_diskAlgebraPrincipalSubalgebra_eq_iff`,
  `norm_diskAlgebraPrincipalSubalgebra_aut`:
  characterization and isometricity of algebra automorphisms of $\psi A(\mathbb{D})$.
* `hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal`,
  `bijOn_hInftyCompAut_conj_iff`,
  `exists_isUnit_diskAlgebra_comp_coord_sub`,
  `exists_isUnit_hInfty_comp_coord_sub`:
  zero-multiplicity invariance, automorphism conjugation, and closed-disc Möbius division.

## Source correspondence

* `KRM_JMAA_Final.tex` (`arXiv:2412.03245v2`):
  - Principal subalgebras $\psi H^\infty$ and $\psi A(\mathbb{D})$ (lines 210, 555–557, 618–623):
    `hInftyPrincipalSubalgebra`, `diskAlgebraPrincipalSubalgebra`.
  - F. Riesz factorization (`\cite[Theorem 2.5]{Duren}`, lines 414–415) and zero multiplicities
    (line 416): `exists_hInfty_blaschke_factorization`, `hInftyZeroSet`,
    `hInftyZeroMult`.
  - Lemma 3.1 (`\label{multzero1}`, lines 418–440) and Remark 3.2 (lines 445–447):
    `hInftyZeroMult_hInftyCompAut`, `hInftyZeroMult_hInftyCompAut_of_mem_zeroSet`,
    `hInftyZeroMult_comp_sq_coord_zero_ne`.
  - Lemma 4.1 (`\label{lem1}`, lines 564–577) and Proposition 4.2 (`\label{pro1}`, lines 578–584):
    `exists_isUnit_of_hInftyPrincipalSubalgebra_aut`,
    `not_nonUnitalAlgEquiv_two_smul_hInftyPrincipalSubalgebra`,
    `bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit`.
  - Theorem 4.3 (`\label{thm1}`, lines 590–609) and Remark 4.4 (lines 612–614):
    `bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff`,
    `exists_discAut_of_hInftyPrincipalSubalgebra_aut`,
    `existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut`,
    `exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_eq_iff`,
    `existsUnique_discAut_of_bijOn_hInftyCompHom_principal`,
    `norm_hInftyPrincipalSubalgebra_aut`.
  - Corollary 4.5 (`\label{thm1diskalg}`, lines 618–623):
    `bijOn_diskAlgebraCompAut_diskAlgebraPrincipalSubalgebra_iff`,
    `exists_discAut_of_diskAlgebraPrincipalSubalgebra_aut`,
    `existsUnique_discAut_of_diskAlgebraPrincipalSubalgebra_aut`,
    `exists_nonUnitalAlgEquiv_diskAlgebraPrincipalSubalgebra_eq_iff`,
    `norm_diskAlgebraPrincipalSubalgebra_aut`.
  - Corollary 4.10 (`\label{multzeropsi}`, lines 654–656), Lemma 5.2 (`\label{autominus}`,
    lines 722–730), and Remark 6.3 (`\label{rotat}`, lines 899–901):
    `hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal`,
    `hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal_of_mem_zeroSet`,
    `exists_isUnit_diskAlgebra_comp_coord_sub`,
    `exists_isUnit_hInfty_comp_coord_sub`,
    `bijOn_hInftyCompAut_conj_iff`, `bijOn_diskAlgebraCompAut_conj_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

/-! ### 1. Principal non-unital subalgebras $\psi H^\infty$ and $\psi A(\mathbb{D})$ -/

section PrincipalSubalgebras

/-- The principal non-unital subalgebra $\psi H^\infty = \{\psi g : g \in H^\infty(\mathbb{D})\}$
generated by $\psi \in H^\infty(\mathbb{D})$. -/
noncomputable def hInftyPrincipalSubalgebra (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    NonUnitalSubalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) where
  carrier := {f | ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), f = ψ * g}
  mul_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ * (ψ * g₂), by ring⟩
  add_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, by ring⟩
  zero_mem' := ⟨0, (mul_zero ψ).symm⟩
  smul_mem' c := by rintro _ ⟨g, rfl⟩; exact ⟨c • g, (mul_smul_comm c ψ g).symm⟩

lemma hInftyPrincipalSubalgebra_def (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (hInftyPrincipalSubalgebra ψ : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) =
      {f | ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), f = ψ * g} := rfl

@[simp, grind =]
lemma mem_hInftyPrincipalSubalgebra_iff {ψ f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyPrincipalSubalgebra ψ ↔
      ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), f = ψ * g := Iff.rfl

/-- Every generator $\psi \in H^\infty(\mathbb{D})$ belongs to $\psi H^\infty$. -/
lemma self_mem_hInftyPrincipalSubalgebra (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ψ ∈ hInftyPrincipalSubalgebra ψ := ⟨1, (mul_one ψ).symm⟩

/-- Every multiple $\psi g$ belongs to $\psi H^\infty$. -/
lemma mul_mem_hInftyPrincipalSubalgebra (ψ g : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ψ * g ∈ hInftyPrincipalSubalgebra ψ := ⟨g, rfl⟩

@[simp, grind =]
lemma hInftyPrincipalSubalgebra_zero : hInftyPrincipalSubalgebra 0 = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨_, h⟩ ↦ by rw [h, zero_mul]; exact zero_mem ⊥

@[simp, grind =]
lemma hInftyPrincipalSubalgebra_one : hInftyPrincipalSubalgebra 1 = ⊤ := by ext f; simp

/-- Multiplying the generator by a unit in $H^\infty(\mathbb{D})$ leaves $\psi H^\infty$
unchanged. -/
lemma hInftyPrincipalSubalgebra_mul_of_isUnit (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u) :
    hInftyPrincipalSubalgebra (ψ * u) = hInftyPrincipalSubalgebra ψ := by
  rcases hu with ⟨u₀, rfl⟩; ext f; simp only [mem_hInftyPrincipalSubalgebra_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨↑u₀ * g, by rw [hg, mul_assoc]⟩,
    fun ⟨g, hg⟩ ↦ ⟨↑u₀⁻¹ * g, by rw [hg, mul_assoc, u₀.mul_inv_cancel_left]⟩⟩

/-- The principal non-unital subalgebra $\psi A(\mathbb{D}) = \{\psi g : g \in A(\mathbb{D})\}$
generated by $\psi \in A(\mathbb{D})$. -/
noncomputable def diskAlgebraPrincipalSubalgebra (ψ : DiskAlgebra) :
    NonUnitalSubalgebra ℂ DiskAlgebra where
  carrier := {f | ∃ g : DiskAlgebra, f = ψ * g}
  mul_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ * (ψ * g₂), by ring⟩
  add_mem' := by rintro _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, by ring⟩
  zero_mem' := ⟨0, (mul_zero ψ).symm⟩
  smul_mem' c := by rintro _ ⟨g, rfl⟩; exact ⟨c • g, (mul_smul_comm c ψ g).symm⟩

lemma diskAlgebraPrincipalSubalgebra_def (ψ : DiskAlgebra) :
    (diskAlgebraPrincipalSubalgebra ψ : Set DiskAlgebra) =
      {f | ∃ g : DiskAlgebra, f = ψ * g} := rfl

@[simp, grind =]
lemma mem_diskAlgebraPrincipalSubalgebra_iff {ψ f : DiskAlgebra} :
    f ∈ diskAlgebraPrincipalSubalgebra ψ ↔ ∃ g : DiskAlgebra, f = ψ * g := Iff.rfl

/-- Every generator $\psi \in A(\mathbb{D})$ belongs to $\psi A(\mathbb{D})$. -/
lemma self_mem_diskAlgebraPrincipalSubalgebra (ψ : DiskAlgebra) :
    ψ ∈ diskAlgebraPrincipalSubalgebra ψ := ⟨1, (mul_one ψ).symm⟩

/-- Every multiple $\psi g$ belongs to $\psi A(\mathbb{D})$. -/
lemma mul_mem_diskAlgebraPrincipalSubalgebra (ψ g : DiskAlgebra) :
    ψ * g ∈ diskAlgebraPrincipalSubalgebra ψ := ⟨g, rfl⟩

@[simp, grind =]
lemma diskAlgebraPrincipalSubalgebra_zero : diskAlgebraPrincipalSubalgebra 0 = ⊥ :=
  eq_bot_iff.mpr fun _ ⟨_, h⟩ ↦ by rw [h, zero_mul]; exact zero_mem ⊥

@[simp, grind =]
lemma diskAlgebraPrincipalSubalgebra_one : diskAlgebraPrincipalSubalgebra 1 = ⊤ := by ext f; simp

/-- Multiplying the generator by a unit in $A(\mathbb{D})$ leaves $\psi A(\mathbb{D})$
unchanged. -/
lemma diskAlgebraPrincipalSubalgebra_mul_of_isUnit (ψ : DiskAlgebra) {u : DiskAlgebra}
    (hu : IsUnit u) :
    diskAlgebraPrincipalSubalgebra (ψ * u) = diskAlgebraPrincipalSubalgebra ψ := by
  rcases hu with ⟨u₀, rfl⟩; ext f; simp only [mem_diskAlgebraPrincipalSubalgebra_iff]
  exact ⟨fun ⟨g, hg⟩ ↦ ⟨↑u₀ * g, by rw [hg, mul_assoc]⟩,
    fun ⟨g, hg⟩ ↦ ⟨↑u₀⁻¹ * g, by rw [hg, mul_assoc, u₀.mul_inv_cancel_left]⟩⟩

end PrincipalSubalgebras

/-! ### 2. Zero sets, analytic zero multiplicities, F. Riesz factorization, and composition -/

section ZeroMultiplicityAndRiesz

/-- The interior zero set $Z(f) = \{w \in B(0, 1) : f(w) = 0\}$ of
$f \in H^\infty(\mathbb{D})$. -/
def hInftyZeroSet (f : HInftyBanachAlg (ball (0 : ℂ) 1)) : Set ℂ :=
  {w ∈ ball (0 : ℂ) 1 | bcfZeroExtend f.1 w = 0}

lemma hInftyZeroSet_def (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyZeroSet f = {w ∈ ball (0 : ℂ) 1 | bcfZeroExtend f.1 w = 0} := rfl

@[simp, grind =]
lemma mem_hInftyZeroSet_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} {w : ℂ} :
    w ∈ hInftyZeroSet f ↔ w ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend f.1 w = 0 := Iff.rfl

/-- Every point of $Z(f)$ lies in the open unit disc $B(0, 1)$. -/
lemma hInftyZeroSet_subset_ball (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyZeroSet f ⊆ ball (0 : ℂ) 1 := fun _ hw ↦ hw.1

lemma mem_hInftyZeroSet_coe_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (z : ball (0 : ℂ) 1) :
    z.1 ∈ hInftyZeroSet f ↔ f.1 z = 0 := by simp [z.2]

@[simp, grind =]
lemma hInftyZeroSet_zero : hInftyZeroSet 0 = ball (0 : ℂ) 1 := by
  ext w; simp only [mem_hInftyZeroSet_iff, and_iff_left_iff_imp]
  intro hw; rw [bcfZeroExtend_of_mem _ hw]; rfl

@[simp, grind =]
lemma hInftyZeroSet_one : hInftyZeroSet 1 = ∅ := by
  ext w; simp only [mem_hInftyZeroSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hw; rw [bcfZeroExtend_one_of_mem hw]; exact one_ne_zero

lemma hInftyZeroSet_eq_empty_of_isUnit {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u) :
    hInftyZeroSet u = ∅ := by
  rw [isUnit_hInftyBanachAlg_iff_exists_pos_lower_bound] at hu
  rcases hu with ⟨δ, hδ, hlow⟩
  ext w; simp only [mem_hInftyZeroSet_iff, mem_empty_iff_false, iff_false, not_and]
  intro hw h0; rw [bcfZeroExtend_of_mem u.1 hw] at h0
  have hle := hlow ⟨w, hw⟩; rw [h0, norm_zero] at hle; linarith

@[simp, grind =]
lemma hInftyZeroSet_mul (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    hInftyZeroSet (f * g) = hInftyZeroSet f ∪ hInftyZeroSet g := by
  ext w; by_cases hw : w ∈ ball (0 : ℂ) 1 <;> simp [hw, mul_eq_zero]

lemma hInftyZeroSet_mul_of_isUnit_right (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u) :
    hInftyZeroSet (f * u) = hInftyZeroSet f := by
  rw [hInftyZeroSet_mul, hInftyZeroSet_eq_empty_of_isUnit hu, union_empty]

@[grind =]
lemma mem_hInftyZeroSet_hInftyCompAut_iff (φ : TauCeti.unitDiscAut)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ} :
    w ∈ hInftyZeroSet (hInftyCompAut φ f) ↔
      w ∈ ball (0 : ℂ) 1 ∧ discAutMap φ w ∈ hInftyZeroSet f := by
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · simp [hw, mapsTo_discAutMap_ball φ hw]
  · simp [hw]

/-- Analytic zero multiplicity $\mathrm{mult}_f(w) \in \mathbb{N}$ of
$f \in H^\infty(\mathbb{D})$ at $w \in \mathbb{C}$, defined as the analytic vanishing order of
`bcfZeroExtend f.1` at $w$. -/
noncomputable def hInftyZeroMult (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ℂ) : ℕ :=
  analyticOrderNatAt (bcfZeroExtend f.1) w

lemma hInftyZeroMult_def (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ℂ) :
    hInftyZeroMult f w = analyticOrderNatAt (bcfZeroExtend f.1) w := rfl

private lemma analyticAt_bcfZeroExtend (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ (bcfZeroExtend f.1) w :=
  (f.2.analyticOnNhd isOpen_ball) w hw

/-- Every nonzero $f \in H^\infty(\mathbb{D})$ has finite analytic order at every interior point
$w \in B(0, 1)$. -/
theorem analyticOrderAt_bcfZeroExtend_ne_top {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf : f ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (bcfZeroExtend f.1) w ≠ ⊤ := by
  intro htop
  have heq0 : EqOn (bcfZeroExtend f.1) 0 (ball (0 : ℂ) 1) :=
    (f.2.analyticOnNhd isOpen_ball).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hw (analyticOrderAt_eq_top.mp htop)
  refine hf (Subtype.ext <| BoundedContinuousFunction.ext fun z ↦ ?_)
  have hz := heq0 z.2; rwa [bcfZeroExtend_of_mem f.1 z.2] at hz

/-- For any nonzero $f \in H^\infty(\mathbb{D})$ and $w \in B(0, 1)$, the `ENat`-valued analytic
order of `bcfZeroExtend f.1` at $w$ equals `(hInftyZeroMult f w : ENat)`. -/
theorem analyticOrderAt_bcfZeroExtend_eq_hInftyZeroMult {f : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf : f ≠ 0) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (bcfZeroExtend f.1) w = (hInftyZeroMult f w : ENat) :=
  (Nat.cast_analyticOrderNatAt (analyticOrderAt_bcfZeroExtend_ne_top hf hw)).symm

/-- Outside the open unit disc $B(0, 1)$, `hInftyZeroMult f w` vanishes. -/
lemma hInftyZeroMult_of_notMem_ball (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∉ ball (0 : ℂ) 1) : hInftyZeroMult f w = 0 := by
  rw [hInftyZeroMult_def]
  by_cases hana : AnalyticAt ℂ (bcfZeroExtend f.1) w
  · obtain ⟨r, hr_pos, hr_ana⟩ := hana.exists_ball_analyticOnNhd
    have hw_ge : 1 ≤ ‖w‖ := not_lt.mp (mt mem_ball_zero_iff.mpr hw)
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw_ge
    let t : ℝ := 1 + r / (2 * ‖w‖)
    let z₁ : ℂ := (t : ℂ) * w
    have hz₁_ball : z₁ ∈ ball w r := by
      rw [mem_ball, dist_eq_norm]
      have hsub : z₁ - w = ((r / (2 * ‖w‖) : ℝ) : ℂ) * w := by
        dsimp only [z₁, t]; push_cast; ring
      rw [hsub, norm_mul, Complex.norm_of_nonneg (by positivity),
        div_mul_eq_mul_div, mul_div_mul_right r 2 hw_pos.ne']
      linarith
    have hz₁_out : z₁ ∈ (closedBall (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le]
      have hnorm : ‖z₁‖ = ‖w‖ + r / 2 := by
        dsimp only [z₁, t]; rw [norm_mul, Complex.norm_of_nonneg (by positivity)]
        field_simp [hw_pos.ne']
      linarith
    have hev_z₁ : bcfZeroExtend f.1 =ᶠ[𝓝 z₁] 0 :=
      eventually_of_mem ((isClosed_closedBall.isOpen_compl).mem_nhds hz₁_out) fun _ hz ↦
        bcfZeroExtend_of_notMem f.1 fun hzb ↦ hz (ball_subset_closedBall hzb)
    have heq0 : EqOn (bcfZeroExtend f.1) 0 (ball w r) :=
      hr_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball w r).isPreconnected hz₁_ball hev_z₁
    have hev_w : ∀ᶠ z in 𝓝 w, bcfZeroExtend f.1 z = 0 :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr_pos)) fun _ hz ↦ heq0 hz
    rw [analyticOrderNatAt, analyticOrderAt_eq_top.mpr hev_w]; rfl
  · exact analyticOrderNatAt_of_not_analyticAt hana

@[simp, grind =]
lemma hInftyZeroMult_zero (w : ℂ) : hInftyZeroMult 0 w = 0 := by
  rw [hInftyZeroMult_def]
  have h0 : bcfZeroExtend (0 : HInftyBanachAlg (ball (0 : ℂ) 1)).1 = 0 := by
    ext z; by_cases hz : z ∈ ball (0 : ℂ) 1
    · rw [bcfZeroExtend_of_mem _ hz]; rfl
    · exact bcfZeroExtend_of_notMem _ hz
  rw [h0, analyticOrderNatAt, analyticOrderAt_zero]; rfl

/-- For a nonzero $f \in H^\infty(\mathbb{D})$, `0 < hInftyZeroMult f w` if and only if
$w \in Z(f)$. -/
theorem hInftyZeroMult_pos_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : f ≠ 0) {w : ℂ} :
    0 < hInftyZeroMult f w ↔ w ∈ hInftyZeroSet f := by
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · rw [Nat.pos_iff_ne_zero, mem_hInftyZeroSet_iff, and_iff_right hw,
      ← Nat.cast_ne_zero (R := ENat), ← analyticOrderAt_bcfZeroExtend_eq_hInftyZeroMult hf hw]
    exact (analyticAt_bcfZeroExtend f hw).analyticOrderAt_ne_zero
  · simp [hInftyZeroMult_of_notMem_ball f hw, hw]

/-- For a nonzero $f \in H^\infty(\mathbb{D})$, `hInftyZeroMult f w = 0` if and only if
$w \notin Z(f)$. -/
theorem hInftyZeroMult_eq_zero_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : f ≠ 0) {w : ℂ} :
    hInftyZeroMult f w = 0 ↔ w ∉ hInftyZeroSet f := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, not_not, hInftyZeroMult_pos_iff hf]

@[simp, grind =]
lemma hInftyZeroMult_one (w : ℂ) : hInftyZeroMult 1 w = 0 := by
  rw [hInftyZeroMult_eq_zero_iff one_ne_zero, hInftyZeroSet_one]; exact notMem_empty w

/-- Every unit $u \in H^\infty(\mathbb{D})^\times$ has zero multiplicity everywhere. -/
lemma hInftyZeroMult_eq_zero_of_isUnit {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u)
    (w : ℂ) : hInftyZeroMult u w = 0 := by
  rw [hInftyZeroMult_eq_zero_iff hu.ne_zero, hInftyZeroSet_eq_empty_of_isUnit hu]
  exact notMem_empty w

/-- Zero multiplicity is additive on products of nonzero elements of $H^\infty(\mathbb{D})$. -/
theorem hInftyZeroMult_mul {f g : HInftyBanachAlg (ball (0 : ℂ) 1)}
    (hf : f ≠ 0) (hg : g ≠ 0) (w : ℂ) :
    hInftyZeroMult (f * g) w = hInftyZeroMult f w + hInftyZeroMult g w := by
  by_cases hw : w ∈ ball (0 : ℂ) 1
  · have hev : bcfZeroExtend (f * g).1 =ᶠ[𝓝 w] bcfZeroExtend f.1 * bcfZeroExtend g.1 :=
      eventually_of_mem (isOpen_ball.mem_nhds hw) fun _ hz ↦ bcfZeroExtend_mul_of_mem f g hz
    rw [hInftyZeroMult_def, hInftyZeroMult_def, hInftyZeroMult_def,
      analyticOrderNatAt, analyticOrderAt_congr hev, ← analyticOrderNatAt]
    exact analyticOrderNatAt_mul (analyticAt_bcfZeroExtend f hw) (analyticAt_bcfZeroExtend g hw)
      (analyticOrderAt_bcfZeroExtend_ne_top hf hw) (analyticOrderAt_bcfZeroExtend_ne_top hg hw)
  · simp [hInftyZeroMult_of_notMem_ball _ hw]

/-- Multiplying on the right by a unit in $H^\infty(\mathbb{D})$ preserves `hInftyZeroMult`
everywhere (including when $f = 0$). -/
theorem hInftyZeroMult_mul_of_isUnit_right (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u) (w : ℂ) :
    hInftyZeroMult (f * u) w = hInftyZeroMult f w := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [hInftyZeroMult_mul hf hu.ne_zero, hInftyZeroMult_eq_zero_of_isUnit hu, add_zero]

/-- Multiplying on the left by a unit in $H^\infty(\mathbb{D})$ preserves `hInftyZeroMult`
everywhere (including when $f = 0$). -/
theorem hInftyZeroMult_mul_of_isUnit_left {u : HInftyBanachAlg (ball (0 : ℂ) 1)} (hu : IsUnit u)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (w : ℂ) :
    hInftyZeroMult (u * f) w = hInftyZeroMult f w := by
  rw [mul_comm, hInftyZeroMult_mul_of_isUnit_right f hu]

/-- Zero multiplicity scales by $n$ under $n$-th powers in $H^\infty(\mathbb{D})$. -/
theorem hInftyZeroMult_pow (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (n : ℕ) (w : ℂ) :
    hInftyZeroMult (f ^ n) w = n * hInftyZeroMult f w := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne f 0 with rfl | hf
    · simp [zero_pow (Nat.succ_ne_zero k)]
    · rw [pow_succ, hInftyZeroMult_mul (pow_ne_zero k hf) hf, ih, Nat.succ_mul]

/-- Multiplying by an interior-nonvanishing factor $g \in H^\infty(\mathbb{D})$ preserves
`hInftyZeroMult f` everywhere. -/
lemma hInftyZeroMult_mul_of_forall_ne_zero (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    {g : HInftyBanachAlg (ball (0 : ℂ) 1)} (hg : ∀ z : ball (0 : ℂ) 1, g.1 z ≠ 0) (w : ℂ) :
    hInftyZeroMult (f * g) w = hInftyZeroMult f w := by
  have hg0 : g ≠ 0 := fun h ↦ hg ⟨0, mem_ball_self zero_lt_one⟩ (by rw [h]; rfl)
  have h0 : hInftyZeroMult g w = 0 := (hInftyZeroMult_eq_zero_iff hg0).mpr fun ⟨hw, h0⟩ ↦
    hg ⟨w, hw⟩ (by rwa [bcfZeroExtend_of_mem g.1 hw] at h0)
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · rw [hInftyZeroMult_mul hf hg0, h0, add_zero]

/-- **F. Riesz Blaschke factorization on $H^\infty(\mathbb{D})$**: every nonzero bounded
holomorphic function $f \in H^\infty(\mathbb{D})$ factors as $f = B g$ where $B$ is a Blaschke
element and $g \in H^\infty(\mathbb{D})$ never vanishes on $B(0, 1)$. -/
theorem exists_hInfty_blaschke_factorization {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : f ≠ 0) :
    ∃ B g : HInftyBanachAlg (ball (0 : ℂ) 1),
      IsBlaschkeElement B ∧ (∀ z : ball (0 : ℂ) 1, g.1 z ≠ 0) ∧ f = B * g := by
  obtain ⟨B, g, hB, hfg, hg, _, _⟩ := exists_blaschke_mul_nonvanishing hf
  exact ⟨B, g, hB, hg, hfg⟩

/-- Precomposing $\psi \in H^\infty(\mathbb{D})$ with a disc automorphism
$\varphi \in \mathrm{Aut}(\mathbb{D})$ shifts interior zero multiplicities by $\varphi$:
$\mathrm{mult}_{\psi \circ \varphi}(w) = \mathrm{mult}_\psi(\varphi(w))$ for all
$w \in B(0, 1)$. -/
theorem hInftyZeroMult_hInftyCompAut (φ : TauCeti.unitDiscAut)
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hInftyZeroMult (hInftyCompAut φ ψ) w = hInftyZeroMult ψ (discAutMap φ w) := by
  have hev : bcfZeroExtend (hInftyCompAut φ ψ).1 =ᶠ[𝓝 w] bcfZeroExtend ψ.1 ∘ discAutMap φ :=
    eventually_of_mem (isOpen_ball.mem_nhds hw) fun _ hz ↦ bcfZeroExtend_hInftyCompAut_of_mem φ ψ hz
  have hφ_ana : AnalyticAt ℂ (discAutMap φ) w :=
    analyticOnNhd_discAutMap_closedBall φ w (ball_subset_closedBall hw)
  have hφ_deriv : deriv (discAutMap φ) w ≠ 0 :=
    deriv_discAutMap_ne_zero_of_mem_closedBall φ (ball_subset_closedBall hw)
  rw [hInftyZeroMult_def, hInftyZeroMult_def, analyticOrderNatAt, analyticOrderAt_congr hev,
    analyticOrderAt_comp_of_deriv_ne_zero hφ_ana hφ_deriv, ← analyticOrderNatAt]

/-- Precomposing $\psi \in H^\infty(\mathbb{D})$ with $\varphi \in \mathrm{Aut}(\mathbb{D})$
satisfies $\mathrm{mult}_{\psi \circ \varphi}(w) = \mathrm{mult}_\psi(\varphi(w))$ at every zero
$w \in Z(\psi \circ \varphi)$. -/
theorem hInftyZeroMult_hInftyCompAut_of_mem_zeroSet (φ : TauCeti.unitDiscAut)
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∈ hInftyZeroSet (hInftyCompAut φ ψ)) :
    hInftyZeroMult (hInftyCompAut φ ψ) w = hInftyZeroMult ψ (discAutMap φ w) :=
  hInftyZeroMult_hInftyCompAut φ ψ (hInftyZeroSet_subset_ball _ hw)

/-- Analytic zero multiplicity of the linear coordinate factor $z - a$ at $w \in B(0, 1)$. -/
lemma hInftyZeroMult_coord_sub (a : ℂ) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hInftyZeroMult (hInftyCoord - algebraMap ℂ _ a) w = if w = a then 1 else 0 := by
  have hev : bcfZeroExtend (hInftyCoord - algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) a).1
      =ᶠ[𝓝 w] (· - a) := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    rw [bcfZeroExtend_of_mem _ hz]
    change hInftyCoord.1 ⟨z, hz⟩ - (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) a).1 ⟨z, hz⟩ =
      z - a
    simp [Algebra.algebraMap_eq_smul_one]
  rw [hInftyZeroMult_def, analyticOrderNatAt, analyticOrderAt_congr hev]
  by_cases hwa : w = a
  · subst hwa; simp
  · simp [hwa]

@[simp, grind =]
lemma hInftyZeroMult_hInftyCoord_zero : hInftyZeroMult hInftyCoord 0 = 1 := by
  simpa using hInftyZeroMult_coord_sub 0 (mem_ball_self zero_lt_one)

/-- Analytic self-map $z \mapsto z^2$ maps $B(0, 1)$ into $B(0, 1)$. -/
lemma mapsTo_sq_ball : MapsTo (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  intro z hz; rw [mem_ball_zero_iff] at hz ⊢; rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg z) hz (by norm_num)

/-- For $\psi(z) = z$ (`hInftyCoord`) and the non-automorphic self-map $\varphi(z) = z^2$,
zero-multiplicity invariance fails at $0$:
$\mathrm{mult}_{\psi \circ \varphi}(0) = 2 \ne 1 = \mathrm{mult}_\psi(\varphi(0))$. -/
theorem hInftyZeroMult_comp_sq_coord_zero_ne
    (hsq_diff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1))
    (hsq_maps : MapsTo (fun z : ℂ ↦ z ^ 2) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    hInftyZeroMult (hInftyCompHom hsq_diff hsq_maps hInftyCoord) 0 ≠
      hInftyZeroMult hInftyCoord ((fun z : ℂ ↦ z ^ 2) 0) := by
  have hcomp_eq : hInftyCompHom hsq_diff hsq_maps hInftyCoord = hInftyCoord ^ 2 := by
    apply Subtype.ext; ext z; rw [sq]
    change (hInftyCompHom hsq_diff hsq_maps hInftyCoord).1 z = hInftyCoord.1 z * hInftyCoord.1 z
    simp [sq]
  dsimp only
  rw [hcomp_eq, hInftyZeroMult_pow, zero_pow (by norm_num), hInftyZeroMult_hInftyCoord_zero]
  norm_num

end ZeroMultiplicityAndRiesz

/-! ### 3. Automorphisms of $\psi H^\infty$ and $\psi A(\mathbb{D})$ (Section 4) -/

section PrincipalAutomorphismCharacterization

private lemma exists_isUnit_of_principal_aut_aux {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℂ A] (S : NonUnitalSubalgebra ℂ A) (ψ : A)
    (hmem : ∀ f : A, f ∈ S ↔ ∃ g : A, f = ψ * g) (T : S ≃ₙₐ[ℂ] S) :
    ∃ g : A, IsUnit g ∧ (T ⟨ψ, (hmem ψ).mpr ⟨1, (mul_one ψ).symm⟩⟩ : A) = ψ * g := by
  by_cases hψ : ψ = 0
  · subst hψ; refine ⟨1, isUnit_one, ?_⟩
    have hp0 : (⟨0, (hmem 0).mpr ⟨1, (mul_one 0).symm⟩⟩ : S) = 0 := Subtype.ext rfl
    rw [hp0, map_zero, zero_mul]; rfl
  · let p : S := ⟨ψ, (hmem ψ).mpr ⟨1, (mul_one ψ).symm⟩⟩
    obtain ⟨g, hg⟩ := (hmem (T p : A)).mp (T p).2
    obtain ⟨g₁, hg₁⟩ := (hmem (T.symm p : A)).mp (T.symm p).2
    let q : S := ⟨ψ * (g₁ * g₁), (hmem _).mpr ⟨g₁ * g₁, rfl⟩⟩
    have hsymm_sq : T.symm (p * p) = p * q := by
      apply Subtype.ext; rw [map_mul]
      change (T.symm p : A) * (T.symm p : A) = ψ * (ψ * (g₁ * g₁)); rw [hg₁]; ring
    have hp_sq : p * p = T p * T q := by
      rw [← map_mul, ← hsymm_sq, NonUnitalAlgEquiv.apply_symm_apply]
    obtain ⟨g₂, hg₂⟩ := (hmem (T q : A)).mp (T q).2
    have hval : ψ * ψ = (ψ * ψ) * (g * g₂) := by
      calc ψ * ψ = ((p * p : S) : A) := rfl
        _ = ((T p * T q : S) : A) := congrArg Subtype.val hp_sq
        _ = (ψ * g) * (ψ * g₂) := by change (T p : A) * (T q : A) = _; rw [hg, hg₂]
        _ = (ψ * ψ) * (g * g₂) := by ring
    have hgg₂ : g * g₂ = 1 :=
      mul_left_cancel₀ (mul_ne_zero hψ hψ) (by rw [← hval, mul_one])
    exact ⟨g, .of_mul_eq_one g₂ hgg₂, hg⟩

private noncomputable def extendPrincipalSubalgebraAut {A : Type*} [CommRing A] [IsDomain A]
    [Algebra ℂ A] (S : NonUnitalSubalgebra ℂ A) {ψ : A} (hψ : ψ ≠ 0)
    (hmem : ∀ f : A, f ∈ S ↔ ∃ g : A, f = ψ * g) (T : S ≃ₙₐ[ℂ] S) :
    { E : A ≃ₐ[ℂ] A // ∀ x : S, E x.1 = (T x : A) } := by
  classical
  let p : S := ⟨ψ, (hmem ψ).mpr ⟨1, (mul_one ψ).symm⟩⟩
  let hex := exists_isUnit_of_principal_aut_aux S ψ hmem T
  let u₀ : Aˣ := hex.choose_spec.1.unit
  have hp_unit : (T p : A) = ψ * (u₀ : A) := hex.choose_spec.2
  have hTp_ne : (T p : A) ≠ 0 := hp_unit ▸ mul_ne_zero hψ u₀.ne_zero
  let mulPsi : A → S := fun k ↦ ⟨ψ * k, (hmem _).mpr ⟨k, rfl⟩⟩
  let divPsi : S → A := fun x ↦ ((hmem x.1).mp x.2).choose
  have hdiv_spec : ∀ x : S, ψ * divPsi x = x.1 := fun x ↦ ((hmem x.1).mp x.2).choose_spec.symm
  have hdiv_mul : ∀ k : A, divPsi (mulPsi k) = k := fun k ↦
    mul_left_cancel₀ hψ (hdiv_spec (mulPsi k))
  have hmul_div : ∀ x : S, mulPsi (divPsi x) = x := fun x ↦ Subtype.ext (hdiv_spec x)
  let toFun : A → A := fun f ↦ (↑u₀⁻¹ : A) * divPsi (T (mulPsi f))
  let invFun : A → A := fun g ↦ divPsi (T.symm (mulPsi ((u₀ : A) * g)))
  have hTp_mul : ∀ f : A, (T p : A) * toFun f = (T (mulPsi f) : A) := fun f ↦ by
    dsimp only [toFun]
    calc (T p : A) * ((↑u₀⁻¹ : A) * divPsi (T (mulPsi f)))
        = ((u₀ : A) * (↑u₀⁻¹ : A)) * (ψ * divPsi (T (mulPsi f))) := by rw [hp_unit]; ring
      _ = (T (mulPsi f) : A) := by rw [Units.mul_inv, one_mul, hdiv_spec]
  have hleft : Function.LeftInverse invFun toFun := fun f ↦ by
    dsimp only [invFun, toFun]
    have harg : mulPsi ((u₀ : A) * ((↑u₀⁻¹ : A) * divPsi (T (mulPsi f)))) = T (mulPsi f) := by
      apply Subtype.ext
      calc ψ * ((u₀ : A) * ((↑u₀⁻¹ : A) * divPsi (T (mulPsi f))))
          = ((u₀ : A) * (↑u₀⁻¹ : A)) * (ψ * divPsi (T (mulPsi f))) := by ring
        _ = (T (mulPsi f) : A) := by rw [Units.mul_inv, one_mul, hdiv_spec]
    rw [harg, NonUnitalAlgEquiv.symm_apply_apply, hdiv_mul]
  have hright : Function.RightInverse invFun toFun := fun g ↦ by
    dsimp only [invFun, toFun]
    rw [hmul_div, NonUnitalAlgEquiv.apply_symm_apply, hdiv_mul, ← mul_assoc,
      Units.inv_mul, one_mul]
  have hadd : ∀ f₁ f₂ : A, toFun (f₁ + f₂) = toFun f₁ + toFun f₂ := fun f₁ f₂ ↦ by
    apply mul_left_cancel₀ hTp_ne
    have hmul_add : mulPsi (f₁ + f₂) = mulPsi f₁ + mulPsi f₂ := Subtype.ext (mul_add ψ f₁ f₂)
    rw [mul_add, hTp_mul, hTp_mul, hTp_mul, hmul_add, map_add]; rfl
  have hmul : ∀ f₁ f₂ : A, toFun (f₁ * f₂) = toFun f₁ * toFun f₂ := fun f₁ f₂ ↦ by
    apply mul_left_cancel₀ (mul_ne_zero hTp_ne hTp_ne)
    have hrel : p * mulPsi (f₁ * f₂) = mulPsi f₁ * mulPsi f₂ :=
      Subtype.ext (by change ψ * (ψ * (f₁ * f₂)) = (ψ * f₁) * (ψ * f₂); ring)
    calc ((T p : A) * (T p : A)) * toFun (f₁ * f₂)
        = (T p : A) * (T (mulPsi (f₁ * f₂)) : A) := by rw [mul_assoc, hTp_mul]
      _ = (T (p * mulPsi (f₁ * f₂)) : A) := by rw [map_mul]; rfl
      _ = (T (mulPsi f₁ * mulPsi f₂) : A) := by rw [hrel]
      _ = (T (mulPsi f₁) : A) * (T (mulPsi f₂) : A) := by rw [map_mul]; rfl
      _ = ((T p : A) * toFun f₁) * ((T p : A) * toFun f₂) := by rw [← hTp_mul, ← hTp_mul]
      _ = ((T p : A) * (T p : A)) * (toFun f₁ * toFun f₂) := by ring
  have hsmul : ∀ (c : ℂ) (f : A), toFun (c • f) = c • toFun f := fun c f ↦ by
    apply mul_left_cancel₀ hTp_ne
    have hmul_smul : mulPsi (c • f) = c • mulPsi f := Subtype.ext (mul_smul_comm c ψ f)
    rw [mul_smul_comm, hTp_mul, hTp_mul, hmul_smul, map_smul]; rfl
  let E_na : A ≃ₙₐ[ℂ] A :=
    { toFun := toFun, invFun := invFun, left_inv := hleft, right_inv := hright,
      map_mul' := hmul, map_add' := hadd, map_smul' := hsmul }
  refine ⟨(toAlgEquivOfUnital E_na), fun x ↦ ?_⟩
  change toFun x.1 = (T x : A); apply mul_left_cancel₀ hTp_ne
  have hpx : mulPsi x.1 = p * x := Subtype.ext rfl
  rw [hTp_mul, hpx, map_mul]; rfl

private lemma bijOn_algEquiv_principal_of_exists_isUnit {A : Type*} [CommRing A] [Algebra ℂ A]
    (S : NonUnitalSubalgebra ℂ A) (ψ : A) (hmem : ∀ f : A, f ∈ S ↔ ∃ g : A, f = ψ * g)
    (C : A ≃ₐ[ℂ] A) (h : ∃ g : A, IsUnit g ∧ C ψ = ψ * g) : BijOn C S S := by
  rcases h with ⟨g, hg, hCψ⟩
  rw [bijOn_algEquiv_iff]
  refine ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (hmem f).mp hf
    rw [SetLike.mem_coe, hmem, map_mul, hCψ, mul_assoc]; exact ⟨g * C k, rfl⟩
  · obtain ⟨k, rfl⟩ := (hmem f).mp hf
    rcases (hg.map (C.symm : A →* A)) with ⟨u, hu⟩
    change (u : A) = C.symm g at hu
    have hsymm_ψ : C.symm ψ = ψ * (↑u⁻¹ : A) := by
      have h1 : ψ = C.symm (C ψ) := (C.symm_apply_apply ψ).symm
      rw [hCψ, map_mul, ← hu] at h1
      calc C.symm ψ = (C.symm ψ * (u : A)) * (↑u⁻¹ : A) := by
            rw [mul_assoc, Units.mul_inv, mul_one]
        _ = ψ * (↑u⁻¹ : A) := by rw [← h1]
    rw [SetLike.mem_coe, hmem, map_mul, hsymm_ψ, mul_assoc]; exact ⟨(↑u⁻¹ : A) * C.symm k, rfl⟩

/-- If $T$ is an algebra automorphism of $\psi H^\infty$, then $T(\psi) = \psi g$ for some
invertible element $g \in H^\infty(\mathbb{D})^\times$. -/
theorem exists_isUnit_of_hInftyPrincipalSubalgebra_aut (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ) :
    ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsUnit g ∧
      (T ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩ :
        HInftyBanachAlg (ball (0 : ℂ) 1)) = ψ * g :=
  exists_isUnit_of_principal_aut_aux (hInftyPrincipalSubalgebra ψ) ψ
    (fun _ ↦ mem_hInftyPrincipalSubalgebra_iff) T

/-- If $T$ is an algebra automorphism of $\psi A(\mathbb{D})$, then $T(\psi) = \psi g$ for some
invertible element $g \in A(\mathbb{D})^\times$. -/
theorem exists_isUnit_of_diskAlgebraPrincipalSubalgebra_aut (ψ : DiskAlgebra)
    (T : diskAlgebraPrincipalSubalgebra ψ ≃ₙₐ[ℂ] diskAlgebraPrincipalSubalgebra ψ) :
    ∃ g : DiskAlgebra, IsUnit g ∧
      (T ⟨ψ, self_mem_diskAlgebraPrincipalSubalgebra ψ⟩ : DiskAlgebra) = ψ * g :=
  exists_isUnit_of_principal_aut_aux (diskAlgebraPrincipalSubalgebra ψ) ψ
    (fun _ ↦ mem_diskAlgebraPrincipalSubalgebra_iff) T

/-- Non-converse witness to unit-multiple necessity on $\psi H^\infty$: for any nonzero
$\psi \in H^\infty(\mathbb{D})$, the bijective $\mathbb{C}$-linear map $f \mapsto 2 f$ on
$\psi H^\infty$ maps $\psi$ to $\psi \cdot 2$ with $2 \in H^\infty(\mathbb{D})^\times$, yet fails
to be a multiplicative algebra automorphism of $\psi H^\infty$. -/
theorem not_nonUnitalAlgEquiv_two_smul_hInftyPrincipalSubalgebra
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : ψ ≠ 0) :
    (∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsUnit g ∧
      (((2 : ℂ) • ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩ :
        hInftyPrincipalSubalgebra ψ) : HInftyBanachAlg (ball (0 : ℂ) 1)) = ψ * g) ∧
    Function.Bijective (fun f : hInftyPrincipalSubalgebra ψ ↦ (2 : ℂ) • f) ∧
    ¬ ∃ e : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ,
        ∀ f : hInftyPrincipalSubalgebra ψ, e f = (2 : ℂ) • f := by
  refine ⟨⟨algebraMap ℂ _ 2, (isUnit_iff_ne_zero.mpr two_ne_zero).map (algebraMap ℂ _), ?_⟩,
    ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨(2⁻¹ : ℂ) • y, by dsimp only; rw [← mul_smul]; norm_num⟩⟩, ?_⟩
  · change (2 : ℂ) • ψ = ψ * algebraMap ℂ _ 2
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  · dsimp only at hxy
    have h := congrArg ((2⁻¹ : ℂ) • ·) hxy
    simpa only [← mul_smul, inv_mul_cancel₀ (two_ne_zero' ℂ), one_smul] using h
  · rintro ⟨e, he⟩
    let p : hInftyPrincipalSubalgebra ψ := ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩
    have hmul : (e (p * p) : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        (e p : HInftyBanachAlg (ball (0 : ℂ) 1)) * (e p : HInftyBanachAlg (ball (0 : ℂ) 1)) :=
      congrArg Subtype.val (map_mul e p p)
    rw [he (p * p), he p] at hmul
    change (2 : ℂ) • (ψ * ψ) = ((2 : ℂ) • ψ) * ((2 : ℂ) • ψ) at hmul
    rw [smul_mul_smul_comm, show (2 : ℂ) * 2 = 4 by norm_num] at hmul
    have hsub : ((4 : ℂ) - 2) • (ψ * ψ) = 0 := by rw [sub_smul, ← hmul, sub_self]
    norm_num at hsub
    exact hψ hsub

/-- If $\varphi \in \mathrm{Aut}(\mathbb{D})$ satisfies $\psi \circ \varphi = \psi g$ for some
unit $g \in H^\infty(\mathbb{D})^\times$, then the composition operator $C_\varphi$ maps
$\psi H^\infty$ bijectively onto itself. -/
theorem bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) (φ : TauCeti.unitDiscAut)
    (h : ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsUnit g ∧ hInftyCompAut φ ψ = ψ * g) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) :=
  bijOn_algEquiv_principal_of_exists_isUnit (hInftyPrincipalSubalgebra ψ) ψ
    (fun _ ↦ mem_hInftyPrincipalSubalgebra_iff) (hInftyCompAut φ) h

/-- If $\varphi \in \mathrm{Aut}(\mathbb{D})$ satisfies $\psi \circ \varphi = \psi g$ for some
unit $g \in A(\mathbb{D})^\times$, then the composition operator $C_\varphi$ maps
$\psi A(\mathbb{D})$ bijectively onto itself. -/
theorem bijOn_diskAlgebraCompAut_diskAlgebraPrincipalSubalgebra_of_exists_isUnit
    (ψ : DiskAlgebra) (φ : TauCeti.unitDiscAut)
    (h : ∃ g : DiskAlgebra, IsUnit g ∧ diskAlgebraCompAut φ ψ = ψ * g) :
    BijOn (diskAlgebraCompAut φ) (diskAlgebraPrincipalSubalgebra ψ)
      (diskAlgebraPrincipalSubalgebra ψ) :=
  bijOn_algEquiv_principal_of_exists_isUnit (diskAlgebraPrincipalSubalgebra ψ) ψ
    (fun _ ↦ mem_diskAlgebraPrincipalSubalgebra_iff) (diskAlgebraCompAut φ) h

/-- For any $\psi \in H^\infty(\mathbb{D})$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, the
composition operator $C_\varphi$ restricts to an automorphism of $\psi H^\infty$ if and only if
$\psi \circ \varphi = \psi g$ for some unit $g \in H^\infty(\mathbb{D})^\times$. -/
theorem bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) ↔
      ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsUnit g ∧ hInftyCompAut φ ψ = ψ * g :=
  ⟨fun hC ↦ exists_isUnit_of_hInftyPrincipalSubalgebra_aut ψ
      (equivOfBijOn hC),
    bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit ψ φ⟩

/-- Every algebra automorphism $T$ of $\psi H^\infty$ agrees on $\psi H^\infty$ with $C_\varphi$
for some disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ satisfying
$\psi \circ \varphi = \psi g$ with $g \in H^\infty(\mathbb{D})^\times$. -/
theorem exists_discAut_of_hInftyPrincipalSubalgebra_aut (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ) :
    ∃ φ : TauCeti.unitDiscAut,
      (∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsUnit g ∧ hInftyCompAut φ ψ = ψ * g) ∧
        ∀ f : hInftyPrincipalSubalgebra ψ,
          (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := by
  by_cases hψ : ψ = 0
  · subst hψ; refine ⟨1, ⟨1, isUnit_one, by simp⟩, fun f ↦ ?_⟩
    obtain ⟨g, hg⟩ := f.2; rw [zero_mul] at hg
    have hf0 : f = 0 := Subtype.ext hg; rw [hf0, map_zero]; simp
  · let E := extendPrincipalSubalgebraAut (hInftyPrincipalSubalgebra ψ) hψ
      (fun _ ↦ mem_hInftyPrincipalSubalgebra_iff) T
    obtain ⟨φ, hφ, _⟩ := existsUnique_discAut_of_hInfty_aut E.1
    obtain ⟨g, hg, hTψ⟩ := exists_isUnit_of_hInftyPrincipalSubalgebra_aut ψ T
    have happ : ∀ f : hInftyPrincipalSubalgebra ψ,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := fun f ↦ by
      rw [← E.2 f, hφ]
    exact ⟨φ, ⟨g, hg, by rw [← happ ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩, hTψ]⟩, happ⟩

private lemma map_coord_eq_of_eq_on_principal {A F₁ F₂ : Type*} [CommRing A] [IsDomain A]
    [FunLike F₁ A A] [MulHomClass F₁ A A] [FunLike F₂ A A] [MulHomClass F₂ A A]
    {ψ z₀ : A} {C₁ : F₁} {C₂ : F₂} (hC₂ψ : C₂ ψ ≠ 0)
    (h1 : C₁ ψ = C₂ ψ) (h2 : C₁ (ψ * z₀) = C₂ (ψ * z₀)) : C₁ z₀ = C₂ z₀ := by
  rw [map_mul, map_mul, h1] at h2
  exact mul_left_cancel₀ hC₂ψ h2

/-- When $\psi \ne 0$ in $H^\infty(\mathbb{D})$, every algebra automorphism $T$ of $\psi H^\infty$
is induced by a unique disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : ψ ≠ 0)
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ) :
    ∃! φ : TauCeti.unitDiscAut,
      ∀ f : hInftyPrincipalSubalgebra ψ,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := by
  obtain ⟨φ, -, hφ⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut ψ T
  refine ⟨φ, hφ, fun η hη ↦ discAutMap_eqOn_ball_iff.mp fun z hz ↦ ?_⟩
  have hφψ_ne : hInftyCompAut φ ψ ≠ 0 :=
    fun h0 ↦ hψ ((hInftyCompAut φ).injective (h0.trans (map_zero _).symm))
  have hcoord := map_coord_eq_of_eq_on_principal hφψ_ne
    ((hη ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩).symm.trans
      (hφ ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩))
    ((hη ⟨ψ * hInftyCoord, mul_mem_hInftyPrincipalSubalgebra ψ hInftyCoord⟩).symm.trans
      (hφ ⟨ψ * hInftyCoord, mul_mem_hInftyPrincipalSubalgebra ψ hInftyCoord⟩))
  simpa only [coe_hInftyCompAut_apply, coe_hInftyCoord_apply] using
    congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ F.1 ⟨z, hz⟩) hcoord

/-- **Characterization of automorphisms of $\psi H^\infty$**: a self-map
$T : \psi H^\infty \to \psi H^\infty$ is an algebra automorphism of $\psi H^\infty$ if and only if
there exists $\varphi \in \mathrm{Aut}(\mathbb{D})$ such that $\psi \circ \varphi = \psi g$ for
some invertible element $g \in H^\infty(\mathbb{D})^\times$ and $T(f) = f \circ \varphi$ for all
$f \in \psi H^\infty$. -/
theorem exists_nonUnitalAlgEquiv_hInftyPrincipalSubalgebra_eq_iff
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ → hInftyPrincipalSubalgebra ψ) :
    (∃ e : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ, ⇑e = T) ↔
      ∃ φ : TauCeti.unitDiscAut,
        (∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsUnit g ∧ hInftyCompAut φ ψ = ψ * g) ∧
          ∀ f : hInftyPrincipalSubalgebra ψ,
            (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) = hInftyCompAut φ f.1 := by
  refine ⟨fun ⟨e, h⟩ ↦ h ▸ exists_discAut_of_hInftyPrincipalSubalgebra_aut ψ e, ?_⟩
  rintro ⟨φ, hunit, hT⟩
  have hBij := bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_of_exists_isUnit ψ φ hunit
  refine ⟨equivOfBijOn hBij, funext fun f ↦ Subtype.ext ?_⟩
  rw [coe_equivOfBijOn_apply, hT f]

/-- If $\psi \ne 0$ in $H^\infty(\mathbb{D})$ and an analytic self-map
$\varphi : B(0, 1) \to B(0, 1)$ induces a composition operator mapping $\psi H^\infty$ bijectively
onto itself, then $\varphi$ agrees on $B(0, 1)$ with a unique disc automorphism
$\eta \in \mathrm{Aut}(\mathbb{D})$. -/
theorem existsUnique_discAut_of_bijOn_hInftyCompHom_principal
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} (hψ : ψ ≠ 0) {φ : ℂ → ℂ}
    (hφ : DifferentiableOn ℂ φ (ball (0 : ℂ) 1))
    (hm : MapsTo φ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    (hBij : BijOn (hInftyCompHom hφ hm) (hInftyPrincipalSubalgebra ψ)
      (hInftyPrincipalSubalgebra ψ)) :
    ∃! η : TauCeti.unitDiscAut, EqOn φ (discAutMap η) (ball (0 : ℂ) 1) := by
  obtain ⟨η, hη, _⟩ := existsUnique_discAut_of_hInftyPrincipalSubalgebra_aut hψ
    (equivOfBijOn hBij)
  have hηψ_ne : hInftyCompAut η ψ ≠ 0 :=
    fun h0 ↦ hψ ((hInftyCompAut η).injective (h0.trans (map_zero _).symm))
  have hcoord := map_coord_eq_of_eq_on_principal hηψ_ne
    (hη ⟨ψ, self_mem_hInftyPrincipalSubalgebra ψ⟩)
    (hη ⟨ψ * hInftyCoord, mul_mem_hInftyPrincipalSubalgebra ψ hInftyCoord⟩)
  have heq : EqOn φ (discAutMap η) (ball (0 : ℂ) 1) := fun z hz ↦ by
    simpa only [coe_hInftyCompHom_apply, coe_hInftyCompAut_apply, coe_hInftyCoord_apply] using
      congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ F.1 ⟨z, hz⟩) hcoord
  exact ⟨η, heq, fun η' hη' ↦ discAutMap_eqOn_ball_iff.mp (hη'.symm.trans heq)⟩

/-- Every algebra automorphism of $\psi H^\infty$ is automatically an isometry with respect to the
supremum norm. -/
theorem norm_hInftyPrincipalSubalgebra_aut (ψ : HInftyBanachAlg (ball (0 : ℂ) 1))
    (T : hInftyPrincipalSubalgebra ψ ≃ₙₐ[ℂ] hInftyPrincipalSubalgebra ψ)
    (f : hInftyPrincipalSubalgebra ψ) : ‖T f‖ = ‖f‖ := by
  obtain ⟨φ, -, hφ⟩ := exists_discAut_of_hInftyPrincipalSubalgebra_aut ψ T
  change ‖(T f : HInftyBanachAlg (ball (0 : ℂ) 1))‖ = ‖(f : HInftyBanachAlg (ball (0 : ℂ) 1))‖
  rw [hφ f, norm_hInftyCompAut]

/-! #### Counterparts on the disc algebra $\psi A(\mathbb{D})$ (Corollary 4.5) -/

/-- For any $\psi \in A(\mathbb{D})$ and $\varphi \in \mathrm{Aut}(\mathbb{D})$, the composition
operator $C_\varphi$ restricts to an automorphism of $\psi A(\mathbb{D})$ if and only if
$\psi \circ \varphi = \psi g$ for some unit $g \in A(\mathbb{D})^\times$. -/
theorem bijOn_diskAlgebraCompAut_diskAlgebraPrincipalSubalgebra_iff
    (ψ : DiskAlgebra) (φ : TauCeti.unitDiscAut) :
    BijOn (diskAlgebraCompAut φ) (diskAlgebraPrincipalSubalgebra ψ)
      (diskAlgebraPrincipalSubalgebra ψ) ↔
      ∃ g : DiskAlgebra, IsUnit g ∧ diskAlgebraCompAut φ ψ = ψ * g :=
  ⟨fun hC ↦ exists_isUnit_of_diskAlgebraPrincipalSubalgebra_aut ψ
      (equivOfBijOn hC),
    bijOn_diskAlgebraCompAut_diskAlgebraPrincipalSubalgebra_of_exists_isUnit ψ φ⟩

/-- Every algebra automorphism $T$ of $\psi A(\mathbb{D})$ agrees on $\psi A(\mathbb{D})$ with
$C_\varphi$ for some disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$ satisfying
$\psi \circ \varphi = \psi g$ with $g \in A(\mathbb{D})^\times$. -/
theorem exists_discAut_of_diskAlgebraPrincipalSubalgebra_aut (ψ : DiskAlgebra)
    (T : diskAlgebraPrincipalSubalgebra ψ ≃ₙₐ[ℂ] diskAlgebraPrincipalSubalgebra ψ) :
    ∃ φ : TauCeti.unitDiscAut,
      (∃ g : DiskAlgebra, IsUnit g ∧ diskAlgebraCompAut φ ψ = ψ * g) ∧
        ∀ f : diskAlgebraPrincipalSubalgebra ψ,
          (T f : DiskAlgebra) = diskAlgebraCompAut φ f.1 := by
  by_cases hψ : ψ = 0
  · subst hψ; refine ⟨1, ⟨1, isUnit_one, by simp⟩, fun f ↦ ?_⟩
    obtain ⟨g, hg⟩ := f.2; rw [zero_mul] at hg
    have hf0 : f = 0 := Subtype.ext hg; rw [hf0, map_zero]; simp
  · let E := extendPrincipalSubalgebraAut (diskAlgebraPrincipalSubalgebra ψ) hψ
      (fun _ ↦ mem_diskAlgebraPrincipalSubalgebra_iff) T
    obtain ⟨φ, hφ, _⟩ := existsUnique_discAut_of_diskAlgebra_aut E.1
    obtain ⟨g, hg, hTψ⟩ := exists_isUnit_of_diskAlgebraPrincipalSubalgebra_aut ψ T
    have happ : ∀ f : diskAlgebraPrincipalSubalgebra ψ,
        (T f : DiskAlgebra) = diskAlgebraCompAut φ f.1 := fun f ↦ by
      rw [← E.2 f, hφ]
    exact ⟨φ, ⟨g, hg, by rw [← happ ⟨ψ, self_mem_diskAlgebraPrincipalSubalgebra ψ⟩, hTψ]⟩, happ⟩

/-- When $\psi \ne 0$ in $A(\mathbb{D})$, every algebra automorphism $T$ of $\psi A(\mathbb{D})$
is induced by a unique disc automorphism $\varphi \in \mathrm{Aut}(\mathbb{D})$. -/
theorem existsUnique_discAut_of_diskAlgebraPrincipalSubalgebra_aut {ψ : DiskAlgebra} (hψ : ψ ≠ 0)
    (T : diskAlgebraPrincipalSubalgebra ψ ≃ₙₐ[ℂ] diskAlgebraPrincipalSubalgebra ψ) :
    ∃! φ : TauCeti.unitDiscAut,
      ∀ f : diskAlgebraPrincipalSubalgebra ψ,
        (T f : DiskAlgebra) = diskAlgebraCompAut φ f.1 := by
  obtain ⟨φ, -, hφ⟩ := exists_discAut_of_diskAlgebraPrincipalSubalgebra_aut ψ T
  refine ⟨φ, hφ, fun η hη ↦ discAutMap_eqOn_closedBall_iff.mp fun z hz ↦ ?_⟩
  have hφψ_ne : diskAlgebraCompAut φ ψ ≠ 0 :=
    fun h0 ↦ hψ ((diskAlgebraCompAut φ).injective (h0.trans (map_zero _).symm))
  have hcoord := map_coord_eq_of_eq_on_principal hφψ_ne
    ((hη ⟨ψ, self_mem_diskAlgebraPrincipalSubalgebra ψ⟩).symm.trans
      (hφ ⟨ψ, self_mem_diskAlgebraPrincipalSubalgebra ψ⟩))
    ((hη ⟨ψ * diskCoord, mul_mem_diskAlgebraPrincipalSubalgebra ψ diskCoord⟩).symm.trans
      (hφ ⟨ψ * diskCoord, mul_mem_diskAlgebraPrincipalSubalgebra ψ diskCoord⟩))
  simpa only [coe_diskAlgebraCompAut_apply, coe_diskCoord_apply] using
    congrArg (fun F : DiskAlgebra ↦ F.1 ⟨z, hz⟩) hcoord

/-- **Characterization of automorphisms of $\psi A(\mathbb{D})$**: a self-map
$T : \psi A(\mathbb{D}) \to \psi A(\mathbb{D})$ is an algebra automorphism of $\psi A(\mathbb{D})$
if and only if there exists $\varphi \in \mathrm{Aut}(\mathbb{D})$ such that
$\psi \circ \varphi = \psi g$ for some invertible element $g \in A(\mathbb{D})^\times$ and
$T(f) = f \circ \varphi$ for all $f \in \psi A(\mathbb{D})$. -/
theorem exists_nonUnitalAlgEquiv_diskAlgebraPrincipalSubalgebra_eq_iff (ψ : DiskAlgebra)
    (T : diskAlgebraPrincipalSubalgebra ψ → diskAlgebraPrincipalSubalgebra ψ) :
    (∃ e : diskAlgebraPrincipalSubalgebra ψ ≃ₙₐ[ℂ] diskAlgebraPrincipalSubalgebra ψ, ⇑e = T) ↔
      ∃ φ : TauCeti.unitDiscAut,
        (∃ g : DiskAlgebra, IsUnit g ∧ diskAlgebraCompAut φ ψ = ψ * g) ∧
          ∀ f : diskAlgebraPrincipalSubalgebra ψ,
            (T f : DiskAlgebra) = diskAlgebraCompAut φ f.1 := by
  refine ⟨fun ⟨e, h⟩ ↦ h ▸ exists_discAut_of_diskAlgebraPrincipalSubalgebra_aut ψ e, ?_⟩
  rintro ⟨φ, hunit, hT⟩
  have hBij := bijOn_diskAlgebraCompAut_diskAlgebraPrincipalSubalgebra_of_exists_isUnit ψ φ hunit
  refine ⟨equivOfBijOn hBij, funext fun f ↦ Subtype.ext ?_⟩
  rw [coe_equivOfBijOn_apply, hT f]

/-- Every algebra automorphism of $\psi A(\mathbb{D})$ is automatically an isometry with respect to
the supremum norm. -/
theorem norm_diskAlgebraPrincipalSubalgebra_aut (ψ : DiskAlgebra)
    (T : diskAlgebraPrincipalSubalgebra ψ ≃ₙₐ[ℂ] diskAlgebraPrincipalSubalgebra ψ)
    (f : diskAlgebraPrincipalSubalgebra ψ) : ‖T f‖ = ‖f‖ := by
  obtain ⟨φ, -, hφ⟩ := exists_discAut_of_diskAlgebraPrincipalSubalgebra_aut ψ T
  change ‖(T f : DiskAlgebra)‖ = ‖(f : DiskAlgebra)‖
  rw [hφ f, norm_diskAlgebraCompAut]

/-- If $C_\varphi$ ($\varphi \in \mathrm{Aut}(\mathbb{D})$) restricts to an automorphism of
$\psi H^\infty$, then $\mathrm{mult}_\psi(\varphi(w)) = \mathrm{mult}_\psi(w)$ for every
$w \in B(0, 1)$. -/
theorem hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} {φ : TauCeti.unitDiscAut}
    (h : BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ))
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    hInftyZeroMult ψ (discAutMap φ w) = hInftyZeroMult ψ w := by
  obtain ⟨g, hg, hψφ⟩ := (bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff ψ φ).mp h
  rw [← hInftyZeroMult_hInftyCompAut φ ψ hw, hψφ, hInftyZeroMult_mul_of_isUnit_right ψ hg]

/-- If $C_\varphi$ ($\varphi \in \mathrm{Aut}(\mathbb{D})$) restricts to an automorphism of
$\psi H^\infty$, then $\mathrm{mult}_\psi(\varphi(w)) = \mathrm{mult}_\psi(w)$ for every zero
$w \in Z(\psi)$. -/
theorem hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal_of_mem_zeroSet
    {ψ : HInftyBanachAlg (ball (0 : ℂ) 1)} {φ : TauCeti.unitDiscAut}
    (h : BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ))
    {w : ℂ} (hw : w ∈ hInftyZeroSet ψ) :
    hInftyZeroMult ψ (discAutMap φ w) = hInftyZeroMult ψ w :=
  hInftyZeroMult_eq_of_bijOn_hInftyCompAut_principal h (hInftyZeroSet_subset_ball ψ hw)

end PrincipalAutomorphismCharacterization

/-! ### 4. Conjugation invariance (Remark 6.3) and closed-disc Möbius division (Lemma 5.2) -/

section ConjugationAndClosedDiscDivision

private lemma exists_isUnit_eq_mul_algEquiv_iff {A : Type*} [CommRing A] [Algebra ℂ A]
    (E : A ≃ₐ[ℂ] A) (x y : A) :
    (∃ g : A, IsUnit g ∧ x = y * g) ↔ (∃ g : A, IsUnit g ∧ E x = E y * g) :=
  ⟨fun ⟨g, hg, h⟩ ↦ ⟨E g, hg.map (E : A →* A), by rw [h, map_mul]⟩,
    fun ⟨g, hg, h⟩ ↦ ⟨E.symm g, hg.map (E.symm : A →* A),
      E.injective (by rw [h, map_mul, E.apply_symm_apply])⟩⟩

/-- Conjugation invariance of composition automorphisms on principal subalgebras of
$H^\infty(\mathbb{D})$: for $\varphi, \eta \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to
an automorphism of $\psi H^\infty$ if and only if $C_{\eta^{-1} \circ \varphi \circ \eta}$
restricts to an automorphism of $(\psi \circ \eta) H^\infty$. -/
theorem bijOn_hInftyCompAut_conj_iff
    (ψ : HInftyBanachAlg (ball (0 : ℂ) 1)) (φ η : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyPrincipalSubalgebra ψ) (hInftyPrincipalSubalgebra ψ) ↔
      BijOn (hInftyCompAut (η⁻¹ * φ * η))
        (hInftyPrincipalSubalgebra (hInftyCompAut η ψ))
        (hInftyPrincipalSubalgebra (hInftyCompAut η ψ)) := by
  rw [bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff,
    bijOn_hInftyCompAut_hInftyPrincipalSubalgebra_iff, ← hInftyCompAut_mul_apply,
    show η * (η⁻¹ * φ * η) = φ * η by group, hInftyCompAut_mul_apply]
  exact exists_isUnit_eq_mul_algEquiv_iff (hInftyCompAut η) (hInftyCompAut φ ψ) ψ

/-- Conjugation invariance of composition automorphisms on principal subalgebras of
$A(\mathbb{D})$: for $\varphi, \eta \in \mathrm{Aut}(\mathbb{D})$, $C_\varphi$ restricts to an
automorphism of $\psi A(\mathbb{D})$ if and only if $C_{\eta^{-1} \circ \varphi \circ \eta}$
restricts to an automorphism of $(\psi \circ \eta) A(\mathbb{D})$. -/
theorem bijOn_diskAlgebraCompAut_conj_iff (ψ : DiskAlgebra) (φ η : TauCeti.unitDiscAut) :
    BijOn (diskAlgebraCompAut φ) (diskAlgebraPrincipalSubalgebra ψ)
      (diskAlgebraPrincipalSubalgebra ψ) ↔
      BijOn (diskAlgebraCompAut (η⁻¹ * φ * η))
        (diskAlgebraPrincipalSubalgebra (diskAlgebraCompAut η ψ))
        (diskAlgebraPrincipalSubalgebra (diskAlgebraCompAut η ψ)) := by
  rw [bijOn_diskAlgebraCompAut_diskAlgebraPrincipalSubalgebra_iff,
    bijOn_diskAlgebraCompAut_diskAlgebraPrincipalSubalgebra_iff, ← diskAlgebraCompAut_mul_apply,
    show η * (η⁻¹ * φ * η) = φ * η by group, diskAlgebraCompAut_mul_apply]
  exact exists_isUnit_eq_mul_algEquiv_iff (diskAlgebraCompAut η) (diskAlgebraCompAut φ ψ) ψ

/-- Restriction of `diskCoord` from $A(\mathbb{D})$ to $H^\infty(\mathbb{D})$ equals
`hInftyCoord`. -/
lemma diskAlgebraToHInfty_diskCoord : diskAlgebraToHInfty diskCoord = hInftyCoord := by
  apply Subtype.ext; ext z; simp

/-- Closed-disc linear-factor division for a disc automorphism in $A(\mathbb{D})$: if
$\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $a \in \overline{B(0, 1)}$ to $b$, then
$\varphi(z) - b = (z - a) g(z)$ in $A(\mathbb{D})$ for some unit $g \in A(\mathbb{D})^\times$. -/
theorem exists_isUnit_diskAlgebra_comp_coord_sub (φ : TauCeti.unitDiscAut) {a b : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (hab : discAutMap φ a = b) :
    ∃ g : DiskAlgebra, IsUnit g ∧
      diskAlgebraCompAut φ diskCoord - algebraMap ℂ _ b = (diskCoord - algebraMap ℂ _ a) * g := by
  subst hab; let p := TauCeti.unitDiscAutEquivProd φ
  let u : ℂ := (p.1 : ℂ); let c : ℂ := (p.2 : ℂ)
  have hden_a : 1 - starRingEnd ℂ c * a ≠ 0 :=
    TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp ha) p.2.norm_lt_one
  have hnum_c : 1 - starRingEnd ℂ c * c ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_unitDisc p.2 p.2
  let da : ℂ := 1 - starRingEnd ℂ c * a
  let κ : ℂ := u * (1 - starRingEnd ℂ c * c) / da
  have hκ_ne : κ ≠ 0 := div_ne_zero (mul_ne_zero p.1.coe_ne_zero hnum_c) hden_a
  let D : DiskAlgebra := 1 - algebraMap ℂ DiskAlgebra (starRingEnd ℂ c) * diskCoord
  have hD_eval : ∀ z : closedBall (0 : ℂ) 1, D.1 z = 1 - starRingEnd ℂ c * z.1 := fun z ↦ by
    change (1 - algebraMap ℂ DiskAlgebra (starRingEnd ℂ c) * diskCoord).1 z = _
    simp [Algebra.algebraMap_eq_smul_one]
  have hD_unit : IsUnit D := isUnit_diskAlgebra_iff.mpr fun z ↦ by
    rw [hD_eval z]
    exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
      (mem_closedBall_zero_iff.mp z.2) p.2.norm_lt_one
  rcases hD_unit with ⟨uD, huD⟩
  let g : DiskAlgebra := algebraMap ℂ DiskAlgebra κ * (↑uD⁻¹ : DiskAlgebra)
  have hg_unit : IsUnit g :=
    ((isUnit_iff_ne_zero.mpr hκ_ne).map (algebraMap ℂ DiskAlgebra)).mul uD⁻¹.isUnit
  refine ⟨g, hg_unit, Subtype.ext <| ContinuousMap.ext fun z ↦ ?_⟩
  let dz : ℂ := 1 - starRingEnd ℂ c * z.1
  have hden_z : dz ≠ 0 := TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
    (mem_closedBall_zero_iff.mp z.2) p.2.norm_lt_one
  have huD_val : (↑uD⁻¹ : DiskAlgebra).1 z = dz⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [show dz = D.1 z from (hD_eval z).symm, ← huD]
    exact congrArg (fun F : DiskAlgebra ↦ F.1 z) (Units.inv_mul uD)
  have hlhs : (diskAlgebraCompAut φ diskCoord - algebraMap ℂ DiskAlgebra (discAutMap φ a)).1 z =
      discAutMap φ z.1 - discAutMap φ a := by simp [Algebra.algebraMap_eq_smul_one]
  have hrhs : ((diskCoord - algebraMap ℂ DiskAlgebra a) * g).1 z = (z.1 - a) * (κ * dz⁻¹) := by
    change ((diskCoord - algebraMap ℂ DiskAlgebra a).1 z) *
      ((algebraMap ℂ DiskAlgebra κ).1 z * (↑uD⁻¹ : DiskAlgebra).1 z) = _
    rw [huD_val]; simp [Algebra.algebraMap_eq_smul_one]
  rw [hlhs, hrhs]
  change u * ((z.1 - c) / dz) - u * ((a - c) / da) =
    (z.1 - a) * ((u * (1 - starRingEnd ℂ c * c) / da) * dz⁻¹)
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  apply mul_right_cancel₀ hden_z; apply mul_right_cancel₀ (hden_a : da ≠ 0)
  calc _ = u * (z.1 - c) * (dz⁻¹ * dz) * da - u * (a - c) * (da⁻¹ * da) * dz := by ring
    _ = (z.1 - a) * (u * (1 - starRingEnd ℂ c * c)) := by
          rw [inv_mul_cancel₀ hden_z, inv_mul_cancel₀ hden_a]; dsimp only [da, dz]; ring
    _ = (z.1 - a) * (u * (1 - starRingEnd ℂ c * c) * (da⁻¹ * da) * (dz⁻¹ * dz)) := by
          rw [inv_mul_cancel₀ hden_a, inv_mul_cancel₀ hden_z]; ring
    _ = _ := by ring

/-- Closed-disc linear-factor division for a disc automorphism in $H^\infty(\mathbb{D})$: if
$\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $a \in \overline{B(0, 1)}$ to $b$, then
$\varphi(z) - b = (z - a) g(z)$ in $H^\infty(\mathbb{D})$ for some unit
$g \in H^\infty(\mathbb{D})^\times$. -/
theorem exists_isUnit_hInfty_comp_coord_sub (φ : TauCeti.unitDiscAut) {a b : ℂ}
    (ha : a ∈ closedBall (0 : ℂ) 1) (hab : discAutMap φ a = b) :
    ∃ g : HInftyBanachAlg (ball (0 : ℂ) 1), IsUnit g ∧
      hInftyCompAut φ hInftyCoord - algebraMap ℂ _ b = (hInftyCoord - algebraMap ℂ _ a) * g := by
  obtain ⟨g₀, hg₀, hEq⟩ := exists_isUnit_diskAlgebra_comp_coord_sub φ ha hab
  refine ⟨diskAlgebraToHInfty g₀, hg₀.map diskAlgebraToHInfty.toRingHom.toMonoidHom, ?_⟩
  simpa only [map_sub, map_mul, AlgHom.commutes, diskAlgebraToHInfty_diskAlgebraCompAut,
    diskAlgebraToHInfty_diskCoord] using congrArg diskAlgebraToHInfty hEq

end ConjugationAndClosedDiscDivision

end Papers.arxiv_2412_03245
