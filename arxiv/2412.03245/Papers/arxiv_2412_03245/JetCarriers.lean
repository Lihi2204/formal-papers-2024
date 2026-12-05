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

/-!
# Jet-Vanishing and Higher-Derivative Subalgebra Carriers and Taylor Decompositions

This module formalizes the evaluation, derivative-vanishing, and higher-order jet subalgebras of
$H^\infty(\mathbb{D})$ and $A(\mathbb{D})$ along with their direct-sum Taylor decompositions from
Section 2 of Behera, Maurya, and Muthukumar (`arXiv:2412.03245v2`):

1. **Jet and higher-derivative subalgebras**:
   - $\mathcal{A}_a = \{f \in H^\infty(\mathbb{D}) : f(a) = 0\}$ (`hInftyEvalZeroSubalgebra`),
   - $\mathcal{B}_a = \{f \in H^\infty(\mathbb{D}) : f'(a) = 0\}$
     (`hInftyDerivZeroSubalgebra`),
   - $\mathcal{A}_a^n = \{f \in H^\infty(\mathbb{D}) : \forall k < n,\, f^{(k)}(a) = 0\}$
     (`hInftyJetVanishingSubalgebra`), identified with $(z - a)^n H^\infty$,
   - $\mathcal{B}_a^n = \{f \in H^\infty(\mathbb{D}) :
     \forall k \in [1, n],\, f^{(k)}(a) = 0\}$ (`hInftyHigherDerivZeroSubalgebra`),
   - $\tilde{\mathcal{A}}_a^n \subseteq A(\mathbb{D})$ and
     $\tilde{\mathcal{B}}_a^n \subseteq A(\mathbb{D})$
     (`diskAlgebraJetVanishingSubalgebra`, `diskAlgebraHigherDerivZeroSubalgebra`).
2. **Direct-sum Taylor decompositions**: internal complements and unique decompositions
   $H^\infty(\mathbb{D}) = \mathbb{C} \oplus \mathcal{A}_0$,
   $H^\infty(\mathbb{D}) = \mathbb{C} z \oplus \mathcal{B}_0$,
   $H^\infty(\mathbb{D}) = (\bigoplus_{k < n} \mathbb{C} z^k) \oplus \mathcal{A}_0^n$, and
   $H^\infty(\mathbb{D}) = (\bigoplus_{k=1}^n \mathbb{C} z^k) \oplus \mathcal{B}_0^n$.

## Main declarations

* `hInftyEvalZeroSubalgebra`, `hInftyDerivZeroSubalgebra`, `hInftyJetVanishingSubalgebra`,
  `hInftyHigherDerivZeroSubalgebra`, `diskAlgebraJetVanishingSubalgebra`,
  `diskAlgebraHigherDerivZeroSubalgebra`.
* `hInftyJetVanishingSubalgebra_one_eq`, `hInftyJetVanishingSubalgebra_eq_principal`,
  `hInftyJetVanishingSubalgebra_zero_eq_principal`, `hInftyHigherDerivZeroSubalgebra_one_eq`,
  `mem_hInftyHigherDerivZeroSubalgebra_iff_sub_mem_jet`,
  `diskAlgebraJetVanishingSubalgebra_eq_principal`.
* `isCompl_span_one_hInftyEvalZeroSubalgebra`, `isCompl_span_coord_hInftyDerivZeroSubalgebra`,
  `isCompl_taylorSpan_hInftyJetVanishingSubalgebra`,
  `isCompl_posTaylorSpan_hInftyHigherDerivZeroSubalgebra`,
  `existsUnique_posTaylorSum_add_diskAlgebraHigherDerivZeroSubalgebra`.

## Source correspondence

* `KRM_JMAA_Final.tex` (Section 2 `\label{sectionj}`,
  `arXiv:2412.03245v2`):
  - Subalgebras $\mathcal{A}_a$, $\mathcal{B}_a$ and decompositions
    $H^\infty = \mathbb{C} \oplus \mathcal{A}$, $H^\infty = z\mathbb{C} \oplus \mathcal{B}$
    (lines 224–225): `hInftyEvalZeroSubalgebra`, `hInftyDerivZeroSubalgebra`,
    `isCompl_span_one_hInftyEvalZeroSubalgebra`,
    `existsUnique_add_hInftyEvalZeroSubalgebra`,
    `isCompl_span_coord_hInftyDerivZeroSubalgebra`,
    `existsUnique_smul_coord_add_hInftyDerivZeroSubalgebra`.
  - Subalgebras $\mathcal{A}_a^n$, $\mathcal{B}_a^n$, $\tilde{\mathcal{A}}_a^n$,
    $\tilde{\mathcal{B}}_a^n$ and Taylor decompositions (lines 337–340, 369–371):
    `hInftyJetVanishingSubalgebra`, `hInftyHigherDerivZeroSubalgebra`,
    `diskAlgebraJetVanishingSubalgebra`, `diskAlgebraHigherDerivZeroSubalgebra`,
    `isCompl_taylorSpan_hInftyJetVanishingSubalgebra`,
    `isCompl_posTaylorSpan_hInftyHigherDerivZeroSubalgebra`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

/-! ### 1. Analytic-order helpers and jet-vanishing / higher-derivative subalgebras -/

section CarriersAndIdentifications

private lemma coe_unitDisc_mem_ball (a : Complex.UnitDisc) : (a : ℂ) ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.mpr a.norm_lt_one

private lemma analyticAt_bcfZeroExtend_of_mem (f : HInftyBanachAlg (ball (0 : ℂ) 1)) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) : AnalyticAt ℂ (bcfZeroExtend f.1) w :=
  (f.2.analyticOnNhd isOpen_ball) w hw

private lemma analyticAt_bcfZeroExtend_unitDisc (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    (a : Complex.UnitDisc) : AnalyticAt ℂ (bcfZeroExtend f.1) (a : ℂ) :=
  analyticAt_bcfZeroExtend_of_mem f (coe_unitDisc_mem_ball a)

private lemma bcfZeroExtend_algebraMap_of_mem (c : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c).1 z = c := by
  rw [bcfZeroExtend_of_mem _ hz]
  simp [Algebra.algebraMap_eq_smul_one]

private lemma bcfZeroExtend_sub_of_mem (f g : HInftyBanachAlg (ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (f - g).1 z = bcfZeroExtend f.1 z - bcfZeroExtend g.1 z := by
  rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]; rfl

private lemma bcfZeroExtend_pow_of_mem (f : HInftyBanachAlg (ball (0 : ℂ) 1)) (m : ℕ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    bcfZeroExtend (f ^ m).1 z = bcfZeroExtend f.1 z ^ m := by
  rw [bcfZeroExtend_of_mem _ hz, bcfZeroExtend_of_mem _ hz]
  induction m with
  | zero => rfl
  | succ k ih => change (f ^ k * f).1 ⟨z, hz⟩ = _; rw [pow_succ]; exact congrArg (· * f.1 _) ih

/-- Vanishing of all iterated derivatives of order $< n$ at $a \in \mathbb{D}$ is equivalent to
analytic order $\ge n$ at $a$. -/
lemma forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff (f : HInftyBanachAlg (ball (0 : ℂ) 1))
    (a : Complex.UnitDisc) (n : ℕ) :
    (∀ k < n, iteratedDeriv k (bcfZeroExtend f.1) (a : ℂ) = 0) ↔
      (n : ℕ∞) ≤ analyticOrderAt (bcfZeroExtend f.1) (a : ℂ) :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero
    (analyticAt_bcfZeroExtend_unitDisc f a)).symm

private lemma diskZeroExtend_eventuallyEq_bcfZeroExtend (f : DiskAlgebra) (a : Complex.UnitDisc) :
    diskZeroExtend f.1 =ᶠ[𝓝 (a : ℂ)] bcfZeroExtend (diskAlgebraToHInfty f).1 := by
  filter_upwards [isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)] with z hz
  rw [diskZeroExtend_of_mem f.1 (ball_subset_closedBall hz), bcfZeroExtend_of_mem _ hz,
    coe_diskAlgebraToHInfty_apply]

private lemma iteratedDeriv_diskZeroExtend_eq_bcfZeroExtend (f : DiskAlgebra)
    (a : Complex.UnitDisc) (k : ℕ) :
    iteratedDeriv k (diskZeroExtend f.1) (a : ℂ) =
      iteratedDeriv k (bcfZeroExtend (diskAlgebraToHInfty f).1) (a : ℂ) :=
  (diskZeroExtend_eventuallyEq_bcfZeroExtend f a).iteratedDeriv_eq k

/-- The non-unital subalgebra $\mathcal{A}_a = \{f \in H^\infty(\mathbb{D}) : f(a) = 0\}$ of
bounded holomorphic functions vanishing at $a \in \mathbb{D}$. -/
noncomputable def hInftyEvalZeroSubalgebra (a : Complex.UnitDisc) :
    NonUnitalSubalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) where
  carrier := {f | bcfZeroExtend f.1 (a : ℂ) = 0}
  mul_mem' {f g} hf hg := by
    change bcfZeroExtend (f * g).1 (a : ℂ) = 0
    rw [bcfZeroExtend_mul_of_mem f g (coe_unitDisc_mem_ball a), hf, zero_mul]
  add_mem' {f g} hf hg := by
    change bcfZeroExtend (f + g).1 (a : ℂ) = 0
    rw [bcfZeroExtend_add_of_mem f g (coe_unitDisc_mem_ball a), hf, hg, add_zero]
  zero_mem' := by
    change bcfZeroExtend (0 : HInftyBanachAlg (ball (0 : ℂ) 1)).1 (a : ℂ) = 0
    rw [bcfZeroExtend_of_mem _ (coe_unitDisc_mem_ball a)]; rfl
  smul_mem' c {f} hf := by
    change bcfZeroExtend (c • f).1 (a : ℂ) = 0
    rw [bcfZeroExtend_smul_of_mem c f (coe_unitDisc_mem_ball a), hf, mul_zero]

lemma hInftyEvalZeroSubalgebra_def (a : Complex.UnitDisc) :
    (hInftyEvalZeroSubalgebra a : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) =
      {f | bcfZeroExtend f.1 (a : ℂ) = 0} := rfl

@[simp, grind =]
lemma mem_hInftyEvalZeroSubalgebra_iff {a : Complex.UnitDisc}
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyEvalZeroSubalgebra a ↔ bcfZeroExtend f.1 (a : ℂ) = 0 := Iff.rfl

/-- The unital subalgebra $\mathcal{B}_a = \{f \in H^\infty(\mathbb{D}) : f'(a) = 0\}$ of bounded
holomorphic functions whose complex derivative vanishes at $a \in \mathbb{D}$. -/
noncomputable def hInftyDerivZeroSubalgebra (a : Complex.UnitDisc) :
    Subalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) where
  carrier := {f | deriv (bcfZeroExtend f.1) (a : ℂ) = 0}
  mul_mem' {f g} hf hg := by
    have hev : bcfZeroExtend (f * g).1 =ᶠ[𝓝 (a : ℂ)] bcfZeroExtend f.1 * bcfZeroExtend g.1 :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦
        bcfZeroExtend_mul_of_mem f g hz
    change deriv (bcfZeroExtend (f * g).1) (a : ℂ) = 0
    rw [hev.deriv_eq, deriv_mul (analyticAt_bcfZeroExtend_unitDisc f a).differentiableAt
      (analyticAt_bcfZeroExtend_unitDisc g a).differentiableAt, hf, hg]
    ring
  one_mem' := by
    have hev : bcfZeroExtend (1 : HInftyBanachAlg (ball (0 : ℂ) 1)).1 =ᶠ[𝓝 (a : ℂ)] fun _ ↦ 1 :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦
        bcfZeroExtend_one_of_mem hz
    change deriv (bcfZeroExtend (1 : HInftyBanachAlg (ball (0 : ℂ) 1)).1) (a : ℂ) = 0
    rw [hev.deriv_eq, deriv_const]
  add_mem' {f g} hf hg := by
    have hev : bcfZeroExtend (f + g).1 =ᶠ[𝓝 (a : ℂ)] bcfZeroExtend f.1 + bcfZeroExtend g.1 :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦
        bcfZeroExtend_add_of_mem f g hz
    change deriv (bcfZeroExtend (f + g).1) (a : ℂ) = 0
    rw [hev.deriv_eq, deriv_add (analyticAt_bcfZeroExtend_unitDisc f a).differentiableAt
      (analyticAt_bcfZeroExtend_unitDisc g a).differentiableAt, hf, hg, add_zero]
  zero_mem' := by
    have hev : bcfZeroExtend (0 : HInftyBanachAlg (ball (0 : ℂ) 1)).1 =ᶠ[𝓝 (a : ℂ)] fun _ ↦ 0 :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦ by
        rw [bcfZeroExtend_of_mem _ hz]; rfl
    change deriv (bcfZeroExtend (0 : HInftyBanachAlg (ball (0 : ℂ) 1)).1) (a : ℂ) = 0
    rw [hev.deriv_eq, deriv_const]
  algebraMap_mem' c := by
    have hev : bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c).1 =ᶠ[𝓝 (a : ℂ)]
        fun _ ↦ c :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦
        bcfZeroExtend_algebraMap_of_mem c hz
    change deriv (bcfZeroExtend (algebraMap ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) c).1) (a : ℂ) = 0
    rw [hev.deriv_eq, deriv_const]

lemma hInftyDerivZeroSubalgebra_def (a : Complex.UnitDisc) :
    (hInftyDerivZeroSubalgebra a : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) =
      {f | deriv (bcfZeroExtend f.1) (a : ℂ) = 0} := rfl

@[simp, grind =]
lemma mem_hInftyDerivZeroSubalgebra_iff {a : Complex.UnitDisc}
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyDerivZeroSubalgebra a ↔ deriv (bcfZeroExtend f.1) (a : ℂ) = 0 := Iff.rfl

/-- The $n$-th order jet-vanishing non-unital subalgebra
$\mathcal{A}_a^n = \{f \in H^\infty(\mathbb{D}) : \forall k < n,\, f^{(k)}(a) = 0\}$ of bounded
holomorphic functions vanishing to order at least $n$ at $a \in \mathbb{D}$. -/
noncomputable def hInftyJetVanishingSubalgebra (a : Complex.UnitDisc) (n : ℕ) :
    NonUnitalSubalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) where
  carrier := {f | ∀ k < n, iteratedDeriv k (bcfZeroExtend f.1) (a : ℂ) = 0}
  mul_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff] at hf hg ⊢
    have hev : bcfZeroExtend (f * g).1 =ᶠ[𝓝 (a : ℂ)] bcfZeroExtend f.1 * bcfZeroExtend g.1 :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦
        bcfZeroExtend_mul_of_mem f g hz
    rw [analyticOrderAt_congr hev, analyticOrderAt_mul (analyticAt_bcfZeroExtend_unitDisc f a)
      (analyticAt_bcfZeroExtend_unitDisc g a)]
    exact le_self_add.trans (add_le_add hf hg)
  add_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff] at hf hg ⊢
    have hev : bcfZeroExtend (f + g).1 =ᶠ[𝓝 (a : ℂ)] bcfZeroExtend f.1 + bcfZeroExtend g.1 :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦
        bcfZeroExtend_add_of_mem f g hz
    rw [analyticOrderAt_congr hev]
    exact (le_min hf hg).trans le_analyticOrderAt_add
  zero_mem' := by
    rw [mem_ofPred_eq, forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff]
    have hev : bcfZeroExtend (0 : HInftyBanachAlg (ball (0 : ℂ) 1)).1 =ᶠ[𝓝 (a : ℂ)] 0 :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦ by
        rw [bcfZeroExtend_of_mem _ hz]; rfl
    rw [analyticOrderAt_congr hev, analyticOrderAt_zero]
    exact le_top
  smul_mem' c {f} hf := by
    intro k hk
    have hev : bcfZeroExtend (c • f).1 =ᶠ[𝓝 (a : ℂ)] c • bcfZeroExtend f.1 :=
      eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball a)) fun _ hz ↦
        bcfZeroExtend_smul_of_mem c f hz
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_const_smul_field, hf k hk, smul_zero]

lemma hInftyJetVanishingSubalgebra_def (a : Complex.UnitDisc) (n : ℕ) :
    (hInftyJetVanishingSubalgebra a n : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) =
      {f | ∀ k < n, iteratedDeriv k (bcfZeroExtend f.1) (a : ℂ) = 0} := rfl

@[simp, grind =]
lemma mem_hInftyJetVanishingSubalgebra_iff {a : Complex.UnitDisc} {n : ℕ}
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyJetVanishingSubalgebra a n ↔
      ∀ k < n, iteratedDeriv k (bcfZeroExtend f.1) (a : ℂ) = 0 := Iff.rfl

@[simp, grind =]
lemma hInftyJetVanishingSubalgebra_zero_right (a : Complex.UnitDisc) :
    hInftyJetVanishingSubalgebra a 0 = ⊤ := by
  ext f; simp

/-- At jet order $1$, $\mathcal{A}_a^1$ coincides with $\mathcal{A}_a$. -/
theorem hInftyJetVanishingSubalgebra_one_eq (a : Complex.UnitDisc) :
    hInftyJetVanishingSubalgebra a 1 = hInftyEvalZeroSubalgebra a := by
  ext f
  simp only [mem_hInftyJetVanishingSubalgebra_iff, mem_hInftyEvalZeroSubalgebra_iff]
  exact ⟨fun h ↦ by simpa only [iteratedDeriv_zero] using h 0 zero_lt_one,
    fun h k hk ↦ by obtain rfl : k = 0 := Nat.lt_one_iff.mp hk; simpa only [iteratedDeriv_zero]⟩

/-- For every $a \in \mathbb{D}$ and $n \in \mathbb{N}$, $\mathcal{A}_a^n$ equals the principal
subalgebra $(z - a)^n H^\infty(\mathbb{D})$. -/
theorem hInftyJetVanishingSubalgebra_eq_principal (a : Complex.UnitDisc) (n : ℕ) :
    hInftyJetVanishingSubalgebra a n =
      hInftyPrincipalSubalgebra ((hInftyCoord - algebraMap ℂ _ (a : ℂ)) ^ n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    ext f
    simp only [mem_hInftyJetVanishingSubalgebra_iff,
      forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff, mem_hInftyPrincipalSubalgebra_iff]
    refine ⟨fun hord ↦ ?_, ?_⟩
    · have ha : (a : ℂ) ∈ ball (0 : ℂ) 1 := coe_unitDisc_mem_ball a
      have hf0 : f.1 ⟨(a : ℂ), ha⟩ = 0 := by
        rw [← bcfZeroExtend_of_mem f.1 ha]
        simpa only [iteratedDeriv_zero] using
          (forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff f a (m + 1)).mpr hord 0 (Nat.succ_pos m)
      obtain ⟨g, hg⟩ := exists_hInfty_sub_eq_coord_sub_mul f ha
      rw [hf0, map_zero, sub_zero] at hg
      have hev : bcfZeroExtend f.1 =ᶠ[𝓝 (a : ℂ)]
          (fun z ↦ z - (a : ℂ)) * bcfZeroExtend g.1 := by
        filter_upwards [isOpen_ball.mem_nhds ha] with z hz
        rw [hg, bcfZeroExtend_mul_of_mem _ _ hz, bcfZeroExtend_sub_of_mem _ _ hz,
          bcfZeroExtend_hInftyCoord_of_mem hz, bcfZeroExtend_algebraMap_of_mem _ hz]
        rfl
      rw [analyticOrderAt_congr hev, analyticOrderAt_mul (by fun_prop)
        (analyticAt_bcfZeroExtend_unitDisc g a), analyticOrderAt_id_sub_const_self] at hord
      have hgm : (m : ℕ∞) ≤ analyticOrderAt (bcfZeroExtend g.1) (a : ℂ) := by
        rw [Nat.cast_succ, add_comm (m : ℕ∞) 1] at hord
        exact (WithTop.add_le_add_iff_left ENat.one_ne_top).mp hord
      have hg_mem : g ∈ hInftyJetVanishingSubalgebra a m :=
        (forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff g a m).mpr hgm
      rw [ih, mem_hInftyPrincipalSubalgebra_iff] at hg_mem
      rcases hg_mem with ⟨h, rfl⟩
      exact ⟨h, by rw [hg, pow_succ', mul_assoc]⟩
    · rintro ⟨g, rfl⟩
      have ha : (a : ℂ) ∈ ball (0 : ℂ) 1 := coe_unitDisc_mem_ball a
      have hev :
          bcfZeroExtend (((hInftyCoord - algebraMap ℂ _ (a : ℂ)) ^ (m + 1)) * g).1 =ᶠ[𝓝 (a : ℂ)]
          ((· - (a : ℂ)) ^ (m + 1)) * bcfZeroExtend g.1 := by
        filter_upwards [isOpen_ball.mem_nhds ha] with z hz
        rw [bcfZeroExtend_mul_of_mem _ _ hz, bcfZeroExtend_pow_of_mem _ _ hz,
          bcfZeroExtend_sub_of_mem _ _ hz, bcfZeroExtend_hInftyCoord_of_mem hz,
          bcfZeroExtend_algebraMap_of_mem _ hz]
        rfl
      rw [analyticOrderAt_congr hev, analyticOrderAt_mul (by fun_prop)
        (analyticAt_bcfZeroExtend_unitDisc g a), analyticOrderAt_centeredMonomial]
      exact le_self_add

/-- At the origin, $\mathcal{A}_0^n = z^n H^\infty(\mathbb{D})$ for all $n \in \mathbb{N}$. -/
theorem hInftyJetVanishingSubalgebra_zero_eq_principal (n : ℕ) :
    hInftyJetVanishingSubalgebra 0 n = hInftyPrincipalSubalgebra (hInftyCoord ^ n) := by
  simpa using hInftyJetVanishingSubalgebra_eq_principal 0 n

private lemma sub_eval_mem_jetVanishing_iff (a : Complex.UnitDisc) (n : ℕ)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    (∀ k ∈ Icc 1 n, iteratedDeriv k (bcfZeroExtend f.1) (a : ℂ) = 0) ↔
      f - algebraMap ℂ _ (bcfZeroExtend f.1 (a : ℂ)) ∈ hInftyJetVanishingSubalgebra a (n + 1) := by
  rw [mem_hInftyJetVanishingSubalgebra_iff]
  have ha : (a : ℂ) ∈ ball (0 : ℂ) 1 := coe_unitDisc_mem_ball a
  have hev : bcfZeroExtend (f - algebraMap ℂ _ (bcfZeroExtend f.1 (a : ℂ))).1 =ᶠ[𝓝 (a : ℂ)]
      fun z ↦ -(bcfZeroExtend f.1 (a : ℂ) - bcfZeroExtend f.1 z) := by
    filter_upwards [isOpen_ball.mem_nhds ha] with z hz
    rw [bcfZeroExtend_sub_of_mem _ _ hz, bcfZeroExtend_algebraMap_of_mem _ hz]
    ring
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · cases k with
    | zero =>
      rw [iteratedDeriv_zero, bcfZeroExtend_sub_of_mem _ _ ha,
        bcfZeroExtend_algebraMap_of_mem _ ha, sub_self]
    | succ m =>
      rw [hev.iteratedDeriv_eq (m + 1), iteratedDeriv_fun_neg,
        iteratedDeriv_const_sub (Nat.succ_pos m), iteratedDeriv_neg, neg_neg]
      exact h (m + 1) ⟨Nat.succ_pos m, Nat.lt_succ_iff.mp hk⟩
  · have hpos : 0 < k := hk.1
    have hlt : k < n + 1 := Nat.lt_succ_of_le hk.2
    have hk0 := h k hlt
    rwa [hev.iteratedDeriv_eq k, iteratedDeriv_fun_neg, iteratedDeriv_const_sub hpos,
      iteratedDeriv_neg, neg_neg] at hk0

/-- The higher-derivative vanishing unital subalgebra
$\mathcal{B}_a^n = \{f \in H^\infty(\mathbb{D}) : \forall k \in [1, n],\, f^{(k)}(a) = 0\}$ of
bounded holomorphic functions whose first $n$ derivatives vanish at $a \in \mathbb{D}$. -/
noncomputable def hInftyHigherDerivZeroSubalgebra (a : Complex.UnitDisc) (n : ℕ) :
    Subalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) where
  carrier := {f | ∀ k ∈ Icc 1 n, iteratedDeriv k (bcfZeroExtend f.1) (a : ℂ) = 0}
  mul_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, sub_eval_mem_jetVanishing_iff] at hf hg ⊢
    have ha : (a : ℂ) ∈ ball (0 : ℂ) 1 := coe_unitDisc_mem_ball a
    let cf := bcfZeroExtend f.1 (a : ℂ)
    let cg := bcfZeroExtend g.1 (a : ℂ)
    have hmul_val : bcfZeroExtend (f * g).1 (a : ℂ) = cf * cg := bcfZeroExtend_mul_of_mem f g ha
    have hident : f * g - algebraMap ℂ _ (bcfZeroExtend (f * g).1 (a : ℂ)) =
        (f - algebraMap ℂ _ cf) * (g - algebraMap ℂ _ cg) +
          cf • (g - algebraMap ℂ _ cg) + cg • (f - algebraMap ℂ _ cf) := by
      rw [hmul_val, map_mul, Algebra.smul_def, Algebra.smul_def]; ring
    rw [hident]
    let J := hInftyJetVanishingSubalgebra a (n + 1)
    exact J.add_mem (J.add_mem (J.mul_mem hf hg) (J.toSubmodule.smul_mem cf hg))
      (J.toSubmodule.smul_mem cg hf)
  one_mem' := by
    rw [mem_ofPred_eq, sub_eval_mem_jetVanishing_iff,
      bcfZeroExtend_one_of_mem (coe_unitDisc_mem_ball a), map_one, sub_self]
    exact zero_mem _
  add_mem' {f g} hf hg := by
    rw [mem_ofPred_eq, sub_eval_mem_jetVanishing_iff] at hf hg ⊢
    rw [bcfZeroExtend_add_of_mem f g (coe_unitDisc_mem_ball a), map_add,
      show f + g - (algebraMap ℂ _ (bcfZeroExtend f.1 (a : ℂ)) +
          algebraMap ℂ _ (bcfZeroExtend g.1 (a : ℂ))) =
        (f - algebraMap ℂ _ (bcfZeroExtend f.1 (a : ℂ))) +
          (g - algebraMap ℂ _ (bcfZeroExtend g.1 (a : ℂ))) by abel]
    exact add_mem hf hg
  zero_mem' := by
    rw [mem_ofPred_eq, sub_eval_mem_jetVanishing_iff]
    have h0 : bcfZeroExtend (0 : HInftyBanachAlg (ball (0 : ℂ) 1)).1 (a : ℂ) = 0 := by
      rw [bcfZeroExtend_of_mem _ (coe_unitDisc_mem_ball a)]; rfl
    rw [h0, map_zero, sub_self]
    exact zero_mem _
  algebraMap_mem' c := by
    rw [mem_ofPred_eq, sub_eval_mem_jetVanishing_iff,
      bcfZeroExtend_algebraMap_of_mem c (coe_unitDisc_mem_ball a), sub_self]
    exact zero_mem _

lemma hInftyHigherDerivZeroSubalgebra_def (a : Complex.UnitDisc) (n : ℕ) :
    (hInftyHigherDerivZeroSubalgebra a n : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) =
      {f | ∀ k ∈ Icc 1 n, iteratedDeriv k (bcfZeroExtend f.1) (a : ℂ) = 0} := rfl

@[simp, grind =]
lemma mem_hInftyHigherDerivZeroSubalgebra_iff {a : Complex.UnitDisc} {n : ℕ}
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyHigherDerivZeroSubalgebra a n ↔
      ∀ k ∈ Icc 1 n, iteratedDeriv k (bcfZeroExtend f.1) (a : ℂ) = 0 := Iff.rfl

@[simp, grind =]
lemma hInftyHigherDerivZeroSubalgebra_zero_right (a : Complex.UnitDisc) :
    hInftyHigherDerivZeroSubalgebra a 0 = ⊤ := by
  ext f; simp

/-- At order $1$, $\mathcal{B}_a^1$ coincides with $\mathcal{B}_a$. -/
theorem hInftyHigherDerivZeroSubalgebra_one_eq (a : Complex.UnitDisc) :
    hInftyHigherDerivZeroSubalgebra a 1 = hInftyDerivZeroSubalgebra a := by
  ext f
  simp only [mem_hInftyHigherDerivZeroSubalgebra_iff, Icc_self, mem_singleton_iff, forall_eq,
    iteratedDeriv_one, mem_hInftyDerivZeroSubalgebra_iff]

/-- A bounded holomorphic function $f \in H^\infty(\mathbb{D})$ belongs to $\mathcal{B}_a^n$ if and
only if $f - f(a) \in \mathcal{A}_a^{n+1}$. -/
theorem mem_hInftyHigherDerivZeroSubalgebra_iff_sub_mem_jet {a : Complex.UnitDisc} {n : ℕ}
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyHigherDerivZeroSubalgebra a n ↔
      f - algebraMap ℂ _ (bcfZeroExtend f.1 (a : ℂ)) ∈ hInftyJetVanishingSubalgebra a (n + 1) :=
  sub_eval_mem_jetVanishing_iff a n f

/-- At the origin, $f \in \mathcal{B}_0^n$ if and only if $f - f(0) \in \mathcal{A}_0^{n+1}$. -/
theorem mem_hInftyHigherDerivZeroSubalgebra_zero_iff {n : ℕ}
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyHigherDerivZeroSubalgebra 0 n ↔
      f - algebraMap ℂ _ (bcfZeroExtend f.1 0) ∈ hInftyJetVanishingSubalgebra 0 (n + 1) := by
  simpa using mem_hInftyHigherDerivZeroSubalgebra_iff_sub_mem_jet (a := 0) (n := n) (f := f)

/-- Every element of $\mathcal{A}_a^{n+1}$ belongs to $\mathcal{B}_a^n$. -/
theorem jetVanishing_succ_le_higherDerivZero (a : Complex.UnitDisc) (n : ℕ) :
    hInftyJetVanishingSubalgebra a (n + 1) ≤
      (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra := by
  intro f hf
  rw [Subalgebra.mem_toNonUnitalSubalgebra, mem_hInftyHigherDerivZeroSubalgebra_iff]
  intro k hk
  exact hf k (Nat.lt_succ_of_le hk.2)

/-- The $n$-th order jet-vanishing non-unital subalgebra
$\tilde{\mathcal{A}}_a^n = \{f \in A(\mathbb{D}) : \forall k < n,\, f^{(k)}(a) = 0\}$ of the disc
algebra $A(\mathbb{D})$. -/
noncomputable def diskAlgebraJetVanishingSubalgebra (a : Complex.UnitDisc) (n : ℕ) :
    NonUnitalSubalgebra ℂ DiskAlgebra :=
  (hInftyJetVanishingSubalgebra a n).comap
    (diskAlgebraToHInfty : DiskAlgebra →ₙₐ[ℂ] HInftyBanachAlg (ball (0 : ℂ) 1))

lemma diskAlgebraJetVanishingSubalgebra_def (a : Complex.UnitDisc) (n : ℕ) :
    (diskAlgebraJetVanishingSubalgebra a n : Set DiskAlgebra) =
      {f | ∀ k < n, iteratedDeriv k (diskZeroExtend f.1) (a : ℂ) = 0} := by
  ext f
  simp only [diskAlgebraJetVanishingSubalgebra, NonUnitalSubalgebra.mem_comap, SetLike.mem_coe,
    mem_hInftyJetVanishingSubalgebra_iff, mem_ofPred_eq,
    iteratedDeriv_diskZeroExtend_eq_bcfZeroExtend]
  rfl

@[simp, grind =]
lemma mem_diskAlgebraJetVanishingSubalgebra_iff {a : Complex.UnitDisc} {n : ℕ} {f : DiskAlgebra} :
    f ∈ diskAlgebraJetVanishingSubalgebra a n ↔
      ∀ k < n, iteratedDeriv k (diskZeroExtend f.1) (a : ℂ) = 0 := by
  rw [← SetLike.mem_coe, diskAlgebraJetVanishingSubalgebra_def, mem_ofPred_eq]

lemma mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty {a : Complex.UnitDisc} {n : ℕ}
    {f : DiskAlgebra} :
    f ∈ diskAlgebraJetVanishingSubalgebra a n ↔
      diskAlgebraToHInfty f ∈ hInftyJetVanishingSubalgebra a n := Iff.rfl

/-- For every $a \in \mathbb{D}$ and $n \in \mathbb{N}$, $\tilde{\mathcal{A}}_a^n$ equals the
principal subalgebra $(z - a)^n A(\mathbb{D})$. -/
theorem diskAlgebraJetVanishingSubalgebra_eq_principal (a : Complex.UnitDisc) (n : ℕ) :
    diskAlgebraJetVanishingSubalgebra a n =
      diskAlgebraPrincipalSubalgebra ((diskCoord - algebraMap ℂ _ (a : ℂ)) ^ n) := by
  induction n with
  | zero =>
    ext f
    simp [mem_diskAlgebraJetVanishingSubalgebra_iff]
  | succ m ih =>
    ext f
    rw [mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty, mem_hInftyJetVanishingSubalgebra_iff,
      forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff, mem_diskAlgebraPrincipalSubalgebra_iff]
    refine ⟨fun hord ↦ ?_, ?_⟩
    · have ha : (a : ℂ) ∈ ball (0 : ℂ) 1 := coe_unitDisc_mem_ball a
      have hf0 : f.1 ⟨(a : ℂ), ball_subset_closedBall ha⟩ = 0 := by
        rw [← coe_diskAlgebraToHInfty_apply f ⟨(a : ℂ), ha⟩,
          ← bcfZeroExtend_of_mem (diskAlgebraToHInfty f).1 ha]
        simpa only [iteratedDeriv_zero] using
          (forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff (diskAlgebraToHInfty f) a (m + 1)).mpr
            hord 0 (Nat.succ_pos m)
      obtain ⟨g, hg⟩ := exists_diskAlgebra_sub_eq_coord_sub_mul f ha
      rw [hf0, map_zero, sub_zero] at hg
      have hgH : diskAlgebraToHInfty f =
          (hInftyCoord - algebraMap ℂ _ (a : ℂ)) * diskAlgebraToHInfty g := by
        simpa only [map_mul, map_sub, AlgHom.commutes, diskAlgebraToHInfty_diskCoord] using
          congrArg diskAlgebraToHInfty hg
      have hev : bcfZeroExtend (diskAlgebraToHInfty f).1 =ᶠ[𝓝 (a : ℂ)]
          (fun z ↦ z - (a : ℂ)) * bcfZeroExtend (diskAlgebraToHInfty g).1 := by
        filter_upwards [isOpen_ball.mem_nhds ha] with z hz
        rw [hgH, bcfZeroExtend_mul_of_mem _ _ hz, bcfZeroExtend_sub_of_mem _ _ hz,
          bcfZeroExtend_hInftyCoord_of_mem hz, bcfZeroExtend_algebraMap_of_mem _ hz]
        rfl
      rw [analyticOrderAt_congr hev, analyticOrderAt_mul (by fun_prop)
        (analyticAt_bcfZeroExtend_unitDisc (diskAlgebraToHInfty g) a),
        analyticOrderAt_id_sub_const_self] at hord
      have hgm : (m : ℕ∞) ≤ analyticOrderAt (bcfZeroExtend (diskAlgebraToHInfty g).1) (a : ℂ) := by
        rw [Nat.cast_succ, add_comm (m : ℕ∞) 1] at hord
        exact (WithTop.add_le_add_iff_left ENat.one_ne_top).mp hord
      have hg_mem : g ∈ diskAlgebraJetVanishingSubalgebra a m :=
        mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty.mpr
          ((forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff _ a m).mpr hgm)
      rw [ih, mem_diskAlgebraPrincipalSubalgebra_iff] at hg_mem
      rcases hg_mem with ⟨h, rfl⟩
      exact ⟨h, by rw [hg, pow_succ', mul_assoc]⟩
    · rintro ⟨g, rfl⟩
      have hH : diskAlgebraToHInfty (((diskCoord - algebraMap ℂ _ (a : ℂ)) ^ (m + 1)) * g) =
          ((hInftyCoord - algebraMap ℂ _ (a : ℂ)) ^ (m + 1)) * diskAlgebraToHInfty g := by
        simp [diskAlgebraToHInfty_diskCoord]
      rw [hH, ← forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff,
        ← mem_hInftyJetVanishingSubalgebra_iff, hInftyJetVanishingSubalgebra_eq_principal]
      exact ⟨diskAlgebraToHInfty g, rfl⟩

/-- At the origin, $\tilde{\mathcal{A}}_0^n = z^n A(\mathbb{D})$ for all $n \in \mathbb{N}$. -/
theorem diskAlgebraJetVanishingSubalgebra_zero_eq_principal (n : ℕ) :
    diskAlgebraJetVanishingSubalgebra 0 n = diskAlgebraPrincipalSubalgebra (diskCoord ^ n) := by
  simpa using diskAlgebraJetVanishingSubalgebra_eq_principal 0 n

/-- The higher-derivative vanishing unital subalgebra
$\tilde{\mathcal{B}}_a^n = \{f \in A(\mathbb{D}) : \forall k \in [1, n],\, f^{(k)}(a) = 0\}$ of
the disc algebra $A(\mathbb{D})$. -/
noncomputable def diskAlgebraHigherDerivZeroSubalgebra (a : Complex.UnitDisc) (n : ℕ) :
    Subalgebra ℂ DiskAlgebra :=
  (hInftyHigherDerivZeroSubalgebra a n).comap diskAlgebraToHInfty

lemma diskAlgebraHigherDerivZeroSubalgebra_def (a : Complex.UnitDisc) (n : ℕ) :
    (diskAlgebraHigherDerivZeroSubalgebra a n : Set DiskAlgebra) =
      {f | ∀ k ∈ Icc 1 n, iteratedDeriv k (diskZeroExtend f.1) (a : ℂ) = 0} := by
  ext f
  simp only [diskAlgebraHigherDerivZeroSubalgebra, Subalgebra.mem_comap, SetLike.mem_coe,
    mem_hInftyHigherDerivZeroSubalgebra_iff, mem_ofPred_eq,
    iteratedDeriv_diskZeroExtend_eq_bcfZeroExtend]

@[simp, grind =]
lemma mem_diskAlgebraHigherDerivZeroSubalgebra_iff {a : Complex.UnitDisc} {n : ℕ}
    {f : DiskAlgebra} :
    f ∈ diskAlgebraHigherDerivZeroSubalgebra a n ↔
      ∀ k ∈ Icc 1 n, iteratedDeriv k (diskZeroExtend f.1) (a : ℂ) = 0 := by
  rw [← SetLike.mem_coe, diskAlgebraHigherDerivZeroSubalgebra_def, mem_ofPred_eq]

lemma mem_diskAlgebraHigherDerivZeroSubalgebra_iff_toHInfty {a : Complex.UnitDisc} {n : ℕ}
    {f : DiskAlgebra} :
    f ∈ diskAlgebraHigherDerivZeroSubalgebra a n ↔
      diskAlgebraToHInfty f ∈ hInftyHigherDerivZeroSubalgebra a n := Iff.rfl

/-- An element $f \in A(\mathbb{D})$ belongs to $\tilde{\mathcal{B}}_a^n$ if and only if
$f - f(a) \in \tilde{\mathcal{A}}_a^{n+1}$. -/
theorem mem_diskAlgebraHigherDerivZeroSubalgebra_iff_sub_mem_jet {a : Complex.UnitDisc} {n : ℕ}
    {f : DiskAlgebra} :
    f ∈ diskAlgebraHigherDerivZeroSubalgebra a n ↔
      f - algebraMap ℂ _ (diskZeroExtend f.1 (a : ℂ)) ∈
        diskAlgebraJetVanishingSubalgebra a (n + 1) := by
  have heval : diskZeroExtend f.1 (a : ℂ) = bcfZeroExtend (diskAlgebraToHInfty f).1 (a : ℂ) := by
    simpa only [iteratedDeriv_zero] using iteratedDeriv_diskZeroExtend_eq_bcfZeroExtend f a 0
  rw [mem_diskAlgebraHigherDerivZeroSubalgebra_iff_toHInfty,
    mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty, map_sub, AlgHom.commutes, heval]
  exact mem_hInftyHigherDerivZeroSubalgebra_iff_sub_mem_jet

/-- Every element of $\tilde{\mathcal{A}}_a^{n+1}$ belongs to $\tilde{\mathcal{B}}_a^n$. -/
theorem diskJetVanishing_succ_le_higherDerivZero (a : Complex.UnitDisc) (n : ℕ) :
    diskAlgebraJetVanishingSubalgebra a (n + 1) ≤
      (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra := by
  intro f hf
  rw [Subalgebra.mem_toNonUnitalSubalgebra, mem_diskAlgebraHigherDerivZeroSubalgebra_iff]
  intro k hk
  exact mem_diskAlgebraJetVanishingSubalgebra_iff.mp hf k (Nat.lt_succ_of_le hk.2)

end CarriersAndIdentifications

/-! ### 2. Direct-sum Taylor decompositions of $H^\infty(\mathbb{D})$ -/

section DirectSumDecompositions

private noncomputable def hInftyTaylorCoeff (k : ℕ) :
    HInftyBanachAlg (ball (0 : ℂ) 1) →ₗ[ℂ] ℂ where
  toFun f := ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (bcfZeroExtend f.1) 0
  map_add' f g := by
    have hev : bcfZeroExtend (f + g).1 =ᶠ[𝓝 (0 : ℂ)] bcfZeroExtend f.1 + bcfZeroExtend g.1 :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun _ hz ↦
        bcfZeroExtend_add_of_mem f g hz
    have hf_cd : ContDiffAt ℂ k (bcfZeroExtend f.1) 0 :=
      (analyticAt_bcfZeroExtend_of_mem f (mem_ball_self zero_lt_one)).contDiffAt
    have hg_cd : ContDiffAt ℂ k (bcfZeroExtend g.1) 0 :=
      (analyticAt_bcfZeroExtend_of_mem g (mem_ball_self zero_lt_one)).contDiffAt
    rw [hev.iteratedDeriv_eq k, iteratedDeriv_add hf_cd hg_cd, mul_add]
  map_smul' c f := by
    have hev : bcfZeroExtend (c • f).1 =ᶠ[𝓝 (0 : ℂ)] c • bcfZeroExtend f.1 :=
      eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun _ hz ↦
        bcfZeroExtend_smul_of_mem c f hz
    rw [RingHom.id_apply, hev.iteratedDeriv_eq k, iteratedDeriv_const_smul_field, smul_eq_mul,
      smul_eq_mul, mul_left_comm]

private lemma hInftyTaylorCoeff_coord_pow (k m : ℕ) :
    hInftyTaylorCoeff k (hInftyCoord ^ m) = if k = m then 1 else 0 := by
  have hev : bcfZeroExtend (hInftyCoord ^ m).1 =ᶠ[𝓝 (0 : ℂ)] (· ^ m) :=
    eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)) fun z hz ↦ by
      rw [bcfZeroExtend_pow_of_mem _ _ hz, bcfZeroExtend_hInftyCoord_of_mem hz]
  change ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (bcfZeroExtend (hInftyCoord ^ m).1) 0 = _
  rw [hev.iteratedDeriv_eq k, iteratedDeriv_fun_pow_zero]
  split_ifs with hkm
  · subst hkm
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  · simp

private lemma mem_hInftyJetVanishing_zero_iff_taylorCoeff {n : ℕ}
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyJetVanishingSubalgebra 0 n ↔ ∀ k : Fin n, hInftyTaylorCoeff k f = 0 := by
  rw [mem_hInftyJetVanishingSubalgebra_iff]
  refine ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
  · change ((k.1.factorial : ℂ)⁻¹) * iteratedDeriv k.1 (bcfZeroExtend f.1) 0 = 0
    have hk0 : iteratedDeriv k.1 (bcfZeroExtend f.1) 0 = 0 := by simpa using h k.1 k.2
    rw [hk0, mul_zero]
  · have hk0 := h ⟨k, hk⟩
    change ((k.factorial : ℂ)⁻¹) * iteratedDeriv k (bcfZeroExtend f.1) 0 = 0 at hk0
    have hinv : ((k.factorial : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
    simpa using (mul_eq_zero.mp hk0).resolve_left hinv

private lemma mem_hInftyHigherDerivZero_zero_iff_taylorCoeff {n : ℕ}
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyHigherDerivZeroSubalgebra 0 n ↔
      ∀ k : Fin n, hInftyTaylorCoeff ((k : ℕ) + 1) f = 0 := by
  rw [mem_hInftyHigherDerivZeroSubalgebra_iff]
  refine ⟨fun h k ↦ ?_, fun h k hk ↦ ?_⟩
  · change (((k.1 + 1).factorial : ℂ)⁻¹) * iteratedDeriv (k.1 + 1) (bcfZeroExtend f.1) 0 = 0
    have hk0 : iteratedDeriv (k.1 + 1) (bcfZeroExtend f.1) 0 = 0 := by
      simpa using h (k.1 + 1) ⟨Nat.succ_pos k.1, Nat.succ_le_of_lt k.2⟩
    rw [hk0, mul_zero]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk.1)
    have hm : m < n := Nat.succ_le_iff.mp hk.2
    have hm0 := h ⟨m, hm⟩
    change (((m + 1).factorial : ℂ)⁻¹) * iteratedDeriv (m + 1) (bcfZeroExtend f.1) 0 = 0 at hm0
    have hinv : (((m + 1).factorial : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero)
    simpa using (mul_eq_zero.mp hm0).resolve_left hinv

private lemma sum_taylorCoeff_fin {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    ∑ k : Fin n, hInftyTaylorCoeff j (c k • hInftyCoord ^ (k : ℕ)) = c j := by
  simp_rw [map_smul, hInftyTaylorCoeff_coord_pow, Fin.val_inj, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  classical
  rw [Finset.sum_ite_eq Finset.univ j c, ite_eq_left (Finset.mem_univ j)]

private lemma sum_posTaylorCoeff_fin {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    ∑ k : Fin n, hInftyTaylorCoeff ((j : ℕ) + 1) (c k • hInftyCoord ^ ((k : ℕ) + 1)) = c j := by
  simp_rw [map_smul, hInftyTaylorCoeff_coord_pow, Nat.add_right_cancel_iff, Fin.val_inj,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  classical
  rw [Finset.sum_ite_eq Finset.univ j c, ite_eq_left (Finset.mem_univ j)]

/-- Unique polynomial Taylor decomposition for $\mathcal{A}_0^n$: every
$f \in H^\infty(\mathbb{D})$ decomposes uniquely as $\sum_{k < n} \alpha_k z^k + g$ with
$g \in \mathcal{A}_0^n$. -/
theorem existsUnique_taylorSum_add_hInftyJetVanishingSubalgebra (n : ℕ)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃! p : (Fin n → ℂ) × hInftyJetVanishingSubalgebra 0 n,
      f = ∑ k : Fin n, p.1 k • hInftyCoord ^ (k : ℕ) + p.2.1 := by
  let α : Fin n → ℂ := fun k ↦ hInftyTaylorCoeff k f
  let P : HInftyBanachAlg (ball (0 : ℂ) 1) := ∑ k : Fin n, α k • hInftyCoord ^ (k : ℕ)
  have hrem : f - P ∈ hInftyJetVanishingSubalgebra 0 n := by
    rw [mem_hInftyJetVanishing_zero_iff_taylorCoeff]
    intro j
    rw [map_sub, map_sum, sum_taylorCoeff_fin, sub_self]
  refine ⟨(α, ⟨f - P, hrem⟩), by change f = P + (f - P); abel, ?_⟩
  rintro ⟨β, g⟩ hfg
  have hβ : β = α := by
    ext j
    have hj := congrArg (hInftyTaylorCoeff j) hfg
    rw [map_add, map_sum, (mem_hInftyJetVanishing_zero_iff_taylorCoeff.mp g.2) j, add_zero,
      sum_taylorCoeff_fin] at hj
    exact hj.symm
  subst hβ
  refine Prod.ext rfl (Subtype.ext ?_)
  change g.1 = f - P
  linear_combination -hfg

/-- Direct-sum decomposition $H^\infty(\mathbb{D}) = (\bigoplus_{k < n} \mathbb{C} z^k) \oplus
\mathcal{A}_0^n$. -/
theorem isCompl_taylorSpan_hInftyJetVanishingSubalgebra (n : ℕ) :
    IsCompl (Submodule.span ℂ (Set.range fun k : Fin n ↦ hInftyCoord ^ (k : ℕ)))
      (hInftyJetVanishingSubalgebra 0 n).toSubmodule := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro f ⟨hf_span, hf_jet⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf_span
    have huniq := (existsUnique_taylorSum_add_hInftyJetVanishingSubalgebra n
      (∑ i : Fin n, c i • hInftyCoord ^ (i : ℕ))).unique
      (y₁ := (c, 0)) (y₂ := (0, ⟨_, hf_jet⟩))
      (by change _ = _ + 0; rw [add_zero])
      (by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add])
    have hc0 : c = 0 := congrArg Prod.fst huniq
    simp [hc0]
  · rw [eq_top_iff]
    intro f _
    obtain ⟨⟨α, g⟩, hfg, -⟩ := existsUnique_taylorSum_add_hInftyJetVanishingSubalgebra n f
    rw [hfg]
    exact Submodule.add_mem_sup ((Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨α, rfl⟩) g.2

/-- Unique positive-degree Taylor decomposition for $\mathcal{B}_0^n$: every
$f \in H^\infty(\mathbb{D})$ decomposes uniquely as $\sum_{k=1}^n \alpha_k z^k + g$ with
$g \in \mathcal{B}_0^n$. -/
theorem existsUnique_posTaylorSum_add_hInftyHigherDerivZeroSubalgebra (n : ℕ)
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃! p : (Fin n → ℂ) × hInftyHigherDerivZeroSubalgebra 0 n,
      f = ∑ k : Fin n, p.1 k • hInftyCoord ^ ((k : ℕ) + 1) + p.2.1 := by
  let α : Fin n → ℂ := fun k ↦ hInftyTaylorCoeff ((k : ℕ) + 1) f
  let P : HInftyBanachAlg (ball (0 : ℂ) 1) := ∑ k : Fin n, α k • hInftyCoord ^ ((k : ℕ) + 1)
  have hrem : f - P ∈ hInftyHigherDerivZeroSubalgebra 0 n := by
    rw [mem_hInftyHigherDerivZero_zero_iff_taylorCoeff]
    intro j
    rw [map_sub, map_sum, sum_posTaylorCoeff_fin, sub_self]
  refine ⟨(α, ⟨f - P, hrem⟩), by change f = P + (f - P); abel, ?_⟩
  rintro ⟨β, g⟩ hfg
  have hβ : β = α := by
    ext j
    have hj := congrArg (hInftyTaylorCoeff ((j : ℕ) + 1)) hfg
    rw [map_add, map_sum, (mem_hInftyHigherDerivZero_zero_iff_taylorCoeff.mp g.2) j, add_zero,
      sum_posTaylorCoeff_fin] at hj
    exact hj.symm
  subst hβ
  refine Prod.ext rfl (Subtype.ext ?_)
  change g.1 = f - P
  linear_combination -hfg

/-- Direct-sum decomposition $H^\infty(\mathbb{D}) = (\bigoplus_{k=1}^n \mathbb{C} z^k) \oplus
\mathcal{B}_0^n$. -/
theorem isCompl_posTaylorSpan_hInftyHigherDerivZeroSubalgebra (n : ℕ) :
    IsCompl (Submodule.span ℂ (Set.range fun k : Fin n ↦ hInftyCoord ^ ((k : ℕ) + 1)))
      (hInftyHigherDerivZeroSubalgebra 0 n).toSubmodule := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    intro f ⟨hf_span, hf_jet⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hf_span
    have huniq := (existsUnique_posTaylorSum_add_hInftyHigherDerivZeroSubalgebra n
      (∑ i : Fin n, c i • hInftyCoord ^ ((i : ℕ) + 1))).unique
      (y₁ := (c, 0)) (y₂ := (0, ⟨_, hf_jet⟩))
      (by change _ = _ + 0; rw [add_zero])
      (by simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, zero_add])
    have hc0 : c = 0 := congrArg Prod.fst huniq
    simp [hc0]
  · rw [eq_top_iff]
    intro f _
    obtain ⟨⟨α, g⟩, hfg, -⟩ := existsUnique_posTaylorSum_add_hInftyHigherDerivZeroSubalgebra n f
    rw [hfg]
    exact Submodule.add_mem_sup ((Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨α, rfl⟩) g.2

/-- Unique constant-plus-vanishing decomposition $H^\infty(\mathbb{D}) = \mathbb{C} \oplus
\mathcal{A}_0$: every $f \in H^\infty(\mathbb{D})$ decomposes uniquely as $c + g$ with
$c \in \mathbb{C}$ and $g \in \mathcal{A}_0$. -/
theorem existsUnique_add_hInftyEvalZeroSubalgebra (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃! p : ℂ × hInftyEvalZeroSubalgebra 0, f = algebraMap ℂ _ p.1 + p.2.1 := by
  let c := bcfZeroExtend f.1 0
  have hmem : f - algebraMap ℂ _ c ∈ hInftyEvalZeroSubalgebra 0 := by
    rw [mem_hInftyEvalZeroSubalgebra_iff]
    simpa only [Complex.UnitDisc.coe_zero,
      bcfZeroExtend_sub_of_mem _ _ (mem_ball_self zero_lt_one),
      bcfZeroExtend_algebraMap_of_mem _ (mem_ball_self zero_lt_one)] using sub_self c
  refine ⟨(c, ⟨f - algebraMap ℂ _ c, hmem⟩),
    by change f = algebraMap ℂ _ c + (f - algebraMap ℂ _ c); abel, ?_⟩
  rintro ⟨d, g⟩ hfg
  have hd : d = c := by
    have h0 := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ bcfZeroExtend F.1 0) hfg
    have hg0 : bcfZeroExtend g.1.1 0 = 0 := by
      simpa only [mem_hInftyEvalZeroSubalgebra_iff, Complex.UnitDisc.coe_zero] using g.2
    rw [bcfZeroExtend_add_of_mem _ _ (mem_ball_self zero_lt_one),
      bcfZeroExtend_algebraMap_of_mem _ (mem_ball_self zero_lt_one), hg0, add_zero] at h0
    exact h0.symm
  subst hd
  refine Prod.ext rfl (Subtype.ext ?_)
  change g.1 = f - algebraMap ℂ _ c
  linear_combination -hfg

/-- Direct-sum decomposition $H^\infty(\mathbb{D}) = \mathbb{C} \oplus \mathcal{A}_0$. -/
theorem isCompl_span_one_hInftyEvalZeroSubalgebra :
    IsCompl (Submodule.span ℂ {(1 : HInftyBanachAlg (ball (0 : ℂ) 1))})
      (hInftyEvalZeroSubalgebra 0).toSubmodule := by
  have hspan : (Set.range fun k : Fin 1 ↦ hInftyCoord ^ (k : ℕ)) = {1} := by
    ext x; simp
  simpa only [hspan, hInftyJetVanishingSubalgebra_one_eq] using
    isCompl_taylorSpan_hInftyJetVanishingSubalgebra 1

/-- Unique linear-plus-critical decomposition $H^\infty(\mathbb{D}) = \mathbb{C} z \oplus
\mathcal{B}_0$: every $f \in H^\infty(\mathbb{D})$ decomposes uniquely as $c z + g$ with
$c \in \mathbb{C}$ and $g \in \mathcal{B}_0$. -/
theorem existsUnique_smul_coord_add_hInftyDerivZeroSubalgebra
    (f : HInftyBanachAlg (ball (0 : ℂ) 1)) :
    ∃! p : ℂ × hInftyDerivZeroSubalgebra 0, f = p.1 • hInftyCoord + p.2.1 := by
  let c := deriv (bcfZeroExtend f.1) 0
  have hlin_deriv : ∀ a : ℂ, deriv (fun z : ℂ ↦ a * z) 0 = a := fun a ↦ by
    have hd : HasDerivAt (fun z : ℂ ↦ a * z) (a * 1) 0 := (hasDerivAt_id (0 : ℂ)).const_mul a
    simpa only [mul_one] using hd.deriv
  have hmem : f - c • hInftyCoord ∈ hInftyDerivZeroSubalgebra 0 := by
    have hev : bcfZeroExtend (f - c • hInftyCoord).1 =ᶠ[𝓝 (0 : ℂ)]
        bcfZeroExtend f.1 - fun z ↦ c * z := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      rw [Pi.sub_apply, bcfZeroExtend_sub_of_mem _ _ hz, bcfZeroExtend_smul_of_mem _ _ hz,
        bcfZeroExtend_hInftyCoord_of_mem hz]
    have hdiff_lin : DifferentiableAt ℂ (fun z : ℂ ↦ c * z) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul c).differentiableAt
    rw [mem_hInftyDerivZeroSubalgebra_iff, Complex.UnitDisc.coe_zero, hev.deriv_eq,
      deriv_sub (analyticAt_bcfZeroExtend_of_mem f (mem_ball_self zero_lt_one)).differentiableAt
        hdiff_lin, hlin_deriv c, sub_self]
  refine ⟨(c, ⟨f - c • hInftyCoord, hmem⟩),
    by change f = c • hInftyCoord + (f - c • hInftyCoord); abel, ?_⟩
  rintro ⟨d, g⟩ hfg
  have hd : d = c := by
    have hev : bcfZeroExtend (d • hInftyCoord + g.1).1 =ᶠ[𝓝 (0 : ℂ)]
        (fun z ↦ d * z) + bcfZeroExtend g.1.1 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)] with z hz
      rw [Pi.add_apply, bcfZeroExtend_add_of_mem _ _ hz, bcfZeroExtend_smul_of_mem _ _ hz,
        bcfZeroExtend_hInftyCoord_of_mem hz]
    have h0 := congrArg (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ deriv (bcfZeroExtend F.1) 0) hfg
    have hg0 : deriv (bcfZeroExtend g.1.1) 0 = 0 := by
      simpa only [mem_hInftyDerivZeroSubalgebra_iff, Complex.UnitDisc.coe_zero] using g.2
    have hdiff_lin : DifferentiableAt ℂ (fun z : ℂ ↦ d * z) 0 :=
      ((hasDerivAt_id (0 : ℂ)).const_mul d).differentiableAt
    rw [hev.deriv_eq, deriv_add hdiff_lin
      (analyticAt_bcfZeroExtend_of_mem g.1 (mem_ball_self zero_lt_one)).differentiableAt,
      hlin_deriv d, hg0, add_zero] at h0
    exact h0.symm
  subst hd
  refine Prod.ext rfl (Subtype.ext ?_)
  change g.1 = f - c • hInftyCoord
  linear_combination -hfg

/-- Direct-sum decomposition $H^\infty(\mathbb{D}) = \mathbb{C} z \oplus \mathcal{B}_0$. -/
theorem isCompl_span_coord_hInftyDerivZeroSubalgebra :
    IsCompl (Submodule.span ℂ {hInftyCoord}) (hInftyDerivZeroSubalgebra 0).toSubmodule := by
  have hspan : (Set.range fun k : Fin 1 ↦ hInftyCoord ^ ((k : ℕ) + 1)) = {hInftyCoord} := by
    ext x; simp
  simpa only [hspan, hInftyHigherDerivZeroSubalgebra_one_eq] using
    isCompl_posTaylorSpan_hInftyHigherDerivZeroSubalgebra 1

/-- Every $f \in A(\mathbb{D})$ decomposes uniquely as $\sum_{k=1}^n c_k z^k + g$ with
$g \in \tilde{\mathcal{B}}_0^n$. -/
theorem existsUnique_posTaylorSum_add_diskAlgebraHigherDerivZeroSubalgebra (n : ℕ)
    (f : DiskAlgebra) :
    ∃! p : (Fin n → ℂ) × diskAlgebraHigherDerivZeroSubalgebra 0 n,
      f = ∑ k : Fin n, p.1 k • diskCoord ^ ((k : ℕ) + 1) + p.2.1 := by
  let α : Fin n → ℂ := fun k ↦ hInftyTaylorCoeff ((k : ℕ) + 1) (diskAlgebraToHInfty f)
  let P : DiskAlgebra := ∑ k : Fin n, α k • diskCoord ^ ((k : ℕ) + 1)
  have hHP : ∀ c : Fin n → ℂ,
      diskAlgebraToHInfty (∑ k : Fin n, c k • diskCoord ^ ((k : ℕ) + 1)) =
        ∑ k : Fin n, c k • hInftyCoord ^ ((k : ℕ) + 1) := fun c ↦ by
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_pow, diskAlgebraToHInfty_diskCoord]
  have hrem : f - P ∈ diskAlgebraHigherDerivZeroSubalgebra 0 n := by
    rw [mem_diskAlgebraHigherDerivZeroSubalgebra_iff_toHInfty, map_sub, hHP α,
      mem_hInftyHigherDerivZero_zero_iff_taylorCoeff]
    intro j
    rw [map_sub, map_sum, sum_posTaylorCoeff_fin, sub_self]
  refine ⟨(α, ⟨f - P, hrem⟩), by change f = P + (f - P); abel, ?_⟩
  rintro ⟨β, g⟩ hfg
  have hβ : β = α := by
    ext j
    have hjH : diskAlgebraToHInfty f =
        ∑ k : Fin n, β k • hInftyCoord ^ ((k : ℕ) + 1) + diskAlgebraToHInfty g.1 := by
      have hmap := congrArg diskAlgebraToHInfty hfg
      rwa [map_add, hHP β] at hmap
    have hj := congrArg (hInftyTaylorCoeff ((j : ℕ) + 1)) hjH
    have hgH : diskAlgebraToHInfty g.1 ∈ hInftyHigherDerivZeroSubalgebra 0 n := g.2
    rw [map_add, map_sum, (mem_hInftyHigherDerivZero_zero_iff_taylorCoeff.mp hgH) j, add_zero,
      sum_posTaylorCoeff_fin] at hj
    exact hj.symm
  subst hβ
  refine Prod.ext rfl (Subtype.ext ?_)
  change g.1 = f - P
  linear_combination -hfg

end DirectSumDecompositions

end Papers.arxiv_2412_03245
