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

public import Papers.arxiv_2412_03245.JetOriginAutomorphisms

open scoped NonUnitalAlgEquiv

/-!
# Translated Jet Subalgebra Automorphisms and Non-Extendable Subalgebra Example

This module formalizes the translated jet and higher-derivative automorphism classifications at
arbitrary interior points $a \in \mathbb{D}$ and the non-extendable subalgebra automorphism
example from Section 2 of Behera, Maurya, and Muthukumar
(`arXiv:2412.03245v2`):

1. **Translated classifications at $a \in \mathbb{D}$ ($n \ge 1$)**: via the involutive Möbius
   isomorphism $C_{\tau_a}$, every algebra automorphism of $\mathcal{A}_a$, $\mathcal{B}_a$,
   $\mathcal{A}_a^n$, $\mathcal{B}_a^n$, $\tilde{\mathcal{A}}_a^n$, or
   $\tilde{\mathcal{B}}_a^n$ is induced by $\varphi = \tau_a \circ (e^{i\theta} z) \circ \tau_a$.
2. **Non-extendable subalgebra automorphism**: on
   $\mathcal{C} = \{f \in H^\infty(\mathbb{D}) : f(0) = 0 \land f(1/2) = 0\} \subseteq
   \mathcal{A}_0$, $C_{\tau_{1/2}}$ restricts to an involutive algebra automorphism of
   $\mathcal{C}$ that admits no extension to an algebra automorphism of $\mathcal{A}_0$.

## Main declarations

* `exists_nonUnitalAlgEquiv_hInftyEvalZero_iff`,
  `exists_nonUnitalAlgEquiv_hInftyDerivZero_iff`.
* `exists_nonUnitalAlgEquiv_hInftyJetVanishing_iff`,
  `exists_nonUnitalAlgEquiv_hInftyHigherDerivZero_iff`.
* `exists_nonUnitalAlgEquiv_diskAlgebraJetVanishing_iff`,
  `exists_nonUnitalAlgEquiv_diskAlgebraHigherDerivZero_iff`.
* `hInftyTwoPointZeroSubalgebra`, `hInftyTwoPointSwapAut`, `hInftyTwoPointSwapAut_trans_self`,
  `not_exists_evalZero_aut_extending_twoPointSwapAut`.

## Source correspondence

* `KRM_JMAA_Final.tex` (Section 2 `\label{sectionj}`,
  `arXiv:2412.03245v2`):
  - Proposition 2.4 (`\label{coroHa}`, lines 315–335):
    `bijOn_hInftyCompAut_evalZero_iff`, `existsUnique_circle_of_hInftyEvalZero_aut`,
    `exists_nonUnitalAlgEquiv_hInftyEvalZero_iff`, `bijOn_hInftyCompAut_derivZero_iff`,
    `existsUnique_circle_of_hInftyDerivZero_nonUnitalAut`,
    `existsUnique_circle_of_hInftyDerivZero_aut`, `exists_nonUnitalAlgEquiv_hInftyDerivZero_iff`.
  - Proposition 2.6 (`\label{coroH_an}`, lines 362–367):
    `bijOn_hInftyCompAut_specialDiscAut_jetVanishing`,
    `bijOn_hInftyCompAut_specialDiscAut_higherDerivZero`,
    `bijOn_hInftyCompAut_jetVanishing_iff`, `existsUnique_circle_of_hInftyJetVanishing_aut`,
    `exists_nonUnitalAlgEquiv_hInftyJetVanishing_iff`,
    `bijOn_hInftyCompAut_higherDerivZero_iff`,
    `existsUnique_circle_of_hInftyHigherDerivZero_nonUnitalAut`,
    `existsUnique_circle_of_hInftyHigherDerivZero_aut`,
    `exists_nonUnitalAlgEquiv_hInftyHigherDerivZero_iff`.
  - Corollary 2.7 (`\label{coroAD_an}`, lines 373–379):
    `bijOn_diskAlgebraCompAut_specialDiscAut_jetVanishing`,
    `bijOn_diskAlgebraCompAut_specialDiscAut_higherDerivZero`,
    `bijOn_diskAlgebraCompAut_jetVanishing_iff`,
    `existsUnique_circle_of_diskAlgebraJetVanishing_aut`,
    `exists_nonUnitalAlgEquiv_diskAlgebraJetVanishing_iff`,
    `bijOn_diskAlgebraCompAut_higherDerivZero_iff`,
    `existsUnique_circle_of_diskAlgebraHigherDerivZero_nonUnitalAut`,
    `existsUnique_circle_of_diskAlgebraHigherDerivZero_aut`,
    `exists_nonUnitalAlgEquiv_diskAlgebraHigherDerivZero_iff`.
  - Example 2.8 (lines 388–392):
    `hInftyTwoPointZeroSubalgebra`, `hInftyTwoPointZeroSubalgebra_le_evalZero`,
    `bijOn_hInftyCompAut_twoPointZeroSubalgebra`, `hInftyTwoPointSwapAut`,
    `hInftyTwoPointSwapAut_trans_self`, `not_exists_evalZero_aut_extending_twoPointSwapAut`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_03245

open Complex Set Metric Filter
open scoped ComplexConjugate Topology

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

private noncomputable def nonUnitalAlgEquivOfEq {R A : Type*} [CommSemiring R]
    [NonUnitalSemiring A] [Module R A] (S₁ S₂ : NonUnitalSubalgebra R A)
    (h : (S₁ : Set A) = S₂) : S₁ ≃ₙₐ[R] S₂ where
  toFun x := ⟨x.1, Set.ext_iff.mp h x.1 |>.mp x.2⟩
  invFun y := ⟨y.1, Set.ext_iff.mp h y.1 |>.mpr y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

private noncomputable def subalgebraNonUnitalEquivOfEq {R A : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] (S₁ S₂ : Subalgebra R A) (h : S₁ = S₂) :
    S₁ ≃ₙₐ[R] S₂ where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun y := ⟨y.1, h.symm ▸ y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-! ### 5. Translated classifications at $a \in \mathbb{D}$ on $H^\infty(\mathbb{D})$ and
$A(\mathbb{D})$ -/

section TranslatedClassifications

private lemma bijOn_hInftyCompAut_mobius_jetVanishing (a : Complex.UnitDisc) (n : ℕ) :
    BijOn (hInftyCompAut (specialDiscAut a)) (hInftyJetVanishingSubalgebra a n)
      (hInftyJetVanishingSubalgebra 0 n) := by
  have hBij_symm : BijOn (hInftyCompAut (specialDiscAut a))
      (hInftyJetVanishingSubalgebra 0 n) (hInftyJetVanishingSubalgebra a n) := by
    have hmaps_to : ∀ (b c : Complex.UnitDisc),
        discAutMap (specialDiscAut a) (b : ℂ) = (c : ℂ) →
        MapsTo (hInftyCompAut (specialDiscAut a))
          (hInftyJetVanishingSubalgebra c n) (hInftyJetVanishingSubalgebra b n) := by
      intro b c hbc f hf
      rw [SetLike.mem_coe, mem_hInftyJetVanishingSubalgebra_iff,
        forall_iteratedDeriv_bcfZeroExtend_eq_zero_iff] at hf ⊢
      have hev : bcfZeroExtend (hInftyCompAut (specialDiscAut a) f).1 =ᶠ[𝓝 (b : ℂ)]
          bcfZeroExtend f.1 ∘ discAutMap (specialDiscAut a) :=
        eventually_of_mem (isOpen_ball.mem_nhds (coe_unitDisc_mem_ball b)) fun _ hz ↦
          bcfZeroExtend_hInftyCompAut_of_mem (specialDiscAut a) f hz
      have hφ_ana : AnalyticAt ℂ (discAutMap (specialDiscAut a)) (b : ℂ) :=
        analyticOnNhd_discAutMap_closedBall _ _ (ball_subset_closedBall (coe_unitDisc_mem_ball b))
      have hφ_deriv : deriv (discAutMap (specialDiscAut a)) (b : ℂ) ≠ 0 :=
        deriv_discAutMap_ne_zero_of_mem_closedBall _
          (ball_subset_closedBall (coe_unitDisc_mem_ball b))
      rw [analyticOrderAt_congr hev, analyticOrderAt_comp_of_deriv_ne_zero hφ_ana hφ_deriv, hbc]
      exact hf
    have ha0 : discAutMap (specialDiscAut a) (a : ℂ) = (0 : Complex.UnitDisc) := by
      simp
    have h0a : discAutMap (specialDiscAut a) ((0 : Complex.UnitDisc) : ℂ) = (a : ℂ) := by
      simp
    refine (bijOn_algEquiv_iff _ _
      (hInftyCompAut (specialDiscAut a))).mpr ⟨hmaps_to a 0 ha0, ?_⟩
    simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hmaps_to 0 a h0a
  have hinv := (bijOn_algEquiv_iff _ _
    (hInftyCompAut (specialDiscAut a))).mp hBij_symm
  refine (bijOn_algEquiv_iff _ _
    (hInftyCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
  · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.2
  · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.1

private lemma bijOn_hInftyCompAut_mobius_higherDerivZero (a : Complex.UnitDisc) (n : ℕ) :
    BijOn (hInftyCompAut (specialDiscAut a)) (hInftyHigherDerivZeroSubalgebra a n)
      (hInftyHigherDerivZeroSubalgebra 0 n) := by
  have hJ := bijOn_hInftyCompAut_mobius_jetVanishing a (n + 1)
  have hJ_symm := (bijOn_algEquiv_iff _ _
    (hInftyCompAut (specialDiscAut a))).mp hJ
  have hmaps_a0 : MapsTo (hInftyCompAut (specialDiscAut a))
      (hInftyHigherDerivZeroSubalgebra a n) (hInftyHigherDerivZeroSubalgebra 0 n) := by
    intro f hf
    rw [SetLike.mem_coe, mem_hInftyHigherDerivZeroSubalgebra_iff_sub_mem_jet] at hf ⊢
    have hval : bcfZeroExtend (hInftyCompAut (specialDiscAut a) f).1 (0 : Complex.UnitDisc) =
        bcfZeroExtend f.1 (a : ℂ) := by
      rw [Complex.UnitDisc.coe_zero, bcfZeroExtend_hInftyCompAut_of_mem _ _
        (mem_ball_self zero_lt_one), discAutMap_specialDiscAut_zero]
    rw [hval, ← AlgEquiv.commutes (hInftyCompAut (specialDiscAut a))
        (bcfZeroExtend f.1 (a : ℂ)), ← map_sub]
    exact hJ.mapsTo hf
  have hmaps_0a : MapsTo (hInftyCompAut (specialDiscAut a))
      (hInftyHigherDerivZeroSubalgebra 0 n) (hInftyHigherDerivZeroSubalgebra a n) := by
    intro f hf
    rw [SetLike.mem_coe, mem_hInftyHigherDerivZeroSubalgebra_iff_sub_mem_jet] at hf ⊢
    have hval : bcfZeroExtend (hInftyCompAut (specialDiscAut a) f).1 (a : ℂ) =
        bcfZeroExtend f.1 (0 : Complex.UnitDisc) := by
      rw [Complex.UnitDisc.coe_zero, bcfZeroExtend_hInftyCompAut_of_mem _ _
        (coe_unitDisc_mem_ball a), discAutMap_specialDiscAut_self]
    rw [hval, ← AlgEquiv.commutes (hInftyCompAut (specialDiscAut a))
        (bcfZeroExtend f.1 (0 : Complex.UnitDisc)), ← map_sub]
    have hback := hJ_symm.2 hf
    rw [hInftyCompAut_symm, specialDiscAut_inv] at hback
    exact hback
  refine (bijOn_algEquiv_iff
    (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
    (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
    (hInftyCompAut (specialDiscAut a))).mpr ⟨hmaps_a0, ?_⟩
  rw [hInftyCompAut_symm, specialDiscAut_inv]
  exact hmaps_0a

private lemma bijOn_diskAlgebraCompAut_mobius_jetVanishing (a : Complex.UnitDisc) (n : ℕ) :
    BijOn (diskAlgebraCompAut (specialDiscAut a)) (diskAlgebraJetVanishingSubalgebra a n)
      (diskAlgebraJetVanishingSubalgebra 0 n) := by
  have hH := bijOn_hInftyCompAut_mobius_jetVanishing a n
  have hH_symm := (bijOn_algEquiv_iff _ _
    (hInftyCompAut (specialDiscAut a))).mp hH
  refine (bijOn_algEquiv_iff _ _
    (diskAlgebraCompAut (specialDiscAut a))).mpr ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty,
      diskAlgebraToHInfty_diskAlgebraCompAut]
    exact hH.mapsTo (mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty.mp hf)
  · rw [SetLike.mem_coe, mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty,
      diskAlgebraCompAut_symm, diskAlgebraToHInfty_diskAlgebraCompAut]
    have hinv := hH_symm.2 (mem_diskAlgebraJetVanishingSubalgebra_iff_toHInfty.mp hf)
    simpa only [hInftyCompAut_symm, SetLike.mem_coe] using hinv

private lemma bijOn_diskAlgebraCompAut_mobius_higherDerivZero (a : Complex.UnitDisc) (n : ℕ) :
    BijOn (diskAlgebraCompAut (specialDiscAut a))
      (diskAlgebraHigherDerivZeroSubalgebra a n) (diskAlgebraHigherDerivZeroSubalgebra 0 n) := by
  have hH := bijOn_hInftyCompAut_mobius_higherDerivZero a n
  have hH_symm := (bijOn_algEquiv_iff
    (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
    (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
    (hInftyCompAut (specialDiscAut a))).mp hH
  refine (bijOn_algEquiv_iff
    (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
    (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
    (diskAlgebraCompAut (specialDiscAut a))).mpr ⟨fun f hf ↦ ?_, fun f hf ↦ ?_⟩
  · change diskAlgebraToHInfty (diskAlgebraCompAut (specialDiscAut a) f) ∈
      hInftyHigherDerivZeroSubalgebra 0 n
    rw [diskAlgebraToHInfty_diskAlgebraCompAut]
    exact hH.mapsTo (mem_diskAlgebraHigherDerivZeroSubalgebra_iff_toHInfty.mp hf)
  · change diskAlgebraToHInfty ((diskAlgebraCompAut (specialDiscAut a)).symm f) ∈
      hInftyHigherDerivZeroSubalgebra a n
    rw [diskAlgebraCompAut_symm, diskAlgebraToHInfty_diskAlgebraCompAut]
    have hinv := hH_symm.2 (mem_diskAlgebraHigherDerivZeroSubalgebra_iff_toHInfty.mp hf)
    simpa only [hInftyCompAut_symm, SetLike.mem_coe, Subalgebra.mem_toNonUnitalSubalgebra]
      using hinv

private lemma specialDiscAut_conj_conj (a : Complex.UnitDisc) (φ : TauCeti.unitDiscAut) :
    (specialDiscAut a * ((specialDiscAut a * φ) * specialDiscAut a)) * specialDiscAut a = φ := by
  calc (specialDiscAut a * ((specialDiscAut a * φ) * specialDiscAut a)) * specialDiscAut a
      = ((specialDiscAut a * specialDiscAut a) * φ) * (specialDiscAut a * specialDiscAut a) := by
          simp only [mul_assoc]
    _ = φ := by simp only [specialDiscAut_mul_self, one_mul, mul_one]

private lemma existsUnique_circle_of_conj_mobius {B : Type*} [CommRing B] [Algebra ℂ B]
    (compAut : TauCeti.unitDiscAut → B ≃ₐ[ℂ] B)
    (hmul : ∀ (φ₁ φ₂ : TauCeti.unitDiscAut) (x : B),
      compAut (φ₁ * φ₂) x = compAut φ₂ (compAut φ₁ x))
    (hone : compAut 1 = AlgEquiv.refl)
    (hsymm : ∀ φ : TauCeti.unitDiscAut, (compAut φ).symm = compAut φ⁻¹)
    {S_a S_0 : NonUnitalSubalgebra ℂ B} (a : Complex.UnitDisc)
    (hBij : BijOn (compAut (specialDiscAut a)) S_a S_0)
    (hZero : ∀ T₀ : S_0 ≃ₙₐ[ℂ] S_0,
      ∃! u : Circle, ∀ g : S_0, (T₀ g : B) = compAut (discRotation u) g.1)
    (T : S_a ≃ₙₐ[ℂ] S_a) :
    ∃! u : Circle, ∀ f : S_a,
      (T f : B) = compAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 := by
  let C : S_a ≃ₙₐ[ℂ] S_0 := equivOfBijOn hBij
  let T₀ : S_0 ≃ₙₐ[ℂ] S_0 := (C.symm.trans T).trans C
  obtain ⟨u, hu, huniq⟩ := hZero T₀
  have hT_eq : ∀ f : S_a,
      (T f : B) = compAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 := by
    intro f
    have h0 := hu (C f)
    have hL : (T₀ (C f) : B) = compAut (specialDiscAut a) (T f).1 := by
      change (C (T (C.symm (C f))) : B) = _
      rw [NonUnitalAlgEquiv.symm_apply_apply C f]
      rfl
    have hR : compAut (discRotation u) (C f).1 =
        compAut (specialDiscAut a * discRotation u) f.1 :=
      (hmul (specialDiscAut a) (discRotation u) f.1).symm
    rw [hL, hR] at h0
    have h1 := congrArg (compAut (specialDiscAut a)) h0
    rw [← hmul, specialDiscAut_mul_self, hone] at h1
    change (T f : B) = _ at h1
    rwa [← hmul] at h1
  refine ⟨u, hT_eq, fun v hv ↦ huniq v fun g ↦ ?_⟩
  have h1 := hv (C.symm g)
  have hC_symm : (C.symm g).1 = compAut (specialDiscAut a) g.1 := by
    dsimp only [C]
    rw [coe_equivOfBijOn_symm_apply, hsymm, specialDiscAut_inv]
  have hL : (T₀ g : B) = compAut (specialDiscAut a) (T (C.symm g)).1 := rfl
  rw [hL, h1, hC_symm, ← hmul, ← hmul,
    mul_assoc (specialDiscAut a * discRotation v), specialDiscAut_mul_self, mul_one,
    ← mul_assoc, specialDiscAut_mul_self, one_mul]

/-- For any $a \in \mathbb{D}$, $n \ge 1$, and $u \in S^1$, composition with
$\tau_a \circ (u z) \circ \tau_a$ maps $\mathcal{A}_a^n$ bijectively onto itself. -/
theorem bijOn_hInftyCompAut_specialDiscAut_jetVanishing (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n) (u : Circle) :
    BijOn (hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a))
      (hInftyJetVanishingSubalgebra a n) (hInftyJetVanishingSubalgebra a n) := by
  have h1 := bijOn_hInftyCompAut_mobius_jetVanishing a n
  have h2 := (bijOn_hInftyCompAut_jetVanishing_zero_iff hn (discRotation u)).mpr ⟨u, rfl⟩
  have h3 : BijOn (hInftyCompAut (specialDiscAut a))
      (hInftyJetVanishingSubalgebra 0 n) (hInftyJetVanishingSubalgebra a n) := by
    have hinv := (bijOn_algEquiv_iff _ _
      (hInftyCompAut (specialDiscAut a))).mp h1
    refine (bijOn_algEquiv_iff _ _
      (hInftyCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
    · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.2
    · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.1
  have hcomp := (h3.comp h2).comp h1
  refine hcomp.congr (fun f _ ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, hInftyCompAut_mul_apply, hInftyCompAut_mul_apply]

/-- For any $a \in \mathbb{D}$, $n \ge 1$, and $u \in S^1$, composition with
$\tau_a \circ (u z) \circ \tau_a$ maps $\mathcal{B}_a^n$ bijectively onto itself. -/
theorem bijOn_hInftyCompAut_specialDiscAut_higherDerivZero (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n) (u : Circle) :
    BijOn (hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a))
      (hInftyHigherDerivZeroSubalgebra a n) (hInftyHigherDerivZeroSubalgebra a n) := by
  have h1 := bijOn_hInftyCompAut_mobius_higherDerivZero a n
  have h2 := (bijOn_hInftyCompAut_higherDerivZero_zero_iff hn (discRotation u)).mpr ⟨u, rfl⟩
  have h3 : BijOn (hInftyCompAut (specialDiscAut a))
      (hInftyHigherDerivZeroSubalgebra 0 n) (hInftyHigherDerivZeroSubalgebra a n) := by
    have hinv := (bijOn_algEquiv_iff
      (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (hInftyCompAut (specialDiscAut a))).mp h1
    refine (bijOn_algEquiv_iff
      (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (hInftyCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
    · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.2
    · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.1
  have hcomp := (h3.comp h2).comp h1
  refine hcomp.congr (fun f _ ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, hInftyCompAut_mul_apply, hInftyCompAut_mul_apply]

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\mathcal{A}_a^n$ ($n \ge 1$)
bijectively onto itself if and only if $\varphi = \tau_a \circ (u z) \circ \tau_a$ for some
$u \in S^1$. -/
theorem bijOn_hInftyCompAut_jetVanishing_iff (a : Complex.UnitDisc) {n : ℕ} (hn : 1 ≤ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyJetVanishingSubalgebra a n)
        (hInftyJetVanishingSubalgebra a n) ↔
      ∃ u : Circle, φ = (specialDiscAut a * discRotation u) * specialDiscAut a := by
  let ψ : TauCeti.unitDiscAut := (specialDiscAut a * φ) * specialDiscAut a
  have hφ_eq : φ = (specialDiscAut a * ψ) * specialDiscAut a :=
    (specialDiscAut_conj_conj a φ).symm
  have hmob := bijOn_hInftyCompAut_mobius_jetVanishing a n
  have hmob_inv : BijOn (hInftyCompAut (specialDiscAut a))
      (hInftyJetVanishingSubalgebra 0 n) (hInftyJetVanishingSubalgebra a n) := by
    have hinv := (bijOn_algEquiv_iff _ _
      (hInftyCompAut (specialDiscAut a))).mp hmob
    refine (bijOn_algEquiv_iff _ _
      (hInftyCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
    · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.2
    · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.1
  constructor
  · intro hBij
    have hψ_bij : BijOn (hInftyCompAut ψ) (hInftyJetVanishingSubalgebra 0 n)
        (hInftyJetVanishingSubalgebra 0 n) :=
      ((hmob.comp hBij).comp hmob_inv).congr fun f _ ↦ by
        simp only [Function.comp_apply, ψ, hInftyCompAut_mul_apply]
    obtain ⟨u, hu⟩ := (bijOn_hInftyCompAut_jetVanishing_zero_iff hn ψ).mp hψ_bij
    exact ⟨u, by rw [hφ_eq, hu]⟩
  · rintro ⟨u, rfl⟩
    exact bijOn_hInftyCompAut_specialDiscAut_jetVanishing a hn u

/-- Every algebra automorphism $T$ of $\mathcal{A}_a^n$ ($n \ge 1$) is induced by a unique
rotation $u \in S^1$ conjugated by $\tau_a$:
$T(f) = f \circ (\tau_a \circ (u z) \circ \tau_a)$. -/
theorem existsUnique_circle_of_hInftyJetVanishing_aut (a : Complex.UnitDisc) {n : ℕ} (hn : 1 ≤ n)
    (T : hInftyJetVanishingSubalgebra a n ≃ₙₐ[ℂ] hInftyJetVanishingSubalgebra a n) :
    ∃! u : Circle, ∀ f : hInftyJetVanishingSubalgebra a n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 :=
  existsUnique_circle_of_conj_mobius hInftyCompAut hInftyCompAut_mul_apply hInftyCompAut_one
    hInftyCompAut_symm a (bijOn_hInftyCompAut_mobius_jetVanishing a n)
    (existsUnique_circle_of_hInftyJetVanishing_zero_aut hn) T

/-- **Characterization of automorphisms of $\mathcal{A}_a^n$** ($n \ge 1$): a map
$T : \mathcal{A}_a^n \to \mathcal{A}_a^n$ is an algebra automorphism if and only if
$T(f) = f \circ (\tau_a \circ (u z) \circ \tau_a)$ for some $u \in S^1$. -/
theorem exists_nonUnitalAlgEquiv_hInftyJetVanishing_iff (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n) (T : hInftyJetVanishingSubalgebra a n → hInftyJetVanishingSubalgebra a n) :
    (∃ e : hInftyJetVanishingSubalgebra a n ≃ₙₐ[ℂ] hInftyJetVanishingSubalgebra a n, ⇑e = T) ↔
      ∃ u : Circle, ∀ f : hInftyJetVanishingSubalgebra a n,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
          hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a)
            f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyJetVanishing_aut a hn e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · refine ⟨equivOfBijOn
        (bijOn_hInftyCompAut_specialDiscAut_jetVanishing a hn u),
      funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\mathcal{A}_a$ bijectively onto
itself if and only if $\varphi = \tau_a \circ (u z) \circ \tau_a$ for some $u \in S^1$. -/
theorem bijOn_hInftyCompAut_evalZero_iff (a : Complex.UnitDisc) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyEvalZeroSubalgebra a) (hInftyEvalZeroSubalgebra a) ↔
      ∃ u : Circle, φ = (specialDiscAut a * discRotation u) * specialDiscAut a := by
  simpa only [hInftyJetVanishingSubalgebra_one_eq] using
    bijOn_hInftyCompAut_jetVanishing_iff a (n := 1) le_rfl φ

/-- Every algebra automorphism $T$ of $\mathcal{A}_a$ is induced by a unique rotation $u \in S^1$
conjugated by $\tau_a$. -/
theorem existsUnique_circle_of_hInftyEvalZero_aut (a : Complex.UnitDisc)
    (T : hInftyEvalZeroSubalgebra a ≃ₙₐ[ℂ] hInftyEvalZeroSubalgebra a) :
    ∃! u : Circle, ∀ f : hInftyEvalZeroSubalgebra a,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 := by
  let e : hInftyEvalZeroSubalgebra a ≃ₙₐ[ℂ] hInftyJetVanishingSubalgebra a 1 :=
    nonUnitalAlgEquivOfEq _ _ (congrArg SetLike.coe (hInftyJetVanishingSubalgebra_one_eq a).symm)
  obtain ⟨u, hu, huniq⟩ := existsUnique_circle_of_hInftyJetVanishing_aut a (n := 1) le_rfl
    ((e.symm.trans T).trans e)
  refine ⟨u, fun f ↦ ?_, fun v hv ↦ huniq v fun g ↦ ?_⟩
  · have h1 := hu (e f)
    change ((e (T f) : hInftyJetVanishingSubalgebra a 1) : HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) (e f).1 at h1
    exact h1
  · exact hv (e.symm g)

/-- **Characterization of automorphisms of $\mathcal{A}_a$**: a map
$T : \mathcal{A}_a \to \mathcal{A}_a$ is an algebra automorphism if and only if
$T(f) = f \circ (\tau_a \circ (u z) \circ \tau_a)$ for some $u \in S^1$. -/
theorem exists_nonUnitalAlgEquiv_hInftyEvalZero_iff (a : Complex.UnitDisc)
    (T : hInftyEvalZeroSubalgebra a → hInftyEvalZeroSubalgebra a) :
    (∃ e : hInftyEvalZeroSubalgebra a ≃ₙₐ[ℂ] hInftyEvalZeroSubalgebra a, ⇑e = T) ↔
      ∃ u : Circle, ∀ f : hInftyEvalZeroSubalgebra a,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
          hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a)
            f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyEvalZero_aut a e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · have hBij := (bijOn_hInftyCompAut_evalZero_iff a
      ((specialDiscAut a * discRotation u) * specialDiscAut a)).mpr ⟨u, rfl⟩
    refine ⟨equivOfBijOn hBij, funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\mathcal{B}_a^n$ ($n \ge 1$)
bijectively onto itself if and only if $\varphi = \tau_a \circ (u z) \circ \tau_a$ for some
$u \in S^1$. -/
theorem bijOn_hInftyCompAut_higherDerivZero_iff (a : Complex.UnitDisc) {n : ℕ} (hn : 1 ≤ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyHigherDerivZeroSubalgebra a n)
        (hInftyHigherDerivZeroSubalgebra a n) ↔
      ∃ u : Circle, φ = (specialDiscAut a * discRotation u) * specialDiscAut a := by
  let ψ : TauCeti.unitDiscAut := (specialDiscAut a * φ) * specialDiscAut a
  have hφ_eq : φ = (specialDiscAut a * ψ) * specialDiscAut a :=
    (specialDiscAut_conj_conj a φ).symm
  have hmob := bijOn_hInftyCompAut_mobius_higherDerivZero a n
  have hmob_inv : BijOn (hInftyCompAut (specialDiscAut a))
      (hInftyHigherDerivZeroSubalgebra 0 n) (hInftyHigherDerivZeroSubalgebra a n) := by
    have hinv := (bijOn_algEquiv_iff
      (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (hInftyCompAut (specialDiscAut a))).mp hmob
    refine (bijOn_algEquiv_iff
      (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (hInftyCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
    · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.2
    · simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hinv.1
  constructor
  · intro hBij
    have hψ_bij : BijOn (hInftyCompAut ψ) (hInftyHigherDerivZeroSubalgebra 0 n)
        (hInftyHigherDerivZeroSubalgebra 0 n) :=
      ((hmob.comp hBij).comp hmob_inv).congr fun f _ ↦ by
        simp only [Function.comp_apply, ψ, hInftyCompAut_mul_apply]
    obtain ⟨u, hu⟩ := (bijOn_hInftyCompAut_higherDerivZero_zero_iff hn ψ).mp hψ_bij
    exact ⟨u, by rw [hφ_eq, hu]⟩
  · rintro ⟨u, rfl⟩
    exact bijOn_hInftyCompAut_specialDiscAut_higherDerivZero a hn u

/-- Every algebra automorphism $T$ of $\mathcal{B}_a^n$ ($n \ge 1$) is induced by a unique
rotation $u \in S^1$ conjugated by $\tau_a$. -/
theorem existsUnique_circle_of_hInftyHigherDerivZero_nonUnitalAut (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : hInftyHigherDerivZeroSubalgebra a n ≃ₙₐ[ℂ] hInftyHigherDerivZeroSubalgebra a n) :
    ∃! u : Circle, ∀ f : hInftyHigherDerivZeroSubalgebra a n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 :=
  existsUnique_circle_of_conj_mobius hInftyCompAut hInftyCompAut_mul_apply hInftyCompAut_one
    hInftyCompAut_symm
    (S_a := (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra)
    (S_0 := (hInftyHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra)
    a (bijOn_hInftyCompAut_mobius_higherDerivZero a n)
    (existsUnique_circle_of_hInftyHigherDerivZero_zero_nonUnitalAut hn) T

/-- Unital `AlgEquiv` version of `existsUnique_circle_of_hInftyHigherDerivZero_nonUnitalAut`. -/
theorem existsUnique_circle_of_hInftyHigherDerivZero_aut (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : hInftyHigherDerivZeroSubalgebra a n ≃ₐ[ℂ] hInftyHigherDerivZeroSubalgebra a n) :
    ∃! u : Circle, ∀ f : hInftyHigherDerivZeroSubalgebra a n,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 :=
  existsUnique_circle_of_hInftyHigherDerivZero_nonUnitalAut a hn (toNonUnitalAlgEquiv T)

/-- **Characterization of automorphisms of $\mathcal{B}_a^n$** ($n \ge 1$): a map
$T : \mathcal{B}_a^n \to \mathcal{B}_a^n$ is an algebra automorphism if and only if
$T(f) = f \circ (\tau_a \circ (u z) \circ \tau_a)$ for some $u \in S^1$. -/
theorem exists_nonUnitalAlgEquiv_hInftyHigherDerivZero_iff (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : hInftyHigherDerivZeroSubalgebra a n → hInftyHigherDerivZeroSubalgebra a n) :
    (∃ e : hInftyHigherDerivZeroSubalgebra a n ≃ₙₐ[ℂ] hInftyHigherDerivZeroSubalgebra a n,
        ⇑e = T) ↔
      ∃ u : Circle, ∀ f : hInftyHigherDerivZeroSubalgebra a n,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
          hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a)
            f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyHigherDerivZero_nonUnitalAut a hn e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · refine ⟨equivOfBijOn
        (S₁ := (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra)
        (S₂ := (hInftyHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra)
        (bijOn_hInftyCompAut_specialDiscAut_higherDerivZero a hn u),
      funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\mathcal{B}_a$ bijectively onto
itself if and only if $\varphi = \tau_a \circ (u z) \circ \tau_a$ for some $u \in S^1$. -/
theorem bijOn_hInftyCompAut_derivZero_iff (a : Complex.UnitDisc) (φ : TauCeti.unitDiscAut) :
    BijOn (hInftyCompAut φ) (hInftyDerivZeroSubalgebra a) (hInftyDerivZeroSubalgebra a) ↔
      ∃ u : Circle, φ = (specialDiscAut a * discRotation u) * specialDiscAut a := by
  simpa only [hInftyHigherDerivZeroSubalgebra_one_eq] using
    bijOn_hInftyCompAut_higherDerivZero_iff a (n := 1) le_rfl φ

/-- Every algebra automorphism $T$ of $\mathcal{B}_a$ is induced by a unique rotation $u \in S^1$
conjugated by $\tau_a$. -/
theorem existsUnique_circle_of_hInftyDerivZero_nonUnitalAut (a : Complex.UnitDisc)
    (T : hInftyDerivZeroSubalgebra a ≃ₙₐ[ℂ] hInftyDerivZeroSubalgebra a) :
    ∃! u : Circle, ∀ f : hInftyDerivZeroSubalgebra a,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 := by
  let e : hInftyDerivZeroSubalgebra a ≃ₙₐ[ℂ] hInftyHigherDerivZeroSubalgebra a 1 :=
    subalgebraNonUnitalEquivOfEq _ _ (hInftyHigherDerivZeroSubalgebra_one_eq a).symm
  obtain ⟨u, hu, huniq⟩ := existsUnique_circle_of_hInftyHigherDerivZero_nonUnitalAut a (n := 1)
    le_rfl ((e.symm.trans T).trans e)
  refine ⟨u, fun f ↦ ?_, fun v hv ↦ huniq v fun g ↦ ?_⟩
  · have h1 := hu (e f)
    change ((e (T f) : hInftyHigherDerivZeroSubalgebra a 1) :
        HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) (e f).1 at h1
    exact h1
  · exact hv (e.symm g)

/-- Unital `AlgEquiv` version of `existsUnique_circle_of_hInftyDerivZero_nonUnitalAut`. -/
theorem existsUnique_circle_of_hInftyDerivZero_aut (a : Complex.UnitDisc)
    (T : hInftyDerivZeroSubalgebra a ≃ₐ[ℂ] hInftyDerivZeroSubalgebra a) :
    ∃! u : Circle, ∀ f : hInftyDerivZeroSubalgebra a,
      (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
        hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 :=
  existsUnique_circle_of_hInftyDerivZero_nonUnitalAut a (toNonUnitalAlgEquiv T)

/-- **Characterization of automorphisms of $\mathcal{B}_a$**: a map
$T : \mathcal{B}_a \to \mathcal{B}_a$ is an algebra automorphism if and only if
$T(f) = f \circ (\tau_a \circ (u z) \circ \tau_a)$ for some $u \in S^1$. -/
theorem exists_nonUnitalAlgEquiv_hInftyDerivZero_iff (a : Complex.UnitDisc)
    (T : hInftyDerivZeroSubalgebra a → hInftyDerivZeroSubalgebra a) :
    (∃ e : hInftyDerivZeroSubalgebra a ≃ₙₐ[ℂ] hInftyDerivZeroSubalgebra a, ⇑e = T) ↔
      ∃ u : Circle, ∀ f : hInftyDerivZeroSubalgebra a,
        (T f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
          hInftyCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a)
            f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyDerivZero_nonUnitalAut a e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · have hBij := (bijOn_hInftyCompAut_derivZero_iff a
      ((specialDiscAut a * discRotation u) * specialDiscAut a)).mpr ⟨u, rfl⟩
    refine ⟨equivOfBijOn
        (S₁ := (hInftyDerivZeroSubalgebra a).toNonUnitalSubalgebra)
        (S₂ := (hInftyDerivZeroSubalgebra a).toNonUnitalSubalgebra) hBij,
      funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

/-! #### Disc algebra counterparts $\tilde{\mathcal{A}}_a^n$ and $\tilde{\mathcal{B}}_a^n$ -/


/-- For any $a \in \mathbb{D}$, $n \ge 1$, and $u \in S^1$, composition with
$\tau_a \circ (u z) \circ \tau_a$ maps $\tilde{\mathcal{A}}_a^n$ bijectively onto itself. -/
theorem bijOn_diskAlgebraCompAut_specialDiscAut_jetVanishing (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n) (u : Circle) :
    BijOn (diskAlgebraCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a))
      (diskAlgebraJetVanishingSubalgebra a n) (diskAlgebraJetVanishingSubalgebra a n) := by
  have h1 := bijOn_diskAlgebraCompAut_mobius_jetVanishing a n
  have h2 := (bijOn_diskAlgebraCompAut_jetVanishing_zero_iff hn (discRotation u)).mpr ⟨u, rfl⟩
  have h3 : BijOn (diskAlgebraCompAut (specialDiscAut a))
      (diskAlgebraJetVanishingSubalgebra 0 n) (diskAlgebraJetVanishingSubalgebra a n) := by
    have hinv := (bijOn_algEquiv_iff _ _
      (diskAlgebraCompAut (specialDiscAut a))).mp h1
    refine (bijOn_algEquiv_iff _ _
      (diskAlgebraCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
    · simpa only [diskAlgebraCompAut_symm, specialDiscAut_inv] using hinv.2
    · simpa only [diskAlgebraCompAut_symm, specialDiscAut_inv] using hinv.1
  refine ((h3.comp h2).comp h1).congr (fun f _ ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, diskAlgebraCompAut_mul_apply,
    diskAlgebraCompAut_mul_apply]

/-- For any $a \in \mathbb{D}$, $n \ge 1$, and $u \in S^1$, composition with
$\tau_a \circ (u z) \circ \tau_a$ maps $\tilde{\mathcal{B}}_a^n$ bijectively onto itself. -/
theorem bijOn_diskAlgebraCompAut_specialDiscAut_higherDerivZero (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n) (u : Circle) :
    BijOn (diskAlgebraCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a))
      (diskAlgebraHigherDerivZeroSubalgebra a n) (diskAlgebraHigherDerivZeroSubalgebra a n) := by
  have h1 := bijOn_diskAlgebraCompAut_mobius_higherDerivZero a n
  have h2 := (bijOn_diskAlgebraCompAut_higherDerivZero_zero_iff hn (discRotation u)).mpr ⟨u, rfl⟩
  have h3 : BijOn (diskAlgebraCompAut (specialDiscAut a))
      (diskAlgebraHigherDerivZeroSubalgebra 0 n) (diskAlgebraHigherDerivZeroSubalgebra a n) := by
    have hinv := (bijOn_algEquiv_iff
      (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (diskAlgebraCompAut (specialDiscAut a))).mp h1
    refine (bijOn_algEquiv_iff
      (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (diskAlgebraCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
    · simpa only [diskAlgebraCompAut_symm, specialDiscAut_inv] using hinv.2
    · simpa only [diskAlgebraCompAut_symm, specialDiscAut_inv] using hinv.1
  refine ((h3.comp h2).comp h1).congr (fun f _ ↦ ?_)
  rw [Function.comp_apply, Function.comp_apply, diskAlgebraCompAut_mul_apply,
    diskAlgebraCompAut_mul_apply]

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\tilde{\mathcal{A}}_a^n$
($n \ge 1$) bijectively onto itself if and only if $\varphi = \tau_a \circ (u z) \circ \tau_a$ for
some $u \in S^1$. -/
theorem bijOn_diskAlgebraCompAut_jetVanishing_iff (a : Complex.UnitDisc) {n : ℕ} (hn : 1 ≤ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (diskAlgebraCompAut φ) (diskAlgebraJetVanishingSubalgebra a n)
        (diskAlgebraJetVanishingSubalgebra a n) ↔
      ∃ u : Circle, φ = (specialDiscAut a * discRotation u) * specialDiscAut a := by
  let ψ : TauCeti.unitDiscAut := (specialDiscAut a * φ) * specialDiscAut a
  have hφ_eq : φ = (specialDiscAut a * ψ) * specialDiscAut a :=
    (specialDiscAut_conj_conj a φ).symm
  have hmob := bijOn_diskAlgebraCompAut_mobius_jetVanishing a n
  have hmob_inv : BijOn (diskAlgebraCompAut (specialDiscAut a))
      (diskAlgebraJetVanishingSubalgebra 0 n) (diskAlgebraJetVanishingSubalgebra a n) := by
    have hinv := (bijOn_algEquiv_iff _ _
      (diskAlgebraCompAut (specialDiscAut a))).mp hmob
    refine (bijOn_algEquiv_iff _ _
      (diskAlgebraCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
    · simpa only [diskAlgebraCompAut_symm, specialDiscAut_inv] using hinv.2
    · simpa only [diskAlgebraCompAut_symm, specialDiscAut_inv] using hinv.1
  constructor
  · intro hBij
    have hψ_bij : BijOn (diskAlgebraCompAut ψ) (diskAlgebraJetVanishingSubalgebra 0 n)
        (diskAlgebraJetVanishingSubalgebra 0 n) :=
      ((hmob.comp hBij).comp hmob_inv).congr fun f _ ↦ by
        simp only [Function.comp_apply, ψ, diskAlgebraCompAut_mul_apply]
    obtain ⟨u, hu⟩ := (bijOn_diskAlgebraCompAut_jetVanishing_zero_iff hn ψ).mp hψ_bij
    exact ⟨u, by rw [hφ_eq, hu]⟩
  · rintro ⟨u, rfl⟩
    exact bijOn_diskAlgebraCompAut_specialDiscAut_jetVanishing a hn u

/-- Every algebra automorphism $T$ of $\tilde{\mathcal{A}}_a^n$ ($n \ge 1$) is induced by a unique
rotation $u \in S^1$ conjugated by $\tau_a$. -/
theorem existsUnique_circle_of_diskAlgebraJetVanishing_aut (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : diskAlgebraJetVanishingSubalgebra a n ≃ₙₐ[ℂ] diskAlgebraJetVanishingSubalgebra a n) :
    ∃! u : Circle, ∀ f : diskAlgebraJetVanishingSubalgebra a n,
      (T f : DiskAlgebra) =
        diskAlgebraCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 :=
  existsUnique_circle_of_conj_mobius diskAlgebraCompAut diskAlgebraCompAut_mul_apply
    diskAlgebraCompAut_one diskAlgebraCompAut_symm a
    (bijOn_diskAlgebraCompAut_mobius_jetVanishing a n)
    (existsUnique_circle_of_diskAlgebraJetVanishing_zero_aut hn) T

/-- **Characterization of automorphisms of $\tilde{\mathcal{A}}_a^n$** ($n \ge 1$): a map
$T : \tilde{\mathcal{A}}_a^n \to \tilde{\mathcal{A}}_a^n$ is an algebra automorphism if and only
if $T(f) = f \circ (\tau_a \circ (u z) \circ \tau_a)$ for some $u \in S^1$. -/
theorem exists_nonUnitalAlgEquiv_diskAlgebraJetVanishing_iff (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : diskAlgebraJetVanishingSubalgebra a n → diskAlgebraJetVanishingSubalgebra a n) :
    (∃ e : diskAlgebraJetVanishingSubalgebra a n ≃ₙₐ[ℂ] diskAlgebraJetVanishingSubalgebra a n,
        ⇑e = T) ↔
      ∃ u : Circle, ∀ f : diskAlgebraJetVanishingSubalgebra a n,
        (T f : DiskAlgebra) =
          diskAlgebraCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a)
            f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_diskAlgebraJetVanishing_aut a hn e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · refine ⟨equivOfBijOn
        (bijOn_diskAlgebraCompAut_specialDiscAut_jetVanishing a hn u),
      funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

/-- Composition with $\varphi \in \mathrm{Aut}(\mathbb{D})$ maps $\tilde{\mathcal{B}}_a^n$
($n \ge 1$) bijectively onto itself if and only if $\varphi = \tau_a \circ (u z) \circ \tau_a$ for
some $u \in S^1$. -/
theorem bijOn_diskAlgebraCompAut_higherDerivZero_iff (a : Complex.UnitDisc) {n : ℕ} (hn : 1 ≤ n)
    (φ : TauCeti.unitDiscAut) :
    BijOn (diskAlgebraCompAut φ) (diskAlgebraHigherDerivZeroSubalgebra a n)
        (diskAlgebraHigherDerivZeroSubalgebra a n) ↔
      ∃ u : Circle, φ = (specialDiscAut a * discRotation u) * specialDiscAut a := by
  let ψ : TauCeti.unitDiscAut := (specialDiscAut a * φ) * specialDiscAut a
  have hφ_eq : φ = (specialDiscAut a * ψ) * specialDiscAut a :=
    (specialDiscAut_conj_conj a φ).symm
  have hmob := bijOn_diskAlgebraCompAut_mobius_higherDerivZero a n
  have hmob_inv : BijOn (diskAlgebraCompAut (specialDiscAut a))
      (diskAlgebraHigherDerivZeroSubalgebra 0 n) (diskAlgebraHigherDerivZeroSubalgebra a n) := by
    have hinv := (bijOn_algEquiv_iff
      (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (diskAlgebraCompAut (specialDiscAut a))).mp hmob
    refine (bijOn_algEquiv_iff
      (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra
      (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra
      (diskAlgebraCompAut (specialDiscAut a))).mpr ⟨?_, ?_⟩
    · simpa only [diskAlgebraCompAut_symm, specialDiscAut_inv] using hinv.2
    · simpa only [diskAlgebraCompAut_symm, specialDiscAut_inv] using hinv.1
  constructor
  · intro hBij
    have hψ_bij : BijOn (diskAlgebraCompAut ψ) (diskAlgebraHigherDerivZeroSubalgebra 0 n)
        (diskAlgebraHigherDerivZeroSubalgebra 0 n) :=
      ((hmob.comp hBij).comp hmob_inv).congr fun f _ ↦ by
        simp only [Function.comp_apply, ψ, diskAlgebraCompAut_mul_apply]
    obtain ⟨u, hu⟩ := (bijOn_diskAlgebraCompAut_higherDerivZero_zero_iff hn ψ).mp hψ_bij
    exact ⟨u, by rw [hφ_eq, hu]⟩
  · rintro ⟨u, rfl⟩
    exact bijOn_diskAlgebraCompAut_specialDiscAut_higherDerivZero a hn u

/-- Every algebra automorphism $T$ of $\tilde{\mathcal{B}}_a^n$ ($n \ge 1$) is induced by a unique
rotation $u \in S^1$ conjugated by $\tau_a$. -/
theorem existsUnique_circle_of_diskAlgebraHigherDerivZero_nonUnitalAut (a : Complex.UnitDisc)
    {n : ℕ} (hn : 1 ≤ n)
    (T : diskAlgebraHigherDerivZeroSubalgebra a n ≃ₙₐ[ℂ]
      diskAlgebraHigherDerivZeroSubalgebra a n) :
    ∃! u : Circle, ∀ f : diskAlgebraHigherDerivZeroSubalgebra a n,
      (T f : DiskAlgebra) =
        diskAlgebraCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a) f.1 :=
  existsUnique_circle_of_conj_mobius diskAlgebraCompAut diskAlgebraCompAut_mul_apply
    diskAlgebraCompAut_one diskAlgebraCompAut_symm
    (S_a := (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra)
    (S_0 := (diskAlgebraHigherDerivZeroSubalgebra 0 n).toNonUnitalSubalgebra)
    a (bijOn_diskAlgebraCompAut_mobius_higherDerivZero a n)
    (existsUnique_circle_of_diskAlgebraHigherDerivZero_zero_nonUnitalAut hn) T

/-- Unital `AlgEquiv` version of
`existsUnique_circle_of_diskAlgebraHigherDerivZero_nonUnitalAut`. -/
theorem existsUnique_circle_of_diskAlgebraHigherDerivZero_aut (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : diskAlgebraHigherDerivZeroSubalgebra a n ≃ₐ[ℂ] diskAlgebraHigherDerivZeroSubalgebra a n) :
    ∃! u : Circle, ∀ f : diskAlgebraHigherDerivZeroSubalgebra a n,
      (T f : DiskAlgebra) =
        diskAlgebraCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a)
          f.1 :=
  existsUnique_circle_of_diskAlgebraHigherDerivZero_nonUnitalAut a hn
    (toNonUnitalAlgEquiv T)

/-- **Characterization of automorphisms of $\tilde{\mathcal{B}}_a^n$** ($n \ge 1$): a map
$T : \tilde{\mathcal{B}}_a^n \to \tilde{\mathcal{B}}_a^n$ is an algebra automorphism if and only
if $T(f) = f \circ (\tau_a \circ (u z) \circ \tau_a)$ for some $u \in S^1$. -/
theorem exists_nonUnitalAlgEquiv_diskAlgebraHigherDerivZero_iff (a : Complex.UnitDisc) {n : ℕ}
    (hn : 1 ≤ n)
    (T : diskAlgebraHigherDerivZeroSubalgebra a n → diskAlgebraHigherDerivZeroSubalgebra a n) :
    (∃ e : diskAlgebraHigherDerivZeroSubalgebra a n ≃ₙₐ[ℂ]
        diskAlgebraHigherDerivZeroSubalgebra a n, ⇑e = T) ↔
      ∃ u : Circle, ∀ f : diskAlgebraHigherDerivZeroSubalgebra a n,
        (T f : DiskAlgebra) =
          diskAlgebraCompAut ((specialDiscAut a * discRotation u) * specialDiscAut a)
            f.1 := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨u, hu, -⟩ := existsUnique_circle_of_diskAlgebraHigherDerivZero_nonUnitalAut a hn e
    exact ⟨u, fun f ↦ by rw [← he]; exact hu f⟩
  · refine ⟨equivOfBijOn
        (S₁ := (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra)
        (S₂ := (diskAlgebraHigherDerivZeroSubalgebra a n).toNonUnitalSubalgebra)
        (bijOn_diskAlgebraCompAut_specialDiscAut_higherDerivZero a hn u),
      funext fun f ↦ Subtype.ext ?_⟩
    rw [coe_equivOfBijOn_apply, hu f]

end TranslatedClassifications

/-! ### 6. Non-extendable subalgebra automorphism on $\{f \in H^\infty : f(0) = f(1/2) = 0\}$ -/

section NonExtendableExample

/-- The two-point vanishing non-unital subalgebra
$\mathcal{C} = \{f \in H^\infty(\mathbb{D}) : f(0) = 0 \land f(1/2) = 0\}$. -/
noncomputable def hInftyTwoPointZeroSubalgebra :
    NonUnitalSubalgebra ℂ (HInftyBanachAlg (ball (0 : ℂ) 1)) :=
  hInftyEvalZeroSubalgebra 0 ⊓ hInftyEvalZeroSubalgebra halfUnitDisc

lemma hInftyTwoPointZeroSubalgebra_def :
    (hInftyTwoPointZeroSubalgebra : Set (HInftyBanachAlg (ball (0 : ℂ) 1))) =
      {f | bcfZeroExtend f.1 0 = 0 ∧ bcfZeroExtend f.1 (1 / 2) = 0} := by
  ext f; simp [hInftyTwoPointZeroSubalgebra]

@[simp, grind =]
lemma mem_hInftyTwoPointZeroSubalgebra_iff {f : HInftyBanachAlg (ball (0 : ℂ) 1)} :
    f ∈ hInftyTwoPointZeroSubalgebra ↔
      bcfZeroExtend f.1 0 = 0 ∧ bcfZeroExtend f.1 (1 / 2) = 0 := by
  simp [hInftyTwoPointZeroSubalgebra]

/-- The two-point vanishing subalgebra $\mathcal{C}$ is contained in $\mathcal{A}_0$. -/
theorem hInftyTwoPointZeroSubalgebra_le_evalZero :
    hInftyTwoPointZeroSubalgebra ≤ hInftyEvalZeroSubalgebra 0 :=
  inf_le_left

/-- Composition with $\tau_{1/2}$ maps $\mathcal{C} = \{f \in H^\infty(\mathbb{D}) :
f(0) = f(1/2) = 0\}$ bijectively onto itself. -/
theorem bijOn_hInftyCompAut_twoPointZeroSubalgebra :
    BijOn (hInftyCompAut (specialDiscAut halfUnitDisc))
      hInftyTwoPointZeroSubalgebra hInftyTwoPointZeroSubalgebra := by
  have hmaps : MapsTo (hInftyCompAut (specialDiscAut halfUnitDisc))
      hInftyTwoPointZeroSubalgebra hInftyTwoPointZeroSubalgebra := by
    intro f hf
    rw [SetLike.mem_coe, mem_hInftyTwoPointZeroSubalgebra_iff] at hf ⊢
    rw [bcfZeroExtend_hInftyCompAut_of_mem _ _ (mem_ball_self zero_lt_one),
      bcfZeroExtend_hInftyCompAut_of_mem _ _ (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1),
      discAutMap_specialDiscAut_zero, coe_halfUnitDisc,
      show (1 / 2 : ℂ) = (halfUnitDisc : ℂ) from rfl, discAutMap_specialDiscAut_self]
    exact ⟨hf.2, hf.1⟩
  refine (bijOn_algEquiv_iff _ _
    (hInftyCompAut (specialDiscAut halfUnitDisc))).mpr ⟨hmaps, ?_⟩
  simpa only [hInftyCompAut_symm, specialDiscAut_inv] using hmaps

/-- The involutive algebra automorphism of $\mathcal{C}$ induced by $C_{\tau_{1/2}}$. -/
noncomputable def hInftyTwoPointSwapAut :
    hInftyTwoPointZeroSubalgebra ≃ₙₐ[ℂ] hInftyTwoPointZeroSubalgebra :=
  equivOfBijOn bijOn_hInftyCompAut_twoPointZeroSubalgebra

lemma hInftyTwoPointSwapAut_def :
    hInftyTwoPointSwapAut =
      equivOfBijOn bijOn_hInftyCompAut_twoPointZeroSubalgebra := rfl

@[simp, grind =]
lemma coe_hInftyTwoPointSwapAut_apply (f : hInftyTwoPointZeroSubalgebra) :
    (hInftyTwoPointSwapAut f : HInftyBanachAlg (ball (0 : ℂ) 1)) =
      hInftyCompAut (specialDiscAut halfUnitDisc) f.1 := rfl

/-- The automorphism `hInftyTwoPointSwapAut` on $\mathcal{C}$ is an involution:
`hInftyTwoPointSwapAut.trans hInftyTwoPointSwapAut = refl`. -/
theorem hInftyTwoPointSwapAut_trans_self :
    hInftyTwoPointSwapAut.trans hInftyTwoPointSwapAut =
      NonUnitalAlgEquiv.refl ℂ hInftyTwoPointZeroSubalgebra := by
  ext f : 1
  apply Subtype.ext
  change hInftyCompAut (specialDiscAut halfUnitDisc)
      (hInftyCompAut (specialDiscAut halfUnitDisc) f.1) = f.1
  rw [← hInftyCompAut_mul_apply, specialDiscAut_mul_self, hInftyCompAut_one]
  rfl

/-- **Non-extendable subalgebra automorphism**: the involutive algebra automorphism
$C_{\tau_{1/2}}$ of $\mathcal{C} = \{f \in H^\infty(\mathbb{D}) : f(0) = f(1/2) = 0\} \subseteq
\mathcal{A}_0$ does not extend to any algebra automorphism of $\mathcal{A}_0$. -/
theorem not_exists_evalZero_aut_extending_twoPointSwapAut :
    ¬ ∃ T : hInftyEvalZeroSubalgebra 0 ≃ₙₐ[ℂ] hInftyEvalZeroSubalgebra 0,
      ∀ f : hInftyTwoPointZeroSubalgebra,
        (T ⟨f.1, hInftyTwoPointZeroSubalgebra_le_evalZero f.2⟩ :
          HInftyBanachAlg (ball (0 : ℂ) 1)) =
          (hInftyTwoPointSwapAut f : HInftyBanachAlg (ball (0 : ℂ) 1)) := by
  rintro ⟨T, hT⟩
  obtain ⟨u, hu, -⟩ := existsUnique_circle_of_hInftyEvalZero_zero_aut T
  let f₀ : hInftyTwoPointZeroSubalgebra :=
    ⟨hInftyCoord * (hInftyCoord - algebraMap ℂ _ (1 / 2 : ℂ)), by
      rw [mem_hInftyTwoPointZeroSubalgebra_iff]
      refine ⟨?_, ?_⟩
      · rw [bcfZeroExtend_mul_of_mem _ _ (mem_ball_self zero_lt_one),
          bcfZeroExtend_hInftyCoord_of_mem (mem_ball_self zero_lt_one), zero_mul]
      · rw [bcfZeroExtend_mul_of_mem _ _ (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1),
          bcfZeroExtend_sub_of_mem _ _ (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1),
          bcfZeroExtend_hInftyCoord_of_mem (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1),
          bcfZeroExtend_algebraMap_of_mem _ (by norm_num : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1),
          sub_self, mul_zero]⟩
  have heq := (hT f₀).symm.trans (hu ⟨f₀.1, hInftyTwoPointZeroSubalgebra_le_evalZero f₀.2⟩)
  rw [coe_hInftyTwoPointSwapAut_apply] at heq
  have hz_half := congrArg
    (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ bcfZeroExtend F.1 (1 / 2)) heq
  have h12 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
  have hlhs_half : bcfZeroExtend
      (hInftyCompAut (specialDiscAut halfUnitDisc) f₀.1).1 (1 / 2) = 0 := by
    rw [bcfZeroExtend_hInftyCompAut_of_mem _ _ h12, show (1 / 2 : ℂ) = (halfUnitDisc : ℂ) from rfl,
      discAutMap_specialDiscAut_self]
    exact (mem_hInftyTwoPointZeroSubalgebra_iff.mp f₀.2).1
  have hrhs_half : bcfZeroExtend (hInftyCompAut (discRotation u) f₀.1).1 (1 / 2) =
      ((u : ℂ) * (1 / 2)) * ((u : ℂ) * (1 / 2) - 1 / 2) := by
    have hu12 : (u : ℂ) * (1 / 2) ∈ ball (0 : ℂ) 1 := by
      simpa only [discAutMap_discRotation] using mapsTo_discAutMap_ball (discRotation u) h12
    rw [bcfZeroExtend_hInftyCompAut_of_mem _ _ h12, discAutMap_discRotation]
    change bcfZeroExtend (hInftyCoord * (hInftyCoord - algebraMap ℂ _ (1 / 2 : ℂ))).1 _ = _
    rw [bcfZeroExtend_mul_of_mem _ _ hu12, bcfZeroExtend_sub_of_mem _ _ hu12,
      bcfZeroExtend_hInftyCoord_of_mem hu12, bcfZeroExtend_algebraMap_of_mem _ hu12]
  rw [hlhs_half, hrhs_half] at hz_half
  have hu_eq_one : (u : ℂ) = 1 := by
    have hmul0 := hz_half.symm
    have hne0 : (u : ℂ) * (1 / 2) ≠ 0 := mul_ne_zero (Circle.coe_ne_zero u) (by norm_num)
    have hsub0 : (u : ℂ) * (1 / 2) - 1 / 2 = 0 := (mul_eq_zero.mp hmul0).resolve_left hne0
    linear_combination 2 * hsub0
  have hu_one : u = 1 := Circle.ext hu_eq_one
  subst hu_one
  have hz_neg := congrArg
    (fun F : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ bcfZeroExtend F.1 (-1 / 2)) heq
  have hn12 : (-1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
  have hm12_mob : discAutMap (specialDiscAut halfUnitDisc) (-1 / 2) = 4 / 5 := by
    rw [discAutMap_specialDiscAut]
    simp only [coe_halfUnitDisc, map_div₀, map_one, map_ofNat]
    norm_num
  have h45 : (4 / 5 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num
  have hlhs_neg : bcfZeroExtend
      (hInftyCompAut (specialDiscAut halfUnitDisc) f₀.1).1 (-1 / 2) = 6 / 25 := by
    rw [bcfZeroExtend_hInftyCompAut_of_mem _ _ hn12, hm12_mob]
    change bcfZeroExtend (hInftyCoord * (hInftyCoord - algebraMap ℂ _ (1 / 2 : ℂ))).1 _ = _
    rw [bcfZeroExtend_mul_of_mem _ _ h45, bcfZeroExtend_sub_of_mem _ _ h45,
      bcfZeroExtend_hInftyCoord_of_mem h45, bcfZeroExtend_algebraMap_of_mem _ h45]
    norm_num
  have hrhs_neg : bcfZeroExtend (hInftyCompAut (discRotation 1) f₀.1).1 (-1 / 2) = 1 / 2 := by
    rw [bcfZeroExtend_hInftyCompAut_of_mem _ _ hn12, discAutMap_discRotation, Circle.coe_one,
      one_mul]
    change bcfZeroExtend (hInftyCoord * (hInftyCoord - algebraMap ℂ _ (1 / 2 : ℂ))).1 _ = _
    rw [bcfZeroExtend_mul_of_mem _ _ hn12, bcfZeroExtend_sub_of_mem _ _ hn12,
      bcfZeroExtend_hInftyCoord_of_mem hn12, bcfZeroExtend_algebraMap_of_mem _ hn12]
    norm_num
  rw [hlhs_neg, hrhs_neg] at hz_neg
  norm_num at hz_neg

end NonExtendableExample

end Papers.arxiv_2412_03245
