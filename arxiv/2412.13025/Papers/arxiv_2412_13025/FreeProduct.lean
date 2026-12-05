module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Eimear Byrne, Andrew
   Fulcher, "The Free Product of $q$-Matroids", arXiv:2412.13025,
   https://arxiv.org/abs/2412.13025, DOI: https://doi.org/10.37236/13647. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13025.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Prod

/-!
# The Free Product of $q$-Matroids (Section 3)

This module formalizes Section 3 of Alfarano, Byrne, and Fulcher
(*The Free Product of $q$-Matroids*, `arXiv:2412.13025`), establishing the independence-axiom,
rank-function, and cyclic-flat cryptomorphisms of the free product $M_1 \square M_2$, the
exact closure and cyclic-core formulas (with sharp repairs and counterexamples for Corollary 3.8
and Theorem 3.14), and the cyclic-flat characterization of free products of uniform $q$-matroids.

All proofs use only standard Lean axioms.

## Main declarations

- `sndInfInr`, `fstProj`, `sndInfInr_mono`, `fstProj_mono`: projection and intersection
  monotonicity (Lemma 3.3).
- `qMatroidOfIndepAxioms`, `isIndep_satisfiesIndepAxioms`,
  `freeProductIndepSet_satisfiesIndepAxioms`, `freeProduct_rk_eq_sSup_indep`,
  `qMatroidOfIndepAxioms_freeProductIndepSet`: independence-axiom cryptomorphism and
  Theorems 3.4 and 3.6.
- `freeProduct_closure_prod_bot`, `freeProduct_closure_prod_bot_of_lt_or_loopless`,
  `freeProduct_cyc_prod_bot`, `freeProduct_closure_top_prod`, `freeProduct_cyc_top_prod`,
  `freeProduct_cyc_top_prod_of_pos_or_coloopless`, `freeProduct_closure_sup_prod_bot_top_prod`,
  `freeProduct_cyc_inf_prod_bot_top_prod`, `cor_cyc_cl_item1_counterexample`,
  `cor_cyc_cl_item2_counterexample`: exact closure and cyclic-core formulas and counterexamples
  for Corollary 3.8.
- `isCyclicFlat_satisfiesCyclicFlatAxioms`, `freeProductCyclicFlatsBase`,
  `freeProductCyclicFlatsExtended`, `freeProduct_isCyclicFlat_iff`,
  `freeProductCyclicFlatsExtended_satisfiesCyclicFlatAxioms`,
  `freeProductCyclicFlatsBase_satisfiesCyclicFlatAxioms`: cyclic-flat cryptomorphism and
  Theorems 3.10 and 3.13.
- `thm_char_uniform_boundary_counterexample`, `thm_char_uniform_iso_counterexample`,
  `eq_freeProduct_uniform_iff_cyclicFlats`, `isEquiv_freeProduct_uniform_iff_cyclicFlats`:
  counterexamples and sharp characterizations for Theorem 3.14.
-/

namespace Papers.arxiv_2412_13025

public section

noncomputable section

open Submodule

/-! ### 1. Projection and Intersection Monotonicity (Lemmas 3.2 and 3.3) -/

section LinAlgMonotonicity

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [AddCommGroup E₂] [Module F E₂]

/-- The projection $\pi_2(X \cap \iota_2(E_2)) \le E_2$ of a subspace $X \le E_1 \times E_2$. -/
def sndInfInr (X : Submodule F (E₁ × E₂)) : Submodule F E₂ :=
  (X ⊓ LinearMap.range (LinearMap.inr F E₁ E₂)).map (LinearMap.snd F E₁ E₂)

/-- The projection $\pi_1(X) \le E_1$ of a subspace $X \le E_1 \times E_2$. -/
def fstProj (X : Submodule F (E₁ × E₂)) : Submodule F E₁ :=
  X.map (LinearMap.fst F E₁ E₂)

theorem sndInfInr_def (X : Submodule F (E₁ × E₂)) :
    sndInfInr X = (X ⊓ LinearMap.range (LinearMap.inr F E₁ E₂)).map (LinearMap.snd F E₁ E₂) := by
  rfl

theorem fstProj_def (X : Submodule F (E₁ × E₂)) :
    fstProj X = X.map (LinearMap.fst F E₁ E₂) := by
  rfl

@[simp]
theorem mem_sndInfInr_iff (X : Submodule F (E₁ × E₂)) (y : E₂) :
    y ∈ sndInfInr X ↔ ((0 : E₁), y) ∈ X := by
  simp only [sndInfInr_def, Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_range,
    LinearMap.inr_apply, LinearMap.snd_apply]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨hab, ⟨z, hz⟩⟩, rfl⟩
    simp only [Prod.mk.injEq] at hz
    rwa [← hz.1] at hab
  · intro hy
    exact ⟨(0, y), ⟨hy, ⟨y, rfl⟩⟩, rfl⟩

@[simp]
theorem mem_fstProj_iff (X : Submodule F (E₁ × E₂)) (x : E₁) :
    x ∈ fstProj X ↔ ∃ y : E₂, (x, y) ∈ X := by
  simp [fstProj_def]

/-- Monotonicity of $\pi_2(X \cap \iota_2(E_2))$. -/
theorem sndInfInr_mono : Monotone (sndInfInr (F := F) (E₁ := E₁) (E₂ := E₂)) := fun _ _ hAB y hy ↦
  (mem_sndInfInr_iff _ y).mpr (hAB ((mem_sndInfInr_iff _ y).mp hy))

/-- Monotonicity of $\pi_1(X)$. -/
theorem fstProj_mono : Monotone (fstProj (F := F) (E₁ := E₁) (E₂ := E₂)) := fun _ _ hAB ↦
  Submodule.map_mono hAB

end LinAlgMonotonicity

/-! ### 2. Independence-Axiom Cryptomorphism and Rank Formula (Theorems 3.4 and 3.6) -/

section IndepCryptomorphism

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

omit [FiniteDimensional F E] in
private lemma exists_isCompl_within {A B : Submodule F E} (hAB : A ≤ B) :
    ∃ K : Submodule F E, K ≤ B ∧ A ⊓ K = ⊥ ∧ A ⊔ K = B := by
  obtain ⟨K', hK'⟩ := Submodule.exists_isCompl (A.comap B.subtype)
  refine ⟨K'.map B.subtype, map_subtype_le B K', eq_bot_iff.mpr fun x ⟨hxA, hxK⟩ ↦ ?_,
    le_antisymm (sup_le hAB (map_subtype_le B K')) fun x hxB ↦ ?_⟩
  · rcases mem_map.mp hxK with ⟨⟨y, hyB⟩, hyK', rfl⟩
    have hm : (⟨y, hyB⟩ : B) ∈ A.comap B.subtype ⊓ K' := ⟨hxA, hyK'⟩
    rw [hK'.inf_eq_bot, Submodule.mem_bot] at hm
    exact congrArg Subtype.val hm
  · rcases mem_sup.mp (hK'.sup_eq_top ▸ Submodule.mem_top :
      (⟨x, hxB⟩ : B) ∈ A.comap B.subtype ⊔ K') with ⟨⟨a, _⟩, ha, ⟨k, _⟩, hk, hsum⟩
    have hsum' : a + k = x := congrArg Subtype.val hsum
    rw [← hsum']
    exact add_mem (mem_sup_left ha) (mem_sup_right (mem_map_of_mem hk))

omit [FiniteDimensional F E] in
private lemma bot_mem_of_indepAxioms {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ) :
    ⊥ ∈ ℐ := by
  rw [satisfiesIndepAxioms_def] at hℐ
  rcases hℐ.1 with ⟨I, hI⟩
  exact hℐ.2.1 ⊥ I hI bot_le

omit [FiniteDimensional F E] in
private lemma indep_image_eq {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ)
    (X : Submodule F E) :
    (fun I : Submodule F E ↦ Module.finrank F ↥(X ⊓ I)) '' ℐ =
      (fun I : Submodule F E ↦ Module.finrank F I) '' {I ∈ ℐ | I ≤ X} := by
  rw [satisfiesIndepAxioms_def] at hℐ
  ext n
  constructor
  · rintro ⟨I, hI, rfl⟩
    exact ⟨X ⊓ I, ⟨hℐ.2.1 (X ⊓ I) I hI inf_le_right, inf_le_left⟩, rfl⟩
  · rintro ⟨I, ⟨hI, hIX⟩, rfl⟩
    exact ⟨I, hI, by dsimp only; rw [inf_eq_right.mpr hIX]⟩

omit [FiniteDimensional F E] in
private lemma indep_image_nonempty {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ)
    (X : Submodule F E) :
    ((fun I : Submodule F E ↦ Module.finrank F ↥(X ⊓ I)) '' ℐ).Nonempty :=
  ⟨0, ⊥, bot_mem_of_indepAxioms hℐ, by simp⟩

private lemma indep_image_bddAbove {ℐ : Set (Submodule F E)} (X : Submodule F E) :
    BddAbove ((fun I : Submodule F E ↦ Module.finrank F ↥(X ⊓ I)) '' ℐ) :=
  ⟨Module.finrank F X, by rintro _ ⟨I, _, rfl⟩; exact Submodule.finrank_mono inf_le_left⟩

private lemma exists_mem_maxSubspaces_of_indepAxioms {ℐ : Set (Submodule F E)}
    (hℐ : SatisfiesIndepAxioms ℐ) (X : Submodule F E) :
    ∃ I ∈ maxSubspaces X ℐ,
      Module.finrank F I = sSup ((fun J : Submodule F E ↦ Module.finrank F ↥(X ⊓ J)) '' ℐ) := by
  have hmem := Nat.sSup_mem (indep_image_nonempty hℐ X) (indep_image_bddAbove (ℐ := ℐ) X)
  rw [indep_image_eq hℐ X] at hmem
  rcases hmem with ⟨I, ⟨hI, hIX⟩, hdim⟩
  dsimp only at hdim
  rw [← indep_image_eq hℐ X] at hdim
  refine ⟨I, (mem_maxSubspaces_iff).mpr ⟨hI, hIX, fun B hB hBX ↦ ?_⟩, hdim⟩
  rw [hdim]
  exact le_csSup (indep_image_bddAbove (ℐ := ℐ) X)
    ⟨B, hB, by dsimp only; rw [inf_eq_right.mpr hBX]⟩

private lemma finrank_eq_sSup_of_mem_maxSubspaces {ℐ : Set (Submodule F E)}
    (hℐ : SatisfiesIndepAxioms ℐ) {X I : Submodule F E} (hI : I ∈ maxSubspaces X ℐ) :
    Module.finrank F I = sSup ((fun J : Submodule F E ↦ Module.finrank F ↥(X ⊓ J)) '' ℐ) := by
  have hI' := (mem_maxSubspaces_iff).mp hI
  have hℐ' := (satisfiesIndepAxioms_def ℐ).mp hℐ
  apply le_antisymm
  · exact le_csSup (indep_image_bddAbove (ℐ := ℐ) X)
      ⟨I, hI'.1, by dsimp only; rw [inf_eq_right.mpr hI'.2.1]⟩
  · refine csSup_le (indep_image_nonempty hℐ X) ?_
    rintro _ ⟨J, hJ, rfl⟩
    exact hI'.2.2 (X ⊓ J) (hℐ'.2.1 (X ⊓ J) J hJ inf_le_right) inf_le_left

private lemma indepRank_mono {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ) :
    Monotone (fun X : Submodule F E ↦
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(X ⊓ I)) '' ℐ)) := by
  intro X Y hXY
  refine csSup_le (indep_image_nonempty hℐ X) ?_
  rintro _ ⟨I, hI, rfl⟩
  exact le_trans (Submodule.finrank_mono (inf_le_inf_right I hXY))
    (le_csSup (indep_image_bddAbove (ℐ := ℐ) Y) ⟨I, hI, rfl⟩)

private lemma indepRank_sup_span_le {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ)
    (A : Submodule F E) (v : E) :
    sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((A ⊔ F ∙ v) ⊓ I)) '' ℐ) ≤
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(A ⊓ I)) '' ℐ) + 1 := by
  by_cases hv : v = 0
  · subst hv; rw [span_zero_singleton, sup_bot_eq]; exact Nat.le_succ _
  · obtain ⟨I, hI, hIdim⟩ := exists_mem_maxSubspaces_of_indepAxioms hℐ A
    have hfv : Module.finrank F (F ∙ v) = 1 := finrank_span_singleton hv
    obtain ⟨J, hJ, hJle⟩ := ((satisfiesIndepAxioms_def ℐ).mp hℐ).2.2.2 A I (F ∙ v) hI hfv
    rw [← finrank_eq_sSup_of_mem_maxSubspaces hℐ hJ, ← hIdim]
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq I (F ∙ v)
    have hle := Submodule.finrank_mono hJle
    omega

private lemma indepRank_sup_span_eq_of_eq_step {ℐ : Set (Submodule F E)}
    (hℐ : SatisfiesIndepAxioms ℐ) {W : Submodule F E} {v : E}
    (hv : sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((W ⊔ F ∙ v) ⊓ I)) '' ℐ) =
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(W ⊓ I)) '' ℐ)) (u : E) :
    sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(((W ⊔ F ∙ u) ⊔ F ∙ v) ⊓ I)) '' ℐ) =
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((W ⊔ F ∙ u) ⊓ I)) '' ℐ) := by
  by_cases hu : u = 0
  · subst hu; rw [span_zero_singleton, sup_bot_eq]; exact hv
  · apply le_antisymm
    · obtain ⟨I, hI, hIdim⟩ := exists_mem_maxSubspaces_of_indepAxioms hℐ W
      have hI0 := (mem_maxSubspaces_iff).mp hI
      have hI' : I ∈ maxSubspaces (W ⊔ F ∙ v) ℐ := by
        refine (mem_maxSubspaces_iff).mpr ⟨hI0.1, hI0.2.1.trans le_sup_left, fun B hB hBle ↦ ?_⟩
        rw [hIdim, ← hv]
        exact le_csSup (indep_image_bddAbove (ℐ := ℐ) (W ⊔ F ∙ v))
          ⟨B, hB, by dsimp only; rw [inf_eq_right.mpr hBle]⟩
      obtain ⟨J, hJ, hJle⟩ :=
        ((satisfiesIndepAxioms_def ℐ).mp hℐ).2.2.2 (W ⊔ F ∙ v) I (F ∙ u) hI'
          (finrank_span_singleton hu)
      have hcomm : (W ⊔ F ∙ u) ⊔ F ∙ v = (W ⊔ F ∙ v) ⊔ F ∙ u := by
        rw [sup_assoc, sup_comm (F ∙ u) (F ∙ v), ← sup_assoc]
      rw [hcomm, ← finrank_eq_sSup_of_mem_maxSubspaces hℐ hJ]
      have hJWu : J ≤ W ⊔ F ∙ u := hJle.trans (sup_le_sup_right hI0.2.1 (F ∙ u))
      exact le_csSup (indep_image_bddAbove (ℐ := ℐ) (W ⊔ F ∙ u))
        ⟨J, ((mem_maxSubspaces_iff).mp hJ).1, by dsimp only; rw [inf_eq_right.mpr hJWu]⟩
    · exact indepRank_mono hℐ le_sup_left

private lemma indepRank_sup_span_eq_of_le {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ)
    {W W' : Submodule F E} {v : E} (hWW' : W ≤ W')
    (hv : sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((W ⊔ F ∙ v) ⊓ I)) '' ℐ) =
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(W ⊓ I)) '' ℐ)) :
    sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((W' ⊔ F ∙ v) ⊓ I)) '' ℐ) =
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(W' ⊓ I)) '' ℐ) := by
  suffices ∀ d (U₁ U₂ : Submodule F E), U₁ ≤ U₂ →
      Module.finrank F U₂ - Module.finrank F U₁ = d →
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((U₁ ⊔ F ∙ v) ⊓ I)) '' ℐ) =
        sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(U₁ ⊓ I)) '' ℐ) →
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((U₂ ⊔ F ∙ v) ⊓ I)) '' ℐ) =
        sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(U₂ ⊓ I)) '' ℐ) from
    this (Module.finrank F W' - Module.finrank F W) W W' hWW' rfl hv
  intro d
  induction d with
  | zero =>
    intro U₁ U₂ hle hd h1
    have hfin := Submodule.finrank_mono hle
    have hEq : U₁ = U₂ := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    exact hEq ▸ h1
  | succ k ih =>
    intro U₁ U₂ hle hd h1
    obtain ⟨u, hu₂, hu₁⟩ :=
      IsConcreteLE.exists_of_lt (lt_of_le_of_ne hle (fun h ↦ by subst h; simp at hd))
    have hstep_le : U₁ ⊔ F ∙ u ≤ U₂ :=
      sup_le hle (span_le.mpr (Set.singleton_subset_iff.mpr hu₂))
    have hdim_step : Module.finrank F ↥(U₁ ⊔ F ∙ u) = Module.finrank F U₁ + 1 :=
      Submodule.finrank_sup_span_singleton hu₁
    have hfin := Submodule.finrank_mono hstep_le
    exact ih (U₁ ⊔ F ∙ u) U₂ hstep_le (by omega) (indepRank_sup_span_eq_of_eq_step hℐ h1 u)

private lemma indepRank_submodular {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ)
    (A B : Submodule F E) :
    sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((A ⊔ B) ⊓ I)) '' ℐ) +
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥((A ⊓ B) ⊓ I)) '' ℐ) ≤
    sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(A ⊓ I)) '' ℐ) +
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(B ⊓ I)) '' ℐ) := by
  let r : Submodule F E → ℕ := fun X ↦
    sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(X ⊓ I)) '' ℐ)
  change r (A ⊔ B) + r (A ⊓ B) ≤ r A + r B
  suffices ∀ d (B₀ : Submodule F E), Module.finrank F B₀ - Module.finrank F ↥(A ⊓ B₀) = d →
      r (A ⊔ B₀) + r (A ⊓ B₀) ≤ r A + r B₀ from
    this (Module.finrank F B - Module.finrank F ↥(A ⊓ B)) B rfl
  intro d
  induction d with
  | zero =>
    intro B₀ hd
    have hle := Submodule.finrank_mono (inf_le_right : A ⊓ B₀ ≤ B₀)
    have hEq : A ⊓ B₀ = B₀ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega)
    rw [sup_eq_left.mpr (inf_eq_right.mp hEq), hEq]
  | succ k ih =>
    intro B₀ hd
    obtain ⟨v, hvB, hvAB⟩ := IsConcreteLE.exists_of_lt
      (lt_of_le_of_ne inf_le_right (fun h ↦ by rw [h] at hd; simp at hd))
    obtain ⟨K, hKB, hinfLK, hsupLK⟩ := exists_isCompl_within
      (sup_le (inf_le_right : A ⊓ B₀ ≤ B₀) (span_le.mpr (Set.singleton_subset_iff.mpr hvB)))
    let B' : Submodule F E := (A ⊓ B₀) ⊔ K
    have hB'le : B' ≤ B₀ := sup_le inf_le_right hKB
    have hB'sup : B' ⊔ F ∙ v = B₀ := by
      dsimp only [B']
      rw [sup_assoc, sup_comm K (F ∙ v), ← sup_assoc, hsupLK]
    have hvB' : v ∉ B' := by
      intro hvmem
      rcases mem_sup.mp hvmem with ⟨c, hc, k', hk', hsum⟩
      have hkL : k' ∈ ((A ⊓ B₀) ⊔ F ∙ v) ⊓ K := by
        refine ⟨?_, hk'⟩
        rw [eq_sub_of_add_eq' hsum]
        exact sub_mem (mem_sup_right (mem_span_singleton_self v)) (mem_sup_left hc)
      rw [hinfLK, Submodule.mem_bot] at hkL
      rw [hkL, add_zero] at hsum
      exact hvAB (hsum ▸ hc)
    have hdimB₀ : Module.finrank F B₀ = Module.finrank F B' + 1 := by
      rw [← hB'sup, Submodule.finrank_sup_span_singleton hvB']
    have hinfEq : A ⊓ B' = A ⊓ B₀ :=
      le_antisymm (inf_le_inf_left A hB'le) (le_inf inf_le_left le_sup_left)
    have hAB'dim := Submodule.finrank_mono (inf_le_right : A ⊓ B' ≤ B')
    have hIH := ih B' (by rw [hinfEq]; omega)
    rw [hinfEq] at hIH
    have hsupEq : A ⊔ B₀ = (A ⊔ B') ⊔ F ∙ v := by rw [← hB'sup, ← sup_assoc]
    rw [hsupEq]
    have hmonoB : r B' ≤ r B₀ := indepRank_mono hℐ hB'le
    by_cases hflat : r (B' ⊔ F ∙ v) = r B'
    · have heq : r ((A ⊔ B') ⊔ F ∙ v) = r (A ⊔ B') :=
        indepRank_sup_span_eq_of_le hℐ (le_sup_right : B' ≤ A ⊔ B') hflat
      omega
    · have hstep : r ((A ⊔ B') ⊔ F ∙ v) ≤ r (A ⊔ B') + 1 :=
        indepRank_sup_span_le hℐ (A ⊔ B') v
      rw [hB'sup] at hflat
      omega

/-- The $q$-matroid constructed from a collection of subspaces satisfying the independence
axioms (I1)–(I4''). -/
def qMatroidOfIndepAxioms {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ) :
    QMatroid F E where
  rk X := sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(X ⊓ I)) '' ℐ)
  rk_le_finrank X := csSup_le (indep_image_nonempty hℐ X) (by
    rintro _ ⟨I, _, rfl⟩
    exact Submodule.finrank_mono inf_le_left)
  rk_mono := indepRank_mono hℐ
  rk_submodular := indepRank_submodular hℐ

@[simp]
theorem qMatroidOfIndepAxioms_rk_apply {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ)
    (X : Submodule F E) :
    (qMatroidOfIndepAxioms hℐ).rk X =
      sSup ((fun I : Submodule F E ↦ Module.finrank F ↥(X ⊓ I)) '' ℐ) := by
  rfl

/-- The independent spaces of `qMatroidOfIndepAxioms hℐ` are precisely `ℐ`. -/
theorem qMatroidOfIndepAxioms_isIndep_iff {ℐ : Set (Submodule F E)} (hℐ : SatisfiesIndepAxioms ℐ)
    (I : Submodule F E) :
    (qMatroidOfIndepAxioms hℐ).IsIndep I ↔ I ∈ ℐ := by
  rw [QMatroid.isIndep_def, qMatroidOfIndepAxioms_rk_apply]
  constructor
  · intro hrk
    obtain ⟨J, hJ, hJdim⟩ := exists_mem_maxSubspaces_of_indepAxioms hℐ I
    have hJ' := (mem_maxSubspaces_iff).mp hJ
    exact (Submodule.eq_of_le_of_finrank_eq hJ'.2.1 (hJdim.trans hrk)) ▸ hJ'.1
  · intro hI
    apply le_antisymm
    · exact csSup_le (indep_image_nonempty hℐ I) (by
        rintro _ ⟨J, _, rfl⟩
        exact Submodule.finrank_mono inf_le_left)
    · exact le_csSup (indep_image_bddAbove (ℐ := ℐ) I) ⟨I, hI, by dsimp only; rw [inf_idem]⟩

/-- The collection of independent spaces of any $q$-matroid satisfies axioms (I1)–(I4''). -/
theorem isIndep_satisfiesIndepAxioms (M : QMatroid F E) :
    SatisfiesIndepAxioms {I : Submodule F E | M.IsIndep I} := by
  rw [satisfiesIndepAxioms_def]
  refine ⟨⟨⊥, M.isIndep_bot⟩, fun _ _ hJ hIJ ↦ hJ.mono hIJ, ?_, ?_⟩
  · intro I J hI hJ hlt
    have hex : ∃ w ∈ J, M.rk (I ⊔ F ∙ w) ≠ M.rk I := by
      by_contra hall
      push Not at hall
      have hsup := M.rk_sup_eq_of_forall_mem hall
      have hle := M.rk_mono (le_sup_right : J ≤ I ⊔ J)
      rw [hsup, hI.rk_eq_finrank, hJ.rk_eq_finrank] at hle
      omega
    obtain ⟨w, hwJ, hwne⟩ := hex
    have hwI : w ∉ I := fun hmem ↦
      hwne (congrArg M.rk (sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hmem))))
    have hw0 : w ≠ 0 := fun h0 ↦ hwI (h0 ▸ I.zero_mem)
    refine ⟨F ∙ w, finrank_span_singleton hw0,
      span_le.mpr (Set.singleton_subset_iff.mpr hwJ),
      fun hle ↦ hwI (hle (mem_span_singleton_self w)), ?_⟩
    rw [Set.mem_ofPred_eq, QMatroid.isIndep_def, Submodule.finrank_sup_span_singleton hwI,
      ← hI.rk_eq_finrank]
    exact (M.rk_sup_span_singleton_eq_or I w).resolve_left hwne
  · intro A I x hI _
    have hI' := (mem_maxSubspaces_iff).mp hI
    obtain ⟨B, hB⟩ := M.exists_isBasis A
    have hIA_rk : M.rk I = M.rk A := by
      have h1 : M.rk I ≤ M.rk A := M.rk_mono hI'.2.1
      have h2 : Module.finrank F B ≤ Module.finrank F I := hI'.2.2 B hB.2.1 hB.1
      have hI_rk : M.rk I = Module.finrank F I := hI'.1.rk_eq_finrank
      have hB_rk : Module.finrank F B = M.rk A := hB.finrank_eq_rk
      omega
    have hIx_rk : M.rk (I ⊔ x) = M.rk (A ⊔ x) := by
      apply le_antisymm (M.rk_mono (sup_le_sup_right hI'.2.1 x))
      have hsub := M.rk_submodular (I ⊔ x) A
      have hsup : (I ⊔ x) ⊔ A = A ⊔ x := by
        rw [sup_right_comm, sup_eq_right.mpr hI'.2.1]
      have hinf : M.rk I ≤ M.rk ((I ⊔ x) ⊓ A) := M.rk_mono (le_inf le_sup_left hI'.2.1)
      rw [hsup] at hsub
      omega
    obtain ⟨J, hJ⟩ := M.exists_isBasis (I ⊔ x)
    refine ⟨J, (mem_maxSubspaces_iff).mpr
      ⟨hJ.2.1, hJ.1.trans (sup_le_sup_right hI'.2.1 x), fun B' hB' hB'le ↦ ?_⟩, hJ.1⟩
    rw [hJ.finrank_eq_rk, hIx_rk, ← hB'.rk_eq_finrank]
    exact M.rk_mono hB'le

/-- Theorem 3.4 (`thm:free_prod_indep_axiom`): `freeProductIndepSet M₁ M₂` satisfies the
$q$-matroid independence axioms (I1)–(I4''). -/
theorem freeProductIndepSet_satisfiesIndepAxioms {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    SatisfiesIndepAxioms (freeProductIndepSet M₁ M₂) := by
  have heq : {I : Submodule F (E₁ × E₂) | (freeProduct M₁ M₂).IsIndep I} =
      freeProductIndepSet M₁ M₂ := Set.ext (freeProduct_isIndep_iff M₁ M₂)
  rw [← heq]
  exact isIndep_satisfiesIndepAxioms (freeProduct M₁ M₂)

/-- Theorem 3.6 (`thm:free_prod_rank_function`): the rank function of `freeProduct M₁ M₂`
equals $\max\{\dim(X \cap I) : I \in \mathcal{I}\}$. -/
theorem freeProduct_rk_eq_sSup_indep {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) (X : Submodule F (E₁ × E₂)) :
    (freeProduct M₁ M₂).rk X =
      sSup ((fun I : Submodule F (E₁ × E₂) ↦ Module.finrank F ↥(X ⊓ I)) ''
        freeProductIndepSet M₁ M₂) := by
  rw [indep_image_eq (freeProductIndepSet_satisfiesIndepAxioms M₁ M₂) X,
    (freeProduct M₁ M₂).rk_eq_sSup_finrank_isIndep X]
  congr 1
  ext n
  simp [freeProduct_isIndep_iff, and_comm]

/-- The $q$-matroid constructed from `freeProductIndepSet M₁ M₂` via the independence axioms
coincides with `freeProduct M₁ M₂`. -/
theorem qMatroidOfIndepAxioms_freeProductIndepSet {E₁ E₂ : Type*}
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    qMatroidOfIndepAxioms (freeProductIndepSet_satisfiesIndepAxioms M₁ M₂) =
      freeProduct M₁ M₂ := by
  apply QMatroid.ext_of_isIndep_iff
  intro I
  rw [qMatroidOfIndepAxioms_isIndep_iff, freeProduct_isIndep_iff]

end IndepCryptomorphism

/-! ### 3. Closure and Cyclic Core Formulas and Corollary 3.8 Two-Branch Formulas -/

section ClosureAndCyc

variable {F E₁ E₂ : Type*} [DivisionRing F]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma fstInfInl_prod_bot_sup_span (A : Submodule F E₁) (x : E₁) {y : E₂} (hy : y ≠ 0) :
    fstInfInl (A.prod (⊥ : Submodule F E₂) ⊔ F ∙ (x, y)) = A := by
  ext a
  simp only [mem_fstInfInl_iff, Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_bot,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a₁, b₁⟩, ⟨ha₁, rfl⟩, ⟨u, v⟩, ⟨c, hc⟩, hsum⟩
    simp only [Prod.smul_mk, Prod.mk.injEq] at hc
    have hv0 : v = 0 := by simpa using congrArg Prod.snd hsum
    have hc0 : c = 0 := (smul_eq_zero.mp (hc.2.trans hv0)).resolve_right hy
    have hu0 : u = 0 := by rw [← hc.1, hc0, zero_smul]
    have h1 : a₁ + u = a := congrArg Prod.fst hsum
    rwa [← h1, hu0, add_zero]
  · intro ha
    exact ⟨(a, 0), ⟨ha, rfl⟩, (0, 0), ⟨0, by ext <;> simp⟩, by simp⟩

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma sndProj_prod_bot_sup_span (A : Submodule F E₁) (x : E₁) (y : E₂) :
    sndProj (A.prod (⊥ : Submodule F E₂) ⊔ F ∙ (x, y)) = F ∙ y := by
  ext b
  simp only [mem_sndProj_iff, Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_bot,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, ⟨a₁, b₁⟩, ⟨_, rfl⟩, ⟨u, v⟩, ⟨c, hc⟩, hsum⟩
    exact ⟨c, (congrArg Prod.snd hc).trans (by simpa using congrArg Prod.snd hsum)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c • x, (0, 0), ⟨A.zero_mem, rfl⟩, (c • x, c • y), ⟨c, rfl⟩, by simp⟩

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma prod_bot_sup_span_zero (A : Submodule F E₁) (x : E₁) :
    A.prod (⊥ : Submodule F E₂) ⊔ F ∙ (x, (0 : E₂)) = (A ⊔ F ∙ x).prod ⊥ := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_bot,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a₁, b₁⟩, ⟨ha₁, rfl⟩, ⟨u, v⟩, ⟨c, hc⟩, hsum⟩
    simp only [Prod.smul_mk, smul_zero, Prod.mk.injEq] at hc
    have h2 : (0 : E₂) + v = b := congrArg Prod.snd hsum
    exact ⟨⟨a₁, ha₁, u, ⟨c, hc.1⟩, congrArg Prod.fst hsum⟩,
      by rw [← h2, ← hc.2, add_zero]⟩
  · rintro ⟨⟨a₁, ha₁, u, ⟨c, rfl⟩, rfl⟩, rfl⟩
    exact ⟨(a₁, 0), ⟨ha₁, rfl⟩, (c • x, 0), ⟨c, by simp⟩, by simp⟩

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma top_prod_sup_span (B : Submodule F E₂) (x : E₁) (y : E₂) :
    (⊤ : Submodule F E₁).prod B ⊔ F ∙ (x, y) = (⊤ : Submodule F E₁).prod (B ⊔ F ∙ y) := by
  ext ⟨a, b⟩
  simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_top, true_and,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨⟨a₁, b₁⟩, hb₁, ⟨u, v⟩, ⟨c, hc⟩, hsum⟩
    exact ⟨b₁, hb₁, v, ⟨c, congrArg Prod.snd hc⟩, congrArg Prod.snd hsum⟩
  · rintro ⟨b₁, hb₁, v, ⟨c, rfl⟩, rfl⟩
    exact ⟨(a - c • x, b₁), hb₁, (c • x, c • y), ⟨c, rfl⟩, by simp⟩

/-- Exact two-branch closure formula for `A × 0` in `freeProduct M₁ M₂` (sharp repair of
Corollary 3.8, item 1). -/
theorem freeProduct_closure_prod_bot (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (A : Submodule F E₁) :
    (freeProduct M₁ M₂).closure (A.prod ⊥) =
      if M₁.rk A < M₁.rank then (M₁.closure A).prod ⊥
      else (⊤ : Submodule F E₁).prod (M₂.closure ⊥) := by
  split_ifs with hlt
  · ext ⟨x, y⟩
    rw [QMatroid.mem_closure_iff, freeProduct_rk_prod_bot, Submodule.mem_prod,
      QMatroid.mem_closure_iff, Submodule.mem_bot]
    by_cases hy : y = 0
    · subst hy; rw [prod_bot_sup_span_zero, freeProduct_rk_prod_bot]; simp
    · rw [freeProduct_rk_eq_min, fstInfInl_prod_bot_sup_span A x hy,
        sndProj_prod_bot_sup_span, finrank_span_singleton hy]
      simp only [hy, and_false, iff_false]
      omega
  · have hA_rank : M₁.rk A = M₁.rank := le_antisymm (M₁.rk_le_rank A) (not_lt.mp hlt)
    ext ⟨x, y⟩
    simp only [QMatroid.mem_closure_iff, freeProduct_rk_prod_bot, Submodule.mem_prod,
      Submodule.mem_top, true_and, bot_sup_eq, QMatroid.rk_bot]
    by_cases hy : y = 0
    · subst hy
      rw [prod_bot_sup_span_zero, freeProduct_rk_prod_bot, span_zero_singleton, QMatroid.rk_bot]
      have h1 := M₁.rk_mono (le_sup_left : A ≤ A ⊔ F ∙ x)
      have h2 := M₁.rk_le_rank (A ⊔ F ∙ x)
      simp only [iff_true]; omega
    · rw [freeProduct_rk_eq_min, fstInfInl_prod_bot_sup_span A x hy,
        sndProj_prod_bot_sup_span, finrank_span_singleton hy, hA_rank]
      omega

/-- Corollary 3.8, item 1 (closure): when `M₁.rk A < M₁.rank` or `M₂` is loopless,
`cl (A × 0) = (cl₁ A) × 0`. -/
theorem freeProduct_closure_prod_bot_of_lt_or_loopless (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (A : Submodule F E₁) (h : M₁.rk A < M₁.rank ∨ IsLoopless M₂) :
    (freeProduct M₁ M₂).closure (A.prod ⊥) = (M₁.closure A).prod ⊥ := by
  rw [freeProduct_closure_prod_bot]
  split_ifs with hlt
  · rfl
  · have hA_rank : M₁.rk A = M₁.rank := le_antisymm (M₁.rk_le_rank A) (not_lt.mp hlt)
    have hcl1 : M₁.closure A = ⊤ := eq_top_iff.mpr fun x _ ↦ by
      rw [QMatroid.mem_closure_iff]
      have h1 := M₁.rk_mono (le_sup_left : A ≤ A ⊔ F ∙ x)
      have h2 := M₁.rk_le_rank (A ⊔ F ∙ x)
      omega
    rw [hcl1, (isLoopless_iff_closure_bot M₂).mp (h.resolve_left hlt)]

/-- Corollary 3.8, item 1 (cyclic core, unconditional): `cyc (A × 0) = (cyc₁ A) × 0`. -/
theorem freeProduct_cyc_prod_bot (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (A : Submodule F E₁) :
    (freeProduct M₁ M₂).cyc (A.prod ⊥) = (M₁.cyc A).prod ⊥ := by
  ext ⟨x, y⟩
  rw [QMatroid.mem_cyc_iff, Submodule.mem_prod, Submodule.mem_prod, Submodule.mem_bot,
    QMatroid.mem_cyc_iff]
  constructor
  · rintro ⟨⟨hxA, rfl⟩, hcyc⟩
    refine ⟨⟨hxA, fun W hWA hsup ↦ ?_⟩, rfl⟩
    have hrk := hcyc (W.prod ⊥) (Submodule.prod_mono hWA le_rfl)
      (by rw [prod_bot_sup_span_zero, hsup])
    rwa [freeProduct_rk_prod_bot, freeProduct_rk_prod_bot] at hrk
  · rintro ⟨⟨hxA, hcyc⟩, rfl⟩
    refine ⟨⟨hxA, rfl⟩, fun W hWA hsup ↦ ?_⟩
    have hW_eq : W = (fstInfInl W).prod (⊥ : Submodule F E₂) := by
      ext ⟨a, b⟩
      simp only [Submodule.mem_prod, mem_fstInfInl_iff, Submodule.mem_bot]
      exact ⟨fun hm ↦ by have hb : b = 0 := (hWA hm).2; subst hb; exact ⟨hm, rfl⟩,
        fun ⟨ha, hb⟩ ↦ by subst hb; exact ha⟩
    rw [hW_eq] at hWA hsup ⊢
    rw [prod_bot_sup_span_zero] at hsup
    have hle1 : fstInfInl W ≤ A := fun a ha ↦ (hWA (show (a, 0) ∈ _ from ⟨ha, rfl⟩)).1
    have hsup1 : fstInfInl W ⊔ F ∙ x = A := by
      ext a; simpa using SetLike.ext_iff.mp hsup (a, 0)
    rw [freeProduct_rk_prod_bot, freeProduct_rk_prod_bot]
    exact hcyc (fstInfInl W) hle1 hsup1

/-- Corollary 3.8, item 2 (closure, unconditional): `cl (E₁ × B) = E₁ × (cl₂ B)`. -/
theorem freeProduct_closure_top_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B : Submodule F E₂) :
    (freeProduct M₁ M₂).closure ((⊤ : Submodule F E₁).prod B) =
      (⊤ : Submodule F E₁).prod (M₂.closure B) := by
  ext ⟨x, y⟩
  simp only [QMatroid.mem_closure_iff, top_prod_sup_span, freeProduct_rk_top_prod,
    Submodule.mem_prod, Submodule.mem_top, true_and]
  omega

private lemma finrank_prod_eq (A : Submodule F E₁) (B : Submodule F E₂) :
    Module.finrank F ↥(A.prod B) = Module.finrank F A + Module.finrank F B := by
  rw [finrank_eq_finrank_fstInfInl_add_finrank_sndProj, fstInfInl_prod, sndProj_prod]

private lemma cyc_eq_bot_of_isIndep {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} {B : Submodule F E} (hB : M.IsIndep B) :
    M.cyc B = ⊥ := by
  refine eq_bot_iff.mpr fun y hy ↦ ?_
  by_contra hy0
  obtain ⟨K, hKB, hinf, hsup⟩ :=
    exists_isCompl_within (span_le.mpr (Set.singleton_subset_iff.mpr hy.1))
  have hsup' : K ⊔ F ∙ y = B := sup_comm (F ∙ y) K ▸ hsup
  have hyK : y ∉ K := fun hyK ↦ by
    have hm : y ∈ F ∙ y ⊓ K := ⟨mem_span_singleton_self y, hyK⟩
    rw [hinf, Submodule.mem_bot] at hm; exact hy0 hm
  have hdimB : Module.finrank F B = Module.finrank F K + 1 := by
    rw [← hsup', Submodule.finrank_sup_span_singleton hyK]
  have hrk := hy.2 K hKB hsup'
  have hKrk := M.rk_le_finrank K
  rw [hB.rk_eq_finrank] at hrk
  omega

/-- Exact two-branch cyclic-core formula for `E₁ × B` in `freeProduct M₁ M₂` (sharp repair of
Corollary 3.8, item 2). -/
theorem freeProduct_cyc_top_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B : Submodule F E₂) :
    (freeProduct M₁ M₂).cyc ((⊤ : Submodule F E₁).prod B) =
      if 0 < nullity M₂ B then (⊤ : Submodule F E₁).prod (M₂.cyc B)
      else (M₁.cyc ⊤).prod ⊥ := by
  split_ifs with hnu
  · ext ⟨x, y⟩
    simp only [QMatroid.mem_cyc_iff, Submodule.mem_prod, Submodule.mem_top, true_and]
    refine ⟨fun ⟨hyB, hcyc⟩ ↦ ⟨hyB, fun B' hB'B hB'sup ↦ ?_⟩,
      fun ⟨hyB, hcyc⟩ ↦ ⟨hyB, fun W hWV hWsup ↦ ?_⟩⟩
    · have hrk := hcyc ((⊤ : Submodule F E₁).prod B') (Submodule.prod_mono le_rfl hB'B)
        (by rw [top_prod_sup_span, hB'sup])
      rw [freeProduct_rk_top_prod, freeProduct_rk_top_prod] at hrk
      omega
    · by_cases hmem : (x, y) ∈ W
      · rw [sup_eq_left.mpr (span_le.mpr (Set.singleton_subset_iff.mpr hmem))] at hWsup
        rw [hWsup]
      · have hdimV : Module.finrank F ↥((⊤ : Submodule F E₁).prod B) =
            Module.finrank F W + 1 := by
          rw [← hWsup, Submodule.finrank_sup_span_singleton hmem]
        rw [finrank_prod_eq, finrank_top,
          finrank_eq_finrank_fstInfInl_add_finrank_sndProj W] at hdimV
        have hsnd_le : sndProj W ≤ B := by
          have := sndProj_mono hWV; rwa [sndProj_prod] at this
        have hdim_fst := Submodule.finrank_le (fstInfInl W)
        have hdim_snd := Submodule.finrank_mono hsnd_le
        rw [freeProduct_rk_top_prod, freeProduct_rk_eq_min]
        by_cases hsnd_eq : sndProj W = B
        · rw [hsnd_eq] at hdimV ⊢
          have h1 := M₁.rk_sub_le_rk_sup_add_finrank (le_top : fstInfInl W ≤ ⊤)
          rw [QMatroid.rk_top, finrank_top] at h1
          have hnu' : Module.finrank F B - M₂.rk B > 0 := by simpa [nullity_apply] using hnu
          have hle2 := M₂.rk_le_finrank B
          omega
        · have hdim_snd_lt : Module.finrank F (sndProj W) < Module.finrank F B :=
            lt_of_le_of_ne hdim_snd (fun h ↦ hsnd_eq (Submodule.eq_of_le_of_finrank_eq hsnd_le h))
          have hfst_top : fstInfInl W = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
          have hsnd_sup : sndProj W ⊔ F ∙ y = B := by
            have h := congrArg sndProj hWsup
            rw [sndProj_sup, sndProj_prod] at h
            have hspan : sndProj (F ∙ (x, y)) = F ∙ y := by
              ext b; simp only [mem_sndProj_iff, Submodule.mem_span_singleton]
              exact ⟨fun ⟨_, c, hc⟩ ↦ ⟨c, congrArg Prod.snd hc⟩,
                fun ⟨c, hc⟩ ↦ ⟨c • x, c, Prod.ext rfl hc⟩⟩
            rwa [hspan] at h
          have hrk2 := hcyc (sndProj W) hsnd_le hsnd_sup
          rw [hfst_top, QMatroid.rk_top, hrk2]
          have hle2 := M₂.rk_le_finrank (sndProj W)
          omega
  · have hBind : M₂.IsIndep B :=
      (nullity_eq_zero_iff_isIndep M₂ B).mp (Nat.eq_zero_of_not_pos hnu)
    ext ⟨x, y⟩
    simp only [QMatroid.mem_cyc_iff, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
      true_and]
    constructor
    · rintro ⟨hyB, hcyc⟩
      have hy0 : y = 0 := by
        by_contra hne
        obtain ⟨K, hKB, hinf, hsup⟩ :=
          exists_isCompl_within (span_le.mpr (Set.singleton_subset_iff.mpr hyB))
        have hsup' : K ⊔ F ∙ y = B := sup_comm (F ∙ y) K ▸ hsup
        have hyK : y ∉ K := fun hyK ↦ by
          have hm : y ∈ F ∙ y ⊓ K := ⟨mem_span_singleton_self y, hyK⟩
          rw [hinf, Submodule.mem_bot] at hm; exact hne hm
        have hdimB : Module.finrank F B = Module.finrank F K + 1 := by
          rw [← hsup', Submodule.finrank_sup_span_singleton hyK]
        have hrk := hcyc ((⊤ : Submodule F E₁).prod K) (Submodule.prod_mono le_rfl hKB)
          (by rw [top_prod_sup_span, hsup'])
        rw [freeProduct_rk_top_prod, freeProduct_rk_top_prod, hBind.rk_eq_finrank] at hrk
        have hKrk := M₂.rk_le_finrank K
        omega
      subst hy0
      refine ⟨fun H _ hHsup ↦ ?_, rfl⟩
      have hWsup : H.prod B ⊔ F ∙ (x, (0 : E₂)) = (⊤ : Submodule F E₁).prod B := by
        ext ⟨a, b⟩
        simp only [Submodule.mem_sup, Submodule.mem_prod, Submodule.mem_top, true_and,
          Submodule.mem_span_singleton]
        constructor
        · rintro ⟨⟨a₁, b₁⟩, ⟨_, hb₁⟩, ⟨u, v⟩, ⟨c, hc⟩, hsum⟩
          have hv : v = 0 := by simpa using (congrArg Prod.snd hc).symm
          have h2 : b₁ + v = b := congrArg Prod.snd hsum
          rw [← h2, hv, add_zero]; exact hb₁
        · intro hb
          rcases mem_sup.mp (hHsup.symm ▸ trivial : a ∈ H ⊔ F ∙ x) with ⟨h, hh, u, hu, rfl⟩
          rcases mem_span_singleton.mp hu with ⟨c, rfl⟩
          exact ⟨(h, b), ⟨hh, hb⟩, (c • x, 0), ⟨c, by simp⟩, by simp⟩
      have hrk := hcyc (H.prod B) (Submodule.prod_mono le_top le_rfl) hWsup
      rw [freeProduct_rk_top_prod, freeProduct_rk_eq_min, fstInfInl_prod, sndProj_prod,
        hBind.rk_eq_finrank] at hrk
      have hHle := M₁.rk_le_rank H
      rw [QMatroid.rk_top]
      omega
    · rintro ⟨hcyc, rfl⟩
      refine ⟨B.zero_mem, fun W hWV hWsup ↦ ?_⟩
      have hsnd : sndProj W = B := by
        have h := congrArg sndProj hWsup
        rw [sndProj_sup, sndProj_prod] at h
        have hspan : sndProj (F ∙ (x, (0 : E₂))) = ⊥ := by
          ext b; simp only [mem_sndProj_iff, Submodule.mem_span_singleton, Submodule.mem_bot]
          exact ⟨fun ⟨_, c, hc⟩ ↦ by simpa using (congrArg Prod.snd hc).symm,
            fun hb ↦ ⟨0, 0, by ext <;> simp [hb]⟩⟩
        rwa [hspan, sup_bot_eq] at h
      have hfst_sup : fstInfInl W ⊔ F ∙ x = ⊤ := eq_top_iff.mpr fun a _ ↦ by
        have ha : (a, (0 : E₂)) ∈ W ⊔ F ∙ (x, (0 : E₂)) := hWsup.symm ▸ ⟨trivial, B.zero_mem⟩
        rcases mem_sup.mp ha with ⟨⟨w₁, w₂⟩, hw, ⟨u, v⟩, hu, hsum⟩
        rcases mem_span_singleton.mp hu with ⟨c, hc⟩
        have hv : v = 0 := by simpa using (congrArg Prod.snd hc).symm
        have hw2 : w₂ = 0 := by simpa [hv] using congrArg Prod.snd hsum
        have hw_inl : w₁ ∈ fstInfInl W := by rw [mem_fstInfInl_iff]; rwa [← hw2]
        have h1 : w₁ + u = a := congrArg Prod.fst hsum
        have hu1 : c • x = u := congrArg Prod.fst hc
        rw [← h1, ← hu1]
        exact mem_sup.mpr ⟨w₁, hw_inl, c • x, mem_span_singleton.mpr ⟨c, rfl⟩, rfl⟩
      have hrk1 := hcyc (fstInfInl W) le_top hfst_sup
      rw [freeProduct_rk_top_prod, freeProduct_rk_eq_min, hsnd, hrk1, QMatroid.rk_top,
        hBind.rk_eq_finrank, min_self]

/-- Corollary 3.8, item 2 (cyclic core): when `0 < nullity M₂ B` or `M₁` is coloopless,
`cyc (E₁ × B) = E₁ × (cyc₂ B)`. -/
theorem freeProduct_cyc_top_prod_of_pos_or_coloopless (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B : Submodule F E₂) (h : 0 < nullity M₂ B ∨ IsColoopless M₁) :
    (freeProduct M₁ M₂).cyc ((⊤ : Submodule F E₁).prod B) =
      (⊤ : Submodule F E₁).prod (M₂.cyc B) := by
  rw [freeProduct_cyc_top_prod]
  split_ifs with hnu
  · rfl
  · have hBind : M₂.IsIndep B :=
      (nullity_eq_zero_iff_isIndep M₂ B).mp (Nat.eq_zero_of_not_pos hnu)
    rw [(isColoopless_iff_cyc_top M₁).mp (h.resolve_left hnu), cyc_eq_bot_of_isIndep hBind]

/-- Corollary 3.8, item 3 (closure): `cl ((A × 0) ⊔ (E₁ × B)) = E₁ × (cl₂ B)`. -/
theorem freeProduct_closure_sup_prod_bot_top_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (A : Submodule F E₁) (B : Submodule F E₂) :
    (freeProduct M₁ M₂).closure ((A.prod ⊥) ⊔ ((⊤ : Submodule F E₁).prod B)) =
      (⊤ : Submodule F E₁).prod (M₂.closure B) := by
  rw [sup_eq_right.mpr (Submodule.prod_mono le_top bot_le), freeProduct_closure_top_prod]

/-- Corollary 3.8, item 3 (cyclic core): `cyc ((A × 0) ⊓ (E₁ × B)) = (cyc₁ A) × 0`. -/
theorem freeProduct_cyc_inf_prod_bot_top_prod (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (A : Submodule F E₁) (B : Submodule F E₂) :
    (freeProduct M₁ M₂).cyc ((A.prod ⊥) ⊓ ((⊤ : Submodule F E₁).prod B)) =
      (M₁.cyc A).prod ⊥ := by
  rw [inf_eq_left.mpr (Submodule.prod_mono le_top bot_le), freeProduct_cyc_prod_bot]

/-- Counterexample to the unconditioned closure equality in Corollary 3.8, item 1 (when
$r_1(\overline{X}+\overline{Y}) = r_1(E_1)$ and $M_2$ has loops). -/
theorem cor_cyc_cl_item1_counterexample :
    let M₁ := QMatroid.trivial (ZMod 2) (ZMod 2)
    let M₂ := QMatroid.trivial (ZMod 2) (ZMod 2)
    let X : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := (⊥ : Submodule (ZMod 2) (ZMod 2)).prod ⊥
    let Y : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := (⊥ : Submodule (ZMod 2) (ZMod 2)).prod ⊥
    (freeProduct M₁ M₂).closure (X ⊔ Y) ≠
      (M₁.closure ((⊥ : Submodule (ZMod 2) (ZMod 2)) ⊔ ⊥)).prod ⊥ := by
  intro M₁ M₂ X Y heq
  rw [show X ⊔ Y = (⊥ : Submodule (ZMod 2) (ZMod 2)).prod ⊥ from sup_idem _,
    freeProduct_closure_prod_bot] at heq
  have hnot : ¬ M₁.rk ⊥ < M₁.rank := by simp [M₁, QMatroid.rank_def]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at heq
  have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈
      (⊤ : Submodule (ZMod 2) (ZMod 2)).prod (M₂.closure ⊥) := by
    refine ⟨trivial, ?_⟩
    change (1 : ZMod 2) ∈ M₂.closure ⊥
    rw [QMatroid.mem_closure_bot_iff]
    simp [M₂]
  rw [heq] at hmem
  exact one_ne_zero (hmem.2 : (1 : ZMod 2) = 0)

/-- Counterexample to the unconditioned cyclic-core equality in Corollary 3.8, item 2 (when
$\nu_2(\overline{X}\cap\overline{Y}) = 0$ and $M_1$ has coloops). -/
theorem cor_cyc_cl_item2_counterexample :
    let M₁ := QMatroid.free (ZMod 2) (ZMod 2)
    let M₂ := QMatroid.free (ZMod 2) (ZMod 2)
    let X : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := (⊤ : Submodule (ZMod 2) (ZMod 2)).prod ⊥
    let Y : Submodule (ZMod 2) (ZMod 2 × ZMod 2) := (⊤ : Submodule (ZMod 2) (ZMod 2)).prod ⊥
    (freeProduct M₁ M₂).cyc (X ⊓ Y) ≠
      (⊤ : Submodule (ZMod 2) (ZMod 2)).prod
        (M₂.cyc ((⊥ : Submodule (ZMod 2) (ZMod 2)) ⊓ ⊥)) := by
  intro M₁ M₂ X Y heq
  rw [show X ⊓ Y = (⊤ : Submodule (ZMod 2) (ZMod 2)).prod ⊥ from inf_idem _,
    freeProduct_cyc_top_prod] at heq
  have hnot : ¬ 0 < nullity M₂ ⊥ := by simp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)] at heq
  have hmem : ((1 : ZMod 2), (0 : ZMod 2)) ∈
      (⊤ : Submodule (ZMod 2) (ZMod 2)).prod
        (M₂.cyc ((⊥ : Submodule (ZMod 2) (ZMod 2)) ⊓ ⊥)) := by simp
  rw [← heq, cyc_eq_bot_of_isIndep (by rw [QMatroid.isIndep_def]; simp [M₁])] at hmem
  exact one_ne_zero (hmem.1 : (1 : ZMod 2) = 0)

end ClosureAndCyc

/-! ### 4. Cyclic-Flat Cryptomorphism (Theorems 3.10 and 3.13) -/

section CyclicFlatsFreeProduct

variable {F E E₁ E₂ : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- The cyclic flats and rank function of any $q$-matroid satisfy axioms (Z0)–(Z3). -/
theorem isCyclicFlat_satisfiesCyclicFlatAxioms (M : QMatroid F E) :
    SatisfiesCyclicFlatAxioms {Z : Submodule F E | M.IsCyclicFlat Z} M.rk := by
  rw [satisfiesCyclicFlatAxioms_def]
  refine ⟨⟨(⊥ : M.CyclicFlat).carrier, (⊥ : M.CyclicFlat).isCyclicFlat,
    fun z hz ↦ (bot_le : (⊥ : M.CyclicFlat) ≤ ⟨z, hz⟩), QMatroid.CyclicFlat.rk_bot⟩,
    ?_, ?_, ?_⟩
  · intro a ha b hb
    let A : M.CyclicFlat := ⟨a, ha⟩
    let B : M.CyclicFlat := ⟨b, hb⟩
    refine ⟨⟨(A ⊔ B).carrier, (isJoinIn_def _ _ _ _).mpr ⟨(A ⊔ B).isCyclicFlat,
      (le_sup_left : A ≤ A ⊔ B), (le_sup_right : B ≤ A ⊔ B),
      fun w hw haw hbw ↦ (sup_le haw hbw : A ⊔ B ≤ ⟨w, hw⟩)⟩⟩,
      ⟨(A ⊓ B).carrier, (isMeetIn_def _ _ _ _).mpr ⟨(A ⊓ B).isCyclicFlat,
        (inf_le_left : A ⊓ B ≤ A), (inf_le_right : A ⊓ B ≤ B),
        fun w hw hwa hwb ↦ (le_inf hwa hwb : ⟨w, hw⟩ ≤ A ⊓ B)⟩⟩⟩
  · intro G hG F₀ hF₀ hlt
    exact M.rk_lt_and_add_finrank_lt_of_isFlat_lt_isOpen hG.isFlat hF₀.isOpen hlt
  · intro F₀ hF₀ G hG zSup zInf hSup hInf
    rw [isJoinIn_def] at hSup
    rw [isMeetIn_def] at hInf
    let A : M.CyclicFlat := ⟨F₀, hF₀⟩
    let B : M.CyclicFlat := ⟨G, hG⟩
    have hSupEq : zSup = (A ⊔ B).carrier :=
      le_antisymm (hSup.2.2.2 (A ⊔ B).carrier (A ⊔ B).isCyclicFlat
          (le_sup_left : A ≤ A ⊔ B) (le_sup_right : B ≤ A ⊔ B))
        (sup_le hSup.2.1 hSup.2.2.1 : A ⊔ B ≤ ⟨zSup, hSup.1⟩)
    have hInfEq : zInf = (A ⊓ B).carrier :=
      le_antisymm (le_inf hInf.2.1 hInf.2.2.1 : ⟨zInf, hInf.1⟩ ≤ A ⊓ B)
        (hInf.2.2.2 (A ⊓ B).carrier (A ⊓ B).isCyclicFlat
          (inf_le_left : A ⊓ B ≤ A) (inf_le_right : A ⊓ B ≤ B))
    subst hSupEq
    subst hInfEq
    exact QMatroid.CyclicFlat.rk_sup_add_rk_inf_add_le A B

/-- The base cyclic-flat family $\mathcal{Z} = \iota_1(\mathcal{Z}_1 \setminus \{E_1\}) \cup
\{E_1 \oplus Z : Z \in \mathcal{Z}_2 \setminus \{0\}\}$ (equation `eq:cyc_flat`). -/
def freeProductCyclicFlatsBase (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    Set (Submodule F (E₁ × E₂)) :=
  {Z | (∃ Z₁ : Submodule F E₁, M₁.IsCyclicFlat Z₁ ∧ Z₁ ≠ ⊤ ∧ Z = Z₁.prod ⊥) ∨
       (∃ Z₂ : Submodule F E₂, M₂.IsCyclicFlat Z₂ ∧ Z₂ ≠ ⊥ ∧
         Z = (⊤ : Submodule F E₁).prod Z₂)}

/-- The extended cyclic-flat family $\mathcal{Z}' = \mathcal{Z} \cup \{E_1 \times 0\}$. -/
def freeProductCyclicFlatsExtended (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂) :
    Set (Submodule F (E₁ × E₂)) :=
  freeProductCyclicFlatsBase M₁ M₂ ∪ {(⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂)}

theorem mem_freeProductCyclicFlatsBase_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (Z : Submodule F (E₁ × E₂)) :
    Z ∈ freeProductCyclicFlatsBase M₁ M₂ ↔
      (∃ Z₁ : Submodule F E₁, M₁.IsCyclicFlat Z₁ ∧ Z₁ ≠ ⊤ ∧ Z = Z₁.prod ⊥) ∨
      (∃ Z₂ : Submodule F E₂, M₂.IsCyclicFlat Z₂ ∧ Z₂ ≠ ⊥ ∧
        Z = (⊤ : Submodule F E₁).prod Z₂) := by
  rfl

theorem mem_freeProductCyclicFlatsExtended_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (Z : Submodule F (E₁ × E₂)) :
    Z ∈ freeProductCyclicFlatsExtended M₁ M₂ ↔
      Z ∈ freeProductCyclicFlatsBase M₁ M₂ ∨
        Z = (⊤ : Submodule F E₁).prod (⊥ : Submodule F E₂) := by
  rfl

omit [FiniteDimensional F E₁] [FiniteDimensional F E₂] in
private lemma prod_eq_prod_iff {A₁ A₂ : Submodule F E₁} {B₁ B₂ : Submodule F E₂} :
    A₁.prod B₁ = A₂.prod B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg fstInfInl h, by simpa using congrArg sndProj h⟩
  · rintro ⟨rfl, rfl⟩; rfl

private lemma freeProduct_isCyclicFlat_prod_bot_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (A : Submodule F E₁) :
    (freeProduct M₁ M₂).IsCyclicFlat (A.prod ⊥) ↔
      (M₁.IsCyclicFlat A ∧ A ≠ ⊤) ∨ (A = ⊤ ∧ IsColoopless M₁ ∧ IsLoopless M₂) := by
  simp only [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic, QMatroid.isFlat_iff_closure_eq,
    QMatroid.isCyclic_def, freeProduct_closure_prod_bot, freeProduct_cyc_prod_bot,
    prod_eq_prod_iff, and_true]
  by_cases htop : A = ⊤
  · subst htop
    simp [prod_eq_prod_iff, isColoopless_iff_cyc_top, isLoopless_iff_closure_bot, and_comm]
  · simp only [htop, ne_eq, not_false_eq_true, and_true, false_and, or_false]
    split_ifs with hlt
    · simp only [prod_eq_prod_iff, and_true]
    · simp only [prod_eq_prod_iff]
      constructor
      · rintro ⟨⟨hEq, _⟩, _⟩; exact absurd hEq.symm htop
      · rintro ⟨hflat, _⟩
        have hA_rank : M₁.rk A = M₁.rank := le_antisymm (M₁.rk_le_rank A) (not_lt.mp hlt)
        have hcl_top : M₁.closure A = ⊤ := eq_top_iff.mpr fun x _ ↦ by
          rw [QMatroid.mem_closure_iff]
          have h1 := M₁.rk_mono (le_sup_left : A ≤ A ⊔ F ∙ x)
          have h2 := M₁.rk_le_rank (A ⊔ F ∙ x)
          omega
        exact absurd (hflat.symm.trans hcl_top) htop

private lemma freeProduct_isCyclicFlat_top_prod_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (B : Submodule F E₂) :
    (freeProduct M₁ M₂).IsCyclicFlat ((⊤ : Submodule F E₁).prod B) ↔
      (M₂.IsCyclicFlat B ∧ B ≠ ⊥) ∨ (B = ⊥ ∧ IsColoopless M₁ ∧ IsLoopless M₂) := by
  simp only [QMatroid.isCyclicFlat_iff_isFlat_and_isCyclic, QMatroid.isFlat_iff_closure_eq,
    QMatroid.isCyclic_def, freeProduct_closure_top_prod, freeProduct_cyc_top_prod,
    prod_eq_prod_iff, true_and]
  by_cases hbot : B = ⊥
  · subst hbot
    simp [prod_eq_prod_iff, isColoopless_iff_cyc_top, isLoopless_iff_closure_bot, and_comm]
  · simp only [hbot, ne_eq, not_false_eq_true, and_true, false_and, or_false]
    split_ifs with hnu
    · simp only [prod_eq_prod_iff, true_and]
    · simp only [prod_eq_prod_iff]
      constructor
      · rintro ⟨_, ⟨_, hEq⟩⟩; exact absurd hEq.symm hbot
      · rintro ⟨_, hcyc⟩
        have hBind : M₂.IsIndep B :=
          (nullity_eq_zero_iff_isIndep M₂ B).mp (Nat.eq_zero_of_not_pos hnu)
        exact absurd (hcyc.symm.trans ((M₂.isIndep_iff_cyc_eq_bot B).mp hBind)) hbot

/-- Theorem 3.13 (`thm:union_of_cycflats`): characterization of the cyclic flats of
`freeProduct M₁ M₂`. -/
theorem freeProduct_isCyclicFlat_iff (M₁ : QMatroid F E₁) (M₂ : QMatroid F E₂)
    (Z : Submodule F (E₁ × E₂)) :
    (freeProduct M₁ M₂).IsCyclicFlat Z ↔
      Z ∈ freeProductCyclicFlatsBase M₁ M₂ ∨
        (Z = (⊤ : Submodule F E₁).prod ⊥ ∧ IsColoopless M₁ ∧ IsLoopless M₂) := by
  constructor
  · intro hZ
    rcases le_total (M₁.rk (fstInfInl Z) + Module.finrank F (sndProj Z))
        (M₁.rank + M₂.rk (sndProj Z)) with hle | hle
    · have hrkZ : (freeProduct M₁ M₂).rk Z =
          M₁.rk (fstInfInl Z) + Module.finrank F (sndProj Z) := by
        rw [freeProduct_rk_eq_min, min_eq_left hle]
      have hsub : (fstInfInl Z).prod (⊥ : Submodule F E₂) ≤ Z := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        have hy0 : y = 0 := hy
        subst hy0
        exact (mem_fstInfInl_iff Z x).mp hx
      have hEq : Z = (fstInfInl Z).prod (⊥ : Submodule F E₂) := by
        by_contra hne
        have hstrict := (freeProduct M₁ M₂).rk_add_finrank_lt_of_lt_isOpen hZ.isOpen
          (lt_of_le_of_ne hsub (Ne.symm hne))
        rw [hrkZ, freeProduct_rk_prod_bot, finrank_prod_eq, finrank_bot, add_zero,
          finrank_eq_finrank_fstInfInl_add_finrank_sndProj Z] at hstrict
        omega
      rw [hEq] at hZ
      rcases (freeProduct_isCyclicFlat_prod_bot_iff M₁ M₂ (fstInfInl Z)).mp hZ with
        ⟨h1, hne⟩ | ⟨htop, h1, h2⟩
      · exact Or.inl (Or.inl ⟨fstInfInl Z, h1, hne, hEq⟩)
      · exact Or.inr ⟨by rw [hEq, htop], h1, h2⟩
    · have hrkZ : (freeProduct M₁ M₂).rk Z = M₁.rank + M₂.rk (sndProj Z) := by
        rw [freeProduct_rk_eq_min, min_eq_right hle]
      have hsub : Z ≤ (⊤ : Submodule F E₁).prod (sndProj Z) :=
        fun ⟨x, y⟩ hxy ↦ ⟨trivial, (mem_sndProj_iff Z y).mpr ⟨x, hxy⟩⟩
      have hEq : Z = (⊤ : Submodule F E₁).prod (sndProj Z) := by
        by_contra hne
        have hstrict := (freeProduct M₁ M₂).rk_lt_of_isFlat_lt hZ.isFlat
          (lt_of_le_of_ne hsub hne)
        rw [hrkZ, freeProduct_rk_top_prod] at hstrict
        omega
      rw [hEq] at hZ
      rcases (freeProduct_isCyclicFlat_top_prod_iff M₁ M₂ (sndProj Z)).mp hZ with
        ⟨h2, hne⟩ | ⟨hbot, h1, h2⟩
      · exact Or.inl (Or.inr ⟨sndProj Z, h2, hne, hEq⟩)
      · exact Or.inr ⟨by rw [hEq, hbot], h1, h2⟩
  · rintro ((⟨Z₁, hZ₁, hne, rfl⟩ | ⟨Z₂, hZ₂, hne, rfl⟩) | ⟨rfl, h1, h2⟩)
    · exact (freeProduct_isCyclicFlat_prod_bot_iff M₁ M₂ Z₁).mpr (Or.inl ⟨hZ₁, hne⟩)
    · exact (freeProduct_isCyclicFlat_top_prod_iff M₁ M₂ Z₂).mpr (Or.inl ⟨hZ₂, hne⟩)
    · exact (freeProduct_isCyclicFlat_prod_bot_iff M₁ M₂ ⊤).mpr (Or.inr ⟨rfl, h1, h2⟩)

/-- Theorem 3.13 (`thm:union_of_cycflats`), coloopless-loopless branch: the cyclic flats of
`freeProduct M₁ M₂` are precisely `freeProductCyclicFlatsExtended M₁ M₂`. -/
theorem freeProduct_isCyclicFlat_iff_of_coloopless_loopless (M₁ : QMatroid F E₁)
    (M₂ : QMatroid F E₂) (h₁ : IsColoopless M₁) (h₂ : IsLoopless M₂)
    (Z : Submodule F (E₁ × E₂)) :
    (freeProduct M₁ M₂).IsCyclicFlat Z ↔ Z ∈ freeProductCyclicFlatsExtended M₁ M₂ := by
  rw [freeProduct_isCyclicFlat_iff, mem_freeProductCyclicFlatsExtended_iff]
  simp [h₁, h₂]

/-- Theorem 3.13 (`thm:union_of_cycflats`), loop/coloop branch: the cyclic flats of
`freeProduct M₁ M₂` are precisely `freeProductCyclicFlatsBase M₁ M₂`. -/
theorem freeProduct_isCyclicFlat_iff_of_not_coloopless_loopless (M₁ : QMatroid F E₁)
    (M₂ : QMatroid F E₂) (h : ¬ (IsColoopless M₁ ∧ IsLoopless M₂))
    (Z : Submodule F (E₁ × E₂)) :
    (freeProduct M₁ M₂).IsCyclicFlat Z ↔ Z ∈ freeProductCyclicFlatsBase M₁ M₂ := by
  rw [freeProduct_isCyclicFlat_iff]
  constructor
  · rintro (hb | ⟨_, h1, h2⟩)
    · exact hb
    · exact absurd ⟨h1, h2⟩ h
  · exact Or.inl

/-- Theorem 3.10 (`thm:cyc_flats_axioms`), part 1: when $M_1$ is coloopless and $M_2$ is loopless,
$\mathcal{Z}'$ satisfies the cyclic-flat axioms with respect to the rank function of
$M_1 \square M_2$. -/
theorem freeProductCyclicFlatsExtended_satisfiesCyclicFlatAxioms (M₁ : QMatroid F E₁)
    (M₂ : QMatroid F E₂) (h₁ : IsColoopless M₁) (h₂ : IsLoopless M₂) :
    SatisfiesCyclicFlatAxioms (freeProductCyclicFlatsExtended M₁ M₂) (freeProduct M₁ M₂).rk := by
  have heq : {Z : Submodule F (E₁ × E₂) | (freeProduct M₁ M₂).IsCyclicFlat Z} =
      freeProductCyclicFlatsExtended M₁ M₂ :=
    Set.ext (freeProduct_isCyclicFlat_iff_of_coloopless_loopless M₁ M₂ h₁ h₂)
  rw [← heq]
  exact isCyclicFlat_satisfiesCyclicFlatAxioms (freeProduct M₁ M₂)

/-- Theorem 3.10 (`thm:cyc_flats_axioms`), part 2: when $M_1$ has a coloop or $M_2$ has a loop,
$\mathcal{Z}$ satisfies the cyclic-flat axioms with respect to the rank function of
$M_1 \square M_2$. -/
theorem freeProductCyclicFlatsBase_satisfiesCyclicFlatAxioms (M₁ : QMatroid F E₁)
    (M₂ : QMatroid F E₂) (h : ¬ (IsColoopless M₁ ∧ IsLoopless M₂)) :
    SatisfiesCyclicFlatAxioms (freeProductCyclicFlatsBase M₁ M₂) (freeProduct M₁ M₂).rk := by
  have heq : {Z : Submodule F (E₁ × E₂) | (freeProduct M₁ M₂).IsCyclicFlat Z} =
      freeProductCyclicFlatsBase M₁ M₂ :=
    Set.ext (freeProduct_isCyclicFlat_iff_of_not_coloopless_loopless M₁ M₂ h)
  rw [← heq]
  exact isCyclicFlat_satisfiesCyclicFlatAxioms (freeProduct M₁ M₂)

end CyclicFlatsFreeProduct

/-! ### 5. Characterization of Free Products of Uniform $q$-Matroids (Theorem 3.14) -/

section UniformCharacterization

variable {F E E₁ E₂ : Type*} [Field F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
  [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
  [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]

/-- Boundary counterexample to Theorem 3.14 when $0 < k_1 + k_2 < n_1 + n_2$ holds without
$0 < k_i < n_i$: for $k_1 = 0, n_1 = 1, k_2 = 1, n_2 = 2$, the zero subspace is not a cyclic flat
of $U_{0,1} \square U_{1,2}$. -/
theorem thm_char_uniform_boundary_counterexample :
    let U₁ := QMatroid.uniform (ZMod 2) (Fin 1 → ZMod 2) 0
    let U₂ := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    let M := freeProduct U₁ U₂
    0 < M.rank ∧
      M.rank < Module.finrank (ZMod 2) ((Fin 1 → ZMod 2) × (Fin 2 → ZMod 2)) ∧
      ¬ M.IsCyclicFlat ⊥ := by
  intro U₁ U₂ M
  have hU1_rank : U₁.rank = 0 := by rw [QMatroid.rank_def, QMatroid.uniform_rk_apply]; simp
  have hU2_rank : U₂.rank = 1 := by
    rw [QMatroid.rank_def, QMatroid.uniform_rk_apply, finrank_top, Module.finrank_fin_fun]
    decide
  have hMrank : M.rank = 1 := by
    rw [show M = freeProduct U₁ U₂ from rfl, freeProduct_rank, hU1_rank, hU2_rank]
  refine ⟨by omega, ?_, ?_⟩
  · rw [hMrank, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
    decide
  · intro hbot
    let v : (Fin 1 → ZMod 2) × (Fin 2 → ZMod 2) := (fun _ ↦ 1, 0)
    have hflat := hbot.isFlat v (by
      intro hm
      rw [Submodule.mem_bot, Prod.mk_eq_zero] at hm
      exact one_ne_zero (congrFun hm.1 0))
    rw [QMatroid.rk_bot, bot_sup_eq] at hflat
    have hspan : (ZMod 2) ∙ v =
        ((ZMod 2) ∙ (fun _ ↦ 1 : Fin 1 → ZMod 2)).prod
          (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)) := by
      simpa [v] using prod_bot_sup_span_zero (F := ZMod 2) (E₁ := Fin 1 → ZMod 2)
        (E₂ := Fin 2 → ZMod 2) ⊥ (fun _ ↦ 1)
    rw [hspan, show M = freeProduct U₁ U₂ from rfl, freeProduct_rk_prod_bot,
      QMatroid.uniform_rk_apply] at hflat
    simp at hflat

private lemma freeProduct_uniform_isCyclicFlat_iff {k₁ k₂ : ℕ}
    (hk₁0 : 0 < k₁) (hk₁ : k₁ < Module.finrank F E₁)
    (hk₂0 : 0 < k₂) (hk₂ : k₂ < Module.finrank F E₂) (Z : Submodule F (E₁ × E₂)) :
    (freeProduct (QMatroid.uniform F E₁ k₁) (QMatroid.uniform F E₂ k₂)).IsCyclicFlat Z ↔
      Z = ⊥ ∨ Z = (⊤ : Submodule F E₁).prod ⊥ ∨ Z = ⊤ := by
  let U₁ := QMatroid.uniform F E₁ k₁
  let U₂ := QMatroid.uniform F E₂ k₂
  have hU1_cf : ∀ Z₁, U₁.IsCyclicFlat Z₁ ↔ Z₁ = ⊥ ∨ Z₁ = ⊤ :=
    QMatroid.uniform_isCyclicFlat_iff k₁ hk₁0 hk₁
  have hU2_cf : ∀ Z₂, U₂.IsCyclicFlat Z₂ ↔ Z₂ = ⊥ ∨ Z₂ = ⊤ :=
    QMatroid.uniform_isCyclicFlat_iff k₂ hk₂0 hk₂
  have hcoloop : IsColoopless U₁ :=
    (isColoopless_iff_isCyclicFlat_top U₁).mpr ((hU1_cf ⊤).mpr (Or.inr rfl))
  have hloop : IsLoopless U₂ :=
    (isLoopless_iff_isCyclicFlat_bot U₂).mpr ((hU2_cf ⊥).mpr (Or.inl rfl))
  have hbot_ne_top₁ : (⊥ : Submodule F E₁) ≠ ⊤ := fun h ↦ by
    have := congrArg (fun S : Submodule F E₁ ↦ Module.finrank F S) h
    rw [finrank_bot, finrank_top] at this; omega
  have htop_ne_bot₂ : (⊤ : Submodule F E₂) ≠ ⊥ := fun h ↦ by
    have := congrArg (fun S : Submodule F E₂ ↦ Module.finrank F S) h
    rw [finrank_top, finrank_bot] at this; omega
  have hbot_prod : (⊥ : Submodule F E₁).prod (⊥ : Submodule F E₂) = ⊥ := by ext ⟨x, y⟩; simp
  rw [freeProduct_isCyclicFlat_iff_of_coloopless_loopless U₁ U₂ hcoloop hloop,
    mem_freeProductCyclicFlatsExtended_iff, mem_freeProductCyclicFlatsBase_iff]
  constructor
  · rintro ((⟨Z₁, hZ₁, hne, rfl⟩ | ⟨Z₂, hZ₂, hne, rfl⟩) | rfl)
    · rcases (hU1_cf Z₁).mp hZ₁ with rfl | rfl
      · exact Or.inl hbot_prod
      · exact absurd rfl hne
    · rcases (hU2_cf Z₂).mp hZ₂ with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inr Submodule.prod_top)
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (Or.inl ⟨⊥, (hU1_cf ⊥).mpr (Or.inl rfl), hbot_ne_top₁, hbot_prod.symm⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨⊤, (hU2_cf ⊤).mpr (Or.inr rfl), htop_ne_bot₂,
        Submodule.prod_top.symm⟩)

/-- Isomorphism-invariance counterexample to Theorem 3.14: a $q$-matroid isomorphic to
$U_{1,2} \square U_{1,2}$ via coordinate swap does not have $E_1 \times 0$ as a cyclic flat. -/
theorem thm_char_uniform_iso_counterexample :
    let U₁ := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    let U₂ := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    let e := LinearEquiv.prodComm (ZMod 2) (Fin 2 → ZMod 2) (Fin 2 → ZMod 2)
    let M := (freeProduct U₁ U₂).mapEquiv e
    M.IsEquiv (freeProduct U₁ U₂) ∧
      ¬ M.IsCyclicFlat ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥) := by
  intro U₁ U₂ e M
  refine ⟨⟨((freeProduct U₁ U₂).mapEquivEquiv e).symm⟩, ?_⟩
  intro hcf
  have hcf' := (((freeProduct U₁ U₂).mapEquivEquiv e).symm.map_isCyclicFlat_iff
    ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥)).mpr hcf
  have hmap : ((⊤ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊥).map
      (((freeProduct U₁ U₂).mapEquivEquiv e).symm.toLinearEquiv.toLinearMap) =
      (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊤ := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
      true_and, and_true]
    exact ⟨fun ⟨⟨a, _⟩, rfl, hab⟩ ↦ (Prod.mk.inj (hab : (0, a) = (x, y))).1.symm,
      fun hx ↦ by subst hx; exact ⟨(y, 0), rfl, rfl⟩⟩
  rw [hmap, freeProduct_uniform_isCyclicFlat_iff (k₁ := 1) (k₂ := 1)
    (by decide) (by rw [Module.finrank_fin_fun]; decide)
    (by decide) (by rw [Module.finrank_fin_fun]; decide)] at hcf'
  have h10 : ((0 : Fin 2 → ZMod 2), (fun _ ↦ 1 : Fin 2 → ZMod 2)) ∈
      (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊤ := ⟨rfl, trivial⟩
  have h01 : ((fun _ ↦ 1 : Fin 2 → ZMod 2), (0 : Fin 2 → ZMod 2)) ∉
      (⊥ : Submodule (ZMod 2) (Fin 2 → ZMod 2)).prod ⊤ :=
    fun ⟨h1, _⟩ ↦ one_ne_zero (congrFun h1 0)
  rcases hcf' with h | h | h
  · rw [h, Submodule.mem_bot, Prod.mk_eq_zero] at h10
    exact one_ne_zero (congrFun h10.2 0)
  · rw [h, Submodule.mem_prod, Submodule.mem_bot] at h10
    exact one_ne_zero (congrFun h10.2 0)
  · rw [h] at h01
    exact h01 trivial

/-- Sharp equality characterization of $U_{k_1, n_1} \square U_{k_2, n_2}$ by its cyclic flats
(repaired Theorem 3.14 for fixed coordinates). -/
theorem eq_freeProduct_uniform_iff_cyclicFlats {k₁ k₂ : ℕ}
    (hk₁0 : 0 < k₁) (hk₁ : k₁ < Module.finrank F E₁)
    (hk₂0 : 0 < k₂) (hk₂ : k₂ < Module.finrank F E₂)
    (M : QMatroid F (E₁ × E₂)) (hM : M.rank = k₁ + k₂) :
    M = freeProduct (QMatroid.uniform F E₁ k₁) (QMatroid.uniform F E₂ k₂) ↔
      (∀ Z : Submodule F (E₁ × E₂),
        M.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = (⊤ : Submodule F E₁).prod ⊥ ∨ Z = ⊤) ∧
      M.rk ((⊤ : Submodule F E₁).prod ⊥) = k₁ := by
  let P := freeProduct (QMatroid.uniform F E₁ k₁) (QMatroid.uniform F E₂ k₂)
  have hU1_rank : (QMatroid.uniform F E₁ k₁).rank = k₁ := by
    rw [QMatroid.rank_def, QMatroid.uniform_rk_apply, finrank_top]
    exact Nat.min_eq_left hk₁.le
  have hU2_rank : (QMatroid.uniform F E₂ k₂).rank = k₂ := by
    rw [QMatroid.rank_def, QMatroid.uniform_rk_apply, finrank_top]
    exact Nat.min_eq_left hk₂.le
  have hP_rank : P.rank = k₁ + k₂ := by
    rw [show P = freeProduct _ _ from rfl, freeProduct_rank, hU1_rank, hU2_rank]
  have hP_rkW : P.rk ((⊤ : Submodule F E₁).prod ⊥) = k₁ := by
    rw [show P = freeProduct _ _ from rfl, freeProduct_rk_prod_bot, QMatroid.rk_top, hU1_rank]
  constructor
  · rintro rfl
    exact ⟨freeProduct_uniform_isCyclicFlat_iff hk₁0 hk₁ hk₂0 hk₂, hP_rkW⟩
  · rintro ⟨hZ, hrkW⟩
    apply QMatroid.ext_of_isCyclicFlat
    · intro Z; rw [hZ, freeProduct_uniform_isCyclicFlat_iff hk₁0 hk₁ hk₂0 hk₂]
    · intro Z hZM
      rcases (hZ Z).mp hZM with rfl | rfl | rfl
      · simp
      · rw [hrkW, hP_rkW]
      · rw [QMatroid.rk_top, QMatroid.rk_top, hM, hP_rank]

/-- Sharp isomorphism characterization of $U_{k_1, n_1} \square U_{k_2, n_2}$ by its cyclic flats
(repaired Theorem 3.14 up to equivalence). -/
theorem isEquiv_freeProduct_uniform_iff_cyclicFlats {k₁ k₂ : ℕ}
    (hk₁0 : 0 < k₁) (hk₁ : k₁ < Module.finrank F E₁)
    (hk₂0 : 0 < k₂) (hk₂ : k₂ < Module.finrank F E₂)
    (M : QMatroid F E)
    (hdim : Module.finrank F E = Module.finrank F E₁ + Module.finrank F E₂)
    (hM : M.rank = k₁ + k₂) :
    M.IsEquiv (freeProduct (QMatroid.uniform F E₁ k₁) (QMatroid.uniform F E₂ k₂)) ↔
      ∃ W : Submodule F E,
        Module.finrank F W = Module.finrank F E₁ ∧
        (∀ Z : Submodule F E, M.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = W ∨ Z = ⊤) ∧
        M.rk W = k₁ := by
  let P := freeProduct (QMatroid.uniform F E₁ k₁) (QMatroid.uniform F E₂ k₂)
  have hP_cf : ∀ Z, P.IsCyclicFlat Z ↔ Z = ⊥ ∨ Z = (⊤ : Submodule F E₁).prod ⊥ ∨ Z = ⊤ :=
    freeProduct_uniform_isCyclicFlat_iff hk₁0 hk₁ hk₂0 hk₂
  have hU1_rank : (QMatroid.uniform F E₁ k₁).rank = k₁ := by
    rw [QMatroid.rank_def, QMatroid.uniform_rk_apply, finrank_top]
    exact Nat.min_eq_left hk₁.le
  have hP_rkW : P.rk ((⊤ : Submodule F E₁).prod ⊥) = k₁ := by
    rw [show P = freeProduct _ _ from rfl, freeProduct_rk_prod_bot, QMatroid.rk_top, hU1_rank]
  constructor
  · rintro ⟨e⟩
    let W : Submodule F E :=
      ((⊤ : Submodule F E₁).prod ⊥).map e.toLinearEquiv.symm.toLinearMap
    have hWmap : W.map e.toLinearEquiv.toLinearMap = (⊤ : Submodule F E₁).prod ⊥ := by
      dsimp only [W]; rw [← Submodule.map_comp]; ext ⟨x, y⟩; simp
    refine ⟨W, ?_, ?_, ?_⟩
    · have h1 := (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
        e.toLinearEquiv.injective W).finrank_eq
      rw [hWmap, finrank_prod_eq, finrank_top, finrank_bot, add_zero] at h1
      exact h1
    · intro Z
      rw [← e.map_isCyclicFlat_iff Z, hP_cf]
      have hinj := Submodule.map_injective_of_injective e.toLinearEquiv.injective
      have hbot : (⊥ : Submodule F E).map e.toLinearEquiv.toLinearMap = ⊥ := Submodule.map_bot _
      have htop : (⊤ : Submodule F E).map e.toLinearEquiv.toLinearMap = ⊤ :=
        (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.toLinearEquiv.surjective)
      rw [← hbot, ← hWmap, ← htop, hinj.eq_iff, hinj.eq_iff, hinj.eq_iff]
    · rw [← e.map_rk W, hWmap, hP_rkW]
  · rintro ⟨W, hWdim, hZ, hWrk⟩
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq W W'
    rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hdim_sum
    have hW'dim : Module.finrank F W' = Module.finrank F E₂ := by omega
    let e₁ : W ≃ₗ[F] E₁ := LinearEquiv.ofFinrankEq W E₁ hWdim
    let e₂ : W' ≃ₗ[F] E₂ := LinearEquiv.ofFinrankEq W' E₂ hW'dim
    let e : E ≃ₗ[F] E₁ × E₂ :=
      (Submodule.prodEquivOfIsCompl W W' hcompl).symm.trans (LinearEquiv.prodCongr e₁ e₂)
    have hpre_inl : ∀ w : W,
        (Submodule.prodEquivOfIsCompl W W' hcompl).symm (w : E) = (w, 0) := fun w ↦ by
      apply (Submodule.prodEquivOfIsCompl W W' hcompl).injective
      rw [LinearEquiv.apply_symm_apply]
      symm
      change (w : E) + (0 : E) = (w : E)
      exact add_zero _
    have hWmap : W.map e.toLinearMap = (⊤ : Submodule F E₁).prod ⊥ := by
      ext ⟨x, y⟩
      simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, Submodule.mem_bot,
        true_and]
      constructor
      · rintro ⟨w, hwW, hwxy⟩
        change e w = (x, y) at hwxy
        have happly : e w = (e₁ ⟨w, hwW⟩, 0) := by
          change LinearEquiv.prodCongr e₁ e₂
            ((Submodule.prodEquivOfIsCompl W W' hcompl).symm w) = _
          rw [hpre_inl ⟨w, hwW⟩]; simp
        rw [happly] at hwxy
        exact (Prod.mk.inj hwxy).2.symm
      · rintro rfl
        refine ⟨(e₁.symm x : E), (e₁.symm x).2, ?_⟩
        change LinearEquiv.prodCongr e₁ e₂
          ((Submodule.prodEquivOfIsCompl W W' hcompl).symm (e₁.symm x : E)) = (x, 0)
        rw [hpre_inl (e₁.symm x)]; simp
    let N : QMatroid F (E₁ × E₂) := M.mapEquiv e
    let eqv : M.Equiv N := M.mapEquivEquiv e
    have hNrank : N.rank = k₁ + k₂ := by
      rw [QMatroid.rank_def, ← hM, QMatroid.rank_def, ← eqv.map_rk ⊤]
      congr 1
      exact ((Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.surjective)).symm
    have hN_eq : N = P := by
      refine (eq_freeProduct_uniform_iff_cyclicFlats hk₁0 hk₁ hk₂0 hk₂ N hNrank).mpr ⟨?_, ?_⟩
      · intro Z
        have hZback : (Z.map e.symm.toLinearMap).map e.toLinearMap = Z := by
          rw [← Submodule.map_comp]; ext p; simp
        have hcf := eqv.map_isCyclicFlat_iff (Z.map e.symm.toLinearMap)
        change N.IsCyclicFlat ((Z.map e.symm.toLinearMap).map e.toLinearMap) ↔
          M.IsCyclicFlat (Z.map e.symm.toLinearMap) at hcf
        rw [hZback, hZ] at hcf
        rw [hcf]
        have hinj := Submodule.map_injective_of_injective e.injective
        have hbot : (⊥ : Submodule F E).map e.toLinearMap = ⊥ := Submodule.map_bot _
        have htop : (⊤ : Submodule F E).map e.toLinearMap = ⊤ :=
          (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.surjective)
        rw [← hinj.eq_iff, ← hinj.eq_iff, ← hinj.eq_iff, hZback, hbot, hWmap, htop]
      · rw [← hWmap]
        exact (eqv.map_rk W).trans hWrk
    change M.IsEquiv P
    exact ⟨hN_eq ▸ eqv⟩

end UniformCharacterization

end

end

end Papers.arxiv_2412_13025
