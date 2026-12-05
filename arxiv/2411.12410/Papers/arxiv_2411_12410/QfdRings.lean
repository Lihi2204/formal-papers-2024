module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasief Khlaif, Mohammad Saleh, "Further
   Notes on Tightness", arXiv:2411.12410, https://arxiv.org/abs/2411.12410. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12410.TightEquivalence

import PaperLib.Algebra.Module.BaerInjective
import PaperLib.RingTheory.SimpleModule.Socle
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Weak Injectivity, Tightness, and Direct-Sum Characterizations of q.f.d. Rings

Formalizes binary and finite product closure of weak injectivity, arbitrary-universe direct-sum
closure over q.f.d. rings, the reverse q.f.d. characterization from indecomposable injectives, and
Theorems 2.5, 4.13, and 4.24(1–14) (left and right) from `arXiv:2411.12410` (`paper.tex` lines
103–117, 339–351, 427–443). Items `(15)–(18)` of Theorem 4.24 fail over every nontrivial ring;
`thm_4_24_left_tfae` and `thm_4_24_right_tfae` formalize the valid 14-way equivalence `(1)–(14)`.
-/

public section

namespace Papers.arxiv_2411_12410

universe u v v' w

/-! ### 1. Binary and Finite Product Closure of Weak Injectivity -/

/-- Binary direct products preserve relative weak injectivity over any ring `R`. -/
theorem isWeaklyRelInjective_prod {R : Type u} {M₁ : Type v} {M₂ : Type v'} {N : Type w}
    [Ring R] [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N] [Module R N]
    (h₁ : IsWeaklyRelInjective R M₁ N) (h₂ : IsWeaklyRelInjective R M₂ N) :
    IsWeaklyRelInjective R (M₁ × M₂) N := by
  have : Small.{max u (max v v')} R := ⟨ULift.{max v v'} R, ⟨Equiv.ulift.symm⟩⟩
  obtain ⟨E₁, _, _, ε₁, hε₁⟩ := exists_isInjectiveEnvelope_max R (ULift.{v'} M₁)
  obtain ⟨E₂, _, _, ε₂, hε₂⟩ := exists_isInjectiveEnvelope_max R (ULift.{v} M₂)
  let e₁ : M₁ ≃ₗ[R] ULift.{v'} M₁ := (ULift.moduleEquiv (R := R) (M := M₁)).symm
  let e₂ : M₂ ≃ₗ[R] ULift.{v} M₂ := (ULift.moduleEquiv (R := R) (M := M₂)).symm
  have hε₁' : TauCeti.IsInjectiveEnvelope (ε₁ ∘ₗ e₁.toLinearMap) :=
    hε₁.comp e₁.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  have hε₂' : TauCeti.IsInjectiveEnvelope (ε₂ ∘ₗ e₂.toLinearMap) :=
    hε₂.comp e₂.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top)
  have hε₁₂ : TauCeti.IsInjectiveEnvelope
      (LinearMap.prodMap (ε₁ ∘ₗ e₁.toLinearMap) (ε₂ ∘ₗ e₂.toLinearMap)) :=
    isInjectiveEnvelope_prodMap hε₁' hε₂'
  rw [isWeaklyRelInjective_iff_of_isInjectiveEnvelope hε₁₂]; intro σ
  obtain ⟨X₁, hX₁, ⟨eq₁⟩⟩ :=
    (isWeaklyRelInjective_iff_of_isInjectiveEnvelope hε₁').mp h₁ (LinearMap.fst R E₁ E₂ ∘ₗ σ)
  obtain ⟨X₂, hX₂, ⟨eq₂⟩⟩ :=
    (isWeaklyRelInjective_iff_of_isInjectiveEnvelope hε₂').mp h₂ (LinearMap.snd R E₁ E₂ ∘ₗ σ)
  refine ⟨X₁.prod X₂, ?_, ⟨(Submodule.prodEquiv X₁ X₂).trans (eq₁.prodCongr eq₂)⟩⟩
  rintro _ ⟨n, rfl⟩; exact ⟨hX₁ ⟨n, rfl⟩, hX₂ ⟨n, rfl⟩⟩

/-- Binary direct sums of weakly injective modules are weakly injective over any ring `R`. -/
theorem isWeaklyInjective_prod {R : Type u} {M₁ : Type v} {M₂ : Type v'} [Ring R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (h₁ : IsWeaklyInjective R M₁) (h₂ : IsWeaklyInjective R M₂) :
    IsWeaklyInjective R (M₁ × M₂) := by
  rw [isWeaklyInjective_def] at h₁ h₂ ⊢
  exact fun N _ _ _ ↦ isWeaklyRelInjective_prod (h₁ N) (h₂ N)

/-- Finite direct sums `∀ i : Fin n, M i` of weakly injective modules are weakly injective over
any ring `R`. -/
theorem isWeaklyInjective_pi_fin {R : Type u} [Ring R] :
    ∀ (n : ℕ) (M : Fin n → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
      (∀ i, IsWeaklyInjective R (M i)) → IsWeaklyInjective R (∀ i : Fin n, M i)
  | 0, M, _, _, _ => by
    rw [isWeaklyInjective_def]; intro N _ _ _; rw [isWeaklyRelInjective_def]; intro E _ _ ε hε σ
    have hbot : LinearMap.range ε = ⊥ :=
      (Submodule.eq_bot_iff _).mpr fun _ ⟨x, hx⟩ ↦ by rw [← hx, Subsingleton.elim x 0, map_zero]
    have : Subsingleton E := TauCeti.isEssential_bot_iff.mp (hbot ▸ hε.isEssential_range)
    refine ⟨⊥, fun y _ ↦ (Submodule.mem_bot R).mpr (Subsingleton.elim y 0), ⟨{
      toFun := fun _ ↦ 0, invFun := fun _ ↦ 0, left_inv := fun _ ↦ Subsingleton.elim _ _,
      right_inv := fun _ ↦ Subsingleton.elim _ _,
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }⟩⟩
  | n + 1, M, _, _, hM => by
    let e : (M 0 × (∀ i : Fin n, M i.succ)) ≃ₗ[R] (∀ i : Fin (n + 1), M i) :=
      { toFun := fun p i ↦ Fin.cases p.1 p.2 i, invFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun f ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_add' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp
        map_smul' := fun _ _ ↦ by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    exact isWeaklyInjective_of_linearEquiv e
      (isWeaklyInjective_prod (hM 0) (isWeaklyInjective_pi_fin n _ fun i ↦ hM i.succ))

/-! ### 2. Arbitrary-Universe Forward Closure Lemmas over `IsLeftQfd R` -/

private lemma exists_fg_le_and_isEssential_of_hasFiniteGoldieDim {R : Type u} {W : Type v}
    [Ring R] [AddCommGroup W] [Module R W] (hW : Module.HasFiniteGoldieDim R W) :
    ∃ K : Submodule R W, K.FG ∧ TauCeti.IsEssential K := by
  classical
  obtain ⟨EW, _, _, εW, hεW⟩ := exists_isInjectiveEnvelope_max R W
  have : Module.Injective R EW := hεW.moduleInjective
  have hEW_fin := isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective.mpr
    ((hasFiniteGoldieDim_iff_of_isEssentialEmbedding
      (.mk hεW.injective hεW.isEssential_range)).mp hW)
  rw [isFiniteDirectSumOfIndecomposables_def] at hEW_fin
  obtain ⟨n, G, hG_ind, hG_top, hG_indec⟩ := hEW_fin
  have hne : ∀ i : Fin n, ∃ g : G i, g ≠ 0 := fun i ↦
    let : Nontrivial (G i) := (hG_indec i).nontrivial; exists_ne 0
  choose g hg0 using hne
  have hmem_range : ∀ i : Fin n, ∃ w : W, εW w ∈ G i ∧ εW w ≠ 0 := fun i ↦ by
    have hgi_ne : (g i : EW) ≠ 0 := fun h0 ↦ hg0 i (Subtype.ext h0)
    obtain ⟨r, ⟨w, hw⟩, hr0⟩ :=
      (TauCeti.isEssential_iff_forall_exists_smul.mp hεW.isEssential_range) (g i : EW) hgi_ne
    exact ⟨w, hw ▸ (G i).smul_mem r (g i).2, hw ▸ hr0⟩
  choose w hwG hw0 using hmem_range
  let K : Submodule R W := ⨆ i : Fin n, Submodule.span R {w i}
  let L : Fin n → Submodule R EW := fun i ↦ Submodule.span R {εW (w i)}
  have hLG : ∀ i, L i ≤ G i := fun i ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr (hwG i)
  have hL_ess : ∀ i, TauCeti.IsEssential ((L i).comap (G i).subtype) := fun i ↦ by
    have hGi_compl : IsCompl (G i) (⨆ t ≠ i, G t) := ⟨hG_ind i, by
      rw [codisjoint_iff]; refine top_unique (hG_top ▸ iSup_le fun t ↦ ?_)
      by_cases hti : t = i
      · subst hti; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le t hti le_rfl)⟩
    have : Module.Injective R (G i) := Module.Injective.of_isCompl hGi_compl
    have hUnif := isUniform_of_injective_of_isIndecomposableModule (hG_indec i)
    refine hUnif.isEssential_of_ne_bot fun hbot ↦ hw0 i ?_
    have hmem : (⟨εW (w i), hwG i⟩ : G i) ∈ (L i).comap (G i).subtype :=
      Submodule.mem_span_singleton_self (εW (w i))
    rw [hbot, Submodule.mem_bot] at hmem; exact congrArg Subtype.val hmem
  have hKmap_ess : TauCeti.IsEssential (K.map εW) := by
    rw [show K.map εW = ⨆ i : Fin n, L i by
      simp only [K, Submodule.map_iSup, Submodule.map_span, Set.image_singleton, L]]
    exact isEssential_fin_iSup n G L hG_ind hG_top hLG hL_ess
  refine ⟨K, Submodule.fg_iSup _ fun i ↦ Submodule.fg_span (Set.finite_singleton (w i)),
    TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx0 ↦ ?_⟩
  have hεx : εW x ≠ 0 := fun h0 ↦ hx0 (hεW.injective (h0.trans (map_zero εW).symm))
  obtain ⟨r, hrK, hr0⟩ := (TauCeti.isEssential_iff_forall_exists_smul.mp hKmap_ess) (εW x) hεx
  obtain ⟨k, hkK, hkx⟩ := Submodule.mem_map.mp hrK
  exact ⟨r, (hεW.injective ((map_smul εW r x).trans hkx.symm)) ▸ hkK,
    fun h0 ↦ hr0 (by rw [← map_smul, h0, map_zero])⟩

private noncomputable def dfinsuppSplitEquiv {R : Type u} [Ring R] {ι : Type w}
    (M : ι → Type v) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (F : Finset ι) :
    (Π₀ i, M i) ≃ₗ[R] (∀ i : F, M i.1) × (Π₀ j : {j : ι // j ∉ F}, M j.1) := by
  classical
  let P := Π₀ i, M i; let P₁ := ∀ i : F, M i.1; let P₂ := Π₀ j : {j : ι // j ∉ F}, M j.1
  let proj₁ : P →ₗ[R] P₁ := LinearMap.pi fun i : F ↦ DFinsupp.lapply i.1
  let proj₂ : P →ₗ[R] P₂ := DFinsupp.subtypeDomainLinearMap R M (· ∉ F)
  let incl₁ : P₁ →ₗ[R] P := DFinsupp.lmk F
  let incl₂ : P₂ →ₗ[R] P := DFinsupp.coprodMap fun j : {j : ι // j ∉ F} ↦ DFinsupp.lsingle j.1
  have hcomp_l : incl₁.comp proj₁ + incl₂.comp proj₂ = LinearMap.id := by
    apply DFinsupp.lhom_ext; intro i m
    change incl₁ (proj₁ (DFinsupp.single i m)) + incl₂ (proj₂ (DFinsupp.single i m)) =
      DFinsupp.single i m
    by_cases hi : i ∈ F
    · have hp₂ : proj₂ (DFinsupp.single i m) = 0 := DFinsupp.ext fun j ↦ by
        change DFinsupp.subtypeDomain (· ∉ F) (DFinsupp.single i m) j = 0
        rw [DFinsupp.subtypeDomain_apply,
          DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem hi j.2).symm]
      rw [hp₂, map_zero, add_zero]; ext k; by_cases hk : k ∈ F
      · change DFinsupp.mk F (fun j : F ↦ (DFinsupp.single i m) j.1) k = _
        exact DFinsupp.mk_of_mem hk
      · change DFinsupp.mk F (fun j : F ↦ (DFinsupp.single i m) j.1) k = _
        rw [DFinsupp.mk_of_notMem hk,
          DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem hi hk).symm]
    · have hp₁ : proj₁ (DFinsupp.single i m) = 0 := by
        ext j; change (DFinsupp.single i m) j.1 = 0
        exact DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem j.2 hi)
      have hp₂ : proj₂ (DFinsupp.single i m) = DFinsupp.single ⟨i, hi⟩ m := DFinsupp.ext fun j ↦ by
        change DFinsupp.subtypeDomain (· ∉ F) (DFinsupp.single i m) j = _
        rw [DFinsupp.subtypeDomain_apply]
        by_cases hj : j = ⟨i, hi⟩
        · subst hj; rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
        · rw [DFinsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hj), DFinsupp.single_eq_of_ne hj]
      rw [hp₁, map_zero, zero_add, hp₂]
      dsimp only [incl₂]; rw [DFinsupp.coprodMap_apply_single, DFinsupp.lsingle_apply]
  have h12 : proj₁.comp incl₂ = 0 := DFinsupp.lhom_ext fun j y ↦ by
    ext i; dsimp only [LinearMap.comp_apply, proj₁, incl₂]
    rw [LinearMap.pi_apply, DFinsupp.lapply_apply, DFinsupp.coprodMap_apply_single,
      DFinsupp.lsingle_apply, LinearMap.zero_apply, Pi.zero_apply,
      DFinsupp.single_eq_of_ne (ne_of_mem_of_not_mem i.2 j.2)]
  have h21 : proj₂.comp incl₁ = 0 := LinearMap.ext fun x ↦ DFinsupp.ext fun j ↦ by
    change DFinsupp.subtypeDomain (· ∉ F) (DFinsupp.lmk F x) j = 0
    rw [DFinsupp.subtypeDomain_apply, DFinsupp.lmk_apply, DFinsupp.mk_of_notMem j.2]
  have h22 : proj₂.comp incl₂ = LinearMap.id := DFinsupp.lhom_ext fun j y ↦ DFinsupp.ext fun k ↦ by
    dsimp only [LinearMap.comp_apply, proj₂, incl₂, DFinsupp.subtypeDomainLinearMap]
    change DFinsupp.subtypeDomain (· ∉ F) _ k = _
    rw [DFinsupp.subtypeDomain_apply, DFinsupp.coprodMap_apply_single, DFinsupp.lsingle_apply,
      LinearMap.id_apply]
    by_cases hk : k = j
    · subst hk; rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
    · rw [DFinsupp.single_eq_of_ne (Subtype.coe_ne_coe.mpr hk), DFinsupp.single_eq_of_ne hk]
  exact
    { toFun := fun p ↦ (proj₁ p, proj₂ p), invFun := fun x ↦ incl₁ x.1 + incl₂ x.2
      left_inv := fun p ↦ LinearMap.congr_fun hcomp_l p
      right_inv := fun ⟨x₁, x₂⟩ ↦ Prod.ext
        (by
          have h11 : proj₁ (incl₁ x₁) = x₁ := by
            ext i; change DFinsupp.mk F x₁ i.1 = x₁ i; exact DFinsupp.mk_of_mem i.2
          have h12' : proj₁ (incl₂ x₂) = 0 := LinearMap.congr_fun h12 x₂
          simp only [map_add, h11, h12', add_zero])
        (by
          have h21' : proj₂ (incl₁ x₁) = 0 := LinearMap.congr_fun h21 x₁
          have h22' : proj₂ (incl₂ x₂) = x₂ := LinearMap.congr_fun h22 x₂
          simp only [map_add, h21', h22', zero_add])
      map_add' := fun p q ↦ Prod.ext (map_add proj₁ p q) (map_add proj₂ p q)
      map_smul' := fun r p ↦ Prod.ext (map_smul proj₁ r p) (map_smul proj₂ r p) }

private lemma isEssential_comap_map_equiv {R : Type u} {E₁ : Type v} {E₂ : Type w} [Ring R]
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
    (e : E₁ ≃ₗ[R] E₂) {W S : Submodule R E₁} (hWS : W ≤ S)
    (hess : TauCeti.IsEssential (W.comap S.subtype)) :
    TauCeti.IsEssential ((W.map e.toLinearMap).comap (S.map e.toLinearMap).subtype) := by
  let eS : S ≃ₗ[R] S.map e.toLinearMap := S.equivMapOfInjective e.toLinearMap e.injective
  have hmap : (W.comap S.subtype).map eS.toLinearMap =
      (W.map e.toLinearMap).comap (S.map e.toLinearMap).subtype := by
    ext ⟨y, hy⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype, eS]
    exact ⟨fun ⟨⟨x, _⟩, hxW, hxy⟩ ↦ ⟨x, hxW, congrArg Subtype.val hxy⟩,
      fun ⟨x, hxW, hxy⟩ ↦ ⟨⟨x, hWS hxW⟩, hxW, Subtype.ext hxy⟩⟩
  rw [← hmap]; exact (TauCeti.isEssential_map_equiv_iff eS).mpr hess

private lemma range_codRestrict {R : Type u} {E : Type v} [Ring R] [AddCommGroup E] [Module R E]
    {A B : Submodule R E} (hAB : A ≤ B) :
    LinearMap.range (A.subtype.codRestrict B fun x ↦ hAB x.2) = A.comap B.subtype := by
  ext ⟨x, _⟩
  exact ⟨fun ⟨a, ha⟩ ↦ by have h : (a : E) = x := congrArg Subtype.val ha; exact h ▸ a.2,
    fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩

/-- **Direct sums of weakly injective modules over a left q.f.d. ring are weakly injective**
(arbitrary index and module universes). -/
theorem isWeaklyInjective_dfinsupp_of_isLeftQfd {R : Type u} {ι : Type w} {M : ι → Type v}
    [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hR : IsLeftQfd R) (hM : ∀ i : ι, IsWeaklyInjective R (M i)) :
    IsWeaklyInjective R (Π₀ i : ι, M i) := by
  classical
  let P := Π₀ i : ι, M i
  have : Small.{max u (max w v)} R := ⟨ULift.{max w v} R, ⟨Equiv.ulift.symm⟩⟩
  refine isWeaklyInjective_of_forall_fg_range fun {E _ _ ε} hε {S₀} hS₀_fg ↦ ?_
  have : Module.Finite R S₀ := Module.Finite.iff_fg.mpr hS₀_fg
  have hS₀_dim : Module.HasFiniteGoldieDim R S₀ := hasFiniteGoldieDim_of_isLeftQfd_of_finite hR
  let U₀ : Submodule R S₀ := (LinearMap.range ε).comap S₀.subtype
  have hU₀_ess : TauCeti.IsEssential U₀ := hε.isEssential_range.comap S₀.subtype
  obtain ⟨K₀, hK₀_fg, hK₀_ess⟩ :=
    exists_fg_le_and_isEssential_of_hasFiniteGoldieDim (hS₀_dim.of_injective U₀.injective_subtype)
  let W : Submodule R E := K₀.map (S₀.subtype ∘ₗ U₀.subtype)
  have hWS₀ : W ≤ S₀ := by rintro _ ⟨⟨⟨x, hxS⟩, _⟩, _, rfl⟩; exact hxS
  have hW_ess_S₀ : TauCeti.IsEssential (W.comap S₀.subtype) := by
    have hmap_eq : W.comap S₀.subtype = K₀.map U₀.subtype := by
      ext ⟨x, hx⟩
      simp only [W, Submodule.mem_comap, Submodule.mem_map, LinearMap.comp_apply,
        Submodule.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨hx, h1, h2⟩⟩
    rw [hmap_eq]
    exact hK₀_ess.map U₀.injective_subtype (by rw [Submodule.range_subtype]; exact hU₀_ess)
  obtain ⟨T, hT⟩ := hK₀_fg.map (S₀.subtype ∘ₗ U₀.subtype)
  have hT_range : ∀ t : T, ∃ p : P, ε p = t.1 := fun t ↦ by
    obtain ⟨⟨⟨_, _⟩, hxU⟩, _, rfl⟩ := hT ▸ Submodule.subset_span t.2; exact hxU
  choose p₀ hp₀ using hT_range
  let F : Finset ι := Finset.univ.biUnion fun t : T ↦ (p₀ t).support
  have hW_supp : ∀ w ∈ W, ∃ q : P, ε q = w ∧ ∀ j ∉ F, q j = 0 := fun w hw ↦
    Submodule.span_induction (p := fun y _ ↦ ∃ q : P, ε q = y ∧ ∀ j ∉ F, q j = 0)
      (fun t ht ↦ ⟨p₀ ⟨t, ht⟩, hp₀ ⟨t, ht⟩, fun j hj ↦ DFinsupp.notMem_support_iff.mp fun hm ↦
        hj (Finset.mem_biUnion.mpr ⟨⟨t, ht⟩, Finset.mem_univ _, hm⟩)⟩)
      ⟨0, map_zero ε, fun _ _ ↦ rfl⟩
      (fun _ _ _ _ ⟨q₁, hq₁, hs₁⟩ ⟨q₂, hq₂, hs₂⟩ ↦ ⟨q₁ + q₂, by rw [map_add, hq₁, hq₂],
        fun j hj ↦ by rw [DFinsupp.add_apply, hs₁ j hj, hs₂ j hj, add_zero]⟩)
      (fun r _ _ ⟨q, hq, hs⟩ ↦ ⟨r • q, by rw [map_smul, hq],
        fun j hj ↦ by rw [DFinsupp.smul_apply, hs j hj, smul_zero]⟩)
      (show w ∈ Submodule.span R (T : Set E) from hT.symm ▸ hw)
  let P₁ := ∀ i : F, M i.1; let P₂ := Π₀ j : {j : ι // j ∉ F}, M j.1
  let eP : P ≃ₗ[R] P₁ × P₂ := dfinsuppSplitEquiv (R := R) M F
  have hP₁_weak : IsWeaklyInjective R P₁ := isWeaklyInjective_of_linearEquiv
    (LinearEquiv.piCongrLeft' R (fun i : F ↦ M i.1) F.equivFin).symm
    (isWeaklyInjective_pi_fin F.card (fun k ↦ M (F.equivFin.symm k).1) fun k ↦ hM _)
  obtain ⟨E₁, _, _, ε₁, hε₁⟩ := exists_isInjectiveEnvelope_max R P₁
  obtain ⟨E₂, _, _, ε₂, hε₂⟩ := exists_isInjectiveEnvelope_max R P₂
  have hε₁₂ : TauCeti.IsInjectiveEnvelope (LinearMap.prodMap ε₁ ε₂) :=
    isInjectiveEnvelope_prodMap hε₁ hε₂
  obtain ⟨eE, heE⟩ := hε.exists_linearEquiv
    (hε₁₂.comp eP.injective (by rw [LinearEquiv.range]; exact TauCeti.isEssential_top))
  let S' := S₀.map eE.toLinearMap; let W' := W.map eE.toLinearMap
  let E₁_sub : Submodule R (E₁ × E₂) := (⊤ : Submodule R E₁).prod (⊥ : Submodule R E₂)
  let eE₁ : E₁_sub ≃ₗ[R] E₁ :=
    { toFun := fun x ↦ x.1.1, invFun := fun y ↦ ⟨(y, 0), trivial, rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext rfl ((Submodule.mem_bot R).mp x.2.2).symm)
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hInjE₁_sub : Module.Injective R E₁_sub :=
    ⟨fun {X Y} _ _ _ _ g hg f ↦ let ⟨h, hh⟩ := hε₁.moduleInjective.out g hg (eE₁.toLinearMap ∘ₗ f)
      ⟨eE₁.symm.toLinearMap ∘ₗ h, fun x ↦ eE₁.injective (by simpa using hh x)⟩⟩
  have hW'E₁ : W' ≤ E₁_sub := by
    rintro _ ⟨w, hwW, rfl⟩; obtain ⟨q, rfl, hqsupp⟩ := hW_supp w hwW
    have hq' := LinearMap.congr_fun heE q
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prodMap_apply] at hq'
    change eE (ε q) ∈ E₁_sub; rw [hq']; refine ⟨trivial, ?_⟩
    have h2 : (eP q).2 = 0 := DFinsupp.ext fun j ↦ hqsupp j.1 j.2
    change ε₂ (eP q).2 ∈ (⊥ : Submodule R E₂); rw [h2, map_zero, Submodule.mem_bot]
  have : Module.Injective R (E₁ × E₂) := hε₁₂.moduleInjective
  obtain ⟨D, K, hDK, hS'D, hS'D_ess⟩ :=
    (Module.isExtending_iff.mp (inferInstance : Module.IsExtending R (E₁ × E₂))) S'
  have hW'D_ess : TauCeti.IsEssential (W'.comap D.subtype) :=
    TauCeti.isEssential_comap_subtype_trans
      (isEssential_comap_map_equiv eE hWS₀ hW_ess_S₀) hS'D_ess
  have : Module.Finite R S' := Module.Finite.equiv (S₀.equivMapOfInjective _ eE.injective)
  have hS'_dim : Module.HasFiniteGoldieDim R S' :=
    (S₀.equivMapOfInjective eE.toLinearMap eE.injective).hasFiniteGoldieDim_iff.mpr hS₀_dim
  let ιS' : S' →ₗ[R] D := S'.subtype.codRestrict D fun x ↦ hS'D x.2
  have hιS'_inj : Function.Injective ιS' := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : D → E₁ × E₂) h)
  have hInjD : Module.Injective R D := Module.Injective.of_isCompl hDK
  have hD_fin : IsFiniteDirectSumOfIndecomposables R D :=
    isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective.mpr
      ((hasFiniteGoldieDim_iff_of_isEssentialEmbedding
        (.mk hιS'_inj (range_codRestrict hS'D ▸ hS'D_ess))).mp hS'_dim)
  let ιW : W' →ₗ[R] D :=
    W'.subtype.codRestrict D fun w ↦ ((Submodule.map_mono hWS₀).trans hS'D) w.2
  have hιW_inj : Function.Injective ιW := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : D → E₁ × E₂) h)
  obtain ⟨ψ₀, hψ₀⟩ :=
    hInjE₁_sub.out ιW hιW_inj (W'.subtype.codRestrict E₁_sub fun w ↦ hW'E₁ w.2)
  let ψ : D →ₗ[R] E₁ × E₂ := E₁_sub.subtype ∘ₗ ψ₀
  have hψ_ess : TauCeti.IsEssential (LinearMap.range ιW) :=
    (range_codRestrict ((Submodule.map_mono hWS₀).trans hS'D)).symm ▸ hW'D_ess
  have hψ_inj : Function.Injective ψ := hψ_ess.injective_of_injective_comp
    ((show W'.subtype = ψ ∘ₗ ιW from LinearMap.ext fun w ↦
      (congrArg Subtype.val (hψ₀ w)).symm) ▸ W'.injective_subtype)
  let D' : Submodule R (E₁ × E₂) := LinearMap.range ψ; let eD := LinearEquiv.ofInjective ψ hψ_inj
  obtain ⟨r, hr0⟩ := hInjD.out ψ hψ_inj LinearMap.id
  have hCompl' : IsCompl D' (LinearMap.ker (eD.toLinearMap ∘ₗ r)) :=
    LinearMap.isCompl_of_proj fun ⟨_, ⟨d, rfl⟩⟩ ↦ Subtype.ext (congrArg ψ (hr0 d))
  obtain ⟨α, hα⟩ := exists_aut_of_isCompl_finiteDirectSumOfIndecomposables hDK hCompl' eD hD_fin
  let S₁ : Submodule R E₁ := LinearMap.range (LinearMap.fst R E₁ E₂ ∘ₗ ψ ∘ₗ ιS')
  have : Module.Finite R S₁ := Module.Finite.range _
  obtain ⟨X₁, hS₁X₁, ⟨eX₁⟩⟩ :=
    (isWeaklyRelInjective_iff_of_isInjectiveEnvelope hε₁).mp hP₁_weak.rel S₁.subtype
  let X'' := X₁.prod (LinearMap.range ε₂); let X' := X''.map α.toLinearMap
  refine ⟨X'.map eE.symm.toLinearMap, fun s hsS₀ ↦ ?_, ⟨((α.submoduleMap X'' ≪≫ₗ
    eE.symm.submoduleMap X').symm.trans ((Submodule.prodEquiv X₁ (LinearMap.range ε₂)).trans
      (eX₁.prodCongr (LinearEquiv.ofInjective ε₂ hε₂.injective).symm))).trans eP.symm⟩⟩
  let d : D := ⟨eE s, hS'D ⟨s, hsS₀, rfl⟩⟩
  have hψd : ψ d ∈ X'' := ⟨hS₁X₁ ⟨⟨(ψ d).1, ⟨⟨eE s, ⟨s, hsS₀, rfl⟩⟩, rfl⟩⟩, rfl⟩, by
    change (ψ₀ d).1.2 ∈ LinearMap.range ε₂
    rw [(Submodule.mem_bot R).mp (ψ₀ d).2.2]; exact ⟨0, map_zero ε₂⟩⟩
  rw [show s = eE.symm (α (ψ d)) from by rw [show α (ψ d) = d from hα d, eE.symm_apply_apply]]
  exact ⟨α (ψ d), ⟨ψ d, hψd, rfl⟩, rfl⟩

private lemma exists_finset_equiv_of_hasFiniteGoldieDim_dfinsupp {R : Type u} {ι : Type w}
    {M : ι → Type v} [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hP_dim : Module.HasFiniteGoldieDim R (Π₀ i : ι, M i)) :
    ∃ F : Finset ι,
      (∀ i, Module.HasFiniteGoldieDim R (M i)) ∧
      Nonempty ((Π₀ i : ι, M i) ≃ₗ[R] ∀ k : Fin F.card, M (F.equivFin.symm k).1) := by
  classical
  let P := Π₀ i : ι, M i
  have hM_dim : ∀ i : ι, Module.HasFiniteGoldieDim R (M i) := fun i ↦
    hP_dim.of_injective (f := DFinsupp.lsingle i) (DFinsupp.single_injective (i := i))
  let Supp : Set ι := {i : ι | Nontrivial (M i)}
  have hSupp_fin : Supp.Finite := by
    by_contra hInf
    have : Infinite Supp := Set.infinite_coe_iff.mpr hInf
    let g : ℕ → ι := fun n ↦ (Infinite.natEmbedding Supp n).1
    have hg_inj : Function.Injective g :=
      Subtype.val_injective.comp (Infinite.natEmbedding Supp).injective
    let U : ℕ → Submodule R P := fun n ↦ LinearMap.range (DFinsupp.lsingle (R := R) (M := M) (g n))
    have hU_ne : ∀ n, U n ≠ ⊥ := fun n h0 ↦ by
      have : Nontrivial (M (g n)) := (Infinite.natEmbedding Supp n).2
      obtain ⟨x, hx0⟩ := exists_ne (0 : M (g n))
      have hmem : DFinsupp.single (g n) x ∈ U n := ⟨x, rfl⟩
      rw [h0, Submodule.mem_bot] at hmem
      have h0' := congrArg (fun p : P ↦ p (g n)) hmem
      rw [DFinsupp.single_eq_same, DFinsupp.zero_apply] at h0'; exact hx0 h0'
    have hU_ind : iSupIndep U := by
      rw [iSupIndep_def]; intro n; rw [Submodule.disjoint_def]; intro x ⟨y, hy⟩ hx2
      have hle : (⨆ k ≠ n, U k) ≤ LinearMap.ker (DFinsupp.lapply (R := R) (M := M) (g n)) := by
        refine iSup₂_le fun k hk ↦ ?_; rintro _ ⟨z, rfl⟩
        rw [LinearMap.mem_ker, DFinsupp.lapply_apply, DFinsupp.lsingle_apply,
          DFinsupp.single_eq_of_ne (hg_inj.ne hk.symm)]
      have h0 := hle hx2
      rw [LinearMap.mem_ker, DFinsupp.lapply_apply, ← hy, DFinsupp.lsingle_apply,
        DFinsupp.single_eq_same] at h0
      rw [← hy, h0, map_zero]
    exact (Module.hasFiniteGoldieDim_iff.mp hP_dim) ⟨U, hU_ne, hU_ind⟩
  let F : Finset ι := hSupp_fin.toFinset
  have hsub : ∀ i ∉ F, Subsingleton (M i) := fun i hi ↦
    not_nontrivial_iff_subsingleton.mp fun hnt ↦ hi (hSupp_fin.mem_toFinset.mpr hnt)
  let e₁ : P ≃ₗ[R] (∀ i : F, M i.1) :=
    { toFun := fun p i ↦ p i.1, invFun := DFinsupp.mk F
      left_inv := fun p ↦ DFinsupp.ext fun i ↦ if hi : i ∈ F then DFinsupp.mk_of_mem hi
        else @Subsingleton.elim _ (hsub i hi) _ _
      right_inv := fun v ↦ by ext i; exact DFinsupp.mk_of_mem i.2
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact ⟨F, hM_dim, ⟨e₁.trans (LinearEquiv.piCongrLeft' R (fun i : F ↦ M i.1) F.equivFin)⟩⟩

private lemma exists_finset_equiv_of_ess_quot {R : Type u} {ι : Type w} {M : ι → Type v}
    {N : Type*} {E : Type*} [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [AddCommGroup E] [Module R E]
    {ε : (Π₀ i : ι, M i) →ₗ[R] E} (hε : TauCeti.IsInjectiveEnvelope ε) (hR : IsLeftQfd R)
    (K : Submodule R N) {f : (N ⧸ K) →ₗ[R] E} (hf : IsEssentialEmbedding f) :
    ∃ F : Finset ι, (∀ i, Module.HasFiniteGoldieDim R (M i)) ∧
      Nonempty ((Π₀ i : ι, M i) ≃ₗ[R] ∀ k : Fin F.card, M (F.equivFin.symm k).1) :=
  have : Module.Finite R (N ⧸ K) := Module.Finite.quotient R K
  exists_finset_equiv_of_hasFiniteGoldieDim_dfinsupp
    ((hasFiniteGoldieDim_iff_of_isEssentialEmbedding (.mk hε.injective hε.isEssential_range)).mpr
      ((hasFiniteGoldieDim_iff_of_isEssentialEmbedding hf).mp
        (hasFiniteGoldieDim_of_isLeftQfd_of_finite hR)))

/-- **Direct sums of essentially tight modules over a left q.f.d. ring are essentially tight**
(arbitrary index and module universes). -/
theorem isEssentiallyTight_dfinsupp_of_isLeftQfd {R : Type u} {ι : Type w} {M : ι → Type v}
    [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hR : IsLeftQfd R) (hM : ∀ i : ι, IsEssentiallyTight R (M i)) :
    IsEssentiallyTight R (Π₀ i : ι, M i) := by
  let P := Π₀ i : ι, M i
  rw [isEssentiallyTight_def]; intro N _ _ _; rw [isRelEssentiallyTight_def]
  intro E _ _ ε hε K ⟨f, hf⟩
  obtain ⟨F, hM_dim, ⟨eF⟩⟩ := exists_finset_equiv_of_ess_quot hε hR K hf
  have hW_fin : ∀ k : Fin F.card, IsWeaklyInjective R (M (F.equivFin.symm k).1) := fun k ↦
    ((tight_tfae_of_hasFiniteGoldieDim (hM_dim (F.equivFin.symm k).1)).out 3 2).mp (hM _)
  have hP_weak : IsWeaklyInjective R P :=
    isWeaklyInjective_of_linearEquiv eF.symm (isWeaklyInjective_pi_fin F.card _ hW_fin)
  exact (isRelEssentiallyTight_iff_of_isInjectiveEnvelope hε).mp
    (hP_weak.isEssentiallyTight.rel (N := N)) K ⟨f, hf⟩

/-- **Direct sums of quasi tight modules over a left q.f.d. ring are quasi tight** (arbitrary
index and module universes). -/
theorem isQuasiTight_dfinsupp_of_isLeftQfd {R : Type u} {ι : Type w} {M : ι → Type v}
    [Ring R] [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
    (hR : IsLeftQfd R) (hM : ∀ i : ι, IsQuasiTight R (M i)) :
    IsQuasiTight R (Π₀ i : ι, M i) := by
  let P := Π₀ i : ι, M i
  rw [isQuasiTight_def]; intro N _ _ _; rw [isRelQuasiTight_def]
  intro E _ _ ε hε K ⟨f, hf⟩
  obtain ⟨F, _, ⟨eF⟩⟩ := exists_finset_equiv_of_ess_quot hε hR K hf
  have hP_qt : IsQuasiTight R P :=
    isQuasiTight_of_linearEquiv eF.symm (thm_4_9_2_pi_fin F.card _ fun k ↦ hM _)
  exact (isRelQuasiTight_iff_of_isInjectiveEnvelope hε).mp (hP_qt.rel (N := N)) K ⟨f, hf⟩

/-! ### 3. Reverse Characterization of `IsLeftQfd` from Indecomposable Injectives -/

private lemma isUniform_of_isSimpleModule {R : Type u} {S : Type v} [Ring R]
    [AddCommGroup S] [Module R S] [IsSimpleModule R S] : Module.IsUniform R S := by
  rw [Module.isUniform_iff_inf_ne_bot]
  refine ⟨IsSimpleModule.nontrivial R S, fun A B hA hB ↦ ?_⟩
  rcases eq_bot_or_eq_top A with rfl | rfl; · exact absurd rfl hA
  rcases eq_bot_or_eq_top B with rfl | rfl; · exact absurd rfl hB
  simp [top_ne_bot]

private lemma quot_quot_equiv_ideal {R : Type u} [Ring R] (I : Ideal R) (K : Submodule R (R ⧸ I)) :
    Nonempty (((R ⧸ I) ⧸ K) ≃ₗ[R] (R ⧸ K.comap I.mkQ)) :=
  ⟨(Submodule.quotEquivOfEq K _
      (Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective I) K).symm).trans
    (Submodule.quotientQuotientEquivQuotient I (K.comap I.mkQ) fun x hx ↦ by
      change I.mkQ x ∈ K
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I).mpr hx]; exact K.zero_mem)⟩

/-- **Reverse q.f.d. characterization**: if every direct sum of indecomposable injective left
`R`-modules (indexed in `Type u`) is quasi `R`-tight, then `R` is left q.f.d. -/
theorem isLeftQfd_of_forall_indec_injective_dfinsupp_relQuasiTight {R : Type u} [Ring R]
    (h : ∀ (ι : Type u) (E : ι → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module R (E i)]
      [∀ i, Module.Injective R (E i)],
      (∀ i, TauCeti.IsIndecomposableModule R (E i)) →
        IsRelQuasiTight R (Π₀ i, E i) R) :
    IsLeftQfd R := by
  classical
  rw [isLeftQfd_iff]; intro I
  let C := R ⧸ I; let S : Submodule R C := TauCeti.socle R C
  obtain ⟨K, hK_max⟩ := Submodule.exists_maximal_disjoint S
  let φ₀ : S →ₗ[R] (C ⧸ K) := K.mkQ ∘ₗ S.subtype
  have hφ₀_inj : Function.Injective φ₀ := by
    rw [injective_iff_map_eq_zero]; rintro ⟨x, hxS⟩ hx0
    have hxbot : x ∈ S ⊓ K := ⟨hxS, (Submodule.Quotient.mk_eq_zero K).mp hx0⟩
    rw [hK_max.prop.eq_bot, Submodule.mem_bot] at hxbot; exact Subtype.ext hxbot
  have hφ₀ : IsEssentialEmbedding φ₀ :=
    .mk hφ₀_inj (TauCeti.isEssential_range_mkQ_comp_subtype hK_max)
  have hS_sem : IsSemisimpleModule R S := TauCeti.isSemisimpleModule_socle
  obtain ⟨s, eS, -, hs_simple⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp (R := R) (M := S)
  let hex := fun m : s ↦ exists_isInjectiveEnvelope_max R (↥m.1)
  let E : s → Type u := fun m ↦ (hex m).choose
  let hAdd : ∀ m : s, AddCommGroup (E m) := fun m ↦ (hex m).choose_spec.choose
  let hMod : ∀ m : s, Module R (E m) := fun m ↦ (hex m).choose_spec.choose_spec.choose
  let ε : ∀ m : s, m.1 →ₗ[R] E m := fun m ↦ (hex m).choose_spec.choose_spec.choose_spec.choose
  have hε : ∀ m : s, TauCeti.IsInjectiveEnvelope (ε m) := fun m ↦
    (hex m).choose_spec.choose_spec.choose_spec.choose_spec
  have : ∀ m : s, Module.Injective R (E m) := fun m ↦ (hε m).moduleInjective
  have hE_indec : ∀ m : s, TauCeti.IsIndecomposableModule R (E m) := fun m ↦
    let : IsSimpleModule R m.1 := hs_simple m
    isIndecomposableModule_of_isUniform ((isUniform_iff_of_isEssentialEmbedding
      (.mk (hε m).injective (hε m).isEssential_range)).mp isUniform_of_isSimpleModule)
  let M := Π₀ m : s, E m
  let fmap : (Π₀ m : s, m.1) →ₗ[R] M := DFinsupp.mapRange.linearMap fun m ↦ ε m
  let j : S →ₗ[R] M := fmap ∘ₗ eS.toLinearMap
  have hfmap_inj : Function.Injective fmap := fun a b hab ↦ DFinsupp.ext fun m ↦ by
    have h' : (DFinsupp.mapRange (fun m ↦ (ε m : m.1 → E m)) (fun m ↦ map_zero (ε m)) a) m =
      (DFinsupp.mapRange (fun m ↦ (ε m : m.1 → E m)) (fun m ↦ map_zero (ε m)) b) m :=
        DFunLike.congr_fun hab m
    rw [DFinsupp.mapRange_apply, DFinsupp.mapRange_apply] at h'; exact (hε m).injective h'
  have hj_inj : Function.Injective j := hfmap_inj.comp eS.injective
  have hrange_j : ∀ x : M, x ∈ LinearMap.range j ↔ ∀ m, x m ∈ LinearMap.range (ε m) := fun x ↦ by
    have hrg : LinearMap.range j = LinearMap.range fmap := by
      rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
    rw [hrg, DFinsupp.range_mapRangeLinearMap]; simp [DFinsupp.coeFnLinearMap]
  have hj_ess_ind : ∀ (n : ℕ) (x : M), x ≠ 0 →
      (x.support.filter fun m ↦ x m ∉ LinearMap.range (ε m)).card ≤ n →
        ∃ r : R, r • x ∈ LinearMap.range j ∧ r • x ≠ 0 := by
    intro n; induction n with
    | zero =>
      intro x hx0 hcard
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
      refine ⟨1, ?_, by simpa using hx0⟩
      rw [one_smul, hrange_j]; intro m; by_cases hm : m ∈ x.support
      · by_contra hnot; exact hcard hm hnot
      · rw [DFinsupp.notMem_support_iff.mp hm]; exact zero_mem _
    | succ n ih =>
      intro x hx0 hcard
      rcases (x.support.filter fun m ↦ x m ∉ LinearMap.range (ε m)).eq_empty_or_nonempty
        with hempty | ⟨m₀, hm₀⟩
      · exact ih x hx0 (by rw [hempty, Finset.card_empty]; exact Nat.zero_le _)
      · have hx_ne : x m₀ ≠ 0 := DFinsupp.mem_support_iff.mp (Finset.mem_filter.mp hm₀).1
        obtain ⟨r₁, _, hr₁_ne⟩ :=
          (TauCeti.isEssential_iff_forall_exists_smul.mp (hε m₀).isEssential_range) (x m₀) hx_ne
        have hr₁x_ne : r₁ • x ≠ 0 := fun h0 ↦ hr₁_ne (by
          have h' := DFunLike.congr_fun h0 m₀
          rwa [DFinsupp.smul_apply, DFinsupp.zero_apply] at h')
        have hsub : ((r₁ • x).support.filter fun m ↦ (r₁ • x) m ∉ LinearMap.range (ε m)) ⊆
            (x.support.filter fun m ↦ x m ∉ LinearMap.range (ε m)).erase m₀ := by
          intro m hm; obtain ⟨hm_supp, hm_out⟩ := Finset.mem_filter.mp hm
          have hrxm_ne : r₁ • x m ≠ 0 := by
            have h' := DFinsupp.mem_support_iff.mp hm_supp; rwa [DFinsupp.smul_apply] at h'
          have hxm_ne : x m ≠ 0 := fun h0 ↦ hrxm_ne (by rw [h0, smul_zero])
          have hxm_out : x m ∉ LinearMap.range (ε m) := fun hmem ↦ hm_out
            (by rw [DFinsupp.smul_apply]; exact (LinearMap.range (ε m)).smul_mem r₁ hmem)
          exact Finset.mem_erase.mpr
            ⟨fun heq ↦ by subst heq; apply hm_out; rwa [DFinsupp.smul_apply],
             Finset.mem_filter.mpr ⟨DFinsupp.mem_support_iff.mpr hxm_ne, hxm_out⟩⟩
        have hcard' :
            ((r₁ • x).support.filter fun m ↦ (r₁ • x) m ∉ LinearMap.range (ε m)).card ≤ n := by
          have := Finset.card_le_card hsub; have := Finset.card_erase_add_one hm₀; omega
        obtain ⟨r₂, hr₂_range, hr₂_ne⟩ := ih (r₁ • x) hr₁x_ne hcard'
        exact ⟨r₂ * r₁, by rwa [mul_smul], by rwa [mul_smul]⟩
  have hj : IsEssentialEmbedding j := IsEssentialEmbedding.mk hj_inj
    (TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx0 ↦ hj_ess_ind _ x hx0 le_rfl)
  obtain ⟨EM, _, _, εM, hεM⟩ := exists_isInjectiveEnvelope_max R M
  have hεMj : IsEssentialEmbedding (εM ∘ₗ j) :=
    (IsEssentialEmbedding.mk hεM.injective hεM.isEssential_range).comp hj
  obtain ⟨ψ, hψ_comp0⟩ := hεM.moduleInjective.out φ₀ hφ₀.injective (εM ∘ₗ j)
  have hψ_comp : ψ ∘ₗ φ₀ = εM ∘ₗ j := LinearMap.ext hψ_comp0
  have hψ_inj : Function.Injective ψ :=
    hφ₀.isEssential_range.injective_of_injective_comp (hψ_comp.symm ▸ hεMj.injective)
  have hψ_ess : TauCeti.IsEssential (LinearMap.range ψ) :=
    hεMj.isEssential_range.mono (hψ_comp ▸ LinearMap.range_comp_le_range φ₀ ψ)
  obtain ⟨eQ⟩ := quot_quot_equiv_ideal I K
  obtain ⟨g₀, hg₀_inj⟩ := (isRelQuasiTight_iff_of_isInjectiveEnvelope hεM).mp (h s E hE_indec)
    (K.comap I.mkQ) ⟨ψ ∘ₗ eQ.symm.toLinearMap,
      (IsEssentialEmbedding.mk hψ_inj hψ_ess).comp (isEssentialEmbedding_of_linearEquiv eQ.symm)⟩
  let g : (C ⧸ K) →ₗ[R] M := g₀ ∘ₗ eQ.toLinearMap
  have hg_inj : Function.Injective g := hg₀_inj.comp eQ.injective
  let c₀ : C ⧸ K := K.mkQ (I.mkQ 1); let F : Finset s := (g c₀).support
  have hg_supp : ∀ q : C ⧸ K, ∀ m ∉ F, (g q) m = 0 := fun q m hmF ↦ by
    obtain ⟨c, rfl⟩ := K.mkQ_surjective q; obtain ⟨r, rfl⟩ := I.mkQ_surjective c
    have hq_eq : K.mkQ (I.mkQ r) = r • c₀ := by
      have hr1 : r = r • (1 : R) := ((smul_eq_mul r 1).trans (mul_one r)).symm
      conv_lhs => rw [hr1, map_smul, map_smul]
    rw [hq_eq, map_smul, DFinsupp.smul_apply, DFinsupp.notMem_support_iff.mp hmF, smul_zero]
  let πF : M →ₗ[R] (∀ m : F, E m.1) := LinearMap.pi fun m : F ↦ DFinsupp.lapply m.1
  let θ : S →ₗ[R] (∀ m : F, E m.1) := πF ∘ₗ g ∘ₗ φ₀
  have hθ_inj : Function.Injective θ := fun x y hxy ↦ by
    apply hφ₀.injective; apply hg_inj; ext m
    by_cases hm : m ∈ F
    · exact congrFun hxy ⟨m, hm⟩
    · rw [hg_supp (φ₀ x) m hm, hg_supp (φ₀ y) m hm]
  have hSoc_eq : ∀ m : s, TauCeti.socle R (E m) = LinearMap.range (ε m) := fun m ↦ by
    have : IsSimpleModule R m.1 := hs_simple m; let T := LinearMap.range (ε m)
    have hT_simple : IsSimpleModule R T :=
      IsSimpleModule.congr (LinearEquiv.ofInjective (ε m) (hε m).injective).symm
    refine le_antisymm (TauCeti.socle_le fun A hA ↦ ?_) (TauCeti.le_socle hT_simple)
    have hA_ne : A ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hA.nontrivial
    have hinf_ne : T ⊓ A ≠ ⊥ :=
      fun hbot ↦ hA_ne ((TauCeti.isEssential_iff.mp (hε m).isEssential_range) A hbot)
    rcases lt_or_eq_of_le (inf_le_right : T ⊓ A ≤ A) with hlt | heq
    · exact (hinf_ne ((isSimpleModule_iff_isAtom.mp hA).2 (T ⊓ A) hlt)).elim
    · exact heq ▸ inf_le_left
  have hSoc_noeth : ∀ m : F, IsNoetherian R ↥(TauCeti.socle R (E m.1)) := fun m ↦ by
    have : IsSimpleModule R m.1.1 := hs_simple m.1
    have : IsSimpleModule R ↥(TauCeti.socle R (E m.1)) := IsSimpleModule.congr
      ((LinearEquiv.ofEq _ _ (hSoc_eq m.1)).trans
        (LinearEquiv.ofInjective (ε m.1) (hε m.1).injective).symm)
    infer_instance
  have hθ_mem : ∀ (m : F) (x : S), θ x m ∈ TauCeti.socle R (E m.1) := fun m x ↦
    TauCeti.map_socle_le ((LinearMap.proj m).comp θ)
      ⟨x, ((TauCeti.socle_eq_top_iff (R := R) (M := S)).mpr hS_sem).symm ▸ trivial, rfl⟩
  let θ_soc : S →ₗ[R] (∀ m : F, ↥(TauCeti.socle R (E m.1))) :=
    { toFun := fun x m ↦ ⟨θ x m, hθ_mem m x⟩
      map_add' := fun _ _ ↦ by ext m; simp
      map_smul' := fun _ _ ↦ by ext m; simp }
  have hθ_soc_ker : LinearMap.ker θ_soc = ⊥ := LinearMap.ker_eq_bot.mpr fun x y hxy ↦
    hθ_inj (funext fun m ↦ congrArg Subtype.val (congrFun hxy m))
  have : IsNoetherian R S := isNoetherian_of_ker_bot θ_soc hθ_soc_ker
  change S.FG; rw [← Submodule.map_subtype_top S]
  exact (IsNoetherian.noetherian (⊤ : Submodule R S)).map S.subtype

/-! ### 4. Headline TFAE Characterizations of q.f.d. Rings (Theorems 2.5, 4.13, 4.24) -/

/-- **Theorem 2.5 (left q.f.d. version)** (`paper.tex` lines 103–117): 10-way equivalence
characterizing left q.f.d. rings via direct sums of injective, weakly injective, tight, and
essentially tight left `R`-modules. -/
theorem thm_2_5_left_tfae (R : Type u) [Ring R] :
    List.TFAE [
      IsLeftQfd R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)], IsWeaklyInjective R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)], IsTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsTight R (M i)) → IsTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsWeaklyInjective R (M i)) → IsTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsWeaklyInjective R (M i)) → IsRelTight R (Π₀ i, M i) R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)],
        (∀ i, TauCeti.IsIndecomposableModule R (M i)) → IsRelTight R (Π₀ i, M i) R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsEssentiallyTight R (M i)) → IsEssentiallyTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)], IsEssentiallyTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)],
        (∀ i, TauCeti.IsIndecomposableModule R (M i)) → IsEssentiallyTight R (Π₀ i, M i)
    ] := by
  tfae_have 1 → 2 := fun hR ι M _ _ _ ↦
    isWeaklyInjective_dfinsupp_of_isLeftQfd hR fun _ ↦ isWeaklyInjective_of_injective
  tfae_have 2 → 3 := fun h ι M _ _ _ ↦ (h ι M).isTight
  tfae_have 1 → 4 := fun hR ι M _ _ hM ↦
    (isWeaklyInjective_dfinsupp_of_isLeftQfd hR
      fun i ↦ thm_2_4_isWeaklyInjective_of_isTight_of_isLeftQfd hR (hM i)).isTight
  tfae_have 4 → 5 := fun h ι M _ _ hM ↦ h ι M fun i ↦ (hM i).isTight
  tfae_have 5 → 6 := fun h ι M _ _ hM ↦ (h ι M hM).rel
  tfae_have 6 → 7 := fun h ι M _ _ _ _ ↦ h ι M fun _ ↦ isWeaklyInjective_of_injective
  tfae_have 3 → 7 := fun h ι M _ _ _ _ ↦ (h ι M).rel
  tfae_have 7 → 1 := fun h ↦ isLeftQfd_of_forall_indec_injective_dfinsupp_relQuasiTight
    fun ι E _ _ _ hE ↦ (h ι E hE).isRelQuasiTight
  tfae_have 1 → 8 := fun hR ι M _ _ hM ↦ isEssentiallyTight_dfinsupp_of_isLeftQfd hR hM
  tfae_have 8 → 9 := fun h ι M _ _ _ ↦
    h ι M fun _ ↦ (isWeaklyInjective_of_injective : IsWeaklyInjective R _).isEssentiallyTight
  tfae_have 9 → 10 := fun h ι M _ _ _ _ ↦ h ι M
  tfae_have 10 → 1 := fun h ↦ isLeftQfd_of_forall_indec_injective_dfinsupp_relQuasiTight
    fun ι E _ _ _ hE ↦ (h ι E hE).isQuasiTight.rel
  tfae_finish

/-- **Theorem 2.5 (right q.f.d. version)** (`paper.tex` lines 103–117). -/
theorem thm_2_5_right_tfae (R : Type u) [Ring R] :
    List.TFAE [
      IsRightQfd R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)], IsWeaklyInjective Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)], IsTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsTight Rᵐᵒᵖ (M i)) → IsTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsWeaklyInjective Rᵐᵒᵖ (M i)) → IsTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsWeaklyInjective Rᵐᵒᵖ (M i)) → IsRelTight Rᵐᵒᵖ (Π₀ i, M i) Rᵐᵒᵖ,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)],
        (∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (M i)) → IsRelTight Rᵐᵒᵖ (Π₀ i, M i) Rᵐᵒᵖ,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsEssentiallyTight Rᵐᵒᵖ (M i)) → IsEssentiallyTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)], IsEssentiallyTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)],
        (∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (M i)) → IsEssentiallyTight Rᵐᵒᵖ (Π₀ i, M i)
    ] := by
  simpa [isRightQfd_iff_isLeftQfd_mulOpposite] using thm_2_5_left_tfae Rᵐᵒᵖ

/-- **Theorem 4.13 (left q.f.d. version)** (`paper.tex` lines 339–351): 4-way equivalence
characterizing left q.f.d. rings via quasi tight direct sums. -/
theorem thm_4_13_left_tfae (R : Type u) [Ring R] :
    List.TFAE [
      IsLeftQfd R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsQuasiTight R (M i)) → IsQuasiTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)], IsQuasiTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)],
        (∀ i, TauCeti.IsIndecomposableModule R (M i)) → IsQuasiTight R (Π₀ i, M i)
    ] := by
  tfae_have 1 → 2 := fun hR ι M _ _ hM ↦ isQuasiTight_dfinsupp_of_isLeftQfd hR hM
  tfae_have 2 → 3 := fun h ι M _ _ _ ↦
    h ι M fun _ ↦ (isWeaklyInjective_of_injective : IsWeaklyInjective R _).isQuasiTight
  tfae_have 3 → 4 := fun h ι M _ _ _ _ ↦ h ι M
  tfae_have 4 → 1 := fun h ↦ isLeftQfd_of_forall_indec_injective_dfinsupp_relQuasiTight
    fun ι E _ _ _ hE ↦ (h ι E hE).rel
  tfae_finish

/-- **Theorem 4.13 (right q.f.d. version)** (`paper.tex` lines 339–351). -/
theorem thm_4_13_right_tfae (R : Type u) [Ring R] :
    List.TFAE [
      IsRightQfd R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsQuasiTight Rᵐᵒᵖ (M i)) → IsQuasiTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)], IsQuasiTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)],
        (∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (M i)) → IsQuasiTight Rᵐᵒᵖ (Π₀ i, M i)
    ] := by
  simpa [isRightQfd_iff_isLeftQfd_mulOpposite] using thm_4_13_left_tfae Rᵐᵒᵖ

/-- **Theorem 4.24(1)–(14) (repaired, left q.f.d. version)** (`paper.tex` lines 427–443):
combined 14-way equivalence characterizing left q.f.d. rings. -/
theorem thm_4_24_left_tfae (R : Type u) [Ring R] :
    List.TFAE [
      IsLeftQfd R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)], IsWeaklyInjective R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)], IsTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsTight R (M i)) → IsTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsWeaklyInjective R (M i)) → IsTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsWeaklyInjective R (M i)) → IsRelTight R (Π₀ i, M i) R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)],
        (∀ i, TauCeti.IsIndecomposableModule R (M i)) → IsRelTight R (Π₀ i, M i) R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsEssentiallyTight R (M i)) → IsEssentiallyTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)], IsEssentiallyTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)],
        (∀ i, TauCeti.IsIndecomposableModule R (M i)) → IsEssentiallyTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsQuasiTight R (M i)) → IsQuasiTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsWeaklyInjective R (M i)) → IsQuasiTight R (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)],
        (∀ i, IsWeaklyInjective R (M i)) → IsRelQuasiTight R (Π₀ i, M i) R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]
        [∀ i, Module.Injective R (M i)],
        (∀ i, TauCeti.IsIndecomposableModule R (M i)) → IsRelQuasiTight R (Π₀ i, M i) R
    ] := by
  have h25 := thm_2_5_left_tfae R
  tfae_have 1 ↔ 2 := h25.out 1 2; tfae_have 1 ↔ 3 := h25.out 1 3; tfae_have 1 ↔ 4 := h25.out 1 4
  tfae_have 1 ↔ 5 := h25.out 1 5; tfae_have 1 ↔ 6 := h25.out 1 6; tfae_have 1 ↔ 7 := h25.out 1 7
  tfae_have 1 ↔ 8 := h25.out 1 8; tfae_have 1 ↔ 9 := h25.out 1 9; tfae_have 1 ↔ 10 := h25.out 1 10
  tfae_have 1 → 11 := fun hR ι M _ _ hM ↦ isQuasiTight_dfinsupp_of_isLeftQfd hR hM
  tfae_have 11 → 12 := fun h ι M _ _ hM ↦ h ι M fun i ↦ (hM i).isQuasiTight
  tfae_have 12 → 13 := fun h ι M _ _ hM ↦ (h ι M hM).rel
  tfae_have 13 → 14 := fun h ι M _ _ _ _ ↦ h ι M fun _ ↦ isWeaklyInjective_of_injective
  tfae_have 14 → 1 := isLeftQfd_of_forall_indec_injective_dfinsupp_relQuasiTight
  tfae_finish

/-- **Theorem 4.24(1)–(14) (repaired, right q.f.d. version)** (`paper.tex` lines 427–443). -/
theorem thm_4_24_right_tfae (R : Type u) [Ring R] :
    List.TFAE [
      IsRightQfd R,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)], IsWeaklyInjective Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)], IsTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsTight Rᵐᵒᵖ (M i)) → IsTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsWeaklyInjective Rᵐᵒᵖ (M i)) → IsTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsWeaklyInjective Rᵐᵒᵖ (M i)) → IsRelTight Rᵐᵒᵖ (Π₀ i, M i) Rᵐᵒᵖ,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)],
        (∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (M i)) → IsRelTight Rᵐᵒᵖ (Π₀ i, M i) Rᵐᵒᵖ,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsEssentiallyTight Rᵐᵒᵖ (M i)) → IsEssentiallyTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)], IsEssentiallyTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)],
        (∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (M i)) → IsEssentiallyTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsQuasiTight Rᵐᵒᵖ (M i)) → IsQuasiTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsWeaklyInjective Rᵐᵒᵖ (M i)) → IsQuasiTight Rᵐᵒᵖ (Π₀ i, M i),
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)],
        (∀ i, IsWeaklyInjective Rᵐᵒᵖ (M i)) → IsRelQuasiTight Rᵐᵒᵖ (Π₀ i, M i) Rᵐᵒᵖ,
      ∀ (ι : Type u) (M : ι → Type u) [∀ i, AddCommGroup (M i)] [∀ i, Module Rᵐᵒᵖ (M i)]
        [∀ i, Module.Injective Rᵐᵒᵖ (M i)],
        (∀ i, TauCeti.IsIndecomposableModule Rᵐᵒᵖ (M i)) → IsRelQuasiTight Rᵐᵒᵖ (Π₀ i, M i) Rᵐᵒᵖ
    ] := by
  simpa [isRightQfd_iff_isLeftQfd_mulOpposite] using thm_4_24_left_tfae Rᵐᵒᵖ

end Papers.arxiv_2411_12410

end
