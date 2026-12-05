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

public import PaperLib.RingTheory.OreLocalization.UniformDimension
public import Papers.arxiv_2411_12410.LocalCancellation

import PaperLib.Algebra.Module.BaerInjective

/-!
# Finite Goldie Dimension and Finite Indecomposable Injective Envelopes

Establishes the structural equivalence between finite Goldie dimension and having an injective
envelope decomposing as a finite direct sum of indecomposables, together with finite-support
summand extraction inside an arbitrary direct sum of indecomposable injectives, supporting
Sections 2--4 of Nasief Khlaif and Mohammad Saleh, *Further Notes on Tightness*
(`arXiv:2411.12410`).

## Main declarations

* `hasFiniteGoldieDim_iff_of_isEssentialEmbedding`: essential embeddings preserve and reflect
  finite Goldie dimension.
* `hasFiniteGoldieDim_of_le_of_quotient`, `hasFiniteGoldieDim_prod`: extension and product closure
  for `Module.HasFiniteGoldieDim`.
* `exists_isUniform_submodule_of_hasFiniteGoldieDim`: every nontrivial module of finite Goldie
  dimension contains a nonzero uniform submodule.
* `isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective`,
  `hasFiniteIndecomposableEnvelope_iff_hasFiniteGoldieDim`: equivalence between finite Goldie
  dimension and finite indecomposable injective decompositions.
* `IsFiniteDirectSumOfIndecomposables.isDirectSumOfIndecomposables`,
  `HasFiniteIndecomposableEnvelope.hasIndecomposableEnvelope`.
* `isEssential_fin_iSup`,
  `exists_isCompl_finiteIndec_and_fg_essential_of_isDirectSumOfIndecomposables`: finite direct
  summand and essential f.g. submodule extraction.

## Source correspondence

* `paper.tex` (`arXiv:2411.12410`):
  * Supporting machinery for Section 2 (lines 88--100) and Section 3 (lines 131--221).

## Formalization Notes

* None in this module (pure structural Goldie dimension and envelope foundations).
-/

public section

namespace Papers.arxiv_2411_12410

universe u v w

/-! ### Internal Lattice and Submodule Helpers -/

private lemma subsingleton_of_bot_eq_top {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (hbot : (⊥ : Submodule R M) = ⊤) : Subsingleton M :=
  ⟨fun x y ↦ by
    have hx : x ∈ (⊥ : Submodule R M) := hbot.symm ▸ trivial
    have hy : y ∈ (⊥ : Submodule R M) := hbot.symm ▸ trivial
    rw [Submodule.mem_bot] at hx hy
    exact hx.trans hy.symm⟩

private lemma ne_bot_of_nontrivial_submodule {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (D : Submodule R M) [Nontrivial D] : D ≠ ⊥ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D
  intro h0
  apply hxy
  have hx : (x : M) ∈ (⊥ : Submodule R M) := h0 ▸ x.2
  have hy : (y : M) ∈ (⊥ : Submodule R M) := h0 ▸ y.2
  rw [Submodule.mem_bot] at hx hy
  exact Subtype.ext (hx.trans hy.symm)

private lemma disjoint_map_of_injective {R : Type u} {M : Type v} {N : Type w} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {f : M →ₗ[R] N} (hf : Function.Injective f) {A B : Submodule R M} (hAB : Disjoint A B) :
    Disjoint (A.map f) (B.map f) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
  have hab : b = a := hf hba
  subst hab
  rw [Submodule.disjoint_def.mp hAB b ha hb, map_zero]

private lemma map_biSup {R : Type u} {M : Type v} {N : Type w} {ι : Sort*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (p : ι → Prop) (U : ι → Submodule R M) :
    (⨆ (i : ι) (_ : p i), U i).map f = ⨆ (i : ι) (_ : p i), (U i).map f := by
  rw [Submodule.map_iSup]
  exact iSup_congr fun i ↦ Submodule.map_iSup f (fun _ : p i ↦ U i)

private lemma biSup_congr {ι : Sort*} {α : Type*} [CompleteLattice α]
    {p : ι → Prop} {U V : ι → α} (h : ∀ i, p i → U i = V i) :
    (⨆ (i : ι) (_ : p i), U i) = ⨆ (i : ι) (_ : p i), V i :=
  iSup_congr fun i ↦ iSup_congr fun hi ↦ h i hi

private lemma isEssentialEmbedding_codRestrict_subtype {R : Type u} {E : Type v} [Ring R]
    [AddCommGroup E] [Module R E] {U D : Submodule R E} (hUD : U ≤ D)
    (hess : TauCeti.IsEssential (U.comap D.subtype)) :
    IsEssentialEmbedding (U.subtype.codRestrict D fun u ↦ hUD u.2) := by
  let ι : U →ₗ[R] D := U.subtype.codRestrict D fun u ↦ hUD u.2
  have hι_inj : Function.Injective ι := fun a b hab ↦
    Subtype.ext (by simpa [ι] using congrArg Subtype.val hab)
  have hι_range : LinearMap.range ι = U.comap D.subtype := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_range, Submodule.mem_comap, Submodule.coe_subtype]
    refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hxU ↦ ⟨⟨x, hxU⟩, rfl⟩⟩
    have hux : (u : E) = x := by simpa [ι] using congrArg Subtype.val hu
    exact hux ▸ u.2
  exact .mk hι_inj (hι_range ▸ hess)

/-! ### Finite Goldie Dimension Closure and Uniform Submodules -/

/-- Essential embeddings preserve and reflect `Module.HasFiniteGoldieDim`. -/
theorem hasFiniteGoldieDim_iff_of_isEssentialEmbedding {R : Type u} {M : Type v} {E : Type w}
    [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    {f : M →ₗ[R] E} (hf : IsEssentialEmbedding f) :
    Module.HasFiniteGoldieDim R M ↔ Module.HasFiniteGoldieDim R E := by
  refine ⟨fun hM ↦ ?_, fun hE ↦ hE.of_injective hf.injective⟩
  rw [Module.hasFiniteGoldieDim_iff] at hM ⊢
  rintro ⟨U, hU_ne, hU_ind⟩
  let V : ℕ → Submodule R M := fun n ↦ (U n).comap f
  have hV_ne : ∀ n, V n ≠ ⊥ := fun n h0 ↦ by
    have hinf_ne : LinearMap.range f ⊓ U n ≠ ⊥ := fun hbot ↦
      hU_ne n ((TauCeti.isEssential_iff.mp hf.isEssential_range) (U n) hbot)
    obtain ⟨y, ⟨⟨x, rfl⟩, hxU⟩, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
    have hxV : x ∈ V n := hxU
    rw [h0, Submodule.mem_bot] at hxV
    exact hy0 (by rw [hxV, map_zero])
  have hV_ind : iSupIndep V := by
    rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro x hxn hxk
    have hfx1 : f x ∈ U n := hxn
    have hfx2 : f x ∈ ⨆ k ≠ n, U k := by
      have hmem : f x ∈ (⨆ k ≠ n, V k).map f := Submodule.mem_map_of_mem hxk
      rw [map_biSup] at hmem
      exact IsConcreteLE.le_iff.mp (iSup₂_mono (fun k _ ↦ Submodule.map_comap_le f (U k))) hmem
    exact hf.injective (by
      rw [map_zero]
      exact Submodule.disjoint_def.mp (hU_ind n) (f x) hfx1 hfx2)
  exact hM ⟨V, hV_ne, hV_ind⟩

private lemma mem_biSup_ge_exists_finset_Ico {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (U : ℕ → Submodule R M) {m : ℕ} {x : M}
    (hx : x ∈ ⨆ k ≥ m, U k) : ∃ m' > m, x ∈ ⨆ k ∈ Finset.Ico m m', U k := by
  have hle : (⨆ k ≥ m, U k) ≤ ⨆ N : ℕ, ⨆ k ∈ Finset.Ico m (m + 1 + N), U k := by
    refine iSup₂_le fun k hk ↦ ?_
    refine le_iSup_of_le (k - m) ?_
    exact le_iSup₂_of_le k (Finset.mem_Ico.mpr ⟨hk, by omega⟩) le_rfl
  have hdir : Directed (· ≤ ·) (fun N : ℕ ↦ ⨆ k ∈ Finset.Ico m (m + 1 + N), U k) := by
    intro a b
    refine ⟨max a b, ?_, ?_⟩
    · exact biSup_mono fun k hk ↦ Finset.Ico_subset_Ico_right (by omega) hk
    · exact biSup_mono fun k hk ↦ Finset.Ico_subset_Ico_right (by omega) hk
  obtain ⟨N, hN⟩ := (Submodule.mem_iSup_of_directed _ hdir).mp (hle hx)
  exact ⟨m + 1 + N, by omega, hN⟩

/-- Extension closure of `Module.HasFiniteGoldieDim`: if `K ≤ M` and both `K` and `M ⧸ K` have
finite Goldie dimension, then `M` has finite Goldie dimension. -/
theorem hasFiniteGoldieDim_of_le_of_quotient {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] (K : Submodule R M)
    (hK : Module.HasFiniteGoldieDim R K) (hQ : Module.HasFiniteGoldieDim R (M ⧸ K)) :
    Module.HasFiniteGoldieDim R M := by
  rw [Module.hasFiniteGoldieDim_iff]
  rintro ⟨U, hU_ne, hU_ind⟩
  by_cases hall : ∀ m : ℕ, K ⊓ (⨆ k ≥ m, U k) ≠ ⊥
  · have hex : ∀ m : ℕ, ∃ m' > m, K ⊓ (⨆ k ∈ Finset.Ico m m', U k) ≠ ⊥ := fun m ↦ by
      obtain ⟨x, ⟨hxK, hxU⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hall m)
      obtain ⟨m', hm', hxm'⟩ := mem_biSup_ge_exists_finset_Ico U hxU
      refine ⟨m', hm', fun hbot ↦ hx0 ?_⟩
      have : x ∈ K ⊓ (⨆ k ∈ Finset.Ico m m', U k) := ⟨hxK, hxm'⟩
      rwa [hbot, Submodule.mem_bot] at this
    choose next hnext_gt hnext_ne using hex
    let seq : ℕ → ℕ := fun n ↦ next^[n] 0
    have hseq_lt : ∀ n, seq n < seq (n + 1) := fun n ↦ by
      simp only [seq, Function.iterate_succ_apply']
      exact hnext_gt (next^[n] 0)
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ hseq_lt
    let W : ℕ → Submodule R K := fun n ↦
      (K ⊓ ⨆ k ∈ Finset.Ico (seq n) (seq (n + 1)), U k).comap K.subtype
    have hW_ne : ∀ n, W n ≠ ⊥ := fun n h0 ↦ by
      have hne : K ⊓ (⨆ k ∈ Finset.Ico (seq n) (seq (n + 1)), U k) ≠ ⊥ := by
        simpa [seq, Function.iterate_succ_apply'] using hnext_ne (seq n)
      obtain ⟨x, ⟨hxK, hxI⟩, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      have hxW : (⟨x, hxK⟩ : K) ∈ W n := ⟨hxK, hxI⟩
      rw [h0, Submodule.mem_bot] at hxW
      exact hx0 (congrArg Subtype.val hxW)
    have hW_ind : iSupIndep W := by
      rw [iSupIndep_nat_iff]
      intro n
      rw [eq_bot_iff]
      intro x ⟨⟨_, hx1⟩, hx2⟩
      rw [Submodule.mem_bot]
      have hx2' : (x : M) ∈ ⨆ j < n, ⨆ k ∈ Finset.Ico (seq j) (seq (j + 1)), U k := by
        have hmem : (x : M) ∈ (⨆ j < n, W j).map K.subtype := Submodule.mem_map_of_mem hx2
        rw [map_biSup] at hmem
        refine IsConcreteLE.le_iff.mp (iSup₂_mono fun j _ ↦ ?_) hmem
        rintro _ ⟨y, ⟨_, hy⟩, rfl⟩
        exact hy
      have hsub1 : (⨆ k ∈ Finset.Ico (seq n) (seq (n + 1)), U k) ≤
          ⨆ k ∈ {t : ℕ | seq n ≤ t}, U k :=
        iSup₂_le fun k hk ↦ le_iSup₂_of_le k (Finset.mem_Ico.mp hk).1 le_rfl
      have hsub2 : (⨆ j < n, ⨆ k ∈ Finset.Ico (seq j) (seq (j + 1)), U k) ≤
          ⨆ k ∈ {t : ℕ | t < seq n}, U k := by
        refine iSup₂_le fun j hj ↦ iSup₂_le fun k hk ↦ ?_
        have hkj : k < seq (j + 1) := (Finset.mem_Ico.mp hk).2
        have hjn : seq (j + 1) ≤ seq n := hseq_mono.monotone (Nat.succ_le_of_lt hj)
        exact le_iSup₂_of_le k (lt_of_lt_of_le hkj hjn) le_rfl
      have hdisj_sets : Disjoint {t : ℕ | seq n ≤ t} {t : ℕ | t < seq n} :=
        Set.disjoint_left.mpr fun t ht1 ht2 ↦ Nat.not_lt_of_ge ht1 ht2
      have hdisjU := hU_ind.disjoint_biSup_biSup hdisj_sets
      exact Subtype.ext (Submodule.disjoint_def.mp hdisjU (x : M) (hsub1 hx1) (hsub2 hx2'))
    exact (Module.hasFiniteGoldieDim_iff.mp hK) ⟨W, hW_ne, hW_ind⟩
  · push Not at hall
    obtain ⟨m, hm⟩ := hall
    let S : Submodule R M := ⨆ j : ℕ, U (m + j)
    have hSK : K ⊓ S = ⊥ := by
      rw [eq_bot_iff, ← hm]
      exact inf_le_inf_left K (iSup_le fun j ↦ le_iSup₂_of_le (m + j) (Nat.le_add_right m j) le_rfl)
    let f : S →ₗ[R] M ⧸ K := K.mkQ ∘ₗ S.subtype
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      have hxK : (x : M) ∈ K := (Submodule.Quotient.mk_eq_zero K).mp hx
      have hx0 : (x : M) ∈ K ⊓ S := ⟨hxK, x.2⟩
      rw [hSK, Submodule.mem_bot] at hx0
      exact Subtype.ext hx0
    have hS_dim : Module.HasFiniteGoldieDim R S := hQ.of_injective hf_inj
    let V : ℕ → Submodule R S := fun j ↦ (U (m + j)).comap S.subtype
    have hV_map : ∀ j, (V j).map S.subtype = U (m + j) := fun j ↦ by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_eq_right.mpr (le_iSup (fun t : ℕ ↦ U (m + t)) j)
    have hV_ne : ∀ j, V j ≠ ⊥ := fun j h0 ↦
      hU_ne (m + j) (by rw [← hV_map j, h0, Submodule.map_bot])
    have hV_ind : iSupIndep V := by
      rw [iSupIndep_def]
      intro j
      rw [Submodule.disjoint_def]
      intro x hxj hxk
      have hx1 : (x : M) ∈ U (m + j) := hxj
      have hx2 : (x : M) ∈ ⨆ k ≠ m + j, U k := by
        have hmem : (x : M) ∈ (⨆ t ≠ j, V t).map S.subtype := Submodule.mem_map_of_mem hxk
        rw [map_biSup] at hmem
        refine IsConcreteLE.le_iff.mp (iSup₂_le fun t ht ↦ ?_) hmem
        rw [hV_map t]
        exact le_iSup₂_of_le (m + t) (fun heq ↦ ht (Nat.add_left_cancel heq)) le_rfl
      exact Subtype.ext (Submodule.disjoint_def.mp (hU_ind (m + j)) (x : M) hx1 hx2)
    exact (Module.hasFiniteGoldieDim_iff.mp hS_dim) ⟨V, hV_ne, hV_ind⟩

/-- Binary products preserve `Module.HasFiniteGoldieDim`. -/
theorem hasFiniteGoldieDim_prod {R : Type u} {A : Type v} {B : Type w} [Ring R]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    (hA : Module.HasFiniteGoldieDim R A) (hB : Module.HasFiniteGoldieDim R B) :
    Module.HasFiniteGoldieDim R (A × B) := by
  let K : Submodule R (A × B) := LinearMap.range (LinearMap.inl R A B)
  have hK_dim : Module.HasFiniteGoldieDim R K :=
    hA.of_injective
      (LinearEquiv.ofInjective (LinearMap.inl R A B) LinearMap.inl_injective).symm.injective
  have hker : LinearMap.ker (LinearMap.snd R A B) = K := by
    ext ⟨a, b⟩
    simp [K, eq_comm]
  have hsurj : Function.Surjective (LinearMap.snd R A B) := fun b ↦ ⟨(0, b), rfl⟩
  let eQ : ((A × B) ⧸ K) ≃ₗ[R] B :=
    (Submodule.quotEquivOfEq K _ hker.symm).trans
      (LinearMap.quotKerEquivOfSurjective (LinearMap.snd R A B) hsurj)
  exact hasFiniteGoldieDim_of_le_of_quotient K hK_dim (hB.of_injective eQ.injective)

private lemma iSupIndep_of_forall_disjoint_biSup_gt {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] {f : ℕ → Submodule R M}
    (h : ∀ k : ℕ, Disjoint (f k) (⨆ m > k, f m)) : iSupIndep f := by
  rw [iSupIndep_iff_supIndep]
  intro s
  suffices ∀ n : ℕ, ∀ t : Finset ℕ, t.card = n → t.SupIndep f from this s.card s rfl
  intro n
  induction n with
  | zero =>
    intro t ht
    rw [Finset.card_eq_zero.mp ht]
    exact Finset.supIndep_empty f
  | succ n ih =>
    intro t ht
    have hpos : 0 < t.card := by omega
    have hne : t.Nonempty := Finset.card_pos.mp hpos
    let k : ℕ := t.min' hne
    have hk_mem : k ∈ t := t.min'_mem hne
    let t' : Finset ℕ := t.erase k
    have ht'_card : t'.card = n := by
      have herase : t'.card + 1 = t.card := Finset.card_erase_add_one hk_mem
      omega
    have ht'_ind : t'.SupIndep f := ih t' ht'_card
    have hle : t'.sup f ≤ ⨆ m > k, f m := by
      refine Finset.sup_le fun m hm ↦ ?_
      have hne_mk : m ≠ k := (Finset.mem_erase.mp hm).1
      have hle_mk : k ≤ m := t.min'_le m (Finset.mem_erase.mp hm).2
      exact le_iSup₂_of_le m (lt_of_le_of_ne hle_mk hne_mk.symm) le_rfl
    have hins : (insert k t').SupIndep f := ht'_ind.insert ((h k).mono_right hle)
    rwa [Finset.insert_erase hk_mem] at hins

/-- Every nontrivial module of finite Goldie dimension contains a nonzero uniform submodule. -/
theorem exists_isUniform_submodule_of_hasFiniteGoldieDim {R : Type u} {M : Type v} [Ring R]
    [AddCommGroup M] [Module R M] [Nontrivial M] (hM : Module.HasFiniteGoldieDim R M) :
    ∃ U : Submodule R M, U ≠ ⊥ ∧ Module.IsUniform R U := by
  by_contra hnone
  push Not at hnone
  have hsplit : ∀ W : Submodule R M, W ≠ ⊥ →
      ∃ A B : Submodule R M, A ≤ W ∧ B ≤ W ∧ A ≠ ⊥ ∧ B ≠ ⊥ ∧ Disjoint A B := by
    intro W hW
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have : Nontrivial W := ⟨⟨⟨w, hwW⟩, 0, Subtype.coe_ne_coe.mp hw0⟩⟩
    have hnotU : ¬ Module.IsUniform R W := hnone W hW
    rw [Module.isUniform_iff_not_disjoint, not_and_or] at hnotU
    rcases hnotU with hnt | hpair
    · exact (hnt ‹_›).elim
    · push Not at hpair
      obtain ⟨A', B', hA', hB', hAB'⟩ := hpair
      refine ⟨A'.map W.subtype, B'.map W.subtype, Submodule.map_subtype_le W A',
        Submodule.map_subtype_le W B', ?_, ?_,
        disjoint_map_of_injective W.injective_subtype hAB'⟩
      · intro h0; apply hA'; rw [eq_bot_iff]; intro x hx
        have : (x : M) ∈ A'.map W.subtype := Submodule.mem_map_of_mem hx
        rw [h0, Submodule.mem_bot] at this; exact Subtype.ext this
      · intro h0; apply hB'; rw [eq_bot_iff]; intro x hx
        have : (x : M) ∈ B'.map W.subtype := Submodule.mem_map_of_mem hx
        rw [h0, Submodule.mem_bot] at this; exact Subtype.ext this
  choose fA fB hfA_le hfB_le hfA_ne hfB_ne hf_disj using hsplit
  let step : {W : Submodule R M // W ≠ ⊥} → {W : Submodule R M // W ≠ ⊥} :=
    fun W ↦ ⟨fB W.1 W.2, hfB_ne W.1 W.2⟩
  let Wstate : ℕ → {W : Submodule R M // W ≠ ⊥} := fun n ↦ step^[n] ⟨⊤, top_ne_bot⟩
  have hW_succ : ∀ n, Wstate (n + 1) = step (Wstate n) :=
    fun n ↦ Function.iterate_succ_apply' step n ⟨⊤, top_ne_bot⟩
  let W : ℕ → Submodule R M := fun n ↦ (Wstate n).1
  have hW_antitone : Antitone W := antitone_nat_of_succ_le fun n ↦ by
    change (Wstate (n + 1)).1 ≤ (Wstate n).1
    rw [hW_succ n]
    exact hfB_le (Wstate n).1 (Wstate n).2
  let D : ℕ → Submodule R M := fun n ↦ fA (Wstate n).1 (Wstate n).2
  have hD_ne : ∀ n, D n ≠ ⊥ := fun n ↦ hfA_ne (Wstate n).1 (Wstate n).2
  have hD_ind : iSupIndep D := by
    refine iSupIndep_of_forall_disjoint_biSup_gt fun k ↦ ?_
    refine (hf_disj (Wstate k).1 (Wstate k).2).mono_right (iSup₂_le fun m hm ↦ ?_)
    have hWm : W m ≤ fB (Wstate k).1 (Wstate k).2 := by
      have hle : W m ≤ W (k + 1) := hW_antitone (Nat.succ_le_of_lt hm)
      simpa [W, hW_succ k, step] using hle
    exact (hfA_le (Wstate m).1 (Wstate m).2).trans hWm
  exact (Module.hasFiniteGoldieDim_iff.mp hM) ⟨D, hD_ne, hD_ind⟩

/-! ### Finite Indecomposable Envelopes and Essential Joins -/

private lemma hasFiniteGoldieDim_fin_iSup_of_injective {R : Type u} [Ring R] :
    ∀ (n : ℕ) {E : Type v} [AddCommGroup E] [Module R E] [Module.Injective R E]
      (F : Fin n → Submodule R E),
      iSupIndep F → (⨆ i, F i) = ⊤ → (∀ i, TauCeti.IsIndecomposableModule R (F i)) →
      Module.HasFiniteGoldieDim R E
  | 0, E, _, _, _, _, _, hF_top, _ => by
    have hbot : (⊥ : Submodule R E) = ⊤ := by simpa using hF_top
    have : Subsingleton E := subsingleton_of_bot_eq_top hbot
    exact Module.hasFiniteGoldieDim_of_uniformDim_lt_top (by simp)
  | n + 1, E, _, _, _, F, hF_ind, hF_top, hF_indec => by
    let F₀ : Submodule R E := F 0
    let F' : Submodule R E := ⨆ i : Fin n, F i.succ
    have hdisj : Disjoint F₀ F' :=
      (hF_ind 0).mono_right (iSup_le fun i ↦
        le_iSup₂ (f := fun j (_ : j ≠ 0) ↦ F j) i.succ (Fin.succ_ne_zero i))
    have hcodisj : Codisjoint F₀ F' := by
      rw [codisjoint_iff]
      refine top_unique (hF_top ▸ iSup_le fun j ↦ ?_)
      refine Fin.cases le_sup_left (fun i ↦ le_sup_of_le_right ?_) j
      exact le_iSup (fun k : Fin n ↦ F k.succ) i
    have hCompl : IsCompl F₀ F' := ⟨hdisj, hcodisj⟩
    have : Module.Injective R F₀ := Module.Injective.of_isCompl hCompl
    have : Module.Injective R F' := Module.Injective.of_isCompl hCompl.symm
    have hUnif₀ : Module.IsUniform R F₀ :=
      isUniform_of_injective_of_isIndecomposableModule (hF_indec 0)
    have hDim₀ : Module.HasFiniteGoldieDim R F₀ :=
      Module.hasFiniteGoldieDim_of_uniformDim_lt_top
        (by rw [(Module.uniformDim_eq_one_iff R F₀).mpr hUnif₀]; exact ENat.one_lt_top)
    let G : Fin n → Submodule R F' := fun i ↦ (F i.succ).comap F'.subtype
    have hG_map : ∀ i : Fin n, (G i).map F'.subtype = F i.succ := fun i ↦ by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_eq_right.mpr (le_iSup (fun k : Fin n ↦ F k.succ) i)
    have hG_ind : iSupIndep G := by
      rw [iSupIndep_def]
      intro i
      rw [Submodule.disjoint_def]
      intro x hxi hxj
      have hx2 : (x : E) ∈ ⨆ (j : Fin n) (_ : j ≠ i), F j.succ := by
        have hmem : (x : E) ∈ (⨆ (j : Fin n) (_ : j ≠ i), G j).map F'.subtype :=
          Submodule.mem_map_of_mem hxj
        rwa [map_biSup, biSup_congr fun j _ ↦ hG_map j] at hmem
      have hsub : (⨆ (j : Fin n) (_ : j ≠ i), F j.succ) ≤
          ⨆ (k : Fin (n + 1)) (_ : k ≠ i.succ), F k :=
        iSup₂_le fun j hj ↦ le_iSup₂_of_le j.succ (fun h ↦ hj (Fin.succ_injective _ h)) le_rfl
      exact Subtype.ext (Submodule.disjoint_def.mp (hF_ind i.succ) (x : E) hxi (hsub hx2))
    have hG_top : (⨆ i : Fin n, G i) = ⊤ := by
      rw [eq_top_iff]
      rintro ⟨x, hx⟩ _
      have hmap : (⨆ i : Fin n, G i).map F'.subtype = F' := by
        rw [Submodule.map_iSup]; exact iSup_congr hG_map
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
      have hy_eq : y = ⟨x, hx⟩ := F'.injective_subtype (hyx : (y : E) = (⟨x, hx⟩ : F'))
      exact hy_eq ▸ hy
    have hG_indec : ∀ i : Fin n, TauCeti.IsIndecomposableModule R (G i) := fun i ↦
      (hF_indec i.succ).of_linearEquiv
        (((G i).equivMapOfInjective F'.subtype F'.injective_subtype).trans
          (LinearEquiv.ofEq _ _ (hG_map i))).symm
    have hDim' : Module.HasFiniteGoldieDim R F' :=
      hasFiniteGoldieDim_fin_iSup_of_injective n G hG_ind hG_top hG_indec
    exact (Submodule.prodEquivOfIsCompl F₀ F' hCompl).hasFiniteGoldieDim_iff.mpr
      (hasFiniteGoldieDim_prod hDim₀ hDim')

/-- An injective module `E` decomposes as a finite direct sum of indecomposable submodules if and
only if `E` has finite Goldie dimension (`Module.HasFiniteGoldieDim R E`). -/
theorem isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective {R : Type u}
    {E : Type v} [Ring R] [AddCommGroup E] [Module R E] [Module.Injective R E] :
    IsFiniteDirectSumOfIndecomposables R E ↔ Module.HasFiniteGoldieDim R E := by
  rw [isFiniteDirectSumOfIndecomposables_def]
  refine ⟨fun ⟨n, F, hF_ind, hF_top, hF_indec⟩ ↦
    hasFiniteGoldieDim_fin_iSup_of_injective n F hF_ind hF_top hF_indec, fun hE ↦ ?_⟩
  by_contra hnot
  let Good (P : Submodule R E × Submodule R E) : Prop :=
    IsCompl P.1 P.2 ∧ ∃ (m : ℕ) (G : Fin m → Submodule R E),
      iSupIndep G ∧ (⨆ i, G i) = P.1 ∧ ∀ i, TauCeti.IsIndecomposableModule R (G i)
  have hGood0 : Good (⊥, ⊤) :=
    ⟨isCompl_bot_top, 0, Fin.elim0, fun i ↦ i.elim0, by simp, fun i ↦ i.elim0⟩
  have hstep : ∀ P : Submodule R E × Submodule R E, Good P →
      ∃ (D K : Submodule R E), D ≠ ⊥ ∧ D ≤ P.2 ∧ K ≤ P.2 ∧ Disjoint D K ∧
        Good (P.1 ⊔ D, K) := by
    rintro ⟨S, C⟩ ⟨hSC, m, G, hG_ind, hG_eq, hG_indec⟩
    change IsCompl S C at hSC
    change (⨆ i, G i) = S at hG_eq
    have hC_ne : C ≠ ⊥ := fun hC0 ↦ hnot ⟨m, G, hG_ind, by
      rw [hG_eq]; have := hSC.sup_eq_top; rwa [hC0, sup_bot_eq] at this, hG_indec⟩
    obtain ⟨c, hcC, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    have : Nontrivial C := ⟨⟨⟨c, hcC⟩, 0, Subtype.coe_ne_coe.mp hc0⟩⟩
    have : Module.Injective R C := Module.Injective.of_isCompl hSC.symm
    have hC_dim : Module.HasFiniteGoldieDim R C := Submodule.hasFiniteGoldieDim hE C
    obtain ⟨U, _, hU_unif⟩ := exists_isUniform_submodule_of_hasFiniteGoldieDim hC_dim
    obtain ⟨D', K', hD'K', hUD', hU_ess⟩ :=
      (Module.isExtending_iff.mp (inferInstance : Module.IsExtending R C)) U
    have hD'_unif : Module.IsUniform R D' :=
      (isUniform_iff_of_isEssentialEmbedding
        (isEssentialEmbedding_codRestrict_subtype hUD' hU_ess)).mp hU_unif
    have hD'_indec : TauCeti.IsIndecomposableModule R D' :=
      isIndecomposableModule_of_isUniform hD'_unif
    let D : Submodule R E := D'.map C.subtype
    let K : Submodule R E := K'.map C.subtype
    have hD_indec : TauCeti.IsIndecomposableModule R D :=
      hD'_indec.of_linearEquiv (D'.equivMapOfInjective C.subtype C.injective_subtype)
    have : Nontrivial D := hD_indec.nontrivial
    have hD_ne : D ≠ ⊥ := ne_bot_of_nontrivial_submodule D
    have hDK_disj : Disjoint D K := disjoint_map_of_injective C.injective_subtype hD'K'.disjoint
    have hDK_sup : D ⊔ K = C := by
      rw [← Submodule.map_sup, hD'K'.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
    have hCompl_new : IsCompl (S ⊔ D) K := by
      refine ⟨?_, ?_⟩
      · rw [Submodule.disjoint_def]
        intro x hxSD hxK
        obtain ⟨s, hsS, d, hdD, rfl⟩ := Submodule.mem_sup.mp hxSD
        have hs_mem : s ∈ S ⊓ C := ⟨hsS, by
          rw [show s = (s + d) - d by abel]
          exact sub_mem (Submodule.map_subtype_le C K' hxK) (Submodule.map_subtype_le C D' hdD)⟩
        rw [hSC.disjoint.eq_bot, Submodule.mem_bot] at hs_mem
        rw [hs_mem, zero_add] at hxK ⊢
        exact Submodule.disjoint_def.mp hDK_disj d hdD hxK
      · rw [codisjoint_iff, sup_assoc, hDK_sup]
        exact hSC.sup_eq_top
    let G' : Fin (m + 1) → Submodule R E := Fin.cons D G
    have hG'_sup : (⨆ i, G' i) = S ⊔ D := by
      refine le_antisymm
        (iSup_le fun j ↦ Fin.cases le_sup_right (fun i ↦ le_sup_of_le_left (hG_eq ▸ le_iSup G i)) j)
        (sup_le (hG_eq ▸ iSup_le fun i ↦ le_iSup G' i.succ) (le_iSup G' 0))
    have hG'_indec : ∀ i, TauCeti.IsIndecomposableModule R (G' i) :=
      Fin.cases hD_indec hG_indec
    have hG'_ind : iSupIndep G' := by
      rw [iSupIndep_def]
      refine Fin.cases ?_ ?_
      · simp only [G', Fin.cons_zero]
        refine (hSC.symm.disjoint.mono_left (Submodule.map_subtype_le C D')).mono_right ?_
        rw [← hG_eq]
        refine iSup₂_le fun j hj ↦ ?_
        obtain ⟨j₀, rfl⟩ := Fin.eq_succ_of_ne_zero hj
        exact le_iSup G j₀
      · intro j
        simp only [G', Fin.cons_succ]
        rw [Submodule.disjoint_def]
        intro x hxj hxrest
        have hsub : (⨆ (k : Fin (m + 1)) (_ : k ≠ j.succ), G' k) ≤
            D ⊔ (⨆ (t : Fin m) (_ : t ≠ j), G t) := by
          refine iSup₂_le fun k hk ↦ ?_
          rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨t, rfl⟩
          · exact le_sup_left
          · simp only [G', Fin.cons_succ]
            exact le_sup_of_le_right
              (le_iSup₂_of_le t (fun heq ↦ hk (congrArg Fin.succ heq)) le_rfl)
        obtain ⟨d, hdD, y, hy, hdy⟩ := Submodule.mem_sup.mp (hsub hxrest)
        have hd_mem : d ∈ S ⊓ C := ⟨by
          rw [show d = (d + y) - y by abel, hdy, ← hG_eq]
          exact sub_mem (le_iSup G j hxj)
            ((iSup₂_le fun t _ ↦ le_iSup G t) hy), Submodule.map_subtype_le C D' hdD⟩
        rw [hSC.disjoint.eq_bot, Submodule.mem_bot] at hd_mem
        rw [hd_mem, zero_add] at hdy
        exact Submodule.disjoint_def.mp (hG_ind j) x hxj (hdy ▸ hy)
    exact ⟨D, K, hD_ne, Submodule.map_subtype_le C D', Submodule.map_subtype_le C K', hDK_disj,
      hCompl_new, m + 1, G', hG'_ind, hG'_sup, hG'_indec⟩
  choose fD fK hfD_ne hfD_le hfK_le hfDK_disj hf_good using hstep
  let state : (n : ℕ) → {P : Submodule R E × Submodule R E // Good P} :=
    Nat.rec ⟨(⊥, ⊤), hGood0⟩ fun _ Pn ↦
      ⟨(Pn.1.1 ⊔ fD Pn.1 Pn.2, fK Pn.1 Pn.2), hf_good Pn.1 Pn.2⟩
  let Cseq : ℕ → Submodule R E := fun n ↦ (state n).1.2
  let Dseq : ℕ → Submodule R E := fun n ↦ fD (state n).1 (state n).2
  have hC_succ : ∀ n, Cseq (n + 1) = fK (state n).1 (state n).2 := fun _ ↦ rfl
  have hC_anti : Antitone Cseq := antitone_nat_of_succ_le fun n ↦ by
    rw [hC_succ n]
    exact hfK_le (state n).1 (state n).2
  have hD_ne : ∀ n, Dseq n ≠ ⊥ := fun n ↦ hfD_ne (state n).1 (state n).2
  have hD_ind : iSupIndep Dseq := by
    refine iSupIndep_of_forall_disjoint_biSup_gt fun k ↦ ?_
    refine (hfDK_disj (state k).1 (state k).2).mono_right (iSup₂_le fun m hm ↦ ?_)
    have hCm : Cseq m ≤ fK (state k).1 (state k).2 := by
      rw [← hC_succ k]
      exact hC_anti (Nat.succ_le_of_lt hm)
    exact (hfD_le (state m).1 (state m).2).trans hCm
  exact (Module.hasFiniteGoldieDim_iff.mp hE) ⟨Dseq, hD_ne, hD_ind⟩

/-- A module `M` has an injective envelope decomposing as a finite direct sum of indecomposables
(`HasFiniteIndecomposableEnvelope R M`) if and only if `M` has finite Goldie dimension
(`Module.HasFiniteGoldieDim R M`). -/
theorem hasFiniteIndecomposableEnvelope_iff_hasFiniteGoldieDim {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] :
    HasFiniteIndecomposableEnvelope R M ↔ Module.HasFiniteGoldieDim R M := by
  rw [hasFiniteIndecomposableEnvelope_def]
  constructor
  · intro h
    obtain ⟨E, _, _, ε, hε⟩ := exists_isInjectiveEnvelope_max R M
    have : Module.Injective R E := hε.moduleInjective
    have hE_dim : Module.HasFiniteGoldieDim R E :=
      isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective.mp (h hε)
    exact (hasFiniteGoldieDim_iff_of_isEssentialEmbedding
      (.mk hε.injective hε.isEssential_range)).mpr hE_dim
  · intro hM E _ _ ε hε
    have : Module.Injective R E := hε.moduleInjective
    have hE_dim : Module.HasFiniteGoldieDim R E :=
      (hasFiniteGoldieDim_iff_of_isEssentialEmbedding
        (.mk hε.injective hε.isEssential_range)).mp hM
    exact isFiniteDirectSumOfIndecomposables_iff_hasFiniteGoldieDim_of_injective.mpr hE_dim

/-- Every finite direct sum of indecomposable submodules is a direct sum of indecomposable
submodules. -/
theorem IsFiniteDirectSumOfIndecomposables.isDirectSumOfIndecomposables {R : Type u} {E : Type v}
    [Ring R] [AddCommGroup E] [Module R E] (h : IsFiniteDirectSumOfIndecomposables R E) :
    IsDirectSumOfIndecomposables R E := by
  rw [isFiniteDirectSumOfIndecomposables_def] at h
  rw [isDirectSumOfIndecomposables_def]
  obtain ⟨n, F, hF_ind, hF_top, hF_indec⟩ := h
  refine ⟨ULift.{v} (Fin n), fun i ↦ F i.down, hF_ind.comp ULift.down_injective, ?_,
    fun i ↦ hF_indec i.down⟩
  refine top_unique (hF_top ▸ iSup_le fun j ↦ le_iSup (fun i : ULift.{v} (Fin n) ↦ F i.down) ⟨j⟩)

/-- Every module with a finite indecomposable injective envelope has an indecomposable injective
envelope. -/
theorem HasFiniteIndecomposableEnvelope.hasIndecomposableEnvelope {R : Type u} {M : Type v}
    [Ring R] [AddCommGroup M] [Module R M] (h : HasFiniteIndecomposableEnvelope R M) :
    HasIndecomposableEnvelope R M := by
  rw [hasFiniteIndecomposableEnvelope_def] at h
  rw [hasIndecomposableEnvelope_def]
  exact fun hε ↦ (h hε).isDirectSumOfIndecomposables

/-- A finite independent join of submodules `L k ≤ G k` each essential in `G k`, with
`⨆ k, G k = ⊤`, is essential in the ambient module `A`. -/
theorem isEssential_fin_iSup {R : Type u} [Ring R] :
    ∀ (m : ℕ) {A : Type v} [AddCommGroup A] [Module R A]
      (G L : Fin m → Submodule R A),
      iSupIndep G → (⨆ k, G k) = ⊤ → (∀ k, L k ≤ G k) →
      (∀ k, TauCeti.IsEssential ((L k).comap (G k).subtype)) →
      TauCeti.IsEssential (⨆ k, L k)
  | 0, A, _, _, _, _, _, hG_top, _, _ => by
    have hbot : (⊥ : Submodule R A) = ⊤ := by simpa using hG_top
    have : Subsingleton A := subsingleton_of_bot_eq_top hbot
    simpa using (TauCeti.isEssential_bot_iff (R := R) (M := A)).mpr inferInstance
  | m + 1, A, _, _, G, L, hG_ind, hG_top, hLG, hL_ess => by
    let G₀ : Submodule R A := G 0
    let G' : Submodule R A := ⨆ i : Fin m, G i.succ
    have hdisj : Disjoint G₀ G' :=
      (hG_ind 0).mono_right (iSup_le fun i ↦
        le_iSup₂ (f := fun j (_ : j ≠ 0) ↦ G j) i.succ (Fin.succ_ne_zero i))
    have hcodisj : Codisjoint G₀ G' := by
      rw [codisjoint_iff]
      refine top_unique (hG_top ▸ iSup_le fun j ↦ ?_)
      refine Fin.cases le_sup_left (fun i ↦ le_sup_of_le_right ?_) j
      exact le_iSup (fun k : Fin m ↦ G k.succ) i
    have hCompl : IsCompl G₀ G' := ⟨hdisj, hcodisj⟩
    let G₁ : Fin m → Submodule R G' := fun i ↦ (G i.succ).comap G'.subtype
    let L₁ : Fin m → Submodule R G' := fun i ↦ (L i.succ).comap G'.subtype
    have hG₁_map : ∀ i, (G₁ i).map G'.subtype = G i.succ := fun i ↦ by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_eq_right.mpr (le_iSup (fun k : Fin m ↦ G k.succ) i)
    have hL₁_map : ∀ i, (L₁ i).map G'.subtype = L i.succ := fun i ↦ by
      rw [Submodule.map_comap_eq, Submodule.range_subtype]
      exact inf_eq_right.mpr ((hLG i.succ).trans (le_iSup (fun k : Fin m ↦ G k.succ) i))
    have hG₁_ind : iSupIndep G₁ := by
      rw [iSupIndep_def]; intro i; rw [Submodule.disjoint_def]; intro x hxi hxj
      have hx2 : (x : A) ∈ ⨆ (j : Fin m) (_ : j ≠ i), G j.succ := by
        have hmem : (x : A) ∈ (⨆ (j : Fin m) (_ : j ≠ i), G₁ j).map G'.subtype :=
          Submodule.mem_map_of_mem hxj
        rwa [map_biSup, biSup_congr fun j _ ↦ hG₁_map j] at hmem
      have hsub : (⨆ (j : Fin m) (_ : j ≠ i), G j.succ) ≤
          ⨆ (k : Fin (m + 1)) (_ : k ≠ i.succ), G k :=
        iSup₂_le fun j hj ↦ le_iSup₂_of_le j.succ (fun h ↦ hj (Fin.succ_injective _ h)) le_rfl
      exact Subtype.ext (Submodule.disjoint_def.mp (hG_ind i.succ) (x : A) hxi (hsub hx2))
    have hG₁_top : (⨆ i : Fin m, G₁ i) = ⊤ := by
      rw [eq_top_iff]; rintro ⟨x, hx⟩ _
      have hmap : (⨆ i : Fin m, G₁ i).map G'.subtype = G' := by
        rw [Submodule.map_iSup]; exact iSup_congr hG₁_map
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
      have hy_eq : y = ⟨x, hx⟩ := G'.injective_subtype (hyx : (y : A) = (⟨x, hx⟩ : G'))
      exact hy_eq ▸ hy
    have hLG₁ : ∀ i, L₁ i ≤ G₁ i := fun i ↦ Submodule.comap_mono (hLG i.succ)
    have hL₁_ess : ∀ i, TauCeti.IsEssential ((L₁ i).comap (G₁ i).subtype) := fun i ↦ by
      let eG₁ : G₁ i ≃ₗ[R] G i.succ :=
        ((G₁ i).equivMapOfInjective G'.subtype G'.injective_subtype).trans
          (LinearEquiv.ofEq _ _ (hG₁_map i))
      have hmap_eq : ((L₁ i).comap (G₁ i).subtype).map eG₁.toLinearMap =
          (L i.succ).comap (G i.succ).subtype := by
        ext ⟨y, hy⟩
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        refine ⟨fun ⟨⟨⟨z, hzG'⟩, hzG₁⟩, hzL₁, hzy⟩ ↦ ?_, fun hyL ↦ ?_⟩
        · have heq : z = y := congrArg Subtype.val hzy
          exact heq ▸ hzL₁
        · have hyG' : y ∈ G' := le_iSup (fun k : Fin m ↦ G k.succ) i hy
          exact ⟨⟨⟨y, hyG'⟩, hy⟩, hyL, rfl⟩
      exact (TauCeti.isEssential_map_equiv_iff eG₁).mp (hmap_eq ▸ hL_ess i.succ)
    have hIH : TauCeti.IsEssential (⨆ i : Fin m, L₁ i) :=
      isEssential_fin_iSup m G₁ L₁ hG₁_ind hG₁_top hLG₁ hL₁_ess
    let eA : (G₀ × G') ≃ₗ[R] A := Submodule.prodEquivOfIsCompl G₀ G' hCompl
    have hprod_ess :
        TauCeti.IsEssential (((L 0).comap G₀.subtype).prod (⨆ i : Fin m, L₁ i)) :=
      isEssential_prod (hL_ess 0) hIH
    have hmap_le : (((L 0).comap G₀.subtype).prod (⨆ i : Fin m, L₁ i)).map eA.toLinearMap ≤
        ⨆ k : Fin (m + 1), L k := by
      rintro _ ⟨⟨⟨x₀, hx₀⟩, x'⟩, ⟨hx₀L, hx'L⟩, rfl⟩
      change x₀ + (x' : A) ∈ ⨆ k : Fin (m + 1), L k
      have hx'A : (x' : A) ∈ ⨆ i : Fin m, L i.succ := by
        have hmem : (x' : A) ∈ (⨆ i : Fin m, L₁ i).map G'.subtype := Submodule.mem_map_of_mem hx'L
        rwa [Submodule.map_iSup, iSup_congr hL₁_map] at hmem
      exact add_mem (le_iSup L 0 hx₀L)
        ((iSup_le fun (i : Fin m) ↦ le_iSup L i.succ) hx'A)
    exact ((TauCeti.isEssential_map_equiv_iff eA).mpr hprod_ess).mono hmap_le

/-- Inside an injective module `E` decomposing as a direct sum of indecomposables, every finitely
generated submodule `S₀ ≤ E` lies in a finitely generated submodule `Y` that is essential in a
finite-indecomposable direct summand `E₁` of `E`. -/
theorem exists_isCompl_finiteIndec_and_fg_essential_of_isDirectSumOfIndecomposables
    {R : Type u} {E : Type v} [Ring R] [AddCommGroup E] [Module R E] [Module.Injective R E]
    (hE : IsDirectSumOfIndecomposables R E) {S₀ : Submodule R E} (hS₀ : S₀.FG) :
    ∃ E₁ E₂ Y : Submodule R E,
      IsCompl E₁ E₂ ∧ IsFiniteDirectSumOfIndecomposables R E₁ ∧
        S₀ ≤ Y ∧ Y ≤ E₁ ∧ Y.FG ∧ TauCeti.IsEssential (Y.comap E₁.subtype) := by
  classical
  rw [isDirectSumOfIndecomposables_def] at hE
  obtain ⟨ι, F, hF_ind, hF_top, hF_indec⟩ := hE
  have ⟨S, hS_span⟩ := hS₀
  have hmem_lsum : ∀ x : E, ∃ d : Π₀ i, F i, DFinsupp.lsum ℕ (fun i ↦ (F i).subtype) d = x := by
    intro x
    have hx : x ∈ LinearMap.range (DFinsupp.lsum ℕ fun i ↦ (F i).subtype) := by
      rw [← Submodule.iSup_eq_range_dfinsupp_lsum F, hF_top]; trivial
    exact hx
  choose d hd using hmem_lsum
  let J : Finset ι := S.biUnion fun s ↦ (d s).support
  let E₁ : Submodule R E := ⨆ i ∈ J, F i
  let E₂ : Submodule R E := ⨆ i ∈ (J : Set ι)ᶜ, F i
  have hdisj : Disjoint E₁ E₂ := by
    change Disjoint (⨆ i ∈ (J : Set ι), F i) (⨆ i ∈ (J : Set ι)ᶜ, F i)
    exact hF_ind.disjoint_biSup_biSup disjoint_compl_right
  have hcodisj : Codisjoint E₁ E₂ := by
    rw [codisjoint_iff]
    refine top_unique (hF_top ▸ iSup_le fun i ↦ ?_)
    by_cases hi : i ∈ J
    · exact le_sup_of_le_left (le_iSup₂_of_le i hi le_rfl)
    · exact le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl)
  have hCompl : IsCompl E₁ E₂ := ⟨hdisj, hcodisj⟩
  have hS₀_le : S₀ ≤ E₁ := by
    rw [← hS_span, Submodule.span_le]
    intro s hs
    rw [← hd s]
    exact Submodule.dfinsuppSumAddHom_mem E₁ (d s) _ fun i hi ↦
      IsConcreteLE.le_iff.mp
        (le_iSup₂_of_le i (Finset.mem_biUnion.mpr ⟨s, hs, DFinsupp.mem_support_iff.mpr hi⟩)
          le_rfl)
        (d s i).2
  let eJ : Fin J.card ≃ J := J.equivFin.symm
  let G : Fin J.card → Submodule R E₁ := fun k ↦ (F (eJ k).1).comap E₁.subtype
  have hG_map : ∀ k, (G k).map E₁.subtype = F (eJ k).1 := fun k ↦ by
    rw [Submodule.map_comap_eq, Submodule.range_subtype]
    exact inf_eq_right.mpr (le_iSup₂_of_le (eJ k).1 (eJ k).2 le_rfl)
  have hG_ind : iSupIndep G := by
    rw [iSupIndep_def]; intro k; rw [Submodule.disjoint_def]; intro x hxk hxr
    have hx2 : (x : E) ∈ ⨆ (t : Fin J.card) (_ : t ≠ k), F (eJ t).1 := by
      have hmem : (x : E) ∈ (⨆ (t : Fin J.card) (_ : t ≠ k), G t).map E₁.subtype :=
        Submodule.mem_map_of_mem hxr
      rwa [map_biSup, biSup_congr fun t _ ↦ hG_map t] at hmem
    have hsub :
        (⨆ (t : Fin J.card) (_ : t ≠ k), F (eJ t).1) ≤ ⨆ (i : ι) (_ : i ≠ (eJ k).1), F i :=
      iSup₂_le fun t ht ↦
        le_iSup₂_of_le (eJ t).1 (fun h ↦ ht (eJ.injective (Subtype.ext h))) le_rfl
    exact Subtype.ext (Submodule.disjoint_def.mp (hF_ind (eJ k).1) (x : E) hxk (hsub hx2))
  have hG_top : (⨆ k, G k) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    have hmap : (⨆ k, G k).map E₁.subtype = E₁ := by
      rw [Submodule.map_iSup]
      refine le_antisymm (iSup_le fun k ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
      · rw [hG_map k]; exact le_iSup₂_of_le (eJ k).1 (eJ k).2 le_rfl
      · have hmem : F i = (G (eJ.symm ⟨i, hi⟩)).map E₁.subtype := by
          rw [hG_map]; simp
        rw [hmem]; exact le_iSup (fun k ↦ (G k).map E₁.subtype) (eJ.symm ⟨i, hi⟩)
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hmap.symm ▸ hx)
    have hy_eq : y = ⟨x, hx⟩ := E₁.injective_subtype (hyx : (y : E) = (⟨x, hx⟩ : E₁))
    exact hy_eq ▸ hy
  have hG_indec : ∀ k, TauCeti.IsIndecomposableModule R (G k) := fun k ↦
    (hF_indec (eJ k).1).of_linearEquiv
      (((G k).equivMapOfInjective E₁.subtype E₁.injective_subtype).trans
        (LinearEquiv.ofEq _ _ (hG_map k))).symm
  have hFin : IsFiniteDirectSumOfIndecomposables R E₁ := by
    rw [isFiniteDirectSumOfIndecomposables_def]
    exact ⟨J.card, G, hG_ind, hG_top, hG_indec⟩
  have : Module.Injective R E₁ := Module.Injective.of_isCompl hCompl
  have hne : ∀ k : Fin J.card, ∃ x : G k, x ≠ 0 := fun k ↦ by
    have : Nontrivial (G k) := (hG_indec k).nontrivial
    exact exists_ne 0
  choose x₀ hx₀ using hne
  let L : Fin J.card → Submodule R E₁ := fun k ↦ Submodule.span R {(x₀ k : E₁)}
  have hLG : ∀ k, L k ≤ G k := fun k ↦ by
    rw [Submodule.span_singleton_le_iff_mem]; exact (x₀ k).2
  have hL_ess : ∀ k, TauCeti.IsEssential ((L k).comap (G k).subtype) := fun k ↦ by
    have hGk_compl : IsCompl (G k) (⨆ t ≠ k, G t) := by
      refine ⟨hG_ind k, ?_⟩
      rw [codisjoint_iff]
      refine top_unique (hG_top ▸ iSup_le fun t ↦ ?_)
      by_cases htk : t = k
      · subst htk; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le t htk le_rfl)
    have : Module.Injective R (G k) := Module.Injective.of_isCompl hGk_compl
    have hUnif : Module.IsUniform R (G k) :=
      isUniform_of_injective_of_isIndecomposableModule (hG_indec k)
    refine hUnif.isEssential_of_ne_bot fun hbot ↦ hx₀ k ?_
    have hmem : x₀ k ∈ (L k).comap (G k).subtype :=
      Submodule.mem_span_singleton_self (x₀ k : E₁)
    rwa [hbot, Submodule.mem_bot] at hmem
  have hSupL_ess : TauCeti.IsEssential (⨆ k, L k) :=
    isEssential_fin_iSup J.card G L hG_ind hG_top hLG hL_ess
  let T : Finset E := Finset.univ.image fun k : Fin J.card ↦ ((x₀ k : E₁) : E)
  let Y : Submodule R E := S₀ ⊔ Submodule.span R (T : Set E)
  have hYE₁ : Y ≤ E₁ := sup_le hS₀_le (by
    rw [Submodule.span_le]
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨k, -, rfl⟩ := hx
    exact (x₀ k : E₁).2)
  have hY_fg : Y.FG := Submodule.FG.sup hS₀ (Submodule.fg_span T.finite_toSet)
  have hY_ess : TauCeti.IsEssential (Y.comap E₁.subtype) := by
    refine hSupL_ess.mono (iSup_le fun k ↦ ?_)
    rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_comap]
    refine Submodule.mem_sup_right (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
  exact ⟨E₁, E₂, Y, hCompl, hFin, le_sup_left, hYE₁, hY_fg, hY_ess⟩

end Papers.arxiv_2411_12410

end
