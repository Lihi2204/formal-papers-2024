module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01211.GrassmannianRootsRestrict
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.GroupTheory.Perm.PermCongr
import TauCeti.GroupTheory.Perm.SumCongr

/-!
# Iterative cycle composition for Grassmannian $k$-th roots

This module defines the iterative Grassmannian cycle-composition map `solToRoot` and proves
`rootToSol_solToRoot : rootToSol hk (solToRoot x) = x`, establishing surjectivity of `rootToSol`
in Theorem 1.4 (`\label{thr:Grassmanianqthpower}`, lines 535–536) of Stijn Cambie and Jun Yan,
*"Descents and inversions in powers of permutations"* (`arXiv:2408.01211v2`).
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv

/-! ### Iterative composition from a solution vector -/

/-- Auxiliary recursive construction of a Grassmannian permutation from a list of cycle indices. -/
noncomputable def composeCycleListAux (k : ℕ) :
    (L : List (GrassmannianRootIndex k)) →
      { σ : Perm (Fin (L.map fun p ↦ p.1.1).sum) //
        σ.descentCount ≤ 1 ∧ ∀ x, σ x ≠ x }
  | [] => ⟨1, by simp, fun x ↦ Fin.elim0 x⟩
  | p :: L' =>
    let ih := composeCycleListAux k L'
    let hex := exists_grassmannian_shuffle (cycleOfIndex p) ih.1
      (cycleOfIndex_descentCount p) (cycleOfIndex_apply_ne_self p) ih.2.1 ih.2.2
    let e := Classical.choose hex
    ⟨e.permCongr (Perm.sumCongr (cycleOfIndex p) ih.1), (Classical.choose_spec hex).2, by
      intro x
      have hne : Perm.sumCongr (cycleOfIndex p) ih.1 (e.symm x) ≠ e.symm x := by
        rcases e.symm x with a | b
        · simp [cycleOfIndex_apply_ne_self p a]
        · simp [ih.2.2 b]
      intro heq
      have h1 : e (Perm.sumCongr (cycleOfIndex p) ih.1 (e.symm x)) = x := heq
      exact hne (e.injective (h1.trans (e.apply_symm_apply x).symm))⟩

/-- Permutation assembled iteratively from a list of Grassmannian cycle indices. -/
noncomputable def composeCycleList (k : ℕ)
    (L : List (GrassmannianRootIndex k)) : Perm (Fin (L.map fun p ↦ p.1.1).sum) :=
  (composeCycleListAux k L).1

private lemma composeCycleList_descentCount (k : ℕ) (L : List (GrassmannianRootIndex k)) :
    (composeCycleList k L).descentCount ≤ 1 :=
  (composeCycleListAux k L).2.1

private lemma composeCycleList_apply_ne_self (k : ℕ) (L : List (GrassmannianRootIndex k))
    (x : Fin (L.map fun p ↦ p.1.1).sum) : composeCycleList k L x ≠ x :=
  (composeCycleListAux k L).2.2 x

private lemma permCongr_pow {α β : Type*} (e : α ≃ β) (σ : Perm α) (m : ℕ) :
    e.permCongr σ ^ m = e.permCongr (σ ^ m) := by
  induction m with
  | zero => ext x; simp
  | succ m ih =>
    ext x
    simp [pow_succ, ih, Equiv.permCongr_apply]

private lemma permCongr_inv {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    (e.permCongr σ)⁻¹ = e.permCongr σ⁻¹ := by
  rw [inv_eq_iff_mul_eq_one]
  ext x
  simp [Equiv.permCongr_apply]

private lemma permCongr_zpow {α β : Type*} (e : α ≃ β) (σ : Perm α) (m : ℤ) :
    e.permCongr σ ^ m = e.permCongr (σ ^ m) := by
  rcases m with n | n
  · simpa using permCongr_pow e σ n
  · simp [zpow_negSucc, permCongr_pow, permCongr_inv]

private lemma descentCount_finCongr {m n : ℕ} (h : m = n) (σ : Perm (Fin m)) :
    ((finCongr h).permCongr σ).descentCount = σ.descentCount := by
  subst h
  have hid : (finCongr rfl).permCongr σ = σ := by
    ext x
    simp
  rw [hid]

private lemma composeCycleList_pow_eq_one (k : ℕ) (L : List (GrassmannianRootIndex k)) :
    composeCycleList k L ^ k = 1 := by
  induction L with
  | nil =>
    change (1 : Perm (Fin 0)) ^ k = 1
    simp
  | cons p L' ih =>
    change Equiv.permCongr (Classical.choose _)
      (Perm.sumCongr (cycleOfIndex p) (composeCycleList k L')) ^ k = 1
    rw [permCongr_pow, Perm.sumCongr_pow, cycleOfIndex_pow_eq_one p, ih]
    ext z
    rcases z with a | b <;> simp

private lemma composeCycleList_mem_rootFinset (k : ℕ) (L : List (GrassmannianRootIndex k)) :
    composeCycleList k L ∈
      grassmannianRootFinset (L.map fun p : GrassmannianRootIndex k ↦ p.1.1).sum k := by
  rw [mem_grassmannianRootFinset_iff]
  exact ⟨composeCycleList_descentCount k L,
    fun h ↦ composeCycleList_apply_ne_self k L ⟨0, h⟩,
    fun h ↦ composeCycleList_apply_ne_self k L ⟨_, Nat.sub_lt h Nat.zero_lt_one⟩,
    composeCycleList_pow_eq_one k L⟩

private lemma rootToSolFun_permCongr_sumCongr {s k : ℕ}
    (p₀ : GrassmannianRootIndex k) {β : Perm (Fin s)}
    (hk : 0 < k)
    {e : Fin p₀.1.1 ⊕ Fin s ≃ Fin (p₀.1.1 + s)} (he : IsOrderShuffle e)
    (hβ_root : β ∈ grassmannianRootFinset s k)
    (hπ_root : e.permCongr (Perm.sumCongr (cycleOfIndex p₀) β) ∈
      grassmannianRootFinset (p₀.1.1 + s) k)
    (p : GrassmannianRootIndex k) :
    rootToSolFun hk hπ_root p = (if p = p₀ then 1 else 0) + rootToSolFun hk hβ_root p := by
  classical
  let α : Perm (Fin p₀.1.1) := cycleOfIndex p₀
  have hα_cyc : α.IsCycle := cycleOfIndex_isCycle p₀
  have hα_card : α.support.card = p₀.1.1 := cycleOfIndex_card p₀
  let π := e.permCongr (Perm.sumCongr α β)
  have hα_fp : ∀ x : Fin p₀.1.1, α x ≠ x := Perm.apply_ne_self_of_card_support hα_card
  have hβ_fp : ∀ y : Fin s, β y ≠ y := no_fixedPoints_of_mem_grassmannianRootFinset hβ_root
  let cL : Perm (Fin (p₀.1.1 + s)) := e.permCongr (Perm.sumCongr α 1)
  have hcL_supp : cL.support = Finset.univ.image (e ∘ Sum.inl) := by
    ext z
    simp only [Perm.mem_support, Finset.mem_image, Finset.mem_univ,
      true_and, Function.comp_apply]
    rcases hy : e.symm z with a | b
    · have hz : e (Sum.inl a) = z := by rw [← hy, e.apply_symm_apply]
      subst hz
      simp only [cL, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inl, ne_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inl.injEq]
      exact ⟨fun _ ↦ ⟨a, rfl⟩, fun ⟨a', ha'⟩ ↦ ha' ▸ hα_fp a'⟩
    · have hz : e (Sum.inr b) = z := by rw [← hy, e.apply_symm_apply]
      subst hz
      simp only [cL, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inr, Perm.one_apply, ne_eq, not_true_eq_false, false_iff, not_exists]
      intro a ha
      exact Sum.inl_ne_inr (e.injective ha)
  have hcL_mem : cL ∈ π.cycleFactorsFinset := by
    rw [Perm.mem_cycleFactorsFinset_iff]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · obtain ⟨a₀, ha₀⟩ := hα_cyc.nonempty_support
      refine ⟨e (Sum.inl a₀), ?_, fun z hz ↦ ?_⟩
      · rw [← Perm.mem_support, hcL_supp]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a₀)
      · rw [← Perm.mem_support, hcL_supp] at hz
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨m, hm⟩ := hα_cyc.sameCycle (Perm.mem_support.mp ha₀) (hα_fp a)
        refine ⟨m, ?_⟩
        have hpow : (cL ^ m) (e (Sum.inl a₀)) = e (Sum.inl ((α ^ m) a₀)) := by
          simp [cL, permCongr_zpow, Perm.sumCongr_zpow, Equiv.permCongr_apply]
        rw [hpow]
        simp [hm]
    · rw [hcL_supp] at hz
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
      simp [π, cL, Equiv.permCongr_apply]
  have hcard_cL : cL.support.card = p₀.1.1 := by
    rw [hcL_supp, Finset.card_image_of_injective _ he.1.injective, Finset.card_univ,
      Fintype.card_fin]
  have hcL_idx : cycleIndex hk hπ_root hcL_mem = p₀ := by
    apply cycleOfIndex_injective hcard_cL
    rw [← restrictPerm_eq_cycleOfIndex hk hπ_root hcL_mem]
    have hd_eq : (cycleIndex hk hπ_root hcL_mem).1.1 = p₀.1.1 := hcard_cL
    let ι : Fin cL.support.card ≃o cL.support := cL.support.orderIsoOfFin rfl
    let ι' : Fin p₀.1.1 ≃o cL.support := OrderIso.ofRelIsoLT
      { toEquiv := (Equiv.ofInjective (e ∘ Sum.inl) he.1.injective).trans
          (Equiv.subtypeEquivRight fun z ↦ by simp [hcL_supp])
        map_rel_iff' := he.1.lt_iff_lt }
    let eCast : Fin cL.support.card ≃o Fin p₀.1.1 :=
      OrderIso.ofRelIsoLT { toEquiv := finCongr hcard_cL, map_rel_iff' := Iff.rfl }
    have hι_eq : ∀ i : Fin p₀.1.1, (ι (finCongr hcard_cL.symm i)).1 = e (Sum.inl i) := by
      intro i
      have huniq : eCast.trans ι' = ι := Subsingleton.elim _ _
      have hpt := congrArg (fun f : Fin cL.support.card ≃o cL.support ↦
        (f (finCongr hcard_cL.symm i)).1) huniq
      exact hpt.symm
    have hS_cL : ∀ x ∈ cL.support, π x ∈ cL.support := by
      intro x hx
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp hcL_mem).2 x hx]
      exact Perm.apply_mem_support.mpr hx
    ext i
    change (finCongr hd_eq (restrictPerm π cL.support hS_cL (finCongr hd_eq.symm i))).val =
      (cycleOfIndex p₀ i).val
    apply congrArg Fin.val
    exact Sum.inl_injective (e.injective (by
      let r1 := restrictPerm π cL.support hS_cL (finCongr hcard_cL.symm i)
      let j : Fin p₀.1.1 := finCongr hcard_cL r1
      have hj_cast : finCongr hcard_cL.symm j = r1 := Fin.ext rfl
      have hcast_eq :
          finCongr hd_eq (restrictPerm π cL.support hS_cL (finCongr hd_eq.symm i)) = j :=
        Fin.ext rfl
      have h1 := orderIsoOfFin_restrictPerm π cL.support hS_cL (finCongr hcard_cL.symm i)
      have h2 := hι_eq j
      have h3 := hι_eq i
      rw [hj_cast] at h2
      rw [hcast_eq, ← h2, h1, h3]
      simp [π, α, Equiv.permCongr_apply]))
  let liftR (c : Perm (Fin s)) : Perm (Fin (p₀.1.1 + s)) := e.permCongr (Perm.sumCongr 1 c)
  have hliftR_supp : ∀ c : Perm (Fin s),
      (liftR c).support = c.support.image (e ∘ Sum.inr) := by
    intro c
    ext z
    simp only [Perm.mem_support, Finset.mem_image, Function.comp_apply]
    rcases hy : e.symm z with a | b
    · have hz : e (Sum.inl a) = z := by rw [← hy, e.apply_symm_apply]
      subst hz
      simp only [liftR, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inl, Perm.one_apply, ne_eq, not_true_eq_false, false_iff, not_exists, not_and]
      intro b _ hb
      exact Sum.inr_ne_inl (e.injective hb)
    · have hz : e (Sum.inr b) = z := by rw [← hy, e.apply_symm_apply]
      subst hz
      simp only [liftR, Equiv.permCongr_apply, Equiv.symm_apply_apply, Perm.sumCongr_apply,
        Sum.map_inr, ne_eq, EmbeddingLike.apply_eq_iff_eq, Sum.inr.injEq]
      exact ⟨fun h ↦ ⟨b, h, rfl⟩, fun ⟨b', hb', hbb'⟩ ↦ hbb' ▸ hb'⟩
  have hliftR_mem : ∀ c ∈ β.cycleFactorsFinset, liftR c ∈ π.cycleFactorsFinset := by
    intro c hc
    obtain ⟨hcyc, hact⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
    rw [Perm.mem_cycleFactorsFinset_iff]
    refine ⟨?_, fun z hz ↦ ?_⟩
    · obtain ⟨b₀, hb₀⟩ := hcyc.nonempty_support
      refine ⟨e (Sum.inr b₀), ?_, fun z hz ↦ ?_⟩
      · rw [← Perm.mem_support, hliftR_supp c]
        exact Finset.mem_image_of_mem _ hb₀
      · rw [← Perm.mem_support, hliftR_supp c] at hz
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
        obtain ⟨m, hm⟩ := hcyc.sameCycle (Perm.mem_support.mp hb₀) (Perm.mem_support.mp hb)
        refine ⟨m, ?_⟩
        have hpow : (liftR c ^ m) (e (Sum.inr b₀)) = e (Sum.inr ((c ^ m) b₀)) := by
          simp [liftR, permCongr_zpow, Perm.sumCongr_zpow, Equiv.permCongr_apply]
        rw [hpow]
        simp [hm]
    · rw [hliftR_supp c] at hz
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hz
      simp [π, liftR, hact b hb, Equiv.permCongr_apply]
  have hliftR_idx : ∀ (c : Perm (Fin s)) (hc : c ∈ β.cycleFactorsFinset),
      cycleIndex hk hπ_root (hliftR_mem c hc) = cycleIndex hk hβ_root hc := by
    intro c hc
    have hcard_eq : (liftR c).support.card = c.support.card := by
      rw [hliftR_supp c, Finset.card_image_of_injective _ he.2.injective]
    apply cycleOfIndex_injective hcard_eq
    rw [← restrictPerm_eq_cycleOfIndex hk hπ_root (hliftR_mem c hc),
      ← restrictPerm_eq_cycleOfIndex hk hβ_root hc]
    let ιc : Fin c.support.card ≃o c.support := c.support.orderIsoOfFin rfl
    let ιlc : Fin (liftR c).support.card ≃o (liftR c).support :=
      (liftR c).support.orderIsoOfFin rfl
    let embR := Equiv.ofInjective (e ∘ Sum.inr) he.2.injective
    let ιlc' : Fin c.support.card ≃o (liftR c).support := OrderIso.ofRelIsoLT
      { toEquiv :=
          { toFun := fun i ↦ ⟨e (Sum.inr (ιc i).1), by
              rw [hliftR_supp c]
              exact Finset.mem_image_of_mem _ (ιc i).2⟩
            invFun := fun z ↦
              have hz' : z.1 ∈ c.support.image (e ∘ Sum.inr) := hliftR_supp c ▸ z.2
              have hz : z.1 ∈ Set.range (e ∘ Sum.inr) := by
                obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hz'
                exact ⟨b, hb⟩
              ιc.symm ⟨embR.symm ⟨z.1, hz⟩, by
                obtain ⟨b, hb, hbz⟩ := Finset.mem_image.mp hz'
                have heq : embR.symm ⟨z.1, hz⟩ = b :=
                  embR.injective (Subtype.ext (by simpa [embR] using hbz.symm))
                rwa [heq]⟩
            left_inv := fun i ↦ by
              apply ιc.injective
              ext
              have h1 : embR.symm ⟨(e ∘ Sum.inr) (ιc i).1, ⟨(ιc i).1, rfl⟩⟩ = (ιc i).1 :=
                embR.symm_apply_apply (ιc i).1
              simpa [embR] using congrArg Fin.val h1
            right_inv := fun z ↦ by
              ext
              dsimp only
              rw [OrderIso.apply_symm_apply]
              have hz' : z.1 ∈ c.support.image (e ∘ Sum.inr) := by
                rw [← hliftR_supp c]
                exact z.2
              have hz : z.1 ∈ Set.range (e ∘ Sum.inr) := by
                obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hz'
                exact ⟨b, hb⟩
              exact congrArg (fun x : Fin (p₀.1.1 + s) ↦ x.val)
                (congrArg Subtype.val (embR.apply_symm_apply ⟨z.1, hz⟩)) }
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.coe_fn_mk, Subtype.mk_lt_mk]
          exact he.2.lt_iff_lt.trans ιc.lt_iff_lt }
    let eCastR : Fin c.support.card ≃o Fin (liftR c).support.card :=
      OrderIso.ofRelIsoLT { toEquiv := finCongr hcard_eq.symm, map_rel_iff' := Iff.rfl }
    have hι_eq : ∀ i : Fin c.support.card,
        (ιlc (finCongr hcard_eq.symm i)).1 = e (Sum.inr (ιc i).1) := by
      intro i
      have huniq : eCastR.trans ιlc = ιlc' := Subsingleton.elim _ _
      exact congrArg (fun f : Fin c.support.card ≃o (liftR c).support ↦ (f i).1) huniq
    have hS_lc : ∀ x ∈ (liftR c).support, π x ∈ (liftR c).support := by
      intro x hx
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp (hliftR_mem c hc)).2 x hx]
      exact Perm.apply_mem_support.mpr hx
    have hS_c : ∀ x ∈ c.support, β x ∈ c.support := by
      intro x hx
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]
      exact Perm.apply_mem_support.mpr hx
    ext i
    let i' : Fin c.support.card := i
    change (finCongr hcard_eq (restrictPerm π (liftR c).support hS_lc
      (finCongr hcard_eq.symm i'))).val = (restrictPerm β c.support hS_c i').val
    apply congrArg Fin.val
    exact ιc.injective (Subtype.ext (Sum.inr_injective (e.injective (by
      let r1 := restrictPerm π (liftR c).support hS_lc (finCongr hcard_eq.symm i')
      let j : Fin c.support.card := finCongr hcard_eq r1
      have h1 := orderIsoOfFin_restrictPerm π (liftR c).support hS_lc (finCongr hcard_eq.symm i')
      have h2 := hι_eq j
      have h3 := hι_eq i'
      have h4 := orderIsoOfFin_restrictPerm β c.support hS_c i'
      have hj_cast : finCongr hcard_eq.symm j = r1 := Fin.ext rfl
      rw [hj_cast] at h2
      rw [← h2, h1, h3, h4]
      simp [ιc, π, Equiv.permCongr_apply]))))
  have hpart_factors : π.cycleFactorsFinset =
      insert cL (β.cycleFactorsFinset.image liftR) := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_image]
    refine ⟨fun hd ↦ ?_, ?_⟩
    · obtain ⟨z₀, hz₀⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hd).1.nonempty_support
      rcases hy : e.symm z₀ with a | b
      · left
        have hz₀' : z₀ = e (Sum.inl a) := by rw [← hy, e.apply_symm_apply]
        have hz_mem : z₀ ∈ cL.support := by
          rw [hcL_supp, hz₀']
          exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
        rw [Perm.cycle_is_cycleOf hz₀ hd, Perm.cycle_is_cycleOf hz_mem hcL_mem]
      · right
        have hz₀' : z₀ = e (Sum.inr b) := by rw [← hy, e.apply_symm_apply]
        have hb_supp : b ∈ β.support := Perm.mem_support.mpr (hβ_fp b)
        let c := β.cycleOf b
        have hc_mem : c ∈ β.cycleFactorsFinset :=
          Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hb_supp
        have hz_mem : z₀ ∈ (liftR c).support := by
          rw [hliftR_supp c, hz₀']
          refine Finset.mem_image_of_mem _ ?_
          exact (Perm.mem_support_cycleOf_iff' (hβ_fp b)).mpr (Perm.SameCycle.refl β b)
        refine ⟨c, hc_mem, ?_⟩
        rw [Perm.cycle_is_cycleOf hz₀ hd,
          Perm.cycle_is_cycleOf hz_mem (hliftR_mem c hc_mem)]
    · rintro (rfl | ⟨c, hc, rfl⟩)
      · exact hcL_mem
      · exact hliftR_mem c hc
  have hcL_not_mem : cL ∉ β.cycleFactorsFinset.image liftR := by
    rw [Finset.mem_image]
    rintro ⟨c, hc, heq⟩
    obtain ⟨b₀, hb₀⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc).1.nonempty_support
    have hmem : e (Sum.inr b₀) ∈ (liftR c).support := by
      rw [hliftR_supp c]
      exact Finset.mem_image_of_mem _ hb₀
    rw [heq, hcL_supp, Finset.mem_image] at hmem
    obtain ⟨a, _, ha⟩ := hmem
    exact Sum.inl_ne_inr (e.injective ha)
  have hliftR_inj : Set.InjOn liftR (β.cycleFactorsFinset : Set (Perm (Fin s))) := by
    intro c₁ hc₁ c₂ hc₂ heq
    obtain ⟨b₁, hb₁⟩ := (Perm.mem_cycleFactorsFinset_iff.mp hc₁).1.nonempty_support
    have hmem : e (Sum.inr b₁) ∈ (liftR c₁).support := by
      rw [hliftR_supp c₁]
      exact Finset.mem_image_of_mem _ hb₁
    rw [heq, hliftR_supp c₂, Finset.mem_image] at hmem
    obtain ⟨b₂, hb₂, hb12⟩ := hmem
    obtain rfl := Sum.inr.inj (e.injective hb12)
    rw [Perm.cycle_is_cycleOf hb₁ hc₁, Perm.cycle_is_cycleOf hb₂ hc₂]
  have hcount_π : rootToSolFun hk hπ_root p =
      (π.cycleFactorsFinset.filter fun d ↦
        ∃ hd : d ∈ π.cycleFactorsFinset, cycleIndex hk hπ_root hd = p).card := by
    rw [rootToSolFun_def]
    refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ Subtype.ext h)
      (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hc ⊢
      exact ⟨c.2, c.2, hc⟩
    · simp only [Finset.mem_filter] at hd
      exact ⟨⟨d, hd.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hd.2.2⟩, rfl⟩
  have hcount_β : rootToSolFun hk hβ_root p =
      (β.cycleFactorsFinset.filter fun c ↦
        ∃ hc : c ∈ β.cycleFactorsFinset, cycleIndex hk hβ_root hc = p).card := by
    rw [rootToSolFun_def]
    refine Finset.card_bij (fun c _ ↦ c.1) (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ Subtype.ext h)
      (fun d hd ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hc ⊢
      exact ⟨c.2, c.2, hc⟩
    · simp only [Finset.mem_filter] at hd
      exact ⟨⟨d, hd.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hd.2.2⟩, rfl⟩
  rw [hcount_π, hcount_β]
  have hfilt_split :
      (π.cycleFactorsFinset.filter fun d ↦
        ∃ hd : d ∈ π.cycleFactorsFinset, cycleIndex hk hπ_root hd = p) =
      (if p = p₀ then {cL} else ∅) ∪
        (β.cycleFactorsFinset.filter fun c ↦
          ∃ hc : c ∈ β.cycleFactorsFinset, cycleIndex hk hβ_root hc = p).image liftR := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image]
    split_ifs with hp
    · subst hp
      simp only [Finset.mem_singleton]
      refine ⟨fun ⟨hd, _, hidx⟩ ↦ ?_, ?_⟩
      · rw [hpart_factors, Finset.mem_insert, Finset.mem_image] at hd
        rcases hd with rfl | ⟨c, hc, rfl⟩
        · exact Or.inl rfl
        · right
          refine ⟨c, ⟨hc, hc, ?_⟩, rfl⟩
          rw [← hliftR_idx c hc]
          exact hidx
      · rintro (rfl | ⟨c, ⟨hc, _, hidx⟩, rfl⟩)
        · exact ⟨hcL_mem, hcL_mem, hcL_idx⟩
        · exact ⟨hliftR_mem c hc, hliftR_mem c hc, (hliftR_idx c hc).trans hidx⟩
    · simp only [Finset.notMem_empty, false_or]
      refine ⟨fun ⟨hd, _, hidx⟩ ↦ ?_, fun ⟨c, ⟨hc, _, hidx⟩, hcd⟩ ↦ ?_⟩
      · rw [hpart_factors, Finset.mem_insert, Finset.mem_image] at hd
        rcases hd with rfl | ⟨c, hc, rfl⟩
        · exact absurd (hidx.symm.trans hcL_idx) hp
        · exact ⟨c, ⟨hc, hc, (hliftR_idx c hc).symm.trans hidx⟩, rfl⟩
      · subst hcd
        exact ⟨hliftR_mem c hc, hliftR_mem c hc, (hliftR_idx c hc).trans hidx⟩
  rw [hfilt_split, Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injOn (hliftR_inj.mono (Finset.filter_subset _ _))]
    split_ifs <;> simp
  · split_ifs
    · rw [Finset.disjoint_singleton_left, Finset.mem_image]
      rintro ⟨c, hc, heq⟩
      exact hcL_not_mem (Finset.mem_image.mpr ⟨c, (Finset.mem_filter.mp hc).1, heq⟩)
    · exact Finset.disjoint_empty_left _

private lemma rootToSolFun_composeCycleList {k : ℕ} (hk : 0 < k)
    (L : List (GrassmannianRootIndex k)) (p : GrassmannianRootIndex k) :
    rootToSolFun hk (composeCycleList_mem_rootFinset k L) p = L.count p := by
  induction L with
  | nil =>
    simp only [rootToSolFun_def, List.count_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro c _
    have h1 : composeCycleList k [] = 1 := rfl
    have hc : c.1 ∈ (1 : Perm (Fin 0)).cycleFactorsFinset := h1 ▸ c.2
    rw [Perm.cycleFactorsFinset_one] at hc
    exact absurd hc (Finset.notMem_empty _)
  | cons q L' ih =>
    have hspec := Classical.choose_spec (exists_grassmannian_shuffle (cycleOfIndex q)
      (composeCycleList k L') (cycleOfIndex_descentCount q)
      (cycleOfIndex_apply_ne_self q) (composeCycleList_descentCount k L')
      (composeCycleList_apply_ne_self k L'))
    have hcons : composeCycleList k (q :: L') =
        (Classical.choose (exists_grassmannian_shuffle (cycleOfIndex q)
          (composeCycleList k L') (cycleOfIndex_descentCount q)
          (cycleOfIndex_apply_ne_self q) (composeCycleList_descentCount k L')
          (composeCycleList_apply_ne_self k L'))).permCongr
          (Perm.sumCongr (cycleOfIndex q) (composeCycleList k L')) := rfl
    have hmem_cons : (Classical.choose (exists_grassmannian_shuffle (cycleOfIndex q)
        (composeCycleList k L') (cycleOfIndex_descentCount q)
        (cycleOfIndex_apply_ne_self q) (composeCycleList_descentCount k L')
        (composeCycleList_apply_ne_self k L'))).permCongr
        (Perm.sumCongr (cycleOfIndex q) (composeCycleList k L')) ∈
        grassmannianRootFinset (q.1.1 + (L'.map fun p ↦ p.1.1).sum) k :=
      hcons ▸ composeCycleList_mem_rootFinset k (q :: L')
    have hroot_eq : rootToSolFun hk (composeCycleList_mem_rootFinset k (q :: L')) p =
        rootToSolFun hk hmem_cons p := by
      simp only [rootToSolFun_def]
      congr 1
    rw [hroot_eq,
      rootToSolFun_permCongr_sumCongr q hk hspec.1 (composeCycleList_mem_rootFinset k L')
        hmem_cons p, ih, List.count_cons]
    by_cases hpq : p = q
    · subst hpq; simp [Nat.add_comm]
    · simp [hpq, Ne.symm hpq]

private lemma sum_map_flatMap_replicate {α β : Type*} (l : List α) (f : α → ℕ) (g : α → β)
    (w : β → ℕ) :
    ((l.flatMap fun a ↦ List.replicate (f a) (g a)).map w).sum =
      (l.map fun a ↦ w (g a) * f a).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih, mul_comm]

/-- Existence of a list of cycle indices whose multiplicities match a given solution vector. -/
lemma exists_cycleList_of_sol {n k : ℕ} (x : grassmannianRootSolFinset n k) :
    ∃ L : List (GrassmannianRootIndex k),
      (L.map fun p ↦ p.1.1).sum = n ∧ ∀ p, L.count p = x.1 p := by
  let eIdx := Fintype.equivFin (GrassmannianRootIndex k)
  let L : List (GrassmannianRootIndex k) :=
    (List.finRange (Fintype.card (GrassmannianRootIndex k))).flatMap fun i ↦
      List.replicate (x.1 (eIdx.symm i)) (eIdx.symm i)
  refine ⟨L, ?_, fun p ↦ ?_⟩
  · have h1 : (L.map fun p ↦ p.1.1).sum =
        ∑ i : Fin (Fintype.card (GrassmannianRootIndex k)),
          (eIdx.symm i).1.1 * x.1 (eIdx.symm i) := by
      dsimp only [L]
      rw [sum_map_flatMap_replicate, ← List.ofFn_eq_map, List.sum_ofFn]
    rw [h1, Equiv.sum_comp eIdx.symm (fun q ↦ q.1.1 * x.1 q)]
    exact mem_grassmannianRootSolFinset_iff.mp x.2
  · simp only [L, List.count_flatMap]
    have hsum_idx :
        (∑ i : Fin (Fintype.card (GrassmannianRootIndex k)),
          if eIdx.symm i = p then x.1 (eIdx.symm i) else 0) =
        ∑ q : GrassmannianRootIndex k, if q = p then x.1 q else 0 :=
      Equiv.sum_comp eIdx.symm (fun q ↦ if q = p then x.1 q else 0)
    calc ((List.finRange (Fintype.card (GrassmannianRootIndex k))).map
            (List.count p ∘ fun i ↦ List.replicate (x.1 (eIdx.symm i)) (eIdx.symm i))).sum
        = ∑ i : Fin (Fintype.card (GrassmannianRootIndex k)),
            if eIdx.symm i = p then x.1 (eIdx.symm i) else 0 := by
          rw [← List.ofFn_eq_map, List.sum_ofFn]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [List.count_replicate]
      _ = ∑ q : GrassmannianRootIndex k, if q = p then x.1 q else 0 := hsum_idx
      _ = x.1 p := by simp

/-- Backward map from `grassmannianRootSolFinset n k` to `grassmannianRootFinset n k`,
assembling the Grassmannian permutation iteratively via `exists_grassmannian_shuffle`. -/
noncomputable def solToRoot {n k : ℕ} (x : grassmannianRootSolFinset n k) :
    grassmannianRootFinset n k :=
  have hex := exists_cycleList_of_sol x
  let L := Classical.choose hex
  have hsum : (L.map fun p ↦ p.1.1).sum = n := (Classical.choose_spec hex).1
  ⟨(finCongr hsum).permCongr (composeCycleList k L), by
    have hmem := mem_grassmannianRootFinset_iff.mp (composeCycleList_mem_rootFinset k L)
    rw [mem_grassmannianRootFinset_iff]
    refine ⟨?_, fun h ↦ ?_, fun h ↦ ?_, ?_⟩
    · rw [descentCount_finCongr]
      exact hmem.1
    · simp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
      intro heq
      apply hmem.2.1 (hsum.symm ▸ h)
      apply (finCongr hsum).injective
      exact heq.trans (Fin.ext rfl)
    · simp only [Equiv.permCongr_apply, finCongr_symm, finCongr_apply]
      intro heq
      apply hmem.2.2.1 (hsum.symm ▸ h)
      have hval : ((composeCycleList k L)
          (Fin.cast hsum.symm ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩)).val = n - 1 :=
        congrArg Fin.val heq
      apply Fin.ext
      simpa [hsum] using hval
    · rw [permCongr_pow, hmem.2.2.2]
      ext z
      simp [Equiv.permCongr_apply]⟩

private lemma isCycle_permCongr {α β : Type*} (e : α ≃ β) {σ : Perm α} (hσ : σ.IsCycle) :
    (e.permCongr σ).IsCycle := by
  obtain ⟨x, hx, hcyc⟩ := hσ
  refine ⟨e x, by simpa [Equiv.permCongr_apply] using hx, fun y hy ↦ ?_⟩
  have hy' : σ (e.symm y) ≠ e.symm y := by
    intro heq
    apply hy
    simp [Equiv.permCongr_apply, heq]
  obtain ⟨m, hm⟩ := hcyc hy'
  refine ⟨m, ?_⟩
  rw [permCongr_zpow, Equiv.permCongr_apply, Equiv.symm_apply_apply, hm, e.apply_symm_apply]

/-- Right inverse of `rootToSol`: `rootToSol hk (solToRoot x) = x`. -/
lemma rootToSol_solToRoot {n k : ℕ} (hk : 0 < k) (x : grassmannianRootSolFinset n k) :
    rootToSol hk (solToRoot x) = x := by
  ext p
  have hex := exists_cycleList_of_sol x
  let L := Classical.choose hex
  have hsum : (L.map fun p ↦ p.1.1).sum = n := (Classical.choose_spec hex).1
  have hcount : ∀ q, L.count q = x.1 q := (Classical.choose_spec hex).2
  let σ := composeCycleList k L
  let π := (finCongr hsum).permCongr σ
  have hσ_mem := composeCycleList_mem_rootFinset k L
  have hπ_mem : π ∈ grassmannianRootFinset n k := (solToRoot x).2
  have hcycles : π.cycleFactorsFinset =
      σ.cycleFactorsFinset.image (finCongr hsum).permCongr := by
    ext d
    simp only [Finset.mem_image]
    refine ⟨fun hd ↦ ?_, fun ⟨c, hc, hcd⟩ ↦ ?_⟩
    · obtain ⟨hcyc, hact⟩ := Perm.mem_cycleFactorsFinset_iff.mp hd
      refine ⟨(finCongr hsum).symm.permCongr d,
        Perm.mem_cycleFactorsFinset_iff.mpr ⟨isCycle_permCongr _ hcyc, fun u hu ↦ ?_⟩, ?_⟩
      · have hu' : finCongr hsum u ∈ d.support := by
          rw [Perm.mem_support] at hu ⊢
          intro heq
          apply hu
          rw [Equiv.permCongr_apply]
          change (finCongr hsum).symm (d (finCongr hsum u)) = u
          rw [heq, (finCongr hsum).symm_apply_apply]
        have h1 := hact (finCongr hsum u) hu'
        simp only [π, Equiv.permCongr_apply] at h1 ⊢
        apply (finCongr hsum).injective
        simpa using h1
      · ext z; simp
    · subst hcd
      obtain ⟨hcyc, hact⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
      refine Perm.mem_cycleFactorsFinset_iff.mpr ⟨isCycle_permCongr _ hcyc, fun z hz ↦ ?_⟩
      have hz' : (finCongr hsum).symm z ∈ c.support := by
        rw [Perm.mem_support] at hz ⊢
        intro heq
        apply hz
        rw [Equiv.permCongr_apply, heq, (finCongr hsum).apply_symm_apply]
      have h1 := hact ((finCongr hsum).symm z) hz'
      simp only [π, Equiv.permCongr_apply]
      exact congrArg (finCongr hsum) h1
  have hidx_eq : ∀ c (hc : c ∈ σ.cycleFactorsFinset),
      cycleIndex hk hπ_mem (by rw [hcycles]; exact Finset.mem_image_of_mem _ hc) =
        cycleIndex hk hσ_mem hc := by
    intro c hc
    have hcard_eq : ((finCongr hsum).permCongr c).support.card = c.support.card := by
      have hsupp : ((finCongr hsum).permCongr c).support = c.support.image (finCongr hsum) := by
        ext z
        simp only [Perm.mem_support, Finset.mem_image, Equiv.permCongr_apply]
        refine ⟨fun hz ↦ ⟨(finCongr hsum).symm z, ?_, (finCongr hsum).apply_symm_apply z⟩, ?_⟩
        · intro heq
          apply hz
          rw [heq, (finCongr hsum).apply_symm_apply]
        · rintro ⟨a, ha, rfl⟩ heq
          exact ha ((finCongr hsum).injective heq)
      rw [hsupp, Finset.card_image_of_injective _ (finCongr hsum).injective]
    apply cycleOfIndex_injective hcard_eq
    have hmem_fc : (finCongr hsum).permCongr c ∈ π.cycleFactorsFinset := by
      rw [hcycles]
      exact Finset.mem_image_of_mem _ hc
    rw [← restrictPerm_eq_cycleOfIndex hk hπ_mem hmem_fc,
      ← restrictPerm_eq_cycleOfIndex hk hσ_mem hc]
    let ιc : Fin c.support.card ≃o c.support := c.support.orderIsoOfFin rfl
    let ιfc : Fin ((finCongr hsum).permCongr c).support.card ≃o
        ((finCongr hsum).permCongr c).support :=
      ((finCongr hsum).permCongr c).support.orderIsoOfFin rfl
    let ιfc' : Fin c.support.card ≃o ((finCongr hsum).permCongr c).support := OrderIso.ofRelIsoLT
      { toEquiv :=
          { toFun := fun i ↦ ⟨finCongr hsum (ιc i).1, by
              simp [Perm.mem_support, Equiv.permCongr_apply, Perm.mem_support.mp (ιc i).2]⟩
            invFun := fun z ↦ ιc.symm ⟨(finCongr hsum).symm z.1, by
              rw [Perm.mem_support]
              intro heq
              apply Perm.mem_support.mp z.2
              rw [Equiv.permCongr_apply, heq, (finCongr hsum).apply_symm_apply]⟩
            left_inv := fun i ↦ by ext; simp
            right_inv := fun z ↦ by ext; simp }
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.coe_fn_mk, Subtype.mk_lt_mk, finCongr_apply, Fin.lt_def]
          exact ιc.lt_iff_lt }
    let eCastF : Fin ((finCongr hsum).permCongr c).support.card ≃o Fin c.support.card :=
      OrderIso.ofRelIsoLT { toEquiv := finCongr hcard_eq, map_rel_iff' := Iff.rfl }
    have hι_eq : ∀ i : Fin c.support.card,
        (ιfc (finCongr hcard_eq.symm i)).1 = finCongr hsum (ιc i).1 := by
      intro i
      have huniq : eCastF.trans ιfc' = ιfc := Subsingleton.elim _ _
      have hpt := congrArg (fun f : Fin ((finCongr hsum).permCongr c).support.card ≃o
        ((finCongr hsum).permCongr c).support ↦ (f (finCongr hcard_eq.symm i)).1) huniq
      exact hpt.symm
    have hS_fc : ∀ x ∈ ((finCongr hsum).permCongr c).support,
        π x ∈ ((finCongr hsum).permCongr c).support := by
      intro x hx
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp hmem_fc).2 x hx]
      exact Perm.apply_mem_support.mpr hx
    have hS_c : ∀ x ∈ c.support, σ x ∈ c.support := by
      intro x hx
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]
      exact Perm.apply_mem_support.mpr hx
    ext i
    let i' : Fin c.support.card := i
    change (finCongr hcard_eq (restrictPerm π ((finCongr hsum).permCongr c).support hS_fc
      (finCongr hcard_eq.symm i'))).val = (restrictPerm σ c.support hS_c i').val
    apply congrArg Fin.val
    exact ιc.injective (Subtype.ext ((finCongr hsum).injective (by
      let r1 := restrictPerm π ((finCongr hsum).permCongr c).support hS_fc
        (finCongr hcard_eq.symm i')
      let j : Fin c.support.card := finCongr hcard_eq r1
      have h1 := orderIsoOfFin_restrictPerm π ((finCongr hsum).permCongr c).support hS_fc
        (finCongr hcard_eq.symm i')
      have h2 := hι_eq j
      have h3 := hι_eq i'
      have h4 := orderIsoOfFin_restrictPerm σ c.support hS_c i'
      have hj_cast : finCongr hcard_eq.symm j = r1 := Fin.ext rfl
      rw [hj_cast] at h2
      rw [← h2, h1, h3, h4]
      simp [ιc, π, Equiv.permCongr_apply])))
  have hfun_eq : rootToSolFun hk hπ_mem p = rootToSolFun hk hσ_mem p := by
    simp only [rootToSolFun_def]
    refine Finset.card_bij
      (fun d _ ↦ ⟨(finCongr hsum).symm.permCongr d.1, by
        have hd : d.1 ∈ σ.cycleFactorsFinset.image (finCongr hsum).permCongr := hcycles ▸ d.2
        rw [Finset.mem_image] at hd
        obtain ⟨c, hc, hce⟩ := hd
        have : (finCongr hsum).symm.permCongr ((finCongr hsum).permCongr c) = c := by
          ext z; simp
        rwa [← hce, this]⟩)
      (fun d hd ↦ ?_) (fun d₁ _ d₂ _ h ↦ ?_) (fun c hc ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hd ⊢
      have hd_mem : d.1 ∈ σ.cycleFactorsFinset.image (finCongr hsum).permCongr := hcycles ▸ d.2
      rw [Finset.mem_image] at hd_mem
      obtain ⟨c, hc, hce⟩ := hd_mem
      have hidx := hidx_eq c hc
      have hd_eq : (⟨(finCongr hsum).permCongr c, by
          rw [hcycles]; exact Finset.mem_image_of_mem _ hc⟩ :
          {x // x ∈ π.cycleFactorsFinset}) = d := Subtype.ext hce
      cases hd_eq
      exact hidx.symm.trans hd
    · have h1 := congrArg Subtype.val h
      dsimp only at h1
      apply Subtype.ext
      ext z
      apply congrArg Fin.val
      have h2 := congrArg (fun τ : Perm (Fin (L.map fun p ↦ p.1.1).sum) ↦
        finCongr hsum (τ ((finCongr hsum).symm z))) h1
      simpa [Equiv.permCongr_apply] using h2
    · simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hc ⊢
      refine ⟨⟨(finCongr hsum).permCongr c.1, by
          rw [hcycles]; exact Finset.mem_image_of_mem _ c.2⟩, ?_, ?_⟩
      · rw [hidx_eq c.1 c.2]
        exact hc
      · ext z; simp
  change rootToSolFun hk hπ_mem p = x.1 p
  rw [hfun_eq, rootToSolFun_composeCycleList hk L p, hcount p]

end Papers.arxiv_2408_01211
