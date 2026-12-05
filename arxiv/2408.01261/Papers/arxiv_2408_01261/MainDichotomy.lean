module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assaf Shani, "Generic dichotomy for
   homomorphisms for $E_0^\mathbb{N}$", arXiv:2408.01261, https://arxiv.org/abs/2408.01261v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BorelHomomorphism

import PaperLib.SetTheory.Descriptive.CategoryUniformization
import Papers.arxiv_2408_01261.Reformulation
import Papers.arxiv_2408_01261.StageConstruction
import Papers.arxiv_2408_01261.Symmetries
import TauCeti.Topology.Baire.BaireMeasurableMap
import TauCeti.Topology.Baire.KuratowskiUlam

/-!
# Generic Homomorphism Dichotomy and Clemens Primeness for $E_0^{\mathbb{N}}$

This module formalizes Section 3.4, Theorem 1.1, and Theorem 1.4 of Assaf Shani's
*Generic dichotomy for homomorphisms for $E_0^{\mathbb{N}}$* (`arXiv:2408.01261v1`) in Lean with
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complexity retention on comeager sets (Section 3.4)**:
   `borelReducible_eZeroNat_subtype_of_mem_residual` shows that for every comeager set
   `C ∈ residual (ℕ → ℕ → Bool)`, `Descriptive.eZeroNat` Borel-reduces to its restriction to `C`.
2. **Main generic homomorphism dichotomy (Theorem 1.1)**:
   `main_dichotomy` and its global-homomorphism upgrade `main_dichotomy_global_hom` prove that for
   every analytic equivalence relation `E` on a Polish Borel space `Y`, either
   `Descriptive.eZeroNat.BorelReducible E` or every Borel homomorphism
   `f : (ℕ → ℕ → Bool) → Y` from `Descriptive.eZeroNat` to `E` factors on a comeager set through
   some finite prefix projection `Descriptive.eZeroProj k` via a Borel homomorphism from
   `Descriptive.eZeroFin k` to `E`; `main_dichotomy_reformulated_of_main_dichotomy` recovers
   Theorem 3.2 via `id`.
3. **Clemens primeness and regularity of $E_0^{\mathbb{N}}$ (Theorem 1.4)**:
   `eZeroNat_dichotomy_prime_to`, `isPrimeBorel_eZeroNat`, and `isRegularBorel_eZeroNat` prove that
   for every analytic equivalence relation `E`, either `Descriptive.eZeroNat.BorelReducible E` or
   `Descriptive.eZeroNat.IsPrimeTo E`, and hence `Descriptive.eZeroNat` is prime and regular among
   Borel equivalence relations.
4. **Branch non-vacuity witnesses**:
   explicit witnesses verifying both dichotomy branches on `Descriptive.eZeroNat`, `TauCeti.eZero`,
   and `Descriptive.eZeroFin 2`.
-/

public section

namespace Papers.arxiv_2408_01261

open Filter Function MeasureTheory Set Topology

/-! ### 1. Complexity retention on comeager sets -/

section ComeagerRetention

private def prefixRestrictHomeo (m : ℕ) :
    (Fin m → ℕ → Bool) ≃ₜ ({i : ℕ | i < m} → ℕ → Bool) where
  toFun a i := a ⟨i.1, i.2⟩
  invFun a' i := a' ⟨i.1, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_pi fun i ↦ continuous_apply (⟨i.1, i.2⟩ : Fin m)
  continuous_invFun := continuous_pi fun i ↦ continuous_apply (⟨i.1, i.2⟩ : {j : ℕ | j < m})

@[simp]
private lemma prefixRestrictHomeo_apply (m : ℕ) (a : Fin m → ℕ → Bool)
    (i : {j : ℕ | j < m}) :
    prefixRestrictHomeo m a i = a ⟨i.1, i.2⟩ := rfl

private lemma mem_residual_prefixSliceTarget
    {C' : Set (ℕ → ℕ → Bool)} (hC' : C' ∈ residual (ℕ → ℕ → Bool)) (m : ℕ) :
    (⋂ γ : Descriptive.finSuppBitFlip ℕ {i : ℕ | i < m},
      {a : Fin m → ℕ → Bool |
        fiberSlice C' {i : ℕ | i < m} (γ.1 • prefixRestrictHomeo m a) ∈
          residual ({y : ℕ // y ∉ ({i : ℕ | i < m} : Set ℕ)} → ℕ → Bool)}) ∈
      residual (Fin m → ℕ → Bool) := by
  let Ym : Set ℕ := {i : ℕ | i < m}
  have : Countable Ym := (Set.finite_lt_nat m).countable.to_subtype
  refine countable_iInter_mem.mpr fun γ ↦ ?_
  let actHomeo : (Ym → ℕ → Bool) ≃ₜ (Ym → ℕ → Bool) :=
    { toFun := fun a ↦ γ.1 • a
      invFun := fun a ↦ γ.1⁻¹ • a
      left_inv := fun a ↦ inv_smul_smul γ.1 a
      right_inv := fun a ↦ smul_inv_smul γ.1 a
      continuous_toFun := continuous_const_smul γ.1
      continuous_invFun := continuous_const_smul γ.1⁻¹ }
  let ψ : ((Fin m → ℕ → Bool) × ({y : ℕ // y ∉ Ym} → ℕ → Bool)) ≃ₜ (ℕ → ℕ → Bool) :=
    (((prefixRestrictHomeo m).trans actHomeo).prodCongr (.refl _)).trans (spliceHomeomorph Ym)
  have hψ_res : ψ ⁻¹' C' ∈ residual ((Fin m → ℕ → Bool) × ({y : ℕ // y ∉ Ym} → ℕ → Bool)) :=
    tendsto_residual_of_isOpenMap ψ.continuous ψ.isOpenMap hC'
  have hKU : ∀ᵇ a : Fin m → ℕ → Bool, ∀ᵇ b : ({y : ℕ // y ∉ Ym} → ℕ → Bool), ψ (a, b) ∈ C' :=
    TauCeti.eventually_eventually_left_of_mem_residual hψ_res
  refine mem_of_superset hKU fun a ha ↦ ?_
  dsimp only [mem_ofPred_eq] at ha ⊢
  exact ha.mono fun b hb ↦ (mem_fiberSlice_iff).mpr (by simpa [ψ, actHomeo] using hb)

private def zeroStageHomeo (m : ℕ) :
    StageSpace 0 m ≃ₜ (Fin 0 → ℕ → Bool) × ((Fin m → ℕ → Bool) × (Fin m → ℕ → Bool)) where
  toFun p := (p.1, (fun i ↦ (p.2 ⟨i.1, by omega⟩).1, fun i ↦ (p.2 ⟨i.1, by omega⟩).2))
  invFun q := (q.1, fun j ↦ (q.2.1 ⟨j.1, by omega⟩, q.2.2 ⟨j.1, by omega⟩))
  left_inv p := Prod.ext rfl (funext fun _ ↦ Prod.ext rfl rfl)
  right_inv q := Prod.ext rfl (Prod.ext rfl rfl)
  continuous_toFun := continuous_fst.prodMk
    ((continuous_pi fun i ↦ continuous_fst.comp
      ((continuous_apply (⟨i.1, by omega⟩ : Fin (m - 0))).comp continuous_snd)).prodMk
     (continuous_pi fun i ↦ continuous_snd.comp
      ((continuous_apply (⟨i.1, by omega⟩ : Fin (m - 0))).comp continuous_snd)))
  continuous_invFun := continuous_fst.prodMk <| continuous_pi fun j ↦
    ((continuous_apply (⟨j.1, by omega⟩ : Fin m)).comp (continuous_fst.comp continuous_snd)).prodMk
      ((continuous_apply (⟨j.1, by omega⟩ : Fin m)).comp (continuous_snd.comp continuous_snd))

private lemma eZeroNat_smul_left' (g : ℕ → Descriptive.BitFlip ℕ) (x : ℕ → ℕ → Bool) :
    Descriptive.eZeroNat (g • x) x := fun n ↦ by
  rw [← Descriptive.orbitRel_bitFlip_nat_eq_eZero, MulAction.orbitRel_apply]
  exact MulAction.mem_orbit (x n) (g n)

/-- **Complexity retention on comeager sets**: for every comeager set
`C ∈ residual (ℕ → ℕ → Bool)`, `Descriptive.eZeroNat` Borel-reduces to its subtype restriction
`Descriptive.eZeroNat.comap (Subtype.val : C → ℕ → ℕ → Bool)`. -/
theorem borelReducible_eZeroNat_subtype_of_mem_residual
    {C : Set (ℕ → ℕ → Bool)} (hC : C ∈ residual (ℕ → ℕ → Bool)) :
    Descriptive.eZeroNat.BorelReducible
      (Descriptive.eZeroNat.comap (Subtype.val : C → ℕ → ℕ → Bool)) := by
  classical
  have : PolishSpace (ℕ → ℕ → Bool) := polishSpace_pi_cantor ℕ
  obtain ⟨C', hC'_sub, hC'_Gδ, hC'_res⟩ := TauCeti.exists_isGδ_subset_mem_residual hC
  let Dm : ∀ m : ℕ, Set (Fin m → ℕ → Bool) := fun m ↦
    ⋂ γ : Descriptive.finSuppBitFlip ℕ {i : ℕ | i < m},
      {a : Fin m → ℕ → Bool |
        fiberSlice C' {i : ℕ | i < m} (γ.1 • prefixRestrictHomeo m a) ∈
          residual ({y : ℕ // y ∉ ({i : ℕ | i < m} : Set ℕ)} → ℕ → Bool)}
  have hDm_res : ∀ m : ℕ, Dm m ∈ residual (Fin m → ℕ → Bool) :=
    fun m ↦ mem_residual_prefixSliceTarget hC'_res m
  let D : ∀ k m : ℕ, k < m → Set (StageSpace k m) := fun k m _ ↦
    if hk : k = 0 then
      {p : StageSpace k m |
        (∀ i : Fin (m - k), ¬ TauCeti.eZero (p.2 i).1 (p.2 i).2) ∧
        (fun i : Fin m ↦ (p.2 ⟨i.1, by omega⟩).1) ∈ Dm m ∧
        (fun i : Fin m ↦ (p.2 ⟨i.1, by omega⟩).2) ∈ Dm m}
    else
      {p : StageSpace k m | ∀ i : Fin (m - k), ¬ TauCeti.eZero (p.2 i).1 (p.2 i).2}
  have hD : ∀ (k m : ℕ) (hkm : k < m), D k m hkm ∈ residual (StageSpace k m) := by
    intro k m hkm
    dsimp [D]
    split_ifs with hk
    · subst hk
      let π₁ : StageSpace 0 m → (Fin m → ℕ → Bool) := Prod.fst ∘ Prod.snd ∘ zeroStageHomeo m
      let π₂ : StageSpace 0 m → (Fin m → ℕ → Bool) := Prod.snd ∘ Prod.snd ∘ zeroStageHomeo m
      have hπ₁_res : π₁ ⁻¹' Dm m ∈ residual (StageSpace 0 m) :=
        tendsto_residual_of_isOpenMap
          (continuous_fst.comp (continuous_snd.comp (zeroStageHomeo m).continuous))
          (isOpenMap_fst.comp (isOpenMap_snd.comp (zeroStageHomeo m).isOpenMap)) (hDm_res m)
      have hπ₂_res : π₂ ⁻¹' Dm m ∈ residual (StageSpace 0 m) :=
        tendsto_residual_of_isOpenMap
          (continuous_snd.comp (continuous_snd.comp (zeroStageHomeo m).continuous))
          (isOpenMap_snd.comp (isOpenMap_snd.comp (zeroStageHomeo m).isOpenMap)) (hDm_res m)
      exact inter_mem (mem_residual_avoidEZero_stageTuple 0 m) (inter_mem hπ₁_res hπ₂_res)
    · exact mem_residual_avoidEZero_stageTuple k m
  obtain ⟨α, f, -, -, -, hα_red, hf_cont, hf_hom, hfα, hgen⟩ :=
    exists_borelHom_eZeroNat_of_mem_residual_stageTuple D hD
  have hf_eq : ∀ (z : ℕ → ℕ → Bool) (k : ℕ),
      f z k = α k (transposeCantor (Fin (k + 1)) (Descriptive.eZeroProj (k + 1) z)) :=
    fun z k ↦ (hfα z k).trans (congrArg (α k) (by ext r i; simp [transposeCantor_apply]))
  have hf_rel : ∀ x y : ℕ → ℕ → Bool,
      Descriptive.eZeroNat x y ↔ Descriptive.eZeroNat (f x) (f y) := fun x y ↦ by
    refine ⟨fun hxy ↦ hf_hom.map_rel hxy, fun hfxy ↦ ?_⟩
    by_contra hnot
    rw [Descriptive.eZeroNat_rel] at hnot
    push Not at hnot
    obtain ⟨k, hkne⟩ := hnot
    have hnot_α := (hα_red k (Descriptive.eZeroProj (k + 1) x)
      (Descriptive.eZeroProj (k + 1) y)).not.mp fun hfin ↦ hkne (hfin ⟨k, Nat.lt_succ_self k⟩)
    rw [← hf_eq x k, ← hf_eq y k] at hnot_α
    exact hnot_α (hfxy k)
  have hf_Dm : ∀ (x : ℕ → ℕ → Bool) (m : ℕ), 0 < m →
      Descriptive.eZeroProj m (f x) ∈ Dm m := by
    intro x m hm
    let y : ℕ → ℕ → Bool := fun n j ↦ !(x n j)
    have hnot0 : ¬ TauCeti.eZero (x 0) (y 0) := fun hez ↦ by
      obtain ⟨N, hN⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp hez)
      exact Bool.not_ne_self (x 0 N) (hN N le_rfl).symm
    have hmem := hgen x y 0 m hm (fun i ↦ i.elim0) hnot0
    dsimp [D] at hmem
    have hmem21 : (fun i : Fin m ↦ ((evalStageTuple 0 m (f x) (f y)).2 i).1) ∈ Dm m := hmem.2.1
    have hproj : (fun i : Fin m ↦ ((evalStageTuple 0 m (f x) (f y)).2 i).1) =
        Descriptive.eZeroProj m (f x) := by ext i j; simp [evalStageTuple_snd]
    rwa [hproj] at hmem21
  have hres_smul : ∀ x : ℕ → ℕ → Bool,
      {g : ℕ → Descriptive.BitFlip ℕ | g • f x ∈ C'} ∈ residual (ℕ → Descriptive.BitFlip ℕ) := by
    intro x
    refine mem_residual_smul_mem_of_isGδ hC'_Gδ fun Y₀ hY₀ γ_full ↦ ?_
    let m : ℕ := hY₀.toFinset.sup id + 1
    let Ym : Set ℕ := {i : ℕ | i < m}
    have hY_sub : Y₀ ⊆ Ym := fun y hy ↦
      Nat.lt_succ_of_le (Finset.le_sup (f := id) (hY₀.mem_toFinset.mpr hy))
    have : Finite Ym := (Set.finite_lt_nat m).to_subtype
    let γ : Descriptive.finSuppBitFlip ℕ Ym := ⟨restrictOn Ym γ_full.1, Set.toFinite _⟩
    have hmem_Dm := mem_iInter.mp (hf_Dm x m (Nat.succ_pos _)) γ
    dsimp only [mem_ofPred_eq] at hmem_Dm
    have hslice_eq : γ.1 • prefixRestrictHomeo m (Descriptive.eZeroProj m (f x)) =
        restrictOn Ym (γ_full.1 • f x) := by ext ⟨i, hi⟩ n; simp [γ, restrictOn_apply]
    rw [hslice_eq] at hmem_Dm
    have : Nonempty ({y : ℕ // y ∉ Ym} → ℕ → Bool) := ⟨fun _ _ ↦ false⟩
    have : PolishSpace ({y : ℕ // y ∉ Ym} → ℕ → Bool) := polishSpace_pi_cantor _
    exact nonempty_fiberSlice_of_subset hY_sub (γ_full.1 • f x)
      (dense_of_mem_residual hmem_Dm).nonempty
  let G := ℕ → Descriptive.BitFlip ℕ
  borelize G
  have : PolishSpace G := Descriptive.polishSpace_pi_bitFlip ℕ ℕ
  have : Nonempty G := ⟨1⟩
  let P : Set ((ℕ → ℕ → Bool) × G) := {p | p.2 • f p.1 ∈ C'}
  have hact_cont : Continuous (fun p : (ℕ → ℕ → Bool) × G ↦ p.2 • f p.1) :=
    continuous_snd.smul (hf_cont.comp continuous_fst)
  have hP_meas : MeasurableSet P := hC'_Gδ.measurableSet.preimage hact_cont.measurable
  obtain ⟨h, hh_meas, hh_mem⟩ :=
    Descriptive.exists_measurable_selector_of_forall_mem_residual hP_meas hres_smul
  have hr_meas : Measurable (fun x : ℕ → ℕ → Bool ↦ h x • f x) :=
    hact_cont.measurable.comp (measurable_id.prodMk hh_meas)
  refine Setoid.borelReducible_iff.mpr
    ⟨fun x ↦ ⟨h x • f x, hC'_sub (hh_mem x)⟩, hr_meas.subtype_mk, fun x y ↦ ?_⟩
  change Descriptive.eZeroNat x y ↔ Descriptive.eZeroNat (h x • f x) (h y • f y)
  rw [hf_rel x y]
  refine ⟨fun hfxy ↦ Descriptive.eZeroNat.trans (eZeroNat_smul_left' (h x) (f x))
      (Descriptive.eZeroNat.trans hfxy
        (Descriptive.eZeroNat.symm (eZeroNat_smul_left' (h y) (f y)))),
    fun hsmul ↦ Descriptive.eZeroNat.trans
      (Descriptive.eZeroNat.symm (eZeroNat_smul_left' (h x) (f x)))
      (Descriptive.eZeroNat.trans hsmul (eZeroNat_smul_left' (h y) (f y)))⟩

end ComeagerRetention

/-! ### 2. Main generic homomorphism dichotomy and global upgrade -/

section MainDichotomy

/-- **Main generic dichotomy for Borel homomorphisms from $E_0^{\mathbb{N}}$**:
for any analytic equivalence relation `E` on a Polish Borel space `Y`, either
`Descriptive.eZeroNat.BorelReducible E`, or every Borel homomorphism `f : (ℕ → ℕ → Bool) → Y`
from `Descriptive.eZeroNat` to `E` factors on a comeager set `C` through `Descriptive.eZeroProj k`
via a Borel homomorphism `h : Ck → Y` from `(Descriptive.eZeroFin k).comap Subtype.val` to `E` on
a Borel comeager set `Ck ⊆ Fin k → ℕ → Bool`. -/
theorem main_dichotomy
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid Y} (hE : MeasureTheory.AnalyticSet {p : Y × Y | E p.1 p.2}) :
    Descriptive.eZeroNat.BorelReducible E ∨
      ∀ ⦃f : (ℕ → ℕ → Bool) → Y⦄, Descriptive.eZeroNat.IsBorelHom E f →
        ∃ (k : ℕ) (Ck : Set (Fin k → ℕ → Bool)) (C : Set (ℕ → ℕ → Bool)),
          MeasurableSet Ck ∧ Ck ∈ residual (Fin k → ℕ → Bool) ∧ C ∈ residual (ℕ → ℕ → Bool) ∧
          (∀ x ∈ C, Descriptive.eZeroProj k x ∈ Ck) ∧
          ∃ h : Ck → Y, ((Descriptive.eZeroFin k).comap Subtype.val).IsBorelHom E h ∧
            ∀ x ∈ C, ∀ hx : Descriptive.eZeroProj k x ∈ Ck,
              E (h ⟨Descriptive.eZeroProj k x, hx⟩) (f x) := by
  by_cases hred : Descriptive.eZeroNat.BorelReducible E
  · exact Or.inl hred
  · refine Or.inr fun f hf ↦ ?_
    have : PolishSpace (ℕ → ℕ → Bool) := polishSpace_pi_cantor ℕ
    let E_star : Setoid (ℕ → ℕ → Bool) := E.comap f
    have hE_star_an :
        MeasureTheory.AnalyticSet {p : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | E_star p.1 p.2} :=
      hE.comap_setoid_of_measurable hf.measurable
    have hExt : Descriptive.eZeroNat ≤ E_star :=
      (Setoid.isBorelHom_iff_measurable_and_le_comap.mp hf).2
    rcases main_dichotomy_reformulated hE_star_an hExt with hred' | ⟨k, C₀, hC₀_res, hC₀_ext⟩
    · exact False.elim (hred (Setoid.BorelReducible.of_comap hred' hf.measurable))
    · obtain ⟨C₁, hC₁_sub, hC₁_Gδ, hC₁_res⟩ := TauCeti.exists_isGδ_subset_mem_residual hC₀_res
      let C_prod : Set ((Fin k → ℕ → Bool) × (ℕ → ℕ → Bool)) := (splitAtHomeomorph k) ⁻¹' C₁
      have hC_prod_meas : MeasurableSet C_prod :=
        hC₁_Gδ.measurableSet.preimage (splitAtHomeomorph k).continuous.measurable
      have hC_prod_res : C_prod ∈ residual ((Fin k → ℕ → Bool) × (ℕ → ℕ → Bool)) :=
        tendsto_residual_of_isOpenMap (splitAtHomeomorph k).continuous
          (splitAtHomeomorph k).isOpenMap hC₁_res
      obtain ⟨hCk_meas, hCk_res, g_sec, hg_sec_meas, hg_sec_mem⟩ :=
        Descriptive.exists_measurable_section_of_mem_residual hC_prod_meas hC_prod_res
      let Ck : Set (Fin k → ℕ → Bool) := {ξ | Prod.mk ξ ⁻¹' C_prod ∈ residual (ℕ → ℕ → Bool)}
      let g : Ck → (ℕ → ℕ → Bool) := fun ξ ↦ splitAt k ξ.1 (g_sec ξ)
      have hg_meas : Measurable g :=
        (continuous_splitAt k).measurable.comp (measurable_subtype_coe.prodMk hg_sec_meas)
      have hg_mem_C₀ : ∀ ξ : Ck, g ξ ∈ C₀ := fun ξ ↦ by
        have hmem := hg_sec_mem ξ
        change splitAtHomeomorph k (ξ.1, g_sec ξ) ∈ C₁ at hmem
        rw [splitAtHomeomorph_apply] at hmem
        exact hC₁_sub hmem
      have hg_proj : ∀ ξ : Ck, Descriptive.eZeroProj k (g ξ) = ξ.1 :=
        fun ξ ↦ eZeroProj_splitAt k ξ.1 (g_sec ξ)
      let C : Set (ℕ → ℕ → Bool) := C₁ ∩ Descriptive.eZeroProj k ⁻¹' Ck
      have hproj_open : IsOpenMap (Descriptive.eZeroProj k) := by
        have heq : Descriptive.eZeroProj k = Prod.fst ∘ (splitAtHomeomorph k).symm :=
          funext fun x ↦ by simp [splitAtHomeomorph_symm_apply]
        rw [heq]
        exact isOpenMap_fst.comp (splitAtHomeomorph k).symm.isOpenMap
      have hC_res : C ∈ residual (ℕ → ℕ → Bool) :=
        inter_mem hC₁_res (tendsto_residual_of_isOpenMap
          (Descriptive.continuous_eZeroProj k) hproj_open hCk_res)
      let h : Ck → Y := f ∘ g
      have hh_hom : ((Descriptive.eZeroFin k).comap Subtype.val).IsBorelHom E h :=
        ⟨hf.measurable.comp hg_meas, fun ξ₁ ξ₂ hξ ↦ by
          refine hC₀_ext (g ξ₁) (hg_mem_C₀ ξ₁) (g ξ₂) (hg_mem_C₀ ξ₂) ?_
          change Descriptive.eZeroFin k ξ₁.1 ξ₂.1 at hξ
          rwa [hg_proj, hg_proj]⟩
      refine ⟨k, Ck, C, hCk_meas, hCk_res, hC_res, fun _ hx ↦ hx.2, h, hh_hom, fun x hx hxCk ↦ ?_⟩
      refine hC₀_ext (g ⟨Descriptive.eZeroProj k x, hxCk⟩)
        (hg_mem_C₀ ⟨Descriptive.eZeroProj k x, hxCk⟩) x (hC₁_sub hx.1) ?_
      rw [hg_proj]

private lemma exists_extend_borelHom_eZeroFin
    {Y : Type*} [MeasurableSpace Y] {E : Setoid Y} [Nonempty Y]
    {k : ℕ} {Ck : Set (Fin k → ℕ → Bool)} (hCk_meas : MeasurableSet Ck)
    {h : Ck → Y} (hh : ((Descriptive.eZeroFin k).comap Subtype.val).IsBorelHom E h) :
    ∃ h' : (Fin k → ℕ → Bool) → Y,
      (Descriptive.eZeroFin k).IsBorelHom E h' ∧
      ∀ (ξ : Fin k → ℕ → Bool) (hξ : ξ ∈ Ck), h' ξ = h ⟨ξ, hξ⟩ := by
  classical
  let Gk := Fin k → Descriptive.BitFlip ℕ
  obtain ⟨e₀, he₀_surj⟩ := exists_surjective_nat Gk
  let e : ℕ → Gk := Nat.rec 1 (fun n _ ↦ e₀ n)
  have he_surj : Surjective e := fun γ ↦ let ⟨n, hn⟩ := he₀_surj γ; ⟨n + 1, hn⟩
  let S : ℕ → Set (Fin k → ℕ → Bool) := fun n ↦ {ξ | e n • ξ ∈ Ck}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := fun n ↦
    hCk_meas.preimage (continuous_const_smul (e n)).measurable
  let Ck_sat : Set (Fin k → ℕ → Bool) := ⋃ n : ℕ, S n
  have hsat_meas : MeasurableSet Ck_sat := MeasurableSet.iUnion hS_meas
  have hsat_inv : ∀ {ξ₁ ξ₂ : Fin k → ℕ → Bool},
      Descriptive.eZeroFin k ξ₁ ξ₂ → (ξ₁ ∈ Ck_sat ↔ ξ₂ ∈ Ck_sat) := by
    suffices hdir : ∀ {ξ₁ ξ₂}, Descriptive.eZeroFin k ξ₁ ξ₂ → ξ₁ ∈ Ck_sat → ξ₂ ∈ Ck_sat from
      fun {ξ₁ ξ₂} hξ ↦ ⟨hdir hξ, hdir ((Descriptive.eZeroFin k).symm hξ)⟩
    intro ξ₁ ξ₂ hξ hmem
    obtain ⟨n, hn⟩ := mem_iUnion.mp hmem
    have horb : (MulAction.orbitRel Gk (Fin k → ℕ → Bool)) ξ₁ ξ₂ := by
      rwa [Descriptive.orbitRel_pi_bitFlip_eq_eZeroPow (Fin k)]
    obtain ⟨δ, hδ⟩ := MulAction.mem_orbit_iff.mp ((MulAction.orbitRel Gk _).symm horb)
    obtain ⟨m, hm⟩ := he_surj (e n * δ⁻¹)
    exact mem_iUnion.mpr ⟨m, by change e m • ξ₂ ∈ Ck; rwa [hm, ← hδ, mul_smul, inv_smul_smul]⟩
  let y₀ : Y := Classical.arbitrary Y
  have hex : ∀ ξ ∈ Ck_sat, ∃ n : ℕ, e n • ξ ∈ Ck := fun _ hξ ↦ mem_iUnion.mp hξ
  let h' : (Fin k → ℕ → Bool) → Y := fun ξ ↦
    if hξ : ξ ∈ Ck_sat then h ⟨e (Nat.find (hex ξ hξ)) • ξ, Nat.find_spec (hex ξ hξ)⟩ else y₀
  have hh'_eq : ∀ (ξ : Fin k → ℕ → Bool) (hξ : ξ ∈ Ck_sat) (n : ℕ),
      (∀ m < n, e m • ξ ∉ Ck) → (hn : e n • ξ ∈ Ck) → h' ξ = h ⟨e n • ξ, hn⟩ := by
    intro ξ hξ n hmin hn
    have hfind : Nat.find (hex ξ hξ) = n :=
      le_antisymm (Nat.find_le hn) (not_lt.mp fun hlt ↦ hmin _ hlt (Nat.find_spec (hex ξ hξ)))
    simp only [h', hξ, ↓reduceDIte]
    exact congrArg h (Subtype.ext (by dsimp only; rw [hfind]))
  have hh'_meas : Measurable h' := by
    intro T hT
    let A : ℕ → Set (Fin k → ℕ → Bool) := fun n ↦ S n \ ⋃ m < n, S m
    have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
      (hS_meas n).diff (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun _ ↦ hS_meas m)
    let f_n : ∀ n : ℕ, S n → Y := fun n p ↦ h ⟨e n • p.1, p.2⟩
    have hf_n_meas : ∀ n : ℕ, Measurable (f_n n) := fun n ↦
      hh.measurable.comp
        (((continuous_const_smul (e n)).measurable.comp measurable_subtype_coe).subtype_mk)
    have hpre_eq : h' ⁻¹' T =
        (⋃ n : ℕ, Subtype.val '' ((Subtype.val ⁻¹' A n) ∩ (f_n n ⁻¹' T))) ∪
          (Ck_satᶜ ∩ {ξ | y₀ ∈ T}) := by
      ext ξ
      simp only [mem_preimage, mem_union, mem_iUnion, mem_image, mem_inter_iff,
        mem_compl_iff, mem_ofPred_eq]
      refine ⟨fun hξT ↦ ?_, ?_⟩
      · by_cases hsat : ξ ∈ Ck_sat
        · refine Or.inl ⟨Nat.find (hex ξ hsat), ⟨ξ, Nat.find_spec (hex ξ hsat)⟩,
            ⟨⟨Nat.find_spec (hex ξ hsat), fun hlt ↦ ?_⟩, ?_⟩, rfl⟩
          · obtain ⟨m, hm⟩ := mem_iUnion.mp hlt
            obtain ⟨hm_lt, hmS⟩ := mem_iUnion.mp hm
            exact Nat.find_min (hex ξ hsat) hm_lt hmS
          · simpa only [f_n, h', hsat, ↓reduceDIte] using hξT
        · exact Or.inr ⟨hsat, by simpa only [h', hsat, ↓reduceDIte] using hξT⟩
      · rintro (⟨n, ⟨ξ', hξ'S⟩, ⟨⟨-, hmin⟩, hT'⟩, rfl⟩ | ⟨hsat, hy₀⟩)
        · have hmin' : ∀ m < n, e m • ξ' ∉ Ck := fun m hlt hmC ↦
            hmin (mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hlt, hmC⟩⟩)
          rwa [hh'_eq ξ' (mem_iUnion.mpr ⟨n, hξ'S⟩) n hmin' hξ'S]
        · simpa only [h', hsat, ↓reduceDIte]
    rw [hpre_eq]
    refine (MeasurableSet.iUnion fun n ↦ ?_).union (hsat_meas.compl.inter (MeasurableSet.const _))
    exact (MeasurableEmbedding.subtype_coe (hS_meas n)).measurableSet_image.mpr
      ((measurable_subtype_coe (hA_meas n)).inter (hf_n_meas n hT))
  have hh'_rel : ∀ ⦃ξ₁ ξ₂ : Fin k → ℕ → Bool⦄,
      Descriptive.eZeroFin k ξ₁ ξ₂ → E (h' ξ₁) (h' ξ₂) := by
    intro ξ₁ ξ₂ hξ
    by_cases hsat₁ : ξ₁ ∈ Ck_sat
    · have hsat₂ : ξ₂ ∈ Ck_sat := (hsat_inv hξ).mp hsat₁
      simp only [h', hsat₁, hsat₂, ↓reduceDIte]
      let n₁ := Nat.find (hex ξ₁ hsat₁); let n₂ := Nat.find (hex ξ₂ hsat₂)
      have horb₁ : (MulAction.orbitRel Gk (Fin k → ℕ → Bool)) (e n₁ • ξ₁) ξ₁ :=
        MulAction.mem_orbit ξ₁ (e n₁)
      have horb₂ : (MulAction.orbitRel Gk (Fin k → ℕ → Bool)) (e n₂ • ξ₂) ξ₂ :=
        MulAction.mem_orbit ξ₂ (e n₂)
      rw [Descriptive.orbitRel_pi_bitFlip_eq_eZeroPow (Fin k)] at horb₁ horb₂
      exact hh.map_rel ((Descriptive.eZeroFin k).trans horb₁
        ((Descriptive.eZeroFin k).trans hξ ((Descriptive.eZeroFin k).symm horb₂)))
    · have hsat₂ : ξ₂ ∉ Ck_sat := mt (hsat_inv hξ).mpr hsat₁
      simp only [h', hsat₁, hsat₂, ↓reduceDIte]; exact E.refl y₀
  refine ⟨h', ⟨hh'_meas, hh'_rel⟩, fun ξ hξ ↦ ?_⟩
  have hsat : ξ ∈ Ck_sat := mem_iUnion.mpr ⟨0, by simpa [S, e] using hξ⟩
  have he0 : e 0 • ξ ∈ Ck := by simpa [e] using hξ
  rw [hh'_eq ξ hsat 0 (fun m hm ↦ (Nat.not_lt_zero m hm).elim) he0]
  exact congrArg h (Subtype.ext (one_smul _ ξ))

/-- **Global homomorphism form of `main_dichotomy`**: when `E` does not Borel-reduce
`Descriptive.eZeroNat`, every Borel homomorphism `f : (ℕ → ℕ → Bool) → Y` factors on a comeager
set `C` through `Descriptive.eZeroProj k` via a globally defined Borel homomorphism
`h : (Fin k → ℕ → Bool) → Y` from `Descriptive.eZeroFin k` to `E`. -/
theorem main_dichotomy_global_hom
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid Y} (hE : MeasureTheory.AnalyticSet {p : Y × Y | E p.1 p.2}) :
    Descriptive.eZeroNat.BorelReducible E ∨
      ∀ ⦃f : (ℕ → ℕ → Bool) → Y⦄, Descriptive.eZeroNat.IsBorelHom E f →
        ∃ (k : ℕ) (C : Set (ℕ → ℕ → Bool)) (h : (Fin k → ℕ → Bool) → Y),
          C ∈ residual (ℕ → ℕ → Bool) ∧
          (Descriptive.eZeroFin k).IsBorelHom E h ∧
          ∀ x ∈ C, E (h (Descriptive.eZeroProj k x)) (f x) := by
  refine (main_dichotomy hE).imp_right fun hall f hf ↦ ?_
  have : Nonempty Y := ⟨f (fun _ _ ↦ false)⟩
  obtain ⟨k, Ck, C, hCk_meas, _, hC_res, hC_proj, h, hh_hom, hfactor⟩ := hall hf
  obtain ⟨h', hh'_hom, hh'_eq⟩ := exists_extend_borelHom_eZeroFin hCk_meas hh_hom
  refine ⟨k, C, h', hC_res, hh'_hom, fun x hx ↦ ?_⟩
  rw [hh'_eq (Descriptive.eZeroProj k x) (hC_proj x hx)]
  exact hfactor x hx (hC_proj x hx)

/-- Direct recovery of `main_dichotomy_reformulated` from `main_dichotomy` applied to the
identity map `id : (ℕ → ℕ → Bool) → (ℕ → ℕ → Bool)`. -/
theorem main_dichotomy_reformulated_of_main_dichotomy
    {E : Setoid (ℕ → ℕ → Bool)} (hExt : Descriptive.eZeroNat ≤ E)
    (hdich : Descriptive.eZeroNat.BorelReducible E ∨
      ∀ ⦃f : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool⦄, Descriptive.eZeroNat.IsBorelHom E f →
        ∃ (k : ℕ) (Ck : Set (Fin k → ℕ → Bool)) (C : Set (ℕ → ℕ → Bool)),
          MeasurableSet Ck ∧ Ck ∈ residual (Fin k → ℕ → Bool) ∧ C ∈ residual (ℕ → ℕ → Bool) ∧
          (∀ x ∈ C, Descriptive.eZeroProj k x ∈ Ck) ∧
          ∃ h : Ck → ℕ → ℕ → Bool, ((Descriptive.eZeroFin k).comap Subtype.val).IsBorelHom E h ∧
            ∀ x ∈ C, ∀ hx : Descriptive.eZeroProj k x ∈ Ck,
              E (h ⟨Descriptive.eZeroProj k x, hx⟩) (f x)) :
    Descriptive.eZeroNat.BorelReducible E ∨
      ∃ (k : ℕ) (C : Set (ℕ → ℕ → Bool)), C ∈ residual (ℕ → ℕ → Bool) ∧
        ∀ x ∈ C, ∀ y ∈ C,
          Descriptive.eZeroFin k (Descriptive.eZeroProj k x) (Descriptive.eZeroProj k y) →
          E x y := by
  refine hdich.imp_right fun hall ↦ ?_
  have hid : Descriptive.eZeroNat.IsBorelHom E id :=
    Setoid.isBorelHom_iff_measurable_and_le_comap.mpr ⟨measurable_id, hExt⟩
  obtain ⟨k, _, C, _, _, hC_res, hC_proj, h, hh_hom, hfactor⟩ := hall hid
  refine ⟨k, C, hC_res, fun x hx y hy hxy ↦ ?_⟩
  exact E.trans (E.symm (hfactor x hx (hC_proj x hx)))
    (E.trans (hh_hom.map_rel hxy) (hfactor y hy (hC_proj y hy)))

end MainDichotomy

/-! ### 3. Primeness and regularity of $E_0^{\mathbb{N}}$ -/

section EZeroNatPrime

/-- **Analytic primeness dichotomy for $E_0^{\mathbb{N}}$**: for every analytic equivalence
relation `E` on a Polish Borel space `Y`, either `Descriptive.eZeroNat` Borel-reduces to `E`, or
`Descriptive.eZeroNat` is prime to `E`. -/
theorem eZeroNat_dichotomy_prime_to
    {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {E : Setoid Y} (hE : MeasureTheory.AnalyticSet {p : Y × Y | E p.1 p.2}) :
    Descriptive.eZeroNat.BorelReducible E ∨ Descriptive.eZeroNat.IsPrimeTo E := by
  refine (main_dichotomy hE).imp_right fun hall f hf ↦ ?_
  obtain ⟨k, Ck, C, _, _, hC_res, hC_proj, h, _, hfactor⟩ := hall hf
  have : PolishSpace (ℕ → ℕ → Bool) := polishSpace_pi_cantor ℕ
  have : PolishSpace (Fin k → ℕ → Bool) := polishSpace_pi_cantor (Fin k)
  have hKU := TauCeti.eventually_eventually_left_of_mem_residual
    (tendsto_residual_of_isOpenMap (splitAtHomeomorph k).continuous
      (splitAtHomeomorph k).isOpenMap hC_res)
  obtain ⟨a₀, ha₀⟩ := (dense_of_mem_residual hKU).nonempty
  let C_a₀ : Set (ℕ → ℕ → Bool) := {b : ℕ → ℕ → Bool | splitAt k a₀ b ∈ C}
  have hC_a₀_res : C_a₀ ∈ residual (ℕ → ℕ → Bool) :=
    mem_of_superset ha₀ fun b hb ↦ by simpa [C_a₀, splitAtHomeomorph_apply] using hb
  obtain ⟨b₀, hb₀⟩ := (dense_of_mem_residual hC_a₀_res).nonempty
  let x₀ : ℕ → ℕ → Bool := splitAt k a₀ b₀
  have hx₀_proj : Descriptive.eZeroProj k x₀ = a₀ := eZeroProj_splitAt k a₀ b₀
  have hfiber : ∀ b ∈ C_a₀, E (f (splitAt k a₀ b)) (f x₀) := fun b hb ↦ by
    have hxb_proj : Descriptive.eZeroProj k (splitAt k a₀ b) = a₀ := eZeroProj_splitAt k a₀ b
    have ha₀_mem : a₀ ∈ Ck := hx₀_proj ▸ hC_proj x₀ hb₀
    have h1 := hfactor (splitAt k a₀ b) hb (hxb_proj.symm ▸ ha₀_mem)
    have h2 := hfactor x₀ hb₀ (hx₀_proj.symm ▸ ha₀_mem)
    have hEq_sub : (⟨Descriptive.eZeroProj k (splitAt k a₀ b), hxb_proj.symm ▸ ha₀_mem⟩ : Ck) =
        ⟨Descriptive.eZeroProj k x₀, hx₀_proj.symm ▸ ha₀_mem⟩ :=
      Subtype.ext (hxb_proj.trans hx₀_proj.symm)
    rw [hEq_sub] at h1
    exact E.trans (E.symm h1) h2
  refine ⟨f x₀, (borelReducible_eZeroNat_subtype_of_mem_residual hC_a₀_res).trans ?_⟩
  let s : C_a₀ → {x : ℕ → ℕ → Bool | E (f x) (f x₀)} := fun b ↦ ⟨splitAt k a₀ b.1, hfiber b.1 b.2⟩
  have hs_meas : Measurable s := ((continuous_splitAt k).measurable.comp
    (measurable_const.prodMk measurable_subtype_coe)).subtype_mk
  refine Setoid.borelReducible_iff.mpr ⟨s, hs_meas, fun b₁ b₂ ↦ ⟨fun h n ↦ ?_, fun h n ↦ ?_⟩⟩
  · dsimp only [s]
    by_cases hn : n < k
    · rw [splitAt_lt _ _ hn, splitAt_lt _ _ hn]
    · rw [splitAt_of_not_lt _ _ hn, splitAt_of_not_lt _ _ hn]; exact h (n - k)
  · have hkn := h (k + n); dsimp only [s] at hkn; rwa [splitAt_add, splitAt_add] at hkn

/-- `Descriptive.eZeroNat` ($E_0^{\mathbb{N}}$) is prime among Borel equivalence relations
(`Setoid.IsPrimeBorel`). -/
theorem isPrimeBorel_eZeroNat : Descriptive.eZeroNat.IsPrimeBorel := by
  intro Y _ _ _ _ F hF
  exact eZeroNat_dichotomy_prime_to hF.measurableSet_setOf.analyticSet

/-- `Descriptive.eZeroNat` ($E_0^{\mathbb{N}}$) is regular among Borel equivalence relations
(`Setoid.IsRegularBorel`). -/
theorem isRegularBorel_eZeroNat : Descriptive.eZeroNat.IsRegularBorel :=
  isPrimeBorel_eZeroNat.isRegularBorel

end EZeroNatPrime

/-! ### 4. Branch non-vacuity witnesses -/

section BranchWitnesses

/-- Positive witness for the reducibility branch of `main_dichotomy`: `Descriptive.eZeroNat` has
analytic graph, Borel-reduces itself, and fails the factorization branch on `id`. -/
theorem witness_main_dichotomy_reducible :
    MeasureTheory.AnalyticSet
        {p : (ℕ → ℕ → Bool) × (ℕ → ℕ → Bool) | Descriptive.eZeroNat p.1 p.2} ∧
      Descriptive.eZeroNat.BorelReducible Descriptive.eZeroNat ∧
      ¬ (∀ ⦃f : (ℕ → ℕ → Bool) → ℕ → ℕ → Bool⦄,
          Descriptive.eZeroNat.IsBorelHom Descriptive.eZeroNat f →
            ∃ (k : ℕ) (Ck : Set (Fin k → ℕ → Bool)) (C : Set (ℕ → ℕ → Bool)),
              MeasurableSet Ck ∧ Ck ∈ residual (Fin k → ℕ → Bool) ∧ C ∈ residual (ℕ → ℕ → Bool) ∧
              (∀ x ∈ C, Descriptive.eZeroProj k x ∈ Ck) ∧
              ∃ h : Ck → ℕ → ℕ → Bool,
                ((Descriptive.eZeroFin k).comap Subtype.val).IsBorelHom Descriptive.eZeroNat h ∧
                ∀ x ∈ C, ∀ hx : Descriptive.eZeroProj k x ∈ Ck,
                  Descriptive.eZeroNat (h ⟨Descriptive.eZeroProj k x, hx⟩) (f x)) := by
  refine ⟨Descriptive.analyticSet_eZeroNat, .rfl, fun hall ↦ ?_⟩
  obtain ⟨k, _, C, _, _, hC_res, hC_proj, h, hh_hom, hfactor⟩ :=
    hall (Setoid.isBorelHom_id Descriptive.eZeroNat)
  obtain ⟨r, hr_meas, hr_rel⟩ :=
    Setoid.borelReducible_iff.mp (borelReducible_eZeroNat_subtype_of_mem_residual hC_res)
  refine Descriptive.not_borelReducible_eZeroNat_eZeroFin k
    (Setoid.borelReducible_iff.mpr
      ⟨fun x ↦ Descriptive.eZeroProj k (r x).1,
       (Descriptive.measurable_eZeroProj k).comp (measurable_subtype_coe.comp hr_meas),
       fun x y ↦ ?_⟩)
  refine ⟨fun hxy ↦ (Descriptive.isBorelHom_eZeroProj k).map_rel ((hr_rel x y).mp hxy), fun hproj ↦
    (hr_rel x y).mpr ?_⟩
  have hrx := hfactor (r x).1 (r x).2 (hC_proj (r x).1 (r x).2)
  have hry := hfactor (r y).1 (r y).2 (hC_proj (r y).1 (r y).2)
  exact Descriptive.eZeroNat.trans (Descriptive.eZeroNat.symm hrx)
    (Descriptive.eZeroNat.trans (hh_hom.map_rel hproj) hry)

/-- Positive witness for the factorization and relative-primeness branch of `main_dichotomy` and
`eZeroNat_dichotomy_prime_to` on `TauCeti.eZero`: `TauCeti.eZero` has analytic graph, does not
Borel-reduce `Descriptive.eZeroNat`, is a target to which `Descriptive.eZeroNat` is prime, and
`x ↦ x 0` factors through `k = 1`. -/
theorem witness_main_dichotomy_eZero :
    MeasureTheory.AnalyticSet {p : (ℕ → Bool) × (ℕ → Bool) | TauCeti.eZero p.1 p.2} ∧
      ¬ Descriptive.eZeroNat.BorelReducible TauCeti.eZero ∧
      Descriptive.eZeroNat.IsPrimeTo TauCeti.eZero ∧
      (Descriptive.eZeroNat.IsBorelHom TauCeti.eZero (fun x ↦ x 0) ∧
        ((Descriptive.eZeroFin 1).comap Subtype.val).IsBorelHom TauCeti.eZero
          (fun a : (univ : Set (Fin 1 → ℕ → Bool)) ↦ a.1 0) ∧
        ∀ x : ℕ → ℕ → Bool, ∀ hx : Descriptive.eZeroProj 1 x ∈ (univ : Set (Fin 1 → ℕ → Bool)),
          TauCeti.eZero ((fun a : (univ : Set (Fin 1 → ℕ → Bool)) ↦ a.1 0)
            ⟨Descriptive.eZeroProj 1 x, hx⟩) (x 0)) := by
  have hAn : MeasureTheory.AnalyticSet {p : (ℕ → Bool) × (ℕ → Bool) | TauCeti.eZero p.1 p.2} :=
    TauCeti.measurableSet_eZero.analyticSet
  have hnot := Descriptive.not_borelReducible_eZeroNat_eZero
  refine ⟨hAn, hnot, (eZeroNat_dichotomy_prime_to hAn).resolve_left hnot,
    ⟨measurable_pi_apply 0, fun _ _ h ↦ h 0⟩,
    ⟨(measurable_pi_apply (0 : Fin 1)).comp measurable_subtype_coe, fun _ _ h ↦ h 0⟩,
    fun x _ ↦ TauCeti.eZero.refl (x 0)⟩

/-- Positive witness for the factorization and relative-primeness branch of `main_dichotomy` and
`eZeroNat_dichotomy_prime_to` on `Descriptive.eZeroFin 2`: `Descriptive.eZeroFin 2` has analytic
graph, does not Borel-reduce `Descriptive.eZeroNat`, `Descriptive.eZeroNat` is prime to
`Descriptive.eZeroFin 2`, and `Descriptive.eZeroProj 2` factors globally through `k = 2`. -/
theorem witness_main_dichotomy_eZeroFin_two :
    MeasureTheory.AnalyticSet
        {p : (Fin 2 → ℕ → Bool) × (Fin 2 → ℕ → Bool) | Descriptive.eZeroFin 2 p.1 p.2} ∧
      ¬ Descriptive.eZeroNat.BorelReducible (Descriptive.eZeroFin 2) ∧
      Descriptive.eZeroNat.IsPrimeTo (Descriptive.eZeroFin 2) ∧
      (Descriptive.eZeroNat.IsBorelHom (Descriptive.eZeroFin 2) (Descriptive.eZeroProj 2) ∧
        ((Descriptive.eZeroFin 2).comap Subtype.val).IsBorelHom (Descriptive.eZeroFin 2)
          (Subtype.val : ↥(univ : Set (Fin 2 → ℕ → Bool)) → Fin 2 → ℕ → Bool) ∧
        ∀ x : ℕ → ℕ → Bool, ∀ hx : Descriptive.eZeroProj 2 x ∈ (univ : Set (Fin 2 → ℕ → Bool)),
          Descriptive.eZeroFin 2 (Subtype.val ⟨Descriptive.eZeroProj 2 x, hx⟩)
            (Descriptive.eZeroProj 2 x)) := by
  have : PolishSpace (Fin 2 → ℕ → Bool) := polishSpace_pi_cantor (Fin 2)
  have hAn : MeasureTheory.AnalyticSet
      {p : (Fin 2 → ℕ → Bool) × (Fin 2 → ℕ → Bool) | Descriptive.eZeroFin 2 p.1 p.2} :=
    (Descriptive.isBorel_eZeroFin 2).measurableSet_setOf.analyticSet
  have hnot := Descriptive.not_borelReducible_eZeroNat_eZeroFin 2
  refine ⟨hAn, hnot, (eZeroNat_dichotomy_prime_to hAn).resolve_left hnot,
    Descriptive.isBorelHom_eZeroProj 2,
    ⟨measurable_subtype_coe, fun _ _ h ↦ h⟩,
    fun x _ ↦ (Descriptive.eZeroFin 2).refl _⟩

end BranchWitnesses

end Papers.arxiv_2408_01261
