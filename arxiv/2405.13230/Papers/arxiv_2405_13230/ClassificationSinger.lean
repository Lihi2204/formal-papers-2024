module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dean Crnković, Maarten De Boeck, Francesco
   Pavese, Andrea Švob, "q-Analogs of divisible design graphs and Deza graphs",
   arXiv:2405.13230, https://arxiv.org/abs/2405.13230v3, DOI:
   https://doi.org/10.1016/j.jcta.2025.106047. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13230.Case2SingerEquiv
public import Papers.arxiv_2405_13230.ClassificationHexagon

/-!
# Case 2 Singer Classification and Full $(6, 2, 1, 0; 2)$ Classification

Formalizes Case 2 (`projEquiv_singerDezaGraph1_of_case2`) and the full classification proposition
for $(6, 2, 1, 0; 2)$ $q$-Deza graphs (`classification_six_two_one_zero`, `main.tex:675–684`) of
Crnković, De Boeck, Pavese, and Švob (`arXiv:2405.13230`), under standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`).
-/

public section

namespace Papers.arxiv_2405_13230

open PaperLib.SubspaceGraph

section Case2Reduction

private lemma exists_linearEquiv_to_h0Sub {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6) {H : Submodule (ZMod 2) W}
    (hH : Module.finrank (ZMod 2) H = 5) :
    ∃ ψ : W ≃ₗ[ZMod 2] (Fin 6 → ZMod 2), H.map ψ.toLinearMap = h0Sub := by
  have : FiniteDimensional (ZMod 2) W := Module.finite_of_finrank_pos (by omega)
  have hlt : H < (⊤ : Submodule (ZMod 2) W) := lt_of_le_of_ne le_top fun h ↦ by
    have h1 := congrArg (fun S : Submodule (ZMod 2) W ↦ Module.finrank (ZMod 2) S) h
    rw [hH, finrank_top, hW] at h1; omega
  obtain ⟨w, -, hwH⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt)
  have hbH : Module.Basis (Fin 5) (ZMod 2) H :=
    Module.finBasisOfFinrankEq (ZMod 2) H hH
  let v : Fin 6 → W := Fin.snoc (fun i : Fin 5 ↦ (hbH i : W)) w
  have hv_li : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum i
    rw [Fin.sum_univ_castSucc] at hsum
    have hsum' : (∑ j : Fin 5, c j.castSucc • (hbH j : W)) + c 5 • w = 0 := by
      simpa [v, Fin.snoc] using hsum
    have hmemH : (∑ j : Fin 5, c j.castSucc • (hbH j : W)) ∈ H :=
      H.sum_mem fun j _ ↦ H.smul_mem _ (hbH j).2
    have hcw : c 5 • w ∈ H := by
      have h1 : c 5 • w = - ∑ j : Fin 5, c j.castSucc • (hbH j : W) :=
        eq_neg_of_add_eq_zero_right hsum'
      rw [h1]; exact H.neg_mem hmemH
    have hc5 : c 5 = 0 := by
      rcases zmod_two_eq_zero_or_one (c 5) with h0 | h1
      · exact h0
      · exact absurd (by simpa [h1] using hcw) hwH
    have hzero : (∑ j : Fin 5, c j.castSucc • hbH j) = (0 : H) := Subtype.ext (by
      simpa [hc5] using hsum')
    have hcj : ∀ j : Fin 5, c j.castSucc = 0 :=
      (Fintype.linearIndependent_iff.mp hbH.linearIndependent) _ hzero
    exact Fin.lastCases hc5 hcj i
  let B : Module.Basis (Fin 6) (ZMod 2) W :=
    basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, hW])
  let ψ : W ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) := B.equivFun
  have hB (j : Fin 6) : B j = v j := congrFun (coe_basisOfLinearIndependentOfCardEqFinrank _ _) j
  have hψ_v (j : Fin 6) : ψ (v j) = Pi.single j 1 := by
    rw [← hB j]; ext k; simp [ψ, B.equivFun_self, Pi.single_apply, eq_comm]
  refine ⟨ψ, Submodule.eq_of_le_of_finrank_eq ?_ (by
    rw [LinearEquiv.finrank_map_eq, hH, finrank_h0Sub])⟩
  rintro _ ⟨x, hxH, rfl⟩
  have hx_eq : (⟨x, hxH⟩ : H) = ∑ j : Fin 5, (hbH.repr ⟨x, hxH⟩ j) • hbH j :=
    (hbH.sum_repr ⟨x, hxH⟩).symm
  have hxW : x = ∑ j : Fin 5, (hbH.repr ⟨x, hxH⟩ j) • (hbH j : W) :=
    congrArg Subtype.val hx_eq
  rw [hxW, LinearEquiv.coe_coe, map_sum, mem_h0Sub_iff, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hj5 : (5 : Fin 6) ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  have hsnoc : v j.castSucc = (hbH j : W) := Fin.snoc_castSucc _ _ j
  rw [map_smul, Pi.smul_apply, smul_eq_mul, ← hsnoc, hψ_v j.castSucc, Pi.single_apply,
    ite_eq_right hj5, mul_zero]

private lemma comapLines_map_equiv {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    {E : Set (Submodule (ZMod 2) W)} {H : Submodule (ZMod 2) W}
    (ψ : W ≃ₗ[ZMod 2] (Fin 6 → ZMod 2)) (hH : H.map ψ.toLinearMap = h0Sub) :
    ProjEquiv (comapLines H E) (comapLines h0Sub ((Submodule.map ψ.toLinearMap) '' E)) := by
  let θ : H ≃ₗ[ZMod 2] h0Sub := (Submodule.equivMapOfInjective ψ.toLinearMap ψ.injective H).trans
    (LinearEquiv.ofEq (H.map ψ.toLinearMap) h0Sub hH)
  refine projEquiv_iff.mpr ⟨θ, ?_⟩
  ext e
  simp only [Set.mem_image, mem_comapLines_iff]
  have hcomm : ∀ u : Submodule (ZMod 2) H,
      (u.map θ.toLinearMap).map h0Sub.subtype = (u.map H.subtype).map ψ.toLinearMap := fun u ↦ by
    ext z
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.coe_subtype]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y.1, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨θ y, ⟨y, hy, rfl⟩, rfl⟩
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [hcomm u]
    exact ⟨u.map H.subtype, hu, rfl⟩
  · intro he
    obtain ⟨w, hwE, hw_eq⟩ := he
    have hw_le : w ≤ H := by
      have hm : w.map ψ.toLinearMap ≤ h0Sub := hw_eq ▸ Submodule.map_subtype_le h0Sub e
      intro x hx
      have hm' : ψ x ∈ H.map ψ.toLinearMap := hH ▸ hm (Submodule.mem_map_of_mem hx)
      obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hm'
      exact ψ.injective hyx ▸ hy
    refine ⟨w.comap H.subtype, ?_, ?_⟩
    · rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hw_le]
    · apply Submodule.map_injective_of_injective h0Sub.injective_subtype
      rw [hcomm, Submodule.map_comap_subtype, inf_eq_right.mpr hw_le, hw_eq]

private lemma hyperplaneLines_map_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {E : Set (Submodule (ZMod 2) V)} {H : Submodule (ZMod 2) V}
    (g : V ≃ₗ[ZMod 2] V) :
    hyperplaneLines ((Submodule.map g.toLinearMap) '' E) (H.map g.toLinearMap) =
      (Submodule.map g.toLinearMap) '' hyperplaneLines E H := by
  ext e
  simp only [mem_hyperplaneLines_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨e₀, he₀, rfl⟩, hle⟩
    refine ⟨e₀, ⟨he₀, fun x hx ↦ ?_⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle (Submodule.mem_map_of_mem hx)
    exact g.injective hyx ▸ hy
  · rintro ⟨e₀, ⟨he₀, hle⟩, rfl⟩
    exact ⟨⟨e₀, he₀, rfl⟩, Submodule.map_mono hle⟩

private lemma not_subset_nhdSubspace_of_r1Sub6_in_hyperplane
    {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))} (hE : IsQDeza E 2 1 0)
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hH : Module.finrank (ZMod 2) H = 5)
    (hS : sigma0Sub ≤ H) (_hH0_ne : H ≠ h0Sub) :
    ∀ P ∈ hyperplaneSpecialPts hE.isRegular H,
      ¬ hyperplaneSpecialPts hE.isRegular H ⊆
          {Q : Vertex (ZMod 2) (Fin 6 → ZMod 2) | Q.1 ≤ hE.isRegular.nhdSubspace P} := by
  have h6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := Module.finrank_fin_fun (ZMod 2)
  have hsp0 : hyperplaneSpecialPts hE.isRegular h0Sub = badex6Q :=
    hyperplaneSpecialPts_h0Sub_eq_badex6Q hE hH0
  have hQ1_nh0 : ptQ1_6 ∉ hyperplaneSpecialPts hE.isRegular h0Sub := by
    rw [hsp0]; intro h
    have hmem : vec6Equiv.symm 10 ∈ sigma0Sub := by rw [mem_sigma0Sub_iff]; decide
    have hq : ptQ1_6 ∈ ({ptR6} : Set _) := badex6Q_inter_sigma0Sub ▸
      ⟨h, coe_ptQ1_6 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)⟩
    exact ptR6_ne_ptQ1_6 (Set.mem_singleton_iff.mp hq).symm
  have hQ2_nh0 : ptQ2_6 ∉ hyperplaneSpecialPts hE.isRegular h0Sub := by
    rw [hsp0]; intro h
    have hmem : vec6Equiv.symm 14 ∈ sigma0Sub := by rw [mem_sigma0Sub_iff]; decide
    have hq : ptQ2_6 ∈ ({ptR6} : Set _) := badex6Q_inter_sigma0Sub ▸
      ⟨h, coe_ptQ2_6 ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem)⟩
    exact ptR6_ne_ptQ2_6 (Set.mem_singleton_iff.mp hq).symm
  have hr_S : r1Sub6 ≤ sigma0Sub := by
    rw [r1Sub6_eq_map_r1Sub5, sigma0Sub_eq_map_badexSolid1]
    exact Submodule.map_mono (badexLines_inter_badexSolid1.symm.subset rfl).2
  have hr_E : r1Sub6 ∈ E := (mem_hyperplaneLines_iff.mp (hH0 ▸ r1Sub6_mem_badex6Lines)).1
  have hr_sp_H : {e ∈ hyperplaneLines E H | e ≤ sigma0Sub} = {r1Sub6} := by
    ext e
    simp only [Set.mem_ofPred_eq, mem_hyperplaneLines_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨heE, _⟩, heS⟩ ↦ ?_, fun h ↦ h ▸ ⟨⟨hr_E, hr_S.trans hS⟩, hr_S⟩⟩
    have he0 : e ∈ ({r1Sub6} : Set _) := badex6Lines_inter_sigma0Sub ▸
      ⟨hH0 ▸ mem_hyperplaneLines_iff.mpr ⟨heE, heS.trans (sigma0Sub_def ▸ inf_le_left)⟩, heS⟩
    exact Set.mem_singleton_iff.mp he0
  have hsp_S_eq : ({P ∈ hyperplaneSpecialPts hE.isRegular H | P.1 ≤ sigma0Sub}).ncard = 1 := by
    rw [ncard_hyperplaneSpecialPts_le_solid_eq h6 hE hH hS finrank_sigma0Sub, hr_sp_H,
      Set.ncard_singleton]
  intro P hP hsub
  have hSH_eq : hyperplaneSpecialPts hE.isRegular H =
      {Q : Vertex (ZMod 2) (Fin 6 → ZMod 2) | Q.1 ≤ hE.isRegular.nhdSubspace P} :=
    hyperplaneSpecialPts_eq_nhdSubspace_of_subset h6 hE hH hsub
  have hinf_S : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ sigma0Sub) = 2 := by
    have : FiniteDimensional (ZMod 2) (Fin 6 → ZMod 2) := inferInstance
    have hid := Submodule.finrank_sup_add_finrank_inf_eq (hE.isRegular.nhdSubspace P) sigma0Sub
    have hsup_le : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊔ sigma0Sub) ≤ 5 :=
      (Submodule.finrank_mono (sup_le (mem_hyperplaneSpecialPts_iff.mp hP) hS)).trans_eq hH
    have hpi3 : Module.finrank (ZMod 2) (hE.isRegular.nhdSubspace P) = 3 :=
      hE.isRegular.finrank_nhdSubspace P
    have hlt3 : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ sigma0Sub) < 3 := by
      by_contra hge
      have hle_inf : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ sigma0Sub) ≤ 3 :=
        (Submodule.finrank_mono inf_le_left).trans_eq hpi3
      have hpi_le_sig : hE.isRegular.nhdSubspace P ≤ sigma0Sub := by
        have heq := Submodule.eq_of_le_of_finrank_eq
          (inf_le_left : hE.isRegular.nhdSubspace P ⊓ sigma0Sub ≤ hE.isRegular.nhdSubspace P)
          (by omega)
        exact heq ▸ inf_le_right
      have h7_le : 7 ≤ ({Q ∈ hyperplaneSpecialPts hE.isRegular H | Q.1 ≤ sigma0Sub}).ncard := by
        have hsub' : hyperplaneSpecialPts hE.isRegular H ⊆
            {Q ∈ hyperplaneSpecialPts hE.isRegular H | Q.1 ≤ sigma0Sub} := fun Q hQ ↦ by
          have hq' := hQ
          rw [hSH_eq] at hq'
          exact ⟨hQ, hq'.trans hpi_le_sig⟩
        rw [← ncard_hyperplaneSpecialPts h6 hE hH]
        exact Set.ncard_le_ncard hsub' (Set.toFinite _)
      rw [hsp_S_eq] at h7_le; omega
    rw [hpi3, finrank_sigma0Sub] at hid; omega
  have hnc_inf : ({Q : Vertex (ZMod 2) (Fin 6 → ZMod 2) |
      Q.1 ≤ hE.isRegular.nhdSubspace P ⊓ sigma0Sub}).ncard = 3 := by
    have : FiniteDimensional (ZMod 2) (Fin 6 → ZMod 2) := inferInstance
    rw [ncard_vertex_le, ZMod.card, hinf_S, qBinom_two_one_nat]
  have heq_set : {Q ∈ hyperplaneSpecialPts hE.isRegular H | Q.1 ≤ sigma0Sub} =
      {Q : Vertex (ZMod 2) (Fin 6 → ZMod 2) | Q.1 ≤ hE.isRegular.nhdSubspace P ⊓ sigma0Sub} := by
    ext Q
    simp only [Set.mem_ofPred_eq, le_inf_iff, hSH_eq]
  rw [heq_set, hnc_inf] at hsp_S_eq
  omega

private lemma specialPts_r1Sub6_partition
    {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))} (hE : IsQDeza E 2 1 0)
    (hH0 : hyperplaneLines E h0Sub = badex6Lines) :
    (ptQ1_6 ∈ hyperplaneSpecialPts hE.isRegular h1Sub ∧
      ptQ2_6 ∈ hyperplaneSpecialPts hE.isRegular h2Sub) ∨
    (ptQ2_6 ∈ hyperplaneSpecialPts hE.isRegular h1Sub ∧
      ptQ1_6 ∈ hyperplaneSpecialPts hE.isRegular h2Sub) := by
  have h6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := Module.finrank_fin_fun (ZMod 2)
  have hr_E : r1Sub6 ∈ E := (mem_hyperplaneLines_iff.mp (hH0 ▸ r1Sub6_mem_badex6Lines)).1
  have hr_sig : r1Sub6 ≤ sigma0Sub := by
    rw [r1Sub6_eq_map_r1Sub5, sigma0Sub_eq_map_badexSolid1]
    exact Submodule.map_mono (badexLines_inter_badexSolid1.symm.subset rfl).2
  have hS00 : sigma0Sub ≤ h0Sub := sigma0Sub_def ▸ inf_le_left
  have hS01 : sigma0Sub ≤ h1Sub := sigma0Sub_def ▸ inf_le_right
  have hS02 : sigma0Sub ≤ h2Sub := h0Sub_inf_h2Sub ▸ inf_le_right
  have hr_sp0 : {e ∈ hyperplaneLines E h0Sub | e ≤ sigma0Sub} = {r1Sub6} := by
    rw [hH0]; exact badex6Lines_inter_sigma0Sub
  have hpts_r1 : ∀ P : Vertex (ZMod 2) (Fin 6 → ZMod 2), P.1 ≤ r1Sub6 →
      P = ptR6 ∨ P = ptQ1_6 ∨ P = ptQ2_6 := fun P hP ↦ by
    have hm : P ∈ ({ptR6, ptQ1_6, ptQ2_6} : Set _) := vertices_r1Sub6 ▸ hP
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
  have huniq : ∀ {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}, Module.finrank (ZMod 2) H = 5 →
      sigma0Sub ≤ H → H ≠ h0Sub →
      ∃ P ∈ hyperplaneSpecialPts hE.isRegular H, P.1 ≤ r1Sub6 ∧ P ≠ ptR6 := by
    intro H hH hSH hH0_ne
    have hr_sp_H : {e ∈ hyperplaneLines E H | e ≤ sigma0Sub} = {r1Sub6} := by
      ext e
      simp only [Set.mem_ofPred_eq, mem_hyperplaneLines_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨⟨heE, _⟩, heS⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨⟨hr_E, hr_sig.trans hSH⟩, hr_sig⟩⟩
      exact Set.mem_singleton_iff.mp (badex6Lines_inter_sigma0Sub ▸
        ⟨hH0 ▸ mem_hyperplaneLines_iff.mpr ⟨heE, heS.trans hS00⟩, heS⟩)
    have hsp_S : ({P ∈ hyperplaneSpecialPts hE.isRegular H | P.1 ≤ sigma0Sub}).ncard = 1 := by
      rw [ncard_hyperplaneSpecialPts_le_solid_eq h6 hE hH hSH finrank_sigma0Sub, hr_sp_H,
        Set.ncard_singleton]
    obtain ⟨P, hP_mem⟩ := (Set.ncard_pos (s := {P ∈ hyperplaneSpecialPts hE.isRegular H |
      P.1 ≤ sigma0Sub})).mp (by rw [hsp_S]; decide)
    have hP_r1 : P.1 ≤ r1Sub6 := by
      have : FiniteDimensional (ZMod 2) (Fin 6 → ZMod 2) := inferInstance
      have hsup_le : Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊔ sigma0Sub) ≤ 5 :=
        (Submodule.finrank_mono (sup_le (mem_hyperplaneSpecialPts_iff.mp hP_mem.1) hSH)).trans_eq hH
      have hid := Submodule.finrank_sup_add_finrank_inf_eq (hE.isRegular.nhdSubspace P) sigma0Sub
      have hge2 : 2 ≤ Module.finrank (ZMod 2) ↥(hE.isRegular.nhdSubspace P ⊓ sigma0Sub) := by
        rw [hE.isRegular.finrank_nhdSubspace P, finrank_sigma0Sub] at hid; omega
      have hle_inf : P.1 ≤ hE.isRegular.nhdSubspace P ⊓ sigma0Sub :=
        le_inf (hE.isRegular.le_nhdSubspace_self P) hP_mem.2
      have hlt_inf : P.1 < hE.isRegular.nhdSubspace P ⊓ sigma0Sub := by
        refine lt_of_le_of_ne hle_inf fun heq ↦ ?_
        have h1 := congrArg (fun S : Submodule (ZMod 2) (Fin 6 → ZMod 2) ↦
          Module.finrank (ZMod 2) S) heq
        rw [P.2] at h1; omega
      obtain ⟨v, hv_inf, hv_notP⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt_inf)
      have hv_nz : v ≠ 0 := fun hz ↦ hv_notP (hz ▸ P.1.zero_mem)
      let e : Submodule (ZMod 2) (Fin 6 → ZMod 2) := P.1 ⊔ (ZMod 2) ∙ v
      let Q : Vertex (ZMod 2) (Fin 6 → ZMod 2) := lineVertex (ZMod 2) hv_nz
      have hPQ : P ≠ Q := fun heq ↦ hv_notP (by
        rw [heq, coe_lineVertex]; exact Submodule.mem_span_singleton_self v)
      have he_eq : e = P.1 ⊔ Q.1 := by rw [coe_lineVertex]
      have he2 : Module.finrank (ZMod 2) e = 2 := he_eq ▸ finrank_sup_vertex hPQ
      have he_nhd : e ≤ hE.isRegular.nhdSubspace P :=
        sup_le (hE.isRegular.le_nhdSubspace_self P) (Submodule.span_le.mpr
          (Set.singleton_subset_iff.mpr hv_inf.1))
      have he_sig : e ≤ sigma0Sub :=
        sup_le hP_mem.2 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_inf.2))
      have heE : e ∈ E := (hE.isRegular.mem_iff_le_nhdSubspace he2 le_sup_left).mpr he_nhd
      have he_r1 : e ∈ ({r1Sub6} : Set _) :=
        hr_sp_H ▸ ⟨mem_hyperplaneLines_iff.mpr ⟨heE, he_sig.trans hSH⟩, he_sig⟩
      rw [Set.mem_singleton_iff] at he_r1
      exact he_r1 ▸ le_sup_left
    have hP_ne_R : P ≠ ptR6 := by
      rintro rfl
      have hR_sp0 : ptR6 ∈ hyperplaneSpecialPts hE.isRegular h0Sub := by
        rw [hyperplaneSpecialPts_h0Sub_eq_badex6Q hE hH0]; exact ptR6_mem_badex6Q
      have hpi_le : hE.isRegular.nhdSubspace ptR6 ≤ h0Sub ⊓ H :=
        le_inf (mem_hyperplaneSpecialPts_iff.mp hR_sp0) (mem_hyperplaneSpecialPts_iff.mp hP_mem.1)
      have hinf_lt : h0Sub ⊓ H < h0Sub := lt_of_le_of_ne inf_le_left fun heq ↦ hH0_ne (by
        have : FiniteDimensional (ZMod 2) H := Module.finite_of_finrank_pos (by omega)
        exact (Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right : h0Sub ≤ H)
          (by rw [finrank_h0Sub, hH])).symm)
      have : FiniteDimensional (ZMod 2) (Fin 6 → ZMod 2) := inferInstance
      have hinf_eq : h0Sub ⊓ H = sigma0Sub := by
        have hlt_dim : Module.finrank (ZMod 2) ↥(h0Sub ⊓ H) < 5 :=
          finrank_h0Sub ▸ Submodule.finrank_strictMono hinf_lt
        have hle_dim : 4 ≤ Module.finrank (ZMod 2) ↥(h0Sub ⊓ H) :=
          finrank_sigma0Sub ▸ Submodule.finrank_mono (le_inf hS00 hSH)
        exact (Submodule.eq_of_le_of_finrank_eq (le_inf hS00 hSH) (by
          rw [finrank_sigma0Sub]; omega)).symm
      have hpi_sig : hE.isRegular.nhdSubspace ptR6 ≤ sigma0Sub := hinf_eq ▸ hpi_le
      have hlines3 : ({e ∈ hyperplaneLines E h0Sub | ptR6.1 ≤ e}).ncard = 3 :=
        (ncard_hyperplaneLines_through_eq_three_iff h6 hE finrank_h0Sub
          (hyperplaneSpecialPts_subset_le hR_sp0)).mpr hR_sp0
      have hsub3 : {e ∈ hyperplaneLines E h0Sub | ptR6.1 ≤ e} ⊆ {r1Sub6} := fun e ⟨he0, hRe⟩ ↦ by
        refine hr_sp0 ▸ ⟨he0, ?_⟩
        exact (le_nhdSubspace_of_mem_of_le hE.isRegular
          (mem_hyperplaneLines_iff.mp he0).1 hRe).trans hpi_sig
      have hle1 := Set.ncard_le_ncard hsub3 (Set.toFinite _)
      rw [hlines3, Set.ncard_singleton] at hle1; omega
    exact ⟨P, hP_mem.1, hP_r1, hP_ne_R⟩
  have h1_ne0 : h1Sub ≠ h0Sub := fun h ↦ by
    have hmem : vec6Equiv.symm 1 ∈ h0Sub := by rw [mem_h0Sub_iff]; decide
    rw [← h] at hmem
    exact absurd hmem (by rw [mem_h1Sub_iff]; decide)
  have h2_ne0 : h2Sub ≠ h0Sub := fun h ↦ by
    have hmem : vec6Equiv.symm 1 ∈ h0Sub := by rw [mem_h0Sub_iff]; decide
    rw [← h] at hmem
    exact absurd hmem (by rw [mem_h2Sub_iff]; decide)
  obtain ⟨P1, hP1_sp, hP1_r1, hP1_neR⟩ := huniq finrank_h1Sub hS01 h1_ne0
  obtain ⟨P2, hP2_sp, hP2_r1, hP2_neR⟩ := huniq finrank_h2Sub hS02 h2_ne0
  have hP12 : P1 ≠ P2 := by
    rintro rfl
    have hpi_sig : hE.isRegular.nhdSubspace P1 ≤ sigma0Sub := by
      rw [← h1Sub_inf_h2Sub]
      exact le_inf (mem_hyperplaneSpecialPts_iff.mp hP1_sp)
        (mem_hyperplaneSpecialPts_iff.mp hP2_sp)
    have hlines3 : ({e ∈ hyperplaneLines E h1Sub | P1.1 ≤ e}).ncard = 3 :=
      (ncard_hyperplaneLines_through_eq_three_iff h6 hE finrank_h1Sub
        (hyperplaneSpecialPts_subset_le hP1_sp)).mpr hP1_sp
    have hsub3 : {e ∈ hyperplaneLines E h1Sub | P1.1 ≤ e} ⊆ {r1Sub6} := fun e ⟨he1, hPe⟩ ↦ by
      have he_sig : e ≤ sigma0Sub :=
        (le_nhdSubspace_of_mem_of_le hE.isRegular
          (mem_hyperplaneLines_iff.mp he1).1 hPe).trans hpi_sig
      exact Set.mem_singleton_iff.mpr (Set.mem_singleton_iff.mp (hr_sp0 ▸
        ⟨mem_hyperplaneLines_iff.mpr
          ⟨(mem_hyperplaneLines_iff.mp he1).1, he_sig.trans hS00⟩, he_sig⟩))
    have hle1 := Set.ncard_le_ncard hsub3 (Set.toFinite _)
    rw [hlines3, Set.ncard_singleton] at hle1; omega
  rcases hpts_r1 P1 hP1_r1 with rfl | rfl | rfl
  · exact (hP1_neR rfl).elim
  · left
    refine ⟨hP1_sp, ?_⟩
    rcases hpts_r1 P2 hP2_r1 with rfl | rfl | rfl
    · exact (hP2_neR rfl).elim
    · exact (hP12 rfl).elim
    · exact hP2_sp
  · right
    refine ⟨hP1_sp, ?_⟩
    rcases hpts_r1 P2 hP2_r1 with rfl | rfl | rfl
    · exact (hP2_neR rfl).elim
    · exact hP2_sp
    · exact (hP12 rfl).elim

end Case2Reduction

section Case2Classification

private lemma comapLines_equiv_of_eq {W₁ W₂ : Type*} [AddCommGroup W₁] [Module (ZMod 2) W₁]
    [AddCommGroup W₂] [Module (ZMod 2) W₂]
    {E : Set (Submodule (ZMod 2) W₂)} {H : Submodule (ZMod 2) W₂}
    (eqv : W₁ ≃ₗ[ZMod 2] H) :
    ProjEquiv (comapLines H E)
      {e : Submodule (ZMod 2) W₁ | e.map (H.subtype.comp eqv.toLinearMap) ∈ E} := by
  refine projEquiv_iff.mpr ⟨eqv.symm, ?_⟩
  ext e
  simp only [Set.mem_image, mem_comapLines_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨e₀, he₀, rfl⟩
    have hid : (H.subtype.comp eqv.toLinearMap).comp eqv.symm.toLinearMap = H.subtype :=
      LinearMap.ext fun x ↦ by simp
    rw [← Submodule.map_comp, hid]
    exact he₀
  · intro he
    refine ⟨e.map eqv.toLinearMap, ?_, ?_⟩
    · rwa [← Submodule.map_comp]
    · have hid : eqv.symm.toLinearMap.comp eqv.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ eqv.symm_apply_apply x
      rw [← Submodule.map_comp, hid, Submodule.map_id]

private lemma hyperplaneLines_of_eq_mapped {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))}
    {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)}
    {eqv : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] H}
    {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)} {m : Fin 96} {t : Fin 16}
    (hφ_def : φ = H.subtype.comp eqv.toLinearMap)
    (himg : {e : Submodule (ZMod 2) (Fin 5 → ZMod 2) | e.map φ ∈ E} =
      (Submodule.map (rowEquiv (m96GL m * t16GL t)).toLinearMap) '' badexLines) :
    hyperplaneLines E H = mappedBadexLines m t φ := by
  rw [mappedBadexLines_def]
  ext e
  simp only [mem_hyperplaneLines_iff, Set.mem_image]
  constructor
  · rintro ⟨heE, heH⟩
    have he_eq : (e.comap φ).map φ = e := by
      rw [hφ_def, Submodule.comap_comp, Submodule.map_comp,
        Submodule.map_comap_eq_of_surjective eqv.surjective, Submodule.map_comap_subtype,
        inf_eq_right.mpr heH]
    have hm : (e.comap φ) ∈ {u : Submodule (ZMod 2) (Fin 5 → ZMod 2) | u.map φ ∈ E} := by
      rwa [Set.mem_ofPred_eq, he_eq]
    rw [himg] at hm
    obtain ⟨e₀, he₀, he₀_eq⟩ := hm
    exact ⟨e₀.map (rowEquiv (m96GL m * t16GL t)).toLinearMap, ⟨e₀, he₀, rfl⟩,
      by rw [he₀_eq, he_eq]⟩
  · rintro ⟨e₀, he₀, rfl⟩
    have hm : e₀ ∈ (Submodule.map (rowEquiv (m96GL m * t16GL t)).toLinearMap) '' badexLines := he₀
    rw [← himg] at hm
    refine ⟨hm, ?_⟩
    rw [hφ_def]
    rintro _ ⟨v, _, rfl⟩
    exact (eqv v).2

private lemma hyperplaneLines_standard_from_badex_and_special
    {E : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2))} (hE : IsQDeza E 2 1 0)
    (hH0 : hyperplaneLines E h0Sub = badex6Lines)
    {H : Submodule (ZMod 2) (Fin 6 → ZMod 2)} (hH : Module.finrank (ZMod 2) H = 5)
    (hSH : sigma0Sub ≤ H) (hH0_ne : H ≠ h0Sub)
    {eqv : (Fin 5 → ZMod 2) ≃ₗ[ZMod 2] H}
    {φ : (Fin 5 → ZMod 2) →ₗ[ZMod 2] (Fin 6 → ZMod 2)}
    (hφ_def : φ = H.subtype.comp eqv.toLinearMap)
    (hφ_inj : Function.Injective φ)
    (hS_map : badexSolid1.map φ = sigma0Sub)
    (hr1_map : r1Sub5.map φ = r1Sub6)
    {P : Vertex (ZMod 2) (Fin 6 → ZMod 2)}
    (hP_sp : P ∈ hyperplaneSpecialPts hE.isRegular H)
    (hP_map : badexP3.1.map φ = P.1) :
    ∃ (m : Fin 96) (t : Fin 16), hyperplaneLines E H = mappedBadexLines m t φ := by
  have h6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := Module.finrank_fin_fun (ZMod 2)
  have hr_E : r1Sub6 ∈ E := (mem_hyperplaneLines_iff.mp (hH0 ▸ r1Sub6_mem_badex6Lines)).1
  have hr_sig : r1Sub6 ≤ sigma0Sub := by
    rw [r1Sub6_eq_map_r1Sub5, sigma0Sub_eq_map_badexSolid1]
    exact Submodule.map_mono (badexLines_inter_badexSolid1.symm.subset rfl).2
  have hS00 : sigma0Sub ≤ h0Sub := sigma0Sub_def ▸ inf_le_left
  let E5 : Set (Submodule (ZMod 2) (Fin 5 → ZMod 2)) :=
    {e : Submodule (ZMod 2) (Fin 5 → ZMod 2) | e.map φ ∈ E}
  have hnot := not_subset_nhdSubspace_of_r1Sub6_in_hyperplane hE hH0 hH hSH hH0_ne
  have hpe_bad := projEquiv_comapLines_badexLines h6 hE hH hnot
  have hpe_pull := comapLines_equiv_of_eq (E := E) eqv
  have hpe_eq : ProjEquiv badexLines E5 := by
    rw [← hφ_def] at hpe_pull
    exact hpe_bad.symm.trans hpe_pull
  obtain ⟨e_lin, he_lin⟩ := projEquiv_iff.mp hpe_eq
  obtain ⟨g₀, hg₀, -⟩ := linearEquiv_iff_exists_rowEquiv e_lin
  subst hg₀
  let S0 : Submodule (ZMod 2) (Fin 5 → ZMod 2) :=
    badexSolid1.map (rowEquiv g₀⁻¹).toLinearMap
  have hS0_char : S0 ∈ ({badexSolid1, badexSolid2, badexSolid3} :
      Set (Submodule (ZMod 2) (Fin 5 → ZMod 2))) := by
    rw [← badexSolid_characterization.1]
    refine ⟨by rw [LinearEquiv.finrank_map_eq]; exact (badexSolid_characterization.2 badexSolid1
      (by simp)).1, ?_⟩
    have hset_eq : {e ∈ badexLines | e ≤ S0} =
        (Submodule.map (rowEquiv g₀⁻¹).toLinearMap) '' {e ∈ E5 | e ≤ badexSolid1} := by
      ext e
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨he, heS0⟩
        refine ⟨e.map (rowEquiv g₀).toLinearMap, ⟨?_, ?_⟩, ?_⟩
        · exact he_lin ▸ ⟨e, he, rfl⟩
        · have heS0' : e.map (rowEquiv g₀).toLinearMap ≤
              S0.map (rowEquiv g₀).toLinearMap := Submodule.map_mono heS0
          rwa [← Submodule.map_comp, show (rowEquiv g₀).toLinearMap.comp
            (rowEquiv g₀⁻¹).toLinearMap = LinearMap.id from by
              ext1 v; simp [rowEquiv_inv], Submodule.map_id] at heS0'
        · rw [← Submodule.map_comp, show (rowEquiv g₀⁻¹).toLinearMap.comp
            (rowEquiv g₀).toLinearMap = LinearMap.id from by
              ext1 v; simp [rowEquiv_inv], Submodule.map_id]
      · rintro ⟨e', ⟨he', he'S⟩, rfl⟩
        refine ⟨?_, Submodule.map_mono he'S⟩
        rw [← he_lin] at he'
        obtain ⟨e₀, he₀, he₀_eq⟩ := he'
        have hcomp : e'.map (rowEquiv g₀⁻¹).toLinearMap = e₀ := by
          rw [← he₀_eq, ← Submodule.map_comp, show (rowEquiv g₀⁻¹).toLinearMap.comp
            (rowEquiv g₀).toLinearMap = LinearMap.id from by
              ext1 v; simp [rowEquiv_inv], Submodule.map_id]
        rwa [hcomp]
    have hE5_S1 : {e ∈ E5 | e ≤ badexSolid1} = {r1Sub5} := by
      ext e
      simp only [Set.mem_ofPred_eq, E5, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨heE, heS1⟩
        have he_sig : e.map φ ≤ sigma0Sub := hS_map ▸ Submodule.map_mono heS1
        have he_r1 : e.map φ ∈ ({r1Sub6} : Set _) :=
          badex6Lines_inter_sigma0Sub ▸
            ⟨hH0 ▸ mem_hyperplaneLines_iff.mpr ⟨heE, he_sig.trans hS00⟩, he_sig⟩
        rw [Set.mem_singleton_iff, ← hr1_map] at he_r1
        exact Submodule.map_injective_of_injective hφ_inj he_r1
      · rintro rfl
        exact ⟨by rwa [hr1_map], (badexLines_inter_badexSolid1.symm.subset rfl).2⟩
    rw [hset_eq, Set.ncard_image_of_injective _
      (Submodule.map_injective_of_injective (rowEquiv g₀⁻¹).injective), hE5_S1,
      Set.ncard_singleton]
  obtain ⟨h, hh_stab, hh_map⟩ :=
    badexSolid_stabilizerGL_action.2 badexSolid1 (by simp) S0 hS0_char
  let g : GL (Fin 5) (ZMod 2) := h * g₀
  have hg_img : (Submodule.map (rowEquiv g).toLinearMap) '' badexLines = E5 := by
    have hcomp : (Submodule.map (rowEquiv g).toLinearMap) '' badexLines =
        (Submodule.map (rowEquiv g₀).toLinearMap) ''
          ((Submodule.map (rowEquiv h).toLinearMap) '' badexLines) := by
      rw [← Set.image_comp]
      ext1 u
      simp only [Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨e, he, rfl⟩
        refine ⟨e, he, ?_⟩
        rw [← Submodule.map_comp]
        congr 1
        exact LinearMap.ext fun v ↦ by simp [g]
      · rintro ⟨e, he, rfl⟩
        refine ⟨e, he, ?_⟩
        rw [← Submodule.map_comp]
        congr 1
        exact LinearMap.ext fun v ↦ by simp [g]
    rw [hcomp, (mem_stabilizerGL_iff).mp hh_stab, he_lin]
  have hg_S : badexSolid1.map (rowEquiv g).toLinearMap = badexSolid1 := by
    have hcomp : (rowEquiv g).toLinearMap =
        (rowEquiv g₀).toLinearMap.comp (rowEquiv h).toLinearMap :=
      LinearMap.ext fun v ↦ by simp [g]
    rw [hcomp, Submodule.map_comp, hh_map]
    dsimp only [S0]
    rw [← Submodule.map_comp, show (rowEquiv g₀).toLinearMap.comp (rowEquiv g₀⁻¹).toLinearMap =
      LinearMap.id from LinearMap.ext fun v ↦ by simp [rowEquiv_inv], Submodule.map_id]
  have hg_r1 : r1Sub5.map (rowEquiv g).toLinearMap = r1Sub5 := by
    have hm : r1Sub5.map (rowEquiv g).toLinearMap ∈ {e ∈ E5 | e ≤ badexSolid1} := by
      refine ⟨?_, ?_⟩
      · rw [← hg_img]; exact ⟨r1Sub5, r1Sub5_mem_badexLines, rfl⟩
      · rw [← hg_S]
        exact Submodule.map_mono (badexLines_inter_badexSolid1.symm.subset rfl).2
    have hE5_S1 : {e ∈ E5 | e ≤ badexSolid1} = {r1Sub5} := by
      ext e
      simp only [Set.mem_ofPred_eq, E5, Set.mem_singleton_iff]
      constructor
      · rintro ⟨heE, heS1⟩
        have he_sig : e.map φ ≤ sigma0Sub := hS_map ▸ Submodule.map_mono heS1
        have he_r1 : e.map φ ∈ ({r1Sub6} : Set _) :=
          badex6Lines_inter_sigma0Sub ▸
            ⟨hH0 ▸ mem_hyperplaneLines_iff.mpr ⟨heE, he_sig.trans hS00⟩, he_sig⟩
        rw [Set.mem_singleton_iff, ← hr1_map] at he_r1
        exact Submodule.map_injective_of_injective hφ_inj he_r1
      · rintro rfl
        exact ⟨by rwa [hr1_map], (badexLines_inter_badexSolid1.symm.subset rfl).2⟩
    rw [hE5_S1, Set.mem_singleton_iff] at hm
    exact hm
  have hg_R : mapVertex (rowEquiv g) badexP3 = badexP3 := by
    let P_pre : Vertex (ZMod 2) (Fin 5 → ZMod 2) := (mapVertex (rowEquiv g)).symm badexP3
    have hP_pre_lines : ({e ∈ badexLines | P_pre.1 ≤ e}).ncard = 3 := by
      have hbad3 : ({e ∈ badexLines | badexP3.1 ≤ e}).ncard = 3 :=
        (ncard_badexLines_through_eq_three_of_mem_badexQ (by simp)).1
      have himg_l : {e ∈ E5 | badexP3.1 ≤ e} =
          (Submodule.map (rowEquiv g).toLinearMap) '' {e ∈ badexLines | P_pre.1 ≤ e} := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨he, hPe⟩
          rw [← hg_img] at he
          obtain ⟨e₀, he₀, rfl⟩ := he
          refine ⟨e₀, ⟨he₀, ?_⟩, rfl⟩
          have h1 : badexP3.1.map (rowEquiv g⁻¹).toLinearMap ≤
              (e₀.map (rowEquiv g).toLinearMap).map (rowEquiv g⁻¹).toLinearMap :=
            Submodule.map_mono hPe
          rw [← Submodule.map_comp, show (rowEquiv g⁻¹).toLinearMap.comp (rowEquiv g).toLinearMap =
            LinearMap.id from LinearMap.ext fun v ↦ by simp [rowEquiv_inv],
            Submodule.map_id] at h1
          rwa [show P_pre.1 = badexP3.1.map (rowEquiv g⁻¹).toLinearMap from by
            rw [coe_mapVertex_symm, rowEquiv_inv]]
        · rintro ⟨e₀, ⟨he₀, hPe₀⟩, rfl⟩
          refine ⟨hg_img ▸ ⟨e₀, he₀, rfl⟩, ?_⟩
          have h1 := Submodule.map_mono hPe₀ (f := (rowEquiv g).toLinearMap)
          rwa [show P_pre.1.map (rowEquiv g).toLinearMap = badexP3.1 from by
            rw [← coe_mapVertex, Equiv.apply_symm_apply]] at h1
      have hE5_3 : ({e ∈ E5 | badexP3.1 ≤ e}).ncard = 3 := by
        have hinj : Function.Injective (Submodule.map φ) :=
          Submodule.map_injective_of_injective hφ_inj
        have himg_H : (Submodule.map φ) '' {e ∈ E5 | badexP3.1 ≤ e} =
            {e ∈ hyperplaneLines E H | P.1 ≤ e} := by
          ext e
          simp only [Set.mem_image, Set.mem_ofPred_eq, mem_hyperplaneLines_iff, E5]
          constructor
          · rintro ⟨e₀, ⟨he₀E, he₀P⟩, rfl⟩
            refine ⟨⟨he₀E, ?_⟩, hP_map ▸ Submodule.map_mono he₀P⟩
            rw [hφ_def]; rintro _ ⟨v, _, rfl⟩; exact (eqv v).2
          · rintro ⟨⟨heE, heH⟩, hPe⟩
            have he_eq : (e.comap φ).map φ = e := by
              rw [hφ_def, Submodule.comap_comp, Submodule.map_comp,
                Submodule.map_comap_eq_of_surjective eqv.surjective, Submodule.map_comap_subtype,
                inf_eq_right.mpr heH]
            refine ⟨e.comap φ, ⟨?_, ?_⟩, he_eq⟩
            · rwa [he_eq]
            · rw [← hP_map] at hPe
              intro v hv
              exact hPe (Submodule.mem_map_of_mem hv)
        have hnc := congrArg Set.ncard himg_H
        rw [Set.ncard_image_of_injective _ hinj,
          (ncard_hyperplaneLines_through_eq_three_iff h6 hE hH
            (hyperplaneSpecialPts_subset_le hP_sp)).mpr hP_sp] at hnc
        exact hnc
      rw [himg_l, Set.ncard_image_of_injective _
        (Submodule.map_injective_of_injective (rowEquiv g).injective)] at hE5_3
      exact hE5_3
    have hP_pre_Q : P_pre ∈ badexQ := by
      by_contra hnotQ
      have h1 := ncard_badexLines_through_eq_one_of_notMem_badexQ hnotQ
      omega
    have hP_pre_S : P_pre.1 ≤ badexSolid1 := by
      have h1 : P_pre.1 ≤ r1Sub5 := by
        have h2 : badexP3.1.map (rowEquiv g⁻¹).toLinearMap ≤
            r1Sub5.map (rowEquiv g⁻¹).toLinearMap :=
          Submodule.map_mono (by
            rw [coe_badexP3, r1Sub5_def, Submodule.span_le, Set.singleton_subset_iff,
              SetLike.mem_coe,
              symm_bit5_eq (by decide : vec5Equiv ![(0 : ZMod 2), 0, 1, 0, 0] = 4)]
            exact Submodule.subset_span (Set.mem_insert _ _))
        have hr1_inv : r1Sub5.map (rowEquiv g⁻¹).toLinearMap = r1Sub5 := by
          conv_lhs => rw [← hg_r1]
          rw [← Submodule.map_comp, show (rowEquiv g⁻¹).toLinearMap.comp (rowEquiv g).toLinearMap =
            LinearMap.id from LinearMap.ext fun v ↦ by simp [rowEquiv_inv], Submodule.map_id]
        rw [hr1_inv] at h2
        rwa [show P_pre.1 = badexP3.1.map (rowEquiv g⁻¹).toLinearMap from by
          rw [coe_mapVertex_symm, rowEquiv_inv]]
      exact h1.trans (badexLines_inter_badexSolid1.symm.subset rfl).2
    have hP_pre_eq : P_pre = badexP3 :=
      Set.mem_singleton_iff.mp (badexQ_inter_badexSolid1 ▸ ⟨hP_pre_Q, hP_pre_S⟩)
    calc mapVertex (rowEquiv g) badexP3
        = mapVertex (rowEquiv g) P_pre := by rw [hP_pre_eq]
      _ = badexP3 := Equiv.apply_symm_apply (mapVertex (rowEquiv g)) badexP3
  obtain ⟨a, m, t, hfact⟩ := stab_flag_pg4_factorization g hg_R hg_r1 hg_S
  refine ⟨m, t, hyperplaneLines_of_eq_mapped hφ_def ?_⟩
  change E5 = _
  rw [← hg_img, hfact]
  have ha_img : (Submodule.map (rowEquiv (if a then tau5GL else 1)).toLinearMap) '' badexLines =
      badexLines := by
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, rowEquiv_one]
      ext u; simp
    · simp only [↓reduceIte]
      exact (mem_stabilizerGL_iff).mp tau5GL_mem_stabilizerGL
  have hcomp :
      (Submodule.map
        (rowEquiv ((if a then tau5GL else 1) * m96GL m * t16GL t)).toLinearMap) ''
        badexLines =
      (Submodule.map (rowEquiv (m96GL m * t16GL t)).toLinearMap) ''
        ((Submodule.map (rowEquiv (if a then tau5GL else 1)).toLinearMap) '' badexLines) := by
    rw [← Set.image_comp]
    ext1 u
    simp only [Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨e, he, rfl⟩
      refine ⟨e, he, ?_⟩
      rw [← Submodule.map_comp]
      congr 1
      cases a <;> exact LinearMap.ext fun v ↦ by simp [mul_assoc]
    · rintro ⟨e, he, rfl⟩
      refine ⟨e, he, ?_⟩
      rw [← Submodule.map_comp]
      congr 1
      cases a <;> exact LinearMap.ext fun v ↦ by simp [mul_assoc]
  rw [hcomp, ha_img]

/-- **Case 2 of the classification proposition** (`main.tex`, lines 681–684): if there exists a
hyperplane $H$ of $\mathrm{PG}(5, 2)$ with $\mathcal{S}_H \not\subseteq \pi_P$ for every
$P \in \mathcal{S}_H$, then $\mathcal{E}$ is projectively equivalent to `singerDezaGraph1`. -/
theorem projEquiv_singerDezaGraph1_of_case2
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0)
    (hcase2 : ∃ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 ∧
      ∀ P ∈ hyperplaneSpecialPts hE.isRegular H,
        ¬ hyperplaneSpecialPts hE.isRegular H ⊆
          {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}) :
    ProjEquiv E singerDezaGraph1 := by
  have h6 : Module.finrank (ZMod 2) (Fin 6 → ZMod 2) = 6 := Module.finrank_fin_fun (ZMod 2)
  obtain ⟨H, hH, hnot⟩ := hcase2
  obtain ⟨ψ, hψH⟩ := exists_linearEquiv_to_h0Sub hW hH
  let E0 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) := (Submodule.map ψ.toLinearMap) '' E
  have hpe0 : ProjEquiv E E0 := projEquiv_iff.mpr ⟨ψ, rfl⟩
  have hE0 : IsQDeza E0 2 1 0 := hE.map ψ rfl
  have hnot0 : ∀ P ∈ hyperplaneSpecialPts hE0.isRegular h0Sub,
      ¬ hyperplaneSpecialPts hE0.isRegular h0Sub ⊆
        {Q : Vertex (ZMod 2) (Fin 6 → ZMod 2) | Q.1 ≤ hE0.isRegular.nhdSubspace P} := by
    intro P hP hsub
    let P_w : Vertex (ZMod 2) W := (mapVertex ψ).symm P
    have hP_map : mapVertex ψ P_w = P := Equiv.apply_symm_apply _ P
    have hPw_sp : P_w ∈ hyperplaneSpecialPts hE.isRegular H := by
      rw [mem_hyperplaneSpecialPts_iff] at hP ⊢
      have hnhd := hE.isRegular.nhdSubspace_map hE0.isRegular ψ rfl P_w
      rw [hP_map] at hnhd
      intro x hx
      have hx' : ψ x ∈ hE0.isRegular.nhdSubspace P := hnhd ▸ Submodule.mem_map_of_mem hx
      have hxH : ψ x ∈ H.map ψ.toLinearMap := hψH ▸ hP hx'
      obtain ⟨y, hyH, hyx⟩ := Submodule.mem_map.mp hxH
      exact ψ.injective hyx ▸ hyH
    refine hnot P_w hPw_sp fun Q hQ ↦ ?_
    have hQ_map : mapVertex ψ Q ∈ hyperplaneSpecialPts hE0.isRegular h0Sub := by
      rw [mem_hyperplaneSpecialPts_iff] at hQ ⊢
      have hnhd := hE.isRegular.nhdSubspace_map hE0.isRegular ψ rfl Q
      rw [hnhd, ← hψH]
      exact Submodule.map_mono hQ
    have hQ_le := hsub hQ_map
    have hnhd := hE.isRegular.nhdSubspace_map hE0.isRegular ψ rfl P_w
    rw [hP_map] at hnhd
    dsimp only [Set.mem_ofPred_eq] at hQ_le ⊢
    rw [coe_mapVertex, hnhd] at hQ_le
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp (hQ_le (Submodule.mem_map_of_mem hx))
    exact ψ.injective hyx ▸ hy
  have hpe_bad : ProjEquiv (comapLines h0Sub E0) badexLines :=
    projEquiv_comapLines_badexLines h6 hE0 finrank_h0Sub hnot0
  have hpe_bad5 : ProjEquiv (comapLines h0Sub E0)
      ((Submodule.map embed5to6Equiv.toLinearMap) '' badexLines) := by
    refine hpe_bad.trans (projEquiv_iff.mpr ⟨embed5to6Equiv, rfl⟩)
  obtain ⟨e5, he5⟩ := projEquiv_iff.mp hpe_bad5.symm
  let e_inv : h0Sub ≃ₗ[ZMod 2] h0Sub := e5.symm
  have hb5 : Module.Basis (Fin 5) (ZMod 2) h0Sub :=
    Module.finBasisOfFinrankEq (ZMod 2) h0Sub finrank_h0Sub
  have hlt_h0 : h0Sub < (⊤ : Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
    lt_of_le_of_ne le_top fun h ↦ by
    have h1 := congrArg (fun S : Submodule (ZMod 2) (Fin 6 → ZMod 2) ↦
      Module.finrank (ZMod 2) S) h
    rw [finrank_h0Sub, finrank_top, h6] at h1; omega
  obtain ⟨w0, -, hw0⟩ := IsConcreteLE.not_le_iff_exists.mp (not_le_of_gt hlt_h0)
  have hlift_b : ∃ lift_e : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2),
      ∀ u : h0Sub, lift_e (u : Fin 6 → ZMod 2) = (e_inv u : Fin 6 → ZMod 2) := by
    let v : Fin 6 → (Fin 6 → ZMod 2) := Fin.snoc (fun i : Fin 5 ↦ (hb5 i : Fin 6 → ZMod 2)) w0
    have hv_li : LinearIndependent (ZMod 2) v := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum i
      rw [Fin.sum_univ_castSucc] at hsum
      have hsum' : (∑ j : Fin 5, c j.castSucc • (hb5 j : Fin 6 → ZMod 2)) + c 5 • w0 = 0 := by
        simpa [v, Fin.snoc] using hsum
      have hmemH : (∑ j : Fin 5, c j.castSucc • (hb5 j : Fin 6 → ZMod 2)) ∈ h0Sub :=
        h0Sub.sum_mem fun j _ ↦ h0Sub.smul_mem _ (hb5 j).2
      have hcw : c 5 • w0 ∈ h0Sub := by
        have h1 : c 5 • w0 = - ∑ j : Fin 5, c j.castSucc • (hb5 j : Fin 6 → ZMod 2) :=
          eq_neg_of_add_eq_zero_right hsum'
        rw [h1]; exact h0Sub.neg_mem hmemH
      have hc5 : c 5 = 0 := by
        rcases zmod_two_eq_zero_or_one (c 5) with h0 | h1
        · exact h0
        · exact absurd (by simpa [h1] using hcw) hw0
      have hzero : (∑ j : Fin 5, c j.castSucc • hb5 j) = (0 : h0Sub) := Subtype.ext (by
        simpa [hc5] using hsum')
      have hcj : ∀ j : Fin 5, c j.castSucc = 0 :=
        (Fintype.linearIndependent_iff.mp hb5.linearIndependent) _ hzero
      exact Fin.lastCases hc5 hcj i
    let B : Module.Basis (Fin 6) (ZMod 2) (Fin 6 → ZMod 2) :=
      basisOfLinearIndependentOfCardEqFinrank hv_li (by rw [Fintype.card_fin, h6])
    let img : Fin 6 → (Fin 6 → ZMod 2) :=
      Fin.snoc (fun i : Fin 5 ↦ (e_inv (hb5 i) : Fin 6 → ZMod 2)) w0
    have himg_li : LinearIndependent (ZMod 2) img := by
      rw [Fintype.linearIndependent_iff]
      intro c hsum i
      rw [Fin.sum_univ_castSucc] at hsum
      have hsum' :
          (∑ j : Fin 5, c j.castSucc • (e_inv (hb5 j) : Fin 6 → ZMod 2)) + c 5 • w0 = 0 := by
        simpa [img, Fin.snoc] using hsum
      have hmemH :
          (∑ j : Fin 5, c j.castSucc • (e_inv (hb5 j) : Fin 6 → ZMod 2)) ∈ h0Sub :=
        h0Sub.sum_mem fun j _ ↦ h0Sub.smul_mem _ (e_inv (hb5 j)).2
      have hcw : c 5 • w0 ∈ h0Sub := by
        have h1 :
            c 5 • w0 = - ∑ j : Fin 5, c j.castSucc • (e_inv (hb5 j) : Fin 6 → ZMod 2) :=
          eq_neg_of_add_eq_zero_right hsum'
        rw [h1]; exact h0Sub.neg_mem hmemH
      have hc5 : c 5 = 0 := by
        rcases zmod_two_eq_zero_or_one (c 5) with h0 | h1
        · exact h0
        · exact absurd (by simpa [h1] using hcw) hw0
      have hzero : (∑ j : Fin 5, c j.castSucc • e_inv (hb5 j)) = (0 : h0Sub) := Subtype.ext (by
        simpa [hc5] using hsum')
      have hzero' : e_inv (∑ j : Fin 5, c j.castSucc • hb5 j) = 0 := by
        simpa [map_sum, map_smul] using hzero
      have hzero'' : (∑ j : Fin 5, c j.castSucc • hb5 j) = 0 := e_inv.injective (by
        rwa [map_zero])
      have hcj : ∀ j : Fin 5, c j.castSucc = 0 :=
        (Fintype.linearIndependent_iff.mp hb5.linearIndependent) _ hzero''
      exact Fin.lastCases hc5 hcj i
    let B' : Module.Basis (Fin 6) (ZMod 2) (Fin 6 → ZMod 2) :=
      basisOfLinearIndependentOfCardEqFinrank himg_li (by rw [Fintype.card_fin, h6])
    let lift_e : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) := B.equiv B' (Equiv.refl (Fin 6))
    refine ⟨lift_e, fun u ↦ ?_⟩
    have hu_eq : u = ∑ j : Fin 5, (hb5.repr u j) • hb5 j := (hb5.sum_repr u).symm
    have hval : (u : Fin 6 → ZMod 2) =
        ∑ j : Fin 5, (hb5.repr u j) • B j.castSucc := by
      have hu' := congrArg Subtype.val hu_eq
      rw [hu']
      simp only [Submodule.coe_sum, SetLike.val_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show B j.castSucc = (hb5 j : Fin 6 → ZMod 2) from
        (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hv_li _) j.castSucc).trans
          (Fin.snoc_castSucc _ _ j)]
    rw [hval, map_sum]
    have hl_j : ∀ j : Fin 5, lift_e (B j.castSucc) = (e_inv (hb5 j) : Fin 6 → ZMod 2) := fun j ↦ by
      change B.equiv B' (Equiv.refl (Fin 6)) (B j.castSucc) = _
      rw [B.equiv_apply, Equiv.refl_apply]
      exact (congrFun (coe_basisOfLinearIndependentOfCardEqFinrank himg_li _) j.castSucc).trans
        (Fin.snoc_castSucc _ _ j)
    simp_rw [map_smul, hl_j]
    have he_u : (e_inv u : Fin 6 → ZMod 2) =
        ∑ j : Fin 5, (hb5.repr u j) • (e_inv (hb5 j) : Fin 6 → ZMod 2) := by
      have h1 : e_inv u = ∑ j : Fin 5, (hb5.repr u j) • e_inv (hb5 j) := by
        conv_lhs => rw [hu_eq]
        rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul]
      rw [h1]; simp only [Submodule.coe_sum, SetLike.val_smul]
    exact he_u.symm
  obtain ⟨lift_e, hlift_e⟩ := hlift_b
  let E1 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
    (Submodule.map lift_e.toLinearMap) '' E0
  have hpe1 : ProjEquiv E0 E1 := projEquiv_iff.mpr ⟨lift_e, rfl⟩
  have hE1 : IsQDeza E1 2 1 0 := hE0.map lift_e rfl
  have hH0_1 : hyperplaneLines E1 h0Sub = badex6Lines := by
    rw [← hyperplaneLines_h0Sub_iff_comapLines]
    have hcom : comapLines h0Sub E1 =
        (Submodule.map embed5to6Equiv.toLinearMap) '' badexLines := by
      have hinj5 : Function.Injective (Submodule.map e5.toLinearMap) :=
        Submodule.map_injective_of_injective e5.injective
      rw [← Set.image_eq_image hinj5, he5]
      ext u
      simp only [Set.mem_image, mem_comapLines_iff, E1]
      constructor
      · rintro ⟨v, ⟨e₀, he₀, hv_eq⟩, rfl⟩
        have hcomp : (v.map h0Sub.subtype).map lift_e.symm.toLinearMap =
            (v.map e5.toLinearMap).map h0Sub.subtype := by
          ext z
          simp only [Submodule.mem_map, LinearEquiv.coe_coe, Submodule.coe_subtype]
          have h5inv : ∀ y : h0Sub,
              (e_inv (e5 y) : Fin 6 → ZMod 2) = (y : Fin 6 → ZMod 2) :=
            fun y ↦ congrArg Subtype.val (e5.symm_apply_apply y)
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨e5 x, ⟨x, hx, rfl⟩, lift_e.injective (by
              rw [lift_e.apply_symm_apply, hlift_e (e5 x)]
              exact h5inv x)⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, ⟨x, hx, rfl⟩, lift_e.injective (by
              rw [lift_e.apply_symm_apply, hlift_e (e5 x)]
              exact (h5inv x).symm)⟩
        have hu_pre : (v.map e5.toLinearMap).map h0Sub.subtype = e₀ := by
          rw [← hcomp, ← hv_eq, ← Submodule.map_comp]
          have hid : lift_e.symm.toLinearMap.comp lift_e.toLinearMap = LinearMap.id :=
            LinearMap.ext fun w ↦ lift_e.symm_apply_apply w
          rw [hid, Submodule.map_id]
        exact hu_pre ▸ he₀
      · intro hu
        let v := u.map e5.symm.toLinearMap
        have hv_e5 : v.map e5.toLinearMap = u := by
          rw [← Submodule.map_comp, show e5.toLinearMap.comp e5.symm.toLinearMap = LinearMap.id
            from LinearMap.ext fun w ↦ e5.apply_symm_apply w, Submodule.map_id]
        have hv_map : v.map h0Sub.subtype = (u.map h0Sub.subtype).map lift_e.toLinearMap := by
          ext z
          simp only [v, Submodule.mem_map, LinearEquiv.coe_coe, Submodule.coe_subtype]
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, ⟨x, hx, rfl⟩, hlift_e x⟩
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨e5.symm x, ⟨x, hx, rfl⟩, (hlift_e x).symm⟩
        exact ⟨v, ⟨u.map h0Sub.subtype, hu, hv_map.symm⟩, hv_e5⟩
    exact hcom
  -- Now split on `specialPts_r1Sub6_partition hE1 hH0_1` to orient `(h1Sub, h2Sub)` using `tau6GL`
  have hpart1 := specialPts_r1Sub6_partition hE1 hH0_1
  have h_orient : ∃ (E2 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)))
      (hE2 : IsQDeza E2 2 1 0),
      ProjEquiv E1 E2 ∧
      hyperplaneLines E2 h0Sub = badex6Lines ∧
      ptQ1_6 ∈ hyperplaneSpecialPts hE2.isRegular h1Sub ∧
      ptQ2_6 ∈ hyperplaneSpecialPts hE2.isRegular h2Sub := by
    rcases hpart1 with hok | hswap
    · exact ⟨E1, hE1, ProjEquiv.refl E1, hH0_1, hok.1, hok.2⟩
    · let E1' : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
        (Submodule.map (rowEquiv tau6GL).toLinearMap) '' E1
      have hE1' : IsQDeza E1' 2 1 0 := hE1.map (rowEquiv tau6GL) rfl
      have hH0' : hyperplaneLines E1' h0Sub = badex6Lines := by
        have hm := hyperplaneLines_map_eq (E := E1) (H := h0Sub) (rowEquiv tau6GL)
        rw [tau6GL_preserves_h0Sub, hH0_1, tau6GL_preserves_badex6Lines] at hm
        exact hm
      have hQ1' : ptQ1_6 ∈ hyperplaneSpecialPts hE1'.isRegular h1Sub := by
        rw [mem_hyperplaneSpecialPts_iff, ← tau6GL_swap_ptQ2_ptQ1,
          hE1.isRegular.nhdSubspace_map hE1'.isRegular (rowEquiv tau6GL) rfl ptQ2_6,
          ← tau6GL_preserves_h1Sub]
        exact Submodule.map_mono (mem_hyperplaneSpecialPts_iff.mp hswap.1)
      have hQ2' : ptQ2_6 ∈ hyperplaneSpecialPts hE1'.isRegular h2Sub := by
        rw [mem_hyperplaneSpecialPts_iff, ← tau6GL_swap_ptQ1_ptQ2,
          hE1.isRegular.nhdSubspace_map hE1'.isRegular (rowEquiv tau6GL) rfl ptQ1_6,
          ← tau6GL_preserves_h2Sub]
        exact Submodule.map_mono (mem_hyperplaneSpecialPts_iff.mp hswap.2)
      exact ⟨E1', hE1', projEquiv_iff.mpr ⟨rowEquiv tau6GL, rfl⟩, hH0', hQ1', hQ2'⟩
  obtain ⟨E2, hE2, hpe2, hH0_2, hQ1_2, hQ2_2⟩ := h_orient
  have hS01 : sigma0Sub ≤ h1Sub := sigma0Sub_def ▸ inf_le_right
  have hS02 : sigma0Sub ≤ h2Sub := h0Sub_inf_h2Sub ▸ inf_le_right
  have h1_ne0 : h1Sub ≠ h0Sub := fun h ↦ by
    have hmem : vec6Equiv.symm 1 ∈ h0Sub := by rw [mem_h0Sub_iff]; decide
    rw [← h] at hmem
    exact absurd hmem (by rw [mem_h1Sub_iff]; decide)
  have h2_ne0 : h2Sub ≠ h0Sub := fun h ↦ by
    have hmem : vec6Equiv.symm 1 ∈ h0Sub := by rw [mem_h0Sub_iff]; decide
    rw [← h] at hmem
    exact absurd hmem (by rw [mem_h2Sub_iff]; decide)
  obtain ⟨m1, t1, hH1_2⟩ := hyperplaneLines_standard_from_badex_and_special hE2 hH0_2 finrank_h1Sub
    hS01 h1_ne0 phi1Sub_def phi1Sub_injective badexSolid1_map_phi1Sub r1Sub5_map_phi1Sub hQ1_2
    badexP3_map_phi1Sub
  let E3 : Set (Submodule (ZMod 2) (Fin 6 → ZMod 2)) :=
    (Submodule.map (rowEquiv (liftT16GL t1)).toLinearMap) '' E2
  have hpe3 : ProjEquiv E2 E3 := projEquiv_iff.mpr ⟨rowEquiv (liftT16GL t1), rfl⟩
  have hE3 : IsQDeza E3 2 1 0 := hE2.map (rowEquiv (liftT16GL t1)) rfl
  have hH0_3 : hyperplaneLines E3 h0Sub = badex6Lines := by
    have hm := hyperplaneLines_map_eq (E := E2) (H := h0Sub) (rowEquiv (liftT16GL t1))
    rw [liftT16GL_preserves_h0Sub, hH0_2, liftT16GL_preserves_badex6Lines] at hm
    exact hm
  have hH1_3 : hyperplaneLines E3 h1Sub = mappedBadexLines m1 0 phi1Sub := by
    have hm := hyperplaneLines_map_eq (E := E2) (H := h1Sub) (rowEquiv (liftT16GL t1))
    rw [liftT16GL_preserves_h1Sub, hH1_2] at hm
    rw [hm, mappedBadexLines_def, mappedBadexLines_def]
    have ht0 : t16GL 0 = 1 := Units.ext (matrix5ToBit_injective (by
      rw [matrix5ToBit_t16GL, Units.val_one]; ext i; fin_cases i <;> decide))
    have hmap_lift : ∀ (e₀ : Submodule (ZMod 2) (Fin 5 → ZMod 2)),
        ((e₀.map (rowEquiv (m96GL m1 * t16GL t1)).toLinearMap).map phi1Sub).map
          (rowEquiv (liftT16GL t1)).toLinearMap =
        (e₀.map (rowEquiv (m96GL m1 * t16GL 0)).toLinearMap).map phi1Sub := by
      intro e₀
      rw [← Submodule.map_comp, ← Submodule.map_comp, ← Submodule.map_comp]
      congr 1
      exact LinearMap.ext fun v ↦ by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, rowEquiv_liftT16GL_phi1Sub,
          ← rowEquiv_mul, mul_assoc, t16GL_sq, mul_one, ht0]
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩, rfl⟩
      exact ⟨e₀.map (rowEquiv (m96GL m1 * t16GL 0)).toLinearMap, ⟨e₀, he₀, rfl⟩,
        (hmap_lift e₀).symm⟩
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      exact ⟨(e₀.map (rowEquiv (m96GL m1 * t16GL t1)).toLinearMap).map phi1Sub,
        ⟨e₀.map (rowEquiv (m96GL m1 * t16GL t1)).toLinearMap, ⟨e₀, he₀, rfl⟩, rfl⟩,
        hmap_lift e₀⟩
  have hQ2_3 : ptQ2_6 ∈ hyperplaneSpecialPts hE3.isRegular h2Sub := by
    have hfix : mapVertex (rowEquiv (liftT16GL t1)) ptQ2_6 = ptQ2_6 := by
      have hQ2_r1 : ptQ2_6.1 ≤ r1Sub6 := by
        rw [coe_ptQ2_6, r1Sub6_def]
        refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
        have h14 : vec6Equiv.symm (14 : Fin 64) = vec6Equiv.symm 4 + vec6Equiv.symm 10 :=
          vec6_add_symm 4 10
        rw [SetLike.mem_coe, h14]
        exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hr1_sig : r1Sub6 ≤ sigma0Sub := by
        rw [r1Sub6_eq_map_r1Sub5, sigma0Sub_eq_map_badexSolid1]
        exact Submodule.map_mono (badexLines_inter_badexSolid1.symm.subset rfl).2
      have hQ2_h0 : ptQ2_6.1 ≤ h0Sub :=
        hQ2_r1.trans (hr1_sig.trans (sigma0Sub_def ▸ inf_le_left))
      apply Subtype.ext
      rw [coe_mapVertex]
      ext z
      simp only [Submodule.mem_map, LinearEquiv.coe_coe]
      exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rwa [← hxz, liftT16GL_fix_h0 t1 (hQ2_h0 hx)],
        fun hz ↦ ⟨z, hz, liftT16GL_fix_h0 t1 (hQ2_h0 hz)⟩⟩
    rw [mem_hyperplaneSpecialPts_iff, ← hfix,
      hE2.isRegular.nhdSubspace_map hE3.isRegular (rowEquiv (liftT16GL t1)) rfl ptQ2_6,
      ← liftT16GL_preserves_h2Sub t1]
    exact Submodule.map_mono (mem_hyperplaneSpecialPts_iff.mp hQ2_2)
  obtain ⟨m2, t2, hH2_3⟩ := hyperplaneLines_standard_from_badex_and_special hE3 hH0_3 finrank_h2Sub
    hS02 h2_ne0 phi2Sub_def phi2Sub_injective badexSolid1_map_phi2Sub r1Sub5_map_phi2Sub hQ2_3
    badexP3_map_phi2Sub
  exact (hpe0.trans (hpe1.trans (hpe2.trans hpe3))).trans
    (projEquiv_singerDezaGraph1_of_standard_hyperplanes hE3 hH0_3 hH1_3 hH2_3)

/-- **Classification theorem for $(6, 2, 1, 0; 2)$ $q$-Deza graphs** (`main.tex`,
lines 675–684): any $(6, 2, 1, 0; 2)$ $q$-Deza graph $\mathcal{E}$ over $\mathbb{F}_2^6$ is
projectively equivalent either to the split Cayley hexagon graph (`splitCayleyGraph`) or to
the Singer $K$-orbit graph (`singerDezaGraph1`). -/
theorem classification_six_two_one_zero
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (hW : Module.finrank (ZMod 2) W = 6)
    {E : Set (Submodule (ZMod 2) W)} (hE : IsQDeza E 2 1 0) :
    ProjEquiv E splitCayleyGraph ∨ ProjEquiv E singerDezaGraph1 := by
  by_cases hcase1 : ∀ H : Submodule (ZMod 2) W, Module.finrank (ZMod 2) H = 5 →
      ∃ P : Vertex (ZMod 2) W, hyperplaneSpecialPts hE.isRegular H ⊆
        {Q : Vertex (ZMod 2) W | Q.1 ≤ hE.isRegular.nhdSubspace P}
  · exact Or.inl (projEquiv_splitCayleyGraph_of_case1 hW hE hcase1)
  · push Not at hcase1
    obtain ⟨H, hH, hnot⟩ := hcase1
    exact Or.inr (projEquiv_singerDezaGraph1_of_case2 hW hE ⟨H, hH, fun P _ ↦ hnot P⟩)

end Case2Classification

end Papers.arxiv_2405_13230
