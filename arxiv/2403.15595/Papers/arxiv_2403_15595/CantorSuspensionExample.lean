module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.ComponentsAndNBO
public import Papers.arxiv_2403_15595.SolenoidAndCantorSpaces

/-!
# Cantor Suspension Example (`main.tex` L858–861)

Formalizes the Section 5 Cantor-suspension counterexample from `arXiv:2403.15595v1` under standard
Lean axioms: `CantorSuspension` is mutually aposyndetic and a Kelley continuum, yet
`cantorSuspensionTwoPointCompact` satisfies `A ∈ ncHyperspace CantorSuspension 1`,
`A ∉ nbHyperspace CantorSuspension 1`, and `A ∉ ccHyperspace CantorSuspension 1`, while
`NC₁(X) ∩ F₁(X) = F₁(X) = CC₁(X) ∩ F₁(X)`.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace Topology

/-! ### Part 1: Cantor Suspension (`CantorSuspension`) -/

section CantorSuspensionExample

private lemma cantorSuspension_bounds (z : CantorSuspension) :
    0 ≤ z.1.2 ∧ z.1.2 ≤ 1 ∧ 0 ≤ z.1.1 ∧ z.1.1 ≤ z.1.2 ∧ z.1.1 ≤ 1 - z.1.2 := by
  obtain ⟨⟨t, c⟩, rfl⟩ := surjective_cantorSuspensionMerid z
  have ht := t.2; have hc := cantorSet_subset_unitInterval c.2
  have hp : 0 ≤ (t : ℝ) * (1 - (t : ℝ)) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hle : (t : ℝ) * (1 - (t : ℝ)) * (c : ℝ) ≤ (t : ℝ) * (1 - (t : ℝ)) :=
    mul_le_of_le_one_right hp hc.2
  rw [cantorSuspensionMerid_coe]; dsimp only
  exact ⟨ht.1, ht.2, mul_nonneg hp hc.1,
    hle.trans (mul_le_of_le_one_right ht.1 (by linarith [ht.1])),
    hle.trans (mul_le_of_le_one_left (sub_nonneg.mpr ht.2) ht.2)⟩

private lemma cantorSuspensionMerid_inj_of_Ioo {t₁ t₂ : unitInterval} {c₁ c₂ : cantorSet}
    (ht₁ : (t₁ : ℝ) ∈ Ioo 0 1)
    (hEq : cantorSuspensionMerid (t₁, c₁) = cantorSuspensionMerid (t₂, c₂)) :
    t₁ = t₂ ∧ c₁ = c₂ := by
  have hcoe := congrArg (Subtype.val : CantorSuspension → ℝ × ℝ) hEq
  rw [cantorSuspensionMerid_coe, cantorSuspensionMerid_coe, Prod.mk.injEq] at hcoe
  obtain rfl : t₁ = t₂ := Subtype.ext hcoe.2
  have hprod : (t₁ : ℝ) * (1 - (t₁ : ℝ)) ≠ 0 :=
    mul_ne_zero ht₁.1.ne' (sub_ne_zero.mpr ht₁.2.ne')
  exact ⟨rfl, Subtype.ext (mul_left_cancel₀ hprod hcoe.1)⟩

private noncomputable def meridSeg (a b : unitInterval) (c : cantorSet) :
    Set CantorSuspension :=
  (fun t : unitInterval ↦ cantorSuspensionMerid (t, c)) '' Icc a b

private lemma isContinuum_meridSeg (a b : unitInterval) (hab : a ≤ b) (c : cantorSet) :
    IsContinuum (meridSeg a b c) :=
  IsContinuum.image (K := Icc a b)
    ⟨⟨a, left_mem_Icc.mpr hab⟩, isCompact_Icc, isConnected_Icc hab⟩
    (by fun_prop : Continuous fun t : unitInterval ↦ cantorSuspensionMerid (t, c)).continuousOn

private lemma isContinuum_merid_Icc_prod (a b : unitInterval) (hab : a ≤ b) (K : Set cantorSet)
    (hK : IsClosed K) (hKne : K.Nonempty) (hjoin : a = 0 ∨ b = 1) :
    IsContinuum (cantorSuspensionMerid '' (Icc a b ×ˢ K)) := by
  have hcomp : IsCompact (cantorSuspensionMerid '' (Icc a b ×ˢ K)) :=
    (isCompact_Icc.prod hK.isCompact).image cantorSuspensionMerid.continuous
  have hcov : cantorSuspensionMerid '' (Icc a b ×ˢ K) = ⋃ c : K, meridSeg a b c.1 := by
    ext z; simp only [meridSeg, mem_image, mem_prod, mem_Icc, mem_iUnion]
    exact ⟨fun ⟨⟨t, c⟩, ⟨ht, hc⟩, hz⟩ ↦ ⟨⟨c, hc⟩, t, ht, hz⟩,
      fun ⟨⟨c, hc⟩, t, ht, hz⟩ ↦ ⟨(t, c), ⟨ht, hc⟩, hz⟩⟩
  obtain ⟨c₀, hc₀⟩ := hKne
  have hne : (cantorSuspensionMerid '' (Icc a b ×ˢ K)).Nonempty :=
    ⟨cantorSuspensionMerid (a, c₀), (a, c₀), ⟨left_mem_Icc.mpr hab, hc₀⟩, rfl⟩
  refine ⟨hne, hcomp, hne, ?_⟩; rw [hcov]
  rcases hjoin with rfl | rfl
  · exact isPreconnected_iUnion ⟨cantorSuspensionNorth, mem_iInter.mpr fun c ↦
      ⟨0, left_mem_Icc.mpr hab, cantorSuspensionMerid_zero c.1⟩⟩ fun c ↦
      (isContinuum_meridSeg 0 b hab c.1).isPreconnected
  · exact isPreconnected_iUnion ⟨cantorSuspensionSouth, mem_iInter.mpr fun c ↦
      ⟨1, right_mem_Icc.mpr hab, cantorSuspensionMerid_one c.1⟩⟩ fun c ↦
      (isContinuum_meridSeg a 1 hab c.1).isPreconnected

private def cantorCyl (N : ℕ) (c₀ : cantorSet) : Set cantorSet :=
  {c | ∀ i < N, cantorSetHomeomorphNatToBool c i = cantorSetHomeomorphNatToBool c₀ i}

private lemma isClopen_cantorCyl (N : ℕ) (c₀ : cantorSet) : IsClopen (cantorCyl N c₀) := by
  have heq : cantorCyl N c₀ = ⋂ i ∈ Finset.range N,
      (fun c : cantorSet ↦ cantorSetHomeomorphNatToBool c i) ⁻¹'
        {cantorSetHomeomorphNatToBool c₀ i} := by ext c; simp [cantorCyl]
  rw [heq]
  exact ⟨isClosed_biInter fun i _ ↦ isClosed_singleton.preimage
      ((continuous_apply i).comp cantorSetHomeomorphNatToBool.continuous),
    (Finset.finite_toSet _).isOpen_biInter fun i _ ↦ (isOpen_discrete _).preimage
      ((continuous_apply i).comp cantorSetHomeomorphNatToBool.continuous)⟩

private lemma exists_cantorCyl_subset {U : Set cantorSet} (hUo : IsOpen U) {c₀ : cantorSet}
    (hc₀ : c₀ ∈ U) : ∃ N : ℕ, cantorCyl N c₀ ⊆ U := by
  let e := cantorSetHomeomorphNatToBool
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp (e.isOpenMap U hUo) (e c₀) ⟨c₀, hc₀, rfl⟩
  refine ⟨I.sup id + 1, fun c hc ↦ ?_⟩
  have hmem : e c ∈ (I : Set ℕ).pi u := fun i hi ↦ by
    simpa [e, hc i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))] using (hu i hi).2
  obtain ⟨c', hc'U, hc'e⟩ := hpi hmem
  exact e.injective hc'e ▸ hc'U

private lemma isOpen_cantorBand (a b : unitInterval) {K : Set cantorSet} (hK : IsClopen K) :
    IsOpen (cantorSuspensionMerid '' (Ioo a b ×ˢ K)) := by
  let F : Set CantorSuspension := cantorSuspensionMerid '' (univ ×ˢ Kᶜ)
  have hF_cl : IsClosed F :=
    ((isCompact_univ.prod hK.compl.isClosed.isCompact).image
      cantorSuspensionMerid.continuous).isClosed
  have heq : cantorSuspensionMerid '' (Ioo a b ×ˢ K) =
      {z : CantorSuspension | (a : ℝ) < z.1.2 ∧ z.1.2 < (b : ℝ)} ∩ Fᶜ := by
    ext z; refine ⟨?_, ?_⟩
    · rintro ⟨⟨t, c⟩, ⟨⟨hat, htb⟩, hcK⟩, rfl⟩
      have htoo : (t : ℝ) ∈ Ioo 0 1 := ⟨lt_of_le_of_lt a.2.1 hat, lt_of_lt_of_le htb b.2.2⟩
      refine ⟨by simpa [cantorSuspensionMerid_coe] using ⟨hat, htb⟩, ?_⟩
      rintro ⟨⟨t', c'⟩, ⟨-, hc'K⟩, hEq⟩
      exact hc'K ((cantorSuspensionMerid_inj_of_Ioo htoo hEq.symm).2 ▸ hcK)
    · rintro ⟨⟨ha, hb⟩, hzF⟩
      obtain ⟨⟨t, c⟩, rfl⟩ := surjective_cantorSuspensionMerid z
      simp only [cantorSuspensionMerid_coe] at ha hb
      exact ⟨(t, c), ⟨⟨ha, hb⟩, by_contra fun hcK ↦ hzF ⟨(t, c), ⟨trivial, hcK⟩, rfl⟩⟩, rfl⟩
  rw [heq]
  exact ((isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
    (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)).inter
    hF_cl.isOpen_compl

/-- Every continuum in `CantorSuspension` containing `(t₀, c₀)` either contains the upper
segment `[0, t₀] × {c₀}`, the lower segment `[t₀, 1] × {c₀}`, or lies entirely inside the
`c₀`-meridian. -/
theorem cantorSuspension_continuum_trichotomy {A : Set CantorSuspension} (hA : IsContinuum A)
    {t₀ : unitInterval} {c₀ : cantorSet} (hpA : cantorSuspensionMerid (t₀, c₀) ∈ A) :
    (∀ t ≤ t₀, cantorSuspensionMerid (t, c₀) ∈ A) ∨
      (∀ t ≥ t₀, cantorSuspensionMerid (t, c₀) ∈ A) ∨
      A ⊆ range (fun t : unitInterval ↦ cantorSuspensionMerid (t, c₀)) := by
  by_contra! hnot; obtain ⟨⟨a, ha_le, haA⟩, ⟨b, hb_ge, hbA⟩, hnot_sub⟩ := hnot
  obtain ⟨z, hzA, hz_not⟩ := not_subset.mp hnot_sub
  have ha_lt : a < t₀ := lt_of_le_of_ne ha_le fun h ↦ haA (h ▸ hpA)
  have hb_gt : t₀ < b := lt_of_le_of_ne hb_ge fun h ↦ hbA (h.symm ▸ hpA)
  let U : Set cantorSet :=
    {c | cantorSuspensionMerid (a, c) ∉ A ∧ cantorSuspensionMerid (b, c) ∉ A}
  have hUo : IsOpen U := (hA.isClosed.isOpen_compl.preimage (by fun_prop)).inter
    (hA.isClosed.isOpen_compl.preimage (by fun_prop))
  obtain ⟨N₀, hN₀⟩ := exists_cantorCyl_subset hUo ⟨haA, hbA⟩
  have hsub : ∀ N ≥ N₀, A ⊆ cantorSuspensionMerid '' (Ioo a b ×ˢ cantorCyl N c₀) := fun N hN ↦ by
    let K := cantorCyl N c₀; have hKc := isClopen_cantorCyl N c₀
    have hKN₀ : K ⊆ U := fun c hc ↦ hN₀ (fun j hj ↦ hc j (lt_of_lt_of_le hj hN))
    have hC_cl : IsClosed (cantorSuspensionMerid '' (Icc a b ×ˢ K)) :=
      ((isCompact_Icc.prod hKc.isClosed.isCompact).image
        cantorSuspensionMerid.continuous).isClosed
    have hEq : (Subtype.val : A → CantorSuspension) ⁻¹'
          (cantorSuspensionMerid '' (Ioo a b ×ˢ K)) =
        Subtype.val ⁻¹' (cantorSuspensionMerid '' (Icc a b ×ˢ K)) := by
      ext ⟨w, hwA⟩; refine ⟨fun ⟨p, hp, hpw⟩ ↦ ⟨p, ⟨Ioo_subset_Icc_self hp.1, hp.2⟩, hpw⟩, ?_⟩
      rintro ⟨⟨t, c⟩, ⟨ht, hcK⟩, rfl⟩
      refine ⟨(t, c), ⟨⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, hcK⟩, rfl⟩
      · rintro rfl; exact (hKN₀ hcK).1 hwA
      · rintro rfl; exact (hKN₀ hcK).2 hwA
    have hclopen : IsClopen ((Subtype.val : A → CantorSuspension) ⁻¹'
        (cantorSuspensionMerid '' (Ioo a b ×ˢ K))) :=
      ⟨hEq ▸ hC_cl.preimage continuous_subtype_val,
        (isOpen_cantorBand a b hKc).preimage continuous_subtype_val⟩
    have : ConnectedSpace A := Subtype.connectedSpace hA.isConnected
    have huniv := hclopen.eq_univ ⟨⟨_, hpA⟩, (t₀, c₀), ⟨⟨ha_lt, hb_gt⟩, fun _ _ ↦ rfl⟩, rfl⟩
    exact fun w hwA ↦ (Set.ext_iff.mp huniv ⟨w, hwA⟩).mpr (mem_univ _)
  obtain ⟨⟨tz, cz⟩, ⟨htz, -⟩, rfl⟩ := hsub N₀ le_rfl hzA
  have htz_oo : (tz : ℝ) ∈ Ioo 0 1 := ⟨lt_of_le_of_lt a.2.1 htz.1, lt_of_lt_of_le htz.2 b.2.2⟩
  have hcz : cz = c₀ := cantorSetHomeomorphNatToBool.injective <| funext fun i ↦ by
    obtain ⟨⟨t', c'⟩, ⟨-, hc'⟩, hEq⟩ := hsub (max N₀ (i + 1)) (le_max_left _ _) hzA
    exact (cantorSuspensionMerid_inj_of_Ioo htz_oo hEq.symm).2 ▸
      hc' i (lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _))
  exact hz_not ⟨tz, hcz ▸ rfl⟩

/-- `CantorSuspension` is mutually aposyndetic. -/
theorem isMutuallyAposyndetic_cantorSuspension : IsMutuallyAposyndetic CantorSuspension := by
  have hlt : ∀ p q : CantorSuspension, p.1.2 < q.1.2 → ∃ A B : Set CantorSuspension,
      IsContinuum A ∧ IsContinuum B ∧ p ∈ interior A ∧ q ∈ interior B ∧ Disjoint A B := by
    intro p q hpq
    let m₁ : ℝ := (2 * p.1.2 + q.1.2) / 3; let m₂ : ℝ := (p.1.2 + 2 * q.1.2) / 3
    have hbp := cantorSuspension_bounds p; have hbq := cantorSuspension_bounds q
    let u₁ : unitInterval := ⟨m₁, by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩
    let u₂ : unitInterval := ⟨m₂, by dsimp [m₂]; linarith, by dsimp [m₂]; linarith⟩
    let A := cantorSuspensionMerid '' (Icc 0 u₁ ×ˢ (univ : Set cantorSet))
    let B := cantorSuspensionMerid '' (Icc u₂ 1 ×ˢ (univ : Set cantorSet))
    have hA_eq : A = {z : CantorSuspension | z.1.2 ≤ m₁} := Set.ext fun z ↦
      ⟨fun ⟨⟨t, _⟩, ⟨ht, _⟩, hEq⟩ ↦ hEq ▸
          by simpa [cantorSuspensionMerid_coe] using (show (t : ℝ) ≤ m₁ from ht.2),
        fun hz ↦ by
          obtain ⟨⟨t, c⟩, rfl⟩ := surjective_cantorSuspensionMerid z
          exact ⟨(t, c), ⟨⟨t.2.1, show (t : ℝ) ≤ m₁ by
            simpa [cantorSuspensionMerid_coe] using hz⟩, trivial⟩, rfl⟩⟩
    have hB_eq : B = {z : CantorSuspension | m₂ ≤ z.1.2} := Set.ext fun z ↦
      ⟨fun ⟨⟨t, _⟩, ⟨ht, _⟩, hEq⟩ ↦ hEq ▸
          by simpa [cantorSuspensionMerid_coe] using (show m₂ ≤ (t : ℝ) from ht.1),
        fun hz ↦ by
          obtain ⟨⟨t, c⟩, rfl⟩ := surjective_cantorSuspensionMerid z
          exact ⟨(t, c), ⟨⟨show m₂ ≤ (t : ℝ) by
            simpa [cantorSuspensionMerid_coe] using hz, t.2.2⟩, trivial⟩, rfl⟩⟩
    refine ⟨A, B, isContinuum_merid_Icc_prod 0 u₁ unitInterval.nonneg' univ isClosed_univ
        ⟨⟨0, zero_mem_cantorSet⟩, trivial⟩ (Or.inl rfl),
      isContinuum_merid_Icc_prod u₂ 1 unitInterval.le_one' univ isClosed_univ
        ⟨⟨0, zero_mem_cantorSet⟩, trivial⟩ (Or.inr rfl),
      mem_interior.mpr ⟨{z | z.1.2 < m₁},
        fun z hz ↦ hA_eq.symm ▸ le_of_lt (show z.1.2 < m₁ from hz),
        isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const,
        by dsimp [m₁]; linarith⟩,
      mem_interior.mpr ⟨{z | m₂ < z.1.2},
        fun z hz ↦ hB_eq.symm ▸ le_of_lt (show m₂ < z.1.2 from hz),
        isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val),
        by dsimp [m₂]; linarith⟩,
      disjoint_left.mpr fun z hzA hzB ↦ by
        rw [hA_eq] at hzA; rw [hB_eq] at hzB; dsimp [m₁, m₂] at hzA hzB; linarith⟩
  rw [isMutuallyAposyndetic_iff]; intro p q hpq
  rcases lt_trichotomy p.1.2 q.1.2 with h1 | hEq | h2
  · exact hlt p q h1
  · obtain ⟨⟨t₁, c₁⟩, rfl⟩ := surjective_cantorSuspensionMerid p
    obtain ⟨⟨t₂, c₂⟩, rfl⟩ := surjective_cantorSuspensionMerid q
    obtain rfl : t₁ = t₂ := Subtype.ext (by simpa [cantorSuspensionMerid_coe] using hEq)
    have ht0 : (t₁ : ℝ) ≠ 0 := fun h0 ↦ hpq (by simp [show t₁ = 0 from Subtype.ext h0])
    have ht1 : (t₁ : ℝ) ≠ 1 := fun h1 ↦ hpq (by simp [show t₁ = 1 from Subtype.ext h1])
    have hc_ne : c₁ ≠ c₂ := fun hc ↦ hpq (by subst hc; rfl)
    have ht_oo : (t₁ : ℝ) ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne t₁.2.1 ht0.symm, lt_of_le_of_ne t₁.2.2 ht1⟩
    let e := cantorSetHomeomorphNatToBool
    obtain ⟨n, hn⟩ := Function.ne_iff.mp (e.injective.ne hc_ne)
    let K₁ : Set cantorSet := {c | e c n = e c₁ n}; let K₂ : Set cantorSet := K₁ᶜ
    have hK₁ : IsClopen K₁ :=
      ⟨isClosed_singleton.preimage ((continuous_apply n).comp e.continuous),
        (isOpen_discrete {e c₁ n}).preimage ((continuous_apply n).comp e.continuous)⟩
    let a : unitInterval := ⟨(t₁ : ℝ) / 2, by linarith [ht_oo.1], by linarith [ht_oo.2]⟩
    let b : unitInterval := ⟨((t₁ : ℝ) + 1) / 2, by linarith [ht_oo.1], by linarith [ht_oo.2]⟩
    have hF₂_cl : IsClosed (cantorSuspensionMerid '' (univ ×ˢ K₂)) :=
      ((isCompact_univ.prod hK₁.compl.isClosed.isCompact).image
        cantorSuspensionMerid.continuous).isClosed
    have hF₁_cl : IsClosed (cantorSuspensionMerid '' (univ ×ˢ K₁)) :=
      ((isCompact_univ.prod hK₁.isClosed.isCompact).image
        cantorSuspensionMerid.continuous).isClosed
    refine ⟨_, _, isContinuum_merid_Icc_prod 0 b unitInterval.nonneg' K₁ hK₁.isClosed ⟨c₁, rfl⟩
        (Or.inl rfl),
      isContinuum_merid_Icc_prod a 1 unitInterval.le_one' K₂ hK₁.compl.isClosed ⟨c₂, hn.symm⟩
        (Or.inr rfl),
      mem_interior.mpr ⟨{z | z.1.2 < (b : ℝ)} ∩ (cantorSuspensionMerid '' (univ ×ˢ K₂))ᶜ,
        fun z ⟨hzb, hzF⟩ ↦ by
          obtain ⟨⟨t, c⟩, rfl⟩ := surjective_cantorSuspensionMerid z
          exact ⟨(t, c), ⟨⟨t.2.1, le_of_lt (by simpa [cantorSuspensionMerid_coe] using hzb)⟩,
            by_contra fun hc ↦ hzF ⟨(t, c), ⟨trivial, hc⟩, rfl⟩⟩, rfl⟩,
        (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const).inter
          hF₂_cl.isOpen_compl,
        ⟨by simp only [mem_ofPred_eq, cantorSuspensionMerid_coe]; dsimp [b]; linarith [ht_oo.2],
          fun ⟨p', hp', hEq'⟩ ↦
          hp'.2 ((cantorSuspensionMerid_inj_of_Ioo ht_oo hEq'.symm).2 ▸ rfl)⟩⟩,
      mem_interior.mpr ⟨{z | (a : ℝ) < z.1.2} ∩ (cantorSuspensionMerid '' (univ ×ˢ K₁))ᶜ,
        fun z ⟨hza, hzF⟩ ↦ by
          obtain ⟨⟨t, c⟩, rfl⟩ := surjective_cantorSuspensionMerid z
          exact ⟨(t, c), ⟨⟨le_of_lt (by simpa [cantorSuspensionMerid_coe] using hza), t.2.2⟩,
            by_contra fun hc ↦ hzF ⟨(t, c), ⟨trivial, by simpa [K₂] using hc⟩, rfl⟩⟩, rfl⟩,
        (isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).inter
          hF₁_cl.isOpen_compl,
        ⟨by simp only [mem_ofPred_eq, cantorSuspensionMerid_coe]; dsimp [a]; linarith [ht_oo.1],
          fun ⟨p', hp', hEq'⟩ ↦
          hn ((cantorSuspensionMerid_inj_of_Ioo ht_oo hEq'.symm).2 ▸ hp'.2).symm⟩⟩,
      disjoint_left.mpr ?_⟩
    rintro z ⟨⟨s₁, d₁⟩, ⟨hs₁, hd₁⟩, hEq₁⟩ ⟨⟨s₂, d₂⟩, ⟨hs₂, hd₂⟩, hEq₂⟩
    have h12 : cantorSuspensionMerid (s₁, d₁) = cantorSuspensionMerid (s₂, d₂) :=
      hEq₁.trans hEq₂.symm
    obtain rfl : s₂ = s₁ := Subtype.ext (by
      simpa [cantorSuspensionMerid_coe] using
        congrArg (fun w : CantorSuspension ↦ w.1.2) h12.symm)
    have hs_oo : (s₂ : ℝ) ∈ Ioo 0 1 :=
      ⟨lt_of_lt_of_le (by dsimp [a]; linarith [ht_oo.1]) hs₂.1,
        lt_of_le_of_lt (show (s₂ : ℝ) ≤ (b : ℝ) from hs₁.2) (by dsimp [b]; linarith [ht_oo.2])⟩
    exact hd₂ ((cantorSuspensionMerid_inj_of_Ioo hs_oo h12.symm).2.symm ▸ hd₁)
  · obtain ⟨B, A, hB, hA, hqB, hpA, hBA⟩ := hlt q p h2
    exact ⟨A, B, hA, hB, hpA, hqB, hBA.symm⟩

private lemma dist_merid_le_of_dist_params {t s : unitInterval} {c₁ c₂ : cantorSet} {η : ℝ}
    (hts : |(t : ℝ) - (s : ℝ)| ≤ η) (hc : |(c₁ : ℝ) - (c₂ : ℝ)| ≤ η) :
    dist (cantorSuspensionMerid (t, c₁)) (cantorSuspensionMerid (s, c₂)) ≤ 2 * η := by
  have ht := t.2; have hs := s.2; have hc₂ := cantorSet_subset_unitInterval c₂.2
  have hη : 0 ≤ η := (abs_nonneg _).trans hts
  have h1 : |(t : ℝ) * (1 - (t : ℝ)) - (s : ℝ) * (1 - (s : ℝ))| ≤ |(t : ℝ) - (s : ℝ)| := by
    rw [show (t : ℝ) * (1 - (t : ℝ)) - (s : ℝ) * (1 - (s : ℝ)) =
      ((t : ℝ) - (s : ℝ)) * (1 - (t : ℝ) - (s : ℝ)) by ring, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _)
      (abs_le.mpr ⟨by linarith [ht.2, hs.2], by linarith [ht.1, hs.1]⟩)
  have ht_le1 : |(t : ℝ) * (1 - (t : ℝ))| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]; nlinarith [ht.1, ht.2]
  have hc_le1 : |(c₂ : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith [hc₂.1], hc₂.2⟩
  have h2 :
      |(t : ℝ) * (1 - (t : ℝ)) * (c₁ : ℝ) - (s : ℝ) * (1 - (s : ℝ)) * (c₂ : ℝ)| ≤ 2 * η := by
    rw [show (t : ℝ) * (1 - (t : ℝ)) * (c₁ : ℝ) - (s : ℝ) * (1 - (s : ℝ)) * (c₂ : ℝ) =
      (t : ℝ) * (1 - (t : ℝ)) * ((c₁ : ℝ) - (c₂ : ℝ)) +
        ((t : ℝ) * (1 - (t : ℝ)) - (s : ℝ) * (1 - (s : ℝ))) * (c₂ : ℝ) by ring]
    calc _ ≤ |(t : ℝ) * (1 - (t : ℝ)) * ((c₁ : ℝ) - (c₂ : ℝ))| +
          |((t : ℝ) * (1 - (t : ℝ)) - (s : ℝ) * (1 - (s : ℝ))) * (c₂ : ℝ)| := abs_add_le _ _
      _ ≤ 1 * η + η * 1 := by
          rw [abs_mul ((t : ℝ) * (1 - (t : ℝ))), abs_mul (_ - _) (c₂ : ℝ)]
          exact add_le_add (mul_le_mul ht_le1 hc (abs_nonneg _) zero_le_one)
            (mul_le_mul (h1.trans hts) hc_le1 (abs_nonneg _) hη)
      _ = 2 * η := by ring
  rw [Subtype.dist_eq, Prod.dist_eq, cantorSuspensionMerid_coe, cantorSuspensionMerid_coe,
    Real.dist_eq, Real.dist_eq]
  exact max_le h2 (hts.trans (by linarith))

private lemma dist_merid_pole_le {p w : CantorSuspension} {t : ℝ}
    (h : (p.1.2 ≤ t ∧ w.1.2 ≤ t) ∨ (1 - t ≤ p.1.2 ∧ 1 - t ≤ w.1.2)) : dist w p ≤ t := by
  have hp := cantorSuspension_bounds p; have hw := cantorSuspension_bounds w
  rw [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  rcases h with ⟨hp1, hw1⟩ | ⟨hp1, hw1⟩ <;>
    exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

private lemma hausdorffDist_union_two_merid {A S₁ S₂ : Set CantorSuspension}
    {p : CantorSuspension} {ε r : ℝ} (hpA : p ∈ A) (hr : 0 ≤ r) (hre : 2 * r < ε)
    (hbd : ∀ w ∈ S₁ ∪ S₂, dist w p ≤ 2 * r) :
    Metric.hausdorffDist A ((A ∪ S₁) ∪ S₂) < ε :=
  (Metric.hausdorffDist_le_of_mem_dist (mul_nonneg zero_le_two hr)
    (fun x hxA ↦ ⟨x, Or.inl (Or.inl hxA), by rw [dist_self]; positivity⟩) fun y hy ↦ by
      rcases hy with (hyA | hy1) | hy2
      · exact ⟨y, hyA, by rw [dist_self]; positivity⟩
      · exact ⟨p, hpA, hbd y (Or.inl hy1)⟩
      · exact ⟨p, hpA, hbd y (Or.inr hy2)⟩).trans_lt hre

/-- `CantorSuspension` is a Kelley continuum. -/
theorem isKelleySpace_cantorSuspension : IsKelleySpace CantorSuspension := by
  rw [isKelleySpace_iff]; intro ε hε
  let r : ℝ := min (ε / 3) (1 / 4)
  have hr_pos : 0 < r := lt_min (by positivity) (by norm_num)
  have hr_eps : 2 * r < ε := by linarith [min_le_left (ε / 3) (1 / 4)]
  let d₀ : ℝ := r * (1 - r)
  have hd₀_pos : 0 < d₀ := mul_pos hr_pos (by linarith [min_le_right (ε / 3) (1 / 4)])
  let δ : ℝ := min (r / 2) (d₀ * ε / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_eps : δ ≤ ε / 4 := by
    have : d₀ ≤ 1 / 4 := by dsimp [d₀]; nlinarith [min_le_right (ε / 3) (1 / 4)]
    exact (min_le_right _ _).trans (by nlinarith)
  refine ⟨δ, hδ_pos, fun p q hpq A hA hpA ↦ ?_⟩
  obtain ⟨⟨tp, cp⟩, rfl⟩ := surjective_cantorSuspensionMerid p
  obtain ⟨⟨tq, cq⟩, rfl⟩ := surjective_cantorSuspensionMerid q
  have hdist_tpq : |(tp : ℝ) - (tq : ℝ)| < δ := by
    simpa [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, cantorSuspensionMerid_coe] using
      (max_lt_iff.mp hpq).2
  have hδ_r : δ ≤ r / 2 := min_le_left _ _
  by_cases hlow : (tp : ℝ) < r
  · let S₁ := meridSeg 0 tp cp; let S₂ := meridSeg 0 tq cq
    have hS₁ := isContinuum_meridSeg 0 tp tp.2.1 cp
    have hS₂ := isContinuum_meridSeg 0 tq tq.2.1 cq
    have hAS₁ : IsPreconnected (A ∪ S₁) := hA.isPreconnected.union'
      ⟨_, hpA, ⟨tp, ⟨tp.2.1, le_rfl⟩, rfl⟩⟩ hS₁.isPreconnected
    refine ⟨(A ∪ S₁) ∪ S₂, ⟨⟨_, Or.inl (Or.inl hpA)⟩,
        (hA.isCompact.union hS₁.isCompact).union hS₂.isCompact, ⟨_, Or.inl (Or.inl hpA)⟩,
        hAS₁.union' ⟨cantorSuspensionNorth, Or.inr ⟨0, ⟨unitInterval.nonneg', tp.2.1⟩,
          cantorSuspensionMerid_zero cp⟩, ⟨0, ⟨unitInterval.nonneg', tq.2.1⟩,
          cantorSuspensionMerid_zero cq⟩⟩ hS₂.isPreconnected⟩,
      Or.inr ⟨tq, ⟨tq.2.1, le_rfl⟩, rfl⟩,
      hausdorffDist_union_two_merid hpA hr_pos.le hr_eps fun w hw ↦
        dist_merid_pole_le (Or.inl ⟨by simp only [cantorSuspensionMerid_coe]; linarith, by
          rcases hw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [cantorSuspensionMerid_coe]
          · exact le_trans ht.2 (by linarith)
          · exact le_trans ht.2 (by linarith [(abs_lt.mp hdist_tpq).1])⟩)⟩
  · by_cases hhigh : 1 - r < (tp : ℝ)
    · let S₁ := meridSeg tp 1 cp; let S₂ := meridSeg tq 1 cq
      have hS₁ := isContinuum_meridSeg tp 1 tp.2.2 cp
      have hS₂ := isContinuum_meridSeg tq 1 tq.2.2 cq
      have hAS₁ : IsPreconnected (A ∪ S₁) := hA.isPreconnected.union'
        ⟨_, hpA, ⟨tp, ⟨le_rfl, tp.2.2⟩, rfl⟩⟩ hS₁.isPreconnected
      refine ⟨(A ∪ S₁) ∪ S₂, ⟨⟨_, Or.inl (Or.inl hpA)⟩,
          (hA.isCompact.union hS₁.isCompact).union hS₂.isCompact, ⟨_, Or.inl (Or.inl hpA)⟩,
          hAS₁.union' ⟨cantorSuspensionSouth, Or.inr ⟨1, ⟨tp.2.2, unitInterval.le_one'⟩,
            cantorSuspensionMerid_one cp⟩, ⟨1, ⟨tq.2.2, unitInterval.le_one'⟩,
            cantorSuspensionMerid_one cq⟩⟩ hS₂.isPreconnected⟩,
        Or.inr ⟨tq, ⟨le_rfl, tq.2.2⟩, rfl⟩,
        hausdorffDist_union_two_merid hpA hr_pos.le hr_eps fun w hw ↦
          dist_merid_pole_le (Or.inr ⟨by simp only [cantorSuspensionMerid_coe]; linarith, by
            rcases hw with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;> simp only [cantorSuspensionMerid_coe]
            · linarith [show (tp : ℝ) ≤ (t : ℝ) from ht.1, hr_pos]
            · linarith [show (tq : ℝ) ≤ (t : ℝ) from ht.1, (abs_lt.mp hdist_tpq).2]⟩)⟩
    · push Not at hlow hhigh
      have hd₀_le : d₀ ≤ (tp : ℝ) * (1 - (tp : ℝ)) := by
        dsimp [d₀]; nlinarith [min_le_right (ε / 3) (1 / 4)]
      have hdist_fst : |(tp : ℝ) * (1 - (tp : ℝ)) * (cp : ℝ) -
          (tq : ℝ) * (1 - (tq : ℝ)) * (cq : ℝ)| < δ := by
        simpa [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, cantorSuspensionMerid_coe] using
          (max_lt_iff.mp hpq).1
      have hdiff_t : |(tp : ℝ) * (1 - (tp : ℝ)) - (tq : ℝ) * (1 - (tq : ℝ))| < δ := by
        rw [show (tp : ℝ) * (1 - (tp : ℝ)) - (tq : ℝ) * (1 - (tq : ℝ)) =
          ((tp : ℝ) - (tq : ℝ)) * (1 - (tp : ℝ) - (tq : ℝ)) by ring, abs_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _)
          (abs_le.mpr ⟨by linarith [tp.2.2, tq.2.2], by linarith [tp.2.1, tq.2.1]⟩)) hdist_tpq
      have hc_dist : |(cp : ℝ) - (cq : ℝ)| < ε / 4 := by
        have hcq := cantorSet_subset_unitInterval cq.2
        have hmul : (tp : ℝ) * (1 - (tp : ℝ)) * |(cp : ℝ) - (cq : ℝ)| < 2 * δ := by
          rw [← abs_of_nonneg (mul_nonneg tp.2.1 (sub_nonneg.mpr tp.2.2)), ← abs_mul,
            show (tp : ℝ) * (1 - (tp : ℝ)) * ((cp : ℝ) - (cq : ℝ)) =
              ((tp : ℝ) * (1 - (tp : ℝ)) * (cp : ℝ) - (tq : ℝ) * (1 - (tq : ℝ)) * (cq : ℝ)) -
              ((tp : ℝ) * (1 - (tp : ℝ)) - (tq : ℝ) * (1 - (tq : ℝ))) * (cq : ℝ) by ring]
          refine (abs_sub _ _).trans_lt ?_
          rw [two_mul, abs_mul]
          exact add_lt_add hdist_fst ((mul_le_of_le_one_right (abs_nonneg _)
            (abs_le.mpr ⟨by linarith [hcq.1], hcq.2⟩)).trans_lt hdiff_t)
        have h2δ : 2 * δ ≤ d₀ * (ε / 4) := by
          have := min_le_right (r / 2) (d₀ * ε / 8); dsimp [δ] at *; linarith
        exact (mul_lt_mul_iff_right₀ hd₀_pos).mp
          (((mul_le_mul_of_nonneg_right hd₀_le (abs_nonneg _)).trans_lt hmul).trans_le h2δ)
      have hdist_c (t : unitInterval) :
          dist (cantorSuspensionMerid (t, cq)) (cantorSuspensionMerid (t, cp)) ≤ ε / 2 :=
        (dist_merid_le_of_dist_params (η := ε / 4) (by rw [sub_self, abs_zero]; positivity)
          (by rw [abs_sub_comm]; exact hc_dist.le)).trans (by linarith)
      rcases cantorSuspension_continuum_trichotomy hA hpA with hup | hdown | hmer
      · let S := meridSeg 0 tq cq; have hS := isContinuum_meridSeg 0 tq tq.2.1 cq
        have hNA : cantorSuspensionNorth ∈ A := cantorSuspensionMerid_zero cp ▸ hup 0 tp.2.1
        have hNS : cantorSuspensionNorth ∈ S :=
          ⟨0, ⟨unitInterval.nonneg', tq.2.1⟩, cantorSuspensionMerid_zero cq⟩
        refine ⟨A ∪ S, ⟨⟨_, Or.inl hNA⟩, hA.isCompact.union hS.isCompact, ⟨_, Or.inl hNA⟩,
            hA.isPreconnected.union' ⟨cantorSuspensionNorth, hNA, hNS⟩ hS.isPreconnected⟩,
          Or.inr ⟨tq, ⟨tq.2.1, le_rfl⟩, rfl⟩,
          (Metric.hausdorffDist_le_of_mem_dist (r := ε / 2) (by positivity)
            (fun x hxA ↦ ⟨x, Or.inl hxA, by rw [dist_self]; positivity⟩)
            fun y hyB ↦ ?_).trans_lt (by linarith [hε])⟩
        rcases hyB with hyA | ⟨t, ht, rfl⟩
        · exact ⟨y, hyA, by rw [dist_self]; positivity⟩
        · by_cases htle : t ≤ tp
          · exact ⟨cantorSuspensionMerid (t, cp), hup t htle, hdist_c t⟩
          · push Not at htle
            have hdt : |(t : ℝ) - (tp : ℝ)| ≤ ε / 4 := by
              rw [abs_of_pos (sub_pos.mpr (show (tp : ℝ) < t from htle))]
              exact (by linarith [(abs_lt.mp hdist_tpq).1, show (t : ℝ) ≤ tq from ht.2] :
                (t : ℝ) - (tp : ℝ) ≤ δ).trans hδ_eps
            exact ⟨cantorSuspensionMerid (tp, cp), hpA, (dist_merid_le_of_dist_params hdt
              (by simpa [abs_sub_comm] using hc_dist.le)).trans (by linarith)⟩
      · let S := meridSeg tq 1 cq; have hS := isContinuum_meridSeg tq 1 tq.2.2 cq
        have hSA : cantorSuspensionSouth ∈ A := cantorSuspensionMerid_one cp ▸ hdown 1 tp.2.2
        have hSS : cantorSuspensionSouth ∈ S :=
          ⟨1, ⟨tq.2.2, unitInterval.le_one'⟩, cantorSuspensionMerid_one cq⟩
        refine ⟨A ∪ S, ⟨⟨_, Or.inl hSA⟩, hA.isCompact.union hS.isCompact, ⟨_, Or.inl hSA⟩,
            hA.isPreconnected.union' ⟨cantorSuspensionSouth, hSA, hSS⟩ hS.isPreconnected⟩,
          Or.inr ⟨tq, ⟨le_rfl, tq.2.2⟩, rfl⟩,
          (Metric.hausdorffDist_le_of_mem_dist (r := ε / 2) (by positivity)
            (fun x hxA ↦ ⟨x, Or.inl hxA, by rw [dist_self]; positivity⟩)
            fun y hyB ↦ ?_).trans_lt (by linarith [hε])⟩
        rcases hyB with hyA | ⟨t, ht, rfl⟩
        · exact ⟨y, hyA, by rw [dist_self]; positivity⟩
        · by_cases htle : tp ≤ t
          · exact ⟨cantorSuspensionMerid (t, cp), hdown t htle, hdist_c t⟩
          · push Not at htle
            have hdt : |(t : ℝ) - (tp : ℝ)| ≤ ε / 4 := by
              rw [abs_of_neg (sub_neg.mpr (show (t : ℝ) < tp from htle)), neg_sub]
              exact (by linarith [(abs_lt.mp hdist_tpq).2, show (tq : ℝ) ≤ t from ht.1] :
                (tp : ℝ) - (t : ℝ) ≤ δ).trans hδ_eps
            exact ⟨cantorSuspensionMerid (tp, cp), hpA, (dist_merid_le_of_dist_params hdt
              (by simpa [abs_sub_comm] using hc_dist.le)).trans (by linarith)⟩
      · let f₀ : unitInterval → CantorSuspension := fun t ↦ cantorSuspensionMerid (t, cp)
        have hf₀_ind : Topology.IsInducing f₀ :=
          ((by fun_prop : Continuous f₀).isClosedEmbedding fun t₁ t₂ hEq ↦ Subtype.ext (by
            simpa [f₀, cantorSuspensionMerid_coe] using
              congrArg (fun w : CantorSuspension ↦ w.1.2) hEq)).isEmbedding.isInducing
        let I_A : Set unitInterval := f₀ ⁻¹' A
        have hIA_img : f₀ '' I_A = A := image_preimage_eq_iff.mpr hmer
        let J : Set unitInterval := Icc (min tp tq) (max tp tq)
        have hIJ_cont : IsContinuum (I_A ∪ J) :=
          ⟨⟨tp, Or.inl hpA⟩, (hf₀_ind.isCompact_iff.mpr (hIA_img.symm ▸ hA.isCompact)).union
              isCompact_Icc, ⟨tp, Or.inl hpA⟩,
            (hf₀_ind.isPreconnected_image.mp (hIA_img.symm ▸ hA.isPreconnected)).union'
              ⟨tp, hpA, min_le_left _ _, le_max_left _ _⟩
              (isConnected_Icc min_le_max).isPreconnected⟩
        let fq : unitInterval → CantorSuspension := fun t ↦ cantorSuspensionMerid (t, cq)
        refine ⟨fq '' (I_A ∪ J), hIJ_cont.image (by fun_prop : Continuous fq).continuousOn,
          ⟨tq, Or.inr ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩,
          (Metric.hausdorffDist_le_of_mem_dist (r := ε / 2) (by positivity) (fun x hxA ↦ ?_)
            (fun y hyB ↦ ?_)).trans_lt (by linarith [hε])⟩
        · obtain ⟨t, ht, rfl⟩ := hmer hxA
          exact ⟨fq t, ⟨t, Or.inl hxA, rfl⟩, dist_comm (f₀ t) (fq t) ▸ hdist_c t⟩
        · obtain ⟨t, (ht | ht), rfl⟩ := hyB
          · exact ⟨f₀ t, ht, hdist_c t⟩
          · dsimp only [J] at ht
            have hlo : (tp : ℝ) - δ ≤ t := by
              rcases min_le_iff.mp ht.1 with h | h
              · linarith [hδ_pos, show (tp : ℝ) ≤ t from h]
              · linarith [(abs_lt.mp hdist_tpq).2, show (tq : ℝ) ≤ t from h]
            have hhi : (t : ℝ) ≤ tp + δ := by
              rcases le_max_iff.mp ht.2 with h | h
              · linarith [hδ_pos, show (t : ℝ) ≤ tp from h]
              · linarith [(abs_lt.mp hdist_tpq).1, show (t : ℝ) ≤ tq from h]
            exact ⟨f₀ tp, hpA, (dist_merid_le_of_dist_params ((abs_le.mpr
              ⟨by linarith, by linarith⟩).trans hδ_eps)
              (by simpa [abs_sub_comm] using hc_dist.le)).trans (by linarith)⟩

/-- Two-point subset `{(1 / 3, 0), (2 / 3, 0)}` on the `0`-meridian of `CantorSuspension`. -/
noncomputable def cantorSuspensionTwoPointSet : Set CantorSuspension :=
  {cantorSuspensionMerid (⟨1 / 3, by norm_num, by norm_num⟩, ⟨0, zero_mem_cantorSet⟩),
    cantorSuspensionMerid (⟨2 / 3, by norm_num, by norm_num⟩, ⟨0, zero_mem_cantorSet⟩)}

lemma cantorSuspensionTwoPointSet_def : cantorSuspensionTwoPointSet =
    {cantorSuspensionMerid (⟨1 / 3, by norm_num, by norm_num⟩, ⟨0, zero_mem_cantorSet⟩),
      cantorSuspensionMerid (⟨2 / 3, by norm_num, by norm_num⟩, ⟨0, zero_mem_cantorSet⟩)} := by
  rfl

@[simp, grind =] lemma mem_cantorSuspensionTwoPointSet_iff {z : CantorSuspension} :
    z ∈ cantorSuspensionTwoPointSet ↔
      z = cantorSuspensionMerid (⟨1 / 3, by norm_num, by norm_num⟩, ⟨0, zero_mem_cantorSet⟩) ∨
        z = cantorSuspensionMerid (⟨2 / 3, by norm_num, by norm_num⟩,
        ⟨0, zero_mem_cantorSet⟩) := by
  rw [cantorSuspensionTwoPointSet_def, mem_insert_iff, mem_singleton_iff]

/-- The two-point compact subset `cantorSuspensionTwoPointSet` in
`NonemptyCompacts CantorSuspension`. -/
noncomputable def cantorSuspensionTwoPointCompact : NonemptyCompacts CantorSuspension where
  carrier := cantorSuspensionTwoPointSet
  isCompact' := (finite_singleton _).insert _ |>.isCompact
  nonempty' := ⟨_, mem_cantorSuspensionTwoPointSet_iff.mpr (Or.inl rfl)⟩

@[simp, grind =] lemma coe_cantorSuspensionTwoPointCompact :
    (cantorSuspensionTwoPointCompact : Set CantorSuspension) = cantorSuspensionTwoPointSet := by
  rfl

/-- `cantorSuspensionTwoPointCompact` does not separate `CantorSuspension` (`∈ NC₁(X)`). -/
theorem cantorSuspensionTwoPointCompact_mem_ncHyperspace_one :
    cantorSuspensionTwoPointCompact ∈ ncHyperspace CantorSuspension 1 := by
  rw [mem_ncHyperspace_iff, Nat.cast_one, enatCard_connectedComponents_le_one_iff_isPreconnected]
  let c₀ : cantorSet := ⟨0, zero_mem_cantorSet⟩
  let c₁ : cantorSet := ⟨1 / 4, quarter_mem_cantorSet⟩
  have hc₁_ne : c₁ ≠ c₀ := fun h ↦ by
    have := congrArg (Subtype.val : cantorSet → ℝ) h; norm_num [c₁, c₀] at this
  let t₁₃ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let t₂₃ : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let M : cantorSet → Set CantorSuspension := fun c ↦ meridSeg 0 1 c
  let U_lo : Set CantorSuspension :=
    (fun t : unitInterval ↦ cantorSuspensionMerid (t, c₀)) '' Iio t₁₃
  let U_hi : Set CantorSuspension :=
    (fun t : unitInterval ↦ cantorSuspensionMerid (t, c₀)) '' Ioi t₂₃
  have hU_lo_conn : IsPreconnected U_lo := by
    have heq : U_lo = ⋃ s : Iio t₁₃, meridSeg 0 s.1 c₀ := by
      ext z; simp only [U_lo, meridSeg, mem_image, mem_Iio, mem_Icc, mem_iUnion]
      exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨⟨t, ht⟩, t, ⟨t.2.1, le_rfl⟩, hz⟩,
        fun ⟨⟨s, hs⟩, t, ht, hz⟩ ↦ ⟨t, lt_of_le_of_lt ht.2 hs, hz⟩⟩
    rw [heq]; exact isPreconnected_iUnion ⟨cantorSuspensionNorth, mem_iInter.mpr fun s ↦
      ⟨0, ⟨unitInterval.nonneg', s.1.2.1⟩, cantorSuspensionMerid_zero c₀⟩⟩ fun s ↦
      (isContinuum_meridSeg 0 s.1 s.1.2.1 c₀).isPreconnected
  have hU_hi_conn : IsPreconnected U_hi := by
    have heq : U_hi = ⋃ s : Ioi t₂₃, meridSeg s.1 1 c₀ := by
      ext z; simp only [U_hi, meridSeg, mem_image, mem_Ioi, mem_Icc, mem_iUnion]
      exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨⟨t, ht⟩, t, ⟨le_rfl, t.2.2⟩, hz⟩,
        fun ⟨⟨s, hs⟩, t, ht, hz⟩ ↦ ⟨t, lt_of_lt_of_le hs ht.1, hz⟩⟩
    rw [heq]; exact isPreconnected_iUnion ⟨cantorSuspensionSouth, mem_iInter.mpr fun s ↦
      ⟨1, ⟨s.1.2.2, unitInterval.le_one'⟩, cantorSuspensionMerid_one c₀⟩⟩ fun s ↦
      (isContinuum_meridSeg s.1 1 s.1.2.2 c₀).isPreconnected
  let S : Set CantorSuspension :=
    ((M c₁ ∪ ⋃ c : {c : cantorSet // c ≠ c₀}, M c.1) ∪ U_lo) ∪ U_hi
  have hS_sub : S ⊆ (cantorSuspensionTwoPointCompact : Set CantorSuspension)ᶜ := by
    rw [coe_cantorSuspensionTwoPointCompact]
    have hM_disj : ∀ {c : cantorSet}, c ≠ c₀ → M c ⊆ cantorSuspensionTwoPointSetᶜ := by
      rintro c hc _ ⟨t, -, rfl⟩ hA
      rcases mem_cantorSuspensionTwoPointSet_iff.mp hA with h1 | h2
      · have ht : (t : ℝ) = 1 / 3 := by
          simpa [cantorSuspensionMerid_coe] using congrArg (fun w : CantorSuspension ↦ w.1.2) h1
        exact hc (cantorSuspensionMerid_inj_of_Ioo ⟨by linarith, by linarith⟩ h1).2
      · have ht : (t : ℝ) = 2 / 3 := by
          simpa [cantorSuspensionMerid_coe] using congrArg (fun w : CantorSuspension ↦ w.1.2) h2
        exact hc (cantorSuspensionMerid_inj_of_Ioo ⟨by linarith, by linarith⟩ h2).2
    rintro z (((hz | hz) | hz) | hz)
    · exact hM_disj hc₁_ne hz
    · obtain ⟨⟨c, hc⟩, hcM⟩ := mem_iUnion.mp hz; exact hM_disj hc hcM
    · obtain ⟨t, ht, rfl⟩ := hz; intro hA; have hlt : (t : ℝ) < 1 / 3 := ht
      rcases mem_cantorSuspensionTwoPointSet_iff.mp hA with h | h <;>
        (have h' := congrArg (fun w : CantorSuspension ↦ w.1.2) h;
          simp only [cantorSuspensionMerid_coe] at h'; linarith)
    · obtain ⟨t, ht, rfl⟩ := hz; intro hA; have hgt : 2 / 3 < (t : ℝ) := ht
      rcases mem_cantorSuspensionTwoPointSet_iff.mp hA with h | h <;>
        (have h' := congrArg (fun w : CantorSuspension ↦ w.1.2) h;
          simp only [cantorSuspensionMerid_coe] at h'; linarith)
  have hS_pre : IsPreconnected S := by
    have hN : cantorSuspensionNorth ∈ M c₁ :=
      ⟨0, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, cantorSuspensionMerid_zero c₁⟩
    have hS : cantorSuspensionSouth ∈ M c₁ :=
      ⟨1, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, cantorSuspensionMerid_one c₁⟩
    have hU : IsPreconnected (⋃ c : {c : cantorSet // c ≠ c₀}, M c.1) :=
      isPreconnected_iUnion ⟨cantorSuspensionNorth, mem_iInter.mpr fun c ↦
        ⟨0, ⟨unitInterval.nonneg', unitInterval.le_one'⟩, cantorSuspensionMerid_zero c.1⟩⟩
        fun c ↦ (isContinuum_meridSeg 0 1 zero_le_one c.1).isPreconnected
    have hN_U : cantorSuspensionNorth ∈ ⋃ c : {c : cantorSet // c ≠ c₀}, M c.1 :=
      mem_iUnion.mpr ⟨⟨c₁, hc₁_ne⟩, hN⟩
    have h12 : IsPreconnected (M c₁ ∪ ⋃ c : {c : cantorSet // c ≠ c₀}, M c.1) :=
      (isContinuum_meridSeg 0 1 zero_le_one c₁).isPreconnected.union'
        ⟨cantorSuspensionNorth, hN, hN_U⟩ hU
    have h123 : IsPreconnected ((M c₁ ∪ ⋃ c : {c : cantorSet // c ≠ c₀}, M c.1) ∪ U_lo) :=
      h12.union' ⟨cantorSuspensionNorth, Or.inl hN,
        ⟨0, show (0 : ℝ) < 1 / 3 by norm_num, cantorSuspensionMerid_zero c₀⟩⟩ hU_lo_conn
    exact h123.union' ⟨cantorSuspensionSouth, Or.inl (Or.inl hS),
      ⟨1, show (2 / 3 : ℝ) < 1 by norm_num, cantorSuspensionMerid_one c₀⟩⟩ hU_hi_conn
  have hsub_cl : (cantorSuspensionTwoPointCompact : Set CantorSuspension)ᶜ ⊆ closure S := by
    intro z hz; rw [coe_cantorSuspensionTwoPointCompact, mem_compl_iff,
      mem_cantorSuspensionTwoPointSet_iff, not_or] at hz
    obtain ⟨⟨t, c⟩, rfl⟩ := surjective_cantorSuspensionMerid z
    by_cases hcc₀ : c = c₀
    · subst hcc₀
      rcases lt_or_gt_of_ne (show t ≠ t₁₃ from fun h ↦ hz.1 (h ▸ rfl)) with hlt | hgt
      · exact subset_closure (Or.inl (Or.inr ⟨t, hlt, rfl⟩))
      · rcases lt_or_gt_of_ne (show t ≠ t₂₃ from fun h ↦ hz.2 (h ▸ rfl)) with hlt2 | hgt2
        · rw [mem_closure_iff]; intro W hWo hzW
          have hV_ne : ¬ {d : cantorSet | cantorSuspensionMerid (t, d) ∈ W} ⊆ {c₀} := fun hs ↦ by
            have := interior_maximal hs (hWo.preimage
              (cantorSuspensionMerid.continuous.comp (continuous_const.prodMk continuous_id))) hzW
            rw [interior_singleton_cantorSet] at this; exact this
          obtain ⟨d, hdV, hdc₀⟩ := not_subset.mp hV_ne
          exact ⟨cantorSuspensionMerid (t, d), hdV, Or.inl (Or.inl (Or.inr
            (mem_iUnion.mpr ⟨⟨d, hdc₀⟩, t, ⟨t.2.1, t.2.2⟩, rfl⟩)))⟩
        · exact subset_closure (Or.inr ⟨t, hgt2, rfl⟩)
    · exact subset_closure (Or.inl (Or.inl (Or.inr
        (mem_iUnion.mpr ⟨⟨c, hcc₀⟩, t, ⟨t.2.1, t.2.2⟩, rfl⟩))))
  exact hS_pre.subset_closure hS_sub hsub_cl

/-- `cantorSuspensionTwoPointCompact` does not belong to `nbHyperspace CantorSuspension 1`. -/
theorem cantorSuspensionTwoPointCompact_notMem_nbHyperspace_one :
    cantorSuspensionTwoPointCompact ∉ nbHyperspace CantorSuspension 1 := by
  intro hnb
  have hnot_mem : ∀ z : CantorSuspension, z.1.2 ≠ 1 / 3 → z.1.2 ≠ 2 / 3 →
      z ∉ (cantorSuspensionTwoPointCompact : Set CantorSuspension) := fun z h1 h2 hA ↦ by
    rw [coe_cantorSuspensionTwoPointCompact, mem_cantorSuspensionTwoPointSet_iff] at hA
    rcases hA with rfl | rfl
    · exact h1 (by simp [cantorSuspensionMerid_coe])
    · exact h2 (by simp [cantorSuspensionMerid_coe])
  have hAu : (cantorSuspensionTwoPointCompact : Set CantorSuspension) ≠ univ := fun hEq ↦
    hnot_mem cantorSuspensionNorth (by norm_num) (by norm_num) (hEq ▸ mem_univ _)
  have hQ3 := (isDegQ3_subtype_iff_of_isOpen
    cantorSuspensionTwoPointCompact.isCompact.isClosed.isOpen_compl).mp
    ((mem_nbHyperspace_iff.mp hnb).resolve_left hAu)
  let c₀ : cantorSet := ⟨0, zero_mem_cantorSet⟩
  let t₁₃ : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let t₁₂ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let t₂₃ : unitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let x := cantorSuspensionMerid (t₁₂, c₀)
  have hxA : x ∈ (cantorSuspensionTwoPointCompact : Set CantorSuspension)ᶜ :=
    hnot_mem x (by rw [cantorSuspensionMerid_coe]; norm_num [t₁₂])
      (by rw [cantorSuspensionMerid_coe]; norm_num [t₁₂])
  obtain ⟨B, -, hB_fin, -, hB_card, hxB, hB⟩ := hQ3.2 x hxA
  have hB_eq : B = {x} := (Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hxB)
    (hB_card.trans (ncard_singleton x).symm.le) hB_fin).symm
  let U : Set CantorSuspension := {z | z.1.2 < 1 / 4}
  obtain ⟨D, hD, hDA, ⟨b, hbB, hbD⟩, ⟨u, huD, huU⟩⟩ := hB U
    (isOpen_lt (continuous_snd.comp continuous_subtype_val) continuous_const)
    ⟨cantorSuspensionNorth, by simp [U]⟩
    fun z hz ↦ hnot_mem z (by linarith [show z.1.2 < 1 / 4 from hz])
      (by linarith [show z.1.2 < 1 / 4 from hz])
  rw [hB_eq, mem_singleton_iff] at hbB; subst hbB
  rcases cantorSuspension_continuum_trichotomy hD hbD with hup | hdown | hmer
  · exact hDA (hup t₁₃ (by change (1 / 3 : ℝ) ≤ 1 / 2; norm_num))
      (mem_cantorSuspensionTwoPointSet_iff.mpr (Or.inl rfl))
  · exact hDA (hdown t₂₃ (by change (1 / 2 : ℝ) ≤ 2 / 3; norm_num))
      (mem_cantorSuspensionTwoPointSet_iff.mpr (Or.inr rfl))
  · have hconn : IsPreconnected ((fun w : CantorSuspension ↦ w.1.2) '' D) :=
      hD.isPreconnected.image _ (continuous_snd.comp continuous_subtype_val).continuousOn
    obtain ⟨w, hwD, hw_eq⟩ := hconn.ordConnected.out ⟨u, huD, rfl⟩ ⟨x, hbD, rfl⟩
      (show (1 / 3 : ℝ) ∈ Icc u.1.2 x.1.2 from
        ⟨le_of_lt (lt_trans (show u.1.2 < 1 / 4 from huU) (by norm_num)),
          by dsimp only [x]; rw [cantorSuspensionMerid_coe]; norm_num [t₁₂]⟩)
    obtain ⟨t, ht_eq⟩ := hmer hwD
    have htw : t = t₁₃ := Subtype.ext (by
      have h' := congrArg (fun z : CantorSuspension ↦ z.1.2) ht_eq
      simp only [cantorSuspensionMerid_coe] at h'
      dsimp [t₁₃]; linarith [show w.1.2 = 1 / 3 from hw_eq])
    exact hDA hwD (mem_cantorSuspensionTwoPointSet_iff.mpr (Or.inl (ht_eq ▸ htw ▸ rfl)))

/-- `cantorSuspensionTwoPointCompact` does not belong to `ccHyperspace CantorSuspension 1`. -/
theorem cantorSuspensionTwoPointCompact_notMem_ccHyperspace_one :
    cantorSuspensionTwoPointCompact ∉ ccHyperspace CantorSuspension 1 :=
  fun hcc ↦ cantorSuspensionTwoPointCompact_notMem_nbHyperspace_one <|
    nwcHyperspace_subset_nbHyperspace (ccHyperspace_subset_nwcHyperspace hcc)

/-- Every singleton in `CantorSuspension` belongs to `ccHyperspace CantorSuspension 1`. -/
theorem singletonsHyperspace_subset_ccHyperspace_one_cantorSuspension :
    singletonsHyperspace CantorSuspension ⊆ ccHyperspace CantorSuspension 1 := by
  intro A hA; obtain ⟨p, rfl⟩ := mem_singletonsHyperspace_iff.mp hA
  let b : CantorSuspension :=
    if p = cantorSuspensionNorth then cantorSuspensionSouth else cantorSuspensionNorth
  have hbp : b ≠ p := by
    by_cases hpN : p = cantorSuspensionNorth
    · subst hpN; have hb : b = cantorSuspensionSouth := by simp [b]
      rw [hb]; intro h
      have := congrArg (fun w : CantorSuspension ↦ w.1.2) h; norm_num at this
    · simp [b, hpN, Ne.symm]
  refine mem_ccHyperspace_iff.mpr (Or.inr ((isDegQ1_subtype_iff_of_isOpen
    isClosed_singleton.isOpen_compl).mpr ⟨{b}, singleton_nonempty b, finite_singleton b,
      singleton_subset_iff.mpr hbp, (ncard_singleton b).le, fun y hy ↦ ?_⟩))
  obtain ⟨K_y, hK_y, hK_sub, hy_int⟩ := isAposyndeticAtWith_iff.mp
    (isAposyndeticAt_iff.mp (isAposyndetic_iff.mp
      isMutuallyAposyndetic_cantorSuspension.isAposyndetic y) p (Ne.symm hy))
  have hjoin : ∃ L : Set CantorSuspension, IsContinuum L ∧ L ⊆ ({p} : Set CantorSuspension)ᶜ ∧
      y ∈ L ∧ b ∈ L := by
    obtain ⟨⟨ty, cy⟩, rfl⟩ := surjective_cantorSuspensionMerid y
    by_cases hpN : p = cantorSuspensionNorth
    · subst hpN; have hb_eq : b = cantorSuspensionSouth := by simp [b]
      have hy0 : ty ≠ 0 := fun h ↦ hy (by subst h; simp)
      refine ⟨meridSeg ty 1 cy, isContinuum_meridSeg ty 1 ty.2.2 cy, ?_,
        ⟨ty, ⟨le_rfl, ty.2.2⟩, rfl⟩,
        hb_eq ▸ ⟨1, ⟨ty.2.2, unitInterval.le_one'⟩, cantorSuspensionMerid_one cy⟩⟩
      rintro _ ⟨t, ht, rfl⟩ hN
      exact hy0 (le_antisymm (cantorSuspensionMerid_eq_north_iff.mp hN ▸ ht.1) ty.2.1)
    · have hb_eq : b = cantorSuspensionNorth := by simp [b, hpN]
      obtain ⟨⟨tp, cp⟩, rfl⟩ := surjective_cantorSuspensionMerid p
      by_cases hpS : cantorSuspensionMerid (tp, cp) = cantorSuspensionSouth
      · rw [hpS] at hy ⊢; have hy1 : ty ≠ 1 := fun h ↦ hy (by subst h; simp)
        refine ⟨meridSeg 0 ty cy, isContinuum_meridSeg 0 ty ty.2.1 cy, ?_,
          ⟨ty, ⟨ty.2.1, le_rfl⟩, rfl⟩,
          hb_eq ▸ ⟨0, ⟨unitInterval.nonneg', ty.2.1⟩, cantorSuspensionMerid_zero cy⟩⟩
        rintro _ ⟨t, ht, rfl⟩ hS
        exact hy1 (le_antisymm ty.2.2 (cantorSuspensionMerid_eq_south_iff.mp hS ▸ ht.2))
      · have htp_oo : (tp : ℝ) ∈ Ioo 0 1 := ⟨lt_of_le_of_ne tp.2.1
            (fun h ↦ hpN (cantorSuspensionMerid_eq_north_iff.mpr (Subtype.ext h.symm))),
          lt_of_le_of_ne tp.2.2
            (fun h ↦ hpS (cantorSuspensionMerid_eq_south_iff.mpr (Subtype.ext h)))⟩
        by_cases hbad : cy = cp ∧ tp ≤ ty
        · obtain ⟨rfl, hle⟩ := hbad
          have hgt : tp < ty := lt_of_le_of_ne hle fun h ↦ hy (h ▸ rfl)
          let c₀ : cantorSet := ⟨0, zero_mem_cantorSet⟩
          let c₁ : cantorSet := ⟨1 / 4, quarter_mem_cantorSet⟩
          have hc01 : c₁ ≠ c₀ := fun h ↦ by
            have := congrArg (Subtype.val : cantorSet → ℝ) h; norm_num [c₁, c₀] at this
          let c' : cantorSet := if cy = c₀ then c₁ else c₀
          have hc'_ne : c' ≠ cy := by by_cases h : cy = c₀ <;> simp [c', h, hc01, Ne.symm]
          let L₁ := meridSeg ty 1 cy; let L₂ := meridSeg 0 1 c'
          have hL₁ := isContinuum_meridSeg ty 1 ty.2.2 cy
          have hL₂ := isContinuum_meridSeg 0 1 zero_le_one c'
          refine ⟨L₁ ∪ L₂, ⟨⟨_, Or.inl ⟨ty, ⟨le_rfl, ty.2.2⟩, rfl⟩⟩,
              hL₁.isCompact.union hL₂.isCompact, ⟨_, Or.inl ⟨ty, ⟨le_rfl, ty.2.2⟩, rfl⟩⟩,
              hL₁.isPreconnected.union' ⟨cantorSuspensionSouth,
                ⟨1, ⟨ty.2.2, unitInterval.le_one'⟩, cantorSuspensionMerid_one cy⟩,
                ⟨1, ⟨zero_le_one, le_rfl⟩, cantorSuspensionMerid_one c'⟩⟩ hL₂.isPreconnected⟩,
            ?_, Or.inl ⟨ty, ⟨le_rfl, ty.2.2⟩, rfl⟩,
            hb_eq ▸ Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, cantorSuspensionMerid_zero c'⟩⟩
          rintro _ (⟨t, ht, rfl⟩ | ⟨t, -, rfl⟩) hEq
          · have ht_eq := congrArg (Subtype.val : unitInterval → ℝ)
              (cantorSuspensionMerid_inj_of_Ioo htp_oo hEq.symm).1
            linarith [show (ty : ℝ) ≤ t from ht.1, show (tp : ℝ) < ty from hgt]
          · exact hc'_ne (cantorSuspensionMerid_inj_of_Ioo htp_oo hEq.symm).2.symm
        · refine ⟨meridSeg 0 ty cy, isContinuum_meridSeg 0 ty ty.2.1 cy, ?_,
            ⟨ty, ⟨ty.2.1, le_rfl⟩, rfl⟩,
            hb_eq ▸ ⟨0, ⟨unitInterval.nonneg', ty.2.1⟩, cantorSuspensionMerid_zero cy⟩⟩
          rintro _ ⟨t, ht, rfl⟩ hEq
          have hinj := cantorSuspensionMerid_inj_of_Ioo htp_oo hEq.symm
          exact hbad ⟨hinj.2.symm, hinj.1 ▸ ht.2⟩
  obtain ⟨L, hL, hL_sub, hyL, hbL⟩ := hjoin
  exact ⟨K_y ∪ L, ⟨⟨_, Or.inr hyL⟩, hK_y.isCompact.union hL.isCompact, ⟨_, Or.inr hyL⟩,
    hK_y.isPreconnected.union' ⟨y, interior_subset hy_int, hyL⟩ hL.isPreconnected⟩,
    union_subset hK_sub hL_sub, interior_mono subset_union_left hy_int, ⟨b, rfl, Or.inr hbL⟩⟩

/-- In `CantorSuspension`, `NC₁(X) ∩ F₁(X) = F₁(X)`. -/
theorem ncHyperspace_one_inter_singletons_cantorSuspension :
    ncHyperspace CantorSuspension 1 ∩ singletonsHyperspace CantorSuspension =
      singletonsHyperspace CantorSuspension :=
  Subset.antisymm inter_subset_right
    (subset_inter (singletonsHyperspace_subset_ccHyperspace_one_cantorSuspension.trans
      (nonCutHyperspace_nc (X := CantorSuspension) (n := 1) ▸
        ccHyperspace_subset_nonCutHyperspace .nc 1)) Subset.rfl)

/-- In `CantorSuspension`, `CC₁(X) ∩ F₁(X) = F₁(X)`. -/
theorem ccHyperspace_one_inter_singletons_cantorSuspension :
    ccHyperspace CantorSuspension 1 ∩ singletonsHyperspace CantorSuspension =
      singletonsHyperspace CantorSuspension :=
  Subset.antisymm inter_subset_right
    (subset_inter singletonsHyperspace_subset_ccHyperspace_one_cantorSuspension Subset.rfl)

/-- Combined summary of the `CantorSuspension` example (`IsMutuallyAposyndetic`, `IsKelleySpace`,
two-point non-local-cut separation, and singleton coincidence). -/
theorem cantorSuspension_example :
    IsMutuallyAposyndetic CantorSuspension ∧ IsKelleySpace CantorSuspension ∧
      cantorSuspensionTwoPointCompact ∈ ncHyperspace CantorSuspension 1 ∧
      cantorSuspensionTwoPointCompact ∉ nbHyperspace CantorSuspension 1 ∧
      cantorSuspensionTwoPointCompact ∉ ccHyperspace CantorSuspension 1 ∧
      singletonsHyperspace CantorSuspension =
        ncHyperspace CantorSuspension 1 ∩ singletonsHyperspace CantorSuspension ∧
      ncHyperspace CantorSuspension 1 ∩ singletonsHyperspace CantorSuspension =
        ccHyperspace CantorSuspension 1 ∩ singletonsHyperspace CantorSuspension :=
  ⟨isMutuallyAposyndetic_cantorSuspension, isKelleySpace_cantorSuspension,
    cantorSuspensionTwoPointCompact_mem_ncHyperspace_one,
    cantorSuspensionTwoPointCompact_notMem_nbHyperspace_one,
    cantorSuspensionTwoPointCompact_notMem_ccHyperspace_one,
    ncHyperspace_one_inter_singletons_cantorSuspension.symm,
    ncHyperspace_one_inter_singletons_cantorSuspension.trans
      ccHyperspace_one_inter_singletons_cantorSuspension.symm⟩

end CantorSuspensionExample


end Papers.arxiv_2403_15595
