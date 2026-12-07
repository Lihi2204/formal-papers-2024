module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v2), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01634.TypeCStraighteningStage1

/-!
# Type $C_n$ ($\mathfrak{sp}_{2n}$) Straightening Leading-Monomial Theorem

Proves the nonvanishing and `degRevLex` leading-monomial theorem (`typeC_straightening_leading`)
for the Type $C_n$ straightening polynomials `straighteningPoly` across every minimal FFLV
violation `s ∈ typeCMinimalViolations m` and every good linear ordering `g : GoodOrderTypeC n`.

## Main declarations

* `Papers.«arxiv-2401.01634».typeC_straightening_leading`: for every `g : GoodOrderTypeC n` and
  `s ∈ typeCMinimalViolations m`, `straighteningPoly` is nonzero with `degRevLex` leading exponent
  `s` under `dualPosRootLinearOrder g.linOrder`.

## Source correspondence

* Section 2.1 (`main.tex:128-140`, `[FFLa2, Theorem 3.4]`), Section 2.2 (`\label{defn-gb}`,
  `main.tex:157-170`), and Section 3 (`\label{sec-main}`, `main.tex:205-212`) of
  `arXiv:2401.01634v2`, verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open LieAlgebra.Symplectic
open MvPolynomial (monomial)
open TauCeti (positiveNilradical negativeNilradical borelSubalgebra posRoots)
open scoped Matrix MonomialOrder

section StraighteningProof


private def typeCColRem {n : ℕ} (s : TypeCPosRoot n →₀ ℕ) (ℓ : Fin n)
    (A : Finset (Fin n)) (e : TypeCEndpoint n) : ℕ :=
  ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦
    γ.1.2 = e ∧ (γ.1.1 = ℓ ∨ (ℓ < γ.1.1 ∧ γ.1.1 ∉ A))), s γ

private noncomputable def typeCSt2 {n : ℕ} (s : TypeCPosRoot n →₀ ℕ)
    (ℓ : Fin n) (A : Finset (Fin n)) : TypeCPosRoot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun α ↦
    if α.1.1 = ℓ then
      if _hb : α.1.2.1 < n - 1 then
        typeCColRem s ℓ A α.1.2
      else if α.1.2 = typeCRightEnd ℓ then
        s α + ∑ d ∈ Finset.Ioi ℓ \ A,
          ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦
            ℓ ≤ γ.1.1 ∧ γ.1.2 = typeCRightEnd d), s γ
      else
        let d : Fin n := ⟨2 * n - 2 - α.1.2.1, by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩
        if d ∈ A then typeCColRem s ℓ A α.1.2 else 0
    else if α.1.1 ∈ A then s α
    else 0

private theorem typeCColRem_Ioi_split {n : ℕ} (s : TypeCPosRoot n →₀ ℕ)
    {ℓ c : Fin n} (hℓc : ℓ < c) (e : TypeCEndpoint n) :
    typeCColRem s ℓ (Finset.Ioi c) e =
      typeCColRem s ℓ (insert c (Finset.Ioi c)) e +
        if hce : typeCLeftEnd c ≤ e ∧ e ≤ typeCRightEnd c then s ⟨(c, e), hce⟩ else 0 := by
  have hsub : (Finset.univ.filter fun γ : TypeCPosRoot n ↦
      γ.1.2 = e ∧ (γ.1.1 = ℓ ∨ (ℓ < γ.1.1 ∧ γ.1.1 ∉ insert c (Finset.Ioi c)))) ⊆
      Finset.univ.filter (fun γ : TypeCPosRoot n ↦
        γ.1.2 = e ∧ (γ.1.1 = ℓ ∨ (ℓ < γ.1.1 ∧ γ.1.1 ∉ Finset.Ioi c))) :=
    fun γ hγ ↦ by
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hγ
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1,
        h2.imp id fun ⟨hl, hn⟩ ↦ ⟨hl, fun h ↦ hn (Finset.mem_insert_of_mem h)⟩⟩
  by_cases hce : typeCLeftEnd c ≤ e ∧ e ≤ typeCRightEnd c
  · rw [dite_eq_left hce]
    let γ₀ : TypeCPosRoot n := ⟨(c, e), hce⟩
    have hγ₀_in : γ₀ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦
        γ.1.2 = e ∧ (γ.1.1 = ℓ ∨ (ℓ < γ.1.1 ∧ γ.1.1 ∉ Finset.Ioi c))) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inr ⟨hℓc, by simp [γ₀]⟩⟩
    have herase : (Finset.univ.filter (fun γ : TypeCPosRoot n ↦
        γ.1.2 = e ∧ (γ.1.1 = ℓ ∨ (ℓ < γ.1.1 ∧ γ.1.1 ∉ Finset.Ioi c)))).erase γ₀ =
        Finset.univ.filter (fun γ : TypeCPosRoot n ↦
          γ.1.2 = e ∧ (γ.1.1 = ℓ ∨ (ℓ < γ.1.1 ∧ γ.1.1 ∉ insert c (Finset.Ioi c)))) := by
      ext γ
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_Ioi]
      refine ⟨fun ⟨hne, he, hor⟩ ↦ ⟨he, hor.imp id fun ⟨hl, hnc⟩ ↦ ⟨hl, fun h ↦ ?_⟩⟩,
        fun ⟨he, hor⟩ ↦ ⟨fun h ↦ ?_, he, hor.imp id fun ⟨hl, hni⟩ ↦ ⟨hl, fun h ↦ hni (Or.inr h)⟩⟩⟩
      · rcases h with hgc | hgt
        · exact hne (Subtype.ext (Prod.ext hgc he))
        · exact hnc hgt
      · subst h
        rcases hor with hcl | ⟨_, hni⟩
        · exact hℓc.ne hcl.symm
        · exact hni (Or.inl rfl)
    rw [typeCColRem, ← Finset.add_sum_erase _ _ hγ₀_in, herase, add_comm]
    rfl
  · rw [dite_eq_right hce, add_zero, typeCColRem, typeCColRem]
    refine (Finset.sum_subset hsub fun γ hγ hnot ↦ ?_).symm
    obtain ⟨_, he, hor⟩ := Finset.mem_filter.mp hγ
    exfalso
    rcases hor with h1 | ⟨hl, hnc⟩
    · exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, Or.inl h1⟩)
    · by_cases hgc : γ.1.1 = c
      · exact hce ⟨hgc ▸ he ▸ γ.2.1, hgc ▸ he ▸ γ.2.2⟩
      · exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he,
          Or.inr ⟨hl, fun hm ↦ (Finset.mem_insert.mp hm).elim hgc hnc⟩⟩)


/-- Symplectic invariant propagated through Stage 2. -/
private def typeCInv2 {n : ℕ} (s : TypeCPosRoot n →₀ ℕ) (ℓ : Fin n)
    (A : Finset (Fin n)) (t : TypeCPosRoot n →₀ ℕ) : Prop :=
  (∀ α ∈ t.support, ℓ ≤ α.1.1) ∧
  (∀ i : Fin (2 * n), n ≤ i.1 → typeCSymRowSum t i = typeCSymRowSum s i) ∧
  (∀ u : Fin n, u ≠ ℓ → typeCSymLeftMult t u = if u ∈ A then typeCSymLeftMult s u else 0) ∧
  t.degree = s.degree


private theorem typeCInv2_empty {n : ℕ} {s : TypeCPosRoot n →₀ ℕ} {ℓ : Fin n}
    (hs_left : ∀ α ∈ s.support, ℓ ≤ α.1.1) :
    typeCInv2 s ℓ ∅ (typeCSt2 s ℓ ∅) := by
  let t₀ := typeCSt2 s ℓ ∅
  have ht₀_supp_ℓ : ∀ γ ∈ t₀.support, γ.1.1 = ℓ := fun γ hγ ↦ by
    by_contra hne
    have h0 : t₀ γ = 0 := by simp [t₀, typeCSt2, hne]
    exact Finsupp.mem_support_iff.mp hγ h0
  have hcol_empty : ∀ b : Fin n, b.1 < n - 1 →
      typeCUnbarredColSum t₀ b = typeCUnbarredColSum s b := fun b hb ↦ by
    by_cases hℓb : ℓ ≤ b
    · let α_b : TypeCPosRoot n :=
        ⟨(ℓ, typeCLeftEnd b),
         ⟨(typeCLeftEnd_le_iff _ _).mpr hℓb, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
      have hmem_b : α_b ∈ Finset.univ.filter
          (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCLeftEnd b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      rw [typeCUnbarredColSum_def, Finset.sum_eq_single α_b
        (fun γ hγ hne ↦ by
          have hγ2 : γ.1.2 = typeCLeftEnd b := (Finset.mem_filter.mp hγ).2
          have hγ1 : γ.1.1 ≠ ℓ := fun h1 ↦ hne (Subtype.ext (Prod.ext h1 hγ2))
          simp [t₀, typeCSt2, hγ1])
        (fun h ↦ absurd hmem_b h)]
      have hb_end : α_b.1.2.1 < n - 1 := by simp [α_b, hb]
      simp only [t₀, typeCSt2, Finsupp.coe_equivFunOnFinite_symm,
        show α_b.1.1 = ℓ from rfl, ↓reduceIte, hb_end, ↓reduceDIte, typeCColRem,
        Finset.notMem_empty, not_false_eq_true, and_true]
      rw [typeCUnbarredColSum_def]
      symm
      have hfilt : ∀ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCLeftEnd b),
          s γ ≠ 0 → γ.1.1 = ℓ ∨ ℓ < γ.1.1 := fun γ _ hne ↦ by
        have hle := hs_left γ (Finsupp.mem_support_iff.mpr hne)
        exact eq_or_lt_of_le hle |>.imp Eq.symm id
      rw [← Finset.sum_filter_of_ne hfilt]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext γ; simp [α_b]
    · have hb_lt : b < ℓ := lt_of_not_ge hℓb
      have h0_t : typeCUnbarredColSum t₀ b = 0 := by
        rw [typeCUnbarredColSum_def]
        refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        have hγ2 : γ.1.2 = typeCLeftEnd b := (Finset.mem_filter.mp hγ).2
        have hγ1 : γ.1.1 ≠ ℓ := fun h1 ↦ by
          have hle := h1 ▸ (hγ2 ▸ Fin.le_def.mp γ.2.1)
          simp only [typeCLeftEnd_val] at hle
          have := Fin.lt_def.mp hb_lt; omega
        simp [t₀, typeCSt2, hγ1]
      have h0_s : typeCUnbarredColSum s b = 0 := by
        rw [typeCUnbarredColSum_def]
        refine Finset.sum_eq_zero fun γ hγ ↦ ?_
        by_contra hne
        have hle := hs_left γ (Finsupp.mem_support_iff.mpr hne)
        have hγ2 : γ.1.2 = typeCLeftEnd b := (Finset.mem_filter.mp hγ).2
        have hle2 := hγ2 ▸ Fin.le_def.mp γ.2.1
        simp only [typeCLeftEnd_val] at hle2
        have := Fin.le_def.mp hle; have := Fin.lt_def.mp hb_lt; omega
      rw [h0_t, h0_s]
  refine ⟨fun α hα ↦ (ht₀_supp_ℓ α hα).symm.le, fun i hi ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [typeCSymRowSum_inr t₀ i hi, typeCSymRowSum_inr s i hi]
    split_ifs with hb
    · exact hcol_empty ⟨2 * n - 2 - i.1, by omega⟩ (by dsimp; omega)
    · rfl
  · simp only [Finset.notMem_empty, ↓reduceIte, typeCSymLeftMult_def]
    have h1 : ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.1 = u), t₀ γ = 0 :=
      Finset.sum_eq_zero fun γ hγ ↦ by
        have hne : γ.1.1 ≠ ℓ := (Finset.mem_filter.mp hγ).2 ▸ hu
        simp [t₀, typeCSt2, hne]
    have h2 : ∑ γ ∈ Finset.univ.filter
        (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCRightEnd u), t₀ γ = 0 :=
      Finset.sum_eq_zero fun γ hγ ↦ by
        by_cases hγ1 : γ.1.1 = ℓ
        · have hγ2 : γ.1.2 = typeCRightEnd u := (Finset.mem_filter.mp hγ).2
          have hnb : ¬ (γ.1.2.1 < n - 1) := by
            rw [hγ2, typeCRightEnd_val]; have := u.isLt; omega
          have hnl : γ.1.2 ≠ typeCRightEnd ℓ := fun h ↦ hu <| Fin.ext <| by
            have := Fin.ext_iff.mp (hγ2.symm.trans h)
            simp only [typeCRightEnd_val] at this; have := u.isLt; have := ℓ.isLt; omega
          simp [t₀, typeCSt2, hγ1, hnb, hnl]
        · simp [t₀, typeCSt2, hγ1]
    rw [h1, h2]
  · -- `t₀.degree = s.degree`:
    have ht₀_deg_split : t₀.degree =
        (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 < n - 1), typeCUnbarredColSum t₀ b) +
          ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ n - 1 ≤ γ.1.2.1), t₀ γ :=
      (sum_unbarred_add_barred_eq_degree t₀).symm
    rw [ht₀_deg_split, ← sum_unbarred_add_barred_eq_degree s]
    congr 1
    · exact Finset.sum_congr rfl fun b hb ↦ hcol_empty b (Finset.mem_filter.mp hb).2
    · let α_ll := typeCHighestSubRoot ℓ
      have hll_mem : α_ll ∈ Finset.univ.filter
          (fun γ : TypeCPosRoot n ↦ n - 1 ≤ γ.1.2.1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simp only [α_ll, typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega⟩
      rw [Finset.sum_eq_single α_ll
        (fun γ hγ hne ↦ by
          have hge : n - 1 ≤ γ.1.2.1 := (Finset.mem_filter.mp hγ).2
          have hnb : ¬ (γ.1.2.1 < n - 1) := not_lt_of_ge hge
          by_cases hγ1 : γ.1.1 = ℓ
          · have hnl : γ.1.2 ≠ typeCRightEnd ℓ := fun h2 ↦
              hne (Subtype.ext (Prod.ext (hγ1.trans (typeCHighestSubRoot_fst ℓ).symm)
                (h2.trans (typeCHighestSubRoot_snd ℓ).symm)))
            simp [t₀, typeCSt2, hγ1, hnb, hnl]
          · simp [t₀, typeCSt2, hγ1])
        (fun h ↦ absurd hll_mem h)]
      have hnb_ll0 : ¬ ((typeCHighestSubRoot ℓ).1.2.1 < n - 1) := by
        simp only [typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega
      dsimp only [t₀, typeCSt2, α_ll]
      rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_left (typeCHighestSubRoot_fst ℓ),
        dite_eq_right hnb_ll0, ite_eq_left (typeCHighestSubRoot_snd ℓ), Finset.sdiff_empty]
      -- Partition barred roots with `s γ ≠ 0` by `d = ⟨2 * n - 2 - γ.1.2.1, _⟩ ∈ Icc ℓ (n - 1)`:
      symm
      have hfilt_s : ∀ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ n - 1 ≤ γ.1.2.1),
          s γ ≠ 0 → ℓ ≤ γ.1.1 :=
        fun γ _ hne ↦ hs_left γ (Finsupp.mem_support_iff.mpr hne)
      rw [← Finset.sum_filter_of_ne hfilt_s]
      have hll_in2 : typeCHighestSubRoot ℓ ∈
          (Finset.univ.filter (fun γ : TypeCPosRoot n ↦ n - 1 ≤ γ.1.2.1)).filter
            (fun γ : TypeCPosRoot n ↦ ℓ ≤ γ.1.1) :=
        Finset.mem_filter.mpr ⟨hll_mem, (typeCHighestSubRoot_fst ℓ).symm.le⟩
      rw [← Finset.add_sum_erase _ _ hll_in2]
      congr 1
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext γ
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_biUnion, Finset.mem_Ioi]
        refine ⟨fun ⟨hne, hge, hℓ1⟩ ↦ ?_, fun ⟨d, hℓd, h1, h2⟩ ↦ ?_⟩
        · let d : Fin n := ⟨2 * n - 2 - γ.1.2.1, by have := γ.1.1.isLt; have := γ.1.2.isLt; omega⟩
          have h2_eq : γ.1.2 = typeCRightEnd d := Fin.ext (by
            simp only [typeCRightEnd_val, d]; have := γ.1.2.isLt; omega)
          have h1_le_d : γ.1.1 ≤ d := (typeCRightEnd_le_iff d γ.1.1).mp (h2_eq ▸ γ.2.2)
          have hℓ_lt_d : ℓ < d := lt_of_le_of_ne (hℓ1.trans h1_le_d) fun hdℓ ↦ hne <| by
            have h1_eq : γ.1.1 = ℓ := le_antisymm (hdℓ ▸ h1_le_d) hℓ1
            exact Subtype.ext (Prod.ext (h1_eq.trans (typeCHighestSubRoot_fst ℓ).symm)
              ((hdℓ ▸ h2_eq).trans (typeCHighestSubRoot_snd ℓ).symm))
          exact ⟨d, hℓ_lt_d, hℓ1, h2_eq⟩
        · refine ⟨fun heq ↦ hℓd.ne ?_,
            by rw [h2, typeCRightEnd_val]; have := d.isLt; omega, h1⟩
          have := Fin.ext_iff.mp ((congrArg (fun x : TypeCPosRoot n ↦ x.1.2) heq).symm.trans h2)
          simp only [typeCHighestSubRoot_snd, typeCRightEnd_val] at this
          exact Fin.ext (by have := ℓ.isLt; have := d.isLt; omega)
      · intro d₁ _ d₂ _ hne
        refine Finset.disjoint_left.mpr fun γ h₁ h₂ ↦ hne <| Fin.ext <| by
          have e := (Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2
          have := Fin.ext_iff.mp e
          simp only [typeCRightEnd_val] at this
          have := d₁.isLt; have := d₂.isLt; omega

private theorem typeC_stage2_inv_step {n : ℕ} {s : TypeCPosRoot n →₀ ℕ} {ℓ c : Fin n}
    (hℓc : ℓ < c) {A₀ : Finset (Fin n)} (hc_not_A₀ : c ∉ A₀)
    {Q₀ : MvPolynomial (TypeCPosRoot n) ℕ}
    (hinv₀ : ∀ t ∈ Q₀.support, typeCInv2 s ℓ A₀ t)
    (hnext_S₂ : ∀ β : TypeCPosRoot n, ℓ ≤ β.1.1 →
      typeCStage2Weight ℓ c β ≠ 0 → ℓ ≤ (typeCStage2NextClean hℓc β).1.1) :
    ∀ t ∈ (((natDeriv (typeCStage2Weight ℓ c) (typeCStage2NextClean hℓc))^[typeCSymLeftMult s c])
      Q₀).support,
      typeCInv2 s ℓ (insert c A₀) t := by
  let w₂ := typeCStage2Weight ℓ c
  let next₂ := typeCStage2NextClean hℓc
  let r_c := typeCSymLeftMult s c
  have hstep_inv := support_iterate_natDeriv w₂ next₂
    (fun j t ↦
      (∀ α ∈ t.support, ℓ ≤ α.1.1) ∧
      (∀ i : Fin (2 * n), n ≤ i.1 → typeCSymRowSum t i = typeCSymRowSum s i) ∧
      (∀ u : Fin n, u ≠ ℓ →
        typeCSymLeftMult t u =
          if u = c then j else if u ∈ A₀ then typeCSymLeftMult s u else 0) ∧
      t.degree = s.degree)
    (fun t ht ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := hinv₀ t ht
      refine ⟨h1, h2, fun u hu ↦ ?_, h4⟩
      rw [h3 u hu]
      by_cases huc : u = c
      · subst huc; simp [hc_not_A₀]
      · simp [huc])
    (fun j t ⟨h1, h2, h3, h4⟩ α hα hw_ne ↦ by
      have hstep_row := typeCSymRowSum_step_stage2 hℓc hα hw_ne
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro β hβ
        by_cases hβ1 : β = next₂ α
        · subst hβ1; exact hnext_S₂ α (h1 α hα) hw_ne
        · refine h1 β (Finsupp.mem_support_iff.mpr fun h0 ↦ Finsupp.mem_support_iff.mp hβ ?_)
          by_cases hβ2 : β = α
          · subst hβ2; exact False.elim (Finsupp.mem_support_iff.mp hα h0)
          · rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hβ1,
              Finsupp.single_eq_of_ne hβ2, h0, tsub_zero, add_zero]
      · intro i hi
        have hne1 : i ≠ ⟨ℓ.1, by have := ℓ.isLt; omega⟩ := fun h ↦ by
          have := Fin.ext_iff.mp h; dsimp at this; have := ℓ.isLt; omega
        have hne2 : i ≠ ⟨c.1, by have := c.isLt; omega⟩ := fun h ↦ by
          have := Fin.ext_iff.mp h; dsimp at this; have := c.isLt; omega
        have hr := hstep_row i
        dsimp only at hr
        simp only [hne1, hne2, ↓reduceIte] at hr
        exact hr.trans (h2 i hi)
      · intro u hu
        let iu : Fin (2 * n) := ⟨u.1, by have := u.isLt; omega⟩
        have hne1 : iu ≠ ⟨ℓ.1, by have := ℓ.isLt; omega⟩ :=
          fun h ↦ hu (Fin.ext (by simpa [iu] using congrArg Fin.val h))
        have hr := hstep_row iu
        dsimp only at hr
        rw [typeCSymRowSum_inl, typeCSymRowSum_inl, ite_eq_right hne1] at hr
        by_cases huc : u = c
        · subst huc
          rw [ite_eq_left rfl] at hr ⊢
          have hprev := h3 u hu
          rw [ite_eq_left rfl] at hprev
          exact hr.trans (congrArg (· + 1) hprev)
        · have hne2 : iu ≠ ⟨c.1, by have := c.isLt; omega⟩ :=
            fun h ↦ huc (Fin.ext (by simpa [iu] using congrArg Fin.val h))
          rw [ite_eq_right hne2] at hr
          rw [ite_eq_right huc]
          have hprev := h3 u hu
          rw [ite_eq_right huc] at hprev
          exact hr.trans hprev
      · have ht_split :
            t - Finsupp.single α 1 + Finsupp.single (next₂ α) 1 + Finsupp.single α 1 =
              t + Finsupp.single (next₂ α) 1 := by
          ext γ; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
          by_cases hγα : γ = α
          · subst hγα
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hα)
            rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hγα, tsub_zero, add_zero]
        have hd1 : (t - Finsupp.single α 1 + Finsupp.single (next₂ α) 1).degree + 1 =
            (t - Finsupp.single α 1 + Finsupp.single (next₂ α) 1 +
              Finsupp.single α 1).degree := by
          conv_rhs => rw [map_add, Finsupp.degree_single]
        have hd2 : (t + Finsupp.single (next₂ α) 1).degree = s.degree + 1 := by
          rw [map_add, h4, Finsupp.degree_single]
        exact Nat.add_right_cancel (hd1.trans ((congrArg Finsupp.degree ht_split).trans hd2)))
    r_c
  intro t ht
  obtain ⟨h1, h2, h3, h4⟩ := hstep_inv t ht
  refine ⟨h1, h2, fun u hu ↦ ?_, h4⟩
  rw [h3 u hu]
  by_cases huc : u = c
  · subst huc; simp [r_c]
  · simp [huc]

private theorem typeC_stage2_eval (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {s : TypeCPosRoot n →₀ ℕ} {ℓ : Fin n}
    (hs_left : ∀ α ∈ s.support, ℓ ≤ α.1.1)
    (c₁ : K) (hc₁ : c₁ ≠ 0) (Q₁ : MvPolynomial (TypeCPosRoot n) ℕ)
    (hmem₁ : typeCSt2 s ℓ ∅ ∈ Q₁.support)
    (hinv₁ : ∀ t ∈ Q₁.support, typeCInv2 s ℓ ∅ t)
    (L : List (Fin n)) (hpair : L.Pairwise (· < ·))
    (hup : ∀ x ∈ L, ∀ u : Fin n, x < u → u ∈ L) :
    ∃ (c₂ : K) (Q₂ : MvPolynomial (TypeCPosRoot n) ℕ),
      c₂ ≠ 0 ∧ typeCSt2 s ℓ (L.toFinset ∩ Finset.Ioi ℓ) ∈ Q₂.support ∧
      (∀ t ∈ Q₂.support, typeCInv2 s ℓ (L.toFinset ∩ Finset.Ioi ℓ) t) ∧
      (L.map (typeCStage2Block n K s ℓ)).flatten.foldr
        (fun (x : positiveNilradical _ _) q ↦ negDeriv (typeCTriangularLieData n K) x.val q)
        (c₁ • MvPolynomial.map (Nat.castRingHom K) Q₁) =
        c₂ • MvPolynomial.map (Nat.castRingHom K) Q₂ := by
  induction L with
  | nil =>
    have hemp : ([] : List (Fin n)).toFinset ∩ Finset.Ioi ℓ = ∅ := by simp
    exact ⟨c₁, Q₁, hc₁, hemp.symm ▸ hmem₁, fun t ht ↦ hemp.symm ▸ hinv₁ t ht, rfl⟩
  | cons c tl ih =>
    let D := typeCTriangularLieData n K
    obtain ⟨hc_lt_tl, htl_pair⟩ := List.pairwise_cons.mp hpair
    have htl_up : ∀ x ∈ tl, ∀ u : Fin n, x < u → u ∈ tl := fun x hx u hxu ↦ by
      have hcu : c < u := lt_trans (hc_lt_tl x hx) hxu
      rcases List.mem_cons.mp (hup c List.mem_cons_self u hcu) with rfl | hutl
      · exact absurd hcu (lt_irrefl u)
      · exact hutl
    obtain ⟨c₀, Q₀, hc₀, hmem₀, hinv₀, heq₀⟩ := ih htl_pair htl_up
    have htl_eq : tl.toFinset = Finset.Ioi c := by
      ext u; simp only [List.mem_toFinset, Finset.mem_Ioi]
      refine ⟨fun hu ↦ hc_lt_tl u hu, fun hcu ↦ ?_⟩
      rcases List.mem_cons.mp (hup c List.mem_cons_self u hcu) with rfl | hutl
      · exact absurd hcu (lt_irrefl u)
      · exact hutl
    set A₀ := tl.toFinset ∩ Finset.Ioi ℓ
    rw [List.map_cons, List.flatten_cons, List.foldr_append, heq₀]
    by_cases hℓc : ℓ < c
    · have hA₀_eq : A₀ = Finset.Ioi c := by
        ext u; simp only [A₀, htl_eq, Finset.mem_inter, Finset.mem_Ioi]
        exact ⟨And.left, fun hcu ↦ ⟨hcu, lt_trans hℓc hcu⟩⟩
      have hc_not_A₀ : c ∉ A₀ := by rw [hA₀_eq]; simp
      have hA_eq : (c :: tl).toFinset ∩ Finset.Ioi ℓ = insert c A₀ := by
        ext u; simp only [A₀, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id fun hutl ↦ ⟨hutl, h2⟩,
          fun h ↦ h.elim (fun huc ↦ ⟨Or.inl huc, huc ▸ hℓc⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hA_eq, typeCStage2Block_def, dite_eq_left hℓc]
      let c0 : Fin n := ⟨c.1 - 1, by have := c.isLt; omega⟩
      let α_op : TypeCPosRoot n :=
        ⟨(ℓ, typeCLeftEnd c0),
         ⟨by simp only [Fin.le_def, typeCLeftEnd_val, c0]; have := Fin.lt_def.mp hℓc; omega,
          typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
      let w₂ := typeCStage2Weight ℓ c
      let next₂ := typeCStage2NextClean hℓc
      let S₂ : Set (TypeCPosRoot n) := { β | ℓ ≤ β.1.1 }
      have hsupp_S₂ : ∀ t ∈ Q₀.support, ∀ β ∈ t.support, β ∈ S₂ := fun t ht ↦ (hinv₀ t ht).1
      have hnext_S₂ : ∀ β ∈ S₂, w₂ β ≠ 0 → next₂ β ∈ S₂ := fun β _ hw_ne ↦ by
        have hβ1 : β.1.1 = ℓ := by by_contra hne; simp [w₂, typeCStage2Weight_def, hne] at hw_ne
        rw [Set.mem_ofPred_eq]
        rw [show next₂ β = typeCStage2NextClean hℓc β from rfl, typeCStage2NextClean_def]
        by_cases hb : β.1.2.1 < n - 1
        · have hcb : c.1 ≤ β.1.2.1 := by
            by_contra hnc; simp [w₂, typeCStage2Weight_def, hβ1, hb, hnc] at hw_ne
          simp [hb, hcb, hℓc.le]
        · rw [dite_eq_right hb]
          split_ifs with hl hrc
          · exact le_rfl
          · rw [typeCHighestSubRoot_fst]; exact hℓc.le
          · refine le_min hℓc.le ?_
            have hle := hβ1 ▸ Fin.le_def.mp β.2.2
            simp only [typeCRightEnd_val] at hle
            exact Fin.le_def.mpr (by dsimp; omega)
      rw [foldr_replicate_derivation_map_natCast (negDeriv D (typeCRootVecE n K α_op))
        (⟨typeCRootVecE n K α_op,
          (typeCTriangularLieData_rootVecE n K α_op).symm ▸
            D.rootVecE_mem_positiveNilradical α_op⟩ : positiveNilradical _ _)
        (fun (y : positiveNilradical _ _) q ↦ negDeriv D y.val q) (fun _ ↦ rfl) w₂ next₂ S₂ (-1)
        (fun β hβ ↦ negDeriv_typeC_stage2 n K hℓc β hβ) hnext_S₂
        (typeCSymLeftMult s c) c₀ hsupp_S₂]
      let r_c := typeCSymLeftMult s c
      let Q₂ := ((natDeriv w₂ next₂)^[r_c]) Q₀
      refine ⟨c₀ * (-1 : K) ^ r_c, Q₂,
        mul_ne_zero hc₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)), ?_, ?_, rfl⟩
      · -- Witness `typeCSt2 s ℓ (insert c A₀) ∈ Q₂.support`:
        let α_ll : TypeCPosRoot n := typeCHighestSubRoot ℓ
        let α_lc : TypeCPosRoot n :=
          ⟨(ℓ, typeCRightEnd c),
           ⟨typeCLeftEnd_le_typeCRightEnd ℓ c, (typeCRightEnd_le_iff c ℓ).mpr hℓc.le⟩⟩
        let α_cc : TypeCPosRoot n := typeCHighestSubRoot c
        let k_bar : ℕ := ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦
          ℓ ≤ γ.1.1 ∧ γ.1.2 = typeCRightEnd c), s γ
        have hk_bar_eq_col : k_bar = typeCColRem s ℓ (Finset.Ioi c) (typeCRightEnd c) := by
          dsimp only [k_bar, typeCColRem]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext γ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, not_lt]
          refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, ?_⟩, fun ⟨h2, hor⟩ ↦ ⟨?_, h2⟩⟩
          · rcases eq_or_lt_of_le h1 with h1_eq | h1_lt
            · exact Or.inl h1_eq.symm
            · exact Or.inr ⟨h1_lt, (typeCRightEnd_le_iff c γ.1.1).mp (h2 ▸ γ.2.2)⟩
          · exact hor.elim (fun h ↦ h.symm.le) fun h ↦ h.1.le
        have hk_bar_split :
            k_bar = typeCColRem s ℓ (insert c (Finset.Ioi c)) (typeCRightEnd c) + s α_cc := by
          rw [hk_bar_eq_col, typeCColRem_Ioi_split s hℓc (typeCRightEnd c),
            dite_eq_left ⟨typeCLeftEnd_le_typeCRightEnd c c, le_rfl⟩]
          congr 1
          exact congrArg s (Subtype.ext
            (Prod.ext (typeCHighestSubRoot_fst c).symm (typeCHighestSubRoot_snd c).symm))
        -- Step A: `k_bar` steps along `α_ll ↦ α_lc`
        have hc_in_diff : c ∈ Finset.Ioi ℓ \ A₀ :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_Ioi.mpr hℓc, hc_not_A₀⟩
        have hk_bar_le : k_bar ≤ typeCSt2 s ℓ A₀ α_ll := by
          have hnb_ll0 : ¬ ((typeCHighestSubRoot ℓ).1.2.1 < n - 1) := by
            simp only [typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega
          dsimp only [typeCSt2, α_ll]
          rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_left (typeCHighestSubRoot_fst ℓ),
            dite_eq_right hnb_ll0, ite_eq_left (typeCHighestSubRoot_snd ℓ)]
          have hsingle := Finset.single_le_sum
            (f := fun d : Fin n ↦ ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦
              ℓ ≤ γ.1.1 ∧ γ.1.2 = typeCRightEnd d), s γ)
            (fun _ _ ↦ Nat.zero_le _) hc_in_diff
          dsimp only [k_bar]; omega
        have hnx_ll : next₂ α_ll = α_lc := by
          have hnb_ll : ¬ (α_ll.1.2.1 < n - 1) := by
            simp only [α_ll, typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega
          rw [show next₂ α_ll = typeCStage2NextClean hℓc α_ll from rfl, typeCStage2NextClean_def,
            dite_eq_right hnb_ll, ite_eq_left (typeCHighestSubRoot_snd ℓ)]
        have hlc_ne_ll : α_lc ≠ α_ll := fun h ↦ by
          have := congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) h
          simp only [α_lc, α_ll, typeCHighestSubRoot_snd, typeCRightEnd_val] at this
          have := Fin.lt_def.mp hℓc; have := c.isLt; omega
        have hw_ll : 0 < w₂ α_ll := by
          have hnb_ll0 : ¬ ((typeCHighestSubRoot ℓ).1.2.1 < n - 1) := by
            simp only [typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega
          rw [show w₂ α_ll = typeCStage2Weight ℓ c α_ll from rfl, typeCStage2Weight_def,
            ite_eq_left (typeCHighestSubRoot_fst ℓ), ite_eq_right hnb_ll0]
          split_ifs <;> omega
        have hmem_A := mem_support_iterate_natDeriv_of_le w₂ next₂ hmem₀
          (hnx_ll ▸ hlc_ne_ll) hw_ll hk_bar_le
        rw [hnx_ll] at hmem_A
        let t_A := typeCSt2 s ℓ A₀ - k_bar • Finsupp.single α_ll 1 + k_bar • Finsupp.single α_lc 1
        -- Step B: `s α_cc` steps along `α_lc ↦ α_cc`
        have hnb_lc : ¬ (α_lc.1.2.1 < n - 1) := by
          simp only [α_lc, typeCRightEnd_val]; have := c.isLt; omega
        have hnb_lc' : ¬ ((typeCRightEnd c).1 < n - 1) := hnb_lc
        have hne_rc : typeCRightEnd c ≠ typeCRightEnd ℓ := fun h ↦
          hlc_ne_ll (Subtype.ext (Prod.ext (typeCHighestSubRoot_fst ℓ).symm
            (h.trans (typeCHighestSubRoot_snd ℓ).symm)))
        have hnx_lc : next₂ α_lc = α_cc := by
          rw [show next₂ α_lc = typeCStage2NextClean hℓc α_lc from rfl, typeCStage2NextClean_def,
            dite_eq_right hnb_lc, ite_eq_right hne_rc, ite_eq_left rfl]
        have hcc_ne_lc : α_cc ≠ α_lc := fun h ↦
          hℓc.ne (by simpa [α_cc, α_lc] using (congrArg (fun γ : TypeCPosRoot n ↦ γ.1.1) h).symm)
        have hcc_ne_ll : α_cc ≠ α_ll := fun h ↦
          hℓc.ne (by simpa [α_cc, α_ll] using (congrArg (fun γ : TypeCPosRoot n ↦ γ.1.1) h).symm)
        have hw_lc : 0 < w₂ α_lc := by
          rw [show w₂ α_lc = typeCStage2Weight ℓ c α_lc from rfl, typeCStage2Weight_def,
            ite_eq_left rfl, ite_eq_right hnb_lc, ite_eq_left rfl]
          omega
        have ht₀_lc : typeCSt2 s ℓ A₀ α_lc = 0 := by
          have hd_eq : (⟨2 * n - 2 - (typeCRightEnd c).1,
              by have := ℓ.isLt; have := (typeCRightEnd c).isLt; omega⟩ : Fin n) = c :=
            Fin.ext (by simp only [typeCRightEnd_val]; have := c.isLt; omega)
          dsimp only [typeCSt2, α_lc]
          rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_left rfl, dite_eq_right hnb_lc',
            ite_eq_right hne_rc, hd_eq, ite_eq_right hc_not_A₀]
        have hcc_le_tA : s α_cc ≤ t_A α_lc := by
          simp only [t_A, Finsupp.add_apply, Finsupp.tsub_apply, ht₀_lc, Finsupp.smul_single,
            smul_eq_mul, mul_one, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hlc_ne_ll, zero_tsub, zero_add]
          omega
        have hmem_B := mem_support_iterate_natDeriv_of_le w₂ next₂ hmem_A
          (hnx_lc ▸ hcc_ne_lc) hw_lc hcc_le_tA
        rw [hnx_lc] at hmem_B
        let t_B := t_A - s α_cc • Finsupp.single α_lc 1 + s α_cc • Finsupp.single α_cc 1
        -- Step C: remaining roots `β` on row `ℓ` whose target `next₂ β` is `(c, β.1.2) ≠ α_cc`
        let isRemRoot (β : TypeCPosRoot n) : Prop :=
          β.1.1 = ℓ ∧ ((β.1.2.1 < n - 1 ∧ c.1 ≤ β.1.2.1) ∨
            (¬ (β.1.2.1 < n - 1) ∧ β.1.2 < typeCRightEnd c))
        let remSet : Finset (TypeCPosRoot n) := Finset.univ.filter isRemRoot
        let remRoots : List (TypeCPosRoot n) := remSet.toList
        let ops : List (TypeCPosRoot n × ℕ) := remRoots.map fun β ↦ (β, s (next₂ β))
        have hops_nodup : (ops.map Prod.fst).Nodup := by
          simpa [ops, remRoots, List.map_map, Function.comp_def] using Finset.nodup_toList remSet
        have hrem_target : ∀ β ∈ remSet,
            (next₂ β).1 = (c, β.1.2) ∧ next₂ β ≠ α_cc ∧ 0 < w₂ β ∧
              β ≠ α_ll ∧ β ≠ α_lc := fun β hβ ↦ by
          obtain ⟨hβ1, hcase⟩ := (Finset.mem_filter.mp hβ).2
          have hne_ll : β ≠ α_ll := fun h ↦ by
            subst h
            rcases hcase with ⟨hb, _⟩ | ⟨_, hlt⟩
            · simp only [α_ll, typeCHighestSubRoot_snd, typeCRightEnd_val] at hb
              have := ℓ.isLt; omega
            · rw [show α_ll.1.2 = typeCRightEnd ℓ from typeCHighestSubRoot_snd ℓ] at hlt
              exact not_lt_of_ge ((typeCRightEnd_le_iff c ℓ).mpr hℓc.le) hlt
          have hne_lc : β ≠ α_lc := fun h ↦ by
            subst h
            rcases hcase with ⟨hb, _⟩ | ⟨_, hlt⟩
            · simp only [α_lc, typeCRightEnd_val] at hb; have := c.isLt; omega
            · exact lt_irrefl _ hlt
          rcases hcase with ⟨hb, hcb⟩ | ⟨hnb, hlt⟩
          · have hnx : (next₂ β).1 = (c, β.1.2) := by
              rw [show next₂ β = typeCStage2NextClean hℓc β from rfl, typeCStage2NextClean_def,
                dite_eq_left hb, dite_eq_left hcb]
            have hne_cc : next₂ β ≠ α_cc := fun h ↦ by
              have he2 := congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) h
              rw [congrArg Prod.snd hnx] at he2
              simp only [α_cc, typeCHighestSubRoot_snd, typeCRightEnd_val] at he2
              have := c.isLt; omega
            have hw_pos : 0 < w₂ β := by
              rw [show w₂ β = typeCStage2Weight ℓ c β from rfl, typeCStage2Weight_def,
                ite_eq_left hβ1, ite_eq_left hb, ite_eq_left hcb]
              omega
            exact ⟨hnx, hne_cc, hw_pos, hne_ll, hne_lc⟩
          · have hnl : β.1.2 ≠ typeCRightEnd ℓ := fun h ↦
              hne_ll (Subtype.ext (Prod.ext (hβ1.trans (typeCHighestSubRoot_fst ℓ).symm)
                (h.trans (typeCHighestSubRoot_snd ℓ).symm)))
            have hnrc : β.1.2 ≠ typeCRightEnd c := hlt.ne
            let d : Fin n := ⟨2 * n - 2 - β.1.2.1, by have := β.1.1.isLt; have := β.1.2.isLt; omega⟩
            have hcd : c < d := Fin.lt_def.mpr (by
              have := Fin.lt_def.mp hlt; simp only [typeCRightEnd_val] at this; dsimp [d]; omega)
            have hnx : (next₂ β).1 = (c, β.1.2) := by
              rw [show next₂ β = typeCStage2NextClean hℓc β from rfl, typeCStage2NextClean_def,
                dite_eq_right hnb, ite_eq_right hnl, ite_eq_right hnrc]
              exact Prod.ext (min_eq_left hcd.le) (Fin.ext (by
                simp only [max_eq_right hcd.le, typeCRightEnd_val, d]
                have := β.1.2.isLt; omega))
            have hne_cc : next₂ β ≠ α_cc := fun h ↦ hnrc <| by
              have he2 := congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2) h
              rw [congrArg Prod.snd hnx,
                show α_cc.1.2 = typeCRightEnd c from typeCHighestSubRoot_snd c] at he2
              exact he2
            have hw_pos : 0 < w₂ β := by
              rw [show w₂ β = typeCStage2Weight ℓ c β from rfl, typeCStage2Weight_def,
                ite_eq_left hβ1, ite_eq_right hnb, ite_eq_right hnrc]
              omega
            exact ⟨hnx, hne_cc, hw_pos, hne_ll, hne_lc⟩
        have hops_le : ∀ p ∈ ops, p.2 ≤ t_B p.1 := by
          intro p hp
          obtain ⟨β, hβ_list, rfl⟩ := List.mem_map.mp hp
          have hβ := Finset.mem_toList.mp hβ_list
          obtain ⟨hnx, _, _, hne_ll, hne_lc⟩ := hrem_target β hβ
          have hne_cc : β ≠ α_cc := fun h ↦ hℓc.ne (by
            have h1 := congrArg (fun γ : TypeCPosRoot n ↦ γ.1.1) h
            simp only [α_cc, typeCHighestSubRoot_fst] at h1
            exact (Finset.mem_filter.mp hβ).2.1.symm.trans h1)
          have htB_β : t_B β = typeCSt2 s ℓ A₀ β := by
            simp only [t_B, t_A, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single,
              smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hne_ll,
              Finsupp.single_eq_of_ne hne_lc, Finsupp.single_eq_of_ne hne_cc, tsub_zero, add_zero]
          rw [htB_β]
          obtain ⟨hβ1, hcase⟩ := (Finset.mem_filter.mp hβ).2
          have hce : typeCLeftEnd c ≤ β.1.2 ∧ β.1.2 ≤ typeCRightEnd c := by
            have h := (next₂ β).2; rwa [hnx] at h
          have hnx_eq : next₂ β = ⟨(c, β.1.2), hce⟩ := Subtype.ext hnx
          rcases hcase with ⟨hb, _⟩ | ⟨hnb, hlt⟩
          · simp only [typeCSt2, Finsupp.coe_equivFunOnFinite_symm, hβ1, ↓reduceIte, hb,
              ↓reduceDIte, hA₀_eq]
            rw [typeCColRem_Ioi_split s hℓc β.1.2, dite_eq_left hce, ← hnx_eq]
            omega
          · have hnl : β.1.2 ≠ typeCRightEnd ℓ := fun h ↦
              hne_ll (Subtype.ext (Prod.ext (hβ1.trans (typeCHighestSubRoot_fst ℓ).symm)
                (h.trans (typeCHighestSubRoot_snd ℓ).symm)))
            have hd_in : (⟨2 * n - 2 - β.1.2.1,
                by have := β.1.1.isLt; have := β.1.2.isLt; omega⟩ : Fin n) ∈ Finset.Ioi c :=
              Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by
                have := Fin.lt_def.mp hlt; simp only [typeCRightEnd_val] at this; dsimp; omega))
            simp only [typeCSt2, Finsupp.coe_equivFunOnFinite_symm, hβ1, ↓reduceIte, hnb,
              ↓reduceDIte, hnl, hA₀_eq, hd_in]
            rw [typeCColRem_Ioi_split s hℓc β.1.2, dite_eq_left hce, ← hnx_eq]
            omega
        have hlist_mem := mem_support_iterate_natDeriv_list w₂ next₂ hmem_B ops hops_nodup
          (fun p hp ↦ by
            obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hp
            exact (hrem_target β (Finset.mem_toList.mp hβ)).2.2.1)
          (fun p hp h ↦ by
            obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hp
            have hnx := (hrem_target β (Finset.mem_toList.mp hβ)).1
            have hβ1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hβ)).2.1
            exact hℓc.ne (hβ1.symm.trans
              ((congrArg (fun γ : TypeCPosRoot n ↦ γ.1.1) h).symm.trans (congrArg Prod.fst hnx))))
          (fun p hp q hq h ↦ by
            obtain ⟨β₁, hβ₁, rfl⟩ := List.mem_map.mp hp
            obtain ⟨β₂, hβ₂, rfl⟩ := List.mem_map.mp hq
            have hnx := (hrem_target β₁ (Finset.mem_toList.mp hβ₁)).1
            have hβ₂1 := (Finset.mem_filter.mp (Finset.mem_toList.mp hβ₂)).2.1
            exact hℓc.ne (hβ₂1.symm.trans
              ((congrArg (fun γ : TypeCPosRoot n ↦ γ.1.1) h).symm.trans (congrArg Prod.fst hnx))))
          hops_le
        -- Sum of step counts `k_bar + s α_cc + (ops.map Prod.snd).sum = r_c`:
        have hsum_rc : k_bar + (s α_cc + (ops.map Prod.snd).sum) = r_c := by
          have hk_bar_full :
              k_bar = ∑ γ ∈ Finset.univ.filter
                (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCRightEnd c), s γ := by
            dsimp only [k_bar]
            symm
            rw [← Finset.sum_filter_of_ne (p := fun γ : TypeCPosRoot n ↦ ℓ ≤ γ.1.1)
              fun γ _ hne ↦ hs_left γ (Finsupp.mem_support_iff.mpr hne)]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext γ; simp [and_comm]
          have hops_sum : s α_cc + (ops.map Prod.snd).sum =
              ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.1 = c), s γ := by
            have hcc_mem : α_cc ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.1 = c) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, typeCHighestSubRoot_fst c⟩
            rw [← Finset.add_sum_erase _ _ hcc_mem]
            congr 1
            have hnodup_rem : remRoots.Nodup := Finset.nodup_toList remSet
            have heq_map : ops.map Prod.snd = remRoots.map (fun β ↦ s (next₂ β)) := by
              simp [ops, List.map_map, Function.comp_def]
            have htoFin : remRoots.toFinset = remSet := Finset.toList_toFinset remSet
            rw [heq_map, ← List.sum_toFinset _ hnodup_rem, htoFin]
            refine Finset.sum_bij (fun β _ ↦ next₂ β)
              (fun β hβ ↦ by
                obtain ⟨hnx, hne_cc, _⟩ := hrem_target β hβ
                exact Finset.mem_erase.mpr ⟨hne_cc,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Prod.fst hnx⟩⟩)
              (fun β₁ hβ₁ β₂ hβ₂ heq ↦ by
                have e1 := (Finset.mem_filter.mp hβ₁).2.1.trans
                  (Finset.mem_filter.mp hβ₂).2.1.symm
                have e2a := congrArg Prod.snd (hrem_target β₁ hβ₁).1
                have e2b := congrArg Prod.snd (hrem_target β₂ hβ₂).1
                dsimp only at e2a e2b
                have e2 : β₁.1.2 = β₂.1.2 :=
                  e2a.symm.trans ((congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2) heq).trans e2b)
                exact Subtype.ext (Prod.ext e1 e2))
              (fun γ hγ ↦ by
                obtain ⟨hne_cc, hγ_filt⟩ := Finset.mem_erase.mp hγ
                have hγ1 : γ.1.1 = c := (Finset.mem_filter.mp hγ_filt).2
                let β₀ : TypeCPosRoot n :=
                  ⟨(ℓ, γ.1.2),
                   ⟨((typeCLeftEnd_le_iff _ _).mpr hℓc.le).trans (hγ1 ▸ γ.2.1),
                    (hγ1 ▸ γ.2.2).trans ((typeCRightEnd_le_iff c ℓ).mpr hℓc.le)⟩⟩
                have hβ₀_mem : β₀ ∈ remSet := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
                  by_cases hb : γ.1.2.1 < n - 1
                  · exact Or.inl ⟨hb, by have h := hγ1 ▸ Fin.le_def.mp γ.2.1; simpa using h⟩
                  · refine Or.inr ⟨hb, lt_of_le_of_ne (hγ1 ▸ γ.2.2) fun he2 ↦
                      hne_cc (Subtype.ext (Prod.ext (hγ1.trans (typeCHighestSubRoot_fst c).symm)
                        (he2.trans (typeCHighestSubRoot_snd c).symm)))⟩
                exact ⟨β₀, hβ₀_mem, Subtype.ext
                  ((hrem_target β₀ hβ₀_mem).1.trans (Prod.ext hγ1.symm rfl))⟩)
              (fun _ _ ↦ rfl)
          dsimp only [r_c]
          rw [typeCSymLeftMult_def, ← hk_bar_full, ← hops_sum, add_comm]
        have hiter_eq : ((natDeriv w₂ next₂)^[r_c]) Q₀ =
            ((natDeriv w₂ next₂)^[(ops.map Prod.snd).sum])
              (((natDeriv w₂ next₂)^[s α_cc]) (((natDeriv w₂ next₂)^[k_bar]) Q₀)) := by
          rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
            add_comm (ops.map Prod.snd).sum, add_comm (s α_cc + _), hsum_rc]
        rw [show Q₂ = ((natDeriv w₂ next₂)^[r_c]) Q₀ from rfl, hiter_eq]
        suffices hst_eq : (t_B - (ops.map fun p ↦ p.2 • Finsupp.single p.1 1).sum +
            (ops.map fun p ↦ p.2 • Finsupp.single (next₂ p.1) 1).sum) =
            typeCSt2 s ℓ (insert c A₀) by rwa [← hst_eq]
        have hnodup_rem : remRoots.Nodup := Finset.nodup_toList remSet
        have htoFin : remRoots.toFinset = remSet := Finset.toList_toFinset remSet
        have hsum_app : ∀ (f : TypeCPosRoot n → TypeCPosRoot n →₀ ℕ) (γ : TypeCPosRoot n),
            (remRoots.map f).sum γ = ∑ β ∈ remSet, f β γ := fun f γ ↦ by
          have h1 : ∀ l : List (TypeCPosRoot n),
              (l.map f).sum γ = (l.map fun β ↦ f β γ).sum := fun l ↦ by
            induction l with
            | nil => simp
            | cons x xs ihx => simp [ihx]
          rw [h1, ← List.sum_toFinset _ hnodup_rem, htoFin]
        ext γ
        simp only [Finsupp.add_apply, Finsupp.tsub_apply, ops, List.map_map, Function.comp_def]
        rw [hsum_app, hsum_app]
        by_cases hγ1 : γ.1.1 = ℓ
        · have hadd_zero : (∑ β ∈ remSet,
              (s (next₂ β) • Finsupp.single (next₂ β) (1 : ℕ)) γ) = 0 :=
            Finset.sum_eq_zero fun β hβ ↦ by
              have hne : γ ≠ next₂ β := fun h ↦ hℓc.ne
                (hγ1.symm.trans ((congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h).trans
                  (congrArg Prod.fst (hrem_target β hβ).1)))
              simp [Finsupp.single_eq_of_ne hne]
          rw [hadd_zero, add_zero]
          by_cases hγ_ll : γ = α_ll
          · subst hγ_ll
            have hsub_zero : (∑ β ∈ remSet,
                (s (next₂ β) • Finsupp.single β (1 : ℕ)) α_ll) = 0 :=
              Finset.sum_eq_zero fun β hβ ↦ by
                simp [Finsupp.single_eq_of_ne (hrem_target β hβ).2.2.2.1.symm]
            rw [hsub_zero, tsub_zero]
            simp only [t_B, t_A, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single,
              smul_eq_mul, mul_one, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hlc_ne_ll.symm, Finsupp.single_eq_of_ne hcc_ne_ll.symm,
              add_zero, tsub_zero]
            have hnb_ll0 : ¬ ((typeCHighestSubRoot ℓ).1.2.1 < n - 1) := by
              simp only [typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega
            dsimp only [typeCSt2, α_ll]
            rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_left (typeCHighestSubRoot_fst ℓ),
              dite_eq_right hnb_ll0, ite_eq_left (typeCHighestSubRoot_snd ℓ),
              Finsupp.coe_equivFunOnFinite_symm, ite_eq_left (typeCHighestSubRoot_fst ℓ),
              dite_eq_right hnb_ll0, ite_eq_left (typeCHighestSubRoot_snd ℓ)]
            have hsdiff : Finset.Ioi ℓ \ A₀ = insert c (Finset.Ioi ℓ \ insert c A₀) := by
              ext u; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_Ioi]
              exact ⟨fun ⟨h1, h2⟩ ↦ by by_cases huc : u = c <;> simp_all,
                fun h ↦ h.elim (fun huc ↦ ⟨huc ▸ hℓc, huc ▸ hc_not_A₀⟩)
                  fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (Or.inr h3)⟩⟩
            have hc_notin : c ∉ Finset.Ioi ℓ \ insert c A₀ := by simp
            rw [hsdiff, Finset.sum_insert hc_notin]
            dsimp only [k_bar]; omega
          · by_cases hγ_lc : γ = α_lc
            · subst hγ_lc
              have hsub_zero : (∑ β ∈ remSet,
                  (s (next₂ β) • Finsupp.single β (1 : ℕ)) α_lc) = 0 :=
                Finset.sum_eq_zero fun β hβ ↦ by
                  simp [Finsupp.single_eq_of_ne (hrem_target β hβ).2.2.2.2.symm]
              rw [hsub_zero, tsub_zero]
              simp only [t_B, t_A, Finsupp.add_apply, Finsupp.tsub_apply, ht₀_lc,
                Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
                Finsupp.single_eq_of_ne hlc_ne_ll, Finsupp.single_eq_of_ne hcc_ne_lc.symm,
                zero_tsub, zero_add, add_zero]
              have hd_c : (⟨2 * n - 2 - (typeCRightEnd c).1,
                  by have := ℓ.isLt; have := (typeCRightEnd c).isLt; omega⟩ : Fin n) = c :=
                Fin.ext (by simp only [typeCRightEnd_val]; have := c.isLt; omega)
              dsimp only [typeCSt2, α_lc]
              rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_left rfl, dite_eq_right hnb_lc',
                ite_eq_right hne_rc, hd_c, ite_eq_left (Finset.mem_insert_self c A₀), hA₀_eq,
                hk_bar_split]
              exact Nat.add_sub_cancel _ _
            · have hγ_ne_cc : γ ≠ α_cc := fun h ↦ hℓc.ne (by
                have h1 := congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h
                simp only [α_cc, typeCHighestSubRoot_fst] at h1
                exact hγ1.symm.trans h1)
              have htB_γ : t_B γ = typeCSt2 s ℓ A₀ γ := by
                simp only [t_B, t_A, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single,
                  smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hγ_ll,
                  Finsupp.single_eq_of_ne hγ_lc, Finsupp.single_eq_of_ne hγ_ne_cc, tsub_zero,
                  add_zero]
              rw [htB_γ]
              by_cases hγ_rem : γ ∈ remSet
              · have hsub_val : (∑ β ∈ remSet,
                    (s (next₂ β) • Finsupp.single β (1 : ℕ)) γ) = s (next₂ γ) := by
                  rw [Finset.sum_eq_single γ
                    (fun β _ hne ↦ by simp [Finsupp.single_eq_of_ne hne.symm])
                    (fun h ↦ absurd hγ_rem h)]
                  simp
                rw [hsub_val]
                have hnx := (hrem_target γ hγ_rem).1
                have hce : typeCLeftEnd c ≤ γ.1.2 ∧ γ.1.2 ≤ typeCRightEnd c := by
                  have h := (next₂ γ).2; rwa [hnx] at h
                have hnx_eq : next₂ γ = ⟨(c, γ.1.2), hce⟩ := Subtype.ext hnx
                rcases (Finset.mem_filter.mp hγ_rem).2.2 with ⟨hb, _⟩ | ⟨hnb, hlt⟩
                · simp only [typeCSt2, Finsupp.coe_equivFunOnFinite_symm, hγ1, ↓reduceIte, hb,
                    ↓reduceDIte, hA₀_eq]
                  rw [typeCColRem_Ioi_split s hℓc γ.1.2, dite_eq_left hce, ← hnx_eq]
                  omega
                · have hnl : γ.1.2 ≠ typeCRightEnd ℓ := fun h ↦
                    hγ_ll (Subtype.ext (Prod.ext (hγ1.trans (typeCHighestSubRoot_fst ℓ).symm)
                      (h.trans (typeCHighestSubRoot_snd ℓ).symm)))
                  have hd_in : (⟨2 * n - 2 - γ.1.2.1,
                      by have := γ.1.1.isLt; have := γ.1.2.isLt; omega⟩ : Fin n) ∈ Finset.Ioi c :=
                    Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by
                      have := Fin.lt_def.mp hlt; simp only [typeCRightEnd_val] at this
                      dsimp; omega))
                  have hd_ins : (⟨2 * n - 2 - γ.1.2.1,
                      by have := γ.1.1.isLt; have := γ.1.2.isLt; omega⟩ : Fin n) ∈
                      insert c (Finset.Ioi c) := Finset.mem_insert_of_mem hd_in
                  simp only [typeCSt2, Finsupp.coe_equivFunOnFinite_symm, hγ1, ↓reduceIte, hnb,
                    ↓reduceDIte, hnl, hA₀_eq, hd_in, hd_ins]
                  rw [typeCColRem_Ioi_split s hℓc γ.1.2, dite_eq_left hce, ← hnx_eq]
                  omega
              · have hsub_zero : (∑ β ∈ remSet,
                    (s (next₂ β) • Finsupp.single β (1 : ℕ)) γ) = 0 :=
                  Finset.sum_eq_zero fun β hβ ↦ by
                    have hne : γ ≠ β := fun h ↦ hγ_rem (h ▸ hβ)
                    simp [Finsupp.single_eq_of_ne hne]
                rw [hsub_zero, tsub_zero]
                by_cases hb : γ.1.2.1 < n - 1
                · have hncb : ¬ (c.1 ≤ γ.1.2.1) := fun hcb ↦
                    hγ_rem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ1, Or.inl ⟨hb, hcb⟩⟩)
                  have hnce : ¬ (typeCLeftEnd c ≤ γ.1.2 ∧ γ.1.2 ≤ typeCRightEnd c) :=
                    fun ⟨h1, _⟩ ↦ hncb (by simpa using Fin.le_def.mp h1)
                  simp only [typeCSt2, Finsupp.coe_equivFunOnFinite_symm, hγ1, ↓reduceIte, hb,
                    ↓reduceDIte, hA₀_eq]
                  rw [typeCColRem_Ioi_split s hℓc γ.1.2, dite_eq_right hnce, add_zero]
                · have hnl : γ.1.2 ≠ typeCRightEnd ℓ := fun h ↦
                    hγ_ll (Subtype.ext (Prod.ext (hγ1.trans (typeCHighestSubRoot_fst ℓ).symm)
                      (h.trans (typeCHighestSubRoot_snd ℓ).symm)))
                  have hnlt : ¬ (γ.1.2 < typeCRightEnd c) := fun hlt ↦
                    hγ_rem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ1, Or.inr ⟨hb, hlt⟩⟩)
                  have hgt_rc : typeCRightEnd c < γ.1.2 :=
                    lt_of_le_of_ne (le_of_not_gt hnlt)
                      (fun h ↦ hγ_lc (Subtype.ext (Prod.ext hγ1 h.symm)))
                  let d : Fin n := ⟨2 * n - 2 - γ.1.2.1,
                    by have := γ.1.1.isLt; have := γ.1.2.isLt; omega⟩
                  have hd_lt_c : d < c := Fin.lt_def.mpr (by
                    have := Fin.lt_def.mp hgt_rc; simp only [typeCRightEnd_val] at this
                    have := c.isLt; have := γ.1.2.isLt; dsimp [d]; omega)
                  have hd_not1 : d ∉ Finset.Ioi c :=
                    fun h ↦ not_lt_of_gt hd_lt_c (Finset.mem_Ioi.mp h)
                  have hd_not2 : d ∉ insert c (Finset.Ioi c) :=
                    fun h ↦ (Finset.mem_insert.mp h).elim hd_lt_c.ne hd_not1
                  dsimp only [d] at hd_not1 hd_not2
                  dsimp only [typeCSt2]
                  rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_left hγ1, dite_eq_right hb,
                    ite_eq_right hnl, hA₀_eq, ite_eq_right hd_not1,
                    Finsupp.coe_equivFunOnFinite_symm, ite_eq_left hγ1, dite_eq_right hb,
                    ite_eq_right hnl, ite_eq_right hd_not2]
        · -- `γ.1.1 ≠ ℓ`:
          have hsub_zero : (∑ β ∈ remSet,
              (s (next₂ β) • Finsupp.single β (1 : ℕ)) γ) = 0 :=
            Finset.sum_eq_zero fun β hβ ↦ by
              have hne : γ ≠ β := fun h ↦
                hγ1 ((congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h).trans
                  (Finset.mem_filter.mp hβ).2.1)
              simp [Finsupp.single_eq_of_ne hne]
          rw [hsub_zero, tsub_zero]
          by_cases hγc : γ.1.1 = c
          · by_cases hγ_cc : γ = α_cc
            · subst hγ_cc
              have hadd_zero : (∑ β ∈ remSet,
                  (s (next₂ β) • Finsupp.single (next₂ β) (1 : ℕ)) α_cc) = 0 :=
                Finset.sum_eq_zero fun β hβ ↦ by
                  simp [Finsupp.single_eq_of_ne (hrem_target β hβ).2.1.symm]
              rw [hadd_zero, add_zero]
              have hcc1_ne : (typeCHighestSubRoot c).1.1 ≠ ℓ := by
                rw [typeCHighestSubRoot_fst]; exact hℓc.ne'
              have hcc1_notA : (typeCHighestSubRoot c).1.1 ∉ A₀ := by
                rw [typeCHighestSubRoot_fst]; exact hc_not_A₀
              have hcc1_in : (typeCHighestSubRoot c).1.1 ∈ insert c A₀ := by
                rw [typeCHighestSubRoot_fst]; exact Finset.mem_insert_self c A₀
              have ht0_cc : typeCSt2 s ℓ A₀ α_cc = 0 := by
                dsimp only [typeCSt2, α_cc]
                rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_right hcc1_ne,
                  ite_eq_right hcc1_notA]
              have htB_cc : t_B α_cc = s α_cc := by
                simp only [t_B, t_A, Finsupp.add_apply, Finsupp.tsub_apply, ht0_cc,
                  Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne hcc_ne_ll, Finsupp.single_eq_of_ne hcc_ne_lc,
                  zero_tsub, zero_add]
              rw [htB_cc]
              dsimp only [typeCSt2, α_cc]
              rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_right hcc1_ne, ite_eq_left hcc1_in]
            · let β₀ : TypeCPosRoot n :=
                ⟨(ℓ, γ.1.2),
                 ⟨((typeCLeftEnd_le_iff _ _).mpr hℓc.le).trans (hγc ▸ γ.2.1),
                  (hγc ▸ γ.2.2).trans ((typeCRightEnd_le_iff c ℓ).mpr hℓc.le)⟩⟩
              have hβ₀_mem : β₀ ∈ remSet := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_⟩
                by_cases hb : γ.1.2.1 < n - 1
                · exact Or.inl ⟨hb, by have h := hγc ▸ Fin.le_def.mp γ.2.1; simpa using h⟩
                · refine Or.inr ⟨hb, lt_of_le_of_ne (hγc ▸ γ.2.2) fun he2 ↦
                    hγ_cc (Subtype.ext (Prod.ext (hγc.trans (typeCHighestSubRoot_fst c).symm)
                      (he2.trans (typeCHighestSubRoot_snd c).symm)))⟩
              have hnx_β₀ : next₂ β₀ = γ :=
                Subtype.ext ((hrem_target β₀ hβ₀_mem).1.trans (Prod.ext hγc.symm rfl))
              have hadd_val : (∑ β ∈ remSet,
                  (s (next₂ β) • Finsupp.single (next₂ β) (1 : ℕ)) γ) = s γ := by
                rw [Finset.sum_eq_single β₀
                  (fun β hβ hne ↦ by
                    have hγ_ne : γ ≠ next₂ β := fun h ↦ hne <| by
                      have e1 := (Finset.mem_filter.mp hβ).2.1.trans
                        (Finset.mem_filter.mp hβ₀_mem).2.1.symm
                      have e2a := congrArg Prod.snd (hrem_target β hβ).1
                      dsimp only at e2a
                      have e2b : (next₂ β).1.2 = γ.1.2 :=
                        congrArg (fun x : TypeCPosRoot n ↦ x.1.2) h.symm
                      have e2 : β.1.2 = β₀.1.2 := e2a.symm.trans e2b
                      exact Subtype.ext (Prod.ext e1 e2)
                    simp [Finsupp.single_eq_of_ne hγ_ne])
                  (fun h ↦ absurd hβ₀_mem h)]
                simp [hnx_β₀]
              have ht0_γ : typeCSt2 s ℓ A₀ γ = 0 := by
                dsimp only [typeCSt2]
                rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_right hγ1, hγc,
                  ite_eq_right hc_not_A₀]
              have htB_γ : t_B γ = 0 := by
                have hne1 : γ ≠ α_ll := fun h ↦
                  hγ1 (by simpa [α_ll] using congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h)
                have hne2 : γ ≠ α_lc := fun h ↦
                  hγ1 (congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h)
                simp only [t_B, t_A, Finsupp.add_apply, Finsupp.tsub_apply, ht0_γ,
                  Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hne1,
                  Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hγ_cc, zero_tsub, add_zero]
              rw [htB_γ, zero_add, hadd_val]
              dsimp only [typeCSt2]
              rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_right hγ1, hγc,
                ite_eq_left (Finset.mem_insert_self c A₀)]
          · have hadd_zero : (∑ β ∈ remSet,
                (s (next₂ β) • Finsupp.single (next₂ β) (1 : ℕ)) γ) = 0 :=
              Finset.sum_eq_zero fun β hβ ↦ by
                have hne : γ ≠ next₂ β := fun h ↦ hγc
                  ((congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h).trans
                    (congrArg Prod.fst (hrem_target β hβ).1))
                simp [Finsupp.single_eq_of_ne hne]
            have htB_γ : t_B γ = typeCSt2 s ℓ A₀ γ := by
              have hne1 : γ ≠ α_ll := fun h ↦
                hγ1 (by simpa [α_ll] using congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h)
              have hne2 : γ ≠ α_lc := fun h ↦
                hγ1 (congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h)
              have hne3 : γ ≠ α_cc := fun h ↦
                hγc (by simpa [α_cc] using congrArg (fun x : TypeCPosRoot n ↦ x.1.1) h)
              simp only [t_B, t_A, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single,
                smul_eq_mul, mul_one, Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2,
                Finsupp.single_eq_of_ne hne3, tsub_zero, add_zero]
            rw [htB_γ, hadd_zero, add_zero]
            have hiff_ins : γ.1.1 ∈ insert c A₀ ↔ γ.1.1 ∈ A₀ :=
              ⟨fun h ↦ (Finset.mem_insert.mp h).resolve_left hγc, Finset.mem_insert_of_mem⟩
            dsimp only [typeCSt2]
            rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_right hγ1,
              Finsupp.coe_equivFunOnFinite_symm, ite_eq_right hγ1]
            by_cases hA : γ.1.1 ∈ A₀
            · rw [ite_eq_left hA, ite_eq_left (hiff_ins.mpr hA)]
            · rw [ite_eq_right hA, ite_eq_right (mt hiff_ins.mp hA)]
      · exact typeC_stage2_inv_step hℓc hc_not_A₀ hinv₀ (fun β hβ hw ↦ hnext_S₂ β hβ hw)
    · have hA_eq : (c :: tl).toFinset ∩ Finset.Ioi ℓ = A₀ := by
        ext u; simp only [A₀, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_Ioi]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun huc ↦ hℓc (huc ▸ h2)), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hA_eq, typeCStage2Block_def, dite_eq_right hℓc, List.foldr_nil]
      exact ⟨c₀, Q₀, hc₀, hmem₀, hinv₀, rfl⟩

/-- **Type $C_n$ Straightening Leading-Monomial Theorem (`[FFLa2, Theorem 3.4]`,
`main.tex:137-138, 164, 208`)**: for every good linear ordering `g : GoodOrderTypeC n` and every
minimal violation `s ∈ typeCMinimalViolations m`, `straighteningPoly` is nonzero with `degRevLex`
leading exponent `s`. -/
theorem typeC_straightening_leading (n : ℕ) [NeZero n] (K : Type*) [Field K] [CharZero K]
    (g : GoodOrderTypeC n) {m : Fin n → ℕ} {s : TypeCPosRoot n →₀ ℕ}
    (hs_min : s ∈ typeCMinimalViolations m) :
    let lo : LinearOrder (TypeCPosRoot n) := dualPosRootLinearOrder g.linOrder
    have wf : @WellFoundedGT (TypeCPosRoot n) lo.toLT :=
      @Finite.to_wellFoundedGT (TypeCPosRoot n) inferInstance lo.toPreorder
    let D := typeCTriangularLieData n K
    straighteningPoly D typeCStartRoot (typeCDiffOps n K) s ≠ 0 ∧
      (@TauCeti.MonomialOrder.degRevLex (TypeCPosRoot n) lo wf).degree
        (straighteningPoly D typeCStartRoot (typeCDiffOps n K) s) = s := by
  intro lo wf D
  have hs_ne : s ≠ 0 := ne_zero_of_mem_typeCMinimalViolations hs_min
  obtain ⟨p_can, _, hp_supp, _⟩ := exists_canonical_path_of_mem_typeCMinimalViolations hs_min
  let ℓ := typeCMinLeft s hs_ne
  have hs_left : ∀ α ∈ s.support, ℓ ≤ α.1.1 := fun α hα ↦ typeCMinLeft_le hs_ne hα
  -- Combine Long and Short Stage 1 into a common postcondition at `typeCSt2 s ℓ ∅`:
  have hstage1 : ∃ (c₁ : K) (Q₁ : MvPolynomial (TypeCPosRoot n) ℕ),
      c₁ ≠ 0 ∧ typeCSt2 s ℓ ∅ ∈ Q₁.support ∧
      (∀ t ∈ Q₁.support, typeCInv2 s ℓ ∅ t) ∧
      (if typeCIsLong s hs_ne then
        ((List.finRange n).map (typeCLongStage1Block n K s ℓ)).flatten
       else
        ((List.finRange n).map
          (typeCShortStage1Block n K s ℓ (typeCCanonicalRight s hs_ne))).flatten).foldr
        (fun (x : positiveNilradical _ _) q ↦ negDeriv D x.val q)
        (MvPolynomial.X (typeCStartRoot s) ^ s.degree) =
        c₁ • MvPolynomial.map (Nat.castRingHom K) Q₁ := by
    by_cases hbl : typeCIsLong s hs_ne = true
    · obtain ⟨c₁, Q₁, hc₁, hmem₁, hall₁, heq₁⟩ :=
        typeC_long_stage1_eval n K (s := s) ℓ (List.finRange n) (List.nodup_finRange n)
      let C := (List.finRange n).toFinset.filter (fun b : Fin n ↦ ℓ ≤ b ∧ b.1 < n - 1)
      have hst_eq : typeCLongSt1 s ℓ C = typeCSt2 s ℓ ∅ := by
        have hcol_lt_ℓ : ∀ b : Fin n, b < ℓ → typeCUnbarredColSum s b = 0 := fun b hb ↦ by
          rw [typeCUnbarredColSum_def]
          refine Finset.sum_eq_zero fun γ hγ ↦ ?_
          by_contra hne
          have h1 := hs_left γ (Finsupp.mem_support_iff.mpr hne)
          have h2 := (Finset.mem_filter.mp hγ).2 ▸ Fin.le_def.mp γ.2.1
          simp only [typeCLeftEnd_val] at h2
          have := Fin.le_def.mp h1; have := Fin.lt_def.mp hb; omega
        have hsum_C : ∑ b ∈ C, typeCUnbarredColSum s b =
            ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 < n - 1), typeCUnbarredColSum s b := by
          refine Finset.sum_subset (fun b hb ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.2⟩) fun b hb hnot ↦ ?_
          have hnℓ : ¬ (ℓ ≤ b) := fun hℓb ↦ hnot (Finset.mem_filter.mpr
            ⟨List.mem_toFinset.mpr (List.mem_finRange b), hℓb, (Finset.mem_filter.mp hb).2⟩)
          exact hcol_lt_ℓ b (lt_of_not_ge hnℓ)
        have hdeg_rem : s.degree - ∑ b ∈ C, typeCUnbarredColSum s b =
            ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ n - 1 ≤ γ.1.2.1), s γ := by
          have hd := sum_unbarred_add_barred_eq_degree s
          rw [← hsum_C] at hd; omega
        ext α
        by_cases hα1 : α.1.1 = ℓ
        · by_cases hb : α.1.2.1 < n - 1
          · have hne_top : α ≠ typeCHighestSubRoot ℓ := fun h ↦ by
              rw [h, typeCHighestSubRoot_snd, typeCRightEnd_val] at hb
              have := ℓ.isLt; omega
            let b : Fin n := ⟨α.1.2.1, by have := α.1.1.isLt; omega⟩
            have hℓb : ℓ ≤ b := Fin.le_def.mpr (by
              have := hα1 ▸ Fin.le_def.mp α.2.1; simp only [typeCLeftEnd_val] at this; exact this)
            have hb_C : b ∈ C := Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (List.mem_finRange b), hℓb, hb⟩
            simp only [typeCLongSt1_def, typeCSt2, Finsupp.coe_equivFunOnFinite_symm, hne_top,
              hα1, hb, and_self, ↓reduceIte, ↓reduceDIte, b, hb_C, typeCColRem,
              Finset.notMem_empty, not_false_eq_true, and_true]
            rw [typeCUnbarredColSum_def]
            have hfilt : ∀ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.2 = α.1.2),
                s γ ≠ 0 → γ.1.1 = ℓ ∨ ℓ < γ.1.1 := fun γ _ hne ↦
              (eq_or_lt_of_le (hs_left γ (Finsupp.mem_support_iff.mpr hne))).imp Eq.symm id
            have he2 : typeCLeftEnd ⟨α.1.2.1, by have := α.1.1.isLt; have := hb; omega⟩ = α.1.2 :=
              Fin.ext (typeCLeftEnd_val _)
            rw [he2, ← Finset.sum_filter_of_ne hfilt]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext γ; simp
          · by_cases htop : α = typeCHighestSubRoot ℓ
            · subst htop
              have hinv0 := (typeCInv2_empty hs_left).2.2.2
              simp only [typeCLongSt1_def, Finsupp.coe_equivFunOnFinite_symm, ↓reduceIte, hdeg_rem]
              -- Match `typeCSt2 s ℓ ∅ (typeCHighestSubRoot ℓ)` with barred sum via degree identity:
              have hst2_bar : typeCSt2 s ℓ ∅ (typeCHighestSubRoot ℓ) +
                  (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 < n - 1),
                    typeCUnbarredColSum (typeCSt2 s ℓ ∅) b) = (typeCSt2 s ℓ ∅).degree := by
                rw [← sum_unbarred_add_barred_eq_degree (typeCSt2 s ℓ ∅), add_comm]
                congr 1
                have hmem_ll : typeCHighestSubRoot ℓ ∈
                    Finset.univ.filter (fun γ : TypeCPosRoot n ↦ n - 1 ≤ γ.1.2.1) :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simp only [typeCHighestSubRoot_snd, typeCRightEnd_val]; have := ℓ.isLt; omega⟩
                refine (Finset.sum_eq_single (typeCHighestSubRoot ℓ)
                  (fun γ hγ hne ↦ by
                    have hnb' : ¬ (γ.1.2.1 < n - 1) := not_lt_of_ge (Finset.mem_filter.mp hγ).2
                    by_cases hg1 : γ.1.1 = ℓ
                    · have hnl' : γ.1.2 ≠ typeCRightEnd ℓ := fun h2 ↦
                        hne (Subtype.ext (Prod.ext (hg1.trans (typeCHighestSubRoot_fst ℓ).symm)
                          (h2.trans (typeCHighestSubRoot_snd ℓ).symm)))
                      simp [typeCSt2, hg1, hnb', hnl']
                    · simp [typeCSt2, hg1])
                  (fun h ↦ absurd hmem_ll h)).symm
              have hunb_eq : (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 < n - 1),
                  typeCUnbarredColSum (typeCSt2 s ℓ ∅) b) =
                  ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 < n - 1),
                    typeCUnbarredColSum s b := by
                refine Finset.sum_congr rfl fun b hb_f ↦ ?_
                have hb_lt := (Finset.mem_filter.mp hb_f).2
                let ib : Fin (2 * n) := ⟨2 * n - 2 - b.1, by omega⟩
                have hib_ge : n ≤ ib.1 := by dsimp [ib]; omega
                have hib_lt : ib.1 < 2 * n - 1 := by dsimp [ib]; omega
                have hr := (typeCInv2_empty hs_left).2.1 ib hib_ge
                rw [typeCSymRowSum_inr _ ib hib_ge, typeCSymRowSum_inr _ ib hib_ge,
                  dite_eq_left hib_lt, dite_eq_left hib_lt] at hr
                have hb_id : (⟨2 * n - 2 - ib.1, by omega⟩ : Fin n) = b :=
                  Fin.ext (by dsimp [ib]; have := b.isLt; omega)
                rwa [hb_id] at hr
              have hs_deg := sum_unbarred_add_barred_eq_degree s
              omega
            · have hnl : α.1.2 ≠ typeCRightEnd ℓ := fun h2 ↦
                htop (Subtype.ext (Prod.ext (hα1.trans (typeCHighestSubRoot_fst ℓ).symm)
                  (h2.trans (typeCHighestSubRoot_snd ℓ).symm)))
              simp [typeCLongSt1_def, typeCSt2, htop, hα1, hb, hnl]
        · have hne_top : α ≠ typeCHighestSubRoot ℓ :=
            fun h ↦ hα1 (by simpa using congrArg (fun γ : TypeCPosRoot n ↦ γ.1.1) h)
          simp [typeCLongSt1_def, typeCSt2, hne_top, hα1]
      have hstart : typeCStartRoot s = typeCHighestSubRoot ℓ := by
        rw [typeCStartRoot_def, dite_eq_right hs_ne, ite_eq_left hbl]
      refine ⟨c₁, Q₁, hc₁, hst_eq ▸ hmem₁, fun t ht ↦ ?_, ?_⟩
      · rw [hall₁ t ht, hst_eq]; exact typeCInv2_empty hs_left
      · rw [ite_eq_left hbl, hstart]; exact heq₁
    · have hnot_long : ¬ (n - 1 ≤ (typeCMaxRight s hs_ne).1) := by
        simpa [typeCIsLong_eq_true_iff] using hbl
      have hj_lt : (typeCMaxRight s hs_ne).1 < n - 1 := lt_of_not_ge hnot_long
      let j := typeCCanonicalRight s hs_ne
      have hj_val : j.1 = (typeCMaxRight s hs_ne).1 := by
        simp [j, typeCCanonicalRight_def, hnot_long]
      have hj : j.1 < n - 1 := hj_val ▸ hj_lt
      have hℓj : ℓ ≤ j := typeCMinLeft_le_typeCCanonicalRight hs_ne
      obtain ⟨c₁, Q₁, hc₁, hmem₁, hall₁, heq₁⟩ :=
        typeC_short_stage1_eval n K (s := s) hℓj hj (List.finRange n) (List.nodup_finRange n)
      have huniv_Ico : (List.finRange n).toFinset ∩ Finset.Ico ℓ j = Finset.Ico ℓ j := by
        ext x; simp
      rw [huniv_Ico] at hmem₁ hall₁
      have hs_right : ∀ γ ∈ s.support, γ.1.2.1 ≤ j.1 := fun γ hγ ↦ by
        rw [hj_val]; exact Fin.le_def.mp (le_typeCMaxRight hs_ne hγ)
      have hcol_out : ∀ b : Fin n, ¬ (ℓ ≤ b ∧ b ≤ j) → typeCUnbarredColSum s b = 0 :=
        fun b hb_out ↦ by
          rw [typeCUnbarredColSum_def]
          refine Finset.sum_eq_zero fun γ hγ ↦ ?_
          by_contra hne
          have hmem := Finsupp.mem_support_iff.mpr hne
          have h1 := hs_left γ hmem
          have h2 := hs_right γ hmem
          have hγb : γ.1.2.1 = b.1 := by
            simpa using congrArg Fin.val (Finset.mem_filter.mp hγ).2
          have hle_gb : γ.1.1 ≤ b := Fin.le_def.mpr (by
            have := Fin.le_def.mp γ.2.1; simp only [typeCLeftEnd_val] at this; omega)
          exact hb_out ⟨h1.trans hle_gb, Fin.le_def.mpr (hγb ▸ h2)⟩
      have hbar_zero :
          ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ n - 1 ≤ γ.1.2.1), s γ = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ by
          by_contra hne
          have h2 := hs_right γ (Finsupp.mem_support_iff.mpr hne)
          have hge := (Finset.mem_filter.mp hγ).2
          omega
      have hdeg_split :
          s.degree - ∑ b ∈ Finset.Ico ℓ j, typeCUnbarredColSum s b = typeCUnbarredColSum s j := by
        have hd := sum_unbarred_add_barred_eq_degree s
        rw [hbar_zero, add_zero] at hd
        have hsub_Icc : Finset.Icc ℓ j ⊆ Finset.univ.filter (fun b : Fin n ↦ b.1 < n - 1) :=
          fun b hb_in ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Nat.lt_of_le_of_lt (Fin.le_def.mp (Finset.mem_Icc.mp hb_in).2) hj⟩
        have hsum_Icc : (∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ b.1 < n - 1),
            typeCUnbarredColSum s b) = ∑ b ∈ Finset.Icc ℓ j, typeCUnbarredColSum s b :=
          (Finset.sum_subset hsub_Icc fun b _ hnot ↦
            hcol_out b (by simpa [Finset.mem_Icc] using hnot)).symm
        have hIcc_eq : Finset.Icc ℓ j = insert j (Finset.Ico ℓ j) := by
          ext b; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico, Fin.le_def,
            Fin.lt_def, Fin.ext_iff]
          have := Fin.le_def.mp hℓj; omega
        have hj_not : j ∉ Finset.Ico ℓ j := by simp
        rw [hsum_Icc, hIcc_eq, Finset.sum_insert hj_not] at hd
        omega
      have hst_eq : typeCShortSt1 s ℓ j (Finset.Ico ℓ j) = typeCSt2 s ℓ ∅ := by
        ext α
        by_cases hα1 : α.1.1 = ℓ
        · by_cases hb : α.1.2.1 < n - 1
          · let b : Fin n := ⟨α.1.2.1, by have := α.1.1.isLt; have := hb; omega⟩
            have hℓb : ℓ ≤ b := Fin.le_def.mpr (by
              have := hα1 ▸ Fin.le_def.mp α.2.1; simp only [typeCLeftEnd_val] at this; exact this)
            have hcol_eq : typeCColRem s ℓ ∅ α.1.2 = typeCUnbarredColSum s b := by
              rw [typeCColRem, typeCUnbarredColSum_def]
              have he2 : typeCLeftEnd b = α.1.2 := Fin.ext (typeCLeftEnd_val b)
              rw [he2]
              symm
              have hfilt : ∀ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.2 = α.1.2),
                  s γ ≠ 0 → γ.1.1 = ℓ ∨ (ℓ < γ.1.1 ∧ γ.1.1 ∉ (∅ : Finset (Fin n))) :=
                fun γ _ hne ↦ (eq_or_lt_of_le (hs_left γ (Finsupp.mem_support_iff.mpr hne))).imp
                  Eq.symm fun hlt ↦ ⟨hlt, Finset.notMem_empty _⟩
              rw [← Finset.sum_filter_of_ne hfilt]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext γ; simp
            simp only [typeCShortSt1_def, typeCSt2, Finsupp.coe_equivFunOnFinite_symm, hα1, hb,
              and_self, ↓reduceIte, ↓reduceDIte, hcol_eq]
            change (if b = j then s.degree - ∑ x ∈ Finset.Ico ℓ j, typeCUnbarredColSum s x
              else if b ∈ Finset.Ico ℓ j then typeCUnbarredColSum s b else 0) =
              typeCUnbarredColSum s b
            by_cases hbj : b = j
            · rw [ite_eq_left hbj, hdeg_split, hbj]
            · rw [ite_eq_right hbj]
              by_cases hbj_le : b ≤ j
              · have hb_in : b ∈ Finset.Ico ℓ j :=
                  Finset.mem_Ico.mpr ⟨hℓb, lt_of_le_of_ne hbj_le hbj⟩
                rw [ite_eq_left hb_in]
              · have hb_notin : b ∉ Finset.Ico ℓ j :=
                  fun h ↦ hbj_le (Finset.mem_Ico.mp h).2.le
                rw [ite_eq_right hb_notin, hcol_out b (fun h ↦ hbj_le h.2)]
          · simp only [typeCShortSt1_def, typeCSt2, Finsupp.coe_equivFunOnFinite_symm, hα1, hb,
              and_false, ↓reduceIte, ↓reduceDIte]
            by_cases hll : α.1.2 = typeCRightEnd ℓ
            · rw [ite_eq_left hll]
              have hsα : s α = 0 := by_contra fun hne ↦
                hb (Nat.lt_of_le_of_lt (hs_right α (Finsupp.mem_support_iff.mpr hne)) hj)
              have hsum0 : (∑ d ∈ Finset.Ioi ℓ \ ∅,
                  ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦
                    ℓ ≤ γ.1.1 ∧ γ.1.2 = typeCRightEnd d), s γ) = 0 :=
                Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun γ hγ ↦ by
                  by_contra hne
                  have h2 := hs_right γ (Finsupp.mem_support_iff.mpr hne)
                  have he2 := (Finset.mem_filter.mp hγ).2.2
                  rw [he2, typeCRightEnd_val] at h2
                  have := d.isLt; omega
              rw [hsα, hsum0]
            · simp [hll]
        · simp [typeCShortSt1_def, typeCSt2, hα1]
      have hstart : typeCStartRoot s =
          ⟨(ℓ, typeCLeftEnd j),
           ⟨(typeCLeftEnd_le_iff _ _).mpr hℓj, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩ := by
        rw [typeCStartRoot_def, dite_eq_right hs_ne, ite_eq_right hbl]
      refine ⟨c₁, Q₁, hc₁, hst_eq ▸ hmem₁, fun t ht ↦ ?_, ?_⟩
      · rw [hall₁ t ht, hst_eq]; exact typeCInv2_empty hs_left
      · rw [ite_eq_right hbl, hstart]; exact heq₁
  obtain ⟨c₁, Q₁, hc₁, hmem₁, hinv₁, heq₁⟩ := hstage1
  obtain ⟨c₂, Q₂, hc₂, hmem₂, hinv₂, heq₂⟩ :=
    typeC_stage2_eval n K hs_left c₁ hc₁ Q₁ hmem₁ hinv₁
      (List.finRange n) (List.pairwise_lt_finRange n) (fun _ _ u _ ↦ List.mem_finRange u)
  have huniv_Ioi : (List.finRange n).toFinset ∩ Finset.Ioi ℓ = Finset.Ioi ℓ := by ext x; simp
  rw [huniv_Ioi] at hmem₂ hinv₂
  have hst2_end : typeCSt2 s ℓ (Finset.Ioi ℓ) = s := by
    have hrem_end : ∀ α : TypeCPosRoot n, α.1.1 = ℓ →
        typeCColRem s ℓ (Finset.Ioi ℓ) α.1.2 = s α := fun α hα1 ↦ by
      rw [typeCColRem]
      have hmem : α ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦
          γ.1.2 = α.1.2 ∧ (γ.1.1 = ℓ ∨ (ℓ < γ.1.1 ∧ γ.1.1 ∉ Finset.Ioi ℓ))) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl hα1⟩
      exact Finset.sum_eq_single α
        (fun γ hγ hne ↦ by
          obtain ⟨_, he2, hor⟩ := Finset.mem_filter.mp hγ
          rcases hor with hg1 | ⟨hlt, hnot⟩
          · exact absurd (Subtype.ext (Prod.ext (hg1.trans hα1.symm) he2)) hne
          · exact absurd (Finset.mem_Ioi.mpr hlt) hnot)
        (fun h ↦ absurd hmem h)
    ext α
    by_cases hα1 : α.1.1 = ℓ
    · by_cases hb : α.1.2.1 < n - 1
      · simp [typeCSt2, hα1, hb, hrem_end α hα1]
      · by_cases hll : α.1.2 = typeCRightEnd ℓ
        · have hsdiff0 : Finset.Ioi ℓ \ Finset.Ioi ℓ = ∅ := sdiff_self
          dsimp only [typeCSt2]
          rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_left hα1, dite_eq_right hb,
            ite_eq_left hll, hsdiff0, Finset.sum_empty, add_zero]
        · have hd_gt : ℓ < (⟨2 * n - 2 - α.1.2.1,
              by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩ : Fin n) := Fin.lt_def.mpr (by
            have hle := hα1 ▸ Fin.le_def.mp α.2.2
            simp only [typeCRightEnd_val] at hle
            have hne_v : α.1.2.1 ≠ 2 * n - 2 - ℓ.1 :=
              fun h ↦ hll (Fin.ext (h.trans (typeCRightEnd_val ℓ).symm))
            dsimp; omega)
          have hd_in : (⟨2 * n - 2 - α.1.2.1,
              by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩ : Fin n) ∈ Finset.Ioi ℓ :=
            Finset.mem_Ioi.mpr hd_gt
          dsimp only [typeCSt2]
          rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_left hα1, dite_eq_right hb,
            ite_eq_right hll, ite_eq_left hd_in, hrem_end α hα1]
    · by_cases hgt : α.1.1 ∈ Finset.Ioi ℓ
      · dsimp only [typeCSt2]
        rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_right hα1, ite_eq_left hgt]
      · have hs0 : s α = 0 := by_contra fun hne ↦
          hgt (Finset.mem_Ioi.mpr (lt_of_le_of_ne (hs_left α (Finsupp.mem_support_iff.mpr hne))
            (Ne.symm hα1)))
        dsimp only [typeCSt2]
        rw [Finsupp.coe_equivFunOnFinite_symm, ite_eq_right hα1, ite_eq_right hgt, hs0]
  rw [hst2_end] at hmem₂
  have hP_eq : straighteningPoly D typeCStartRoot (typeCDiffOps n K) s =
      c₂ • MvPolynomial.map (Nat.castRingHom K) Q₂ := by
    rw [straighteningPoly_def, typeCDiffOps_def, dite_eq_right hs_ne, expDegree_eq_degree,
      List.foldr_append, heq₁, heq₂]
  refine degRevLex_of_natPoly_dominates g.linOrder hP_eq hc₂ hmem₂
    (fun t ht ↦ (hinv₂ t ht).2.2.2) fun t ht β₀ hne_β₀ hmin_β₀ ↦ ?_
  by_cases hs_β₀ : s β₀ = 0
  · omega
  · have hβ₀_p : β₀ ∈ p_can.roots := (isSupportedOn_def _ _).mp hp_supp β₀ hs_β₀
    have hleft_out : ∀ u : Fin n, u < ℓ → typeCSymLeftMult s u = 0 := fun u hu ↦ by
      rw [typeCSymLeftMult_def]
      have h0a : ∑ γ ∈ Finset.univ.filter (fun γ : TypeCPosRoot n ↦ γ.1.1 = u), s γ = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ by_contra fun hne ↦
          not_le_of_gt ((Finset.mem_filter.mp hγ).2 ▸ hu)
            (hs_left γ (Finsupp.mem_support_iff.mpr hne))
      have h0b : ∑ γ ∈ Finset.univ.filter
          (fun γ : TypeCPosRoot n ↦ γ.1.2 = typeCRightEnd u), s γ = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ by_contra fun hne ↦ by
          have h1 := hs_left γ (Finsupp.mem_support_iff.mpr hne)
          have h2 : γ.1.1 ≤ u :=
            (typeCRightEnd_le_iff u γ.1.1).mp ((Finset.mem_filter.mp hγ).2 ▸ γ.2.2)
          exact not_le_of_gt hu (h1.trans h2)
      omega
    have hrow_t : ∀ i : Fin (2 * n), typeCSymRowSum t i = typeCSymRowSum s i := fun i ↦ by
      by_cases hi : n ≤ i.1
      · exact (hinv₂ t ht).2.1 i hi
      · push Not at hi
        let u : Fin n := ⟨i.1, hi⟩
        have hiu : i = ⟨u.1, by have := u.isLt; omega⟩ := Fin.ext rfl
        by_cases huℓ : u = ℓ
        · let iℓ : Fin (2 * n) := ⟨ℓ.1, by have := ℓ.isLt; omega⟩
          have hi_eq : i = iℓ := Fin.ext (by dsimp [iℓ, u] at huℓ ⊢; exact congrArg Fin.val huℓ)
          rw [hi_eq]
          have hsum_eq : ∑ x : Fin (2 * n), typeCSymRowSum t x =
              ∑ x : Fin (2 * n), typeCSymRowSum s x := by
            rw [sum_typeCSymRowSum, sum_typeCSymRowSum, (hinv₂ t ht).2.2.2]
          have herase_eq : ∑ x ∈ (Finset.univ : Finset (Fin (2 * n))).erase iℓ,
              typeCSymRowSum t x =
              ∑ x ∈ (Finset.univ : Finset (Fin (2 * n))).erase iℓ, typeCSymRowSum s x :=
            Finset.sum_congr rfl fun x hx ↦ by
              have hne_iℓ : x ≠ iℓ := (Finset.mem_erase.mp hx).1
              by_cases hx_ge : n ≤ x.1
              · exact (hinv₂ t ht).2.1 x hx_ge
              · push Not at hx_ge
                let v : Fin n := ⟨x.1, hx_ge⟩
                have hxv : x = ⟨v.1, by have := v.isLt; omega⟩ := Fin.ext rfl
                have hvℓ : v ≠ ℓ := fun hv ↦
                  hne_iℓ (Fin.ext (by dsimp [iℓ, v] at hv ⊢; exact congrArg Fin.val hv))
                rw [hxv, typeCSymRowSum_inl, typeCSymRowSum_inl, (hinv₂ t ht).2.2.1 v hvℓ]
                split_ifs with hv_gt
                · rfl
                · exact (hleft_out v
                    (lt_of_le_of_ne (not_lt.mp (Finset.mem_Ioi.not.mp hv_gt)) hvℓ)).symm
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iℓ),
            ← Finset.add_sum_erase (Finset.univ : Finset (Fin (2 * n))) (typeCSymRowSum s)
              (Finset.mem_univ iℓ), herase_eq] at hsum_eq
          omega
        · rw [hiu, typeCSymRowSum_inl, typeCSymRowSum_inl, (hinv₂ t ht).2.2.1 u huℓ]
          split_ifs with hu_gt
          · rfl
          · exact (hleft_out u
              (lt_of_le_of_ne (not_lt.mp (Finset.mem_Ioi.not.mp hu_gt)) huℓ)).symm
    let i₀ : Fin (2 * n) := (typeCPrimaryPair β₀).1
    let j₀ : Fin (2 * n) := (typeCPrimaryPair β₀).2
    obtain ⟨hij₀, hsum₀⟩ := typeCPrimaryPair_bounds β₀
    have hij₀' : i₀ < j₀ := hij₀
    have hi₀_val : i₀.1 = β₀.1.1.1 := by simp [i₀, typeCPrimaryPair_def]
    have hj₀_val : j₀.1 = β₀.1.2.1 + 1 := by simp [j₀, typeCPrimaryPair_def]
    have hrect_id := upperTri_rect_sub_quadrant (typeCSymMatrix t) (typeCSymMatrix s)
      (fun _ _ ↦ typeCSymMatrix_eq_zero_of_le t) (fun _ _ ↦ typeCSymMatrix_eq_zero_of_le s)
      (fun i ↦ by simpa only [typeCSymRowSum_def] using hrow_t i)
      (fun j ↦ by rw [sum_col_typeCSymMatrix, sum_col_typeCSymMatrix, hrow_t]) hij₀'
    -- Off `(i₀, j₀)` inside `Icc i₀ j₀ × Icc i₀ j₀`, `typeCSymMatrix t` and `typeCSymMatrix s`
    -- agree:
    have hoff : ∀ i ∈ Finset.Icc i₀ j₀, ∀ j ∈ Finset.Icc i₀ j₀,
        (i, j) ≠ (i₀, j₀) → (typeCSymMatrix t i j : ℤ) - (typeCSymMatrix s i j : ℤ) = 0 := by
      intro i hi j hj hp_ne
      have hi_ge : i₀.1 ≤ i.1 := Fin.le_def.mp (Finset.mem_Icc.mp hi).1
      have hj_le : j.1 ≤ j₀.1 := Fin.le_def.mp (Finset.mem_Icc.mp hj).2
      have h1 : typeCPrimaryMat t i j = typeCPrimaryMat s i j := by
        rw [typeCPrimaryMat_def, typeCPrimaryMat_def]
        split_ifs with h
        · let β : TypeCPosRoot n :=
            ⟨(⟨i.1, by have := Fin.lt_def.mp h.1; omega⟩,
              ⟨j.1 - 1, by have := j.isLt; have := Fin.lt_def.mp h.1; omega⟩),
             ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; have := Fin.lt_def.mp h.1; omega,
              by simp only [Fin.le_def, typeCRightEnd_val]; have := Fin.lt_def.mp h.1; omega⟩⟩
          have hle_r : typeCRootLE β β₀ := (typeCRootLE_def _ _).mpr
            ⟨Fin.le_def.mpr (by dsimp [β]; omega), Fin.le_def.mpr (by dsimp [β]; omega)⟩
          have hne_r : β ≠ β₀ := fun heq ↦ hp_ne <| by
            have e1 : i.1 = β₀.1.1.1 := congrArg (fun γ : TypeCPosRoot n ↦ γ.1.1.1) heq
            have e2 : j.1 - 1 = β₀.1.2.1 := congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) heq
            have hj_pos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.mp h.1)
            exact congrArg₂ Prod.mk (Fin.ext (e1.trans hi₀_val.symm))
              (Fin.ext (by rw [hj₀_val]; omega))
          exact hmin_β₀ β (g.lt_of_rootLT ((typeCRootLT_def _ _).mpr ⟨hle_r, hne_r⟩))
        · rfl
      have h2 : typeCPrimaryMat t (spFlip j) (spFlip i) =
          typeCPrimaryMat s (spFlip j) (spFlip i) := by
        rw [typeCPrimaryMat_def, typeCPrimaryMat_def]
        split_ifs with h
        · have hflip_lt : i.1 < j.1 := by
            have := Fin.lt_def.mp h.1; simp only [spFlip_val] at this
            have := i.isLt; have := j.isLt; omega
          have hsum_ge : 2 * n - 1 ≤ i.1 + j.1 := by
            have := h.2; simp only [spFlip_val] at this
            have := i.isLt; have := j.isLt; omega
          let β' : TypeCPosRoot n :=
            ⟨(⟨(spFlip j).1, by have := Fin.lt_def.mp h.1; omega⟩,
              ⟨(spFlip i).1 - 1, by
                have := (spFlip i).isLt; have := Fin.lt_def.mp h.1; omega⟩),
             ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; have := Fin.lt_def.mp h.1; omega,
              by simp only [Fin.le_def, typeCRightEnd_val]; have := Fin.lt_def.mp h.1; omega⟩⟩
          have hle_r : typeCRootLE β' β₀ := (typeCRootLE_def _ _).mpr
            ⟨Fin.le_def.mpr (by
               dsimp [β']; simp only [spFlip_val]; have := j.isLt; omega),
             Fin.le_def.mpr (by
               dsimp [β']; simp only [spFlip_val]; have := i.isLt; omega)⟩
          have hne_r : β' ≠ β₀ := fun heq ↦ hp_ne <| by
            have e1 : (spFlip j).1 = β₀.1.1.1 := congrArg (fun γ : TypeCPosRoot n ↦ γ.1.1.1) heq
            have e2 : (spFlip i).1 - 1 = β₀.1.2.1 :=
              congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) heq
            simp only [spFlip_val] at e1 e2
            have := i.isLt; have := j.isLt
            exact congrArg₂ Prod.mk (Fin.ext (by rw [hi₀_val]; omega))
              (Fin.ext (by rw [hj₀_val]; omega))
          exact hmin_β₀ β' (g.lt_of_rootLT ((typeCRootLT_def _ _).mpr ⟨hle_r, hne_r⟩))
        · rfl
      simp [typeCSymMatrix_def, h1, h2]
    have hrect_eq_diag :
        (∑ i ∈ Finset.Icc i₀ j₀, ∑ j ∈ Finset.Icc i₀ j₀, (typeCSymMatrix t i j : ℤ)) -
          (∑ i ∈ Finset.Icc i₀ j₀, ∑ j ∈ Finset.Icc i₀ j₀, (typeCSymMatrix s i j : ℤ)) =
        (typeCSymMatrix t i₀ j₀ : ℤ) - (typeCSymMatrix s i₀ j₀ : ℤ) := by
      rw [← Finset.sum_sub_distrib]
      have hi₀_mem : i₀ ∈ Finset.Icc i₀ j₀ := Finset.mem_Icc.mpr ⟨le_rfl, hij₀.le⟩
      have hj₀_mem : j₀ ∈ Finset.Icc i₀ j₀ := Finset.mem_Icc.mpr ⟨hij₀.le, le_rfl⟩
      rw [Finset.sum_eq_single i₀
        (fun i hi hne_i ↦ by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j hj ↦ hoff i hi j hj fun h ↦ hne_i (congrArg Prod.fst h))
        (fun h ↦ absurd hi₀_mem h), ← Finset.sum_sub_distrib,
        Finset.sum_eq_single j₀
          (fun j hj hne_j ↦ hoff i₀ hi₀_mem j hj fun h ↦ hne_j (congrArg Prod.snd h))
          (fun h ↦ absurd hj₀_mem h)]
    have hdiag_cases :
        ((typeCSymMatrix t i₀ j₀ : ℤ) - (typeCSymMatrix s i₀ j₀ : ℤ) = (t β₀ : ℤ) - (s β₀ : ℤ)) ∨
        ((typeCSymMatrix t i₀ j₀ : ℤ) - (typeCSymMatrix s i₀ j₀ : ℤ) =
          2 * ((t β₀ : ℤ) - (s β₀ : ℤ))) := by
      simp only [typeCSymMatrix_def, i₀, j₀, typeCPrimaryMat_primaryPair]
      by_cases hlong0 : (typeCPrimaryPair β₀).1.1 + (typeCPrimaryPair β₀).2.1 = 2 * n - 1
      · right
        have hf1 : spFlip (typeCPrimaryPair β₀).2 = (typeCPrimaryPair β₀).1 := Fin.ext (by
          simp only [spFlip_val]; have := (typeCPrimaryPair β₀).2.isLt; omega)
        have hf2 : spFlip (typeCPrimaryPair β₀).1 = (typeCPrimaryPair β₀).2 := Fin.ext (by
          simp only [spFlip_val]; have := (typeCPrimaryPair β₀).1.isLt; omega)
        rw [hf1, hf2, typeCPrimaryMat_primaryPair, typeCPrimaryMat_primaryPair]
        push_cast; ring
      · left
        have hlt_sum : (typeCPrimaryPair β₀).1.1 + (typeCPrimaryPair β₀).2.1 < 2 * n - 1 :=
          lt_of_le_of_ne hsum₀ hlong0
        have hnot_b : ¬ (spFlip (typeCPrimaryPair β₀).2 < spFlip (typeCPrimaryPair β₀).1 ∧
            (spFlip (typeCPrimaryPair β₀).2).1 + (spFlip (typeCPrimaryPair β₀).1).1 ≤
              2 * n - 1) := fun ⟨_, hs_le⟩ ↦ by
          simp only [spFlip_val] at hs_le
          have := (typeCPrimaryPair β₀).1.isLt; have := (typeCPrimaryPair β₀).2.isLt; omega
        rw [typeCPrimaryMat_def, typeCPrimaryMat_def, dite_eq_right hnot_b, dite_eq_right hnot_b]
        simp
    have hquad_s : ∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Ioi j₀, (typeCSymMatrix s i j : ℤ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ by
        have hi_lt : i.1 < i₀.1 := Fin.lt_def.mp (Finset.mem_Iio.mp hi)
        have hj_gt : j₀.1 < j.1 := Fin.lt_def.mp (Finset.mem_Ioi.mp hj)
        have hp1_0 : typeCPrimaryMat s i j = 0 := by
          rw [typeCPrimaryMat_def]
          split_ifs with h
          · let γ : TypeCPosRoot n :=
              ⟨(⟨i.1, by have := Fin.lt_def.mp h.1; omega⟩,
                ⟨j.1 - 1, by have := j.isLt; have := Fin.lt_def.mp h.1; omega⟩),
               ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; have := Fin.lt_def.mp h.1; omega,
                by simp only [Fin.le_def, typeCRightEnd_val]; have := Fin.lt_def.mp h.1; omega⟩⟩
            by_contra hne
            have hγ_p : γ ∈ p_can.roots := (isSupportedOn_def _ _).mp hp_supp γ hne
            rcases chain_of_pairwise_lt p_can.strictlyIncreasing (S := p_can.roots.toFinset)
                (fun _ ↦ List.mem_toFinset.mp) γ (List.mem_toFinset.mpr hγ_p)
                β₀ (List.mem_toFinset.mpr hβ₀_p) with hle | hle
            · have h2 : j.1 - 1 ≤ β₀.1.2.1 := Fin.le_def.mp hle.2
              omega
            · have h1 : β₀.1.1.1 ≤ i.1 := Fin.le_def.mp hle.1
              omega
          · rfl
        have hp2_0 : typeCPrimaryMat s (spFlip j) (spFlip i) = 0 := by
          rw [typeCPrimaryMat_def]
          split_ifs with h
          · have hsum_ge : 2 * n - 1 ≤ i.1 + j.1 := by
              have := h.2; simp only [spFlip_val] at this
              have := i.isLt; have := j.isLt; omega
            let γ' : TypeCPosRoot n :=
              ⟨(⟨(spFlip j).1, by have := Fin.lt_def.mp h.1; omega⟩,
                ⟨(spFlip i).1 - 1, by
                  have := (spFlip i).isLt; have := Fin.lt_def.mp h.1; omega⟩),
               ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; have := Fin.lt_def.mp h.1; omega,
                by simp only [Fin.le_def, typeCRightEnd_val]; have := Fin.lt_def.mp h.1; omega⟩⟩
            by_contra hne
            have hγ'_p : γ' ∈ p_can.roots := (isSupportedOn_def _ _).mp hp_supp γ' hne
            rcases chain_of_pairwise_lt p_can.strictlyIncreasing (S := p_can.roots.toFinset)
                (fun _ ↦ List.mem_toFinset.mp) γ' (List.mem_toFinset.mpr hγ'_p)
                β₀ (List.mem_toFinset.mpr hβ₀_p) with hle | hle
            · have h2 : (spFlip i).1 - 1 ≤ β₀.1.2.1 := Fin.le_def.mp hle.2
              simp only [spFlip_val] at h2
              have := i.isLt; omega
            · have h1 : β₀.1.1.1 ≤ (spFlip j).1 := Fin.le_def.mp hle.1
              simp only [spFlip_val] at h1
              have := j.isLt; omega
          · rfl
        simp [typeCSymMatrix_def, hp1_0, hp2_0]
    have hquad_t : 0 ≤ ∑ i ∈ Finset.Iio i₀, ∑ j ∈ Finset.Ioi j₀, (typeCSymMatrix t i j : ℤ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    rw [hrect_eq_diag, hquad_s, sub_zero] at hrect_id
    rcases hdiag_cases with hd | hd <;> rw [hd] at hrect_id <;> omega

end StraighteningProof

end Papers.arxiv_2401_01634
