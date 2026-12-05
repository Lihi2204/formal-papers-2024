module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sylwia Antoniuk and Christian Reiher,
"Sets and partitions minimising small differences", arXiv:2410.23868 (v1),
https://arxiv.org/abs/2410.23868. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
the original authors is implied. See Papers/arxiv_2410_23868/README.md.
-/

public import Papers.arxiv_2410_23868.CircleConfigCompact

/-!
# Endpoint Representation of Finite Circle-Interval Unions

Shows that every finite union of $n$ circle intervals on $\mathbb{R}/L\mathbb{Z}$
($1 \le L \le 12n + 1$) not covering the entire circle is almost-everywhere equal (up to
translation) to `configCircleSet L a` for some $(a, L) \in \mathrm{ConfigDomain}\ n$.

## Main declarations

* `exists_configDomain_ae_eq`: representation of any union of $n$ circle intervals on
  $\mathrm{AddCircle}\ L$ ($1 \le L \le 12n + 1$, $A \ne \mathrm{Set.univ}$) by a configuration in
  `ConfigDomain n`.

## Source correspondence

Formalizes the interval-endpoint representation of finite unions of circle intervals in the proof
of Proposition 3.2 (`\label{prop:32}`, `main.tex`,
lines 1029–1036).
-/

@[expose] public section

namespace Papers.arxiv_2410_23868

open MeasureTheory MeasureTheory.Measure Set AddCircle Function
open scoped ENNReal NNReal Pointwise symmDiff

/-- Structural insertion of a nonempty half-open interval
$[u, v) \subseteq [\mathrm{lo}, \mathrm{hi}]$ into a sorted tuple of $m$ intervals in
$[\mathrm{lo}, \mathrm{hi}]$, producing a sorted tuple of $m + 1$ intervals with exact union
`configRealSet b ∪ Set.Ico u v`. -/
private lemma insert_Ico_into_configRealSet :
    ∀ (m : ℕ) {lo hi : ℝ} (b : Fin (2 * m) → ℝ),
      Monotone b → (∀ j, lo ≤ b j) → (∀ j, b j ≤ hi) →
      ∀ {u v : ℝ}, lo ≤ u → u < v → v ≤ hi →
      ∃ c : Fin (2 * (m + 1)) → ℝ,
        Monotone c ∧ (∀ j, lo ≤ c j) ∧ (∀ j, c j ≤ hi) ∧
        configRealSet c = configRealSet b ∪ Set.Ico u v
  | 0, lo, hi, _, _, _, _, u, v, hlo_u, huv, hv_hi => by
      let c : Fin 2 → ℝ := fun j ↦ if j.val = 0 then u else v
      refine ⟨c, fun i j hij ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
      · fin_cases i <;> fin_cases j <;> simp_all [c, huv.le]
      · fin_cases j <;> simp [c, hlo_u, hlo_u.trans huv.le]
      · fin_cases j <;> simp [c, huv.le.trans hv_hi, hv_hi]
      · ext x
        rw [configRealSet_def, configRealSet_def]
        simp [c]
  | m + 1, lo, hi, b, hmono, hblo, hbhi, u, v, hlo_u, huv, hv_hi => by
      let b0 := b ⟨0, by omega⟩
      let b1 := b ⟨1, by omega⟩
      have hb01 : b0 ≤ b1 := hmono (Fin.mk_le_mk.mpr (by omega))
      let tail : Fin (2 * m) → ℝ := fun j ↦ b ⟨j.val + 2, by omega⟩
      have htail_mono : Monotone tail := fun i j hij ↦
        hmono (Fin.mk_le_mk.mpr (by omega))
      have htail_hi : ∀ j, tail j ≤ hi := fun j ↦ hbhi _
      have hsplit_b : configRealSet b = Set.Ico b0 b1 ∪ configRealSet tail := by
        ext x
        rw [configRealSet_def, configRealSet_def]
        simp only [mem_iUnion, Fin.exists_fin_succ, mem_union]
        rfl
      by_cases h1 : b1 < u
      · have htail_b1 : ∀ j, b1 ≤ tail j := fun j ↦
          hmono (Fin.mk_le_mk.mpr (by omega))
        obtain ⟨c', hc'_mono, hc'_b1, hc'_hi, hc'_eq⟩ :=
          insert_Ico_into_configRealSet m tail htail_mono htail_b1 htail_hi h1.le huv hv_hi
        let c : Fin (2 * (m + 2)) → ℝ := fun j ↦
          if h0 : j.val = 0 then b0
          else if h1' : j.val = 1 then b1
          else c' ⟨j.val - 2, by omega⟩
        refine ⟨c, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          have hij' : i.val ≤ j.val := hij
          dsimp only [c]
          split_ifs with hi0 hi1 hj0 hj1 hj0' hj1' hj0'' hj1''
          · exact le_rfl
          · exact hb01
          · exact hb01.trans (hc'_b1 _)
          · exfalso; omega
          · exact le_rfl
          · exact hc'_b1 _
          · exfalso; omega
          · exfalso; omega
          · exact hc'_mono (Fin.mk_le_mk.mpr (by omega))
        · intro j
          dsimp only [c]
          split_ifs
          · exact hblo _
          · exact hblo _
          · exact (hblo _).trans (hc'_b1 _)
        · intro j
          dsimp only [c]
          split_ifs
          · exact hbhi _
          · exact hbhi _
          · exact hc'_hi _
        · have hsplit_c : configRealSet c = Set.Ico b0 b1 ∪ configRealSet c' := by
            ext x
            rw [configRealSet_def, configRealSet_def]
            simp only [mem_iUnion, Fin.exists_fin_succ, mem_union, c]
            rfl
          rw [hsplit_c, hsplit_b, hc'_eq, union_assoc]
      · push Not at h1
        by_cases h2 : v < b0
        · let c : Fin (2 * (m + 2)) → ℝ := fun j ↦
            if h0 : j.val = 0 then u
            else if h1' : j.val = 1 then v
            else b ⟨j.val - 2, by omega⟩
          refine ⟨c, ?_, ?_, ?_, ?_⟩
          · intro i j hij
            have hij' : i.val ≤ j.val := hij
            dsimp only [c]
            split_ifs with hi0 hi1 hj0 hj1 hj0' hj1' hj0'' hj1''
            · exact le_rfl
            · exact huv.le
            · exact huv.le.trans (h2.le.trans (hmono (Fin.mk_le_mk.mpr (by omega))))
            · exfalso; omega
            · exact le_rfl
            · exact h2.le.trans (hmono (Fin.mk_le_mk.mpr (by omega)))
            · exfalso; omega
            · exfalso; omega
            · exact hmono (Fin.mk_le_mk.mpr (by omega))
          · intro j
            dsimp only [c]
            split_ifs
            · exact hlo_u
            · exact hlo_u.trans huv.le
            · exact hblo _
          · intro j
            dsimp only [c]
            split_ifs
            · exact huv.le.trans hv_hi
            · exact hv_hi
            · exact hbhi _
          · have hsplit_c : configRealSet c = Set.Ico u v ∪ configRealSet b := by
              ext x
              rw [configRealSet_def, configRealSet_def]
              simp only [mem_iUnion, Fin.exists_fin_succ, mem_union, c]
              rfl
            rw [hsplit_c, union_comm]
        · push Not at h2
          let u' := min b0 u
          let v' := max b1 v
          have hu'v' : u' < v' :=
            lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le huv (le_max_right _ _))
          have hlo_u' : lo ≤ u' := le_min (hblo _) hlo_u
          have hv'_hi : v' ≤ hi := max_le (hbhi _) hv_hi
          have htail_lo : ∀ j, lo ≤ tail j := fun j ↦ hblo _
          obtain ⟨c', hc'_mono, hc'_lo, hc'_hi, hc'_eq⟩ :=
            insert_Ico_into_configRealSet m tail htail_mono htail_lo htail_hi hlo_u' hu'v' hv'_hi
          let c : Fin (2 * (m + 2)) → ℝ := fun j ↦
            if h0 : j.val = 0 then lo
            else if h1' : j.val = 1 then lo
            else c' ⟨j.val - 2, by omega⟩
          refine ⟨c, ?_, ?_, ?_, ?_⟩
          · intro i j hij
            have hij' : i.val ≤ j.val := hij
            dsimp only [c]
            split_ifs with hi0 hi1 hj0 hj1 hj0' hj1' hj0'' hj1''
            · exact le_rfl
            · exact le_rfl
            · exact hc'_lo _
            · exfalso; omega
            · exact le_rfl
            · exact hc'_lo _
            · exfalso; omega
            · exfalso; omega
            · exact hc'_mono (Fin.mk_le_mk.mpr (by omega))
          · intro j
            dsimp only [c]
            split_ifs
            · exact le_rfl
            · exact le_rfl
            · exact hc'_lo _
          · intro j
            dsimp only [c]
            split_ifs
            · exact hlo_u.trans (huv.le.trans hv_hi)
            · exact hlo_u.trans (huv.le.trans hv_hi)
            · exact hc'_hi _
          · have hmerge : Set.Ico b0 b1 ∪ Set.Ico u v = Set.Ico u' v' := by
              ext x
              simp only [mem_union, Set.mem_Ico, u', v', min_le_iff, lt_max_iff]
              constructor
              · rintro (⟨hx1, hx2⟩ | ⟨hx1, hx2⟩)
                · exact ⟨Or.inl hx1, Or.inl hx2⟩
                · exact ⟨Or.inr hx1, Or.inr hx2⟩
              · rintro ⟨hx1 | hx1, hx2 | hx2⟩
                · exact Or.inl ⟨hx1, hx2⟩
                · by_cases hxb1 : x < b1
                  · exact Or.inl ⟨hx1, hxb1⟩
                  · exact Or.inr ⟨by linarith [not_lt.mp hxb1], hx2⟩
                · by_cases hxv : x < v
                  · exact Or.inr ⟨hx1, hxv⟩
                  · exact Or.inl ⟨by linarith [not_lt.mp hxv], hx2⟩
                · exact Or.inr ⟨hx1, hx2⟩
            have hsplit_c : configRealSet c = Set.Ico lo lo ∪ configRealSet c' := by
              ext x
              rw [configRealSet_def, configRealSet_def]
              simp only [mem_iUnion, Fin.exists_fin_succ, mem_union, c]
              rfl
            rw [hsplit_c, Set.Ico_self, empty_union, hc'_eq, hsplit_b,
              union_right_comm, hmerge, union_comm]

/-- Any finite family of $n$ order-connected subsets of $(0, L)$ ($0 \le L$) has union almost
everywhere equal (in fact differing by at most $2n$ endpoints) to `configRealSet a` for some
monotone tuple $a : \mathrm{Fin}(2n) \to [0, L]$. -/
private lemma exists_configRealSet_ae_eq :
    ∀ (n : ℕ) {L : ℝ}, 0 ≤ L → ∀ (J : Fin n → Set ℝ),
      (∀ i, (J i).OrdConnected) → (∀ i, J i ⊆ Set.Ioo 0 L) →
      ∃ a : Fin (2 * n) → ℝ,
        Monotone a ∧ (∀ j, 0 ≤ a j) ∧ (∀ j, a j ≤ L) ∧
        (⋃ i, J i) =ᵐ[volume] configRealSet a
  | 0, L, _, J, _, _ => by
      refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, ?_⟩
      have h1 : (⋃ i : Fin 0, J i) = ∅ := by ext x; simp
      have h2 : configRealSet (n := 0) Fin.elim0 = ∅ := by
        ext x; rw [configRealSet_def]; simp
      rw [h1, h2]
  | n + 1, L, hL, J, hJ_ord, hJ_sub => by
      obtain ⟨b, hb_mono, hb0, hbL, hb_ae⟩ :=
        exists_configRealSet_ae_eq n hL (fun i : Fin n ↦ J i.castSucc)
          (fun i ↦ hJ_ord _) (fun i ↦ hJ_sub _)
      have hsplit_J : (⋃ i : Fin (n + 1), J i) = (⋃ i : Fin n, J i.castSucc) ∪ J (Fin.last n) := by
        ext x
        simp only [mem_iUnion, Fin.exists_fin_succ', mem_union]
      let Jlast := J (Fin.last n)
      rcases Jlast.eq_empty_or_nonempty with hemp | ⟨y₀, hy₀⟩
      · let a : Fin (2 * (n + 1)) → ℝ := fun j ↦
          if hj : j.val < 2 * n then b ⟨j.val, hj⟩ else L
        refine ⟨a, ?_, ?_, ?_, ?_⟩
        · intro i j hij
          have hij' : i.val ≤ j.val := hij
          dsimp only [a]
          split_ifs with hi hj hj'
          · exact hb_mono (Fin.mk_le_mk.mpr hij')
          · exact hbL _
          · exfalso; omega
          · exact le_rfl
        · intro j; dsimp only [a]; split_ifs; · exact hb0 _
          · exact hL
        · intro j; dsimp only [a]; split_ifs; · exact hbL _
          · exact le_rfl
        · have hcfg : configRealSet a = configRealSet b := by
            ext x
            rw [configRealSet_def, configRealSet_def]
            dsimp only [a]
            simp only [mem_iUnion, Fin.exists_fin_succ', Fin.val_castSucc, Fin.val_last]
            constructor
            · rintro (⟨i, hxi⟩ | hxi)
              · have h0 : 2 * i.val < 2 * n := by omega
                have h1 : 2 * i.val + 1 < 2 * n := by omega
                simp only [h0, h1, ↓reduceDIte] at hxi
                exact ⟨i, hxi⟩
              · have h0 : ¬ 2 * n < 2 * n := by omega
                have h1 : ¬ 2 * n + 1 < 2 * n := by omega
                simp only [h0, h1, ↓reduceDIte, Set.mem_Ico] at hxi
                linarith
            · rintro ⟨i, hxi⟩
              refine Or.inl ⟨i, ?_⟩
              have h0 : 2 * i.val < 2 * n := by omega
              have h1 : 2 * i.val + 1 < 2 * n := by omega
              simp only [h0, h1, ↓reduceDIte]
              exact hxi
          have hemp' : J (Fin.last n) = ∅ := hemp
          rw [hsplit_J, hemp', union_empty, hcfg]
          exact hb_ae
      · have hbdd_below : BddBelow Jlast := ⟨0, fun t ht ↦ (hJ_sub (Fin.last n) ht).1.le⟩
        have hbdd_above : BddAbove Jlast := ⟨L, fun t ht ↦ (hJ_sub (Fin.last n) ht).2.le⟩
        let u := sInf Jlast
        let v := sSup Jlast
        have hu0 : 0 ≤ u := le_csInf ⟨y₀, hy₀⟩ fun t ht ↦ (hJ_sub (Fin.last n) ht).1.le
        have hvL : v ≤ L := csSup_le ⟨y₀, hy₀⟩ fun t ht ↦ (hJ_sub (Fin.last n) ht).2.le
        have huv : u ≤ v := (csInf_le hbdd_below hy₀).trans (le_csSup hbdd_above hy₀)
        have hJlast_ae : Jlast =ᵐ[volume] Set.Ico u v := by
          have hIoo : Set.Ioo u v ⊆ Jlast := by
            rintro t ⟨hut, htv⟩
            obtain ⟨x₁, hx₁, hx₁t⟩ := exists_lt_of_csInf_lt ⟨y₀, hy₀⟩ hut
            obtain ⟨x₂, hx₂, htx₂⟩ := exists_lt_of_lt_csSup ⟨y₀, hy₀⟩ htv
            exact (hJ_ord (Fin.last n)).out hx₁ hx₂ ⟨hx₁t.le, htx₂.le⟩
          have hIcc : Jlast ⊆ Set.Icc u v := fun t ht ↦
            ⟨csInf_le hbdd_below ht, le_csSup hbdd_above ht⟩
          have h1 : Jlast =ᵐ[volume] Set.Ioo u v := by
            refine ae_eq_set.mpr ⟨?_,
              measure_mono_null (Set.sdiff_eq_empty.mpr hIoo).subset measure_empty⟩
            have hdiff : Jlast \ Set.Ioo u v ⊆ {u, v} := by
              rintro t ⟨htJ, hnot⟩
              have ht := hIcc htJ
              rcases eq_or_lt_of_le ht.1 with rfl | hgt
              · exact mem_insert _ _
              · rcases eq_or_lt_of_le ht.2 with rfl | hlt
                · exact mem_insert_of_mem _ (mem_singleton _)
                · exact (hnot ⟨hgt, hlt⟩).elim
            exact measure_mono_null hdiff
              (measure_union_null (measure_singleton u) (measure_singleton v))
          exact h1.trans Ioo_ae_eq_Ico
        rcases eq_or_lt_of_le huv with huv_eq | huv_lt
        · have hemp_ae : Jlast =ᵐ[volume] (∅ : Set ℝ) := by
            rw [← huv_eq, Set.Ico_self] at hJlast_ae
            exact hJlast_ae
          let a : Fin (2 * (n + 1)) → ℝ := fun j ↦
            if hj : j.val < 2 * n then b ⟨j.val, hj⟩ else L
          refine ⟨a, ?_, ?_, ?_, ?_⟩
          · intro i j hij
            have hij' : i.val ≤ j.val := hij
            dsimp only [a]
            split_ifs with hi hj hj'
            · exact hb_mono (Fin.mk_le_mk.mpr hij')
            · exact hbL _
            · exfalso; omega
            · exact le_rfl
          · intro j; dsimp only [a]; split_ifs; · exact hb0 _
            · exact hL
          · intro j; dsimp only [a]; split_ifs; · exact hbL _
            · exact le_rfl
          · have hcfg : configRealSet a = configRealSet b := by
              ext x
              rw [configRealSet_def, configRealSet_def]
              dsimp only [a]
              simp only [mem_iUnion, Fin.exists_fin_succ', Fin.val_castSucc, Fin.val_last]
              constructor
              · rintro (⟨i, hxi⟩ | hxi)
                · have h0 : 2 * i.val < 2 * n := by omega
                  have h1 : 2 * i.val + 1 < 2 * n := by omega
                  simp only [h0, h1, ↓reduceDIte] at hxi
                  exact ⟨i, hxi⟩
                · have h0 : ¬ 2 * n < 2 * n := by omega
                  have h1 : ¬ 2 * n + 1 < 2 * n := by omega
                  simp only [h0, h1, ↓reduceDIte, Set.mem_Ico] at hxi
                  linarith
              · rintro ⟨i, hxi⟩
                refine Or.inl ⟨i, ?_⟩
                have h0 : 2 * i.val < 2 * n := by omega
                have h1 : 2 * i.val + 1 < 2 * n := by omega
                simp only [h0, h1, ↓reduceDIte]
                exact hxi
            rw [hsplit_J, hcfg]
            calc
              (⋃ i : Fin n, J i.castSucc) ∪ Jlast
                  =ᵐ[volume] configRealSet b ∪ (∅ : Set ℝ) :=
                    Filter.EventuallyEqSet.union hb_ae hemp_ae
              _ = configRealSet b := by rw [union_empty]
        · obtain ⟨c, hc_mono, hc0, hcL, hc_eq⟩ :=
            insert_Ico_into_configRealSet n b hb_mono hb0 hbL hu0 huv_lt hvL
          refine ⟨c, hc_mono, hc0, hcL, ?_⟩
          rw [hsplit_J, hc_eq]
          exact Filter.EventuallyEqSet.union hb_ae hJlast_ae

/-- Every finite union $A = \bigcup_{i < n} I_i$ of circle intervals on $\mathrm{AddCircle}\ L$
($1 \le L \le 12n + 1$) with $A \ne \mathrm{Set.univ}$ is almost-everywhere equal (up to a
circular translation) to `configCircleSet L a` for some $(a, L) \in \mathrm{ConfigDomain}\ n$. -/
theorem exists_configDomain_ae_eq {n : ℕ} {L : ℝ} [Fact (0 < L)]
    (hL1 : 1 ≤ L) (hL_hi : L ≤ 12 * (n : ℝ) + 1)
    {I : Fin n → Set (AddCircle L)} (hI : ∀ i, IsCircleInterval (I i))
    (hne_univ : (⋃ i, I i) ≠ Set.univ) :
    ∃ (c : AddCircle L) (a : Fin (2 * n) → ℝ),
      (a, L) ∈ ConfigDomain n ∧ (c +ᵥ (⋃ i, I i)) =ᵐ[volume] configCircleSet L a := by
  have hLpos : 0 < L := Fact.out
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.mpr hne_univ
  refine ⟨-x₀, ?_⟩
  let I' : Fin n → Set (AddCircle L) := fun i ↦ (-x₀) +ᵥ I i
  have hI' : ∀ i, IsCircleInterval (I' i) := fun i ↦ (hI i).vadd (-x₀)
  have h0_notMem : ∀ i, ((0 : ℝ) : AddCircle L) ∉ I' i := by
    intro i h0
    apply hx₀
    rw [mem_iUnion]
    refine ⟨i, ?_⟩
    rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, AddCircle.coe_zero, add_zero] at h0
    exact h0
  let π : ℝ → AddCircle L := (↑)
  let J : Fin n → Set ℝ := fun i ↦ π ⁻¹' (I' i) ∩ Set.Ioo 0 L
  have hJ_ord : ∀ i, (J i).OrdConnected := fun i ↦ by
    simpa only [zero_add] using preimage_inter_ioo_ordConnected_of_notMem 0 (hI' i) (h0_notMem i)
  have hJ_sub : ∀ i, J i ⊆ Set.Ioo 0 L := fun _ ↦ inter_subset_right
  obtain ⟨a, ha_mono, ha0, haL, ha_ae⟩ :=
    exists_configRealSet_ae_eq n hLpos.le J hJ_ord hJ_sub
  refine ⟨a, ⟨ha_mono, ha0, haL, hL1, hL_hi⟩, ?_⟩
  have hvadd_union : (-x₀) +ᵥ (⋃ i, I i) = ⋃ i, I' i := by
    ext y; simp [I', mem_vadd_set_iff_neg_vadd_mem, mem_iUnion]
  have hI'_ae : (⋃ i, I' i) =ᵐ[volume] π '' (⋃ i, J i) := by
    have hsub1 : π '' (⋃ i, J i) ⊆ ⋃ i, I' i := by
      rintro _ ⟨t, ht, rfl⟩
      rcases mem_iUnion.mp ht with ⟨i, hti⟩
      exact mem_iUnion.mpr ⟨i, hti.1⟩
    have hdiff : (⋃ i, I' i) \ π '' (⋃ i, J i) ⊆ {(0 : AddCircle L)} := by
      rintro y ⟨hy, hnot⟩
      rcases mem_iUnion.mp hy with ⟨i, hyi⟩
      let t := AddCircle.measurableEquivIco L 0 y
      have ht_mem : t.1 ∈ Set.Ico 0 L := by simpa only [zero_add] using t.2
      have ht_eq : π t.1 = y := (AddCircle.measurableEquivIco L 0).symm_apply_apply y
      have ht_in : π t.1 ∈ I' i := ht_eq.symm ▸ hyi
      rcases eq_or_lt_of_le ht_mem.1 with ht0 | hgt
      · rw [mem_singleton_iff, ← ht_eq, ← ht0]
        rfl
      · exact (hnot ⟨t.1, mem_iUnion.mpr ⟨i, ⟨ht_in, hgt, ht_mem.2⟩⟩, ht_eq⟩).elim
    have hsing : volume ({(0 : AddCircle L)} : Set (AddCircle L)) = 0 := by
      rw [← Metric.closedBall_zero, AddCircle.volume_closedBall, mul_zero,
        min_eq_right hLpos.le, ENNReal.ofReal_zero]
    exact ae_eq_set.mpr
      ⟨measure_mono_null hdiff hsing, by simp [Set.sdiff_eq_empty.mpr hsub1]⟩
  have hmap_ae : π '' (⋃ i, J i) =ᵐ[volume] configCircleSet L a := by
    have hsymm_sub : symmDiff (π '' (⋃ i, J i)) (π '' configRealSet a) ⊆
        π '' symmDiff (⋃ i, J i) (configRealSet a) := by
      rintro y (⟨⟨t, ht1, rfl⟩, hnot2⟩ | ⟨⟨t, ht2, rfl⟩, hnot1⟩)
      · exact ⟨t, Or.inl ⟨ht1, fun ht2 ↦ hnot2 ⟨t, ht2, rfl⟩⟩, rfl⟩
      · exact ⟨t, Or.inr ⟨ht2, fun ht1 ↦ hnot1 ⟨t, ht1, rfl⟩⟩, rfl⟩
    have hnull_real : volume (symmDiff (⋃ i, J i) (configRealSet a)) = 0 := by
      have h := ae_eq_set.mp ha_ae
      exact measure_union_null h.1 h.2
    have hsub_Ico : symmDiff (⋃ i, J i) (configRealSet a) ⊆ Set.Ico 0 (0 + L) := by
      rw [zero_add]
      rintro t (⟨ht1, _⟩ | ⟨ht2, _⟩)
      · rcases mem_iUnion.mp ht1 with ⟨i, hti⟩
        exact Ioo_subset_Ico_self hti.2
      · exact configRealSet_subset_Ico ha0 haL ht2
    have hpre_eq : π ⁻¹' (π '' symmDiff (⋃ i, J i) (configRealSet a)) ∩ Set.Ico 0 (0 + L) =
        symmDiff (⋃ i, J i) (configRealSet a) := by
      ext t
      simp only [π, mem_inter_iff, mem_preimage, mem_image]
      refine ⟨?_, fun ht ↦ ⟨⟨t, ht, rfl⟩, hsub_Ico ht⟩⟩
      rintro ⟨⟨s, hs, hst⟩, htQ⟩
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (hsub_Ico hs) htQ).mp hst ▸ hs
    have hmeas_img : MeasurableSet (π '' symmDiff (⋃ i, J i) (configRealSet a)) := by
      let e := (AddCircle.measurableEquivIco L 0).symm
      let S := symmDiff (⋃ i, J i) (configRealSet a)
      have hS_meas : MeasurableSet S :=
        (MeasurableSet.iUnion fun i ↦
          ((hI' i).measurableSet.preimage AddCircle.measurable_mk').inter
            measurableSet_Ioo).symmDiff (measurableSet_configRealSet a)
      have heq : π '' S = e '' ((Subtype.val : Set.Ico 0 (0 + L) → ℝ) ⁻¹' S) := by
        ext y
        simp only [π, e, measurableEquivIco, equivIco, QuotientAddGroup.equivIcoMod,
          MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk, Equiv.coe_fn_symm_mk, mem_image,
          mem_preimage, Subtype.exists]
        exact ⟨fun ⟨x, hxS, hy⟩ ↦ ⟨x, hsub_Ico hxS, hxS, hy⟩, fun ⟨x, _, hxS, hy⟩ ↦ ⟨x, hxS, hy⟩⟩
      rw [heq]
      exact e.measurableEmbedding.measurableSet_image' (measurable_subtype_coe hS_meas)
    have hmp : MeasurePreserving π (volume.restrict (Set.Ico 0 (0 + L))) volume := by
      have h := AddCircle.measurePreserving_mk L 0
      rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm] at h
    have hnull_img : volume (π '' symmDiff (⋃ i, J i) (configRealSet a)) = 0 := by
      rw [← hmp.measure_preimage hmeas_img.nullMeasurableSet,
        Measure.restrict_apply' measurableSet_Ico, hpre_eq, hnull_real]
    have hnull_sd : volume (symmDiff (π '' (⋃ i, J i)) (configCircleSet L a)) = 0 :=
      measure_mono_null hsymm_sub hnull_img
    exact ae_eq_set.mpr
      ⟨measure_mono_null subset_union_left hnull_sd, measure_mono_null subset_union_right hnull_sd⟩
  rw [hvadd_union]
  exact hI'_ae.trans hmap_ae

end Papers.arxiv_2410_23868
