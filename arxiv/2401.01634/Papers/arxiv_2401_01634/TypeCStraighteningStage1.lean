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

public import Papers.arxiv_2401_01634.TypeCStraighteningOps

/-!
# Type $C_n$ ($\mathfrak{sp}_{2n}$) Stage 1 Straightening Evaluation and Row-Sum Step

Evaluates the Short-End (Levi $A_{n-1}$) and Long-End Stage 1 raising-operator blocks on the
starting monomial `X (typeCStartRoot s) ^ s.degree` (`typeC_short_stage1_eval` and
`typeC_long_stage1_eval`), and proves the symplectic row-sum transition law
`typeCSymRowSum_step_stage2` for individual Stage 2 steps.

## Main declarations

* `Papers.«arxiv-2401.01634».typeCShortSt1` / `typeC_short_stage1_eval`: Stage 1 multi-exponent
  profile and polynomial support propagation for short-end violations.
* `Papers.«arxiv-2401.01634».typeCLongSt1` / `typeC_long_stage1_eval`: Stage 1 multi-exponent
  profile and polynomial support propagation for long-end violations.
* `Papers.«arxiv-2401.01634».typeCSymRowSum_step_stage2`: symplectic row-sum shift across one
  Stage 2 step.

## Source correspondence

* Section 2.1 (`main.tex:128-140`, `[FFLa2, Theorem 3.4]`) and Section 3 (`\label{sec-main}`,
  `main.tex:205-212`) of `arXiv:2401.01634v2`, verified under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open LieAlgebra.Symplectic
open MvPolynomial (monomial)
open TauCeti (positiveNilradical negativeNilradical borelSubalgebra posRoots)
open scoped Matrix MonomialOrder

section Stage1Eval

/-- Stage 1 exponent state for short-end Type $C_n$ straightening. -/
noncomputable def typeCShortSt1 {n : ℕ} (s : TypeCPosRoot n →₀ ℕ)
    (ℓ j : Fin n) (C : Finset (Fin n)) : TypeCPosRoot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun α ↦
    if h : α.1.1 = ℓ ∧ α.1.2.1 < n - 1 then
      let b : Fin n := ⟨α.1.2.1, by have := α.1.1.isLt; have := h.2; omega⟩
      if b = j then s.degree - ∑ x ∈ C, typeCUnbarredColSum s x
      else if b ∈ C then typeCUnbarredColSum s b
      else 0
    else 0

theorem typeCShortSt1_def {n : ℕ} (s : TypeCPosRoot n →₀ ℕ)
    (ℓ j : Fin n) (C : Finset (Fin n)) :
    typeCShortSt1 s ℓ j C =
      Finsupp.equivFunOnFinite.symm fun α ↦
        if h : α.1.1 = ℓ ∧ α.1.2.1 < n - 1 then
          let b : Fin n := ⟨α.1.2.1, by have := α.1.1.isLt; have := h.2; omega⟩
          if b = j then s.degree - ∑ x ∈ C, typeCUnbarredColSum s x
          else if b ∈ C then typeCUnbarredColSum s b
          else 0
        else 0 := id rfl

/-- Stage 1 exponent state for long-end Type $C_n$ straightening. -/
noncomputable def typeCLongSt1 {n : ℕ} (s : TypeCPosRoot n →₀ ℕ)
    (ℓ : Fin n) (C : Finset (Fin n)) : TypeCPosRoot n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun α ↦
    if α = typeCHighestSubRoot ℓ then
      s.degree - ∑ x ∈ C, typeCUnbarredColSum s x
    else if h : α.1.1 = ℓ ∧ α.1.2.1 < n - 1 then
      let b : Fin n := ⟨α.1.2.1, by have := α.1.1.isLt; have := h.2; omega⟩
      if b ∈ C then typeCUnbarredColSum s b else 0
    else 0

theorem typeCLongSt1_def {n : ℕ} (s : TypeCPosRoot n →₀ ℕ)
    (ℓ : Fin n) (C : Finset (Fin n)) :
    typeCLongSt1 s ℓ C =
      Finsupp.equivFunOnFinite.symm fun α ↦
        if α = typeCHighestSubRoot ℓ then
          s.degree - ∑ x ∈ C, typeCUnbarredColSum s x
        else if h : α.1.1 = ℓ ∧ α.1.2.1 < n - 1 then
          let b : Fin n := ⟨α.1.2.1, by have := α.1.1.isLt; have := h.2; omega⟩
          if b ∈ C then typeCUnbarredColSum s b else 0
        else 0 := id rfl

theorem typeC_short_stage1_eval (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {s : TypeCPosRoot n →₀ ℕ} {ℓ j : Fin n} (hℓj : ℓ ≤ j) (hj : j.1 < n - 1)
    (L : List (Fin n)) (hL : L.Nodup) :
    let D := typeCTriangularLieData n K
    let α_top : TypeCPosRoot n :=
      ⟨(ℓ, typeCLeftEnd j), ⟨(typeCLeftEnd_le_iff _ _).mpr hℓj, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
    let C := L.toFinset ∩ Finset.Ico ℓ j
    ∃ (c₁ : K) (Q₁ : MvPolynomial (TypeCPosRoot n) ℕ),
      c₁ ≠ 0 ∧ typeCShortSt1 s ℓ j C ∈ Q₁.support ∧
      (∀ t ∈ Q₁.support, t = typeCShortSt1 s ℓ j C) ∧
      (L.map (typeCShortStage1Block n K s ℓ j)).flatten.foldr
        (fun (x : positiveNilradical _ _) q ↦ negDeriv D x.val q)
        (MvPolynomial.X α_top ^ s.degree) = c₁ • MvPolynomial.map (Nat.castRingHom K) Q₁ := by
  intro D α_top
  induction L with
  | nil =>
    let Q₀ : MvPolynomial (TypeCPosRoot n) ℕ := monomial (s.degree • Finsupp.single α_top 1) 1
    have hst0 : typeCShortSt1 s ℓ j ∅ = s.degree • Finsupp.single α_top 1 := by
      ext α
      simp only [typeCShortSt1, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_empty, tsub_zero,
        Finset.notMem_empty, ↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases h1 : α.1.1 = ℓ ∧ α.1.2.1 < n - 1
      · simp only [h1, and_self, ↓reduceDIte]
        by_cases h2 : (⟨α.1.2.1, by have := α.1.1.isLt; have := h1.2; omega⟩ : Fin n) = j
        · have hα : α = α_top := Subtype.ext (Prod.ext h1.1
            (Fin.ext ((congrArg Fin.val h2).trans (typeCLeftEnd_val j).symm)))
          subst hα; simp [α_top]
        · have hne : α ≠ α_top := fun h ↦
            h2 (Fin.ext (by simpa [α_top] using congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) h))
          simp [h2, Finsupp.single_eq_of_ne hne]
      · have hne : α ≠ α_top := fun h ↦ h1 (by subst h; exact ⟨rfl, by simpa [α_top] using hj⟩)
        simp [h1, Finsupp.single_eq_of_ne hne]
    refine ⟨1, Q₀, one_ne_zero, by simp [hst0, Q₀], ?_,
      by simp [Q₀, MvPolynomial.X_pow_eq_monomial]⟩
    intro t ht; simp only [List.toFinset_nil, Finset.empty_inter, hst0]
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
  | cons b tl ih =>
    obtain ⟨hb_not_tl, htl_nodup⟩ := List.nodup_cons.mp hL
    obtain ⟨c₀, Q₀, hc₀, hmem₀, hall₀, heq₀⟩ := ih htl_nodup
    set C₀ := tl.toFinset ∩ Finset.Ico ℓ j
    rw [List.map_cons, List.flatten_cons, List.foldr_append, heq₀]
    by_cases hb : ℓ ≤ b ∧ b < j
    · have hb_full : ℓ ≤ b ∧ b < j ∧ j.1 < n - 1 := ⟨hb.1, hb.2, hj⟩
      have hb_Ico : b ∈ Finset.Ico ℓ j := Finset.mem_Ico.mpr hb
      have hb_not_C₀ : b ∉ C₀ := fun h ↦ hb_not_tl (List.mem_toFinset.mp (Finset.mem_inter.mp h).1)
      have hC_eq : (b :: tl).toFinset ∩ Finset.Ico ℓ j = insert b C₀ := by
        ext x; simp only [C₀, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id fun htl ↦ ⟨htl, h2⟩,
          fun h ↦ h.elim (fun hxb ↦ ⟨Or.inl hxb, hxb ▸ hb_Ico⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hC_eq, typeCShortStage1Block_def, dite_eq_left hb_full]
      let b1 : Fin n := ⟨b.1 + 1, Nat.lt_of_le_of_lt hb.2 j.isLt⟩
      let α_op : TypeCPosRoot n :=
        ⟨(b1, typeCLeftEnd j),
         ⟨(typeCLeftEnd_le_iff _ _).mpr hb.2, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
      let α_dst : TypeCPosRoot n :=
        ⟨(ℓ, typeCLeftEnd b),
         ⟨(typeCLeftEnd_le_iff _ _).mpr hb.1, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
      let w₁ : TypeCPosRoot n → ℕ := fun β ↦ if β = α_top then 1 else 0
      let next₁ : TypeCPosRoot n → TypeCPosRoot n := fun _ ↦ α_dst
      let S₁ : Set (TypeCPosRoot n) := { β | β.1.1 = ℓ ∧ β.1.2 ≤ typeCLeftEnd j }
      have hsupp_S₁ : ∀ t ∈ Q₀.support, ∀ β ∈ t.support, β ∈ S₁ := fun t ht β hβ ↦ by
        rw [hall₀ t ht] at hβ
        simp only [typeCShortSt1, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm] at hβ
        by_cases h1 : β.1.1 = ℓ ∧ β.1.2.1 < n - 1
        · simp only [h1, and_self, ↓reduceDIte] at hβ
          refine ⟨h1.1, ?_⟩
          by_cases h2 : (⟨β.1.2.1, by have := β.1.1.isLt; have := h1.2; omega⟩ : Fin n) = j
          · exact Fin.le_def.mpr (by rw [typeCLeftEnd_val]; exact (congrArg Fin.val h2).le)
          · by_cases h3 : (⟨β.1.2.1, by have := β.1.1.isLt; have := h1.2; omega⟩ : Fin n) ∈ C₀
            · exact Fin.le_def.mpr (by
                rw [typeCLeftEnd_val]
                exact (Fin.lt_def.mp (Finset.mem_Ico.mp (Finset.mem_inter.mp h3).2).2).le)
            · simp [h2, h3] at hβ
        · simp [h1] at hβ
      rw [foldr_replicate_derivation_map_natCast (negDeriv D (typeCRootVecE n K α_op))
        (⟨typeCRootVecE n K α_op,
          (typeCTriangularLieData_rootVecE n K α_op).symm ▸
            D.rootVecE_mem_positiveNilradical α_op⟩ : positiveNilradical _ _)
        (fun (y : positiveNilradical _ _) q ↦ negDeriv D y.val q) (fun _ ↦ rfl) w₁ next₁ S₁ 1
        (fun β hβ ↦ negDeriv_typeC_short_stage1 n K hb.1 hb.2 hj β hβ.1 hβ.2)
        (fun _ _ _ ↦ ⟨rfl, (typeCLeftEnd_le_iff _ _).mpr hb.2.le⟩)
        (typeCUnbarredColSum s b) c₀ hsupp_S₁]
      let r_b := typeCUnbarredColSum s b
      have hsum_le : (∑ x ∈ C₀, typeCUnbarredColSum s x) + r_b ≤ s.degree := by
        have hsub_f : insert b C₀ ⊆ Finset.univ.filter (fun x : Fin n ↦ x.1 < n - 1) :=
          fun x hx ↦ by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxC
            · exact Nat.lt_trans (Fin.lt_def.mp hb.2) hj
            · exact Nat.lt_trans
                (Fin.lt_def.mp (Finset.mem_Ico.mp (Finset.mem_inter.mp hxC).2).2) hj
        have hle1 := Finset.sum_le_sum_of_subset (f := typeCUnbarredColSum s) hsub_f
        rw [Finset.sum_insert hb_not_C₀, add_comm] at hle1
        have hdeg := sum_unbarred_add_barred_eq_degree s
        omega
      have hrb_le : r_b ≤ (typeCShortSt1 s ℓ j C₀) α_top := by
        simp only [typeCShortSt1, α_top, Finsupp.coe_equivFunOnFinite_symm, typeCLeftEnd_val,
          hj, and_self, ↓reduceDIte, ↓reduceIte]
        omega
      have hdst_ne : α_dst ≠ α_top := fun h ↦
        hb.2.ne (Fin.ext (by
          simpa [α_dst, α_top] using congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) h))
      have hb_lt_n1 : b.1 < n - 1 := Nat.lt_trans (Fin.lt_def.mp hb.2) hj
      have hfinal_eq :
          typeCShortSt1 s ℓ j C₀ - r_b • Finsupp.single α_top 1 + r_b • Finsupp.single α_dst 1 =
            typeCShortSt1 s ℓ j (insert b C₀) := by
        ext α
        simp only [typeCShortSt1, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finset.sum_insert hb_not_C₀, Finset.mem_insert]
        by_cases h1 : α.1.1 = ℓ ∧ α.1.2.1 < n - 1
        · simp only [h1, and_self, ↓reduceDIte]
          by_cases h2 : (⟨α.1.2.1, by have := α.1.1.isLt; have := h1.2; omega⟩ : Fin n) = j
          · have hα : α = α_top := Subtype.ext (Prod.ext h1.1
              (Fin.ext ((congrArg Fin.val h2).trans (typeCLeftEnd_val j).symm)))
            subst hα
            simp only [α_top, typeCLeftEnd_val, ↓reduceIte, Finsupp.single_eq_same,
              Finsupp.single_eq_of_ne hdst_ne.symm, add_zero, r_b]
            omega
          · have hα_top : α ≠ α_top := fun h ↦
              h2 (Fin.ext (by
                simpa [α_top] using congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) h))
            by_cases h3 : (⟨α.1.2.1, by have := α.1.1.isLt; have := h1.2; omega⟩ : Fin n) = b
            · have hα_dst : α = α_dst := Subtype.ext (Prod.ext h1.1
                (Fin.ext ((congrArg Fin.val h3).trans (typeCLeftEnd_val b).symm)))
              subst hα_dst
              simp [α_dst, hb.2.ne, hb_not_C₀, Finsupp.single_eq_of_ne hdst_ne, r_b]
            · have hα_dst : α ≠ α_dst := fun h ↦
                h3 (Fin.ext (by
                  simpa [α_dst] using congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) h))
              simp [h2, h3, Finsupp.single_eq_of_ne hα_top, Finsupp.single_eq_of_ne hα_dst]
        · have hα_top : α ≠ α_top := fun h ↦ h1 (by subst h; exact ⟨rfl, by simpa [α_top] using hj⟩)
          have hα_dst : α ≠ α_dst :=
            fun h ↦ h1 (by subst h; exact ⟨rfl, by simpa [α_dst] using hb_lt_n1⟩)
          simp [h1, Finsupp.single_eq_of_ne hα_top, Finsupp.single_eq_of_ne hα_dst]
      let Q₁ := ((natDeriv w₁ next₁)^[r_b]) Q₀
      refine ⟨c₀ * 1 ^ r_b, Q₁, by simp [hc₀], ?_, ?_, rfl⟩
      · rw [← hfinal_eq]
        exact mem_support_iterate_natDeriv_of_le w₁ next₁ hmem₀ hdst_ne (by simp [w₁]) hrb_le
      · have hinv := support_iterate_natDeriv w₁ next₁
          (fun m t ↦ m ≤ r_b →
            t = typeCShortSt1 s ℓ j C₀ - m • Finsupp.single α_top 1 + m • Finsupp.single α_dst 1)
          (fun t ht _ ↦ by simpa using hall₀ t ht)
          (fun m t ihm β _ hw_ne hm1 ↦ by
            have hβα : β = α_top := by by_contra hne; simp [w₁, hne] at hw_ne
            subst hβα
            rw [ihm (Nat.le_of_succ_le hm1)]
            ext γ
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single, smul_eq_mul,
              mul_one, next₁]
            by_cases hγ1 : γ = α_top
            · subst hγ1
              simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hdst_ne.symm, add_zero]
              have := hrb_le; omega
            · by_cases hγ2 : γ = α_dst
              · subst hγ2
                simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hdst_ne, tsub_zero]
                omega
              · simp [Finsupp.single_eq_of_ne hγ1, Finsupp.single_eq_of_ne hγ2])
          r_b
        intro t ht
        exact (hinv t ht le_rfl).trans hfinal_eq
    · have hb_not_full : ¬ (ℓ ≤ b ∧ b < j ∧ j.1 < n - 1) := fun h ↦ hb ⟨h.1, h.2.1⟩
      have hC_eq : (b :: tl).toFinset ∩ Finset.Ico ℓ j = C₀ := by
        ext x; simp only [C₀, List.toFinset_cons, Finset.mem_inter, Finset.mem_insert,
          Finset.mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun hxb ↦ hb (hxb ▸ h2)), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hC_eq, typeCShortStage1Block_def, dite_eq_right hb_not_full, List.foldr_nil]
      exact ⟨c₀, Q₀, hc₀, hmem₀, hall₀, rfl⟩

theorem typeC_long_stage1_eval (n : ℕ) (K : Type*) [Field K] [CharZero K]
    {s : TypeCPosRoot n →₀ ℕ} (ℓ : Fin n)
    (L : List (Fin n)) (hL : L.Nodup) :
    let D := typeCTriangularLieData n K
    let α_top := typeCHighestSubRoot ℓ
    let C := L.toFinset.filter (fun b : Fin n ↦ ℓ ≤ b ∧ b.1 < n - 1)
    ∃ (c₁ : K) (Q₁ : MvPolynomial (TypeCPosRoot n) ℕ),
      c₁ ≠ 0 ∧ typeCLongSt1 s ℓ C ∈ Q₁.support ∧
      (∀ t ∈ Q₁.support, t = typeCLongSt1 s ℓ C) ∧
      (L.map (typeCLongStage1Block n K s ℓ)).flatten.foldr
        (fun (x : positiveNilradical _ _) q ↦ negDeriv D x.val q)
        (MvPolynomial.X α_top ^ s.degree) = c₁ • MvPolynomial.map (Nat.castRingHom K) Q₁ := by
  intro D α_top
  induction L with
  | nil =>
    let Q₀ : MvPolynomial (TypeCPosRoot n) ℕ := monomial (s.degree • Finsupp.single α_top 1) 1
    have hst0 : typeCLongSt1 s ℓ ∅ = s.degree • Finsupp.single α_top 1 := by
      ext α
      simp only [typeCLongSt1, Finsupp.coe_equivFunOnFinite_symm, Finset.sum_empty, tsub_zero,
        Finset.notMem_empty, ↓reduceIte, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases h1 : α = α_top
      · subst h1; simp [α_top]
      · simp [h1, α_top, Finsupp.single_eq_of_ne h1]
    refine ⟨1, Q₀, one_ne_zero, by simp [hst0, Q₀], ?_,
      by simp [Q₀, MvPolynomial.X_pow_eq_monomial]⟩
    intro t ht; simp only [List.toFinset_nil, Finset.filter_empty, hst0]
    exact Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset ht)
  | cons b tl ih =>
    obtain ⟨hb_not_tl, htl_nodup⟩ := List.nodup_cons.mp hL
    obtain ⟨c₀, Q₀, hc₀, hmem₀, hall₀, heq₀⟩ := ih htl_nodup
    set C₀ := tl.toFinset.filter (fun x : Fin n ↦ ℓ ≤ x ∧ x.1 < n - 1)
    rw [List.map_cons, List.flatten_cons, List.foldr_append, heq₀]
    by_cases hb : ℓ ≤ b ∧ b.1 < n - 1
    · have hb_not_C₀ : b ∉ C₀ :=
        fun h ↦ hb_not_tl (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      have hC_eq :
          ((b :: tl).toFinset.filter fun x : Fin n ↦ ℓ ≤ x ∧ x.1 < n - 1) = insert b C₀ := by
        ext x; simp only [C₀, List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.imp id fun htl ↦ ⟨htl, h2⟩,
          fun h ↦ h.elim (fun hxb ↦ ⟨Or.inl hxb, hxb ▸ hb⟩) fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hC_eq, typeCLongStage1Block_def, dite_eq_left hb]
      let b1 : Fin n := ⟨b.1 + 1, by omega⟩
      let α_op : TypeCPosRoot n :=
        ⟨(ℓ, typeCRightEnd b1),
         ⟨typeCLeftEnd_le_typeCRightEnd ℓ b1,
          (typeCRightEnd_le_iff b1 ℓ).mpr (Nat.le_succ_of_le (Fin.le_def.mp hb.1))⟩⟩
      let α_dst : TypeCPosRoot n :=
        ⟨(ℓ, typeCLeftEnd b),
         ⟨(typeCLeftEnd_le_iff _ _).mpr hb.1, typeCLeftEnd_le_typeCRightEnd _ _⟩⟩
      let w₁ : TypeCPosRoot n → ℕ := fun β ↦ if β = α_top then 1 else 0
      let next₁ : TypeCPosRoot n → TypeCPosRoot n := fun _ ↦ α_dst
      let S₁ : Set (TypeCPosRoot n) := { β | β = α_top ∨ (β.1.1 = ℓ ∧ β.1.2.1 < n - 1) }
      have hsupp_S₁ : ∀ t ∈ Q₀.support, ∀ β ∈ t.support, β ∈ S₁ := fun t ht β hβ ↦ by
        rw [hall₀ t ht] at hβ
        simp only [typeCLongSt1, Finsupp.mem_support_iff, Finsupp.coe_equivFunOnFinite_symm] at hβ
        by_cases h1 : β = α_top
        · exact Or.inl h1
        · by_cases h2 : β.1.1 = ℓ ∧ β.1.2.1 < n - 1
          · exact Or.inr h2
          · simp [h1, h2, α_top] at hβ
      rw [foldr_replicate_derivation_map_natCast (negDeriv D (typeCRootVecE n K α_op))
        (⟨typeCRootVecE n K α_op,
          (typeCTriangularLieData_rootVecE n K α_op).symm ▸
            D.rootVecE_mem_positiveNilradical α_op⟩ : positiveNilradical _ _)
        (fun (y : positiveNilradical _ _) q ↦ negDeriv D y.val q) (fun _ ↦ rfl) w₁ next₁ S₁ 1
        (fun β hβ ↦ negDeriv_typeC_long_stage1 n K hb.1 hb.2 β hβ)
        (fun _ _ _ ↦ Or.inr ⟨rfl, by simpa [next₁, α_dst] using hb.2⟩)
        (typeCUnbarredColSum s b) c₀ hsupp_S₁]
      let r_b := typeCUnbarredColSum s b
      have hsum_le : (∑ x ∈ C₀, typeCUnbarredColSum s x) + r_b ≤ s.degree := by
        have hsub_f : insert b C₀ ⊆ Finset.univ.filter (fun x : Fin n ↦ x.1 < n - 1) :=
          fun x hx ↦ by
            rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            rcases Finset.mem_insert.mp hx with rfl | hxC
            · exact hb.2
            · exact (Finset.mem_filter.mp hxC).2.2
        have hle1 := Finset.sum_le_sum_of_subset (f := typeCUnbarredColSum s) hsub_f
        rw [Finset.sum_insert hb_not_C₀, add_comm] at hle1
        have hdeg := sum_unbarred_add_barred_eq_degree s
        omega
      have hrb_le : r_b ≤ (typeCLongSt1 s ℓ C₀) α_top := by
        simp only [typeCLongSt1, α_top, Finsupp.coe_equivFunOnFinite_symm, ↓reduceIte]
        omega
      have hdst_ne : α_dst ≠ α_top := fun h ↦ by
        have := congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) h
        simp only [α_dst, α_top, typeCLeftEnd_val, typeCHighestSubRoot_snd,
          typeCRightEnd_val] at this
        have := ℓ.isLt; have := hb.2; omega
      have hfinal_eq :
          typeCLongSt1 s ℓ C₀ - r_b • Finsupp.single α_top 1 + r_b • Finsupp.single α_dst 1 =
            typeCLongSt1 s ℓ (insert b C₀) := by
        ext α
        simp only [typeCLongSt1, Finsupp.add_apply, Finsupp.tsub_apply,
          Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_single, smul_eq_mul, mul_one,
          Finset.sum_insert hb_not_C₀, Finset.mem_insert]
        by_cases h1 : α = α_top
        · subst h1
          simp only [α_top, ↓reduceIte, Finsupp.single_eq_same,
            Finsupp.single_eq_of_ne hdst_ne.symm, add_zero, r_b]
          omega
        · simp only [show ¬ (α = typeCHighestSubRoot ℓ) from h1, ↓reduceIte]
          by_cases h2 : α.1.1 = ℓ ∧ α.1.2.1 < n - 1
          · simp only [h2, and_self, ↓reduceDIte]
            by_cases h3 : (⟨α.1.2.1, by have := α.1.1.isLt; have := h2.2; omega⟩ : Fin n) = b
            · have hα_dst : α = α_dst := Subtype.ext (Prod.ext h2.1
                (Fin.ext ((congrArg Fin.val h3).trans (typeCLeftEnd_val b).symm)))
              subst hα_dst
              simp [α_dst, hb_not_C₀, Finsupp.single_eq_of_ne hdst_ne, r_b]
            · have hα_dst : α ≠ α_dst := fun h ↦
                h3 (Fin.ext (by
                  simpa [α_dst] using congrArg (fun γ : TypeCPosRoot n ↦ γ.1.2.1) h))
              simp [h3, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne hα_dst]
          · have hα_dst : α ≠ α_dst :=
              fun h ↦ h2 (by subst h; exact ⟨rfl, by simpa [α_dst] using hb.2⟩)
            simp [h2, Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne hα_dst]
      let Q₁ := ((natDeriv w₁ next₁)^[r_b]) Q₀
      refine ⟨c₀ * 1 ^ r_b, Q₁, by simp [hc₀], ?_, ?_, rfl⟩
      · rw [← hfinal_eq]
        exact mem_support_iterate_natDeriv_of_le w₁ next₁ hmem₀ hdst_ne (by simp [w₁]) hrb_le
      · have hinv := support_iterate_natDeriv w₁ next₁
          (fun m t ↦ m ≤ r_b →
            t = typeCLongSt1 s ℓ C₀ - m • Finsupp.single α_top 1 + m • Finsupp.single α_dst 1)
          (fun t ht _ ↦ by simpa using hall₀ t ht)
          (fun m t ihm β _ hw_ne hm1 ↦ by
            have hβα : β = α_top := by by_contra hne; simp [w₁, hne] at hw_ne
            subst hβα
            rw [ihm (Nat.le_of_succ_le hm1)]
            ext γ
            simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.smul_single, smul_eq_mul,
              mul_one, next₁]
            by_cases hγ1 : γ = α_top
            · subst hγ1
              simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hdst_ne.symm, add_zero]
              have := hrb_le; omega
            · by_cases hγ2 : γ = α_dst
              · subst hγ2
                simp only [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hdst_ne, tsub_zero]
                omega
              · simp [Finsupp.single_eq_of_ne hγ1, Finsupp.single_eq_of_ne hγ2])
          r_b
        intro t ht
        exact (hinv t ht le_rfl).trans hfinal_eq
    · have hC_eq : ((b :: tl).toFinset.filter fun x : Fin n ↦ ℓ ≤ x ∧ x.1 < n - 1) = C₀ := by
        ext x; simp only [C₀, List.toFinset_cons, Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun hxb ↦ hb (hxb ▸ h2)), h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
      rw [hC_eq, typeCLongStage1Block_def, dite_eq_right hb, List.foldr_nil]
      exact ⟨c₀, Q₀, hc₀, hmem₀, hall₀, rfl⟩

theorem typeCSymRowSum_step_stage2 {n : ℕ} {ℓ c : Fin n} (hℓc : ℓ < c)
    {t : TypeCPosRoot n →₀ ℕ} {α : TypeCPosRoot n} (hα : α ∈ t.support)
    (hw : typeCStage2Weight ℓ c α ≠ 0) (i : Fin (2 * n)) :
    let α' := typeCStage2NextClean hℓc α
    typeCSymRowSum (t - Finsupp.single α 1 + Finsupp.single α' 1) i =
      if i = ⟨ℓ.1, by have := ℓ.isLt; omega⟩ then typeCSymRowSum t i - 1
      else if i = ⟨c.1, by have := c.isLt; omega⟩ then typeCSymRowSum t i + 1
      else typeCSymRowSum t i := by
  intro α'
  have ht_split : t - Finsupp.single α 1 + Finsupp.single α' 1 + Finsupp.single α 1 =
      t + Finsupp.single α' 1 := by
    ext γ
    simp only [Finsupp.add_apply, Finsupp.tsub_apply]
    by_cases hγα : γ = α
    · subst hγα
      have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hα)
      simp only [Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne hγα]
  have hrow_eq :
      typeCSymRowSum (t - Finsupp.single α 1 + Finsupp.single α' 1) i +
        typeCSymRowSum (Finsupp.single α 1) i =
      typeCSymRowSum t i + typeCSymRowSum (Finsupp.single α' 1) i := by
    rw [← typeCSymRowSum_add, ← typeCSymRowSum_add, ht_split]
  rw [typeCSymRowSum_single, typeCSymRowSum_single] at hrow_eq
  have hα1 : α.1.1 = ℓ := by by_contra hne; simp [typeCStage2Weight_def, hne] at hw
  let iℓ : Fin (2 * n) := ⟨ℓ.1, by have := ℓ.isLt; omega⟩
  let ic : Fin (2 * n) := ⟨c.1, by have := c.isLt; omega⟩
  have hiℓ_ne_ic : iℓ ≠ ic :=
    fun h ↦ hℓc.ne (Fin.ext (by simpa [iℓ, ic] using congrArg Fin.val h))
  have hp1_α : (typeCPrimaryPair α).1 = iℓ := Fin.ext (by simp [typeCPrimaryPair_def, hα1, iℓ])
  set d' : ℕ := (if i = (typeCPrimaryPair α').1 then 1 else 0) +
    (if i = spFlip (typeCPrimaryPair α').2 then 1 else 0)
  set d₀ : ℕ := (if i = iℓ then 1 else 0) +
    (if i = spFlip (typeCPrimaryPair α).2 then 1 else 0)
  have hdelta : d' + (if i = ic then 0 else 1) = d₀ + (if i = iℓ then 0 else 1) := by
    dsimp only [d', d₀]
    rw [show α' = typeCStage2NextClean hℓc α from rfl, typeCStage2NextClean_def]
    by_cases hb : α.1.2.1 < n - 1
    · have hcb : c.1 ≤ α.1.2.1 := by
        by_contra hnc; simp [typeCStage2Weight_def, hα1, hb, hnc] at hw
      rw [dite_eq_left hb, dite_eq_left hcb]
      have hp1' : (typeCPrimaryPair ⟨(c, α.1.2),
          ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; exact hcb,
           by simp only [Fin.le_def, typeCRightEnd_val]; have := c.isLt; omega⟩⟩).1 = ic :=
        Fin.ext (by simp [typeCPrimaryPair_def, ic])
      have hp2' : (typeCPrimaryPair ⟨(c, α.1.2),
          ⟨by simp only [Fin.le_def, typeCLeftEnd_val]; exact hcb,
           by simp only [Fin.le_def, typeCRightEnd_val]; have := c.isLt; omega⟩⟩).2 =
          (typeCPrimaryPair α).2 := Fin.ext (by simp [typeCPrimaryPair_def])
      rw [hp1', hp2']
      by_cases h1 : i = iℓ <;> by_cases h2 : i = ic
      · exact absurd (h1.symm.trans h2) hiℓ_ne_ic
      · simp only [h1, hiℓ_ne_ic, ↓reduceIte]; omega
      · simp only [h2, hiℓ_ne_ic.symm, ↓reduceIte]; omega
      · simp only [h1, h2, ↓reduceIte]
    · rw [dite_eq_right hb]
      by_cases hlong : α.1.2 = typeCRightEnd ℓ
      · rw [ite_eq_left hlong]
        have hfℓ : spFlip (typeCPrimaryPair α).2 = iℓ := Fin.ext (by
          simp only [spFlip_val, typeCPrimaryPair_def, hlong, typeCRightEnd_val, iℓ]
          have := ℓ.isLt; omega)
        have hfc : spFlip (typeCPrimaryPair ⟨(ℓ, typeCRightEnd c),
            ⟨typeCLeftEnd_le_typeCRightEnd ℓ c, (typeCRightEnd_le_iff c ℓ).mpr hℓc.le⟩⟩).2 = ic :=
          Fin.ext (by
            simp only [spFlip_val, typeCPrimaryPair_def, typeCRightEnd_val, ic]
            have := c.isLt; omega)
        have hp1' : (typeCPrimaryPair ⟨(ℓ, typeCRightEnd c),
            ⟨typeCLeftEnd_le_typeCRightEnd ℓ c, (typeCRightEnd_le_iff c ℓ).mpr hℓc.le⟩⟩).1 = iℓ :=
          Fin.ext (by simp [typeCPrimaryPair_def, iℓ])
        rw [hfℓ, hp1', hfc]
        by_cases h1 : i = iℓ <;> by_cases h2 : i = ic
        · exact absurd (h1.symm.trans h2) hiℓ_ne_ic
        · simp only [h1, hiℓ_ne_ic, ↓reduceIte]
        · simp only [h2, hiℓ_ne_ic.symm, ↓reduceIte]
        · simp only [h1, h2, ↓reduceIte]
      · rw [ite_eq_right hlong]
        by_cases hrc : α.1.2 = typeCRightEnd c
        · rw [ite_eq_left hrc]
          have hfc : spFlip (typeCPrimaryPair α).2 = ic := Fin.ext (by
            simp only [spFlip_val, typeCPrimaryPair_def, hrc, typeCRightEnd_val, ic]
            have := c.isLt; omega)
          have hp1' : (typeCPrimaryPair (typeCHighestSubRoot c)).1 = ic :=
            Fin.ext (by simp [typeCPrimaryPair_def, ic])
          have hf2' : spFlip (typeCPrimaryPair (typeCHighestSubRoot c)).2 = ic := Fin.ext (by
            simp only [spFlip_val, typeCPrimaryPair_def, typeCHighestSubRoot_snd,
              typeCRightEnd_val, ic]
            have := c.isLt; omega)
          rw [hfc, hp1', hf2']
          by_cases h1 : i = iℓ <;> by_cases h2 : i = ic
          · exact absurd (h1.symm.trans h2) hiℓ_ne_ic
          · simp only [h1, hiℓ_ne_ic, ↓reduceIte]
          · simp only [h2, hiℓ_ne_ic.symm, ↓reduceIte]
          · simp only [h1, h2, ↓reduceIte]
        · rw [ite_eq_right hrc]
          let d : Fin n := ⟨2 * n - 2 - α.1.2.1, by have := α.1.1.isLt; have := α.1.2.isLt; omega⟩
          let id_fin : Fin (2 * n) := ⟨d.1, by have := d.isLt; omega⟩
          have hfd : spFlip (typeCPrimaryPair α).2 = id_fin := Fin.ext (by
            simp only [spFlip_val, typeCPrimaryPair_def, id_fin, d]
            have := α.1.2.isLt; omega)
          let γ_cd : TypeCPosRoot n :=
            ⟨(min c d, typeCRightEnd (max c d)),
             ⟨typeCLeftEnd_le_typeCRightEnd _ _, (typeCRightEnd_le_iff _ _).mpr min_le_max⟩⟩
          have hsum_cd :
              (if i = (typeCPrimaryPair γ_cd).1 then 1 else 0) +
                (if i = spFlip (typeCPrimaryPair γ_cd).2 then 1 else 0) =
              (if i = ic then 1 else 0) + (if i = id_fin then 1 else 0) := by
            rcases le_total c d with hcd | hdc
            · have hp1' : (typeCPrimaryPair γ_cd).1 = ic :=
                Fin.ext (by simp [γ_cd, typeCPrimaryPair_def, min_eq_left hcd, ic])
              have hf2' : spFlip (typeCPrimaryPair γ_cd).2 = id_fin := Fin.ext (by
                simp only [γ_cd, spFlip_val, typeCPrimaryPair_def, max_eq_right hcd,
                  typeCRightEnd_val, id_fin]
                have := d.isLt; omega)
              rw [hp1', hf2']
            · have hp1' : (typeCPrimaryPair γ_cd).1 = id_fin :=
                Fin.ext (by simp [γ_cd, typeCPrimaryPair_def, min_eq_right hdc, id_fin])
              have hf2' : spFlip (typeCPrimaryPair γ_cd).2 = ic := Fin.ext (by
                simp only [γ_cd, spFlip_val, typeCPrimaryPair_def, max_eq_left hdc,
                  typeCRightEnd_val, ic]
                have := c.isLt; omega)
              rw [hp1', hf2', add_comm]
          rw [hfd, hsum_cd]
          by_cases h1 : i = iℓ <;> by_cases h2 : i = ic
          · exact absurd (h1.symm.trans h2) hiℓ_ne_ic
          · simp only [h1, hiℓ_ne_ic, ↓reduceIte]; omega
          · simp only [h2, hiℓ_ne_ic.symm, ↓reduceIte]; omega
          · simp only [h1, h2, ↓reduceIte]
  rw [hp1_α] at hrow_eq
  have hge1 : 1 ≤ typeCSymRowSum t iℓ := by
    have ht_decomp : t = (t - Finsupp.single α 1) + Finsupp.single α 1 := by
      ext γ; simp only [Finsupp.add_apply, Finsupp.tsub_apply]
      by_cases hγα : γ = α
      · subst hγα; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hα); simp; omega
      · simp [Finsupp.single_eq_of_ne hγα]
    conv_rhs => rw [ht_decomp]
    rw [typeCSymRowSum_add, typeCSymRowSum_single, hp1_α, ite_eq_left rfl]
    omega
  change typeCSymRowSum (t - Finsupp.single α 1 + Finsupp.single α' 1) i =
    if i = iℓ then typeCSymRowSum t i - 1
    else if i = ic then typeCSymRowSum t i + 1
    else typeCSymRowSum t i
  by_cases h1 : i = iℓ
  · have hge1' : 1 ≤ typeCSymRowSum t i := h1 ▸ hge1
    rw [ite_eq_right (h1 ▸ hiℓ_ne_ic), ite_eq_left h1] at hdelta
    rw [ite_eq_left h1]
    omega
  · by_cases h2 : i = ic
    · rw [ite_eq_left h2, ite_eq_right h1] at hdelta
      rw [ite_eq_right h1, ite_eq_left h2]
      omega
    · rw [ite_eq_right h2, ite_eq_right h1] at hdelta
      rw [ite_eq_right h1, ite_eq_right h2]
      omega

end Stage1Eval

end Papers.arxiv_2401_01634
