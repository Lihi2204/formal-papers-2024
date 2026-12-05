module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Schreier-Aigner, "Growth diagram
   proofs for the Littlewood identities", arXiv:2404.04014, https://arxiv.org/abs/2404.04014,
   DOI: https://doi.org/10.5070/c66165695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04014.CauchyIdentities
public import Papers.arxiv_2404_04014.GrowthInsertion
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Pieri
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
public import TauCeti.Combinatorics.Young.StandardTableau.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.SumOfSquares

/-!
# Squarefree Cauchy Identity `(125)` and Pieri / Dual Pieri Rules

Formalization of the squarefree specialization `∑_{μ ⊢ n} (f_μ)^2 = n!` (`(125)`) of the Cauchy
identity and both generating-function (via Cauchy / dual Cauchy from
`Papers.«arxiv-2404.04014».CauchyIdentities`) and direct insertion bijective proofs of the Pieri
and dual Pieri rules (`(1302)`, `(1305)`, `(1311)`–`(1312)`) for Florian Schreier-Aigner,
*Growth diagram proofs for the Littlewood identities*, `arXiv:2404.04014v1`
(`Littlewood_revisited.tex`, Section 2.4). All declarations in
this module rely only on standard Lean axioms.

## Main declarations

- Squarefree specialization (`(125)`): `boundedSSYTWeightOnesEquivSYT`,
  `coeff_diagramSchurPoly_ones`, `permMatrixEquivPerm`, `eq_125_squarefree_cauchy`.
- Pieri and dual Pieri rules: `eq_1302_pieri_genFun`, `eq_1305_dual_pieri_genFun`,
  `pieri_rule_via_cauchy`, `dual_pieri_rule_via_dual_cauchy`, `pieri_rule_bijective`,
  `dual_pieri_rule_bijective`, `sum_upSet_eq_sum_partition_interlacedBy`,
  `sum_verticalStrip_eq_sum_partition_verticalStrip`.
-/

public section
open scoped BigOperators Nat
namespace Papers.arxiv_2404_04014

/-! ### 1. Squarefree Specialization `(125)` of the Cauchy Identity -/

private lemma boundedSSYTWeightOnes_injective {n : ℕ} {μ : YoungDiagram} (hμ : μ.card = n)
    (T : TauCeti.BoundedSSYT n μ)
    (hT : T.weight = Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) :
    Function.Injective (fun c : ↥μ.cells ↦ (⟨T.1 c.1.1 c.1.2,
      T.entry_lt ((YoungDiagram.mem_cells _).mp c.2)⟩ : Fin n)) := by
  have hcard1 : ∀ k : Fin n, (μ.cells.filter fun c ↦ T.1 c.1 c.2 = k.val).card = 1 := fun k ↦ by
    have hk := congrArg (fun u : Fin n →₀ ℕ ↦ u k) hT
    rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply] at hk
    simpa using hk
  have hsurj : Function.Surjective (fun c : ↥μ.cells ↦ (⟨T.1 c.1.1 c.1.2,
      T.entry_lt ((YoungDiagram.mem_cells _).mp c.2)⟩ : Fin n)) := fun k ↦ by
    have hpos : 0 < (μ.cells.filter fun c ↦ T.1 c.1 c.2 = k.val).card := by
      rw [hcard1 k]; exact Nat.zero_lt_one
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter] at hc; exact ⟨⟨c, hc.1⟩, Fin.ext hc.2⟩
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr
    ⟨hsurj, by simp [Fintype.card_coe, hμ]⟩).1

private noncomputable def boundedSSYTWeightOnesToSYT {n : ℕ} {μ : YoungDiagram} (hμ : μ.card = n) :
    {T : TauCeti.BoundedSSYT n μ // T.weight = Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)} →
      TauCeti.StandardYoungTableau μ := fun ⟨T, hT⟩ ↦
  let f : ↥μ.cells → Fin n := fun c ↦
    ⟨T.1 c.1.1 c.1.2, T.entry_lt ((YoungDiagram.mem_cells _).mp c.2)⟩
  have hbij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨boundedSSYTWeightOnes_injective hμ T hT, by simp [Fintype.card_coe, hμ]⟩
  { toTableau := (Equiv.ofBijective f hbij).trans (finCongr hμ.symm)
    row_strict' := fun {i j₁ j₂} hj hcell ↦ by
      simp only [Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply,
        Fin.cast_lt_cast, Fin.mk_lt_mk, f]
      have hle := T.1.row_weak hj hcell
      have hne : (T.1 i j₁ : ℕ) ≠ T.1 i j₂ := fun heq ↦ by
        have hc := boundedSSYTWeightOnes_injective hμ T hT (Fin.ext heq :
          f ⟨(i, j₁), (YoungDiagram.mem_cells _).mpr (μ.up_left_mem le_rfl hj.le hcell)⟩ =
            f ⟨(i, j₂), (YoungDiagram.mem_cells _).mpr hcell⟩)
        have hcol := congrArg (fun c : ↥μ.cells ↦ c.1.2) hc; dsimp only at hcol; omega
      omega
    col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
      simp only [Equiv.trans_apply, Equiv.ofBijective_apply, finCongr_apply,
        Fin.cast_lt_cast, Fin.mk_lt_mk, f]
      exact T.1.col_strict hi hcell }

private lemma boundedSSYTWeightOnesToSYT_apply {n : ℕ} {μ : YoungDiagram} (hμ : μ.card = n)
    (T : {T : TauCeti.BoundedSSYT n μ // T.weight = Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)})
    (c : ↥μ.cells) :
    (boundedSSYTWeightOnesToSYT hμ T c).val = T.1.1 c.1.1 c.1.2 := by
  rcases T with ⟨T, hT⟩
  simp only [boundedSSYTWeightOnesToSYT]
  rfl

private noncomputable def sytToBoundedSSYTWeightOnes {n : ℕ} {μ : YoungDiagram} (hμ : μ.card = n) :
    TauCeti.StandardYoungTableau μ →
      {T : TauCeti.BoundedSSYT n μ // T.weight = Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)} :=
  fun S ↦
    let T : SemistandardYoungTableau μ :=
      { entry := fun i j ↦ if h : (i, j) ∈ μ then (S ⟨(i, j), h⟩).val else 0
        row_weak' := fun {i j₁ j₂} hj hcell ↦ by
          have h1 : (i, j₁) ∈ μ := μ.up_left_mem le_rfl hj.le hcell
          simp only [h1, hcell, ↓reduceDIte]; exact (S.row_strict hj hcell).le
        col_strict' := fun {i₁ i₂ j} hi hcell ↦ by
          have h1 : (i₁, j) ∈ μ := μ.up_left_mem hi.le le_rfl hcell
          simp only [h1, hcell, ↓reduceDIte]; exact S.col_strict hi hcell
        zeros' := fun {i j} hnot ↦ by simp [hnot] }
    ⟨⟨T, fun i j h ↦ by
        change (if h' : (i, j) ∈ μ then (S ⟨(i, j), h'⟩).val else 0) < n
        simp only [h, ↓reduceDIte, ← hμ]; exact (S ⟨(i, j), h⟩).isLt⟩,
      Finsupp.ext fun k ↦ by
        rw [TauCeti.BoundedSSYT.weight_apply, SemistandardYoungTableau.content_apply]
        have huniv : (μ.cells.filter fun c ↦ T c.1 c.2 = k.val) =
            {(S.toTableau.symm (Fin.cast hμ.symm k)).1} := by
          ext ⟨i, j⟩
          simp only [Finset.mem_filter, YoungDiagram.mem_cells, Finset.mem_singleton]
          refine ⟨fun ⟨hij, heq⟩ ↦ ?_, fun heq ↦ ?_⟩
          · change (if h : (i, j) ∈ μ then (S ⟨(i, j), h⟩).val else 0) = k.val at heq
            simp only [hij, ↓reduceDIte] at heq
            exact congrArg Subtype.val ((S.toTableau.symm_apply_apply ⟨(i, j), hij⟩).symm.trans
              (congrArg _ (Fin.ext heq : S ⟨(i, j), hij⟩ = Fin.cast hμ.symm k)))
          · let c0 := S.toTableau.symm (Fin.cast hμ.symm k)
            have hc : (c0.1.1, c0.1.2) ∈ μ := (YoungDiagram.mem_cells _).mp c0.2
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            refine ⟨hc, ?_⟩
            have hT : (if h : (c0.1.1, c0.1.2) ∈ μ then (S ⟨(c0.1.1, c0.1.2), h⟩).val else 0) =
                (S ⟨(c0.1.1, c0.1.2), hc⟩).val :=
              dite_eq_left hc
            exact hT.trans
              (congrArg Fin.val (S.toTableau.apply_symm_apply (Fin.cast hμ.symm k)))
        rw [huniv, Finset.card_singleton]; simp⟩

private lemma sytToBoundedSSYTWeightOnes_apply {n : ℕ} {μ : YoungDiagram} (hμ : μ.card = n)
    (S : TauCeti.StandardYoungTableau μ) (i j : ℕ) :
    (sytToBoundedSSYTWeightOnes hμ S).1.1 i j =
      if h : (i, j) ∈ μ then (S ⟨(i, j), h⟩).val else 0 := rfl

/-- Canonical bijection between weight-`(1,…,1)` bounded SSYTs of shape `μ` (`|μ| = n`) and
standard Young tableaux of shape `μ`. -/
noncomputable def boundedSSYTWeightOnesEquivSYT {n : ℕ} {μ : YoungDiagram} (hμ : μ.card = n) :
    {T : TauCeti.BoundedSSYT n μ // T.weight = Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)} ≃
      TauCeti.StandardYoungTableau μ where
  toFun := boundedSSYTWeightOnesToSYT hμ
  invFun := sytToBoundedSSYTWeightOnes hμ
  left_inv := fun T ↦ Subtype.ext (Subtype.ext (SemistandardYoungTableau.ext fun i j ↦ by
    rw [sytToBoundedSSYTWeightOnes_apply]
    by_cases h : (i, j) ∈ μ
    · simp only [h, ↓reduceDIte]
      exact boundedSSYTWeightOnesToSYT_apply hμ T ⟨(i, j), (YoungDiagram.mem_cells _).mpr h⟩
    · simp only [h, ↓reduceDIte]; exact (T.1.1.zeros h).symm))
  right_inv := fun S ↦ TauCeti.StandardYoungTableau.ext fun c ↦ Fin.ext (by
    have hc : (c.1.1, c.1.2) ∈ μ := (YoungDiagram.mem_cells _).mp c.2
    rw [boundedSSYTWeightOnesToSYT_apply, sytToBoundedSSYTWeightOnes_apply]
    simp only [hc, ↓reduceDIte])

/-- Coefficient of `x_1 ⋯ x_n` in `diagramSchurPoly n K μ` equals `standardCount μ` if `|μ| = n`
and `0` otherwise. -/
theorem coeff_diagramSchurPoly_ones (n : ℕ) (K : Type*) [CommSemiring K] (μ : YoungDiagram) :
    (TauCeti.diagramSchurPoly n K μ).coeff (Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) =
      if μ.card = n then (TauCeti.standardCount μ : K) else 0 := by
  classical
  rw [TauCeti.diagramSchurPoly_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_boole, ← Fintype.card_subtype]
  by_cases hμ : μ.card = n
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hμ hn,
      Fintype.card_congr (boundedSSYTWeightOnesEquivSYT hμ), ← TauCeti.standardCount_def]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hμ]
    have : IsEmpty {T : TauCeti.BoundedSSYT n μ //
        T.weight = Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)} :=
      ⟨fun ⟨T, hT⟩ ↦ hμ (by have hsum := T.sum_weight; rw [hT] at hsum; simpa using hsum.symm)⟩
    simp

-- A `{0,1}`-matrix row with sum `1` and entry `1` at `j₀` is `if j₀ = j then 1 else 0`.
private lemma permMatrix_entry_eq_ite {n : ℕ} (A : Fin n → Fin n → ℕ) (hA : ∀ i, ∑ j, A i j = 1)
    (i j₀ j : Fin n) (hj₀ : A i j₀ = 1) : A i j = if j₀ = j then 1 else 0 := by
  by_cases hj : j₀ = j
  · subst hj; simp [hj₀]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hj]
    have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (A i) (Finset.mem_univ j₀)
    rw [hA i, hj₀] at hsum
    have hz : ∑ x ∈ Finset.univ.erase j₀, A i x = 0 := by omega
    exact Finset.sum_eq_zero_iff.mp hz j (Finset.mem_erase.mpr ⟨Ne.symm hj, Finset.mem_univ j⟩)

/-- Canonical equivalence between `n × n` `{0,1}`-matrices with row/column sums `1` and
`Perm (Fin n)`. -/
noncomputable def permMatrixEquivPerm (n : ℕ) :
    {A : Fin n → Fin n → ℕ // (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)} ≃
      Equiv.Perm (Fin n) := by
  classical
  have huniq : ∀ (M : Fin n → Fin n → ℕ) (_ : ∀ i, ∑ j, M i j = 1) (i : Fin n),
      ∃! j : Fin n, M i j = 1 := fun M hM i ↦ by
    have hne : ∑ j : Fin n, M i j ≠ 0 := by rw [hM i]; exact one_ne_zero
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hsum := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (M i) (Finset.mem_univ j₀)
    rw [hM i] at hsum; have hj01 : M i j₀ = 1 := by omega
    refine ⟨j₀, hj01, fun j hj ↦ by_contra fun hne' ↦ ?_⟩
    have hite := permMatrix_entry_eq_ite M hM i j₀ j hj01
    rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp (Ne.symm hne')] at hite; omega
  exact
    { toFun := fun ⟨A, hr, hc⟩ ↦
        { toFun := fun i ↦ (huniq A hr i).choose
          invFun := fun j ↦ (huniq (fun j i ↦ A i j) hc j).choose
          left_inv := fun i ↦ ((huniq (fun j i ↦ A i j) hc _).choose_spec.2 i
            (huniq A hr i).choose_spec.1).symm
          right_inv := fun j ↦ ((huniq A hr _).choose_spec.2 j
            (huniq (fun j i ↦ A i j) hc j).choose_spec.1).symm }
      invFun := fun π ↦ ⟨fun i j ↦ if π i = j then 1 else 0, fun i ↦ by simp, fun j ↦ by
        have h : ∀ i : Fin n, (if π i = j then 1 else 0) = if i = π.symm j then 1 else 0 :=
          fun i ↦ by simp [Equiv.eq_symm_apply, eq_comm]
        simp_rw [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]⟩
      left_inv := fun ⟨A, hr, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦
        (permMatrix_entry_eq_ite A hr i _ j (huniq A hr i).choose_spec.1).symm)
      right_inv := fun π ↦ Equiv.ext fun i ↦
        ((huniq (fun i j ↦ if π i = j then 1 else 0) (fun i ↦ by simp) i).choose_spec.2
          (π i) (by simp)).symm }

/-- Equation `(125)` (`L125`): `∑_{λ ⊢ n} f_λ^2 = n!`, derived by extracting the squarefree
coefficient `x_1 ⋯ x_n y_1 ⋯ y_n` from the Cauchy identity (`cauchy_identity_alg`). -/
theorem eq_125_squarefree_cauchy (n : ℕ) :
    ∑ μ : n.Partition, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 = n ! := by
  classical
  let d₀ : Fin n ⊕ Fin n →₀ ℕ :=
    ∑ i : Fin n, (Finsupp.single (Sum.inl i) 1 + Finsupp.single (Sum.inr i) 1)
  have hd₀_inl : ∀ i : Fin n, d₀ (Sum.inl i) = 1 := fun i ↦ by
    simp [d₀, Finsupp.single_apply, Finset.sum_ite_eq']
  have hd₀_inr : ∀ j : Fin n, d₀ (Sum.inr j) = 1 := fun j ↦ by
    simp [d₀, Finsupp.single_apply, Finset.sum_ite_eq']
  have hcauchy := congrArg (MvPowerSeries.coeff d₀) (cauchy_identity_alg ℤ n n)
  rw [coeff_seriesFinsum, coeff_cauchyProduct] at hcauchy
  have hlhs_sub : (Function.support fun ν : YoungDiagram ↦
      MvPowerSeries.coeff d₀
        (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin n)
            (TauCeti.diagramSchurPoly n ℤ ν : MvPowerSeries (Fin n) ℤ) *
          MvPowerSeries.rename (Sum.inr : Fin n → Fin n ⊕ Fin n)
            (TauCeti.diagramSchurPoly n ℤ ν : MvPowerSeries (Fin n) ℤ))) ⊆
      ↑(diagramsOfCard n) := fun ν hν ↦ by
    rw [Function.mem_support, coeff_rename_inl_mul_rename_inr, MvPolynomial.coeff_coe,
      MvPolynomial.coeff_coe] at hν
    have hq₁ : (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ d₀ (Sum.inl i)) =
        Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) := Finsupp.ext hd₀_inl
    rw [hq₁, coeff_diagramSchurPoly_ones] at hν
    split_ifs at hν with hcard
    · exact Finset.mem_coe.mpr (mem_diagramsOfCard.mpr hcard)
    · simp at hν
  rw [finsum_eq_sum_of_support_subset _ hlhs_sub] at hcauchy
  have hlhs : (∑ ν ∈ diagramsOfCard n, MvPowerSeries.coeff d₀
      (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin n)
          (TauCeti.diagramSchurPoly n ℤ ν : MvPowerSeries (Fin n) ℤ) *
        MvPowerSeries.rename (Sum.inr : Fin n → Fin n ⊕ Fin n)
          (TauCeti.diagramSchurPoly n ℤ ν : MvPowerSeries (Fin n) ℤ))) =
      ((∑ μ : n.Partition, TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 : ℕ) : ℤ) := by
    have hterm : ∀ ν ∈ diagramsOfCard n, MvPowerSeries.coeff d₀
        (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin n)
            (TauCeti.diagramSchurPoly n ℤ ν : MvPowerSeries (Fin n) ℤ) *
          MvPowerSeries.rename (Sum.inr : Fin n → Fin n ⊕ Fin n)
            (TauCeti.diagramSchurPoly n ℤ ν : MvPowerSeries (Fin n) ℤ)) =
        ((TauCeti.standardCount ν ^ 2 : ℕ) : ℤ) := fun ν hν ↦ by
      rw [coeff_rename_inl_mul_rename_inr, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
        show (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ d₀ (Sum.inl i)) =
          Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) from Finsupp.ext hd₀_inl,
        show (Finsupp.equivFunOnFinite.symm fun j : Fin n ↦ d₀ (Sum.inr j)) =
          Finsupp.equivFunOnFinite.symm (fun _ ↦ 1) from Finsupp.ext hd₀_inr,
        coeff_diagramSchurPoly_ones,
        ite_eq_left_iff.mpr fun hn ↦ absurd (mem_diagramsOfCard.mp hν) hn]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, diagramsOfCard_def,
      Finset.sum_image (fun _ _ _ _ hab ↦ YoungDiagram.ofPartition_injective hab), Nat.cast_sum]
  have hrhs : Nat.card {A : Fin n → Fin n → ℕ //
      (∀ i : Fin n, ∑ j : Fin n, A i j = d₀ (Sum.inl i)) ∧
        (∀ j : Fin n, ∑ i : Fin n, A i j = d₀ (Sum.inr j))} = n ! := by
    have heqv : {A : Fin n → Fin n → ℕ // (∀ i, ∑ j, A i j = d₀ (Sum.inl i)) ∧
          (∀ j, ∑ i, A i j = d₀ (Sum.inr j))} ≃
        {A : Fin n → Fin n → ℕ // (∀ i, ∑ j, A i j = 1) ∧ (∀ j, ∑ i, A i j = 1)} :=
      Equiv.subtypeEquivRight fun _ ↦ by simp only [hd₀_inl, hd₀_inr]
    rw [Nat.card_congr (heqv.trans (permMatrixEquivPerm n)), Nat.card_eq_fintype_card,
      Fintype.card_perm, Fintype.card_fin]
  rw [hlhs, hrhs] at hcauchy; exact Int.ofNat.inj hcauchy

/-! ### 2. Pieri and Dual Pieri Rules (`L1299–1314`, Eqs `(1302)`, `(1305)`, `(1311)–(1312)`) -/

private lemma prod_X_pow_eq_monomial {n : ℕ} {K : Type*} [CommRing K] (γ : Fin n → ℕ) :
    (∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ γ i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm γ) 1 := by
  rw [← MvPolynomial.prod_X_pow_eq_monomial]; symm
  refine Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  rw [Finsupp.notMem_support_iff] at hi; simp [hi]

private lemma coeff_rename_inl_mul_X_inr_pow {n : ℕ} {K : Type*} [CommRing K]
    (p : MvPolynomial (Fin n) K) (m : ℕ) (d : Fin n ⊕ Fin 1 →₀ ℕ) :
    MvPowerSeries.coeff d
        (MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1) (p : MvPowerSeries (Fin n) K) *
          MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ m) =
      if m = d (Sum.inr 0) then
        p.coeff (Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)) else 0 := by
  classical
  have hX : (MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ m : MvPowerSeries (Fin n ⊕ Fin 1) K) =
      MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
        ((MvPolynomial.X (0 : Fin 1) ^ m : MvPolynomial (Fin 1) K) :
          MvPowerSeries (Fin 1) K) := by simp
  rw [hX, coeff_rename_inl_mul_rename_inr, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
    MvPolynomial.coeff_X_pow]
  have hq : (Finsupp.equivFunOnFinite.symm fun j : Fin 1 ↦ d (Sum.inr j)) =
      Finsupp.single (0 : Fin 1) (d (Sum.inr 0)) := Finsupp.ext fun j ↦ by
    rcases Fin.eq_zero j with rfl; simp
  rw [hq]
  by_cases hm : m = d (Sum.inr 0)
  · subst hm; simp
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd (by
      have := congrArg (fun u : Fin 1 →₀ ℕ ↦ u 0) hp; simpa using this) hm,
      ite_eq_right_iff.mpr fun hp ↦ absurd hp hm, mul_zero]

private lemma cauchyProduct_fin_one_eq (n : ℕ) (K : Type*) [CommRing K] :
    cauchyProduct K n 1 = seriesFinsum (fun k : ℕ ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (MvPolynomial.hsymm (Fin n) K k : MvPowerSeries (Fin n) K) *
        MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ k) := by
  classical
  ext d; rw [coeff_cauchyProduct, coeff_seriesFinsum]
  let e : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i ↦ d (Sum.inl i)
  let k : ℕ := d (Sum.inr 0)
  rw [finsum_eq_single _ k fun m hm ↦ by
    rw [coeff_rename_inl_mul_X_inr_pow, ite_eq_right_iff.mpr fun hp ↦ absurd hp hm]]
  rw [coeff_rename_inl_mul_X_inr_pow, ite_eq_left rfl]
  have hhsymm : (MvPolynomial.hsymm (Fin n) K k).coeff e =
      if ∑ i : Fin n, e i = k then (1 : K) else 0 := by
    rw [TauCeti.hsymm_eq_sum_piAntidiag, MvPolynomial.coeff_sum]
    simp_rw [prod_X_pow_eq_monomial, MvPolynomial.coeff_monomial]
    by_cases he : ∑ i : Fin n, e i = k
    · have hmem : (⇑e : Fin n → ℕ) ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k :=
        Finset.mem_piAntidiag.mpr ⟨he, fun _ _ ↦ Finset.mem_univ _⟩
      rw [Finset.sum_eq_single (⇑e) (fun γ _ hne ↦ ite_eq_right_iff.mpr fun heq ↦
        absurd (funext fun i ↦ by simpa using congrArg (fun u : Fin n →₀ ℕ ↦ u i) heq) hne)
        (fun hn ↦ absurd hmem hn)]; simp [he]
    · rw [Finset.sum_eq_zero fun γ hγ ↦ ite_eq_right_iff.mpr fun heq ↦ by
        have hsum' : ∑ i : Fin n, (Finsupp.equivFunOnFinite.symm γ) i = k := by
          simpa using (Finset.mem_piAntidiag.mp hγ).1
        rw [heq] at hsum'; exact absurd hsum' he, ite_eq_right_iff.mpr fun hp ↦ absurd hp he]
  have hcard : Nat.card {A : Fin n → Fin 1 → ℕ //
      (∀ i : Fin n, ∑ j : Fin 1, A i j = d (Sum.inl i)) ∧
        (∀ j : Fin 1, ∑ i : Fin n, A i j = d (Sum.inr j))} =
      if ∑ i : Fin n, e i = k then 1 else 0 := by
    by_cases he : ∑ i : Fin n, e i = k
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd he hn]
      have _ : Unique {A : Fin n → Fin 1 → ℕ //
          (∀ i : Fin n, ∑ j : Fin 1, A i j = d (Sum.inl i)) ∧
            (∀ j : Fin 1, ∑ i : Fin n, A i j = d (Sum.inr j))} :=
        { default := ⟨fun i _ ↦ e i, fun i ↦ by simp [e],
            fun j ↦ by rcases Fin.eq_zero j with rfl; simpa using he⟩
          uniq := fun ⟨A, h1, _⟩ ↦ Subtype.ext (funext fun i ↦ funext fun j ↦ by
            rcases Fin.eq_zero j with rfl; simpa [e] using h1 i) }
      exact Nat.card_unique
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp he]
      have _ : IsEmpty {A : Fin n → Fin 1 → ℕ //
          (∀ i : Fin n, ∑ j : Fin 1, A i j = d (Sum.inl i)) ∧
            (∀ j : Fin 1, ∑ i : Fin n, A i j = d (Sum.inr j))} := ⟨fun ⟨A, h1, h2⟩ ↦ he (by
        have hA : ∀ i : Fin n, A i 0 = e i := fun i ↦ by simpa [e] using h1 i
        have h0 := h2 0; simp_rw [hA] at h0; exact h0)⟩
      exact Nat.card_of_isEmpty
  rw [hhsymm, hcard]; split_ifs <;> simp

private lemma dualCauchyProduct_fin_one_eq (n : ℕ) (K : Type*) [CommRing K] :
    dualCauchyProduct K n 1 = ∑ k ∈ Finset.range (n + 1),
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (MvPolynomial.esymm (Fin n) K k : MvPowerSeries (Fin n) K) *
        MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ k := by
  classical
  rw [dualCauchyProduct_def]; simp_rw [Fin.prod_univ_one, Finset.prod_one_add]
  have hcoe_prod : ∀ (s : Finset (Fin n)) (f : Fin n → MvPolynomial (Fin n ⊕ Fin 1) K),
      ((∏ i ∈ s, f i : MvPolynomial (Fin n ⊕ Fin 1) K) : MvPowerSeries (Fin n ⊕ Fin 1) K) =
        ∏ i ∈ s, (f i : MvPowerSeries (Fin n ⊕ Fin 1) K) := fun s f ↦
    map_prod (MvPolynomial.coeToMvPowerSeries.ringHom) f s
  have hcoe_sum : ∀ (s : Finset (Finset (Fin n)))
      (f : Finset (Fin n) → MvPolynomial (Fin n) K),
      ((∑ i ∈ s, f i : MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) =
        ∑ i ∈ s, (f i : MvPowerSeries (Fin n) K) := fun s f ↦
    map_sum (MvPolynomial.coeToMvPowerSeries.ringHom) f s
  have hterm : ∀ S : Finset (Fin n),
      (∏ i ∈ S, (MvPowerSeries.X (Sum.inl i) * MvPowerSeries.X (Sum.inr (0 : Fin 1)) :
          MvPowerSeries (Fin n ⊕ Fin 1) K)) =
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            ((∏ i ∈ S, (MvPolynomial.X i : MvPolynomial (Fin n) K) :
              MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) *
          MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ S.card := fun S ↦ by
    rw [Finset.prod_mul_distrib, Finset.prod_const, MvPowerSeries.rename_coe, map_prod,
      hcoe_prod]; simp
  simp_rw [hterm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
    (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [MvPolynomial.esymm, hcoe_sum, map_sum, Finset.sum_mul, Finset.powersetCard_eq_filter]
  exact Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2]

private lemma skewSchurPoly_one_eq_ite (K : Type*) [CommRing K] (lam ν : YoungDiagram) :
    TauCeti.skewSchurPoly 1 K lam ν =
      if ν.InterlacedBy lam then MvPolynomial.X (0 : Fin 1) ^ (ν.card - lam.card) else 0 := by
  classical
  by_cases h : ν.InterlacedBy lam
  · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h hn, TauCeti.skewSchurPoly_eq_sum]
    let c0 : YoungDiagram.HorizontalStripChain 1 lam ν :=
      ⟨Fin.cases lam (fun _ ↦ ν), rfl, rfl, fun i ↦ by rcases Fin.eq_zero i with rfl; exact h⟩
    let T0 := YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν c0
    have huniq : ∀ T : TauCeti.BoundedSkewSSYT 1 lam ν, T = T0 := fun T ↦ by
      apply (YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν).symm.injective
      rw [Equiv.symm_apply_apply]
      exact Subtype.ext (funext fun x ↦ by
        rcases x with ⟨_ | _ | m, hm⟩
        · exact ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν).symm T).2.1
        · exact ((YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν).symm T).2.2.1
        · omega)
    rw [Finset.sum_eq_single T0 (fun T _ hne ↦ absurd (huniq T) hne)
      (fun hn ↦ absurd (Finset.mem_univ _) hn)]
    have hw : T0.weight = Finsupp.single (0 : Fin 1) (ν.card - lam.card) := by
      have hs := T0.sum_weight; rw [Fin.sum_univ_one] at hs
      exact Finsupp.ext fun i ↦ by rcases Fin.eq_zero i with rfl; simpa using hs
    rw [hw, MvPolynomial.X_pow_eq_monomial]
  · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp h, TauCeti.skewSchurPoly_eq_sum]
    have hemp : IsEmpty (TauCeti.BoundedSkewSSYT 1 lam ν) := ⟨fun T ↦ by
      let c := (YoungDiagram.horizontalChainEquivBoundedSkewSSYT 1 lam ν).symm T
      have h0 := c.2.2.2 0
      rw [Fin.succ_zero_eq_one, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.castSucc_zero,
        c.2.1, c.2.2.1] at h0; exact h h0⟩
    simp

private lemma skewSchurPoly_one_transpose_eq_ite (K : Type*) [CommRing K] (lam ν : YoungDiagram) :
    TauCeti.skewSchurPoly 1 K lam.transpose ν.transpose =
      if ν.IsVerticalStrip lam then MvPolynomial.X (0 : Fin 1) ^ (ν.card - lam.card) else 0 := by
  rw [skewSchurPoly_one_eq_ite]
  simp only [← YoungDiagram.isVerticalStrip_iff_interlacedBy_transpose, YoungDiagram.card_transpose]

private lemma seriesFinsum_pieri_bot_eq {n : ℕ} {K : Type*} [CommRing K] (lam : YoungDiagram)
    (Q : YoungDiagram → MvPowerSeries (Fin 1) K) (hQ : Q ⊥ = 1)
    (hQ0 : ∀ μ, μ ≠ ⊥ → Q μ = 0) :
    seriesFinsum (fun μ : YoungDiagram ↦
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (TauCeti.skewSchurPoly n K μ lam : MvPowerSeries (Fin n) K) *
        MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1) (Q μ)) =
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
        (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) := by
  ext d
  rw [coeff_seriesFinsum, finsum_eq_single _ (⊥ : YoungDiagram) fun μ hne ↦ by
    rw [hQ0 μ hne, map_zero, mul_zero, map_zero]]
  simp [TauCeti.skewSchurPoly_bot, hQ]

/-- Generating-function Pieri identity (`(1302)`, `L1302`). -/
theorem eq_1302_pieri_genFun (n : ℕ) (K : Type*) [CommRing K] (lam : YoungDiagram) :
    seriesFinsum (fun k : ℕ ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            ((MvPolynomial.hsymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam :
                MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) *
          MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ k) =
      cauchyProduct K n 1 *
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) ∧
    cauchyProduct K n 1 *
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) =
      seriesFinsum (fun ν : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
            (TauCeti.skewSchurPoly 1 K lam ν : MvPowerSeries (Fin 1) K)) ∧
    seriesFinsum (fun ν : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
            (TauCeti.skewSchurPoly 1 K lam ν : MvPowerSeries (Fin 1) K)) =
      seriesFinsum (fun ν : YoungDiagram ↦
        if ν.InterlacedBy lam then
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
              (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
            MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ (ν.card - lam.card)
        else 0) := by
  have h1 : cauchyProduct K n 1 *
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
        (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) =
      seriesFinsum (fun k : ℕ ↦ MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          ((MvPolynomial.hsymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam :
              MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) *
        MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ k) := by
    have hloc : IsCoeffLocallyFinite (fun k : ℕ ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (MvPolynomial.hsymm (Fin n) K k : MvPowerSeries (Fin n) K) *
          MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ k) := isCoeffLocallyFinite_iff.mpr fun d ↦
      (Set.finite_singleton (d (Sum.inr 0))).subset fun k hk ↦ by
        rw [Set.mem_ofPred_eq, coeff_rename_inl_mul_X_inr_pow] at hk
        rw [Set.mem_singleton_iff]
        by_contra hne; simp only [hne, ↓reduceIte] at hk; exact hk rfl
    rw [cauchyProduct_fin_one_eq, mul_comm, mul_seriesFinsum hloc]
    exact congrArg seriesFinsum (funext fun k ↦ by rw [MvPolynomial.coe_mul, map_mul]; ring)
  have h2 : cauchyProduct K n 1 *
      MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
        (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) =
      seriesFinsum (fun ν : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
            (TauCeti.skewSchurPoly 1 K lam ν : MvPowerSeries (Fin 1) K)) := by
    have hsk := (skew_cauchy_alg K n 1 lam ⊥).symm
    rw [seriesFinsum_pieri_bot_eq lam _ (by simp [TauCeti.skewSchurPoly_self]) fun μ hne ↦ by
      have hnot : ¬ μ ≤ ⊥ := fun h ↦ hne (le_bot_iff.mp h)
      rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hnot, MvPolynomial.coe_zero]] at hsk
    simpa only [TauCeti.skewSchurPoly_bot] using hsk
  have h3 : seriesFinsum (fun ν : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
            (TauCeti.skewSchurPoly 1 K lam ν : MvPowerSeries (Fin 1) K)) =
      seriesFinsum (fun ν : YoungDiagram ↦ if ν.InterlacedBy lam then
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
              (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
            MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ (ν.card - lam.card)
        else 0) :=
    congrArg seriesFinsum (funext fun ν ↦ by rw [skewSchurPoly_one_eq_ite]; split_ifs <;> simp)
  exact ⟨h1.symm, h2, h3⟩

/-- Generating-function dual Pieri identity (`(1305)`, `L1305`). -/
theorem eq_1305_dual_pieri_genFun (n : ℕ) (K : Type*) [CommRing K] (lam : YoungDiagram) :
    (∑ k ∈ Finset.range (n + 1),
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            ((MvPolynomial.esymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam :
                MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) *
          MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ k) =
      dualCauchyProduct K n 1 *
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) ∧
    dualCauchyProduct K n 1 *
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) =
      seriesFinsum (fun ν : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
            (TauCeti.skewSchurPoly 1 K lam.transpose ν.transpose : MvPowerSeries (Fin 1) K)) ∧
    seriesFinsum (fun ν : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
            (TauCeti.skewSchurPoly 1 K lam.transpose ν.transpose : MvPowerSeries (Fin 1) K)) =
      seriesFinsum (fun ν : YoungDiagram ↦
        if ν.IsVerticalStrip lam then
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
              (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
            MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ (ν.card - lam.card)
        else 0) := by
  have h1 : (∑ k ∈ Finset.range (n + 1), MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
          ((MvPolynomial.esymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam :
              MvPolynomial (Fin n) K) : MvPowerSeries (Fin n) K) *
        MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ k) =
      dualCauchyProduct K n 1 * MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
        (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) := by
    rw [dualCauchyProduct_fin_one_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [MvPolynomial.coe_mul, map_mul]; ring
  have h2 : dualCauchyProduct K n 1 * MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
        (TauCeti.diagramSchurPoly n K lam : MvPowerSeries (Fin n) K) =
      seriesFinsum (fun ν : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
            (TauCeti.skewSchurPoly 1 K lam.transpose ν.transpose : MvPowerSeries (Fin 1) K)) := by
    have hsk := (skew_dual_cauchy_alg K n 1 lam ⊥).symm
    have hbotT : (⊥ : YoungDiagram).transpose = ⊥ := by ext c; simp [YoungDiagram.mem_transpose]
    rw [seriesFinsum_pieri_bot_eq lam _ (by simp [hbotT, TauCeti.skewSchurPoly_self]) fun μ hne ↦ by
      have hnot : ¬ μ.transpose ≤ (⊥ : YoungDiagram).transpose := fun h ↦ hne (by
        rw [hbotT, le_bot_iff] at h
        simpa [hbotT] using congrArg YoungDiagram.transpose h)
      rw [TauCeti.skewSchurPoly_eq_zero_of_not_le hnot, MvPolynomial.coe_zero]] at hsk
    simpa only [TauCeti.skewSchurPoly_bot] using hsk
  have h3 : seriesFinsum (fun ν : YoungDiagram ↦
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.rename (Sum.inr : Fin 1 → Fin n ⊕ Fin 1)
            (TauCeti.skewSchurPoly 1 K lam.transpose ν.transpose : MvPowerSeries (Fin 1) K)) =
      seriesFinsum (fun ν : YoungDiagram ↦ if ν.IsVerticalStrip lam then
          MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
              (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
            MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ (ν.card - lam.card)
        else 0) :=
    congrArg seriesFinsum (funext fun ν ↦ by
      rw [skewSchurPoly_one_transpose_eq_ite]; split_ifs <;> simp)
  exact ⟨h1, h2, h3⟩

/-- Pieri rule (`(1311)`): proved by extracting `[y_1^k]` from `eq_1302_pieri_genFun`. -/
theorem pieri_rule_via_cauchy (n : ℕ) (K : Type*) [CommRing K] (lam : YoungDiagram) (k : ℕ) :
    MvPolynomial.hsymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam =
      ∑ ν ∈ upSet lam lam k, TauCeti.diagramSchurPoly n K ν := by
  classical
  ext e
  have hgen := (eq_1302_pieri_genFun n K lam).1.trans
    ((eq_1302_pieri_genFun n K lam).2.1.trans (eq_1302_pieri_genFun n K lam).2.2)
  let d : Fin n ⊕ Fin 1 →₀ ℕ := Finsupp.mapDomain Sum.inl e + Finsupp.single (Sum.inr 0) k
  have hd_inl : (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ d (Sum.inl i)) = e :=
    Finsupp.ext fun i ↦ by simp [d, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  have hd_inr : d (Sum.inr (0 : Fin 1)) = k := by
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨i, hi⟩ ↦ Sum.inl_ne_inr hi),
      Finsupp.single_eq_same, zero_add]
  have hc := congrArg (MvPowerSeries.coeff d) hgen
  rw [coeff_seriesFinsum, coeff_seriesFinsum] at hc
  simp_rw [coeff_rename_inl_mul_X_inr_pow, hd_inl, hd_inr] at hc
  rw [finsum_eq_single _ k (fun m hm ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp hm),
    ite_eq_left rfl] at hc
  have hsub : (Function.support fun ν : YoungDiagram ↦
      MvPowerSeries.coeff d (if ν.InterlacedBy lam then
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ (ν.card - lam.card)
      else 0)) ⊆ ↑(upSet lam lam k) := fun ν hν ↦ by
    rw [Function.mem_support] at hν
    by_cases hinter : ν.InterlacedBy lam
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hinter hn, coeff_rename_inl_mul_X_inr_pow, hd_inr]
        at hν
      split_ifs at hν with hc'
      · have hle : lam.card ≤ ν.card :=
          Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hinter.le)
        rw [Finset.mem_coe, mem_upSet, sup_idem]; exact ⟨hinter, hinter, by omega⟩
      · exact absurd rfl hν
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hinter, map_zero] at hν; exact absurd rfl hν
  rw [finsum_eq_sum_of_support_subset _ hsub] at hc; rw [hc, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hmem := mem_upSet.mp hν; rw [sup_idem] at hmem
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem.1 hn, coeff_rename_inl_mul_X_inr_pow, hd_inl, hd_inr]
  have hc' : ν.card - lam.card = k := by omega
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc' hn]

/-- Dual Pieri rule (`(1312)`): proved by extracting `[y_1^k]` from `eq_1305_dual_pieri_genFun`. -/
theorem dual_pieri_rule_via_dual_cauchy (n : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) (k : ℕ) :
    MvPolynomial.esymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam =
      ∑ ν ∈ (diagramsOfCard (lam.card + k)).filter (fun ν ↦ ν.IsVerticalStrip lam),
        TauCeti.diagramSchurPoly n K ν := by
  classical
  ext e
  have hgen := (eq_1305_dual_pieri_genFun n K lam).1.trans
    ((eq_1305_dual_pieri_genFun n K lam).2.1.trans (eq_1305_dual_pieri_genFun n K lam).2.2)
  let d : Fin n ⊕ Fin 1 →₀ ℕ := Finsupp.mapDomain Sum.inl e + Finsupp.single (Sum.inr 0) k
  have hd_inl : (Finsupp.equivFunOnFinite.symm fun i : Fin n ↦ d (Sum.inl i)) = e :=
    Finsupp.ext fun i ↦ by simp [d, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  have hd_inr : d (Sum.inr (0 : Fin 1)) = k := by
    rw [Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨i, hi⟩ ↦ Sum.inl_ne_inr hi),
      Finsupp.single_eq_same, zero_add]
  have hc := congrArg (MvPowerSeries.coeff d) hgen
  rw [map_sum, coeff_seriesFinsum] at hc
  simp_rw [coeff_rename_inl_mul_X_inr_pow, hd_inl, hd_inr] at hc
  have hlhs : (∑ m ∈ Finset.range (n + 1), if m = k then
      (MvPolynomial.esymm (Fin n) K m * TauCeti.diagramSchurPoly n K lam).coeff e else 0) =
      (MvPolynomial.esymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam).coeff e := by
    by_cases hk : k ≤ n
    · rw [Finset.sum_eq_single k (fun m _ hm ↦ ite_eq_right_iff.mpr fun hp ↦ absurd hp hm)
        (fun hn ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hn), ite_eq_left rfl]
    · have hkgt : n < k := by omega
      rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right_iff.mpr fun hp ↦ by
        have := Finset.mem_range.mp hm; omega]
      have hes : MvPolynomial.esymm (Fin n) K k = 0 := by
        rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simpa using hkgt),
          Finset.sum_empty]
      simp [hes]
  have hsub : (Function.support fun ν : YoungDiagram ↦
      MvPowerSeries.coeff d (if ν.IsVerticalStrip lam then
        MvPowerSeries.rename (Sum.inl : Fin n → Fin n ⊕ Fin 1)
            (TauCeti.diagramSchurPoly n K ν : MvPowerSeries (Fin n) K) *
          MvPowerSeries.X (Sum.inr (0 : Fin 1)) ^ (ν.card - lam.card)
      else 0)) ⊆ ↑((diagramsOfCard (lam.card + k)).filter (fun ν ↦ ν.IsVerticalStrip lam)) :=
    fun ν hν ↦ by
      rw [Function.mem_support] at hν
      by_cases hvert : ν.IsVerticalStrip lam
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hvert hn, coeff_rename_inl_mul_X_inr_pow, hd_inr]
          at hν
        split_ifs at hν with hc'
        · have hle : lam.card ≤ ν.card :=
            Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr hvert.le)
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨mem_diagramsOfCard.mpr (by omega), hvert⟩)
        · exact absurd rfl hν
      · rw [ite_eq_right_iff.mpr fun hp ↦ absurd hp hvert, map_zero] at hν; exact absurd rfl hν
  rw [hlhs, finsum_eq_sum_of_support_subset _ hsub] at hc; rw [hc, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hmem := Finset.mem_filter.mp hν; have hcard := mem_diagramsOfCard.mp hmem.1
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hmem.2 hn, coeff_rename_inl_mul_X_inr_pow, hd_inl, hd_inr]
  have hc' : ν.card - lam.card = k := by omega
  rw [ite_eq_left_iff.mpr fun hn ↦ absurd hc' hn]

/-- Pieri rule (`(1311)`), direct bijective proof via `pieriBijection F n lam k` (`L1314`). -/
theorem pieri_rule_bijective (F : LocalGrowthRules) (n : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) (k : ℕ) :
    MvPolynomial.hsymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam =
      ∑ ν ∈ upSet lam lam k, TauCeti.diagramSchurPoly n K ν := by
  classical
  let instFa : Fintype {a : Fin n → ℕ // ∑ i : Fin n, a i = k} :=
    Fintype.ofEquiv ↥(Finset.piAntidiag (Finset.univ : Finset (Fin n)) k)
      (Equiv.subtypeEquivRight fun a ↦ by simp [Finset.mem_piAntidiag])
  let instFν : Fintype {ν : YoungDiagram // ν.InterlacedBy lam ∧ ν.card = lam.card + k} :=
    Fintype.ofEquiv ↥(upSet lam lam k)
      (Equiv.subtypeEquivRight fun ν ↦ by simp only [mem_upSet, sup_idem]; tauto)
  rw [TauCeti.hsymm_eq_sum_piAntidiag, TauCeti.diagramSchurPoly_eq_sum]
  have hhs : (∑ γ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k,
        ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) K) ^ γ i) =
      ∑ a : {a : Fin n → ℕ // ∑ i : Fin n, a i = k},
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a.1) (1 : K) := by
    simp_rw [prod_X_pow_eq_monomial]
    exact Finset.sum_subtype (Finset.piAntidiag (Finset.univ : Finset (Fin n)) k)
      (fun a ↦ by simp [Finset.mem_piAntidiag])
      (fun a ↦ MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm a) (1 : K))
  rw [hhs, Finset.sum_mul]; simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← Fintype.sum_prod_type',
    show (∑ x : {a : Fin n → ℕ // ∑ i, a i = k} × TauCeti.BoundedSSYT n lam,
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm x.1.1 + x.2.weight) (1 : K)) =
      ∑ x : TauCeti.BoundedSSYT n lam × {a : Fin n → ℕ // ∑ i, a i = k},
        MvPolynomial.monomial (x.1.weight + Finsupp.equivFunOnFinite.symm x.2.1) (1 : K) from
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨a, b⟩ ↦ by
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; rw [add_comm]]
  rw [Fintype.sum_equiv (pieriBijection F n lam k) _
    (fun y : Σ ν : {ν // ν.InterlacedBy lam ∧ ν.card = lam.card + k},
        TauCeti.BoundedSSYT n ν.1 ↦ MvPolynomial.monomial y.2.weight (1 : K))
    fun ⟨T, a⟩ ↦ congrArg (fun e ↦ MvPolynomial.monomial e (1 : K)) (Finsupp.ext fun i ↦ by
      rw [Finsupp.add_apply, weight_pieriBijection]; simp)]
  rw [Fintype.sum_sigma]
  let eqv : {ν : YoungDiagram // ν.InterlacedBy lam ∧ ν.card = lam.card + k} ≃
      ↥(upSet lam lam k) :=
    Equiv.subtypeEquivRight fun ν ↦ by simp only [mem_upSet, sup_idem]; tauto
  rw [← Finset.sum_coe_sort (upSet lam lam k) (fun ν ↦ TauCeti.diagramSchurPoly n K ν)]
  exact Fintype.sum_equiv eqv _ _ fun ν ↦ by
    rw [TauCeti.diagramSchurPoly_eq_sum]; rfl

/-- Dual Pieri rule (`(1312)`), direct bijective proof via `dualPieriBijection Fstar n lam k`
(`L1314`). -/
theorem dual_pieri_rule_bijective (Fstar : LocalDualGrowthRules) (n : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) (k : ℕ) :
    MvPolynomial.esymm (Fin n) K k * TauCeti.diagramSchurPoly n K lam =
      ∑ ν ∈ (diagramsOfCard (lam.card + k)).filter (fun ν ↦ ν.IsVerticalStrip lam),
        TauCeti.diagramSchurPoly n K ν := by
  classical
  let instFν : Fintype {ν : YoungDiagram // ν.IsVerticalStrip lam ∧ ν.card = lam.card + k} :=
    Fintype.ofEquiv ↥((diagramsOfCard (lam.card + k)).filter (fun ν ↦ ν.IsVerticalStrip lam))
      (Equiv.subtypeEquivRight fun ν ↦ by simp only [Finset.mem_filter, mem_diagramsOfCard]; tauto)
  rw [MvPolynomial.esymm_eq_sum_monomial, TauCeti.diagramSchurPoly_eq_sum]
  have hes : (∑ t ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        MvPolynomial.monomial (∑ i ∈ t, Finsupp.single i 1) (1 : K)) =
      ∑ S : {S : Finset (Fin n) // S.card = k},
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ S.1 then 1 else 0) (1 : K) := by
    refine (Finset.sum_congr rfl fun t _ ↦ ?_).trans
      (Finset.sum_subtype (Finset.powersetCard k (Finset.univ : Finset (Fin n)))
        (fun S ↦ by simp [Finset.mem_powersetCard])
        (fun S ↦ MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ S then 1 else 0) (1 : K)))
    refine congrArg (fun e ↦ MvPolynomial.monomial e (1 : K)) (Finsupp.ext fun i ↦ ?_)
    rw [Finset.sum_apply']
    simp [Finsupp.single_apply, eq_comm]
  rw [hes, Finset.sum_mul]; simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [← Fintype.sum_prod_type',
    show (∑ x : {S : Finset (Fin n) // S.card = k} × TauCeti.BoundedSSYT n lam,
        MvPolynomial.monomial
          ((Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ x.1.1 then 1 else 0) +
            x.2.weight) (1 : K)) =
      ∑ x : TauCeti.BoundedSSYT n lam × {S : Finset (Fin n) // S.card = k},
        MvPolynomial.monomial
          (x.1.weight + Finsupp.equivFunOnFinite.symm fun i ↦ if i ∈ x.2.1 then 1 else 0)
          (1 : K) from
      Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun ⟨a, b⟩ ↦ by
        simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
        rw [add_comm]
        exact congrArg (fun d : DecidablePred (· ∈ a.1) ↦ MvPolynomial.monomial
          (b.weight + Finsupp.equivFunOnFinite.symm fun i ↦ @ite ℕ (i ∈ a.1) (d i) 1 0) (1 : K))
          (Subsingleton.elim _ _)]
  rw [Fintype.sum_equiv (dualPieriBijection Fstar n lam k) _
    (fun y : Σ ν : {ν // ν.IsVerticalStrip lam ∧ ν.card = lam.card + k},
        TauCeti.BoundedSSYT n ν.1 ↦ MvPolynomial.monomial y.2.weight (1 : K))
    fun ⟨T, S⟩ ↦ congrArg (fun e ↦ MvPolynomial.monomial e (1 : K)) (Finsupp.ext fun i ↦ by
      rw [Finsupp.add_apply, weight_dualPieriBijection]; simp)]
  rw [Fintype.sum_sigma]
  let eqv : {ν : YoungDiagram // ν.IsVerticalStrip lam ∧ ν.card = lam.card + k} ≃
      ↥((diagramsOfCard (lam.card + k)).filter (fun ν ↦ ν.IsVerticalStrip lam)) :=
    Equiv.subtypeEquivRight fun ν ↦ by simp only [Finset.mem_filter, mem_diagramsOfCard]; tauto
  rw [← Finset.sum_coe_sort
    ((diagramsOfCard (lam.card + k)).filter (fun ν ↦ ν.IsVerticalStrip lam))
    (fun ν ↦ TauCeti.diagramSchurPoly n K ν)]
  exact Fintype.sum_equiv eqv _ _ fun ν ↦ by
    rw [TauCeti.diagramSchurPoly_eq_sum]; rfl

private lemma sum_diagramsOfCard_filter_eq_sum_partition (n N : ℕ) (K : Type*) [CommRing K]
    (P : YoungDiagram → Prop) [DecidablePred P] :
    (∑ ν ∈ (diagramsOfCard N).filter P, TauCeti.diagramSchurPoly n K ν) =
      ∑ μ : N.Partition with P (YoungDiagram.ofPartition μ),
        TauCeti.diagramSchurPoly n K (YoungDiagram.ofPartition μ) := by
  classical
  let eqv : ↥((diagramsOfCard N).filter P) ≃
      ↥(Finset.univ.filter fun μ : N.Partition ↦ P (YoungDiagram.ofPartition μ)) :=
    { toFun := fun ⟨ν, hν⟩ ↦ ⟨ν.toPartition (mem_diagramsOfCard.mp (Finset.mem_filter.mp hν).1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [YoungDiagram.ofPartition_toPartition]; exact (Finset.mem_filter.mp hν).2⟩⟩
      invFun := fun ⟨μ, hμ⟩ ↦ ⟨YoungDiagram.ofPartition μ,
        Finset.mem_filter.mpr ⟨mem_diagramsOfCard.mpr (YoungDiagram.card_ofPartition μ),
          (Finset.mem_filter.mp hμ).2⟩⟩
      left_inv := fun ⟨ν, _⟩ ↦ Subtype.ext (YoungDiagram.ofPartition_toPartition _)
      right_inv := fun ⟨μ, _⟩ ↦ Subtype.ext YoungDiagram.toPartition_ofPartition }
  rw [← Finset.sum_coe_sort ((diagramsOfCard N).filter P),
    ← Finset.sum_coe_sort (Finset.univ.filter fun μ : N.Partition ↦ P (YoungDiagram.ofPartition μ))]
  exact Fintype.sum_equiv eqv _ _ fun ⟨ν, _⟩ ↦ by
    simp only [eqv, Equiv.coe_fn_mk, YoungDiagram.ofPartition_toPartition]

/-- Identification of the Pieri right-hand side `upSet lam lam k` with `TauCeti`'s
partition-indexed sum in `TauCeti.hsymm_mul_diagramSchurPoly`. -/
theorem sum_upSet_eq_sum_partition_interlacedBy (n : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) (k : ℕ) :
    (∑ ν ∈ upSet lam lam k, TauCeti.diagramSchurPoly n K ν) =
      ∑ μ : (lam.card + k).Partition with (YoungDiagram.ofPartition μ).InterlacedBy lam,
        TauCeti.diagramSchurPoly n K (YoungDiagram.ofPartition μ) := by
  classical
  have hup : upSet lam lam k =
    (diagramsOfCard (lam.card + k)).filter (fun ν ↦ ν.InterlacedBy lam) :=
    by ext ν; simp only [mem_upSet, sup_idem, Finset.mem_filter, mem_diagramsOfCard]; tauto
  rw [hup]
  exact sum_diagramsOfCard_filter_eq_sum_partition n (lam.card + k) K (·.InterlacedBy lam)

/-- Identification of the dual Pieri right-hand side with `TauCeti`'s partition-indexed sum in
`TauCeti.esymm_mul_diagramSchurPoly`. -/
theorem sum_verticalStrip_eq_sum_partition_verticalStrip (n : ℕ) (K : Type*) [CommRing K]
    (lam : YoungDiagram) (k : ℕ) :
    (∑ ν ∈ (diagramsOfCard (lam.card + k)).filter (fun ν ↦ ν.IsVerticalStrip lam),
        TauCeti.diagramSchurPoly n K ν) =
      ∑ μ : (lam.card + k).Partition with (YoungDiagram.ofPartition μ).IsVerticalStrip lam,
        TauCeti.diagramSchurPoly n K (YoungDiagram.ofPartition μ) := by
  classical
  exact sum_diagramsOfCard_filter_eq_sum_partition n (lam.card + k) K (·.IsVerticalStrip lam)

end Papers.arxiv_2404_04014
