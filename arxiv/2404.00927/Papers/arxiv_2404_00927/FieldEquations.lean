module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma, Dhiren Kumar Basnet,
   "Construction of Permutation Polynomials over Finite Fields with the help of SCR
   polynomials", arXiv:2404.00927, https://arxiv.org/abs/2404.00927. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00927.SCRBasics

/-!
# Fractional Linear Bijections and Depressed Cubics in Characteristic `2`

This module formalizes the two remaining Section 2 field-equation tools of `arXiv:2404.00927v1`:
1. The Möbius correspondence (`\label{2.5}`) between `mu F E \ {β}` and `F` given by
   `x ↦ (δ * x - β * frobq F E δ) / (x - β)` for `β ∈ mu F E` and `δ ∉ Set.range (algebraMap F E)`.
2. The Leonard-Williams / Martínez-Gupta-Quoos criterion (`\label{2.7}`) characterizing when a
   depressed cubic `x ^ 3 + a * x + b` (`a * b ≠ 0`) over `F` (`#F = 2 ^ m`) has no root in `F`.

## Main declarations

- `Papers.«arxiv-2404.00927».mobiusMuToBase`: the fractional linear map
  `x ↦ (δ * x - β * frobq F E δ) / (x - β)`.
- `Papers.«arxiv-2404.00927».mobiusBaseToMu`: the inverse map
  `y ↦ β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)`.
- `Papers.«arxiv-2404.00927».bijOn_mobiusMuToBase`: `mobiusMuToBase` is a bijection from
  `{x ∈ mu F E | x ≠ β}` onto `Set.range (algebraMap F E)`.
- `Papers.«arxiv-2404.00927».mobius_mapsTo_range_iff`: characterization of degree-one rational
  maps sending `mu F E` into `F ∪ {∞}` (`\label{2.5}`).
- `Papers.«arxiv-2404.00927».no_root_depressed_cubic_even_iff`: rootlessness criterion for
  `x ^ 3 + a * x + b` over `F` of characteristic `2` (`\label{2.7}`).

## Source correspondence

- `main.tex` (`arXiv:2404.00927v1`), Section 2:
  `\label{2.5}` and `\label{2.7}`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00927

open Polynomial Finset

section MobiusCorrespondence

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- The Möbius fractional linear map `x ↦ (δ * x - β * frobq F E δ) / (x - β)`. -/
noncomputable def mobiusMuToBase (β δ x : E) : E :=
  (δ * x - β * frobq F E δ) / (x - β)

@[simp]
theorem mobiusMuToBase_apply (β δ x : E) :
    mobiusMuToBase F E β δ x = (δ * x - β * frobq F E δ) / (x - β) := rfl

/-- The inverse Möbius map `y ↦ β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)`
sending `F` to `mu F E \ {β}`. -/
noncomputable def mobiusBaseToMu (β δ : E) (y : F) : E :=
  β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)

@[simp]
theorem mobiusBaseToMu_apply (β δ : E) (y : F) :
    mobiusBaseToMu F E β δ y =
      β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y) := rfl

/-- For `β ∈ mu F E` and `δ ∉ Set.range (algebraMap F E)`, `mobiusMuToBase F E β δ` maps every
`x ∈ mu F E` with `x ≠ β` into `Set.range (algebraMap F E)`. -/
theorem mobiusMuToBase_mem_range [Finite E] (hdeg : Module.finrank F E = 2)
    {β δ x : E} (hβ : β ∈ mu F E) (hx : x ∈ mu F E) (hxβ : x ≠ β) :
    mobiusMuToBase F E β δ x ∈ Set.range (algebraMap F E) := by
  rw [← frobq_eq_self_iff F E]
  have hβ0 : β ≠ 0 := ne_zero_of_mem_mu F E hβ
  have hx0 : x ≠ 0 := ne_zero_of_mem_mu F E hx
  have hsub_ne : x - β ≠ 0 := sub_ne_zero.mpr hxβ
  have hinv_sub : x⁻¹ - β⁻¹ ≠ 0 := by
    intro h0
    exact hxβ (inv_injective (sub_eq_zero.mp h0))
  dsimp only [mobiusMuToBase]
  have hnum : frobq F E (δ * x - β * frobq F E δ) = frobq F E δ * x⁻¹ - β⁻¹ * δ := by
    rw [map_sub, map_mul, map_mul, frobq_frobq F E hdeg δ,
      ← inv_eq_frobq_of_mem_mu F E hx, ← inv_eq_frobq_of_mem_mu F E hβ]
  have hden : frobq F E (x - β) = x⁻¹ - β⁻¹ := by
    rw [map_sub, ← inv_eq_frobq_of_mem_mu F E hx, ← inv_eq_frobq_of_mem_mu F E hβ]
  rw [map_div₀, hnum, hden]
  field_simp [hβ0, hx0, hsub_ne, hinv_sub]
  ring

/-- For `β ∈ mu F E`, `δ ∉ Set.range (algebraMap F E)`, and `y : F`, `mobiusBaseToMu F E β δ y`
lies in `mu F E` and is distinct from `β`. -/
theorem mobiusBaseToMu_mem_mu_and_ne [Finite E] (hdeg : Module.finrank F E = 2)
    {β δ : E} (hβ : β ∈ mu F E) (hδ : δ ∉ Set.range (algebraMap F E)) (y : F) :
    mobiusBaseToMu F E β δ y ∈ mu F E ∧ mobiusBaseToMu F E β δ y ≠ β := by
  have hβ0 : β ≠ 0 := ne_zero_of_mem_mu F E hβ
  have hden1 : δ - algebraMap F E y ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hδ ⟨y, h.symm⟩
  have hden2 : frobq F E δ - algebraMap F E y ≠ 0 := by
    intro h0
    apply hδ
    have hfq_eq : frobq F E δ = algebraMap F E y := sub_eq_zero.mp h0
    have hfq_mem : frobq F E δ ∈ Set.range (algebraMap F E) := ⟨y, hfq_eq.symm⟩
    have hff_eq : frobq F E (frobq F E δ) = frobq F E δ :=
      (frobq_eq_self_iff F E (frobq F E δ)).mpr hfq_mem
    rw [frobq_frobq F E hdeg δ] at hff_eq
    exact ⟨y, (hfq_eq.symm.trans hff_eq.symm)⟩
  refine ⟨?_, ?_⟩
  · rw [mem_mu_iff]
    dsimp only [mobiusBaseToMu]
    have hfq_arg :
        frobq F E (β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)) =
          β⁻¹ * (δ - algebraMap F E y) / (frobq F E δ - algebraMap F E y) := by
      rw [map_div₀, map_mul, map_sub, map_sub, frobq_algebraMap, frobq_frobq F E hdeg δ,
        ← inv_eq_frobq_of_mem_mu F E hβ]
    calc (β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)) ^ (qCard F + 1)
        = (β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)) *
            frobq F E (β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)) := by
          rw [pow_succ', ← frobq_apply]
      _ = (β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)) *
            (β⁻¹ * (δ - algebraMap F E y) / (frobq F E δ - algebraMap F E y)) := by
          rw [hfq_arg]
      _ = 1 := by
          field_simp [hβ0, hden1, hden2]
  · intro heq
    dsimp only [mobiusBaseToMu] at heq
    have hmul : β * (frobq F E δ - algebraMap F E y) = β * (δ - algebraMap F E y) := by
      calc β * (frobq F E δ - algebraMap F E y)
          = (β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)) *
              (δ - algebraMap F E y) := by rw [div_mul_cancel₀ _ hden1]
        _ = β * (δ - algebraMap F E y) := by rw [heq]
    have hsub : frobq F E δ - algebraMap F E y = δ - algebraMap F E y :=
      mul_left_cancel₀ hβ0 hmul
    have hfix : frobq F E δ = δ := sub_left_inj.mp hsub
    exact hδ ((frobq_eq_self_iff F E δ).mp hfix)

/-- Left inverse identity:
`mobiusMuToBase F E β δ (mobiusBaseToMu F E β δ y) = algebraMap F E y`. -/
theorem mobiusMuToBase_mobiusBaseToMu [Finite E] (hdeg : Module.finrank F E = 2)
    {β δ : E} (hβ : β ∈ mu F E) (hδ : δ ∉ Set.range (algebraMap F E)) (y : F) :
    mobiusMuToBase F E β δ (mobiusBaseToMu F E β δ y) = algebraMap F E y := by
  have hden1 : δ - algebraMap F E y ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hδ ⟨y, h.symm⟩
  have hne : β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y) - β ≠ 0 :=
    sub_ne_zero.mpr (mobiusBaseToMu_mem_mu_and_ne F E hdeg hβ hδ y).2
  have hne' : -(β * δ) + β * frobq F E δ ≠ 0 := by
    intro h0
    apply hne
    rw [div_sub' hden1, div_eq_zero_iff]
    exact Or.inl (by linear_combination h0)
  dsimp only [mobiusMuToBase, mobiusBaseToMu]
  have h1 : β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y) - β =
      β * (frobq F E δ - δ) / (δ - algebraMap F E y) := by
    field_simp [hden1]
    ring
  have h2 : δ * (β * (frobq F E δ - algebraMap F E y) / (δ - algebraMap F E y)) -
      β * frobq F E δ =
      β * (frobq F E δ - δ) * algebraMap F E y / (δ - algebraMap F E y) := by
    field_simp [hden1]
    ring
  have hnum_ne : β * (frobq F E δ - δ) ≠ 0 :=
    mul_ne_zero (ne_zero_of_mem_mu F E hβ)
      (sub_ne_zero.mpr fun h ↦ hδ ((frobq_eq_self_iff F E δ).mp h))
  rw [h2, h1]
  field_simp [hden1, hnum_ne]
  exact mul_div_cancel_left₀ _ hnum_ne

/-- Right inverse identity on `{x ∈ mu F E | x ≠ β}`. -/
theorem mobiusBaseToMu_mobiusMuToBase [Finite E] (hdeg : Module.finrank F E = 2)
    {β δ x : E} (hβ : β ∈ mu F E) (hδ : δ ∉ Set.range (algebraMap F E))
    (hx : x ∈ mu F E) (hxβ : x ≠ β) :
    ∃ y : F, mobiusMuToBase F E β δ x = algebraMap F E y ∧ mobiusBaseToMu F E β δ y = x := by
  obtain ⟨y, hy⟩ := mobiusMuToBase_mem_range F E hdeg hβ hx hxβ
  refine ⟨y, hy.symm, ?_⟩
  have hsub : x - β ≠ 0 := sub_ne_zero.mpr hxβ
  have hnum_ne : β * (frobq F E δ - δ) ≠ 0 :=
    mul_ne_zero (ne_zero_of_mem_mu F E hβ)
      (sub_ne_zero.mpr fun h ↦ hδ ((frobq_eq_self_iff F E δ).mp h))
  dsimp only [mobiusBaseToMu]
  rw [hy]
  dsimp only [mobiusMuToBase]
  have h1 : frobq F E δ - (δ * x - β * frobq F E δ) / (x - β) =
      x * (frobq F E δ - δ) / (x - β) := by
    field_simp [hsub]
    ring
  have h2 : δ - (δ * x - β * frobq F E δ) / (x - β) =
      β * (frobq F E δ - δ) / (x - β) := by
    field_simp [hsub]
    ring
  rw [h1, h2]
  field_simp [hsub, hnum_ne]
  rw [mul_right_comm]
  exact mul_div_cancel_left₀ _ hnum_ne

/-- `mobiusMuToBase F E β δ` is a bijection from `{x ∈ mu F E | x ≠ β}` onto
`Set.range (algebraMap F E)`. -/
theorem bijOn_mobiusMuToBase [Finite E] (hdeg : Module.finrank F E = 2)
    {β δ : E} (hβ : β ∈ mu F E) (hδ : δ ∉ Set.range (algebraMap F E)) :
    Set.BijOn (mobiusMuToBase F E β δ) {x ∈ mu F E | x ≠ β} (Set.range (algebraMap F E)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x ⟨hx, hxβ⟩
    exact mobiusMuToBase_mem_range F E hdeg hβ hx hxβ
  · rintro x₁ ⟨hx₁, hx₁β⟩ x₂ ⟨hx₂, hx₂β⟩ heq
    obtain ⟨y₁, hy₁, hinv₁⟩ := mobiusBaseToMu_mobiusMuToBase F E hdeg hβ hδ hx₁ hx₁β
    obtain ⟨y₂, hy₂, hinv₂⟩ := mobiusBaseToMu_mobiusMuToBase F E hdeg hβ hδ hx₂ hx₂β
    have hy_eq : y₁ = y₂ :=
      (algebraMap F E).injective (by rw [← hy₁, ← hy₂, heq])
    rw [← hinv₁, ← hinv₂, hy_eq]
  · rintro _ ⟨y, rfl⟩
    obtain ⟨hx, hxβ⟩ := mobiusBaseToMu_mem_mu_and_ne F E hdeg hβ hδ y
    exact ⟨mobiusBaseToMu F E β δ y, ⟨hx, hxβ⟩,
      mobiusMuToBase_mobiusBaseToMu F E hdeg hβ hδ y⟩

/-- Characterization of degree-one rational maps `(u * x - v) / (x - β)` (`v ≠ u * β`)
mapping `mu F E \ {β}` into `Set.range (algebraMap F E)` (`\label{2.5}`). -/
theorem mobius_mapsTo_range_iff [Finite E] (hdeg : Module.finrank F E = 2)
    {u v β : E} (hdet : v ≠ u * β) :
    (∀ x ∈ mu F E, x ≠ β → (u * x - v) / (x - β) ∈ Set.range (algebraMap F E)) ↔
      β ∈ mu F E ∧ ∃ δ : E, δ ∉ Set.range (algebraMap F E) ∧
        ∀ x : E, x ≠ β → (u * x - v) / (x - β) = mobiusMuToBase F E β δ x := by
  classical
  have : Fintype E := Fintype.ofFinite E
  constructor
  · intro hmaps
    let P : E[X] :=
      C (u * frobq F E β - frobq F E v) * X ^ 2 +
        C (frobq F E u + frobq F E v * β - u - v * frobq F E β) * X +
        C (v - frobq F E u * β)
    have hP_eval : ∀ x ∈ mu F E, x ≠ β → P.eval x = 0 := by
      intro x hx hxβ
      have hx0 : x ≠ 0 := ne_zero_of_mem_mu F E hx
      have hsub : x - β ≠ 0 := sub_ne_zero.mpr hxβ
      have hfix := (frobq_eq_self_iff F E ((u * x - v) / (x - β))).mpr (hmaps x hx hxβ)
      simp only [map_div₀, map_sub, map_mul, ← inv_eq_frobq_of_mem_mu F E hx] at hfix
      have hinv_sub : x⁻¹ - frobq F E β ≠ 0 := by
        intro h0
        have hq_eq : frobq F E x = frobq F E β := by
          rw [← inv_eq_frobq_of_mem_mu F E hx]
          exact sub_eq_zero.mp h0
        exact hxβ ((frobq F E).injective hq_eq)
      have hclear : (frobq F E u * x⁻¹ - frobq F E v) * (x - β) =
          (u * x - v) * (x⁻¹ - frobq F E β) := by
        calc (frobq F E u * x⁻¹ - frobq F E v) * (x - β)
            = ((frobq F E u * x⁻¹ - frobq F E v) / (x⁻¹ - frobq F E β)) *
                (x⁻¹ - frobq F E β) * (x - β) := by
              rw [div_mul_cancel₀ _ hinv_sub]
          _ = ((u * x - v) / (x - β)) * (x - β) * (x⁻¹ - frobq F E β) := by
              rw [hfix]; ring
          _ = (u * x - v) * (x⁻¹ - frobq F E β) := by
              rw [div_mul_cancel₀ _ hsub]
      have hmulx := congr_arg (· * x) hclear
      simp only [P, eval_add, eval_mul, eval_C, eval_pow, eval_X]
      have hxx : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0
      linear_combination hmulx -
        (frobq F E u * (x - β) - (u * x - v)) * hxx
    let M : Finset E := Finset.univ.filter (fun x : E ↦ x ∈ mu F E)
    let S : Finset E := M.erase β
    have hM_card : M.card = qCard F + 1 := card_mu F E hdeg
    by_cases hlarge : 3 ≤ S.card
    · have hP0 : P = 0 := by
        by_contra hPne
        have hdegP : P.natDegree ≤ 2 := by
          dsimp only [P]
          compute_degree!
        have hsub : S ⊆ P.roots.toFinset := by
          intro x hx
          rcases Finset.mem_erase.mp hx with ⟨hxβ, hxM⟩
          rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot]
          exact hP_eval x (Finset.mem_filter.mp hxM).2 hxβ
        have hle : S.card ≤ 2 :=
          (Finset.card_le_card hsub).trans
            ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans hdegP))
        omega
      have hc0 : P.coeff 0 = 0 := by rw [hP0, coeff_zero]
      have hc1 : P.coeff 1 = 0 := by rw [hP0, coeff_zero]
      simp only [P, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
        one_ne_zero, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add] at hc0 hc1
      have hv_eq : v = frobq F E u * β := sub_eq_zero.mp hc0
      have hu_not_F : u ∉ Set.range (algebraMap F E) := by
        intro huF
        have hufix : frobq F E u = u := (frobq_eq_self_iff F E u).mpr huF
        apply hdet
        rw [hv_eq, hufix]
      have hufix_ne : frobq F E u - u ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hu_not_F ((frobq_eq_self_iff F E u).mp h)
      have hfv : frobq F E v = frobq F E (frobq F E u) * frobq F E β := by
        rw [hv_eq, map_mul]
      rw [frobq_frobq F E hdeg u] at hfv
      have hβ_one : β * frobq F E β = 1 := by
        have hfac : (frobq F E u - u) * (1 - β * frobq F E β) = 0 := by
          linear_combination hc1 - β * hfv + frobq F E β * hv_eq
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact absurd h0 hufix_ne
        · linear_combination -h1
      have hβ_mem : β ∈ mu F E := by
        rw [mem_mu_iff, pow_succ', ← frobq_apply]
        exact hβ_one
      refine ⟨hβ_mem, u, hu_not_F, fun x _ ↦ ?_⟩
      dsimp only [mobiusMuToBase]
      rw [hv_eq, mul_comm (frobq F E u) β]
    · have hβ_mem : β ∈ mu F E := by
        by_contra hβ_not
        have hβM : β ∉ M := fun h ↦ hβ_not (Finset.mem_filter.mp h).2
        have hS_eq : S = M := Finset.erase_eq_of_notMem hβM
        have hq2 : 2 ≤ qCard F := Fintype.one_lt_card
        rw [hS_eq, hM_card] at hlarge
        omega
      have hβM : β ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ_mem⟩
      have hS_card : S.card = qCard F := by
        rw [Finset.card_erase_of_mem hβM, hM_card]
        omega
      have hq2 : qCard F = 2 := by
        have hq_ge : 2 ≤ qCard F := Fintype.one_lt_card
        omega
      obtain ⟨x₁, hx₁S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have herase_pos : 0 < (S.erase x₁).card := by
        rw [Finset.card_erase_of_mem hx₁S, hS_card]
        omega
      obtain ⟨x₂, hx₂S'⟩ := Finset.card_pos.mp herase_pos
      rcases Finset.mem_erase.mp hx₂S' with ⟨hx₂₁, hx₂S⟩
      rcases Finset.mem_erase.mp hx₁S with ⟨hx₁β, hx₁M⟩
      rcases Finset.mem_erase.mp hx₂S with ⟨hx₂β, hx₂M⟩
      have hx₁_mu : x₁ ∈ mu F E := (Finset.mem_filter.mp hx₁M).2
      have hx₂_mu : x₂ ∈ mu F E := (Finset.mem_filter.mp hx₂M).2
      let f : E → E := fun x ↦ (u * x - v) / (x - β)
      have hfinj : ∀ {a b : E}, a ≠ β → b ≠ β → f a = f b → a = b := by
        intro a b haβ hbβ hab
        dsimp only [f] at hab
        have ha0 : a - β ≠ 0 := sub_ne_zero.mpr haβ
        have hb0 : b - β ≠ 0 := sub_ne_zero.mpr hbβ
        have hmul : (u * a - v) * (b - β) = (u * b - v) * (a - β) := by
          calc (u * a - v) * (b - β)
              = ((u * a - v) / (a - β)) * (a - β) * (b - β) := by rw [div_mul_cancel₀ _ ha0]
            _ = ((u * b - v) / (b - β)) * (b - β) * (a - β) := by rw [hab]; ring
            _ = (u * b - v) * (a - β) := by rw [div_mul_cancel₀ _ hb0]
        have hfac : (v - u * β) * (a - b) = 0 := by linear_combination hmul
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact absurd h0 (sub_ne_zero.mpr hdet)
        · exact sub_eq_zero.mp h1
      have hchar2 : (2 : E) = 0 := by
        have hqF : (qCard F : F) = 0 := by
          rw [qCard_def]
          exact_mod_cast (show (Fintype.card F : F) = 0 by simp)
        have hq_char : (qCard F : E) = 0 := by
          rw [← map_natCast (algebraMap F E), hqF, map_zero]
        simpa [hq2] using hq_char
      have hsum3 : β + x₁ + x₂ = 0 := by
        have hpoly : (X - C β) * (X - C x₁) * (X - C x₂) = X ^ 3 - 1 := by
          have hdiv : (X - C β) * (X - C x₁) * (X - C x₂) ∣ (X ^ 3 - 1 : E[X]) := by
            have h1 : (X - C β) ∣ (X ^ 3 - 1 : E[X]) := by
              rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
              simpa [hq2] using hβ_mem
            have h2 : (X - C x₁) ∣ (X ^ 3 - 1 : E[X]) := by
              rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
              simpa [hq2] using hx₁_mu
            have h3 : (X - C x₂) ∣ (X ^ 3 - 1 : E[X]) := by
              rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_pow, eval_X, eval_one, sub_eq_zero]
              simpa [hq2] using hx₂_mu
            have hc12 : IsCoprime (X - C β) (X - C x₁) :=
              isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx₁β.symm))
            have hc123 : IsCoprime ((X - C β) * (X - C x₁)) (X - C x₂) :=
              IsCoprime.mul_left
                (isCoprime_X_sub_C_of_isUnit_sub
                  (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx₂β.symm)))
                (isCoprime_X_sub_C_of_isUnit_sub
                  (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hx₂₁.symm)))
            exact hc123.mul_dvd (hc12.mul_dvd h1 h2) h3
          have hmonic1 : ((X - C β) * (X - C x₁) * (X - C x₂)).Monic :=
            ((monic_X_sub_C β).mul (monic_X_sub_C x₁)).mul (monic_X_sub_C x₂)
          have hmonic2 : (X ^ 3 - 1 : E[X]).Monic := monic_X_pow_sub_C 1 (by omega)
          have hdeg1 : ((X - C β) * (X - C x₁) * (X - C x₂)).natDegree = 3 := by
            compute_degree!
          have hdeg2 : (X ^ 3 - 1 : E[X]).natDegree = 3 := by compute_degree!
          rcases hdiv with ⟨R, hR⟩
          have hR_monic : R.Monic := hmonic1.of_mul_monic_left (hR ▸ hmonic2)
          have hdeg_mul : (X ^ 3 - 1 : E[X]).natDegree =
              ((X - C β) * (X - C x₁) * (X - C x₂)).natDegree + R.natDegree := by
            rw [hR, natDegree_mul hmonic1.ne_zero hR_monic.ne_zero]
          have hR_deg0 : R.natDegree = 0 := by omega
          have hR1 : R = 1 := eq_one_of_monic_natDegree_zero hR_monic hR_deg0
          rw [hR, hR1, mul_one]
        have hexp : (X - C β) * (X - C x₁) * (X - C x₂) =
            X ^ 3 - C (β + x₁ + x₂) * X ^ 2 +
              C (β * x₁ + β * x₂ + x₁ * x₂) * X - C (β * x₁ * x₂) := by
          simp only [map_add, map_mul]
          ring
        rw [hexp] at hpoly
        have hc2 := congr_arg (fun Q : E[X] ↦ Q.coeff 2) hpoly
        simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
          coeff_one, OfNat.ofNat_ne_zero, OfNat.one_ne_ofNat, ↓reduceIte, mul_one,
          sub_zero] at hc2
        linear_combination -hc2
      have hzero_case : ∀ {a b : E}, a ∈ mu F E → a ≠ β → b ∈ mu F E → b ≠ β → a ≠ b →
          f a = 0 → β ∈ mu F E ∧ ∃ δ : E, δ ∉ Set.range (algebraMap F E) ∧
            ∀ x : E, x ≠ β → (u * x - v) / (x - β) = mobiusMuToBase F E β δ x := by
        intro a b ha_mu haβ hb_mu hbβ hab hfa0
        have ha_sub : a - β ≠ 0 := sub_ne_zero.mpr haβ
        have hb_sub : b - β ≠ 0 := sub_ne_zero.mpr hbβ
        have hv_eq : v = u * a := by
          dsimp only [f] at hfa0
          have := (div_eq_zero_iff.mp hfa0).resolve_right ha_sub
          exact (sub_eq_zero.mp this).symm
        obtain ⟨yb, hyb⟩ := hmaps b hb_mu hbβ
        have hyb_ne0 : yb ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hyb
          exact hab (hfinj haβ hbβ (hfa0.trans hyb))
        have hyb_one : yb = 1 := by
          have hyb_pow : yb ^ (2 - 1) = 1 := by
            rw [← hq2]
            exact FiniteField.pow_card_sub_one_eq_one yb hyb_ne0
          simpa using hyb_pow
        rw [hyb_one, map_one] at hyb
        have hu_eq : u = (b - β) / (b - a) := by
          rw [hv_eq] at hyb
          have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
          have hmul : u * (b - a) = b - β := by
            calc u * (b - a) = ((u * b - u * a) / (b - β)) * (b - β) := by
                  rw [div_mul_cancel₀ _ hb_sub]; ring
              _ = 1 * (b - β) := by rw [hyb]
              _ = b - β := one_mul _
          exact eq_div_of_mul_eq hba hmul
        have hu_not_F : u ∉ Set.range (algebraMap F E) := by
          rintro ⟨yu, hyu⟩
          have hyu0 : yu ≠ 0 := by
            intro h0
            rw [h0, map_zero, hu_eq] at hyu
            exact hb_sub ((div_eq_zero_iff.mp hyu.symm).resolve_right (sub_ne_zero.mpr hab.symm))
          have hyu1 : yu = 1 := by
            have := FiniteField.pow_card_sub_one_eq_one yu hyu0
            have hq2' : Fintype.card F = 2 := hq2
            rw [hq2'] at this
            simpa using this
          rw [hyu1, map_one, hu_eq] at hyu
          have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
          have heq_ba : b - β = b - a := by
            calc b - β = ((b - β) / (b - a)) * (b - a) := (div_mul_cancel₀ _ hba).symm
              _ = 1 * (b - a) := by rw [hyu]
              _ = b - a := one_mul _
          apply haβ
          calc a = b - (b - a) := by ring
            _ = b - (b - β) := by rw [heq_ba]
            _ = β := by ring
        have hba_sum : β + a + b = 0 := by
          have hS_elems : S = {x₁, x₂} := by
            refine Finset.eq_of_subset_of_card_le ?_ ?_
            · intro z hz
              by_cases hz1 : z = x₁
              · simp [hz1]
              · have hzS' : z ∈ S.erase x₁ := Finset.mem_erase.mpr ⟨hz1, hz⟩
                have hcard1 : (S.erase x₁).card = 1 := by
                  rw [Finset.card_erase_of_mem hx₁S, hS_card, hq2]
                have hx₂_mem' : x₂ ∈ S.erase x₁ := Finset.mem_erase.mpr ⟨hx₂₁, hx₂S⟩
                obtain ⟨w, hw⟩ := _root_.Finset.card_eq_one.mp hcard1
                rw [hw, Finset.mem_singleton] at hzS' hx₂_mem'
                simp [hzS', hx₂_mem']
            · rw [Finset.card_pair hx₂₁.symm, hS_card, hq2]
          have haS : a ∈ S :=
            Finset.mem_erase.mpr ⟨haβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_mu⟩⟩
          have hbS : b ∈ S :=
            Finset.mem_erase.mpr ⟨hbβ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_mu⟩⟩
          rw [hS_elems, Finset.mem_insert, Finset.mem_singleton] at haS hbS
          rcases haS with rfl | rfl <;> rcases hbS with rfl | rfl
          · exact absurd rfl hab
          · exact hsum3
          · linear_combination hsum3
          · exact absurd rfl hab
        have hfv : v = β * frobq F E u := by
          have hb_eq : b = a + β := by linear_combination -hba_sum + b * hchar2
          have ha_ne0 : a ≠ 0 := by
            intro h0
            exact hbβ (by rw [hb_eq, h0, zero_add])
          rw [hv_eq, hu_eq, map_div₀, map_sub, map_sub, frobq_apply, frobq_apply, frobq_apply,
            hq2, hb_eq]
          simp only [add_sub_cancel_right]
          have hβ_ne0 : β ≠ 0 := ne_zero_of_mem_mu F E hβ_mem
          have hβ2_sub : (a + β) ^ 2 - a ^ 2 ≠ 0 := by
            have hsimp : (a + β) ^ 2 - a ^ 2 = β ^ 2 := by
              linear_combination a * β * hchar2
            rw [hsimp]
            exact pow_ne_zero 2 hβ_ne0
          field_simp [hβ_ne0, ha_ne0, hβ2_sub]
          ring_nf
          rw [hchar2]
          ring
        refine ⟨hβ_mem, u, hu_not_F, fun x _ ↦ ?_⟩
        dsimp only [mobiusMuToBase]
        rw [hfv]
      obtain ⟨y₁, hy₁⟩ := hmaps x₁ hx₁_mu hx₁β
      have hq2' : Fintype.card F = 2 := hq2
      by_cases hy₁0 : y₁ = 0
      · refine hzero_case hx₁_mu hx₁β hx₂_mu hx₂β hx₂₁.symm ?_
        dsimp only [f]
        rw [← hy₁, hy₁0, map_zero]
      · have hy₁1 : y₁ = 1 := by
          have := FiniteField.pow_card_sub_one_eq_one y₁ hy₁0
          rw [hq2'] at this
          simpa using this
        obtain ⟨y₂, hy₂⟩ := hmaps x₂ hx₂_mu hx₂β
        have hy₂0 : y₂ = 0 := by
          by_contra hy₂_ne0
          have hy₂1 : y₂ = 1 := by
            have := FiniteField.pow_card_sub_one_eq_one y₂ hy₂_ne0
            rw [hq2'] at this
            simpa using this
          have hfeq : f x₁ = f x₂ := by
            dsimp only [f]
            rw [← hy₁, ← hy₂, hy₁1, hy₂1]
          exact hx₂₁ (hfinj hx₁β hx₂β hfeq).symm
        refine hzero_case hx₂_mu hx₂β hx₁_mu hx₁β hx₂₁ ?_
        dsimp only [f]
        rw [← hy₂, hy₂0, map_zero]
  · rintro ⟨hβ, δ, _, heq⟩ x hx hxβ
    rw [heq x hxβ]
    exact mobiusMuToBase_mem_range F E hdeg hβ hx hxβ

end MobiusCorrespondence

section DepressedCubicEven

variable (F E : Type*) [Field F] [Finite F] [CharP F 2] [Algebra (ZMod 2) F]
  [Field E] [Finite E] [Algebra F E]

/-- Helper identity in characteristic `2`: for `u ≠ 0`,
`(u + a / u) ^ 3 + a * (u + a / u) + b = (u ^ 6 + b * u ^ 3 + a ^ 3) / u ^ 3`. -/
private theorem depressed_cubic_cardano_even {K : Type*} [Field K] [CharP K 2]
    {a b u : K} (hu : u ≠ 0) :
    (u + a / u) ^ 3 + a * (u + a / u) + b = (u ^ 6 + b * u ^ 3 + a ^ 3) / u ^ 3 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  field_simp [hu, hu3]
  ring_nf
  have h4 : (4 : K) = 0 := by linear_combination (2 : K) * h2
  rw [h4]
  ring

/-- Helper: if `(m : ℤ) * c + (n : ℤ) * d = 1` in a commutative group and `x ^ m = y ^ m`,
`x ^ n = y ^ n`, then `x = y`. -/
private theorem unit_pow_bezout {G : Type*} [CommGroup G] {x y : G} {m n : ℕ} {c d : ℤ}
    (hbez : (m : ℤ) * c + (n : ℤ) * d = 1) (hxm : x ^ m = y ^ m) (hxn : x ^ n = y ^ n) :
    x = y := by
  have hx : (x ^ (m : ℤ)) ^ c * (x ^ (n : ℤ)) ^ d = x := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, hbez, zpow_one]
  have hy : (y ^ (m : ℤ)) ^ c * (y ^ (n : ℤ)) ^ d = y := by
    rw [← zpow_mul, ← zpow_mul, ← zpow_add, hbez, zpow_one]
  simp only [zpow_natCast] at hx hy
  rw [← hx, ← hy, hxm, hxn]

private theorem zpow_pow_comm {G : Type*} [CommGroup G] (x : G) (c : ℤ) (n : ℕ) :
    (x ^ c) ^ n = (x ^ n) ^ c := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm c _, zpow_mul, zpow_natCast]

/-- Leonard-Williams / Martínez-Gupta-Quoos rootlessness criterion (`\label{2.7}`):
for `q = 2 ^ m` and `a, b : F` with `a ≠ 0` and `b ≠ 0`, `x ^ 3 + a * x + b` has no roots in `F`
if and only if `Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = Algebra.trace (ZMod 2) F 1` and the
roots `t₁, t₂` of `t ^ 2 + b * t + a ^ 3 = 0` are not cubes in `F` (when `m` is even) or in `E`
(when `m` is odd). -/
theorem no_root_depressed_cubic_even_iff (hdeg : Module.finrank F E = 2)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ x : F, x ^ 3 + a * x + b ≠ 0) ↔
      Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = Algebra.trace (ZMod 2) F 1 ∧
        (Even (Module.finrank (ZMod 2) F) →
          ∀ t : F, t ^ 2 + b * t + a ^ 3 = 0 → ∀ u : F, u ^ 3 ≠ t) ∧
        (Odd (Module.finrank (ZMod 2) F) →
          ∀ t : E, t ^ 2 + algebraMap F E b * t + algebraMap F E (a ^ 3) = 0 →
            ∀ u : E, u ^ 3 ≠ t) := by
  have : Fintype F := Fintype.ofFinite F
  have : Fintype E := Fintype.ofFinite E
  have : Module.Finite F E := Module.Finite.of_finite
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP E 2 := charP_of_injective_algebraMap' F 2
  have : Algebra (ZMod 2) E := ZMod.algebra E 2
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have htr1 : Algebra.trace (ZMod 2) F 1 = (Module.finrank (ZMod 2) F : ZMod 2) := by
    have h1 : (1 : F) = algebraMap (ZMod 2) F 1 := (map_one _).symm
    rw [h1, Algebra.trace_algebraMap, nsmul_eq_mul, mul_one]
  have htr1_even : Even (Module.finrank (ZMod 2) F) → Algebra.trace (ZMod 2) F 1 = 0 := by
    rintro ⟨k, hk⟩
    rw [htr1, hk, ← two_mul, Nat.cast_mul, Nat.cast_ofNat]
    have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
    rw [h2, zero_mul]
  have htr1_odd : Odd (Module.finrank (ZMod 2) F) → Algebra.trace (ZMod 2) F 1 = 1 := by
    rintro ⟨k, hk⟩
    rw [htr1, hk]
    push_cast
    have h2 : (2 : ZMod 2) = 0 := CharP.cast_eq_zero (ZMod 2) 2
    rw [h2, zero_mul, zero_add]
  have hsol_from_root : ∀ x : F, x ^ 3 + a * x + b = 0 →
      (Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = 0 ∧
        ∃ t u : F, t ^ 2 + b * t + a ^ 3 = 0 ∧ u ^ 3 = t) ∨
      (Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = 1 ∧
        ∃ t u : E, t ^ 2 + algebraMap F E b * t + algebraMap F E (a ^ 3) = 0 ∧ u ^ 3 = t) := by
    intro x hx
    have hx0 : x ≠ 0 := by
      intro h0
      rw [h0] at hx
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add] at hx
      exact hb hx
    rcases eq_or_ne (Algebra.trace (ZMod 2) F (a / x ^ 2)) 0 with htr0 | htr1_ax
    · left
      obtain ⟨w, hw⟩ := (exists_sq_add_self_eq_iff F (a / x ^ 2)).mpr htr0
      let u : F := x * w
      have hu0 : u ≠ 0 := by
        intro h0
        have hw0 : w = 0 := (mul_eq_zero.mp h0).resolve_left hx0
        rw [hw0] at hw
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hw
        exact div_ne_zero ha (pow_ne_zero 2 hx0) hw.symm
      have hux : u + a / u = x := by
        have hquad : u ^ 2 + x * u + a = 0 := by
          dsimp only [u]
          have hmul := congr_arg (· * x ^ 2) hw
          field_simp [hx0] at hmul
          linear_combination hmul + a * h2F
        field_simp [hu0]
        linear_combination hquad - x ^ 2 * w * h2F
      have ht_eq : (u ^ 3) ^ 2 + b * u ^ 3 + a ^ 3 = 0 := by
        have hc := depressed_cubic_cardano_even (a := a) (b := b) hu0
        rw [hux, hx] at hc
        have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu0
        have hnum := (div_eq_zero_iff.mp hc.symm).resolve_right hu3
        linear_combination hnum
      have htr_ab : Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = 0 := by
        refine (exists_sq_add_self_eq_iff F (a ^ 3 / b ^ 2)).mp ⟨u ^ 3 / b, ?_⟩
        field_simp [hb]
        linear_combination ht_eq - a ^ 3 * h2F
      exact ⟨htr_ab, u ^ 3, u, ht_eq, rfl⟩
    · right
      have htrE : Algebra.trace (ZMod 2) E (algebraMap F E (a / x ^ 2)) = 0 := by
        have htower : IsScalarTower (ZMod 2) F E :=
          IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
        have h2F_nat : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
        rw [← Algebra.trace_trace (R := ZMod 2) (S := F) (T := E), Algebra.trace_algebraMap,
          hdeg, nsmul_eq_mul, h2F_nat, zero_mul, map_zero]
      obtain ⟨w, hw⟩ := (exists_sq_add_self_eq_iff E (algebraMap F E (a / x ^ 2))).mpr htrE
      let u : E := algebraMap F E x * w
      have hxE0 : algebraMap F E x ≠ 0 :=
        fun h0 ↦ hx0 ((algebraMap F E).injective (by simpa using h0))
      have haE0 : algebraMap F E a ≠ 0 :=
        fun h0 ↦ ha ((algebraMap F E).injective (by simpa using h0))
      have hbE0 : algebraMap F E b ≠ 0 :=
        fun h0 ↦ hb ((algebraMap F E).injective (by simpa using h0))
      have hu0 : u ≠ 0 := by
        intro h0
        have hw0 : w = 0 := (mul_eq_zero.mp h0).resolve_left hxE0
        rw [hw0] at hw
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, map_div₀,
          map_pow] at hw
        exact div_ne_zero haE0 (pow_ne_zero 2 hxE0) hw.symm
      have hquad : u ^ 2 + algebraMap F E x * u + algebraMap F E a = 0 := by
        dsimp only [u]
        simp only [map_div₀, map_pow] at hw
        have hmul := congr_arg (· * (algebraMap F E x) ^ 2) hw
        field_simp [hxE0] at hmul
        linear_combination hmul + algebraMap F E a * h2E
      have hux : u + algebraMap F E a / u = algebraMap F E x := by
        field_simp [hu0]
        linear_combination hquad - (algebraMap F E x) ^ 2 * w * h2E
      have ht_eq : (u ^ 3) ^ 2 + algebraMap F E b * u ^ 3 + algebraMap F E (a ^ 3) = 0 := by
        have hxE : (algebraMap F E x) ^ 3 + algebraMap F E a * algebraMap F E x +
            algebraMap F E b = 0 := by
          simpa [map_add, map_mul, map_pow] using congr_arg (algebraMap F E) hx
        have hc := depressed_cubic_cardano_even
          (a := algebraMap F E a) (b := algebraMap F E b) hu0
        rw [hux, hxE] at hc
        have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu0
        have hnum := (div_eq_zero_iff.mp hc.symm).resolve_right hu3
        rw [map_pow]
        linear_combination hnum
      have htr_ab : Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = 1 := by
        have hnot0 : Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) ≠ 0 := by
          intro h0
          obtain ⟨z, hz⟩ := (exists_sq_add_self_eq_iff F (a ^ 3 / b ^ 2)).mpr h0
          let zE : E := algebraMap F E z
          have hzE : zE ^ 2 + zE = algebraMap F E (a ^ 3 / b ^ 2) := by
            simp only [zE, ← map_pow, ← map_add, hz]
          let yE : E := u ^ 3 / algebraMap F E b
          have hyE : yE ^ 2 + yE = algebraMap F E (a ^ 3 / b ^ 2) := by
            dsimp only [yE]
            simp only [map_div₀, map_pow]
            field_simp [hbE0]
            rw [map_pow] at ht_eq
            linear_combination ht_eq - (algebraMap F E a) ^ 3 * h2E
          have hdiff : (yE + zE) * (yE + zE + 1) = 0 := by
            have hsq : (yE + zE) ^ 2 + (yE + zE) = 0 := by
              rw [add_pow_char]
              calc yE ^ 2 + zE ^ 2 + (yE + zE) = (yE ^ 2 + yE) + (zE ^ 2 + zE) := by ring
                _ = algebraMap F E (a ^ 3 / b ^ 2) + algebraMap F E (a ^ 3 / b ^ 2) := by
                    rw [hyE, hzE]
                _ = algebraMap F E (a ^ 3 / b ^ 2) * 2 := by ring
                _ = 0 := by rw [h2E, mul_zero]
            linear_combination hsq
          have hyE_mem_F : yE ∈ Set.range (algebraMap F E) := by
            rcases mul_eq_zero.mp hdiff with h_zero | h_one
            · refine ⟨z, ?_⟩
              change zE = yE
              calc zE = (yE + zE) - yE := by ring
                _ = 0 - yE := by rw [h_zero]
                _ = yE - yE * 2 := by ring
                _ = yE := by rw [h2E, mul_zero, sub_zero]
            · refine ⟨z + 1, ?_⟩
              rw [map_add, map_one]
              change zE + 1 = yE
              calc zE + 1 = (yE + zE + 1) - yE := by ring
                _ = 0 - yE := by rw [h_one]
                _ = yE - yE * 2 := by ring
                _ = yE := by rw [h2E, mul_zero, sub_zero]
          have hu3_mem_F : u ^ 3 ∈ Set.range (algebraMap F E) := by
            obtain ⟨c, hc⟩ := hyE_mem_F
            refine ⟨c * b, ?_⟩
            rw [map_mul, hc]
            dsimp only [yE]
            exact div_mul_cancel₀ _ hbE0
          have hu_mem_F : u ∈ Set.range (algebraMap F E) := by
            obtain ⟨d, hd⟩ := hu3_mem_F
            have hfq : (frobq F E u) ^ 3 = u ^ 3 := by
              rw [← map_pow, ← hd, frobq_algebraMap]
            have hfq_u : frobq F E u = u * algebraMap F E x ∨
                frobq F E u = u + algebraMap F E x := by
              have hfq_quad : (frobq F E u) ^ 2 + algebraMap F E x * frobq F E u +
                  algebraMap F E a = 0 := by
                have := congr_arg (frobq F E) hquad
                simp only [map_add, map_mul, map_pow, map_zero, frobq_algebraMap] at this
                exact this
              have hfac : (frobq F E u + u) * (frobq F E u + u + algebraMap F E x) = 0 := by
                calc (frobq F E u + u) * (frobq F E u + u + algebraMap F E x)
                    = ((frobq F E u) ^ 2 + algebraMap F E x * frobq F E u + algebraMap F E a) -
                        (u ^ 2 + algebraMap F E x * u + algebraMap F E a) +
                        (frobq F E u + u + algebraMap F E x) * u * 2 := by ring
                  _ = 0 := by rw [hfq_quad, hquad, h2E]; ring
              rcases mul_eq_zero.mp hfac with h_eq | h_sum
              · left
                have h1 : frobq F E u = u := by
                  calc frobq F E u = (frobq F E u + u) - u := by ring
                    _ = 0 - u := by rw [h_eq]
                    _ = u - u * 2 := by ring
                    _ = u := by rw [h2E, mul_zero, sub_zero]
                have huF : u ∈ Set.range (algebraMap F E) := (frobq_eq_self_iff F E u).mp h1
                obtain ⟨uf, huf⟩ := huF
                have htr_ax0 : Algebra.trace (ZMod 2) F (a / x ^ 2) = 0 := by
                  refine (exists_sq_add_self_eq_iff F (a / x ^ 2)).mp ⟨uf / x, ?_⟩
                  apply (algebraMap F E).injective
                  simp only [map_add, map_div₀, map_pow, huf]
                  field_simp [hxE0]
                  calc u * (u + algebraMap F E x)
                      = (u ^ 2 + algebraMap F E x * u + algebraMap F E a) -
                          algebraMap F E a := by ring
                    _ = 0 - algebraMap F E a := by rw [hquad]
                    _ = algebraMap F E a - algebraMap F E a * 2 := by ring
                    _ = algebraMap F E a := by rw [h2E, mul_zero, sub_zero]
                exact absurd htr_ax0 htr1_ax
              · right
                calc frobq F E u
                    = (frobq F E u + u + algebraMap F E x) - (u + algebraMap F E x) := by ring
                  _ = 0 - (u + algebraMap F E x) := by rw [h_sum]
                  _ = (u + algebraMap F E x) - (u + algebraMap F E x) * 2 := by ring
                  _ = u + algebraMap F E x := by rw [h2E, mul_zero, sub_zero]
            rcases hfq_u with h_impossible | h_conj
            · exfalso
              have hfq_cub := hfq
              rw [h_impossible] at hfq_cub
              have hmul_x3 : u ^ 3 * ((algebraMap F E x) ^ 3 - 1) = 0 := by
                linear_combination hfq_cub
              have hx3 : (algebraMap F E x) ^ 3 = 1 :=
                sub_eq_zero.mp ((mul_eq_zero.mp hmul_x3).resolve_left (pow_ne_zero 3 hu0))
              have hff : frobq F E (frobq F E u) = u := frobq_frobq F E hdeg u
              rw [h_impossible, map_mul, frobq_algebraMap, h_impossible] at hff
              have hx2 : (algebraMap F E x) ^ 2 = 1 := by
                apply mul_left_cancel₀ hu0
                calc u * (algebraMap F E x) ^ 2
                    = u * algebraMap F E x * algebraMap F E x := by ring
                  _ = u := hff
                  _ = u * 1 := (mul_one u).symm
              have hx1 : algebraMap F E x = 1 := by
                calc algebraMap F E x
                    = (algebraMap F E x) ^ 3 / (algebraMap F E x) ^ 2 := by
                      field_simp [hxE0]
                  _ = 1 / 1 := by rw [hx3, hx2]
                  _ = 1 := div_one 1
              have h_eq' : frobq F E u = u := by simpa [hx1] using h_impossible
              have huF : u ∈ Set.range (algebraMap F E) := (frobq_eq_self_iff F E u).mp h_eq'
              obtain ⟨uf, huf⟩ := huF
              have htr_ax0 : Algebra.trace (ZMod 2) F (a / x ^ 2) = 0 := by
                refine (exists_sq_add_self_eq_iff F (a / x ^ 2)).mp ⟨uf / x, ?_⟩
                apply (algebraMap F E).injective
                simp only [map_add, map_div₀, map_pow, huf]
                field_simp [hxE0]
                calc u * (u + algebraMap F E x)
                    = (u ^ 2 + algebraMap F E x * u + algebraMap F E a) -
                        algebraMap F E a := by ring
                  _ = 0 - algebraMap F E a := by rw [hquad]
                  _ = algebraMap F E a - algebraMap F E a * 2 := by ring
                  _ = algebraMap F E a := by rw [h2E, mul_zero, sub_zero]
              exact htr1_ax htr_ax0
            · rw [h_conj] at hfq
              have hcub : (algebraMap F E x) * (u ^ 2 + algebraMap F E x * u +
                  (algebraMap F E x) ^ 2) = 0 := by
                calc (algebraMap F E x) * (u ^ 2 + algebraMap F E x * u +
                        (algebraMap F E x) ^ 2)
                    = ((u + algebraMap F E x) ^ 3 - u ^ 3) -
                        u * algebraMap F E x * (u + algebraMap F E x) * 2 := by ring
                  _ = 0 := by rw [hfq, h2E]; ring
              have hsub_q := (mul_eq_zero.mp hcub).resolve_left hxE0
              have hax2 : algebraMap F E a = (algebraMap F E x) ^ 2 := by
                calc algebraMap F E a
                    = (u ^ 2 + algebraMap F E x * u + algebraMap F E a) -
                        (u ^ 2 + algebraMap F E x * u + (algebraMap F E x) ^ 2) +
                        (algebraMap F E x) ^ 2 := by ring
                  _ = (algebraMap F E x) ^ 2 := by rw [hquad, hsub_q]; ring
              have ha_eq : a = x ^ 2 :=
                (algebraMap F E).injective (by simpa [map_pow] using hax2)
              exfalso
              apply hb
              rw [ha_eq] at hx
              calc b = (x ^ 3 + x ^ 2 * x + b) - x ^ 3 * 2 := by ring
                _ = 0 - x ^ 3 * 2 := by rw [hx]
                _ = 0 := by rw [h2F]; ring
          exact absurd hu_mem_F (fun ⟨uf, huf⟩ ↦ htr1_ax (by
            refine (exists_sq_add_self_eq_iff F (a / x ^ 2)).mp ⟨uf / x, ?_⟩
            apply (algebraMap F E).injective
            simp only [map_add, map_div₀, map_pow, huf]
            field_simp [hxE0]
            linear_combination hquad - algebraMap F E a * h2E))
        generalize Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = t at hnot0 ⊢
        fin_cases t
        · exact absurd rfl hnot0
        · rfl
      exact ⟨htr_ab, u ^ 3, u, ht_eq, rfl⟩
  constructor
  · intro hno_root
    have htr_eq : Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = Algebra.trace (ZMod 2) F 1 := by
      rcases Nat.even_or_odd (Module.finrank (ZMod 2) F) with heven | hodd
      · rw [htr1_even heven]
        by_contra hne0
        have htr_one : Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = 1 := by
          generalize Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = t at hne0 ⊢
          fin_cases t
          · exact absurd rfl hne0
          · rfl
        have htrE : Algebra.trace (ZMod 2) E (algebraMap F E (a ^ 3 / b ^ 2)) = 0 := by
          have htower : IsScalarTower (ZMod 2) F E :=
            IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
          have h2F_nat : ((2 : ℕ) : F) = 0 := CharP.cast_eq_zero F 2
          rw [← Algebra.trace_trace (R := ZMod 2) (S := F) (T := E), Algebra.trace_algebraMap,
            hdeg, nsmul_eq_mul, h2F_nat, zero_mul, map_zero]
        obtain ⟨z, hz⟩ := (exists_sq_add_self_eq_iff E (algebraMap F E (a ^ 3 / b ^ 2))).mpr htrE
        let t : E := algebraMap F E b * z
        have hbE0 : algebraMap F E b ≠ 0 :=
          fun h0 ↦ hb ((algebraMap F E).injective (by simpa using h0))
        have ht_eq : t ^ 2 + algebraMap F E b * t + algebraMap F E (a ^ 3) = 0 := by
          dsimp only [t]
          simp only [map_div₀, map_pow] at hz
          have hmul := congr_arg (· * (algebraMap F E b) ^ 2) hz
          field_simp [hbE0] at hmul
          rw [map_pow]
          linear_combination hmul + (algebraMap F E a) ^ 3 * h2E
        have ht0 : t ≠ 0 := by
          intro h0
          rw [h0] at ht_eq
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            add_zero] at ht_eq
          exact pow_ne_zero 3 ha ((algebraMap F E).injective (by simpa using ht_eq))
        have hfq_t : frobq F E t = t + algebraMap F E b := by
          have hz_not_F : z ∉ Set.range (algebraMap F E) := by
            rintro ⟨zf, hzf⟩
            have htr0 : Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = 0 := by
              refine (exists_sq_add_self_eq_iff F (a ^ 3 / b ^ 2)).mp ⟨zf, ?_⟩
              apply (algebraMap F E).injective
              simpa [map_add, map_pow, hzf] using hz
            rw [htr0] at htr_one
            exact zero_ne_one htr_one
          have hfq_z : frobq F E z = z + 1 := by
            have hfq_z_sol : (frobq F E z) ^ 2 + frobq F E z =
                algebraMap F E (a ^ 3 / b ^ 2) := by
              rw [← map_pow, ← map_add, hz, frobq_algebraMap]
            have hfac : (frobq F E z + z) * (frobq F E z + z + 1) = 0 := by
              have hsq : (frobq F E z + z) ^ 2 + (frobq F E z + z) = 0 := by
                rw [add_pow_char]
                calc (frobq F E z) ^ 2 + z ^ 2 + (frobq F E z + z)
                    = ((frobq F E z) ^ 2 + frobq F E z) + (z ^ 2 + z) := by ring
                  _ = algebraMap F E (a ^ 3 / b ^ 2) + algebraMap F E (a ^ 3 / b ^ 2) := by
                      rw [hfq_z_sol, hz]
                  _ = algebraMap F E (a ^ 3 / b ^ 2) * 2 := by ring
                  _ = 0 := by rw [h2E, mul_zero]
              linear_combination hsq
            rcases mul_eq_zero.mp hfac with h0 | h1
            · exfalso
              apply hz_not_F
              rw [← frobq_eq_self_iff F E z]
              calc frobq F E z = (frobq F E z + z) - z := by ring
                _ = 0 - z := by rw [h0]
                _ = z - z * 2 := by ring
                _ = z := by rw [h2E, mul_zero, sub_zero]
            · calc frobq F E z = (frobq F E z + z + 1) - (z + 1) := by ring
                _ = 0 - (z + 1) := by rw [h1]
                _ = (z + 1) - (z + 1) * 2 := by ring
                _ = z + 1 := by rw [h2E, mul_zero, sub_zero]
          dsimp only [t]
          rw [map_mul, frobq_algebraMap, hfq_z]
          ring
        have ht_norm : t ^ (qCard F + 1) = algebraMap F E (a ^ 3) := by
          calc t ^ (qCard F + 1) = t * frobq F E t := by rw [pow_succ', frobq_apply]
            _ = t * (t + algebraMap F E b) := by rw [hfq_t]
            _ = t ^ 2 + algebraMap F E b * t + algebraMap F E (a ^ 3) -
                algebraMap F E (a ^ 3) := by ring
            _ = 0 - algebraMap F E (a ^ 3) := by rw [ht_eq]
            _ = algebraMap F E (a ^ 3) - algebraMap F E (a ^ 3) * 2 := by ring
            _ = algebraMap F E (a ^ 3) := by rw [h2E, mul_zero, sub_zero]
        have hcop3 : Nat.Coprime 3 (qCard F + 1) := by
          rcases heven with ⟨k, hk⟩
          have hq_pow : qCard F = 2 ^ (k + k) := by
            rw [qCard_def, Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card, hk]
          have hmod3 : (qCard F + 1) % 3 = 2 := by
            rw [hq_pow, ← two_mul, pow_mul]
            have h4 : (2 ^ 2) % 3 = 1 := rfl
            calc ((2 ^ 2) ^ k + 1) % 3
                = (((2 ^ 2) % 3) ^ k % 3 + 1 % 3) % 3 := by rw [Nat.add_mod, Nat.pow_mod]
              _ = 2 := by rw [h4, one_pow]; norm_num
          rw [Nat.coprime_iff_gcd_eq_one]
          have hdvd : Nat.gcd 3 (qCard F + 1) ∣ 3 := Nat.gcd_dvd_left _ _
          have hdvd2 : Nat.gcd 3 (qCard F + 1) ∣ qCard F + 1 := Nat.gcd_dvd_right _ _
          have hle : Nat.gcd 3 (qCard F + 1) ≤ 3 := Nat.le_of_dvd (by omega) hdvd
          interval_cases h : Nat.gcd 3 (qCard F + 1)
          · omega
          · rfl
          · omega
          · omega
        let c : ℤ := Nat.gcdA 3 (qCard F + 1)
        let d : ℤ := Nat.gcdB 3 (qCard F + 1)
        have hbez : (3 : ℤ) * c + ((qCard F + 1 : ℕ) : ℤ) * d = 1 := by
          have := Nat.gcd_eq_gcd_ab 3 (qCard F + 1)
          rw [Nat.coprime_iff_gcd_eq_one.mp hcop3] at this
          exact this.symm
        let a_unit : Eˣ := Units.mk0 (algebraMap F E a)
          (fun h0 ↦ ha ((algebraMap F E).injective (by simpa using h0)))
        let t_unit : Eˣ := Units.mk0 t ht0
        let u_unit : Eˣ := t_unit ^ c * a_unit ^ d
        let u : E := (u_unit : E)
        have hu0 : u ≠ 0 := Units.ne_zero _
        have ha3_unit : a_unit ^ 3 = t_unit ^ (qCard F + 1) := by
          ext
          simp only [a_unit, t_unit, Units.val_pow_eq_pow_val, Units.val_mk0, ← map_pow]
          exact ht_norm.symm
        have hbez' : (3 : ℤ) * c + ((qCard F : ℤ) + 1) * d = 1 := by exact_mod_cast hbez
        have hu_pow_q : u_unit ^ (qCard F + 1) = a_unit := by
          calc u_unit ^ (qCard F + 1)
              = (t_unit ^ (qCard F + 1)) ^ c * (a_unit ^ (qCard F + 1)) ^ d := by
                dsimp only [u_unit]
                rw [mul_pow, zpow_pow_comm, zpow_pow_comm]
            _ = (a_unit ^ ((3 : ℕ) : ℤ)) ^ c * (a_unit ^ ((qCard F + 1 : ℕ) : ℤ)) ^ d := by
                simp only [zpow_natCast]
                rw [ha3_unit]
            _ = a_unit ^ (((3 : ℕ) : ℤ) * c + ((qCard F + 1 : ℕ) : ℤ) * d) := by
                rw [← zpow_mul, ← zpow_mul, ← zpow_add]
            _ = a_unit := by
                norm_num
                rw [hbez', zpow_one]
        have hu3 : u ^ 3 = t := by
          have hu_unit3 : u_unit ^ 3 = t_unit := by
            calc u_unit ^ 3
                = (t_unit ^ 3) ^ c * (a_unit ^ 3) ^ d := by
                  dsimp only [u_unit]
                  rw [mul_pow, zpow_pow_comm, zpow_pow_comm]
              _ = (t_unit ^ ((3 : ℕ) : ℤ)) ^ c * (t_unit ^ ((qCard F + 1 : ℕ) : ℤ)) ^ d := by
                  simp only [zpow_natCast, ha3_unit]
              _ = t_unit ^ (((3 : ℕ) : ℤ) * c + ((qCard F + 1 : ℕ) : ℤ) * d) := by
                  rw [← zpow_mul, ← zpow_mul, ← zpow_add]
              _ = t_unit := by
                  norm_num
                  rw [hbez', zpow_one]
          exact congr_arg Units.val hu_unit3
        have hu_norm : u * frobq F E u = algebraMap F E a := by
          have := congr_arg Units.val hu_pow_q
          simp only [a_unit, Units.val_pow_eq_pow_val, Units.val_mk0] at this
          rw [pow_succ', ← frobq_apply] at this
          exact this
        have haE0 : algebraMap F E a ≠ 0 :=
          fun h0 ↦ ha ((algebraMap F E).injective (by simpa using h0))
        let xE : E := u + algebraMap F E a / u
        have hxE_mem_F : xE ∈ Set.range (algebraMap F E) := by
          rw [← frobq_eq_self_iff F E]
          have hfq_u : frobq F E u = algebraMap F E a / u := by
            apply mul_left_cancel₀ hu0
            rw [mul_div_cancel₀ _ hu0]
            exact hu_norm
          dsimp only [xE]
          rw [map_add, map_div₀, frobq_algebraMap, hfq_u]
          field_simp [hu0, haE0]
          ring
        obtain ⟨x, hx⟩ := hxE_mem_F
        exfalso
        apply hno_root x
        apply (algebraMap F E).injective
        simp only [map_add, map_mul, map_pow, map_zero, hx]
        dsimp only [xE]
        rw [depressed_cubic_cardano_even hu0, show u ^ 6 = (u ^ 3) ^ 2 by ring, hu3, ← map_pow]
        exact div_eq_zero_iff.mpr (Or.inl ht_eq)
      · rw [htr1_odd hodd]
        by_contra hne1
        have htr_zero : Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = 0 := by
          generalize Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = t at hne1 ⊢
          fin_cases t
          · rfl
          · exact absurd rfl hne1
        obtain ⟨z, hz⟩ := (exists_sq_add_self_eq_iff F (a ^ 3 / b ^ 2)).mpr htr_zero
        let t : F := b * z
        have ht_eq : t ^ 2 + b * t + a ^ 3 = 0 := by
          dsimp only [t]
          field_simp [hb] at hz
          linear_combination hz + a ^ 3 * h2F
        have hcop3 : Nat.Coprime 3 (qCard F - 1) := by
          rcases hodd with ⟨k, hk⟩
          have hq_pow : qCard F = 2 ^ (2 * k + 1) := by
            rw [qCard_def, Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card, hk]
          have hpos_q : 1 ≤ qCard F := Fintype.card_pos
          have hmod3 : (qCard F - 1) % 3 = 1 := by
            have hq2 : qCard F = (2 ^ 2) ^ k * 2 := by rw [hq_pow, pow_succ, pow_mul]
            have h4 : (2 ^ 2) % 3 = 1 := rfl
            have hq_mod : qCard F % 3 = 2 := by
              rw [hq2, Nat.mul_mod, Nat.pow_mod, h4, one_pow]
              norm_num
            omega
          rw [Nat.coprime_iff_gcd_eq_one]
          have hdvd : Nat.gcd 3 (qCard F - 1) ∣ 3 := Nat.gcd_dvd_left _ _
          have hdvd2 : Nat.gcd 3 (qCard F - 1) ∣ qCard F - 1 := Nat.gcd_dvd_right _ _
          have hle : Nat.gcd 3 (qCard F - 1) ≤ 3 := Nat.le_of_dvd (by omega) hdvd
          interval_cases h : Nat.gcd 3 (qCard F - 1)
          · omega
          · rfl
          · omega
          · omega
        have hcube_surj : Function.Surjective (fun u : F ↦ u ^ 3) := by
          refine ((Fintype.bijective_iff_injective_and_card (fun u : F ↦ u ^ 3)).mpr ⟨?_, rfl⟩).2
          intro u₁ u₂ hu
          dsimp only at hu
          rcases eq_or_ne u₁ 0 with rfl | hu₁0
          · rw [zero_pow (by omega)] at hu
            exact (eq_zero_of_pow_eq_zero hu.symm).symm
          · rcases eq_or_ne u₂ 0 with rfl | hu₂0
            · rw [zero_pow (by omega)] at hu
              exact eq_zero_of_pow_eq_zero hu
            · let c : ℤ := Nat.gcdA 3 (qCard F - 1)
              let d : ℤ := Nat.gcdB 3 (qCard F - 1)
              have hbez : (3 : ℤ) * c + ((qCard F - 1 : ℕ) : ℤ) * d = 1 := by
                have := Nat.gcd_eq_gcd_ab 3 (qCard F - 1)
                rw [Nat.coprime_iff_gcd_eq_one.mp hcop3] at this
                exact this.symm
              have hu3_eq : (Units.mk0 u₁ hu₁0) ^ 3 = (Units.mk0 u₂ hu₂0) ^ 3 := by ext; exact hu
              have huq_eq : (Units.mk0 u₁ hu₁0) ^ (qCard F - 1) =
                  (Units.mk0 u₂ hu₂0) ^ (qCard F - 1) := by
                ext
                simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
                rw [FiniteField.pow_card_sub_one_eq_one u₁ hu₁0,
                  FiniteField.pow_card_sub_one_eq_one u₂ hu₂0]
              exact congr_arg Units.val (unit_pow_bezout hbez hu3_eq huq_eq)
        obtain ⟨u, hu⟩ := hcube_surj t
        dsimp only at hu
        have hu0 : u ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by omega)] at hu
          rw [← hu] at ht_eq
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            zero_add] at ht_eq
          exact pow_ne_zero 3 ha ht_eq
        exfalso
        apply hno_root (u + a / u)
        rw [depressed_cubic_cardano_even hu0, show u ^ 6 = (u ^ 3) ^ 2 by ring, hu]
        exact div_eq_zero_iff.mpr (Or.inl ht_eq)
    refine ⟨htr_eq, ?_, ?_⟩
    · intro heven t ht u hu
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega)] at hu
        rw [← hu] at ht
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add] at ht
        exact pow_ne_zero 3 ha ht
      apply hno_root (u + a / u)
      rw [depressed_cubic_cardano_even hu0, show u ^ 6 = (u ^ 3) ^ 2 by ring, hu]
      exact div_eq_zero_iff.mpr (Or.inl ht)
    · intro hodd t ht u hu
      have hu0 : u ≠ 0 := by
        intro h0
        rw [h0, zero_pow (by omega)] at hu
        rw [← hu, map_pow] at ht
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          zero_add] at ht
        exact pow_ne_zero 3 ha ((algebraMap F E).injective (by simpa using ht))
      have haE0 : algebraMap F E a ≠ 0 :=
        fun h0 ↦ ha ((algebraMap F E).injective (by simpa using h0))
      have hcop3 : Nat.Coprime 3 (qCard F - 1) := by
        rcases hodd with ⟨k, hk⟩
        have hq_pow : qCard F = 2 ^ (2 * k + 1) := by
          rw [qCard_def, Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card, hk]
        have hpos_q : 1 ≤ qCard F := Fintype.card_pos
        have hmod3 : (qCard F - 1) % 3 = 1 := by
          have hq2 : qCard F = (2 ^ 2) ^ k * 2 := by rw [hq_pow, pow_succ, pow_mul]
          have h4 : (2 ^ 2) % 3 = 1 := rfl
          have hq_mod : qCard F % 3 = 2 := by
            rw [hq2, Nat.mul_mod, Nat.pow_mod, h4, one_pow]
            norm_num
          omega
        rw [Nat.coprime_iff_gcd_eq_one]
        have hdvd : Nat.gcd 3 (qCard F - 1) ∣ 3 := Nat.gcd_dvd_left _ _
        have hdvd2 : Nat.gcd 3 (qCard F - 1) ∣ qCard F - 1 := Nat.gcd_dvd_right _ _
        have hle : Nat.gcd 3 (qCard F - 1) ≤ 3 := Nat.le_of_dvd (by omega) hdvd
        interval_cases h : Nat.gcd 3 (qCard F - 1)
        · omega
        · rfl
        · omega
        · omega
      have hnorm_cub : (u * frobq F E u) ^ 3 = (algebraMap F E a) ^ 3 := by
        have hfq_t : frobq F E t = t + algebraMap F E b := by
          have ht_not_F : t ∉ Set.range (algebraMap F E) := by
            rintro ⟨tf, htf⟩
            have htf_eq : tf ^ 2 + b * tf + a ^ 3 = 0 :=
              (algebraMap F E).injective (by simpa [map_add, map_mul, map_pow, htf] using ht)
            have htr0 : Algebra.trace (ZMod 2) F (a ^ 3 / b ^ 2) = 0 := by
              refine (exists_sq_add_self_eq_iff F (a ^ 3 / b ^ 2)).mp ⟨tf / b, ?_⟩
              field_simp [hb]
              linear_combination htf_eq - a ^ 3 * h2F
            rw [htr0, htr1_odd hodd] at htr_eq
            exact zero_ne_one htr_eq
          have hfq_sol : (frobq F E t) ^ 2 + algebraMap F E b * frobq F E t +
              algebraMap F E (a ^ 3) = 0 := by
            have h1 := congr_arg (frobq F E) ht
            simp only [map_add, map_mul, map_pow, map_zero, frobq_algebraMap] at h1
            simpa [map_pow] using h1
          have hfac : (frobq F E t + t) * (frobq F E t + t + algebraMap F E b) = 0 := by
            calc (frobq F E t + t) * (frobq F E t + t + algebraMap F E b)
                = ((frobq F E t) ^ 2 + algebraMap F E b * frobq F E t +
                    algebraMap F E (a ^ 3)) -
                  (t ^ 2 + algebraMap F E b * t + algebraMap F E (a ^ 3)) +
                  (frobq F E t + t + algebraMap F E b) * t * 2 := by ring
              _ = 0 := by rw [hfq_sol, ht, h2E]; ring
          rcases mul_eq_zero.mp hfac with h0 | h1
          · exfalso
            apply ht_not_F
            rw [← frobq_eq_self_iff F E t]
            calc frobq F E t = (frobq F E t + t) - t := by ring
              _ = 0 - t := by rw [h0]
              _ = t - t * 2 := by ring
              _ = t := by rw [h2E, mul_zero, sub_zero]
          · calc frobq F E t = (frobq F E t + t + algebraMap F E b) -
                (t + algebraMap F E b) := by ring
              _ = 0 - (t + algebraMap F E b) := by rw [h1]
              _ = (t + algebraMap F E b) - (t + algebraMap F E b) * 2 := by ring
              _ = t + algebraMap F E b := by rw [h2E, mul_zero, sub_zero]
        calc (u * frobq F E u) ^ 3 = u ^ 3 * frobq F E (u ^ 3) := by rw [mul_pow, map_pow]
          _ = t * frobq F E t := by rw [hu]
          _ = t * (t + algebraMap F E b) := by rw [hfq_t]
          _ = t ^ 2 + algebraMap F E b * t + algebraMap F E (a ^ 3) -
              algebraMap F E (a ^ 3) := by ring
          _ = 0 - algebraMap F E (a ^ 3) := by rw [ht]
          _ = algebraMap F E (a ^ 3) - algebraMap F E (a ^ 3) * 2 := by ring
          _ = (algebraMap F E a) ^ 3 := by rw [h2E, mul_zero, sub_zero, map_pow]
      have hu_norm : u * frobq F E u = algebraMap F E a := by
        have hmem_F : u * frobq F E u ∈ Set.range (algebraMap F E) := by
          rw [← frobq_eq_self_iff F E]
          rw [map_mul, frobq_frobq F E hdeg u, mul_comm]
        obtain ⟨n, hn⟩ := hmem_F
        have hn3 : n ^ 3 = a ^ 3 :=
          (algebraMap F E).injective (by simpa [map_pow, hn] using hnorm_cub)
        have hn_eq_a : n = a := by
          rcases eq_or_ne n 0 with rfl | hn0
          · rw [zero_pow (by omega)] at hn3
            exact absurd (eq_zero_of_pow_eq_zero hn3.symm) ha
          · let c : ℤ := Nat.gcdA 3 (qCard F - 1)
            let d : ℤ := Nat.gcdB 3 (qCard F - 1)
            have hbez : (3 : ℤ) * c + ((qCard F - 1 : ℕ) : ℤ) * d = 1 := by
              have := Nat.gcd_eq_gcd_ab 3 (qCard F - 1)
              rw [Nat.coprime_iff_gcd_eq_one.mp hcop3] at this
              exact this.symm
            have ha0 : a ≠ 0 := ha
            have hn3_u : (Units.mk0 n hn0) ^ 3 = (Units.mk0 a ha0) ^ 3 := by ext; exact hn3
            have hnq_u : (Units.mk0 n hn0) ^ (qCard F - 1) =
                (Units.mk0 a ha0) ^ (qCard F - 1) := by
              ext
              simp only [Units.val_pow_eq_pow_val, Units.val_mk0]
              rw [FiniteField.pow_card_sub_one_eq_one n hn0,
                FiniteField.pow_card_sub_one_eq_one a ha0]
            exact congr_arg Units.val (unit_pow_bezout hbez hn3_u hnq_u)
        rw [← hn, hn_eq_a]
      let xE : E := u + algebraMap F E a / u
      have hxE_mem_F : xE ∈ Set.range (algebraMap F E) := by
        rw [← frobq_eq_self_iff F E]
        have hfq_u : frobq F E u = algebraMap F E a / u := by
          apply mul_left_cancel₀ hu0
          rw [mul_div_cancel₀ _ hu0]
          exact hu_norm
        dsimp only [xE]
        rw [map_add, map_div₀, frobq_algebraMap, hfq_u]
        field_simp [hu0, haE0]
        ring
      obtain ⟨x, hx⟩ := hxE_mem_F
      apply hno_root x
      apply (algebraMap F E).injective
      simp only [map_add, map_mul, map_pow, map_zero, hx]
      dsimp only [xE]
      rw [depressed_cubic_cardano_even hu0, show u ^ 6 = (u ^ 3) ^ 2 by ring, hu, ← map_pow]
      exact div_eq_zero_iff.mpr (Or.inl ht)
  · rintro ⟨htr_eq, heven_imp, hodd_imp⟩ x hx
    rcases hsol_from_root x hx with ⟨htr0, t, u, ht, hu⟩ | ⟨htr1_ab, t, u, ht, hu⟩
    · rcases Nat.even_or_odd (Module.finrank (ZMod 2) F) with heven | hodd
      · exact heven_imp heven t ht u hu
      · rw [htr0, htr1_odd hodd] at htr_eq
        exact zero_ne_one htr_eq
    · rcases Nat.even_or_odd (Module.finrank (ZMod 2) F) with heven | hodd
      · rw [htr1_ab, htr1_even heven] at htr_eq
        exact one_ne_zero htr_eq
      · exact hodd_imp hodd t ht u hu

end DepressedCubicEven

end Papers.arxiv_2404_00927
