module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, "Generalized
   Cayley graphs and perfect code", arXiv:2401.11180, https://arxiv.org/abs/2401.11180. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeneralizedCayley
public import PaperLib.GroupTheory.FixedSubgroup.SubgroupTransfer
public import Papers.arxiv_2401_11180.SubsetPerfectCode
import Mathlib.GroupTheory.OrderOfElement

/-!
# Abelian Subgroup Perfect Codes and Subgroup Restrictions

Formalization of Section 2 (abelian subgroup perfect codes and restriction to invariant
subgroups and normalizers) of Liao Qianfen and Liu Weijun, *Generalized Cayley graphs and
perfect code* (`arXiv:2401.11180`), over canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers.

## Main declarations

- **Abelian omega subgroup and necessity**:
  `Papers.«arxiv-2401.11180».omegaSubgroup`,
  `Papers.«arxiv-2401.11180».omegaSet_subset_antiFixedSet`,
  `Papers.«arxiv-2401.11180».eq_omegaSet_of_subset_omegaSet_of_isSubgroupPerfectCode`.
- **Abelian subgroup perfect code characterizations**:
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_iff_of_commGroup`,
  `Papers.«arxiv-2401.11180».forall_mul_apply_eq_one_of_eq_omegaSet_of_odd`,
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_of_eq_omegaSet_of_odd`,
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_iff_eq_omegaSet_of_odd`,
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_iff_eq_omegaSet_and_forall`,
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_one_of_odd`,
  `Papers.«arxiv-2401.11180».subset_omegaSet_mulEquivInv_of_odd`,
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_mulEquivInv_iff_of_odd`.
- **Restriction to `α`-invariant subgroups and normalizers**:
  `Papers.«arxiv-2401.11180».restrictAutOfMapEq`,
  `Papers.«arxiv-2401.11180».map_subgroup_eq_of_isSubgroupPerfectCode`,
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_subgroupOf`,
  `Papers.«arxiv-2401.11180».normalizer_map_eq_of_map_eq`,
  `Papers.«arxiv-2401.11180».isSubgroupPerfectCode_subgroupOf_normalizer`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.11180`, skipping
`%`-commented draft blocks at lines 350–383 and 437–459):
- Proposition 2.16 (`\label{pro2}`, `main.tex:386-408`):
  `eq_omegaSet_of_subset_omegaSet_of_isSubgroupPerfectCode`,
  `isSubgroupPerfectCode_iff_eq_omegaSet_of_odd`.
- Theorem 2.17 (`\label{thm3}`, `main.tex:410-435`): `isSubgroupPerfectCode_iff_of_commGroup`.
- Remark 2.18 (`main.tex:461-468`): `forall_mul_apply_eq_one_of_eq_omegaSet_of_odd`,
  `isSubgroupPerfectCode_of_eq_omegaSet_of_odd`, and deduction of
  `isSubgroupPerfectCode_iff_eq_omegaSet_of_odd` from `isSubgroupPerfectCode_iff_of_commGroup`.
- Corollary 2.19 (`\label{cor2}`, `main.tex:474-477`):
  `isSubgroupPerfectCode_iff_eq_omegaSet_and_forall`.
- Corollary 2.20 (`\label{cor4}`, `main.tex:480-489`):
  `isSubgroupPerfectCode_one_of_odd`, `subset_omegaSet_mulEquivInv_of_odd`,
  `isSubgroupPerfectCode_mulEquivInv_iff_of_odd`.
- Proposition 2.21 (`\label{pro5}`, `main.tex:491-501`) and Corollary 2.22 (`main.tex:503-509`):
  `restrictAutOfMapEq`, `isSubgroupPerfectCode_subgroupOf`, `normalizer_map_eq_of_map_eq`,
  `isSubgroupPerfectCode_subgroupOf_normalizer`.

## Formalization notes

- The abelian characterization (`isSubgroupPerfectCode_iff_of_commGroup`), odd-order omega-set
  characterization, and restriction theorems (`isSubgroupPerfectCode_subgroupOf`,
  `isSubgroupPerfectCode_subgroupOf_normalizer`) hold without finiteness of `G` (`[Finite G]`
  is omitted).
- In `main.tex:474-477`, the characteristic hypothesis on `H` is redundant because
  `H.map (α : G →* G) = H` follows automatically in both directions;
  `isSubgroupPerfectCode_iff_eq_omegaSet_and_forall` omits it.
- In `main.tex:483,488`, `\omega_\alpha(G)` is a typo for `\omega_\iota(G)`;
  `isSubgroupPerfectCode_mulEquivInv_iff_of_odd` states `MulAut.omegaSet (MulEquiv.inv G)`.
- In `main.tex:500`, `\{e\}\cap S_1` is a typo for `\{e\}\cup S_1`; the proof of
  `isSubgroupPerfectCode_subgroupOf` uses `insert 1 S₁`.
-/

public section

namespace Papers.arxiv_2401_11180

/-! ### 1. Abelian Omega Subgroup and Necessity -/

section OmegaSubgroup

/-- In an abelian group `G`, `MulAut.omegaSet α` is closed under multiplication. -/
theorem mul_mem_omegaSet {G : Type*} [CommGroup G] (α : MulAut G) {x y : G}
    (hx : x ∈ MulAut.omegaSet α) (hy : y ∈ MulAut.omegaSet α) :
    x * y ∈ MulAut.omegaSet α := by
  rcases hx with ⟨g, rfl⟩
  rcases hy with ⟨h, rfl⟩
  refine ⟨g * h, ?_⟩
  rw [map_mul, mul_inv]
  ac_rfl

/-- In an abelian group `G`, `MulAut.omegaSet α` is closed under inversion. -/
theorem inv_mem_omegaSet {G : Type*} [CommGroup G] (α : MulAut G) {x : G}
    (hx : x ∈ MulAut.omegaSet α) :
    x⁻¹ ∈ MulAut.omegaSet α := by
  rcases hx with ⟨g, rfl⟩
  refine ⟨g⁻¹, ?_⟩
  rw [map_inv, inv_inv, mul_inv_rev, inv_inv, mul_comm]

/-- In an abelian group `G`, `MulAut.omegaSet α` is a subgroup of `G`. -/
def omegaSubgroup {G : Type*} [CommGroup G] (α : MulAut G) : Subgroup G where
  carrier := MulAut.omegaSet α
  one_mem' := MulAut.one_mem_omegaSet α
  mul_mem' hx hy := mul_mem_omegaSet α hx hy
  inv_mem' hx := inv_mem_omegaSet α hx

@[simp, grind =]
theorem mem_omegaSubgroup_iff {G : Type*} [CommGroup G] {α : MulAut G} {x : G} :
    x ∈ omegaSubgroup α ↔ x ∈ MulAut.omegaSet α :=
  Iff.rfl

@[simp, grind =]
theorem coe_omegaSubgroup {G : Type*} [CommGroup G] (α : MulAut G) :
    (omegaSubgroup α : Set G) = MulAut.omegaSet α :=
  Set.ext fun _ ↦ mem_omegaSubgroup_iff

/-- Definitional unfolding of `omegaSubgroup`. -/
theorem omegaSubgroup_def {G : Type*} [CommGroup G] (α : MulAut G) :
    omegaSubgroup α =
      { carrier := MulAut.omegaSet α
        one_mem' := MulAut.one_mem_omegaSet α
        mul_mem' := fun hx hy ↦ mul_mem_omegaSet α hx hy
        inv_mem' := fun hx ↦ inv_mem_omegaSet α hx } :=
  Subgroup.ext fun _ ↦ mem_omegaSubgroup_iff

/-- When `α ^ 2 = 1`, every element of `MulAut.omegaSet α` lies in `MulAut.antiFixedSet α`. -/
theorem omegaSet_subset_antiFixedSet {G : Type*} [Group G] {α : MulAut G} (hα : α ^ 2 = 1) :
    MulAut.omegaSet α ⊆ MulAut.antiFixedSet α := by
  rintro _ ⟨g, rfl⟩
  rw [MulAut.mem_antiFixedSet_iff, map_mul, map_inv, MulAut.apply_apply_of_sq_eq_one hα,
    mul_inv_rev, inv_inv]

/-- In an arbitrary abelian group `G`, if `(H : Set G) ⊆ MulAut.omegaSet α` and `H` is a subgroup
perfect code with respect to an involution `α`, then `(H : Set G) = MulAut.omegaSet α`: any
`g ∈ ω_α(G) \ H` would force the whole coset `H * {g}` (and hence the unique representative `s ∈ S`
representing `g`) into `ω_α(G)`. -/
theorem eq_omegaSet_of_subset_omegaSet_of_isSubgroupPerfectCode {G : Type*} [CommGroup G]
    {α : MulAut G} (hα : α ^ 2 = 1) {H : Subgroup G}
    (hHsub : (H : Set G) ⊆ MulAut.omegaSet α) (hcode : IsSubgroupPerfectCode α H) :
    (H : Set G) = MulAut.omegaSet α := by
  refine Set.Subset.antisymm hHsub fun g hg ↦ ?_
  by_contra hgH
  obtain ⟨S, hs, hH⟩ := isSubgroupPerfectCode_iff.mp hcode
  obtain ⟨-, hcomp⟩ := (isPerfectCode_subgroup_iff hα hs H).mp hH
  obtain ⟨⟨s, hs_ins⟩, hgs, -⟩ := Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hcomp g
  have hsS : s ∈ S := by
    rcases hs_ins with rfl | hs_mem
    · exact False.elim (hgH (by simpa using hgs))
    · exact hs_mem
  have hgs_omega : g * s⁻¹ ∈ omegaSubgroup α := mem_omegaSubgroup_iff.mpr (hHsub hgs)
  have hg_omega : g ∈ omegaSubgroup α := mem_omegaSubgroup_iff.mpr hg
  have hs_omega : s ∈ omegaSubgroup α := by
    have hmul : (g * s⁻¹)⁻¹ * g ∈ omegaSubgroup α :=
      (omegaSubgroup α).mul_mem ((omegaSubgroup α).inv_mem hgs_omega) hg_omega
    simpa [mul_inv_rev, mul_assoc] using hmul
  exact hs.notMem_omegaSet hsS (mem_omegaSubgroup_iff.mp hs_omega)

end OmegaSubgroup

/-! ### 2. Abelian Subgroup Perfect Code Characterization and Corollaries -/

section AbelianCharacterizations

private lemma exists_sq_eq_of_odd_card {H : Type*} [Group H] (hHodd : Odd (Nat.card H)) (x : H) :
    ∃ u : H, u ^ 2 = x := by
  obtain ⟨k, hk⟩ := hHodd
  have hxpow : x ^ Nat.card H = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard x)
  refine ⟨x ^ (k + 1), ?_⟩
  calc
    (x ^ (k + 1)) ^ 2 = x ^ (2 * k + 1 + 1) := by rw [← pow_mul]; ring_nf
    _ = x ^ Nat.card H * x := by rw [hk, pow_succ]
    _ = x := by rw [hxpow, one_mul]

private lemma eq_one_of_sq_eq_one_of_odd_card {H : Type*} [Group H] (hHodd : Odd (Nat.card H))
    {x : H} (hx : x ^ 2 = 1) : x = 1 := by
  obtain ⟨k, hk⟩ := hHodd
  have hxpow : x ^ Nat.card H = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_natCard x)
  calc
    x = (x ^ 2) ^ k * x := by rw [hx, one_pow, one_mul]
    _ = x ^ (2 * k + 1) := by rw [← pow_mul, ← pow_succ, mul_comm 2 k]
    _ = 1 := by rw [← hk, hxpow]

/-- Characterization of subgroup perfect codes in an arbitrary abelian group `G` with respect to an
involutory automorphism `α`: `H` is a subgroup perfect code with respect to `α` iff `α(H) = H` and
every `g ∉ H` with `α g * g ∈ H` admits a coset translate `h * g ∈ Ω_α(G)` (`h ∈ H`). -/
theorem isSubgroupPerfectCode_iff_of_commGroup {G : Type*} [CommGroup G]
    {α : MulAut G} (hα : α ^ 2 = 1) (H : Subgroup G) :
    IsSubgroupPerfectCode α H ↔
      H.map (α : G →* G) = H ∧
        ∀ g : G, g ∉ H → α g * g ∈ H →
          ∃ h ∈ H, h * g ∈ MulAut.genCayleyInvolutiveSet α := by
  classical
  constructor
  · intro hcode
    obtain ⟨S, hs, hH⟩ := isSubgroupPerfectCode_iff.mp hcode
    obtain ⟨hmap, hcomp⟩ := (isPerfectCode_subgroup_iff hα hs H).mp hH
    refine ⟨hmap, fun g hgH hαgg ↦ ?_⟩
    obtain ⟨⟨s, hs_ins⟩, hgs, huniq⟩ :=
      Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hcomp g
    have hsS : s ∈ S := by
      rcases hs_ins with rfl | hs_mem
      · exact False.elim (hgH (by simpa using hgs))
      · exact hs_mem
    have hsg : s * g⁻¹ ∈ H := by
      simpa [mul_inv_rev] using H.inv_mem hgs
    have hαs_mem : (α s)⁻¹ ∈ insert (1 : G) S :=
      Set.mem_insert_of_mem 1 (hs.inv_apply_mem hsS)
    have hαs_coset : g * ((α s)⁻¹)⁻¹ ∈ H := by
      have hα_sg : α (s * g⁻¹) ∈ H := hmap ▸ Subgroup.mem_map_of_mem (α : G →* G) hsg
      have heq : g * ((α s)⁻¹)⁻¹ = (α g * g) * α (s * g⁻¹) := by
        calc
          g * ((α s)⁻¹)⁻¹ = (α g * (α g)⁻¹) * (g * α s) := by simp
          _ = (α g * g) * (α s * (α g)⁻¹) := by ac_rfl
          _ = (α g * g) * α (s * g⁻¹) := by rw [map_mul, map_inv]
      rw [heq]
      exact H.mul_mem hαgg hα_sg
    have hs_eq : (⟨(α s)⁻¹, hαs_mem⟩ : (insert (1 : G) S : Set G)) = ⟨s, hs_ins⟩ :=
      huniq ⟨(α s)⁻¹, hαs_mem⟩ hαs_coset
    have hanti : α s = s⁻¹ := by
      have hval : (α s)⁻¹ = s := congrArg Subtype.val hs_eq
      calc
        α s = ((α s)⁻¹)⁻¹ := (inv_inv _).symm
        _ = s⁻¹ := congrArg Inv.inv hval
    refine ⟨s * g⁻¹, hsg, ?_⟩
    rw [mul_assoc, inv_mul_cancel, mul_one]
    exact ⟨hanti, hs.notMem_omegaSet hsS⟩
  · rintro ⟨hmap, hinv⟩
    let φ : G →* (G ⧸ H) :=
      (QuotientGroup.mk' H).comp ((MulEquiv.inv G : G ≃* G).toMonoidHom.comp (α : G →* G))
    have hker : H ≤ φ.ker := by
      intro h hh
      rw [MonoidHom.mem_ker]
      change QuotientGroup.mk (α h)⁻¹ = (1 : G ⧸ H)
      rw [QuotientGroup.eq_one_iff]
      exact H.inv_mem (hmap ▸ Subgroup.mem_map_of_mem (α : G →* G) hh)
    let τ : (G ⧸ H) →* (G ⧸ H) := QuotientGroup.lift H φ hker
    have hτ_mk : ∀ g : G, τ (QuotientGroup.mk g) = QuotientGroup.mk (α g)⁻¹ := fun g ↦
      QuotientGroup.lift_mk H hker g
    have hτ_inv : ∀ C : G ⧸ H, τ (τ C) = C := fun C ↦ by
      induction C using QuotientGroup.induction_on with
      | H g =>
        rw [hτ_mk, hτ_mk, map_inv, MulAut.apply_apply_of_sq_eq_one hα, inv_inv]
    have hτ_eq_one_iff : ∀ C : G ⧸ H, τ C = 1 ↔ C = 1 := fun C ↦
      ⟨fun h ↦ by rw [← hτ_inv C, h, map_one], fun h ↦ by rw [h, map_one]⟩
    let orbSetoid : Setoid (G ⧸ H) :=
      { r := fun C₁ C₂ ↦ C₂ = C₁ ∨ C₂ = τ C₁
        iseqv :=
          { refl := fun _ ↦ Or.inl rfl
            symm := fun {_ _} h ↦ h.elim (fun h1 ↦ Or.inl h1.symm)
              (fun h2 ↦ Or.inr (by rw [h2, hτ_inv]))
            trans := fun {C₁ _ _} h12 h23 ↦ by
              rcases h12 with rfl | rfl <;> rcases h23 with rfl | rfl
              · exact Or.inl rfl
              · exact Or.inr rfl
              · exact Or.inr rfl
              · exact Or.inl (hτ_inv C₁) } }
    let π : G ⧸ H → Quotient orbSetoid := Quotient.mk orbSetoid
    have hπ_τ : ∀ C : G ⧸ H, π (τ C) = π C := fun C ↦
      (Quotient.sound (Or.inr rfl : orbSetoid.r C (τ C))).symm
    let fixedRep (C : G ⧸ H) : G :=
      if h : C ≠ 1 ∧ τ C = C then
        have hgH : C.out ∉ H := fun hmem ↦ h.1 (by
          rw [← QuotientGroup.out_eq' C, QuotientGroup.eq_one_iff]; exact hmem)
        have hαgg : α C.out * C.out ∈ H := by
          have hmk : (QuotientGroup.mk (α C.out)⁻¹ : G ⧸ H) = QuotientGroup.mk C.out := by
            rw [← hτ_mk, QuotientGroup.out_eq', h.2]
          have hmem := QuotientGroup.eq.mp hmk
          rwa [inv_inv] at hmem
        Classical.choose (hinv C.out hgH hαgg) * C.out
      else 1
    have hfixedRep_spec : ∀ C : G ⧸ H, C ≠ 1 → τ C = C →
        QuotientGroup.mk (fixedRep C) = C ∧ fixedRep C ∈ MulAut.genCayleyInvolutiveSet α := by
      intro C hC hτ
      have hcond : C ≠ 1 ∧ τ C = C := ⟨hC, hτ⟩
      have hgH : C.out ∉ H := fun hmem ↦ hC (by
        rw [← QuotientGroup.out_eq' C, QuotientGroup.eq_one_iff]; exact hmem)
      have hαgg : α C.out * C.out ∈ H := by
        have hmk : (QuotientGroup.mk (α C.out)⁻¹ : G ⧸ H) = QuotientGroup.mk C.out := by
          rw [← hτ_mk, QuotientGroup.out_eq', hτ]
        have hmem := QuotientGroup.eq.mp hmk
        rwa [inv_inv] at hmem
      obtain ⟨hh, hω⟩ := Classical.choose_spec (hinv C.out hgH hαgg)
      have hval : fixedRep C = Classical.choose (hinv C.out hgH hαgg) * C.out := by
        simp [fixedRep, hcond]
      refine ⟨?_, by rwa [hval]⟩
      rw [hval, QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr hh, one_mul,
        QuotientGroup.out_eq']
    let cosetRep (C : G ⧸ H) : G :=
      if C = 1 then 1
      else if τ C = C then fixedRep C
      else
        let C₀ : G ⧸ H := (π C).out
        if C = C₀ then C₀.out else (α C₀.out)⁻¹
    have hmk_rep : ∀ C : G ⧸ H, QuotientGroup.mk (cosetRep C) = C := by
      intro C
      by_cases hC : C = 1
      · simp [cosetRep, hC]
      · by_cases hτ : τ C = C
        · simp only [cosetRep, hC, hτ, ↓reduceIte]
          exact (hfixedRep_spec C hC hτ).1
        · let C₀ : G ⧸ H := (π C).out
          have hrel : orbSetoid.r C₀ C := Quotient.exact (Quotient.out_eq' (π C))
          simp only [cosetRep, hC, hτ, ↓reduceIte]
          change QuotientGroup.mk (if C = C₀ then C₀.out else (α C₀.out)⁻¹) = C
          by_cases hCC₀ : C = C₀
          · simp only [hCC₀, ↓reduceIte, QuotientGroup.out_eq']
          · have hC₀_eq : C = τ C₀ := hrel.resolve_left hCC₀
            have hτC₀ : τ C₀ = C := hC₀_eq.symm
            simp only [hCC₀, ↓reduceIte, ← hτ_mk, QuotientGroup.out_eq', hτC₀]
    let S : Set G := cosetRep '' {C : G ⧸ H | C ≠ 1}
    have hS_disj : Disjoint S (MulAut.omegaSet α) := by
      rw [Set.disjoint_left]
      rintro _ ⟨C, hC, rfl⟩ hω
      have hC' : C ≠ 1 := hC
      by_cases hτ : τ C = C
      · simp only [cosetRep, hC', hτ, ↓reduceIte] at hω
        exact (hfixedRep_spec C hC' hτ).2.2 hω
      · let C₀ : G ⧸ H := (π C).out
        have hrel : orbSetoid.r C₀ C := Quotient.exact (Quotient.out_eq' (π C))
        have hτC₀_ne : τ C₀ ≠ C₀ := by
          intro heq
          rcases hrel with h1 | h1
          · exact hτ (by rw [h1, heq])
          · exact hτ (by rw [h1, hτ_inv, heq])
        have hC₀_not_omega : C₀.out ∉ MulAut.omegaSet α := by
          intro hω₀
          have hanti : α C₀.out = (C₀.out)⁻¹ :=
            MulAut.mem_antiFixedSet_iff.mp (omegaSet_subset_antiFixedSet hα hω₀)
          apply hτC₀_ne
          rw [← QuotientGroup.out_eq' C₀, hτ_mk, hanti, inv_inv]
        simp only [cosetRep, hC', hτ, ↓reduceIte] at hω
        change (if C = C₀ then C₀.out else (α C₀.out)⁻¹) ∈ MulAut.omegaSet α at hω
        by_cases hCC₀ : C = C₀
        · simp only [hCC₀, ↓reduceIte] at hω
          exact hC₀_not_omega hω
        · simp only [hCC₀, ↓reduceIte] at hω
          rw [MulAut.inv_mem_omegaSet_iff_of_sq_eq_one hα,
            MulAut.apply_mem_omegaSet_iff_of_sq_eq_one hα] at hω
          exact hC₀_not_omega hω
    have hS_closed : ∀ x ∈ S, (α x)⁻¹ ∈ S := by
      rintro _ ⟨C, hC, rfl⟩
      have hC' : C ≠ 1 := hC
      have hτC_ne : τ C ≠ 1 := (hτ_eq_one_iff C).not.mpr hC'
      refine ⟨τ C, hτC_ne, ?_⟩
      by_cases hτ : τ C = C
      · have hanti : α (fixedRep C) = (fixedRep C)⁻¹ :=
          (hfixedRep_spec C hC' hτ).2.1
        simp only [cosetRep, hC', hτ, ↓reduceIte, hanti, inv_inv]
      · have hττ : τ (τ C) ≠ τ C := by rw [hτ_inv]; exact Ne.symm hτ
        let C₀ : G ⧸ H := (π C).out
        have hC₀_eq : (π (τ C)).out = C₀ := by rw [hπ_τ C]
        have hrel : orbSetoid.r C₀ C := Quotient.exact (Quotient.out_eq' (π C))
        have hτC₀_ne : τ C₀ ≠ C₀ := by
          intro heq
          rcases hrel with h1 | h1
          · exact hτ (by rw [h1, heq])
          · exact hτ (by rw [h1, hτ_inv, heq])
        simp only [cosetRep, hC', hτ, hτC_ne, hττ, ↓reduceIte]
        change (if τ C = (π (τ C)).out then (π (τ C)).out.out else (α (π (τ C)).out.out)⁻¹) =
          (α (if C = C₀ then C₀.out else (α C₀.out)⁻¹))⁻¹
        rw [hC₀_eq]
        by_cases hCC₀ : C = C₀
        · simp only [hCC₀, hτC₀_ne, ↓reduceIte]
        · have hC₀_eq_τ : C = τ C₀ := hrel.resolve_left hCC₀
          have hτ_eq : τ C = C₀ := by rw [hC₀_eq_τ, hτ_inv]
          simp only [hCC₀, hτ_eq, ↓reduceIte, map_inv,
            MulAut.apply_apply_of_sq_eq_one hα, inv_inv]
    have hs : MulAut.IsGenCayleySubset α S :=
      (MulAut.isGenCayleySubset_iff_of_sq_eq_one hα S).mpr ⟨hS_disj, hS_closed⟩
    have hrange : insert (1 : G) S = Set.range cosetRep := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, S]
      constructor
      · rintro (rfl | ⟨C, _, rfl⟩)
        · exact ⟨1, by simp [cosetRep]⟩
        · exact ⟨C, rfl⟩
      · rintro ⟨C, rfl⟩
        by_cases hC : C = 1
        · exact Or.inl (by simp [cosetRep, hC])
        · exact Or.inr ⟨C, hC, rfl⟩
    have hcomp : Subgroup.IsComplement (H : Set G) (insert 1 S) := by
      rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
      intro g
      have hg_ins : cosetRep (QuotientGroup.mk g) ∈ insert (1 : G) S := by
        rw [hrange]; exact Set.mem_range_self _
      refine ⟨⟨cosetRep (QuotientGroup.mk g), hg_ins⟩, ?_, ?_⟩
      · have hmk : QuotientGroup.mk (cosetRep (QuotientGroup.mk g)) = QuotientGroup.mk g :=
          hmk_rep _
        rw [QuotientGroup.eq] at hmk
        simpa [mul_comm] using hmk
      · rintro ⟨t, ht⟩ hgt
        rw [hrange] at ht
        rcases ht with ⟨C, rfl⟩
        have hmk : (QuotientGroup.mk (cosetRep C) : G ⧸ H) = QuotientGroup.mk g := by
          rw [QuotientGroup.eq]
          simpa [mul_comm] using hgt
        rw [hmk_rep] at hmk
        exact Subtype.ext (congrArg cosetRep hmk)
    exact isSubgroupPerfectCode_iff.mpr
      ⟨S, hs, (isPerfectCode_subgroup_iff hα hs H).mpr ⟨hmap, hcomp⟩⟩

/-- If `H` is an odd-order subgroup of an abelian group `G` with `(H : Set G) = MulAut.omegaSet α`
(`α ^ 2 = 1`), then any `g : G` satisfying `α g * g ∈ H` already satisfies `α g * g = 1`. -/
theorem forall_mul_apply_eq_one_of_eq_omegaSet_of_odd {G : Type*} [CommGroup G]
    {α : MulAut G} (hα : α ^ 2 = 1) {H : Subgroup G} (hHodd : Odd (Nat.card H))
    (hHeq : (H : Set G) = MulAut.omegaSet α) {g : G} (hg : α g * g ∈ H) :
    α g * g = 1 := by
  have hω : α g * g ∈ MulAut.omegaSet α := hHeq ▸ hg
  have hanti : α (α g * g) = (α g * g)⁻¹ :=
    MulAut.mem_antiFixedSet_iff.mp (omegaSet_subset_antiFixedSet hα hω)
  have hfix : α (α g * g) = α g * g := by
    rw [map_mul, MulAut.apply_apply_of_sq_eq_one hα, mul_comm]
  have hsq : (⟨α g * g, hg⟩ : H) ^ 2 = 1 := by
    ext
    change (α g * g) ^ 2 = 1
    calc
      (α g * g) ^ 2 = (α g * g) * α (α g * g) := by rw [sq, hfix]
      _ = (α g * g) * (α g * g)⁻¹ := by rw [hanti]
      _ = 1 := mul_inv_cancel _
  exact congrArg Subtype.val (eq_one_of_sq_eq_one_of_odd_card hHodd hsq)

/-- If `H` is an odd-order subgroup of an abelian group `G` satisfying
`(H : Set G) = MulAut.omegaSet α` (`α ^ 2 = 1`), then `H` is a subgroup perfect code with respect
to `α`. -/
theorem isSubgroupPerfectCode_of_eq_omegaSet_of_odd {G : Type*} [CommGroup G]
    {α : MulAut G} (hα : α ^ 2 = 1) {H : Subgroup G} (hHodd : Odd (Nat.card H))
    (hHeq : (H : Set G) = MulAut.omegaSet α) :
    IsSubgroupPerfectCode α H := by
  rw [isSubgroupPerfectCode_iff_of_commGroup hα H]
  refine ⟨?_, fun g hgH hαgg ↦ ⟨1, H.one_mem, ?_⟩⟩
  · apply SetLike.coe_injective
    rw [Subgroup.coe_map]
    change (α : G → G) '' (H : Set G) = (H : Set G)
    rw [hHeq, MulAut.image_omegaSet_of_sq_eq_one hα]
  · have h1 : α g * g = 1 :=
      forall_mul_apply_eq_one_of_eq_omegaSet_of_odd hα hHodd hHeq hαgg
    rw [one_mul, MulAut.mem_genCayleyInvolutiveSet_iff]
    exact ⟨eq_inv_of_mul_eq_one_left h1, fun hω ↦ hgH (SetLike.mem_coe.mp (hHeq ▸ hω))⟩

/-- **Abelian subgroup perfect code inside `ω_α(G)` (odd order)**: for an odd-order subgroup `H`
of an abelian group `G` contained in `MulAut.omegaSet α` (`α ^ 2 = 1`), `H` is a subgroup perfect
code with respect to `α` iff `(H : Set G) = MulAut.omegaSet α`, deduced directly from
`isSubgroupPerfectCode_iff_of_commGroup` and `forall_mul_apply_eq_one_of_eq_omegaSet_of_odd`. -/
theorem isSubgroupPerfectCode_iff_eq_omegaSet_of_odd {G : Type*} [CommGroup G]
    {α : MulAut G} (hα : α ^ 2 = 1) {H : Subgroup G} (hHodd : Odd (Nat.card H))
    (hHsub : (H : Set G) ⊆ MulAut.omegaSet α) :
    IsSubgroupPerfectCode α H ↔ (H : Set G) = MulAut.omegaSet α :=
  ⟨eq_omegaSet_of_subset_omegaSet_of_isSubgroupPerfectCode hα hHsub,
    isSubgroupPerfectCode_of_eq_omegaSet_of_odd hα hHodd⟩

/-- **Abelian subgroup perfect code inside `ω_α(G)` (general abelian case)**: for any subgroup `H`
of an abelian group `G` contained in `MulAut.omegaSet α` (`α ^ 2 = 1`), `H` is a subgroup perfect
code with respect to `α` iff `(H : Set G) = MulAut.omegaSet α` and `α g * g ∈ H → α g * g = 1`
for all `g : G` (omitting the redundant characteristic hypothesis). -/
theorem isSubgroupPerfectCode_iff_eq_omegaSet_and_forall {G : Type*} [CommGroup G]
    {α : MulAut G} (hα : α ^ 2 = 1) {H : Subgroup G}
    (hHsub : (H : Set G) ⊆ MulAut.omegaSet α) :
    IsSubgroupPerfectCode α H ↔
      (H : Set G) = MulAut.omegaSet α ∧ ∀ g : G, α g * g ∈ H → α g * g = 1 := by
  constructor
  · intro hcode
    refine ⟨eq_omegaSet_of_subset_omegaSet_of_isSubgroupPerfectCode hα hHsub hcode, fun g hαgg ↦ ?_⟩
    by_cases hgH : g ∈ H
    · have hanti : α g = g⁻¹ :=
        MulAut.mem_antiFixedSet_iff.mp (omegaSet_subset_antiFixedSet hα (hHsub hgH))
      rw [hanti, inv_mul_cancel]
    · obtain ⟨-, hinv⟩ := (isSubgroupPerfectCode_iff_of_commGroup hα H).mp hcode
      obtain ⟨h, hhH, hmem⟩ := hinv g hgH hαgg
      have hanti_hg : α (h * g) = (h * g)⁻¹ :=
        (MulAut.mem_genCayleyInvolutiveSet_iff.mp hmem).1
      have hanti_h : α h = h⁻¹ :=
        MulAut.mem_antiFixedSet_iff.mp (omegaSet_subset_antiFixedSet hα (hHsub hhH))
      rw [map_mul, hanti_h, mul_inv] at hanti_hg
      have hanti_g : α g = g⁻¹ := mul_left_cancel hanti_hg
      rw [hanti_g, inv_mul_cancel]
  · rintro ⟨hHeq, hfor⟩
    rw [isSubgroupPerfectCode_iff_of_commGroup hα H]
    refine ⟨?_, fun g hgH hαgg ↦ ⟨1, H.one_mem, ?_⟩⟩
    · apply SetLike.coe_injective
      rw [Subgroup.coe_map]
      change (α : G → G) '' (H : Set G) = (H : Set G)
      rw [hHeq, MulAut.image_omegaSet_of_sq_eq_one hα]
    · rw [one_mul, MulAut.mem_genCayleyInvolutiveSet_iff]
      exact ⟨eq_inv_of_mul_eq_one_left (hfor g hαgg),
        fun hω ↦ hgH (SetLike.mem_coe.mp (hHeq ▸ hω))⟩

/-- **Odd-order abelian subgroup perfect code for ordinary Cayley graphs (`α = 1`)**: every
odd-order subgroup `H` of an abelian group `G` is a subgroup perfect code of `G` with respect to
the identity automorphism `1`. -/
theorem isSubgroupPerfectCode_one_of_odd {G : Type*} [CommGroup G]
    {H : Subgroup G} (hHodd : Odd (Nat.card H)) :
    IsSubgroupPerfectCode (1 : MulAut G) H := by
  have h1 : (1 : MulAut G) ^ 2 = 1 := one_pow 2
  rw [isSubgroupPerfectCode_iff_of_commGroup h1 H]
  refine ⟨Subgroup.map_id H, fun g hgH hgg ↦ ?_⟩
  have hgg' : g * g ∈ H := by simpa using hgg
  obtain ⟨u, hu⟩ := exists_sq_eq_of_odd_card hHodd ⟨g * g, hgg'⟩
  have hu_sq : (u : G) ^ 2 = g * g := congrArg Subtype.val hu
  refine ⟨(u : G)⁻¹, H.inv_mem u.2, ?_⟩
  rw [MulAut.mem_genCayleyInvolutiveSet_iff, MulAut.omegaSet_one, Set.mem_singleton_iff]
  have hinv_hg : ((u : G)⁻¹ * g) * ((u : G)⁻¹ * g) = 1 := by
    calc
      ((u : G)⁻¹ * g) * ((u : G)⁻¹ * g) = ((u : G) ^ 2)⁻¹ * (g * g) := by
        rw [sq, mul_inv]; ac_rfl
      _ = 1 := by rw [hu_sq, inv_mul_cancel]
  refine ⟨by simpa using eq_inv_of_mul_eq_one_left hinv_hg, fun h1' ↦ ?_⟩
  have hg_eq : g = (u : G) := by
    have := eq_inv_of_mul_eq_one_right h1'
    simpa using this
  exact hgH (hg_eq ▸ u.2)

/-- Every odd-order subgroup `H` of an abelian group `G` is contained in
`MulAut.omegaSet (MulEquiv.inv G)`. -/
theorem subset_omegaSet_mulEquivInv_of_odd {G : Type*} [CommGroup G]
    {H : Subgroup G} (hHodd : Odd (Nat.card H)) :
    (H : Set G) ⊆ MulAut.omegaSet (MulEquiv.inv G : MulAut G) := by
  intro a ha
  obtain ⟨u, hu⟩ := exists_sq_eq_of_odd_card hHodd ⟨a, ha⟩
  exact MulAut.mem_omegaSet_mulEquivInv_iff.mpr ⟨(u : G), congrArg Subtype.val hu⟩

/-- **Odd-order abelian subgroup perfect code for inversion (`ι = MulEquiv.inv G`)**: an
odd-order subgroup `H` of an abelian group `G` is a subgroup perfect code with respect to
`MulEquiv.inv G` iff `(H : Set G) = MulAut.omegaSet (MulEquiv.inv G)`. -/
theorem isSubgroupPerfectCode_mulEquivInv_iff_of_odd {G : Type*} [CommGroup G]
    {H : Subgroup G} (hHodd : Odd (Nat.card H)) :
    IsSubgroupPerfectCode (MulEquiv.inv G : MulAut G) H ↔
      (H : Set G) = MulAut.omegaSet (MulEquiv.inv G : MulAut G) :=
  isSubgroupPerfectCode_iff_eq_omegaSet_of_odd
    (MulAut.sq_eq_one_iff_forall.mpr inv_inv) hHodd (subset_omegaSet_mulEquivInv_of_odd hHodd)

end AbelianCharacterizations

/-! ### 3. Restriction to `α`-Invariant Subgroups and Normalizers -/

section Restriction

/-- Restrict an automorphism `α : MulAut G` to an `α`-invariant subgroup `K ≤ G`
(`K.map (α : G →* G) = K`). -/
def restrictAutOfMapEq {G : Type*} [Group G] (α : MulAut G) {K : Subgroup G}
    (hK : K.map (α : G →* G) = K) : MulAut K :=
  (α.subgroupMap K).trans (MulEquiv.subgroupCongr hK)

@[simp, grind =]
theorem coe_restrictAutOfMapEq_apply {G : Type*} [Group G] (α : MulAut G) {K : Subgroup G}
    (hK : K.map (α : G →* G) = K) (x : K) :
    ((restrictAutOfMapEq α hK x : K) : G) = α (x : G) := by
  rw [restrictAutOfMapEq, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply]

@[simp, grind =]
theorem coe_restrictAutOfMapEq_symm_apply {G : Type*} [Group G] (α : MulAut G) {K : Subgroup G}
    (hK : K.map (α : G →* G) = K) (x : K) :
    (((restrictAutOfMapEq α hK).symm x : K) : G) = α.symm (x : G) := by
  rw [restrictAutOfMapEq, MulEquiv.symm_trans_apply, MulEquiv.subgroupMap_symm_apply]
  exact congrArg (α.symm : G → G) (MulEquiv.subgroupCongr_symm_apply hK x)

/-- Definitional characterization of `restrictAutOfMapEq`. -/
theorem restrictAutOfMapEq_def {G : Type*} [Group G] (α : MulAut G) {K : Subgroup G}
    (hK : K.map (α : G →* G) = K) :
    restrictAutOfMapEq α hK = (α.subgroupMap K).trans (MulEquiv.subgroupCongr hK) := by
  refine MulEquiv.ext fun x ↦ Subtype.ext ?_
  rw [coe_restrictAutOfMapEq_apply, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
    MulEquiv.coe_subgroupMap_apply]

/-- Restricting an involutive automorphism `α ^ 2 = 1` to an `α`-invariant subgroup yields an
involutive automorphism. -/
theorem restrictAutOfMapEq_sq_eq_one {G : Type*} [Group G] {α : MulAut G} (hα : α ^ 2 = 1)
    {K : Subgroup G} (hK : K.map (α : G →* G) = K) :
    restrictAutOfMapEq α hK ^ 2 = 1 :=
  MulAut.sq_eq_one_iff_forall.mpr fun x ↦ Subtype.ext (by
    rw [coe_restrictAutOfMapEq_apply, coe_restrictAutOfMapEq_apply,
      MulAut.apply_apply_of_sq_eq_one hα])

/-- If `H` is a subgroup perfect code of `G` with respect to an involution `α`, then
`H.map (α : G →* G) = H`. -/
theorem map_subgroup_eq_of_isSubgroupPerfectCode {G : Type*} [Group G] {α : MulAut G}
    (hα : α ^ 2 = 1) {H : Subgroup G} (hcode : IsSubgroupPerfectCode α H) :
    H.map (α : G →* G) = H := by
  obtain ⟨S, hs, hH⟩ := isSubgroupPerfectCode_iff.mp hcode
  exact map_subgroup_eq_of_isPerfectCode hα hs hH

/-- **Restriction to an `α`-invariant intermediate subgroup**: for an arbitrary group `G` and an
involutive automorphism `α`, if `H ≤ K ≤ G`, `K.map (α : G →* G) = K`, and `H` is a subgroup
perfect code of `G` with respect to `α`, then `H.subgroupOf K` is a subgroup perfect code of `K`
with respect to `restrictAutOfMapEq α hK`. -/
theorem isSubgroupPerfectCode_subgroupOf {G : Type*} [Group G] {α : MulAut G} (hα : α ^ 2 = 1)
    {H K : Subgroup G} (hHK : H ≤ K) (hK : K.map (α : G →* G) = K)
    (hcode : IsSubgroupPerfectCode α H) :
    IsSubgroupPerfectCode (restrictAutOfMapEq α hK) (H.subgroupOf K) := by
  obtain ⟨S, hs, hH⟩ := isSubgroupPerfectCode_iff.mp hcode
  obtain ⟨hmapH, hcomp⟩ := (isPerfectCode_subgroup_iff hα hs H).mp hH
  have hαK : restrictAutOfMapEq α hK ^ 2 = 1 := restrictAutOfMapEq_sq_eq_one hα hK
  let S₁ : Set K := Subtype.val ⁻¹' S
  have hs₁ : MulAut.IsGenCayleySubset (restrictAutOfMapEq α hK) S₁ := by
    rw [MulAut.isGenCayleySubset_iff_of_sq_eq_one hαK]
    refine ⟨Set.disjoint_left.mpr ?_, fun x hx ↦ ?_⟩
    · rintro x hx ⟨g, hg⟩
      have hω : (x : G) ∈ MulAut.omegaSet α := by
        refine ⟨(g : G), ?_⟩
        have hcoe := congrArg Subtype.val hg
        simpa [coe_restrictAutOfMapEq_apply] using hcoe
      exact hs.notMem_omegaSet hx hω
    · change ((restrictAutOfMapEq α hK x : K) : G)⁻¹ ∈ S
      rw [coe_restrictAutOfMapEq_apply]
      exact hs.inv_apply_mem hx
  have hmapHK : (H.subgroupOf K).map (restrictAutOfMapEq α hK : K →* K) = H.subgroupOf K := by
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ((restrictAutOfMapEq α hK y : K) : G) ∈ H
      rw [coe_restrictAutOfMapEq_apply]
      exact hmapH ▸ Subgroup.mem_map_of_mem (α : G →* G) hy
    · intro hx
      have hx_map : (x : G) ∈ H.map (α : G →* G) := hmapH.symm ▸ hx
      rcases Subgroup.mem_map.mp hx_map with ⟨y, hy, hyx⟩
      refine ⟨⟨y, hHK hy⟩, hy, Subtype.ext ?_⟩
      change ((restrictAutOfMapEq α hK ⟨y, hHK hy⟩ : K) : G) = (x : G)
      simpa [coe_restrictAutOfMapEq_apply] using hyx
  have hcomp₁ : Subgroup.IsComplement ((H.subgroupOf K : Subgroup K) : Set K) (insert 1 S₁) := by
    rw [Subgroup.isComplement_iff_existsUnique_mul_inv_mem]
    intro k
    obtain ⟨⟨t, ht⟩, hkt, huniq⟩ :=
      Subgroup.isComplement_iff_existsUnique_mul_inv_mem.mp hcomp (k : G)
    have htK : t ∈ K := by
      have hktK : (k : G) * t⁻¹ ∈ K := hHK hkt
      have htinv : t⁻¹ ∈ K := by
        simpa [mul_assoc] using K.mul_mem (K.inv_mem k.2) hktK
      simpa using K.inv_mem htinv
    have ht₁ : (⟨t, htK⟩ : K) ∈ insert (1 : K) S₁ := by
      rcases ht with rfl | htS
      · exact Set.mem_insert 1 S₁
      · exact Set.mem_insert_of_mem 1 htS
    refine ⟨⟨⟨t, htK⟩, ht₁⟩, hkt, fun ⟨u, hu⟩ hku ↦ ?_⟩
    have huG : (u : G) ∈ insert (1 : G) S := by
      rcases hu with rfl | huS₁
      · exact Set.mem_insert 1 S
      · exact Set.mem_insert_of_mem 1 huS₁
    have hEqG : (u : G) = t :=
      congrArg (Subtype.val : (insert (1 : G) S : Set G) → G) (huniq ⟨(u : G), huG⟩ hku)
    exact Subtype.ext (Subtype.ext hEqG)
  exact isSubgroupPerfectCode_iff.mpr
    ⟨S₁, hs₁, (isPerfectCode_subgroup_iff hαK hs₁ (H.subgroupOf K)).mpr ⟨hmapHK, hcomp₁⟩⟩

/-- If `H.map (α : G →* G) = H`, then `α` maps `Subgroup.normalizer (H : Set G)` onto itself. -/
theorem normalizer_map_eq_of_map_eq {G : Type*} [Group G] (α : MulAut G)
    {H : Subgroup G} (hH : H.map (α : G →* G) = H) :
    (Subgroup.normalizer (H : Set G)).map (α : G →* G) = Subgroup.normalizer (H : Set G) := by
  have hHinv : H.map (α.symm : G →* G) = H := by
    calc
      H.map (α.symm : G →* G)
          = (H.map (α : G →* G)).map (α.symm : G →* G) := by rw [hH]
      _ = H.map ((α.symm : G →* G).comp (α : G →* G)) := Subgroup.map_map _ _ _
      _ = H.map (MonoidHom.id G) := by congr 1; ext x; simp
      _ = H := Subgroup.map_id H
  ext n
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact Subgroup.mem_normalizer_map_of_map_eq hH hm
  · intro hn
    refine ⟨α.symm n, Subgroup.mem_normalizer_map_of_map_eq hHinv hn, ?_⟩
    simp

/-- **Restriction to the normalizer**: for an arbitrary group `G` and an involutive automorphism
`α`, if `H` is a subgroup perfect code of `G` with respect to `α`, then
`H.subgroupOf (Subgroup.normalizer (H : Set G))` is a subgroup perfect code of
`Subgroup.normalizer (H : Set G)` with respect to the restricted automorphism. -/
theorem isSubgroupPerfectCode_subgroupOf_normalizer {G : Type*} [Group G] {α : MulAut G}
    (hα : α ^ 2 = 1) {H : Subgroup G} (hcode : IsSubgroupPerfectCode α H) :
    IsSubgroupPerfectCode
      (restrictAutOfMapEq α
        (normalizer_map_eq_of_map_eq α (map_subgroup_eq_of_isSubgroupPerfectCode hα hcode)))
      (H.subgroupOf (Subgroup.normalizer (H : Set G))) :=
  isSubgroupPerfectCode_subgroupOf hα Subgroup.le_normalizer _ hcode

end Restriction

end Papers.arxiv_2401_11180
