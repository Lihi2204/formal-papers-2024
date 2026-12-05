module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_11358.ValuationGraph
public import Mathlib.GroupTheory.Index

import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Diagonal Multiplicities, Orbit Partition Sum, and $M_6(\mathbb{Z}_{27})$ Example

Formalization of Subsection 5.2 (Proposition 5.3, and the
$M_6(\mathbb{Z}_{27})$ valuation-graph example) of Falvey, Hah, Sheppard, Sittinger, and Vicente,
*Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$* (`arXiv:2412.11358v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Multiplicity extension (`Subsection 5.2`, Proposition 5.3)**: `MultiplicityAut`,
  `multiplicityAut_def`, `mem_multiplicityAut_iff`, `multSym`, `multSym_def`, `multSym_count`,
  `natCard_weightedAut_inter_multiplicityAut_mul_typeClassCount`,
  `card_typeClassCount_eq_relIndex_mul`, `card_typeClassCount_rat_eq_relIndex_mul`,
  `card_typeClassCount_eq_index_mul_of_weightedAut_eq_top`,
  `sum_typeClassCount_image_eq_index_mul`, `thm_multiple_erratum_zmod_nine`.
* **Explicit $M_6(\mathbb{Z}_{27})$ example (`Subsection 5.2`)**:
  `m6_zmod_27_valuationGraph_example`.
* **Realizability and automorphism index (`Subsections 5.1–5.2`)**:
  `natCard_weightedAut_mul_index`, `natCard_weightedAut_eq_factorial_div_index`,
  `index_weightedAut_eq_card_relabelOrbit`, `nonempty_valuationRealizations_iff`,
  `nonempty_valuationRealizations_of_card_le_prime`, `exists_realizing_diagonal_mult`,
  `valuationGraph_realization_erratum_zmod_four`.

## Source correspondence

* Subsection 5.1 (`arXiv:2412.11358v1`, line 436):
  * Realizability criterion and repair: `nonempty_valuationRealizations_iff`,
    `nonempty_valuationRealizations_of_card_le_prime`, `exists_realizing_diagonal_mult`,
    `valuationGraph_realization_erratum_zmod_four`.
* Subsection 5.2 (`arXiv:2412.11358v1`, lines 653–713):
  * Automorphism index remark (line 653): `natCard_weightedAut_mul_index`,
    `natCard_weightedAut_eq_factorial_div_index`, `index_weightedAut_eq_card_relabelOrbit`.
  * `\label{thm:multiple}`: `MultiplicityAut`, `multSym`, `card_typeClassCount_eq_relIndex_mul`,
    `card_typeClassCount_rat_eq_relIndex_mul`,
    `card_typeClassCount_eq_index_mul_of_weightedAut_eq_top`,
    `sum_typeClassCount_image_eq_index_mul`, `thm_multiple_erratum_zmod_nine`.
  * Valuation-graph example in $M_6(\mathbb{Z}_{27})$ (lines 672–713):
    `m6_zmod_27_valuationGraph_example`.

## Formalization Notes

* Subsection 5.1 (`arXiv:2412.11358v1`, line 436): asserts that every valuation graph on $n$
  vertices with at most $n - 1$ weights and maximal weight at most $k - 1$ corresponds to
  diagonal matrices in $M_n(\mathbb{Z}_{p^k})$. This requires every linked cell of a permissible
  spanning tree to have size strictly less than $p$ (`nonempty_valuationRealizations_iff`,
  automatically holding when $n \le p$); over $\mathbb{Z}_4$ ($p = 2, k = 2$), the all-zero
  valuation graph on $3$ vertices satisfies all stated conditions yet has no realizations
  (`valuationGraph_realization_erratum_zmod_four`).
* Subsection 5.2 (Proposition 5.3, `arXiv:2412.11358v1`, lines 661–666):
  the multiplicity multiplier for a single diagonal type is the relative index
  $[\mathrm{Aut}(G) : \mathrm{Aut}(G) \cap S_m]$ rather than $[S_g : S_m]$; on
  $\mathrm{diag}(0, 0, 1, 3)$ over $\mathbb{Z}_9$, the exact count is
  $2 \cdot 54 = 108 \neq 3 \cdot 54 = 162$ (`thm_multiple_erratum_zmod_nine`), while summing over
  all distinct types obtained by permuting $m$ across $G$ recovers $[S_g : S_m] \cdot t(G)$
  (`sum_typeClassCount_image_eq_index_mul`).
-/

@[expose] public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Multiplicities, Orbit Partition Sum, and Proposition 5.3 Erratum -/

section MultiplicityExtension

/-- Subgroup of `Equiv.Perm (Fin g)` preserving vertex multiplicities `m : Fin g → ℕ`. -/
def MultiplicityAut {g : ℕ} (m : Fin g → ℕ) : Subgroup (Equiv.Perm (Fin g)) where
  carrier := {σ : Equiv.Perm (Fin g) | ∀ i : Fin g, m (σ i) = m i}
  mul_mem' {σ τ} hσ hτ i := by simp only [Equiv.Perm.mul_apply]; rw [hσ, hτ]
  one_mem' _ := rfl
  inv_mem' {σ} hσ i := by simpa using (hσ (σ⁻¹ i)).symm
/-- Definitional unfolding of `MultiplicityAut`. -/
theorem multiplicityAut_def {g : ℕ} (m : Fin g → ℕ) :
    (MultiplicityAut m : Set (Equiv.Perm (Fin g))) = {σ | ∀ i, m (σ i) = m i} := rfl
/-- Membership characterization for `MultiplicityAut m`. -/
@[simp, grind =] theorem mem_multiplicityAut_iff {g : ℕ} (m : Fin g → ℕ)
    (σ : Equiv.Perm (Fin g)) : σ ∈ MultiplicityAut m ↔ ∀ i, m (σ i) = m i := Iff.rfl

/-- Unordered diagonal multiset `multSym m d` repeating `d i` with multiplicity `m i`. -/
def multSym {g : ℕ} {α : Type*} (m : Fin g → ℕ) (d : Fin g → α) : Sym α (∑ i, m i) :=
  ⟨Finset.univ.val.bind fun i ↦ Multiset.replicate (m i) (d i), by
    simp [Multiset.card_bind, Finset.sum_eq_multiset_sum]⟩
/-- Definitional unfolding of `multSym`. -/
theorem multSym_def {g : ℕ} {α : Type*} (m : Fin g → ℕ) (d : Fin g → α) :
    (multSym m d : Multiset α) =
      Finset.univ.val.bind fun i ↦ Multiset.replicate (m i) (d i) := rfl
/-- Multiplicity count in `multSym m d`. -/
@[simp, grind =] theorem multSym_count {g : ℕ} {α : Type*} [DecidableEq α]
    (m : Fin g → ℕ) (d : Fin g → α) (x : α) :
    (multSym m d : Multiset α).count x = ∑ i : Fin g, if x = d i then m i else 0 := by
  rw [multSym_def, Multiset.count_bind]
  simp [Multiset.count_replicate, Finset.sum_eq_multiset_sum, eq_comm]

private theorem multSym_comp_perm_val {g : ℕ} {α : Type*} (m : Fin g → ℕ) (d : Fin g → α)
    (σ : Equiv.Perm (Fin g)) :
    (multSym (m ∘ σ) (d ∘ σ) : Multiset α) = (multSym m d : Multiset α) := by
  classical
  ext x; simp only [multSym_count, Function.comp_apply]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl

private theorem multSym_count_apply {g : ℕ} {α : Type*} [DecidableEq α] (m : Fin g → ℕ)
    {d : Fin g → α} (hd : Function.Injective d) (i : Fin g) :
    (multSym m d : Multiset α).count (d i) = m i := by rw [multSym_count]; simp [hd.eq_iff]

private theorem multSym_toFinset_eq {g : ℕ} {α : Type*} [DecidableEq α] {m : Fin g → ℕ}
    (hm : ∀ i, 1 ≤ m i) (d : Fin g → α) :
    (multSym m d : Multiset α).toFinset = Finset.univ.image d := by
  ext x; simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Multiset.count_pos, multSym_count]; constructor
  · intro hpos; by_contra! hne
    simp only [show ∀ i, x ≠ d i from fun i heq ↦ hne i heq.symm, ↓reduceIte,
      Finset.sum_const_zero] at hpos; omega
  · rintro ⟨i, rfl⟩
    have hle := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (if d i = d j then m j else 0))
      (Finset.mem_univ i)
    simp only [↓reduceIte] at hle; exact lt_of_lt_of_le (hm i) hle

private noncomputable def multSymEquivOfInjective {g : ℕ} {α : Type*} [DecidableEq α]
    {m : Fin g → ℕ} (hm : ∀ i, 1 ≤ m i) {d : Fin g → α} (hd : Function.Injective d) :
    Fin g ≃ (multSym m d : Multiset α).toFinset := by
  classical
  have hmem : ∀ i, d i ∈ (multSym m d : Multiset α).toFinset := fun i ↦ by
    rw [multSym_toFinset_eq hm]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hback : ∀ v ∈ (multSym m d : Multiset α).toFinset, ∃ i, d i = v := fun v hv ↦ by
    rw [multSym_toFinset_eq hm, Finset.mem_image] at hv; exact let ⟨i, _, hi⟩ := hv; ⟨i, hi⟩
  exact ⟨fun i ↦ ⟨d i, hmem i⟩, fun x ↦ (hback x.1 x.2).choose,
    fun i ↦ hd (hback (d i) (hmem i)).choose_spec,
    fun x ↦ Subtype.ext (hback x.1 x.2).choose_spec⟩

private theorem hasSameType_multSym_iff {g p k : ℕ} {m : Fin g → ℕ}
    (hm : ∀ i, 1 ≤ m i) {d₁ d₂ : Fin g → ZMod (p ^ k)}
    (hd₁ : Function.Injective d₁) (hd₂ : Function.Injective d₂) :
    HasSameType (∑ i, m i) p k (multSym m d₁) (multSym m d₂) ↔
      ∃ τ ∈ MultiplicityAut m,
        ∀ i j : Fin g, i ≠ j → pVal p k (d₂ (τ i) - d₂ (τ j)) = pVal p k (d₁ i - d₁ j) := by
  classical
  rw [hasSameType_iff]
  let e₁ := multSymEquivOfInjective hm hd₁; let e₂ := multSymEquivOfInjective hm hd₂
  constructor
  · rintro ⟨e, hcnt, hval⟩; let τ : Equiv.Perm (Fin g) := (e₁.trans e).trans e₂.symm
    refine ⟨τ, (mem_multiplicityAut_iff m τ).mpr fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hc := hcnt (e₁ i)
      rwa [show (e₁ i).1 = d₁ i from rfl, multSym_count_apply m hd₁,
        show (e (e₁ i)).1 = d₂ (τ i) from congrArg Subtype.val (e₂.apply_symm_apply _).symm,
        multSym_count_apply m hd₂] at hc
    · have hv := hval (e₁ i) (e₁ j) (fun h ↦ hij (e₁.injective h))
      rwa [show (e (e₁ i)).1 = d₂ (τ i) from congrArg Subtype.val (e₂.apply_symm_apply _).symm,
        show (e (e₁ j)).1 = d₂ (τ j) from congrArg Subtype.val (e₂.apply_symm_apply _).symm,
        show (e₁ i).1 = d₁ i from rfl, show (e₁ j).1 = d₁ j from rfl] at hv
  · rintro ⟨τ, hτ, hw⟩; refine ⟨(e₁.symm.trans τ).trans e₂, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rw [Equiv.trans_apply, Equiv.trans_apply,
        show (e₂ (τ (e₁.symm x))).1 = d₂ (τ (e₁.symm x)) from rfl, multSym_count_apply m hd₂,
        show x.1 = d₁ (e₁.symm x) from congrArg Subtype.val (e₁.apply_symm_apply x).symm,
        multSym_count_apply m hd₁, (mem_multiplicityAut_iff m τ).mp hτ]
    · have hne : e₁.symm x ≠ e₁.symm y := fun h ↦ hxy (e₁.symm.injective h)
      rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply, Equiv.trans_apply,
        show (e₂ (τ (e₁.symm x))).1 = d₂ (τ (e₁.symm x)) from rfl,
        show (e₂ (τ (e₁.symm y))).1 = d₂ (τ (e₁.symm y)) from rfl,
        show x.1 = d₁ (e₁.symm x) from congrArg Subtype.val (e₁.apply_symm_apply x).symm,
        show y.1 = d₁ (e₁.symm y) from congrArg Subtype.val (e₁.apply_symm_apply y).symm]
      exact hw _ _ hne

private theorem exists_mult_rep_of_hasSameType {g p k : ℕ} [Fact p.Prime]
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam) {m : Fin g → ℕ}
    (hm : ∀ i, 1 ≤ m i) {s : Sym (ZMod (p ^ k)) (∑ i, m i)}
    (hs : HasSameType (∑ i, m i) p k s (multSym m lam)) :
    ∃ f : ValuationRealizations (diagonalValuationGraph lam hlam) p k, multSym m f.1 = s := by
  classical
  rw [hasSameType_iff] at hs; obtain ⟨e, hcnt, hval⟩ := hs
  let e₂ := multSymEquivOfInjective hm hlam
  let lam' : Fin g → ZMod (p ^ k) := fun i ↦ (e.symm (e₂ i)).1
  have hlam' : Function.Injective lam' :=
    fun i j h ↦ e₂.injective (e.symm.injective (Subtype.ext h))
  have hs_eq : multSym m lam' = s := by
    apply Sym.ext; ext z; by_cases hz : z ∈ (s : Multiset (ZMod (p ^ k))).toFinset
    · let i := e₂.symm (e ⟨z, hz⟩)
      have hzi : lam' i = z := congrArg Subtype.val
        ((congrArg e.symm (e₂.apply_symm_apply _)).trans (e.symm_apply_apply ⟨z, hz⟩))
      have hcnt' := hcnt ⟨z, hz⟩
      rw [show (e ⟨z, hz⟩).1 = lam i from congrArg Subtype.val (e₂.apply_symm_apply _).symm,
        multSym_count_apply m hlam] at hcnt'
      rw [← hzi, multSym_count_apply m hlam', hzi]; exact hcnt'
    · have hs0 : (s : Multiset (ZMod (p ^ k))).count z = 0 :=
        Multiset.count_eq_zero.mpr (by simpa [Multiset.mem_toFinset] using hz)
      rw [hs0, multSym_count]
      exact Finset.sum_eq_zero fun i _ ↦
        ite_eq_right (fun heq : z = lam' i ↦ hz (heq ▸ (e.symm (e₂ i)).2))
  refine ⟨⟨lam', hlam', fun i j hij ↦ ?_⟩, hs_eq⟩
  have hi : (e (e.symm (e₂ i))).1 = lam i := congrArg Subtype.val (e.apply_symm_apply _)
  have hj : (e (e.symm (e₂ j))).1 = lam j := congrArg Subtype.val (e.apply_symm_apply _)
  rw [diagonalValuationGraph_weight_of_ne hlam hij]
  change pVal p k ((e.symm (e₂ i)).1 - (e.symm (e₂ j)).1) = pVal p k (lam i - lam j)
  rw [← hi, ← hj]; exact (hval _ _ (fun h ↦ hij (e₂.injective (e.symm.injective h)))).symm

/-- `WeightedAut G ⊓ MultiplicityAut m` acts freely on `ValuationRealizations G p k` with
quotient count `typeClassCount (∑ i, m i) p k (typeOfSym (multSym m lam))`. -/
theorem natCard_weightedAut_inter_multiplicityAut_mul_typeClassCount {g p k : ℕ} [Fact p.Prime]
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam) {m : Fin g → ℕ}
    (hm : ∀ i, 1 ≤ m i) :
    Nat.card ↥(WeightedAut (diagonalValuationGraph lam hlam) ⊓ MultiplicityAut m) *
        typeClassCount (∑ i, m i) p k (typeOfSym (multSym m lam)) =
      Nat.card (ValuationRealizations (diagonalValuationGraph lam hlam) p k) := by
  classical
  let G := diagonalValuationGraph lam hlam
  let S := {s : Sym (ZMod (p ^ k)) (∑ i, m i) // HasSameType (∑ i, m i) p k s (multSym m lam)}
  have hS_card : Nat.card S = typeClassCount (∑ i, m i) p k (typeOfSym (multSym m lam)) := by
    rw [typeClassCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact congrArg Finset.card (Finset.ext fun s ↦ by simp [typeOfSym_eq_iff])
  let Φ : ValuationRealizations G p k → S := fun f ↦ ⟨multSym m f.1,
    (hasSameType_multSym_iff hm f.2.1 hlam).mpr ⟨1, (MultiplicityAut m).one_mem, fun i j hij ↦ by
      have h := f.2.2 i j hij
      rw [diagonalValuationGraph_weight_of_ne hlam hij] at h; exact h.symm⟩⟩
  refine hS_card ▸ natCard_subgroup_mul_eq_realizations G
    (WeightedAut G ⊓ MultiplicityAut m) inf_le_left Φ ?_ ?_
  · rintro ⟨s, hs⟩; obtain ⟨f, hf⟩ := exists_mult_rep_of_hasSameType hlam hm hs
    exact ⟨f, Subtype.ext hf⟩
  · intro f₁ f₂; constructor
    · intro hΦ; have hms : multSym m f₁.1 = multSym m f₂.1 := congrArg Subtype.val hΦ
      have hex : ∀ i : Fin g, ∃ u : Fin g, f₁.1 u = f₂.1 i := fun i ↦ by
        have hm' : f₂.1 i ∈ (multSym m f₁.1 : Multiset (ZMod (p ^ k))).toFinset := by
          rw [hms, multSym_toFinset_eq hm]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        rw [multSym_toFinset_eq hm, Finset.mem_image] at hm'; exact let ⟨u, _, hu⟩ := hm'; ⟨u, hu⟩
      let τfun : Fin g → Fin g := fun i ↦ (hex i).choose
      have hτ_eq : ∀ i, f₁.1 (τfun i) = f₂.1 i := fun i ↦ (hex i).choose_spec
      let τ : Equiv.Perm (Fin g) := Equiv.ofBijective τfun
        (Finite.injective_iff_bijective.mp fun i j h ↦ f₂.2.1 (by rw [← hτ_eq i, ← hτ_eq j, h]))
      refine ⟨⟨τ, ⟨(mem_weightedAut_iff G τ).mpr fun u v ↦ ?_,
        (mem_multiplicityAut_iff m τ).mpr fun i ↦ ?_⟩⟩, funext fun i ↦ (hτ_eq i).symm⟩
      · by_cases huv : u = v; · subst huv; simp
        · rw [← f₁.2.2 (τ u) (τ v) (τ.injective.ne huv), ← f₂.2.2 u v huv,
            show τ u = τfun u from rfl, show τ v = τfun v from rfl, hτ_eq, hτ_eq]
      · have hc := congrArg (fun s : Sym (ZMod (p ^ k)) (∑ j, m j) ↦
          (s : Multiset (ZMod (p ^ k))).count (f₂.1 i)) hms
        change (multSym m f₁.1 : Multiset _).count (f₂.1 i) =
          (multSym m f₂.1 : Multiset _).count (f₂.1 i) at hc
        rwa [multSym_count_apply m f₂.2.1, show f₂.1 i = f₁.1 (τ i) from (hτ_eq i).symm,
          multSym_count_apply m f₁.2.1] at hc
    · rintro ⟨σ, hσ⟩; apply Subtype.ext; apply Sym.ext; ext x
      rw [multSym_count, multSym_count, hσ]
      exact (Fintype.sum_equiv σ.1 _ _ fun i ↦ by
        rw [Function.comp_apply, (mem_multiplicityAut_iff m σ.1).mp σ.2.2 i]).symm

/-- For an injective tuple `lam : Fin g → ZMod (p ^ k)` and positive multiplicities `m`,
`typeClassCount` of `typeOfSym (multSym m lam)` equals the relative index
`[WeightedAut G : WeightedAut G ⊓ MultiplicityAut m]` times `isoClassCount G p k`. -/
theorem card_typeClassCount_eq_relIndex_mul {g p k : ℕ} [Fact p.Prime]
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam) {m : Fin g → ℕ}
    (hm : ∀ i, 1 ≤ m i) :
    typeClassCount (∑ i, m i) p k (typeOfSym (multSym m lam)) =
      (MultiplicityAut m).relIndex (WeightedAut (diagonalValuationGraph lam hlam)) *
        isoClassCount (diagonalValuationGraph lam hlam) p k := by
  let G := diagonalValuationGraph lam hlam
  have h1 := natCard_weightedAut_inter_multiplicityAut_mul_typeClassCount hlam hm
  have h2 := natCard_weightedAut_mul_isoClassCount G p k
  have hidx := Subgroup.relIndex_mul_card (MultiplicityAut m) (WeightedAut G)
  rw [inf_comm] at hidx
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos (by rw [h1, ← h2, ← hidx]; ring)

/-- Rational form of `card_typeClassCount_eq_relIndex_mul` expressing `typeClassCount` via
`|WeightedAut G| / |WeightedAut G ⊓ MultiplicityAut m|`. -/
theorem card_typeClassCount_rat_eq_relIndex_mul {g p k : ℕ} [Fact p.Prime]
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam) {m : Fin g → ℕ}
    (hm : ∀ i, 1 ≤ m i) :
    (typeClassCount (∑ i, m i) p k (typeOfSym (multSym m lam)) : ℚ) =
      ((Nat.card (WeightedAut (diagonalValuationGraph lam hlam)) : ℚ) /
        (Nat.card ↥(WeightedAut (diagonalValuationGraph lam hlam) ⊓ MultiplicityAut m) : ℚ)) *
        (isoClassCount (diagonalValuationGraph lam hlam) p k : ℚ) := by
  let G := diagonalValuationGraph lam hlam
  have hden : (Nat.card ↥(WeightedAut G ⊓ MultiplicityAut m) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hidx := congrArg (Nat.cast : ℕ → ℚ)
    (Subgroup.relIndex_mul_card (MultiplicityAut m) (WeightedAut G))
  rw [Nat.cast_mul, inf_comm] at hidx
  have ht := congrArg (Nat.cast : ℕ → ℚ) (card_typeClassCount_eq_relIndex_mul hlam hm)
  rwa [Nat.cast_mul, show ((MultiplicityAut m).relIndex (WeightedAut G) : ℚ) =
    (Nat.card (WeightedAut G) : ℚ) / (Nat.card ↥(WeightedAut G ⊓ MultiplicityAut m) : ℚ) from
    (eq_div_iff hden).mpr hidx] at ht

/-- When `WeightedAut G = ⊤`, the source's multinomial formula holds verbatim. -/
theorem card_typeClassCount_eq_index_mul_of_weightedAut_eq_top {g p k : ℕ} [Fact p.Prime]
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam) {m : Fin g → ℕ}
    (hm : ∀ i, 1 ≤ m i) (htop : WeightedAut (diagonalValuationGraph lam hlam) = ⊤) :
    typeClassCount (∑ i, m i) p k (typeOfSym (multSym m lam)) =
      (MultiplicityAut m).index * isoClassCount (diagonalValuationGraph lam hlam) p k := by
  rw [card_typeClassCount_eq_relIndex_mul hlam hm, htop, Subgroup.relIndex_top_right]

private theorem isoClassCount_comp_perm {g p k : ℕ} [Fact p.Prime]
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam) (σ : Equiv.Perm (Fin g)) :
    isoClassCount (diagonalValuationGraph (lam ∘ ⇑σ) (hlam.comp σ.injective)) p k =
      isoClassCount (diagonalValuationGraph lam hlam) p k := by
  rw [isoClassCount_eq_typeClassCount (hlam.comp σ.injective),
    isoClassCount_eq_typeClassCount hlam, diagSym_comp_perm]

/-- Summing `typeClassCount` over the distinct diagonal types obtained by permuting `m` across
the vertices of `G` recovers `(MultiplicityAut m).index * isoClassCount G p k`. -/
theorem sum_typeClassCount_image_eq_index_mul {g p k : ℕ} [Fact p.Prime]
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam) {m : Fin g → ℕ}
    (hm : ∀ i, 1 ≤ m i) :
    ∑ T ∈ (Finset.univ : Finset (Equiv.Perm (Fin g))).image
        (fun σ : Equiv.Perm (Fin g) ↦ typeOfSym (multSym m (lam ∘ ⇑σ))),
      typeClassCount (∑ i, m i) p k T =
      (MultiplicityAut m).index * isoClassCount (diagonalValuationGraph lam hlam) p k := by
  classical
  let G := diagonalValuationGraph lam hlam; let H := WeightedAut G
  let X := Equiv.Perm (Fin g) ⧸ MultiplicityAut m
  have : DecidableRel (MulAction.orbitRel H X).r := Classical.decRel _
  let Ω := MulAction.orbitRel.Quotient H X
  have hmult_coset : ∀ {σ₁ σ₂ : Equiv.Perm (Fin g)},
      (σ₁ : X) = (σ₂ : X) → multSym m (lam ∘ ⇑σ₁) = multSym m (lam ∘ ⇑σ₂) := fun {σ₁ σ₂} h ↦ by
    rw [QuotientGroup.eq] at h; have hval := multSym_comp_perm_val m (lam ∘ ⇑σ₁) (σ₁⁻¹ * σ₂)
    rw [show m ∘ ⇑(σ₁⁻¹ * σ₂) = m from funext fun i ↦ (mem_multiplicityAut_iff m _).mp h i,
      show (lam ∘ ⇑σ₁) ∘ ⇑(σ₁⁻¹ * σ₂) = lam ∘ ⇑σ₂ from funext fun i ↦ by simp] at hval
    exact Sym.ext hval.symm
  let ψ : Ω → MatrixType (∑ i, m i) p k :=
    Quotient.lift (fun x : X ↦ Quotient.lift (fun σ : Equiv.Perm (Fin g) ↦
      typeOfSym (multSym m (lam ∘ ⇑σ))) (fun _ _ h ↦
        congrArg typeOfSym (hmult_coset (Quotient.sound h))) x)
      (fun a b hab ↦ by
        obtain ⟨σ₁, rfl⟩ := Quotient.exists_rep a; obtain ⟨σ₂, rfl⟩ := Quotient.exists_rep b
        obtain ⟨⟨h, hh⟩, hrel⟩ := hab
        have hsm : ((h * σ₂ : Equiv.Perm (Fin g)) : X) = (σ₁ : X) := hrel
        change typeOfSym (multSym m (lam ∘ ⇑σ₁)) = typeOfSym (multSym m (lam ∘ ⇑σ₂))
        rw [← hmult_coset hsm, typeOfSym_eq_iff,
          hasSameType_multSym_iff hm (hlam.comp (h * σ₂).injective) (hlam.comp σ₂.injective)]
        exact ⟨1, (MultiplicityAut m).one_mem, fun i j hij ↦ by
          have hwt := (mem_weightedAut_iff G h).mp hh (σ₂ i) (σ₂ j)
          rw [diagonalValuationGraph_weight_of_ne hlam (σ₂.injective.ne hij),
            diagonalValuationGraph_weight_of_ne hlam (h.injective.ne (σ₂.injective.ne hij))] at hwt
          exact hwt.symm⟩)
  have hψ_inj : Function.Injective ψ := fun ω₁ ω₂ h ↦ by
    obtain ⟨x₁, rfl⟩ := Quotient.exists_rep ω₁; obtain ⟨x₂, rfl⟩ := Quotient.exists_rep ω₂
    obtain ⟨σ₁, rfl⟩ := Quotient.exists_rep x₁; obtain ⟨σ₂, rfl⟩ := Quotient.exists_rep x₂
    change typeOfSym (multSym m (lam ∘ ⇑σ₁)) = typeOfSym (multSym m (lam ∘ ⇑σ₂)) at h
    rw [typeOfSym_eq_iff, hasSameType_multSym_iff hm (hlam.comp σ₁.injective)
      (hlam.comp σ₂.injective)] at h; obtain ⟨τ, hτ, hw⟩ := h
    have hh_mem : σ₁ * τ⁻¹ * σ₂⁻¹ ∈ H := (mem_weightedAut_iff G _).mpr fun u v ↦ by
      by_cases huv : u = v; · subst huv; simp
      · rw [diagonalValuationGraph_weight_of_ne hlam huv,
          diagonalValuationGraph_weight_of_ne hlam ((σ₁ * τ⁻¹ * σ₂⁻¹).injective.ne huv)]
        have h' := hw (τ⁻¹ (σ₂⁻¹ u)) (τ⁻¹ (σ₂⁻¹ v))
          (fun heq ↦ huv (σ₂.symm.injective (τ⁻¹.injective heq)))
        simpa [Equiv.Perm.mul_apply] using h'.symm
    exact Quotient.sound ⟨⟨σ₁ * τ⁻¹ * σ₂⁻¹, hh_mem⟩, by
      change ((σ₁ * τ⁻¹ * σ₂⁻¹ * σ₂ : Equiv.Perm (Fin g)) : X) = (σ₁ : X)
      rw [mul_assoc, inv_mul_cancel, mul_one, QuotientGroup.eq,
        show (σ₁ * τ⁻¹)⁻¹ * σ₁ = τ by simp [mul_assoc]]; exact hτ⟩
  have hsum_bij : ∑ T ∈ (Finset.univ : Finset (Equiv.Perm (Fin g))).image
      (fun σ : Equiv.Perm (Fin g) ↦ typeOfSym (multSym m (lam ∘ ⇑σ))),
      typeClassCount (∑ i, m i) p k T = ∑ ω : Ω, typeClassCount (∑ i, m i) p k (ψ ω) := by
    symm; refine Finset.sum_bij (fun ω _ ↦ ψ ω) (fun ω _ ↦ ?_) (fun _ _ _ _ h ↦ hψ_inj h)
      (fun T hT ↦ ?_) (fun _ _ ↦ rfl)
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep ω; obtain ⟨σ, rfl⟩ := Quotient.exists_rep x
      exact Finset.mem_image_of_mem _ (Finset.mem_univ σ)
    · rw [Finset.mem_image] at hT; obtain ⟨σ, _, rfl⟩ := hT
      exact ⟨Quotient.mk (MulAction.orbitRel H X) (σ : X), Finset.mem_univ _, rfl⟩
  have hterm : ∀ ω : Ω, typeClassCount (∑ i, m i) p k (ψ ω) =
      Nat.card (MulAction.orbit H ω.out) * isoClassCount G p k := fun ω ↦ by
    let σ : Equiv.Perm (Fin g) := ω.out.out
    let Gσ := diagonalValuationGraph (lam ∘ ⇑σ) (hlam.comp σ.injective)
    have hσ : (σ : X) = ω.out := Quotient.out_eq' ω.out
    have hψω : ψ ω = typeOfSym (multSym m (lam ∘ ⇑σ)) := by
      have hq : Quotient.mk (MulAction.orbitRel H X) (σ : X) = ω := hσ ▸ Quotient.out_eq' ω
      rw [← hq]; rfl
    have hconj_H : (WeightedAut Gσ).map (MulAut.conj σ).toMonoidHom = H := by
      ext τ; simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, mem_weightedAut_iff]
      constructor
      · rintro ⟨ρ, hρ, rfl⟩ u v; by_cases huv : u = v; · subst huv; simp
        · have h := hρ (σ⁻¹ u) (σ⁻¹ v)
          rw [diagonalValuationGraph_weight_of_ne (hlam.comp σ.injective) (σ⁻¹.injective.ne huv),
            diagonalValuationGraph_weight_of_ne (hlam.comp σ.injective)
              (ρ.injective.ne (σ⁻¹.injective.ne huv))] at h
          change G.weight (σ (ρ (σ⁻¹ u))) (σ (ρ (σ⁻¹ v))) = G.weight u v
          rw [diagonalValuationGraph_weight_of_ne hlam huv, diagonalValuationGraph_weight_of_ne
            hlam (fun heq ↦ huv (σ⁻¹.injective (ρ.injective (σ.injective heq))))]
          simpa [Function.comp_apply] using h
      · intro hτ; refine ⟨σ⁻¹ * τ * σ, fun u v ↦ ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
        by_cases huv : u = v; · subst huv; simp
        · rw [diagonalValuationGraph_weight_of_ne (hlam.comp σ.injective) huv,
            diagonalValuationGraph_weight_of_ne (hlam.comp σ.injective)
              ((σ⁻¹ * τ * σ).injective.ne huv)]
          have h := hτ (σ u) (σ v)
          change G.weight (τ (σ u)) (τ (σ v)) = G.weight (σ u) (σ v) at h
          rw [diagonalValuationGraph_weight_of_ne hlam (σ.injective.ne huv),
            diagonalValuationGraph_weight_of_ne hlam (τ.injective.ne (σ.injective.ne huv))] at h
          simpa [Equiv.Perm.mul_apply] using h
    have hconj_M : (MultiplicityAut m).map (MulAut.conj σ).toMonoidHom =
        MultiplicityAut (fun i ↦ m (σ⁻¹ i)) := by
      ext τ; simp only [Subgroup.mem_map, MulEquiv.toMonoidHom_eq_coe, mem_multiplicityAut_iff]
      constructor
      · rintro ⟨ρ, hρ, rfl⟩ i; simpa [MulAut.conj_apply, Equiv.Perm.mul_apply] using hρ (σ⁻¹ i)
      · intro hτ; refine ⟨σ⁻¹ * τ * σ, fun i ↦ ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
        simpa [Equiv.Perm.mul_apply] using hτ (σ i)
    have hrel_eq : (MultiplicityAut m).relIndex (WeightedAut Gσ) =
        (MultiplicityAut (fun i ↦ m (σ⁻¹ i))).relIndex H := by
      have hinj : Function.Injective (MulAut.conj σ).toMonoidHom := (MulAut.conj σ).injective
      have hmap := Subgroup.relIndex_map_map_of_injective (MultiplicityAut m) (WeightedAut Gσ) hinj
      rw [hconj_H, hconj_M] at hmap; exact hmap.symm
    have hstab_card : Fintype.card ↥(MulAction.stabilizer H ω.out) =
        Nat.card ↥(MultiplicityAut (fun i ↦ m (σ⁻¹ i)) ⊓ H) := by
      rw [Nat.card_eq_fintype_card]; refine Fintype.card_congr
        ⟨fun ⟨⟨h, hh⟩, hmem⟩ ↦ ⟨h, (mem_multiplicityAut_iff _ h).mpr fun i ↦ by
            rw [MulAction.mem_stabilizer_iff, ← hσ] at hmem
            change ((h * σ : Equiv.Perm (Fin g)) : X) = (σ : X) at hmem
            have hq' := (MultiplicityAut m).inv_mem (QuotientGroup.eq.mp hmem)
            rw [show ((h * σ)⁻¹ * σ)⁻¹ = σ⁻¹ * h * σ from by simp [mul_assoc]] at hq'
            simpa [Equiv.Perm.mul_apply] using (mem_multiplicityAut_iff m _).mp hq' (σ⁻¹ i), hh⟩,
         fun ⟨h, hmem, hh⟩ ↦ ⟨⟨h, hh⟩, by
            rw [MulAction.mem_stabilizer_iff, ← hσ]; change ((h * σ : _) : X) = (σ : X)
            rw [QuotientGroup.eq, show (h * σ)⁻¹ * σ = (σ⁻¹ * h * σ)⁻¹ by simp [mul_assoc],
              Subgroup.inv_mem_iff, mem_multiplicityAut_iff]
            intro j
            simpa [Equiv.Perm.mul_apply] using (mem_multiplicityAut_iff _ h).mp hmem (σ j)⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
    have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H ω.out
    have h3 := Subgroup.relIndex_mul_card (MultiplicityAut (fun i ↦ m (σ⁻¹ i))) H
    rw [Nat.card_eq_fintype_card (α := ↥H), ← h1, ← hstab_card,
      ← Nat.card_eq_fintype_card (α := ↥(MulAction.orbit H ω.out))] at h3
    rw [hψω, card_typeClassCount_eq_relIndex_mul (hlam.comp σ.injective) hm,
      isoClassCount_comp_perm hlam σ, hrel_eq, Nat.eq_of_mul_eq_mul_right Fintype.card_pos h3]
  rw [hsum_bij]; simp_rw [hterm, ← Finset.sum_mul]; congr 1
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk (MulAction.orbitRel H X)) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card] at hfib
  rw [hfib]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [show ({x : X | Quotient.mk (MulAction.orbitRel H X) x = ω} : Finset X).card =
      Nat.card {x : X // Quotient.mk (MulAction.orbitRel H X) x = ω} from by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype], Nat.card_congr
      (⟨fun ⟨x, hx⟩ ↦ ⟨x, Quotient.exact (hx.trans (Quotient.out_eq' ω).symm)⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, (Quotient.sound hx).trans (Quotient.out_eq' ω)⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        {x : X // Quotient.mk (MulAction.orbitRel H X) x = ω} ≃ MulAction.orbit H ω.out)]

private def w3Mat : Fin 3 → Fin 3 → ℕ := ![![0, 0, 1], ![0, 0, 0], ![1, 0, 0]]
private def tree3 : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨by intro u v h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩
private instance : DecidableRel tree3.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- Concrete counterexample over `ZMod 9` (`lam = ![0, 1, 3]`, `m = ![2, 1, 1]`):
`typeClassCount 4 3 2 (typeOfSym (multSym m lam)) = 108`, whereas
`(MultiplicityAut m).index * isoClassCount G 3 2 = 3 * 54 = 162`. -/
theorem thm_multiple_erratum_zmod_nine :
    let lam : Fin 3 → ZMod 9 := ![0, 1, 3]
    let m : Fin 3 → ℕ := ![2, 1, 1]
    have hlam : Function.Injective lam := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    let G := diagonalValuationGraph (p := 3) (k := 2) lam hlam
    isoClassCount G 3 2 = 54 ∧ (MultiplicityAut m).relIndex (WeightedAut G) = 2 ∧
      (MultiplicityAut m).index = 3 ∧ typeClassCount 4 3 2 (typeOfSym (multSym m lam)) = 108 ∧
      typeClassCount 4 3 2 (typeOfSym (multSym m lam)) ≠
        (MultiplicityAut m).index * isoClassCount G 3 2 := by
  intro lam m hlam G; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hw_eval : ∀ i j : Fin 3, G.weight i j = w3Mat i j := fun i j ↦ by
    have h01 : G.weight 0 1 = 0 := by
      rw [diagonalValuationGraph_weight_of_ne hlam (by decide)]
      exact pVal_zmod_eq_of_val (q := 8) (l := 0) (by decide) (by decide) (by decide)
    have h12 : G.weight 1 2 = 0 := by
      rw [diagonalValuationGraph_weight_of_ne hlam (by decide)]
      exact pVal_zmod_eq_of_val (q := 7) (l := 0) (by decide) (by decide) (by decide)
    have h02 : G.weight 0 2 = 1 := by
      rw [diagonalValuationGraph_weight_of_ne hlam (by decide)]
      exact pVal_zmod_eq_of_val (q := 2) (l := 1) (by decide) (by decide) (by decide)
    fin_cases i <;> fin_cases j <;> first
      | exact G.weight_diag _ | exact h01 | exact h12 | exact h02
      | exact (G.weight_comm _ _).trans h01 | exact (G.weight_comm _ _).trans h12
      | exact (G.weight_comm _ _).trans h02
  have hsw : G.symWeight = Sym2.lift ⟨w3Mat, by decide⟩ := funext fun e ↦ by
    induction e using Sym2.ind with | _ i j => exact hw_eval i j
  have hAut_card : Nat.card (WeightedAut G) = 2 := by
    rw [Nat.card_congr (⟨fun ⟨σ, h⟩ ↦ ⟨σ, fun u v ↦ by
          simpa [hw_eval] using (mem_weightedAut_iff G σ).mp h u v⟩,
        fun ⟨σ, h⟩ ↦ ⟨σ, (mem_weightedAut_iff G σ).mpr fun u v ↦ by simpa [hw_eval] using h u v⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        ↥(WeightedAut G) ≃ {σ : Equiv.Perm (Fin 3) // ∀ u v, w3Mat (σ u) (σ v) = w3Mat u v}),
      Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hAM_card : Nat.card ↥(WeightedAut G ⊓ MultiplicityAut m) = 1 := by
    rw [Nat.card_congr (⟨fun ⟨σ, h1, h2⟩ ↦ ⟨σ,
          (fun u v ↦ by simpa [hw_eval] using (mem_weightedAut_iff G σ).mp h1 u v),
          (mem_multiplicityAut_iff m σ).mp h2⟩,
        fun ⟨σ, h1, h2⟩ ↦ ⟨σ,
          (mem_weightedAut_iff G σ).mpr fun u v ↦ by simpa [hw_eval] using h1 u v,
          (mem_multiplicityAut_iff m σ).mpr h2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ : ↥(WeightedAut G ⊓ MultiplicityAut m) ≃
          {σ : Equiv.Perm (Fin 3) // (∀ u v, w3Mat (σ u) (σ v) = w3Mat u v) ∧ ∀ i, m (σ i) = m i}),
      Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hM_card : Nat.card (MultiplicityAut m) = 2 := by
    rw [Nat.card_congr (⟨fun ⟨σ, h⟩ ↦ ⟨σ, (mem_multiplicityAut_iff m σ).mp h⟩,
        fun ⟨σ, h⟩ ↦ ⟨σ, (mem_multiplicityAut_iff m σ).mpr h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
        ↥(MultiplicityAut m) ≃ {σ : Equiv.Perm (Fin 3) // ∀ i, m (σ i) = m i}),
      Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  have hrel : (MultiplicityAut m).relIndex (WeightedAut G) = 2 := by
    have hidx := Subgroup.relIndex_mul_card (MultiplicityAut m) (WeightedAut G)
    rw [inf_comm, hAM_card, hAut_card, mul_one] at hidx; exact hidx
  have hMidx : (MultiplicityAut m).index = 3 := by
    have hidx := (MultiplicityAut m).index_mul_card
    rw [hM_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin] at hidx
    norm_num [Nat.factorial] at hidx; omega
  have hTconn : tree3.Connected := ⟨fun u v ↦ by
    have h2 : ∀ x : Fin 3, tree3.Reachable 2 x := fun x ↦ by
      fin_cases x; exacts [SimpleGraph.Adj.reachable (by decide),
        SimpleGraph.Adj.reachable (by decide), .refl 2]
    exact (h2 u).symm.trans (h2 v)⟩
  have hT0 : ∀ u v : Fin 3, (tree3 ⊓ G.thresholdGraph 0).Reachable u v :=
    (hTconn.mono (show tree3 ≤ tree3 ⊓ G.thresholdGraph 0 from
      fun _ _ hxy ↦ ⟨hxy, hxy.ne, Nat.zero_le _⟩)).preconnected
  have h02 : (tree3 ⊓ G.thresholdGraph 1).Adj 0 2 := ⟨by decide, by decide, by rw [hw_eval]; decide⟩
  have hr1 : ∀ u v : Fin 3,
      (tree3 ⊓ G.thresholdGraph 1).Reachable u v ↔ (![0, 1, 0] : Fin 3 → Fin 2) u = ![0, 1, 0] v :=
    fun u v ↦ ⟨walk_comp_eq_of_adj (![0, 1, 0] : Fin 3 → Fin 2) fun x y hxy ↦ by
        have hw : 1 ≤ w3Mat x y := hw_eval x y ▸ hxy.2.2; clear hxy; revert x y hw; decide,
      fun h ↦ by fin_cases u <;> fin_cases v <;> first
        | exact .refl _ | exact absurd h (by decide)
        | exact h02.reachable | exact h02.symm.reachable⟩
  have hperm : IsPermissibleSpanningTree G tree3 :=
    ⟨SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hTconn, by simp_rw [Nat.card_eq_fintype_card]; rw [← tree3.edgeFinset_card]; decide⟩,
    fun a u v ↦ ⟨fun hr ↦ by
      rcases a with _ | _ | a
      · exact hT0 u v
      · exact (hr1 u v).mpr (walk_comp_eq_of_adj (![0, 1, 0] : Fin 3 → Fin 2) (fun x y hxy ↦ by
          have hw : 1 ≤ w3Mat x y := hw_eval x y ▸ hxy.2; clear hxy; revert x y hw; decide) hr)
      · by_cases huv : u = v; · subst huv; exact .refl _
        · have hge := (G.thresholdGraph_clique_of_reachable (a + 2) huv hr).2
          rw [hw_eval] at hge; have h2 : 2 ≤ w3Mat u v := by omega
          clear hr hge huv; exact absurd h2 (by revert u v; decide),
      fun hr ↦ hr.mono inf_le_right⟩⟩
  have hdw : distinctWeights G = {0, 1} := by
    ext w; rw [mem_distinctWeights_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, fun h ↦ h.elim (fun e ↦ ⟨0, 1, by decide, e ▸ by rw [hw_eval]; decide⟩)
      (fun e ↦ ⟨0, 2, by decide, e ▸ by rw [hw_eval]; decide⟩)⟩
    rintro ⟨u, v, _, rfl⟩; rw [hw_eval]
    exact (by revert u v; decide : ∀ u v : Fin 3, w3Mat u v = 0 ∨ w3Mat u v = 1) u v
  have hp0 := prod_linkedCells_eq_prod_of_map 0 (G := G) (T := tree3)
    (fun L ↦ ∏ i ∈ Finset.Icc 1 L.card, (3 ^ (2 - 0) - i * 3 ^ (2 - 0 - 1))) (by simp)
    (fun _ ↦ (0 : Fin 1)) (fun k ↦ ⟨0, by fin_cases k; rfl⟩)
    fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ hT0 u v⟩
  have hp1 := prod_linkedCells_eq_prod_of_map 1 (G := G) (T := tree3)
    (fun L ↦ ∏ i ∈ Finset.Icc 1 L.card, (3 ^ (2 - 1) - i * 3 ^ (2 - 1 - 1))) (by simp)
    (![0, 1, 0] : Fin 3 → Fin 2) (fun k ↦ by fin_cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩]) hr1
  have hiso : isoClassCount G 3 2 = 54 := by
    have hprod := card_isoClassCount_eq_linked_prod G 3 2 (by decide)
      (fun u v huv ↦ diagonalValuationGraph_weight_lt hlam huv) hperm
    rw [hAut_card, hdw, Finset.prod_pair (by decide), hp0, hp1, hsw,
      show (∏ k : Fin 1, ∏ i ∈ Finset.Icc 1 ((Finset.univ.filter fun e : Sym2 (Fin 3) ↦
          e ∈ tree3.edgeFinset ∧ Sym2.lift ⟨w3Mat, by decide⟩ e = 0).filter
          fun e ↦ ∀ v ∈ e, (0 : Fin 1) = k).card, (3 ^ (2 - 0) - i * 3 ^ (2 - 0 - 1))) = 6
        from by decide,
      show (∏ k : Fin 2, ∏ i ∈ Finset.Icc 1 ((Finset.univ.filter fun e : Sym2 (Fin 3) ↦
          e ∈ tree3.edgeFinset ∧ Sym2.lift ⟨w3Mat, by decide⟩ e = 1).filter
          fun e ↦ ∀ v ∈ e, (![0, 1, 0] : Fin 3 → Fin 2) v = k).card,
          (3 ^ (2 - 1) - i * 3 ^ (2 - 1 - 1))) = 2 from by decide] at hprod; omega
  have hmult : typeClassCount 4 3 2 (typeOfSym (multSym m lam)) = 108 := by
    have hm_pos : ∀ i, 1 ≤ m i := fun i ↦ by fin_cases i <;> decide
    have ht := card_typeClassCount_eq_relIndex_mul (p := 3) (k := 2) hlam hm_pos
    change typeClassCount 4 3 2 (typeOfSym (multSym m lam)) = _ at ht; rw [ht, hrel, hiso]
  refine ⟨hiso, hrel, hMidx, hmult, ?_⟩; rw [hmult, hMidx, hiso]; omega

end MultiplicityExtension

/-! ### 2. Explicit `M_6(\mathbb{Z}_{27})` Valuation-Graph Example -/

section ExampleMSixZModTwentySeven

private def w6Mat : Fin 6 → Fin 6 → ℕ :=
  ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 2],
    ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 1], ![0, 0, 2, 0, 1, 0]]
private def adj6Mat : Fin 6 → Fin 6 → Bool :=
  ![![false, true, false, false, false, false], ![true, false, true, true, false, false],
    ![false, true, false, false, true, true], ![false, true, false, false, false, false],
    ![false, false, true, false, false, false], ![false, false, true, false, false, false]]
private def tree6 : SimpleGraph (Fin 6) where
  Adj u v := adj6Mat u v = true
  symm := ⟨by intro u v h; revert u v h; decide⟩
  loopless := ⟨fun x h ↦ by revert x h; decide⟩
private instance : DecidableRel tree6.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adj6Mat u v = true))
private def c1Vec : Fin 6 → Fin 3 := ![0, 1, 2, 1, 2, 2]
private def c2Vec : Fin 6 → Fin 5 := ![0, 1, 2, 3, 4, 2]

/-- For `d = ![0, 1, 2, 4, 5, 11]` in `ZMod 27`, its valuation graph `G` has
`Nat.card (WeightedAut G) = 4`, `distinctWeights G = {0, 1, 2}`, and
`isoClassCount G 3 3 = 78732`. -/
theorem m6_zmod_27_valuationGraph_example :
    let d : Fin 6 → ZMod 27 := ![0, 1, 2, 4, 5, 11]
    have hd : Function.Injective d := fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
    let G := diagonalValuationGraph (p := 3) (k := 3) d hd
    Nat.card (WeightedAut G) = 4 ∧ distinctWeights G = {0, 1, 2} ∧
      isoClassCount G 3 3 = 78732 := by
  intro d hd G; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hw_eval : ∀ i j : Fin 6, G.weight i j = w6Mat i j := fun i j ↦ by
    have hw0 : i ≠ j → (d i - d j).val % 3 ≠ 0 → G.weight i j = 0 := fun hij hmod ↦ by
      rw [diagonalValuationGraph_weight_of_ne hd hij]
      exact pVal_zmod_eq_of_val (l := 0) (q := (d i - d j).val) (by decide) (by simp)
        (Nat.dvd_iff_mod_eq_zero.not.mpr hmod)
    have hw1 : ∀ {q : ℕ}, i ≠ j → (d i - d j).val = q * 3 → ¬ 3 ∣ q → G.weight i j = 1 :=
      fun {q} hij hq hnd ↦ by
        rw [diagonalValuationGraph_weight_of_ne hd hij]
        exact pVal_zmod_eq_of_val (l := 1) (q := q) (by decide) (by simpa using hq) hnd
    have hw2 : ∀ {q : ℕ}, i ≠ j → (d i - d j).val = q * 9 → ¬ 3 ∣ q → G.weight i j = 2 :=
      fun {q} hij hq hnd ↦ by
        rw [diagonalValuationGraph_weight_of_ne hd hij]
        exact pVal_zmod_eq_of_val (l := 2) (q := q) (by decide) (by simpa using hq) hnd
    fin_cases i <;> fin_cases j <;> first
      | exact G.weight_diag _ | exact hw0 (by decide) (by decide)
      | exact hw1 (q := 8) (by decide) (by decide) (by decide)
      | exact hw1 (q := 1) (by decide) (by decide) (by decide)
      | exact hw1 (q := 7) (by decide) (by decide) (by decide)
      | exact hw1 (q := 2) (by decide) (by decide) (by decide)
      | exact hw2 (q := 2) (by decide) (by decide) (by decide)
      | exact hw2 (q := 1) (by decide) (by decide) (by decide)
  have hsw : G.symWeight = Sym2.lift ⟨w6Mat, by decide⟩ := funext fun e ↦ by
    induction e using Sym2.ind with | _ i j => exact hw_eval i j
  have h25_tbl : ∀ a b : Fin 6, w6Mat a b = 2 → (a = 2 ∧ b = 5) ∨ (a = 5 ∧ b = 2) := by decide
  have h4_tbl : ∀ c : Fin 6, w6Mat c 2 = 1 → w6Mat c 5 = 1 → c = 4 := by decide
  have h0_tbl : ∀ a : Fin 6, (∀ x, w6Mat a x = 0) → a = 0 := by decide
  have h13_tbl : ∀ a b : Fin 6, w6Mat a b = 1 →
      a ≠ 2 → a ≠ 4 → a ≠ 5 → b ≠ 2 → b ≠ 4 → b ≠ 5 → (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
    decide
  have hAut_mem : ∀ σ : Equiv.Perm (Fin 6), σ ∈ WeightedAut G ↔
      σ = 1 ∨ σ = Equiv.swap 1 3 ∨ σ = Equiv.swap 2 5 ∨
        σ = Equiv.swap 1 3 * Equiv.swap 2 5 := fun σ ↦ by
    rw [mem_weightedAut_iff]; constructor
    · intro hσ
      have h25 := h25_tbl (σ 2) (σ 5) (by
        have h := hσ 2 5; rw [hw_eval, hw_eval] at h; exact h.trans (by decide))
      have h4 : σ 4 = 4 := by
        have h42 := hσ 4 2; have h45 := hσ 4 5; rw [hw_eval, hw_eval] at h42 h45
        rcases h25 with ⟨h2, h5⟩ | ⟨h2, h5⟩
        · exact h4_tbl (σ 4) (h2 ▸ h42.trans (by decide)) (h5 ▸ h45.trans (by decide))
        · exact h4_tbl (σ 4) (h5 ▸ h45.trans (by decide)) (h2 ▸ h42.trans (by decide))
      have h0 : σ 0 = 0 := h0_tbl (σ 0) fun x ↦ by
        obtain ⟨j, rfl⟩ := σ.surjective x; have h := hσ 0 j; rw [hw_eval, hw_eval] at h
        exact h.trans (by fin_cases j <;> decide)
      have hi25 : ∀ i : Fin 6, i ≠ 2 → i ≠ 5 → σ i ≠ 2 ∧ σ i ≠ 5 := fun i hi2 hi5 ↦ by
        rcases h25 with ⟨h2, h5⟩ | ⟨h2, h5⟩
        · exact ⟨fun h ↦ hi2 (σ.injective (h.trans h2.symm)),
            fun h ↦ hi5 (σ.injective (h.trans h5.symm))⟩
        · exact ⟨fun h ↦ hi5 (σ.injective (h.trans h5.symm)),
            fun h ↦ hi2 (σ.injective (h.trans h2.symm))⟩
      have hi4 : ∀ i : Fin 6, i ≠ 4 → σ i ≠ 4 := fun i hi4 h ↦ hi4 (σ.injective (h.trans h4.symm))
      have h13 : (σ 1 = 1 ∧ σ 3 = 3) ∨ (σ 1 = 3 ∧ σ 3 = 1) := by
        have h := hσ 1 3; rw [hw_eval, hw_eval] at h
        exact h13_tbl (σ 1) (σ 3) (h.trans (by decide)) (hi25 1 (by decide) (by decide)).1
          (hi4 1 (by decide)) (hi25 1 (by decide) (by decide)).2
          (hi25 3 (by decide) (by decide)).1 (hi4 3 (by decide)) (hi25 3 (by decide) (by decide)).2
      have hs13 : ∀ k : Fin 6, Equiv.swap (1 : Fin 6) 3 k = ![0, 3, 2, 1, 4, 5] k := by decide
      have hs25 : ∀ k : Fin 6, Equiv.swap (2 : Fin 6) 5 k = ![0, 1, 5, 3, 4, 2] k := by decide
      have hs1325 : ∀ k : Fin 6,
          ((Equiv.swap (1 : Fin 6) 3 * Equiv.swap 2 5 : Equiv.Perm (Fin 6)) k) =
            ![0, 3, 5, 1, 4, 2] k := by decide
      rcases h13 with ⟨h1, h3⟩ | ⟨h1, h3⟩ <;> rcases h25 with ⟨h2, h5⟩ | ⟨h2, h5⟩
      · left; ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4, h5]
      · right; right; left; ext i; fin_cases i <;> simp [hs25, h0, h1, h2, h3, h4, h5]
      · right; left; ext i; fin_cases i <;> simp [hs13, h0, h1, h2, h3, h4, h5]
      · right; right; right; ext i; fin_cases i <;> simp [hs1325, h0, h1, h2, h3, h4, h5]
    · rintro (rfl | rfl | rfl | rfl) u v
      · rfl
      all_goals rw [hw_eval, hw_eval]; revert u v; decide
  have hAut_card : Nat.card (WeightedAut G) = 4 := by
    let P := {σ : Equiv.Perm (Fin 6) //
      σ = 1 ∨ σ = Equiv.swap 1 3 ∨ σ = Equiv.swap 2 5 ∨ σ = Equiv.swap 1 3 * Equiv.swap 2 5}
    have eP : P ≃ Bool × Bool :=
      { toFun := fun σ ↦ (decide (σ.1 1 = 1), decide (σ.1 2 = 2))
        invFun := fun b ↦
          if b.1 then
            if b.2 then ⟨1, Or.inl rfl⟩ else ⟨Equiv.swap 2 5, Or.inr (Or.inr (Or.inl rfl))⟩
          else if b.2 then ⟨Equiv.swap 1 3, Or.inr (Or.inl rfl)⟩
            else ⟨Equiv.swap 1 3 * Equiv.swap 2 5, Or.inr (Or.inr (Or.inr rfl))⟩
        left_inv := fun ⟨σ, hσ⟩ ↦ Subtype.ext (by
          rcases hσ with rfl | rfl | rfl | rfl; · rfl
          all_goals decide)
        right_inv := fun ⟨b1, b2⟩ ↦ by cases b1 <;> cases b2 <;> decide }
    rw [Nat.card_congr (⟨fun ⟨σ, h⟩ ↦ ⟨σ, (hAut_mem σ).mp h⟩,
        fun ⟨σ, h⟩ ↦ ⟨σ, (hAut_mem σ).mpr h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ : ↥(WeightedAut G) ≃ P),
      Nat.card_congr eP, Nat.card_eq_fintype_card]; decide
  have hTconn : tree6.Connected := ⟨fun u v ↦ by
    have h0 : ∀ x : Fin 6, tree6.Reachable 0 x := fun x ↦ by
      have h01 : tree6.Adj 0 1 := by decide
      have h12 : tree6.Adj 1 2 := by decide
      have h13 : tree6.Adj 1 3 := by decide
      have h24 : tree6.Adj 2 4 := by decide
      have h25 : tree6.Adj 2 5 := by decide
      fin_cases x; exacts [.refl 0, h01.reachable, h01.reachable.trans h12.reachable,
        h01.reachable.trans h13.reachable, h01.reachable.trans (h12.reachable.trans h24.reachable),
        h01.reachable.trans (h12.reachable.trans h25.reachable)]
    exact (h0 u).symm.trans (h0 v)⟩
  have hT0 : ∀ u v : Fin 6, (tree6 ⊓ G.thresholdGraph 0).Reachable u v :=
    (hTconn.mono (show tree6 ≤ tree6 ⊓ G.thresholdGraph 0 from
      fun _ _ hxy ↦ ⟨hxy, hxy.ne, Nat.zero_le _⟩)).preconnected
  have h13 : (tree6 ⊓ G.thresholdGraph 1).Adj 1 3 := ⟨by decide, by decide, by rw [hw_eval]; decide⟩
  have h24 : (tree6 ⊓ G.thresholdGraph 1).Adj 2 4 := ⟨by decide, by decide, by rw [hw_eval]; decide⟩
  have h25₁ : (tree6 ⊓ G.thresholdGraph 1).Adj 2 5 :=
    ⟨by decide, by decide, by rw [hw_eval]; decide⟩
  have h25₂ : (tree6 ⊓ G.thresholdGraph 2).Adj 2 5 :=
    ⟨by decide, by decide, by rw [hw_eval]; decide⟩
  have hr1 : ∀ u v, (tree6 ⊓ G.thresholdGraph 1).Reachable u v ↔ c1Vec u = c1Vec v := fun u v ↦
    ⟨walk_comp_eq_of_adj c1Vec fun x y hxy ↦ by
        have hw : 1 ≤ w6Mat x y := hw_eval x y ▸ hxy.2.2; clear hxy; revert x y hw; decide,
      fun h ↦ by fin_cases u <;> fin_cases v <;> first
        | exact .refl _ | exact absurd h (by decide)
        | exact h13.reachable | exact h13.symm.reachable | exact h24.reachable
        | exact h24.symm.reachable | exact h25₁.reachable | exact h25₁.symm.reachable
        | exact h24.symm.reachable.trans h25₁.reachable
        | exact h25₁.symm.reachable.trans h24.reachable⟩
  have hr2 : ∀ u v, (tree6 ⊓ G.thresholdGraph 2).Reachable u v ↔ c2Vec u = c2Vec v := fun u v ↦
    ⟨walk_comp_eq_of_adj c2Vec fun x y hxy ↦ by
        have hw : 2 ≤ w6Mat x y := hw_eval x y ▸ hxy.2.2; clear hxy; revert x y hw; decide,
      fun h ↦ by fin_cases u <;> fin_cases v <;> first
        | exact .refl _ | exact absurd h (by decide)
        | exact h25₂.reachable | exact h25₂.symm.reachable⟩
  have hperm : IsPermissibleSpanningTree G tree6 :=
    ⟨SimpleGraph.isTree_iff_connected_and_card.mpr
      ⟨hTconn, by simp_rw [Nat.card_eq_fintype_card]; rw [← tree6.edgeFinset_card]; decide⟩,
    fun a u v ↦ ⟨fun hr ↦ by
      rcases a with _ | _ | _ | a
      · exact hT0 u v
      · exact (hr1 u v).mpr (walk_comp_eq_of_adj c1Vec (fun x y hxy ↦ by
          have hw : 1 ≤ w6Mat x y := hw_eval x y ▸ hxy.2; clear hxy; revert x y hw; decide) hr)
      · exact (hr2 u v).mpr (walk_comp_eq_of_adj c2Vec (fun x y hxy ↦ by
          have hw : 2 ≤ w6Mat x y := hw_eval x y ▸ hxy.2; clear hxy; revert x y hw; decide) hr)
      · by_cases huv : u = v; · subst huv; exact .refl _
        · have hge := (G.thresholdGraph_clique_of_reachable (a + 3) huv hr).2
          rw [hw_eval] at hge; have h3 : 3 ≤ w6Mat u v := by omega
          clear hr hge huv; exact absurd h3 (by revert u v; decide),
      fun hr ↦ hr.mono inf_le_right⟩⟩
  have hdw : distinctWeights G = {0, 1, 2} := by
    ext w; rw [mem_distinctWeights_iff]; simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, by
      rintro (rfl | rfl | rfl)
      exacts [⟨0, 1, by decide, by rw [hw_eval]; decide⟩,
        ⟨1, 3, by decide, by rw [hw_eval]; decide⟩, ⟨2, 5, by decide, by rw [hw_eval]; decide⟩]⟩
    rintro ⟨u, v, _, rfl⟩; rw [hw_eval]
    exact (by revert u v; decide : ∀ u v : Fin 6,
      w6Mat u v = 0 ∨ w6Mat u v = 1 ∨ w6Mat u v = 2) u v
  have hp0 := prod_linkedCells_eq_prod_of_map 0 (G := G) (T := tree6)
    (fun L ↦ ∏ i ∈ Finset.Icc 1 L.card, (3 ^ (3 - 0) - i * 3 ^ (3 - 0 - 1))) (by simp)
    (fun _ ↦ (0 : Fin 1)) (fun k ↦ ⟨0, by fin_cases k; rfl⟩)
    fun u v ↦ ⟨fun _ ↦ rfl, fun _ ↦ hT0 u v⟩
  have hp1 := prod_linkedCells_eq_prod_of_map 1 (G := G) (T := tree6)
    (fun L ↦ ∏ i ∈ Finset.Icc 1 L.card, (3 ^ (3 - 1) - i * 3 ^ (3 - 1 - 1))) (by simp)
    c1Vec (fun k ↦ by fin_cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]) hr1
  have hp2 := prod_linkedCells_eq_prod_of_map 2 (G := G) (T := tree6)
    (fun L ↦ ∏ i ∈ Finset.Icc 1 L.card, (3 ^ (3 - 2) - i * 3 ^ (3 - 2 - 1))) (by simp)
    c2Vec (fun k ↦ by fin_cases k; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]) hr2
  have hiso : isoClassCount G 3 3 = 78732 := by
    have hprod := card_isoClassCount_eq_linked_prod G 3 3 (by decide)
      (fun u v huv ↦ diagonalValuationGraph_weight_lt hd huv) hperm
    rw [hAut_card, hdw, Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      hp0, hp1, hp2, hsw,
      show (∏ k : Fin 1, ∏ i ∈ Finset.Icc 1 ((Finset.univ.filter fun e : Sym2 (Fin 6) ↦
          e ∈ tree6.edgeFinset ∧ Sym2.lift ⟨w6Mat, by decide⟩ e = 0).filter
          fun e ↦ ∀ v ∈ e, (0 : Fin 1) = k).card, (3 ^ (3 - 0) - i * 3 ^ (3 - 0 - 1))) = 162
        from by decide,
      show (∏ k : Fin 3, ∏ i ∈ Finset.Icc 1 ((Finset.univ.filter fun e : Sym2 (Fin 6) ↦
          e ∈ tree6.edgeFinset ∧ Sym2.lift ⟨w6Mat, by decide⟩ e = 1).filter
          fun e ↦ ∀ v ∈ e, c1Vec v = k).card, (3 ^ (3 - 1) - i * 3 ^ (3 - 1 - 1))) = 36
        from by decide,
      show (∏ k : Fin 5, ∏ i ∈ Finset.Icc 1 ((Finset.univ.filter fun e : Sym2 (Fin 6) ↦
          e ∈ tree6.edgeFinset ∧ Sym2.lift ⟨w6Mat, by decide⟩ e = 2).filter
          fun e ↦ ∀ v ∈ e, c2Vec v = k).card, (3 ^ (3 - 2) - i * 3 ^ (3 - 2 - 1))) = 2
        from by decide] at hprod; omega
  exact ⟨hAut_card, hdw, hiso⟩

end ExampleMSixZModTwentySeven

/-! ### 3. Automorphism Index and Valuation-Graph Realizability -/

section RealizabilityAndAutIndex

/-- Product of `Nat.card (WeightedAut G)` and `(WeightedAut G).index` equals
`Nat.factorial (Fintype.card V)`. -/
theorem natCard_weightedAut_mul_index {V : Type*} [Fintype V] (G : ValuationGraph V) :
    Nat.card (WeightedAut G) * (WeightedAut G).index = Nat.factorial (Fintype.card V) := by
  classical
  rw [mul_comm, Subgroup.index_mul_card, Nat.card_eq_fintype_card, Fintype.card_perm]

/-- Automorphism order `Nat.card (WeightedAut G)` equals
`Nat.factorial (Fintype.card V) / (WeightedAut G).index`. -/
theorem natCard_weightedAut_eq_factorial_div_index {V : Type*} [Fintype V]
    (G : ValuationGraph V) :
    Nat.card (WeightedAut G) = Nat.factorial (Fintype.card V) / (WeightedAut G).index := by
  have hmul := natCard_weightedAut_mul_index G
  have hpos : 0 < (WeightedAut G).index := by
    by_contra! hle
    have h0 : (WeightedAut G).index = 0 := Nat.eq_zero_of_le_zero hle
    rw [h0, mul_zero] at hmul
    exact (Nat.factorial_pos (Fintype.card V)).ne' hmul.symm
  rw [← hmul, Nat.mul_div_cancel _ hpos]

/-- `(WeightedAut G).index` equals the cardinality of the relabeling orbit of `G.weight` under
`Equiv.Perm V`. -/
theorem index_weightedAut_eq_card_relabelOrbit {V : Type*} (G : ValuationGraph V) :
    (WeightedAut G).index =
      Nat.card (Set.range fun σ : Equiv.Perm V ↦ fun u v ↦ G.weight (σ u) (σ v)) := by
  rw [Subgroup.index_eq_card]
  let S := Set.range fun σ : Equiv.Perm V ↦ fun u v ↦ G.weight (σ u) (σ v)
  let φ : (Equiv.Perm V ⧸ WeightedAut G) → S :=
    Quotient.lift (fun σ ↦ ⟨fun u v ↦ G.weight (σ⁻¹ u) (σ⁻¹ v), ⟨σ⁻¹, rfl⟩⟩) fun σ₁ σ₂ h ↦ by
      have hmem : σ₁⁻¹ * σ₂ ∈ WeightedAut G := QuotientGroup.eq.mp (Quotient.sound h)
      apply Subtype.ext
      ext u v
      have hw := (mem_weightedAut_iff G _).mp hmem (σ₂⁻¹ u) (σ₂⁻¹ v)
      simpa [Equiv.Perm.mul_apply] using hw
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    obtain ⟨σ₁, rfl⟩ := Quotient.exists_rep x
    obtain ⟨σ₂, rfl⟩ := Quotient.exists_rep y
    rw [QuotientGroup.eq, mem_weightedAut_iff]
    intro u v
    have heq := congrFun (congrFun (congrArg Subtype.val hxy) (σ₂ u)) (σ₂ v)
    simpa [φ, Equiv.Perm.mul_apply] using heq
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨w, σ, rfl⟩
    refine ⟨((σ⁻¹ : Equiv.Perm V) : Equiv.Perm V ⧸ WeightedAut G), Subtype.ext ?_⟩
    ext u v
    change G.weight ((σ⁻¹)⁻¹ u) ((σ⁻¹)⁻¹ v) = G.weight (σ u) (σ v)
    simp
  exact Nat.card_congr (Equiv.ofBijective φ ⟨hφ_inj, hφ_surj⟩)

/-- A valuation graph `G` admits realizations in `ZMod (p ^ k)` (`p` prime) along a permissible
spanning tree `T` if and only if all off-diagonal weights are `< k` and every linked cell has
cardinality `< p`. -/
theorem nonempty_valuationRealizations_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : ValuationGraph V) (p k : ℕ) [Fact p.Prime] {T : SimpleGraph V}
    (hT : IsPermissibleSpanningTree G T) :
    Nonempty (ValuationRealizations G p k) ↔
      (∀ u v : V, u ≠ v → G.weight u v < k) ∧
        ∀ a ∈ distinctWeights G, ∀ L ∈ linkedCells G T a, L.card < p := by
  cases k with
  | zero =>
    have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    constructor
    · rintro ⟨f, hf, _⟩
      have hsub : Subsingleton V := ⟨fun u v ↦ hf (Subsingleton.elim (f u) (f v))⟩
      refine ⟨fun u v huv ↦ absurd (Subsingleton.elim u v) huv, fun a ha ↦ ?_⟩
      obtain ⟨u, v, huv, _⟩ := (mem_distinctWeights_iff G).mp ha
      exact absurd (Subsingleton.elim u v) huv
    · rintro ⟨hwt, _⟩
      have hsub : Subsingleton V := ⟨fun u v ↦ by
        by_contra huv
        have := hwt u v huv
        omega⟩
      exact ⟨⟨fun _ ↦ 0, fun u v _ ↦ Subsingleton.elim u v,
        fun u v huv ↦ absurd (Subsingleton.elim u v) huv⟩⟩
  | succ k' =>
    have hp : p.Prime := Fact.out
    have : NeZero (p ^ (k' + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    constructor
    · rintro ⟨f, hf_inj, hf_wt⟩
      have hwt : ∀ u v : V, u ≠ v → G.weight u v < k' + 1 := fun u v huv ↦ by
        rw [← hf_wt u v huv]
        exact pVal_lt_of_ne_zero (sub_ne_zero.mpr (hf_inj.ne huv))
      refine ⟨hwt, fun a ha L hL ↦ ?_⟩
      have : Finite (ValuationRealizations G p (k' + 1)) := by
        rw [valuationRealizations_def]; infer_instance
      have : Nonempty (ValuationRealizations G p (k' + 1)) := ⟨⟨f, hf_inj, hf_wt⟩⟩
      have hpos : 0 < Nat.card (ValuationRealizations G p (k' + 1)) := Nat.card_pos
      have hprod := card_isoClassCount_eq_linked_prod G p (k' + 1) (Nat.succ_pos k') hwt hT
      rw [natCard_weightedAut_mul_isoClassCount] at hprod
      by_contra! hle
      have hp_mem : p ∈ Finset.Icc 1 L.card := Finset.mem_Icc.mpr ⟨hp.one_le, hle⟩
      obtain ⟨u, v, huv, rfl⟩ := (mem_distinctWeights_iff G).mp ha
      have hauv : G.weight u v < k' + 1 := hwt u v huv
      have hzero_inner : ∏ i ∈ Finset.Icc 1 L.card,
          (p ^ (k' + 1 - G.weight u v) - i * p ^ (k' + 1 - G.weight u v - 1)) = 0 :=
        Finset.prod_eq_zero hp_mem
          (by rw [← pow_succ', Nat.sub_add_cancel (by omega), Nat.sub_self])
      have hzero_L : ∏ L' ∈ linkedCells G T (G.weight u v), ∏ i ∈ Finset.Icc 1 L'.card,
          (p ^ (k' + 1 - G.weight u v) - i * p ^ (k' + 1 - G.weight u v - 1)) = 0 :=
        Finset.prod_eq_zero hL hzero_inner
      have hzero_a : (∏ a ∈ distinctWeights G, ∏ L' ∈ linkedCells G T a,
          ∏ i ∈ Finset.Icc 1 L'.card, (p ^ (k' + 1 - a) - i * p ^ (k' + 1 - a - 1))) = 0 :=
        Finset.prod_eq_zero ha hzero_L
      rw [hzero_a, mul_zero] at hprod
      omega
    · rintro ⟨hwt, hcell⟩
      have hprod := card_isoClassCount_eq_linked_prod G p (k' + 1) (Nat.succ_pos k') hwt hT
      rw [natCard_weightedAut_mul_isoClassCount] at hprod
      have hpos : 0 < Nat.card (ValuationRealizations G p (k' + 1)) := by
        rw [hprod]
        refine mul_pos (pow_pos hp.pos _) (Finset.prod_pos fun a ha ↦ ?_)
        refine Finset.prod_pos fun L hL ↦ Finset.prod_pos fun i hi ↦ ?_
        obtain ⟨u, v, huv, rfl⟩ := (mem_distinctWeights_iff G).mp ha
        have hauv := hwt u v huv
        have hi_lt : i < p := (Finset.mem_Icc.mp hi).2.trans_lt (hcell _ ha L hL)
        have hlt : i * p ^ (k' + 1 - G.weight u v - 1) < p ^ (k' + 1 - G.weight u v) := by
          calc i * p ^ (k' + 1 - G.weight u v - 1)
              < p * p ^ (k' + 1 - G.weight u v - 1) :=
                Nat.mul_lt_mul_of_pos_right hi_lt (pow_pos hp.pos _)
            _ = p ^ (k' + 1 - G.weight u v) := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        exact Nat.sub_pos_of_lt hlt
      by_contra hne
      have hempty : IsEmpty (ValuationRealizations G p (k' + 1)) := not_nonempty_iff.mp hne
      have h0 : Nat.card (ValuationRealizations G p (k' + 1)) = 0 := @Nat.card_of_isEmpty _ hempty
      omega

/-- Whenever `Fintype.card V ≤ p` (`p` prime) and every off-diagonal weight of `G` is `< k`,
`ValuationRealizations G p k` is nonempty. -/
theorem nonempty_valuationRealizations_of_card_le_prime {V : Type*} [Fintype V]
    (G : ValuationGraph V) (p k : ℕ) [Fact p.Prime] (hcard : Fintype.card V ≤ p)
    (hwt : ∀ u v : V, u ≠ v → G.weight u v < k) :
    Nonempty (ValuationRealizations G p k) := by
  classical
  by_cases hV : Nonempty V
  · obtain ⟨T, hT⟩ := exists_isPermissibleSpanningTree G
    rw [nonempty_valuationRealizations_iff G p k hT]
    refine ⟨hwt, fun a _ L hL ↦ ?_⟩
    obtain ⟨_, _, hc⟩ := (mem_linkedCells_iff G T a L).mp hL
    have hsub : L ⊆ T.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr ((hc e).mp he).1
    have hle : L.card ≤ T.edgeFinset.card := Finset.card_le_card hsub
    have htree := hT.1.card_edgeFinset
    have hvpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  · have : IsEmpty V := not_nonempty_iff.mp hV
    exact ⟨⟨fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v, fun v ↦ isEmptyElim v⟩⟩

/-- Given a valuation graph `G : ValuationGraph (Fin g)` admitting realizations in `ZMod (p ^ k)`
and vertex multiplicities `m : Fin g → ℕ`, there exists an injective eigenvalue tuple `lam`
realizing `G` and a diagonal tuple `d` realizing `multSym m lam` in `diagMatFinset`. -/
theorem exists_realizing_diagonal_mult {g p k : ℕ} [Fact p.Prime] (G : ValuationGraph (Fin g))
    (hreal : Nonempty (ValuationRealizations G p k)) (m : Fin g → ℕ) :
    ∃ (lam : Fin g → ZMod (p ^ k)) (hlam : Function.Injective lam)
      (d : Fin (∑ i, m i) → ZMod (p ^ k)),
      diagonalValuationGraph lam hlam = G ∧
        diagSym d = multSym m lam ∧
        (∀ i : Fin g, (diagSym d : Multiset (ZMod (p ^ k))).count (lam i) = m i) ∧
        Matrix.diagonal d ∈ diagMatFinset (∑ i, m i) (ZMod (p ^ k)) := by
  classical
  obtain ⟨lam, hlam, hwt⟩ := hreal
  obtain ⟨d, hd⟩ := exists_fun_of_sym (multSym m lam)
  refine ⟨lam, hlam, d, ?_, hd, fun i ↦ ?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp
    · rw [diagonalValuationGraph_weight_of_ne hlam hij, hwt i j hij]
  · rw [hd, multSym_count_apply m hlam]
  · exact (mem_diagMatFinset_iff).mpr (Matrix.isDiagonalizable_iff_exists_isConj.mpr ⟨d, .refl _⟩)

/-- Concrete counterexample for the Subsection 5.1 realization claim
(`arXiv:2412.11358v1`, line 436): the all-zero valuation graph `G₀` on `3` vertices satisfies all
weights `< 2` (`k = 2`) and `(distinctWeights G₀).card ≤ 3 - 1`, yet over `ZMod 4` (`p = 2`) it
has no realizations (`IsEmpty (ValuationRealizations G₀ 2 2)`) and `isoClassCount G₀ 2 2 = 0`,
because `tree3` has a linked cell of cardinality `2 = p`. -/
theorem valuationGraph_realization_erratum_zmod_four :
    let G₀ : ValuationGraph (Fin 3) :=
      { weight := fun _ _ ↦ 0
        weight_diag := fun _ ↦ rfl
        weight_symm := fun _ _ ↦ rfl
        ultrametric := fun _ _ _ _ _ _ ↦ le_rfl }
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    (∀ u v : Fin 3, u ≠ v → G₀.weight u v < 2) ∧
      (distinctWeights G₀).card ≤ 3 - 1 ∧
      IsEmpty (ValuationRealizations G₀ 2 2) ∧
      ¬ Nonempty (ValuationRealizations G₀ 2 2) ∧
      isoClassCount G₀ 2 2 = 0 := by
  intro G₀
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hwt : ∀ u v : Fin 3, u ≠ v → G₀.weight u v < 2 := fun _ _ _ ↦ by simp [G₀]
  have hdw_card : (distinctWeights G₀).card ≤ 3 - 1 := by
    calc (distinctWeights G₀).card ≤ Fintype.card (Fin 3) - 1 := card_distinctWeights_le G₀
      _ = 3 - 1 := by simp
  have hTconn : tree3.Connected := ⟨fun u v ↦ by
    have h2 : ∀ x : Fin 3, tree3.Reachable 2 x := fun x ↦ by
      fin_cases x; exacts [SimpleGraph.Adj.reachable (by decide),
        SimpleGraph.Adj.reachable (by decide), .refl 2]
    exact (h2 u).symm.trans (h2 v)⟩
  have hT_tree : tree3.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr
    ⟨hTconn, by simp_rw [Nat.card_eq_fintype_card]; rw [← tree3.edgeFinset_card]; decide⟩
  have hT0 : ∀ u v : Fin 3, (tree3 ⊓ G₀.thresholdGraph 0).Reachable u v :=
    (hTconn.mono (show tree3 ≤ tree3 ⊓ G₀.thresholdGraph 0 from
      fun _ _ hxy ↦ ⟨hxy, hxy.ne, Nat.zero_le _⟩)).preconnected
  have hperm : IsPermissibleSpanningTree G₀ tree3 :=
    ⟨hT_tree, fun a u v ↦ ⟨fun hr ↦ by
      cases a with
      | zero => exact hT0 u v
      | succ b =>
        by_cases huv : u = v
        · subst huv; exact .refl _
        · have hge := (G₀.thresholdGraph_clique_of_reachable (b + 1) huv hr).2
          change b + 1 ≤ 0 at hge
          omega,
      fun hr ↦ hr.mono inf_le_right⟩⟩
  have h0_mem : 0 ∈ distinctWeights G₀ := (mem_distinctWeights_iff G₀).mpr ⟨0, 1, by decide, rfl⟩
  let L : Finset (Sym2 (Fin 3)) := {s(0, 2), s(1, 2)}
  have hL_mem : L ∈ linkedCells G₀ tree3 0 :=
    (mem_linkedCells_iff G₀ tree3 0 L).mpr
      ⟨⟨s(0, 2), by simp [L]⟩, (tree3 ⊓ G₀.thresholdGraph 0).connectedComponentMk 0, fun e ↦ by
        have hedge : ∀ e : Sym2 (Fin 3), e ∈ L ↔ e ∈ tree3.edgeSet := by
          intro e'; induction e' using Sym2.ind with | _ a b =>
          change s(a, b) ∈ ({s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) ↔ tree3.Adj a b
          fin_cases a <;> fin_cases b <;> decide
        have hsw0 : G₀.symWeight e = 0 := by
          induction e using Sym2.ind with | _ a b => rfl
        have hcc : ∀ v ∈ e, (tree3 ⊓ G₀.thresholdGraph 0).connectedComponentMk v =
            (tree3 ⊓ G₀.thresholdGraph 0).connectedComponentMk 0 :=
          fun v _ ↦ SimpleGraph.ConnectedComponent.sound (hT0 v 0)
        exact ⟨fun he ↦ ⟨(hedge e).mp he, hsw0, hcc⟩, fun ⟨he, _, _⟩ ↦ (hedge e).mpr he⟩⟩
  have hL_card : L.card = 2 := Finset.card_pair (by decide)
  have hnot : ¬ Nonempty (ValuationRealizations G₀ 2 2) := fun h ↦ by
    have hlt := ((nonempty_valuationRealizations_iff G₀ 2 2 hperm).mp h).2 0 h0_mem L hL_mem
    omega
  have hiso : isoClassCount G₀ 2 2 = 0 := by
    have hempty : IsEmpty (ValuationRealizations G₀ 2 2) := not_nonempty_iff.mp hnot
    have hprod := natCard_weightedAut_mul_isoClassCount G₀ 2 2
    have hcard0 : Nat.card (ValuationRealizations G₀ 2 2) = 0 := @Nat.card_of_isEmpty _ hempty
    have haut_pos : 0 < Nat.card (WeightedAut G₀) := Nat.card_pos
    rw [hcard0] at hprod
    exact (Nat.mul_eq_zero.mp hprod).resolve_left haut_pos.ne'
  exact ⟨hwt, hdw_card, not_nonempty_iff.mp hnot, hnot, hiso⟩

end RealizabilityAndAutIndex

end Papers.arxiv_2412_11358
