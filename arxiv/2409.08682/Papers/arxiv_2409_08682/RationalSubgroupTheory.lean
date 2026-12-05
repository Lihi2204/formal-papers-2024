module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Algebra.RegularlyOrderedGroup
public import PaperLib.ModelTheory.Algebra.RegularlyOrderedEquivalence
public import PaperLib.ModelTheory.Decidability.EffectiveProof
public import Papers.arxiv_2409_08682.GeometricClasses

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.OrderOfElement

/-!
# Recursive Enumerability of the First-Order Theory of Ordered Subgroups of $\mathbb{Q}$

Formalizes Theorem 4.1 (`\label{thm:tq}`, `main.tex`,
lines 459--488) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Theories**: `ratSubgroupsTheory` ($T_{\mathbb{Q}}$, the first-order theory of all ordered
  subgroups of $\mathbb{Q}$), `nontrivialRatSubgroupsTheory` ($T_{\mathbb{Q}}^{+}$, restricted to
  nontrivial ordered subgroups of $\mathbb{Q}$), and `nontrivialOrderedGroupTheory`.
- **Prime-index dichotomy**: `gpIndex_eq_one_or_self_of_prime_of_le` (`GpIndex G p` for prime `p`
  is `1` or `p` whenever `GpIndex G p ≤ p`).
- **Prescribed prime-index witnesses**: `ratPrimeSubgroup S` realizes prescribed prime indices
  (`GpIndex (ratPrimeSubgroup S) p = if p ∈ S then p else 1`) as a nontrivial regularly dense
  subgroup of $\mathbb{Q}$.
- **Completeness bridge and Theorem 4.1**: `exists_ratSubgroup_elementarilyEquivalent_of_model`,
  `ratSubgroupsTheory_mem_iff_models_robinsonZakonTheory`, `nontrivialRatSubgroupsTheory_mem_iff`,
  `isRE_ratSubgroupsTheory`, and `isRE_nontrivialRatSubgroupsTheory`.
-/

public section

universe u

namespace Papers.arxiv_2409_08682

open FirstOrder FirstOrder.Language

/-! ### Section 1: Theories of Ordered Subgroups of $\mathbb{Q}$ -/

section Theories

/-- The first-order theory $T_{\mathbb{Q}}$ of all additive subgroups of $\mathbb{Q}$ in
`orderedGroupLanguage`. -/
def ratSubgroupsTheory : orderedGroupLanguage.Theory :=
  { σ | ∀ H : AddSubgroup ℚ,
    let _ := isOrderedAddMonoidRatSubgroup H
    @Sentence.Realize orderedGroupLanguage H (orderedGroupStructure H) σ }

/-- Definitional equation unfolding `ratSubgroupsTheory`. -/
theorem ratSubgroupsTheory_def :
    ratSubgroupsTheory =
      { σ | ∀ H : AddSubgroup ℚ,
        let _ := isOrderedAddMonoidRatSubgroup H
        @Sentence.Realize orderedGroupLanguage H (orderedGroupStructure H) σ } := by rfl

/-- Membership characterization for `ratSubgroupsTheory`. -/
@[simp, grind =]
theorem mem_ratSubgroupsTheory_iff (σ : orderedGroupLanguage.Sentence) :
    σ ∈ ratSubgroupsTheory ↔
      ∀ H : AddSubgroup ℚ,
        let _ := isOrderedAddMonoidRatSubgroup H
        @Sentence.Realize orderedGroupLanguage H (orderedGroupStructure H) σ :=
  Iff.rfl

/-- The first-order theory $T_{\mathbb{Q}}^{+}$ of all nontrivial additive subgroups of
$\mathbb{Q}$ in `orderedGroupLanguage`. -/
def nontrivialRatSubgroupsTheory : orderedGroupLanguage.Theory :=
  { σ | ∀ H : AddSubgroup ℚ, Nontrivial H →
    let _ := isOrderedAddMonoidRatSubgroup H
    @Sentence.Realize orderedGroupLanguage H (orderedGroupStructure H) σ }

/-- Definitional equation unfolding `nontrivialRatSubgroupsTheory`. -/
theorem nontrivialRatSubgroupsTheory_def :
    nontrivialRatSubgroupsTheory =
      { σ | ∀ H : AddSubgroup ℚ, Nontrivial H →
        let _ := isOrderedAddMonoidRatSubgroup H
        @Sentence.Realize orderedGroupLanguage H (orderedGroupStructure H) σ } := by rfl

/-- Membership characterization for `nontrivialRatSubgroupsTheory`. -/
@[simp, grind =]
theorem mem_nontrivialRatSubgroupsTheory_iff (σ : orderedGroupLanguage.Sentence) :
    σ ∈ nontrivialRatSubgroupsTheory ↔
      ∀ H : AddSubgroup ℚ, Nontrivial H →
        let _ := isOrderedAddMonoidRatSubgroup H
        @Sentence.Realize orderedGroupLanguage H (orderedGroupStructure H) σ :=
  Iff.rfl

/-- The Robinson--Zakon theory augmented with the non-triviality sentence `∃ x, x ≠ 0`. -/
def nontrivialOrderedGroupTheory : orderedGroupLanguage.Theory :=
  insert (∼ (∀' (&0 =' orderedGroupTerm.zero))) robinsonZakonTheory

/-- Definitional equation unfolding `nontrivialOrderedGroupTheory`. -/
theorem nontrivialOrderedGroupTheory_def :
    nontrivialOrderedGroupTheory =
      insert (∼ (∀' (&0 =' orderedGroupTerm.zero))) robinsonZakonTheory := by rfl

section RealizationLemmas

attribute [local instance] orderedGroupStructure

/-- The sentence `∼ (∀' (&0 =' orderedGroupTerm.zero))` characterizes nontrivial groups. -/
theorem realize_nontrivialSentence_iff (G : Type*) [AddCommGroup G] [LE G] :
    G ⊨ (∼ (∀' (&0 =' orderedGroupTerm.zero)) : orderedGroupLanguage.Sentence) ↔
      Nontrivial G := by
  rw [Sentence.realize_not]
  change (¬ BoundedFormula.Realize (∀' (&0 =' orderedGroupTerm.zero)) Empty.elim ![]) ↔ _
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_bdEqual,
    orderedGroupTerm.realize_zero, not_forall]
  exact (nontrivial_iff_exists_ne (0 : G)).symm

/-- Characterization of models of `nontrivialOrderedGroupTheory`. -/
theorem models_nontrivialOrderedGroupTheory_iff (G : Type*)
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] :
    G ⊨ nontrivialOrderedGroupTheory ↔
      Nontrivial G ∧ (∀ p : ℕ, p.Prime → GpIndex G p ≤ p) ∧ IsRegularlyOrdered G := by
  rw [nontrivialOrderedGroupTheory_def, Theory.model_insert_iff,
    realize_nontrivialSentence_iff, models_robinsonZakonTheory_iff]

/-- Every additive subgroup of `ℚ` models `robinsonZakonTheory`. -/
theorem ratSubgroup_models_robinsonZakonTheory (H : AddSubgroup ℚ) :
    H ⊨ robinsonZakonTheory := by
  let _ := isOrderedAddMonoidRatSubgroup H
  exact (models_robinsonZakonTheory_iff H).2
    ⟨fun p hp ↦ addSubgroup_rat_gpIndex_le H hp.pos, addSubgroup_rat_isRegularlyOrdered H⟩

/-- Every nontrivial additive subgroup of `ℚ` models `nontrivialOrderedGroupTheory`. -/
theorem nontrivialRatSubgroup_models_nontrivialOrderedGroupTheory (H : AddSubgroup ℚ)
    [hnt : Nontrivial H] : H ⊨ nontrivialOrderedGroupTheory := by
  let _ := isOrderedAddMonoidRatSubgroup H
  exact (models_nontrivialOrderedGroupTheory_iff H).2
    ⟨hnt, fun p hp ↦ addSubgroup_rat_gpIndex_le H hp.pos, addSubgroup_rat_isRegularlyOrdered H⟩

end RealizationLemmas

end Theories

/-! ### Section 2: Prime-Index Dichotomy -/

section PrimeIndexDichotomy

/-- For any abelian group `G` and prime `p`, if `GpIndex G p ≤ p`, then `GpIndex G p` equals
either `1` or `p`. -/
theorem gpIndex_eq_one_or_self_of_prime_of_le {G : Type*} [AddCommGroup G] {p : ℕ}
    (hp : p.Prime) (hle : GpIndex G p ≤ p) : GpIndex G p = 1 ∨ GpIndex G p = p := by
  let Q := G ⧸ (nsmulAddMonoidHom (α := G) p).range
  have hpos : 0 < GpIndex G p := gpIndex_pos G p
  rcases le_or_gt (GpIndex G p) 1 with hle1 | hgt1
  · exact Or.inl (le_antisymm hle1 (Order.one_le_iff_pos.mpr hpos))
  · refine Or.inr ?_
    have hfin : Finite Q := by
      rcases finite_or_infinite Q with hfin | hinf
      · exact hfin
      · exfalso
        have htop : GpIndex G p = ⊤ := by
          rw [gpIndex_def]
          exact ENat.card_eq_top_of_infinite
        exact ENat.natCast_ne_top p (top_le_iff.mp (htop ▸ hle))
    let _ := Fintype.ofFinite Q
    have hcard_gt1 : 1 < Fintype.card Q := by
      have hcard : (ENat.card Q : ℕ∞) = (Fintype.card Q : ℕ∞) := ENat.card_eq_coe_fintype_card
      rw [gpIndex_def] at hgt1
      change 1 < ENat.card Q at hgt1
      rw [hcard] at hgt1
      exact_mod_cast hgt1
    have hntQ : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp hcard_gt1
    obtain ⟨x, hx0⟩ := exists_ne (0 : Q)
    have hpx : p • x = 0 := by
      induction x using QuotientAddGroup.induction_on with | H g =>
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
      exact ⟨g, rfl⟩
    have hdvd : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hpx
    have hord_ne1 : addOrderOf x ≠ 1 := fun h1 ↦ hx0 <| by
      simpa [h1] using addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_refl (addOrderOf x))
    have hord_eq : addOrderOf x = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hord_ne1
    have hp_le_card : p ≤ Fintype.card Q := hord_eq ▸ addOrderOf_le_card_univ
    have hp_le_idx : (p : ℕ∞) ≤ GpIndex G p := by
      rw [gpIndex_def]
      change (p : ℕ∞) ≤ ENat.card Q
      rw [ENat.card_eq_coe_fintype_card]
      exact_mod_cast hp_le_card
    exact le_antisymm hle hp_le_idx

end PrimeIndexDichotomy

/-! ### Section 3: Prescribed Prime-Index Rational Subgroups -/

section RatPrimeSubgroup

/-- The additive subgroup of `ℚ` consisting of rationals whose reduced denominator is not
divisible by `p ^ 2` for any prime `p ∈ S`. -/
def ratPrimeSubgroup (S : Set ℕ) : AddSubgroup ℚ where
  carrier := { q : ℚ | ∀ p ∈ S, p.Prime → ¬ (p ^ 2 ∣ q.den) }
  zero_mem' p _ hp h0 := by
    have h1 : p ^ 2 ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using h0)
    have h2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    omega
  add_mem' {a b} ha hb p hpS hp hab := by
    have hlcm : p ^ 2 ∣ a.den.lcm b.den := hab.trans (Rat.add_den_dvd_lcm a b)
    have hlcm_ne : a.den.lcm b.den ≠ 0 := Nat.lcm_ne_zero a.den_nz b.den_nz
    have hfac : 2 ≤ (a.den.lcm b.den).factorization p :=
      (hp.pow_dvd_iff_le_factorization hlcm_ne).mp hlcm
    rw [Nat.factorization_lcm a.den_nz b.den_nz] at hfac
    rcases le_max_iff.mp hfac with hfa | hfb
    · exact ha p hpS hp ((hp.pow_dvd_iff_le_factorization a.den_nz).mpr hfa)
    · exact hb p hpS hp ((hp.pow_dvd_iff_le_factorization b.den_nz).mpr hfb)
  neg_mem' {a} ha p hpS hp hna := ha p hpS hp (by simpa using hna)

/-- Definitional equation unfolding `ratPrimeSubgroup`. -/
theorem ratPrimeSubgroup_def (S : Set ℕ) :
    (ratPrimeSubgroup S : Set ℚ) = { q : ℚ | ∀ p ∈ S, p.Prime → ¬ (p ^ 2 ∣ q.den) } := by rfl

/-- Membership characterization for `ratPrimeSubgroup S`. -/
@[simp, grind =]
theorem mem_ratPrimeSubgroup_iff (S : Set ℕ) (q : ℚ) :
    q ∈ ratPrimeSubgroup S ↔ ∀ p ∈ S, p.Prime → ¬ (p ^ 2 ∣ q.den) := Iff.rfl

/-- Every `ratPrimeSubgroup S` contains `1` and is therefore nontrivial. -/
theorem ratPrimeSubgroup_nontrivial (S : Set ℕ) : Nontrivial (ratPrimeSubgroup S) := by
  have h1 : (1 : ℚ) ∈ ratPrimeSubgroup S := by
    rw [mem_ratPrimeSubgroup_iff]
    intro p _ hp hdvd
    have hle : p ^ 2 ≤ 1 := Nat.le_of_dvd Nat.one_pos (by simpa using hdvd)
    have hlt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
    omega
  exact ⟨⟨1, h1⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩

/-- Every rational of the form `m / p` with `m : ℤ` and `p` prime lies in `ratPrimeSubgroup S`. -/
theorem ratPrimeSubgroup_div_prime_mem (S : Set ℕ) {p : ℕ} (hp : p.Prime) (m : ℤ) :
    (m : ℚ) / (p : ℚ) ∈ ratPrimeSubgroup S := by
  rw [mem_ratPrimeSubgroup_iff]
  intro r _ hr hr2
  have hdvd_int : (((m : ℚ) / (p : ℚ)).den : ℤ) ∣ (p : ℤ) := by
    rw [← Int.cast_natCast (R := ℚ) p, ← Rat.divInt_eq_div]
    exact Rat.den_dvd m p
  have hdvd : ((m : ℚ) / (p : ℚ)).den ∣ p := Int.natCast_dvd_natCast.mp hdvd_int
  have hrp : r ^ 2 ∣ p := hr2.trans hdvd
  have hr_dvd : r ∣ p := (dvd_pow_self r (by decide)).trans hrp
  rcases hp.eq_one_or_self_of_dvd r hr_dvd with h1 | hreq
  · exact hr.ne_one h1
  · rw [hreq] at hrp
    have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hrp
    have hlt : p < p ^ 2 := by
      have : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left hp.one_lt hp.pos
      simpa [sq] using this
    omega

/-- If a prime `p ∉ S` and `q ∈ ratPrimeSubgroup S`, then `q / p ∈ ratPrimeSubgroup S`. -/
theorem ratPrimeSubgroup_div_mem_of_not_mem {S : Set ℕ} {p : ℕ} (hpS : p ∉ S) (hp : p.Prime)
    {q : ℚ} (hq : q ∈ ratPrimeSubgroup S) : q / (p : ℚ) ∈ ratPrimeSubgroup S := by
  rw [mem_ratPrimeSubgroup_iff] at hq ⊢
  intro r hrS hr hr2
  have hmul_dvd : (q / (p : ℚ)).den ∣ q.den * ((p : ℚ)⁻¹).den := by
    rw [div_eq_mul_inv]
    exact Rat.mul_den_dvd q (p : ℚ)⁻¹
  have hinv_int : (((p : ℚ)⁻¹).den : ℤ) ∣ (p : ℤ) := by
    rw [inv_eq_one_div, ← Int.cast_one (R := ℚ), ← Int.cast_natCast (R := ℚ) p,
      ← Rat.divInt_eq_div]
    exact Rat.den_dvd 1 p
  have hinv : ((p : ℚ)⁻¹).den ∣ p := Int.natCast_dvd_natCast.mp hinv_int
  have hdvd : r ^ 2 ∣ q.den * p := hr2.trans (hmul_dvd.trans (Nat.mul_dvd_mul_left q.den hinv))
  have hrp : r ≠ p := fun heq ↦ hpS (heq ▸ hrS)
  have hndvd : ¬ r ∣ p := fun h ↦ hrp ((hp.eq_one_or_self_of_dvd r h).resolve_left hr.ne_one)
  have hcop : Nat.Coprime (r ^ 2) p := (hr.coprime_iff_not_dvd.mpr hndvd).pow_left 2
  exact hq r hrS hr (hcop.dvd_of_dvd_mul_right hdvd)

/-- Every `ratPrimeSubgroup S` is regularly dense. -/
theorem ratPrimeSubgroup_isRegularlyDense (S : Set ℕ) :
    IsRegularlyDense (ratPrimeSubgroup S) := by
  intro n hn a b hab
  have hba : (0 : ℚ) < (b : ℚ) - (a : ℚ) := sub_pos.mpr hab
  obtain ⟨N, hN⟩ := exists_nat_gt ((n : ℚ) / ((b : ℚ) - (a : ℚ)))
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hnp : (n : ℚ) / ((b : ℚ) - (a : ℚ)) < (p : ℚ) :=
    lt_of_lt_of_le hN (by exact_mod_cast hNp)
  have hlt_mul : (n : ℚ) < ((b : ℚ) - (a : ℚ)) * (p : ℚ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hba).mp hnp
  let step : ℚ := (n : ℚ) / (p : ℚ)
  have hstep_pos : 0 < step := div_pos (by exact_mod_cast hn) hp_pos
  have hstep_lt : step < (b : ℚ) - (a : ℚ) := (div_lt_iff₀ hp_pos).mpr hlt_mul
  let m : ℤ := Int.floor ((a : ℚ) / step) + 1
  have hm_cast : (m : ℚ) = (Int.floor ((a : ℚ) / step) : ℚ) + 1 := by push_cast [m]; rfl
  have h1 : (a : ℚ) < (m : ℚ) * step := by
    rw [hm_cast]
    exact (div_lt_iff₀ hstep_pos).mp (Int.lt_floor_add_one _)
  have h2 : (m : ℚ) * step < (b : ℚ) := by
    have hfl : (Int.floor ((a : ℚ) / step) : ℚ) * step ≤ (a : ℚ) :=
      (le_div_iff₀ hstep_pos).mp (Int.floor_le ((a : ℚ) / step))
    rw [hm_cast, add_mul, one_mul]
    linarith
  let y : ratPrimeSubgroup S := ⟨(m : ℚ) / (p : ℚ), ratPrimeSubgroup_div_prime_mem S hp m⟩
  let x : ratPrimeSubgroup S := n • y
  have hx_val : (x : ℚ) = (m : ℚ) * step := by
    change (n : ℚ) * ((m : ℚ) / (p : ℚ)) = (m : ℚ) * ((n : ℚ) / (p : ℚ))
    ring
  refine ⟨x, ?_, ?_, y, rfl⟩
  · change (a : ℚ) < (x : ℚ); rw [hx_val]; exact h1
  · change (x : ℚ) < (b : ℚ); rw [hx_val]; exact h2

/-- When `p ∈ S` is prime, `GpIndex (ratPrimeSubgroup S) p = p`. -/
theorem gpIndex_ratPrimeSubgroup_of_mem {S : Set ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∈ S) :
    GpIndex (ratPrimeSubgroup S) p = p := by
  refine le_antisymm (addSubgroup_rat_gpIndex_le (ratPrimeSubgroup S) hp.pos) ?_
  let e : ratPrimeSubgroup S := ⟨(1 : ℚ) / (p : ℚ), by
    simpa using ratPrimeSubgroup_div_prime_mem S hp 1⟩
  let Q := (ratPrimeSubgroup S) ⧸ (nsmulAddMonoidHom (α := ratPrimeSubgroup S) p).range
  let f : Fin p → Q := fun i ↦ QuotientAddGroup.mk (i.val • e)
  have hinj : Function.Injective f := by
    intro i j hij
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp ((QuotientAddGroup.eq).mp hij)
    have hq : -((i.val : ℚ) / (p : ℚ)) + (j.val : ℚ) / (p : ℚ) = (p : ℚ) * (z : ℚ) := by
      simpa [e, nsmul_eq_mul, div_eq_mul_inv] using (congrArg Subtype.val hz).symm
    have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hmul_q : (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℚ) * ((z : ℚ).den : ℚ) =
        ((z : ℚ).num : ℚ) * ((p ^ 2 : ℕ) : ℚ) := by
      have hclear : (j.val : ℚ) - (i.val : ℚ) = (p : ℚ) ^ 2 * (z : ℚ) := by
        field_simp [hp_ne] at hq ⊢
        linarith
      calc (((j.val : ℤ) - (i.val : ℤ) : ℤ) : ℚ) * ((z : ℚ).den : ℚ)
          = ((j.val : ℚ) - (i.val : ℚ)) * ((z : ℚ).den : ℚ) := by push_cast; rfl
        _ = (p : ℚ) ^ 2 * ((z : ℚ) * ((z : ℚ).den : ℚ)) := by rw [hclear]; ring
        _ = ((z : ℚ).num : ℚ) * ((p ^ 2 : ℕ) : ℚ) := by
            rw [Rat.mul_den_eq_num]; push_cast; ring
    have hmul_z : ((j.val : ℤ) - (i.val : ℤ)) * ((z : ℚ).den : ℤ) =
        (z : ℚ).num * ((p ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hmul_q
    have hmul_nat : ((j.val : ℤ) - (i.val : ℤ)).natAbs * (z : ℚ).den =
        (z : ℚ).num.natAbs * p ^ 2 := by
      have h := congrArg Int.natAbs hmul_z
      simpa [Int.natAbs_mul] using h
    by_contra hne
    have hval_ne : i.val ≠ j.val := Fin.val_ne_of_ne hne
    have habs_pos : 0 < ((j.val : ℤ) - (i.val : ℤ)).natAbs := by omega
    have habs_lt : ((j.val : ℤ) - (i.val : ℤ)).natAbs < p := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hndvd : ¬ p ∣ ((j.val : ℤ) - (i.val : ℤ)).natAbs :=
      Nat.not_dvd_of_pos_of_lt habs_pos habs_lt
    have hcop : Nat.Coprime (p ^ 2) ((j.val : ℤ) - (i.val : ℤ)).natAbs :=
      (hp.coprime_iff_not_dvd.mpr hndvd).pow_left 2
    have hdvd_mul : p ^ 2 ∣ ((j.val : ℤ) - (i.val : ℤ)).natAbs * (z : ℚ).den :=
      ⟨(z : ℚ).num.natAbs, by linarith⟩
    exact z.2 p hpS hp (hcop.dvd_of_dvd_mul_left hdvd_mul)
  rw [gpIndex_def]
  simpa using ENat.card_le_card_of_injective hinj

/-- When `p ∉ S` is prime, `GpIndex (ratPrimeSubgroup S) p = 1`. -/
theorem gpIndex_ratPrimeSubgroup_of_not_mem {S : Set ℕ} {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) :
    GpIndex (ratPrimeSubgroup S) p = 1 := by
  rw [gpIndex_eq_one_iff_divisible]
  intro q
  refine ⟨⟨(q : ℚ) / (p : ℚ), ratPrimeSubgroup_div_mem_of_not_mem hpS hp q.2⟩, ?_⟩
  apply Subtype.ext
  change (p : ℚ) * ((q : ℚ) / (p : ℚ)) = (q : ℚ)
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero)

/-- The prime congruence index `GpIndex (ratPrimeSubgroup S) p` equals `p` if `p ∈ S` and `1`
otherwise. -/
theorem gpIndex_ratPrimeSubgroup (S : Set ℕ) {p : ℕ} (hp : p.Prime) :
    GpIndex (ratPrimeSubgroup S) p =
      @ite ℕ∞ (p ∈ S) (Classical.propDecidable (p ∈ S)) p 1 := by
  split_ifs with hpS
  · exact gpIndex_ratPrimeSubgroup_of_mem hp hpS
  · exact gpIndex_ratPrimeSubgroup_of_not_mem hp hpS

end RatPrimeSubgroup

/-! ### Section 4: Completeness Bridge and Theorem 4.1 (`\label{thm:tq}`) -/

section CompletenessAndRE

private noncomputable def intOrderIsoRatRange : ℤ ≃+o (Int.castAddHom ℚ).range where
  toEquiv := Equiv.ofBijective
    (fun k : ℤ ↦ (⟨(k : ℚ), k, rfl⟩ : (Int.castAddHom ℚ).range))
    ⟨fun _ _ h ↦ Int.cast_injective (congrArg Subtype.val h),
      fun ⟨_, k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩
  map_add' a b := Subtype.ext (Int.cast_add a b)
  map_le_map_iff' := Subtype.mk_le_mk.trans Int.cast_le

private lemma elementaryEquiv_congr_left {L : Language.{0, 0}} {G : Type u} {H : Type*}
    {s₁ s₂ : L.Structure G} {sH : L.Structure H} (hs : s₁ = s₂)
    (h : @ElementarilyEquivalent L G H s₁ sH) : @ElementarilyEquivalent L G H s₂ sH := by
  subst hs
  exact h

section WithCanonicalStructure

attribute [local instance] orderedGroupStructure

/-- Every nontrivial ordered abelian group modeling `robinsonZakonTheory` is elementarily
equivalent in `orderedGroupLanguage` to a nontrivial additive subgroup of `ℚ`. -/
theorem exists_nontrivialRatSubgroup_elementarilyEquivalent {G : Type u}
    [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Nontrivial G]
    (hG : G ⊨ robinsonZakonTheory) :
    ∃ H : AddSubgroup ℚ, Nontrivial H ∧ (G ≅[orderedGroupLanguage] H) := by
  classical
  obtain ⟨hgp, hreg⟩ := (models_robinsonZakonTheory_iff G).mp hG
  rcases hreg with hdisc | hdense
  · let H : AddSubgroup ℚ := (Int.castAddHom ℚ).range
    let _ := isOrderedAddMonoidRatSubgroup H
    have hntH : Nontrivial H :=
      ⟨⟨(1 : ℚ), 1, rfl⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩
    have hGZ : G ≅[orderedGroupLanguage] ℤ :=
      elementarilyEquivalent_of_isRegularlyOrdered
        (iff_of_true hdisc.1 isRegularlyDiscrete_int.1)
        (Or.inl hdisc) (Or.inl isRegularlyDiscrete_int)
        fun p hp ↦ (hdisc.2 p hp).trans (isRegularlyDiscrete_int.2 p hp).symm
    have hZH : ℤ ≅[orderedGroupLanguage] H :=
      (orderedGroupEquivOfOrderAddMonoidIso intOrderIsoRatRange).toElementaryEmbedding
        |>.elementarilyEquivalent
    exact ⟨H, hntH, hGZ.trans hZH⟩
  · let S : Set ℕ := { p | p.Prime ∧ GpIndex G p = p }
    let H : AddSubgroup ℚ := ratPrimeSubgroup S
    let _ := isOrderedAddMonoidRatSubgroup H
    have hntH : Nontrivial H := ratPrimeSubgroup_nontrivial S
    have hdenseH : IsRegularlyDense H := ratPrimeSubgroup_isRegularlyDense S
    have hdisc : IsDiscretelyOrdered G ↔ IsDiscretelyOrdered H :=
      iff_of_false (fun hd ↦ hd.not_isRegularlyDense hdense)
        (fun hd ↦ hd.not_isRegularlyDense hdenseH)
    have hGp_eq : ∀ p : ℕ, p.Prime → GpIndex G p = GpIndex H p := by
      intro p hp
      by_cases hpS : p ∈ S
      · rw [gpIndex_ratPrimeSubgroup_of_mem hp hpS]
        exact hpS.2
      · rw [gpIndex_ratPrimeSubgroup_of_not_mem hp hpS]
        rcases gpIndex_eq_one_or_self_of_prime_of_le hp (hgp p hp) with h1 | hself
        · exact h1
        · exact absurd ⟨hp, hself⟩ hpS
    exact ⟨H, hntH, elementarilyEquivalent_of_isRegularlyOrdered hdisc (Or.inr hdense)
      (Or.inr hdenseH) hGp_eq⟩

end WithCanonicalStructure

/-- Every `orderedGroupLanguage`-model of `robinsonZakonTheory` is elementarily equivalent to an
additive subgroup `H : AddSubgroup ℚ` (which is nontrivial whenever `G` is nontrivial, and `⊥`
when `G` is subsingleton). -/
theorem exists_ratSubgroup_elementarilyEquivalent_of_model (G : Type u)
    [S : orderedGroupLanguage.Structure G] (hG : G ⊨ robinsonZakonTheory) :
    ∃ H : AddSubgroup ℚ, (Nontrivial G → Nontrivial H) ∧
      @ElementarilyEquivalent orderedGroupLanguage G H S (orderedGroupStructure H) := by
  have hmod : G ⊨ orderedAbelianGroupTheory :=
    hG.mono (Set.subset_union_left.trans Set.subset_union_left)
  let _ : AddCommGroup G := addCommGroupOfModel G
  let _ : LinearOrder G := linearOrderOfModel G
  have _ : IsOrderedAddMonoid G := isOrderedAddMonoidOfModel G
  have hstruc : orderedGroupStructure G = S := orderedGroupStructure_eq_ofModel G
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · refine ⟨⊥, fun hnt' ↦ False.elim (not_nontrivial G hnt'), ?_⟩
    exact elementaryEquiv_congr_left hstruc (elementarilyEquivalent_of_subsingleton (G := G))
  · obtain ⟨H, hntH, hGH⟩ := exists_nontrivialRatSubgroup_elementarilyEquivalent
      (hstruc.symm ▸ hG)
    exact ⟨H, fun _ ↦ hntH, elementaryEquiv_congr_left hstruc hGH⟩

/-- A sentence belongs to `ratSubgroupsTheory` if and only if it is entailed by
`robinsonZakonTheory`. -/
theorem ratSubgroupsTheory_mem_iff_models_robinsonZakonTheory
    (σ : orderedGroupLanguage.Sentence) :
    σ ∈ ratSubgroupsTheory ↔ robinsonZakonTheory ⊨ᵇ σ := by
  constructor
  · intro hσ
    rw [Theory.models_sentence_iff]
    intro M
    obtain ⟨H, _, hMH⟩ := exists_ratSubgroup_elementarilyEquivalent_of_model M M.is_model
    let _ : orderedGroupLanguage.Structure H := orderedGroupStructure H
    exact (hMH.realize_sentence σ).mpr (hσ H)
  · intro hmod
    rw [mem_ratSubgroupsTheory_iff]
    intro H
    let _ : orderedGroupLanguage.Structure H := orderedGroupStructure H
    have _ : H ⊨ robinsonZakonTheory := ratSubgroup_models_robinsonZakonTheory H
    exact hmod.realize_sentence H

/-- A sentence belongs to `nontrivialRatSubgroupsTheory` if and only if it is entailed by
`nontrivialOrderedGroupTheory`. -/
theorem nontrivialRatSubgroupsTheory_mem_iff (σ : orderedGroupLanguage.Sentence) :
    σ ∈ nontrivialRatSubgroupsTheory ↔ nontrivialOrderedGroupTheory ⊨ᵇ σ := by
  constructor
  · intro hσ
    rw [Theory.models_sentence_iff]
    intro M
    have hM : M ⊨ insert (∼ (∀' (&0 =' orderedGroupTerm.zero))) robinsonZakonTheory :=
      M.is_model
    rw [Theory.model_insert_iff] at hM
    have hmod : M ⊨ orderedAbelianGroupTheory :=
      hM.2.mono (Set.subset_union_left.trans Set.subset_union_left)
    let _ : AddCommGroup M := addCommGroupOfModel M
    let _ : LinearOrder M := linearOrderOfModel M
    have hstruc : orderedGroupStructure M = M.struc := orderedGroupStructure_eq_ofModel M
    have hntM : Nontrivial M := (realize_nontrivialSentence_iff M).mp (hstruc.symm ▸ hM.1)
    obtain ⟨H, hntH, hMH⟩ := exists_ratSubgroup_elementarilyEquivalent_of_model M hM.2
    let _ : orderedGroupLanguage.Structure H := orderedGroupStructure H
    exact (hMH.realize_sentence σ).mpr (hσ H (hntH hntM))
  · intro hmod
    rw [mem_nontrivialRatSubgroupsTheory_iff]
    intro H hntH
    let _ : orderedGroupLanguage.Structure H := orderedGroupStructure H
    have _ : H ⊨ nontrivialOrderedGroupTheory :=
      nontrivialRatSubgroup_models_nontrivialOrderedGroupTheory H
    exact hmod.realize_sentence H

/-- `nontrivialOrderedGroupTheory` is recursively enumerable. -/
theorem isRE_nontrivialOrderedGroupTheory : nontrivialOrderedGroupTheory.IsRE := by
  rw [nontrivialOrderedGroupTheory_def, Set.insert_eq]
  exact (Theory.IsRE.of_finite (Set.finite_singleton _)).union isRE_robinsonZakonTheory

/-- **Theorem 4.1 (`arXiv:2409.08682v1`, `\label{thm:tq}`, `main.tex:463-488`)**:
The first-order theory `ratSubgroupsTheory` ($T_{\mathbb{Q}}$) of all ordered subgroups of
$\mathbb{Q}$ is recursively enumerable (`Theory.IsRE`), being the deductive closure of the
recursively enumerable Robinson--Zakon theory. -/
theorem isRE_ratSubgroupsTheory : ratSubgroupsTheory.IsRE := by
  have heq : theoryCodes orderedGroupLanguage ratSubgroupsTheory =
      robinsonZakonTheory.consequenceCodes := by
    funext n
    apply propext
    simp only [theoryCodes_iff, Theory.consequenceCodes_iff]
    exact exists_congr fun σ ↦
      and_congr_left fun _ ↦ ratSubgroupsTheory_mem_iff_models_robinsonZakonTheory σ
  rw [Theory.isRE_iff, heq]
  exact Theory.isRE_consequenceCodes_of_isRE isRE_robinsonZakonTheory

/-- **Theorem 4.1 (`arXiv:2409.08682v1`, `\label{thm:tq}`, `main.tex:459-488`, nontrivial
variant)**: The first-order theory `nontrivialRatSubgroupsTheory` ($T_{\mathbb{Q}}^{+}$) of all
nontrivial ordered subgroups of $\mathbb{Q}$ is recursively enumerable (`Theory.IsRE`). -/
theorem isRE_nontrivialRatSubgroupsTheory : nontrivialRatSubgroupsTheory.IsRE := by
  have heq : theoryCodes orderedGroupLanguage nontrivialRatSubgroupsTheory =
      nontrivialOrderedGroupTheory.consequenceCodes := by
    funext n
    apply propext
    simp only [theoryCodes_iff, Theory.consequenceCodes_iff]
    exact exists_congr fun σ ↦
      and_congr_left fun _ ↦ nontrivialRatSubgroupsTheory_mem_iff σ
  rw [Theory.isRE_iff, heq]
  exact Theory.isRE_consequenceCodes_of_isRE isRE_nontrivialOrderedGroupTheory

/-- `ratSubgroupsTheory` is strictly contained in `nontrivialRatSubgroupsTheory`: the trivial
subgroup `⊥ : AddSubgroup ℚ` refutes `∼ (∀' (&0 =' orderedGroupTerm.zero))`. -/
theorem ratSubgroupsTheory_ssubset_nontrivialRatSubgroupsTheory :
    ratSubgroupsTheory ⊂ nontrivialRatSubgroupsTheory := by
  refine ⟨fun σ hσ H _ ↦ hσ H, fun hsub ↦ ?_⟩
  let φ : orderedGroupLanguage.Sentence := ∼ (∀' (&0 =' orderedGroupTerm.zero))
  have hmem : φ ∈ nontrivialRatSubgroupsTheory := by
    intro H hnt
    exact (realize_nontrivialSentence_iff H).mpr hnt
  have hbot := hsub hmem (⊥ : AddSubgroup ℚ)
  exact not_nontrivial (⊥ : AddSubgroup ℚ) ((realize_nontrivialSentence_iff _).mp hbot)

end CompletenessAndRE

end Papers.arxiv_2409_08682
