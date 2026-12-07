module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Belavin, Sergej Parkhomenko,
   "Conformal bootstrap and Heterotic string Gepner models", arXiv:2406.15144 (v2),
   https://arxiv.org/abs/2406.15144. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2406_15144.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.CosetMinimum

/-!
# Right-Moving Sector, `E_6` Current Algebra, and Right `"GSO"` Equations (`arXiv:2406.15144v2`)

Formalizes Sections 4 and 5 of Alexander Belavin and Sergej Parkhomenko,
*"Conformal bootstrap and Heterotic string Gepner models"* (`arXiv:2406.15144v2`), under standard
Lean axioms:
* the `240` roots of `E_8` and `40` roots of `SO(10)` via `checkerboardPlusLattice 8` and
  `checkerboardLattice 5`;
* the `U(1)^4` currents orthogonal to `\bar{J}_{int}` and `\bar{\partial}\bar{H}_6`, together with
  the six real `E_6` simple roots matching `CartanMatrix.E 6` up to a Dynkin-index permutation;
* the `16 + 16` massless `SO(10)` spinor/cospinor currents `Σ^±_ω`, `Σ^±_{ω̇}` and their mutual
  locality pattern;
* right gauge consistency, the right `"GSO"` condition, equivalence with membership in the dual
  of `typeE₆GluedLattice`, and the four `D_5` conjugacy-class / `Q_R` charge bijections.
-/

public section

namespace Papers.arxiv_2406_15144

open TauCeti.IntegralLattice IntegralLattice Superconformal

/-! ### 1. `E_8` (`240`) and `SO(10)` (`40`) Root Lattices -/

section RootLattices

private def signBool (b : Bool) : ℚ := if b then 1 else -1

private theorem signBool_ne_zero (b : Bool) : signBool b ≠ 0 := by
  cases b <;> simp [signBool]

private theorem signBool_sq (b : Bool) : signBool b * signBool b = 1 := by
  cases b <;> simp [signBool]

private theorem signBool_injective : Function.Injective signBool := by
  intro a b h
  cases a <;> cases b <;> simp [signBool] at h <;> norm_num at h <;> rfl

private def intRootVec {n : ℕ} (p : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool) :
    Fin n → ℚ :=
  Pi.single p.1.1.1 (signBool p.2.1) + Pi.single p.1.1.2 (signBool p.2.2)

private theorem intRootVec_apply {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool) (k : Fin n) :
    intRootVec p k =
      (if k = p.1.1.1 then signBool p.2.1 else 0) +
        (if k = p.1.1.2 then signBool p.2.2 else 0) := by
  simp [intRootVec, Pi.single_apply]

private theorem intRootVec_ne_zero_iff {n : ℕ}
    (p : {p : Fin n × Fin n // p.1 < p.2} × Bool × Bool) (k : Fin n) :
    intRootVec p k ≠ 0 ↔ k = p.1.1.1 ∨ k = p.1.1.2 := by
  rw [intRootVec_apply]
  have hne : p.1.1.1 ≠ p.1.1.2 := ne_of_lt p.1.2
  rcases eq_or_ne k p.1.1.1 with rfl | h1
  · simp [hne, signBool_ne_zero]
  · rcases eq_or_ne k p.1.1.2 with rfl | h2
    · simp [h1, signBool_ne_zero]
    · simp [h1, h2]

private theorem intRootVec_injective {n : ℕ} : Function.Injective (intRootVec (n := n)) := by
  rintro ⟨⟨⟨i₁, j₁⟩, hij₁⟩, s₁, t₁⟩ ⟨⟨⟨i₂, j₂⟩, hij₂⟩, s₂, t₂⟩ h
  have hi_le : i₂ ≤ i₁ := by
    have hm := (intRootVec_ne_zero_iff ⟨⟨(i₁, j₁), hij₁⟩, s₁, t₁⟩ i₁).mpr (Or.inl rfl)
    rw [h, intRootVec_ne_zero_iff] at hm
    exact hm.elim (fun h1 ↦ le_of_eq h1.symm) (fun h2 ↦ h2 ▸ hij₂.le)
  have hi_ge : i₁ ≤ i₂ := by
    have hm := (intRootVec_ne_zero_iff ⟨⟨(i₂, j₂), hij₂⟩, s₂, t₂⟩ i₂).mpr (Or.inl rfl)
    rw [← h, intRootVec_ne_zero_iff] at hm
    exact hm.elim (fun h2 ↦ le_of_eq h2.symm) (fun h1 ↦ h1 ▸ hij₁.le)
  have hi : i₁ = i₂ := le_antisymm hi_ge hi_le
  subst hi
  have hj : j₁ = j₂ := by
    have hm := (intRootVec_ne_zero_iff ⟨⟨(i₁, j₁), hij₁⟩, s₁, t₁⟩ j₁).mpr (Or.inr rfl)
    rw [h, intRootVec_ne_zero_iff] at hm
    exact hm.resolve_left (ne_of_gt hij₁)
  subst hj
  have hs : s₁ = s₂ := signBool_injective <| by
    have hv := congrFun h i₁
    simpa [intRootVec_apply, ne_of_lt hij₁] using hv
  have ht : t₁ = t₂ := signBool_injective <| by
    have hv := congrFun h j₁
    simpa [intRootVec_apply, ne_of_gt hij₁] using hv
  subst hs; subst ht; rfl

private def dnRootsFinset (n : ℕ) : Finset (Fin n → ℚ) :=
  Finset.univ.image (intRootVec (n := n))

private theorem mem_dnRootsFinset_iff {n : ℕ} (ρ : Fin n → ℚ) :
    ρ ∈ dnRootsFinset n ↔
      ρ ∈ (checkerboardLattice n).carrier ∧ (checkerboardLattice n).norm ρ = 2 := by
  constructor
  · intro hmem
    rw [dnRootsFinset, Finset.mem_image] at hmem
    rcases hmem with ⟨⟨⟨⟨I, J⟩, hIJ⟩, s₁, s₂⟩, -, rfl⟩
    have hne : I ≠ J := ne_of_lt hIJ
    refine ⟨?_, ?_⟩
    · rw [mem_checkerboardLattice_carrier_iff]
      refine ⟨fun k ↦ ?_, ?_⟩
      · simp only [intRootVec_apply]
        rcases eq_or_ne k I with rfl | h1 <;> rcases eq_or_ne k J with rfl | h2
        · exact absurd rfl hne
        · exact ⟨if s₁ then 1 else -1, by cases s₁ <;> simp [signBool, h2]⟩
        · exact ⟨if s₂ then 1 else -1, by cases s₂ <;> simp [signBool, h1]⟩
        · exact ⟨0, by simp [h1, h2]⟩
      · refine ⟨if s₁ = s₂ then (if s₁ then 1 else -1) else 0, ?_⟩
        simp only [intRootVec, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
          Finset.mem_univ, ↓reduceIte]
        cases s₁ <;> cases s₂ <;> simp [signBool] <;> norm_num
    · rw [norm_apply, checkerboardLattice_form_apply]
      have hterm : ∀ k : Fin n,
          intRootVec ⟨⟨(I, J), hIJ⟩, s₁, s₂⟩ k * intRootVec ⟨⟨(I, J), hIJ⟩, s₁, s₂⟩ k =
            (if k = I then 1 else 0) + (if k = J then 1 else 0) := fun k ↦ by
        rw [intRootVec_apply]
        rcases eq_or_ne k I with rfl | h1 <;> rcases eq_or_ne k J with rfl | h2
        · exact absurd rfl hne
        · simp [h2, signBool_sq]
        · simp [h1, signBool_sq]
        · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      norm_num
  · rintro ⟨hcar, hnorm⟩
    obtain ⟨hint, -⟩ := (mem_checkerboardLattice_carrier_iff ρ).mp hcar
    choose z hz using hint
    rw [norm_apply, checkerboardLattice_form_apply] at hnorm
    have hsum : ∑ k : Fin n, z k ^ 2 = 2 := by
      have hq : ((∑ k : Fin n, z k ^ 2 : ℤ) : ℚ) = 2 := by
        push_cast; rw [← hnorm]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [hz k, sq]
      exact_mod_cast hq
    have hne_sum : ∑ k : Fin n, z k ^ 2 ≠ 0 := by rw [hsum]; decide
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_sum
    have ha_le : z a ^ 2 ≤ 2 := by
      rw [← hsum]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
    have ha_val : z a = 1 ∨ z a = -1 := by
      have h1 : z a ≤ 1 := by by_contra hbad; nlinarith
      have h2 : -1 ≤ z a := by by_contra hbad; nlinarith
      have haz : z a ≠ 0 := fun h0 ↦ ha (by simp [h0])
      clear ha hne_sum hsum hnorm ha_le; omega
    have ha_sq : z a ^ 2 = 1 := by rcases ha_val with h | h <;> simp [h]
    have hrest : ∑ j ∈ Finset.univ.erase a, z j ^ 2 = 1 := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ z j ^ 2) (Finset.mem_univ a)
      omega
    obtain ⟨b, hb, hbz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hrest ▸ one_ne_zero)
    have hb_ne : b ≠ a := Finset.ne_of_mem_erase hb
    have hb_le : z b ^ 2 ≤ 1 := by
      rw [← hrest]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) hb
    have hb_sq : z b ^ 2 = 1 := by nlinarith [sq_pos_iff.mpr hbz]
    have hb_val : z b = 1 ∨ z b = -1 := sq_eq_one_iff.mp hb_sq
    have hzero : ∀ k : Fin n, k ≠ a → k ≠ b → z k = 0 := fun k hka hkb ↦ by
      have hsplit := Finset.add_sum_erase (Finset.univ.erase a) (fun j ↦ z j ^ 2) hb
      have hle : z k ^ 2 ≤ ∑ j ∈ (Finset.univ.erase a).erase b, z j ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_erase.mpr ⟨hkb, Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩⟩)
      have hnn : 0 ≤ ∑ j ∈ (Finset.univ.erase a).erase b, z j ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      nlinarith
    have mk_root : ∀ {I J : Fin n} (hIJ : I < J),
        (z I = 1 ∨ z I = -1) → (z J = 1 ∨ z J = -1) →
        (∀ k : Fin n, k ≠ I → k ≠ J → z k = 0) → ρ ∈ dnRootsFinset n := by
      intro I J hIJ hI hJ hrest0
      have hbool : ∀ v : ℤ, (v = 1 ∨ v = -1) → ∃ s : Bool, (v : ℚ) = signBool s := fun v hv ↦
        hv.elim (fun h ↦ ⟨true, by simp [signBool, h]⟩) (fun h ↦ ⟨false, by simp [signBool, h]⟩)
      obtain ⟨s₁, hs₁⟩ := hbool (z I) hI
      obtain ⟨s₂, hs₂⟩ := hbool (z J) hJ
      rw [dnRootsFinset, Finset.mem_image]
      refine ⟨⟨⟨(I, J), hIJ⟩, s₁, s₂⟩, Finset.mem_univ _, funext fun k ↦ ?_⟩
      rw [intRootVec_apply, hz k]
      rcases eq_or_ne k I with rfl | hkI
      · simp [ne_of_lt hIJ, hs₁]
      · rcases eq_or_ne k J with rfl | hkJ
        · simp [hkI, hs₂]
        · simp [hkI, hkJ, hrest0 k hkI hkJ]
    rcases lt_or_gt_of_ne hb_ne.symm with hlt | hgt
    · exact mk_root hlt ha_val hb_val hzero
    · exact mk_root hgt hb_val ha_val fun k hkb hka ↦ hzero k hka hkb

private theorem card_dnRootsFinset (n : ℕ) :
    (dnRootsFinset n).card = Fintype.card {p : Fin n × Fin n // p.1 < p.2} * 4 := by
  rw [dnRootsFinset, Finset.card_image_of_injective _ intRootVec_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_bool]

private def halfSignVec {n : ℕ} (f : Fin n → Bool) : Fin n → ℚ :=
  fun i ↦ if f i then 1 / 2 else -(1 / 2)

private theorem halfSignVec_injective {n : ℕ} : Function.Injective (halfSignVec (n := n)) := by
  intro f g h
  funext i
  have hv := congrFun h i
  cases hf : f i <;> cases hg : g i <;> simp [halfSignVec, hf, hg] at hv ⊢ <;> norm_num at hv

private def e8SpinorBools : Finset (Fin 8 → Bool) :=
  Finset.univ.filter fun f : Fin 8 → Bool ↦
    Even (Finset.univ.filter fun I : Fin 8 ↦ f I = true).card

private def e8OddBools : Finset (Fin 8 → Bool) :=
  Finset.univ.filter fun f : Fin 8 → Bool ↦
    Odd (Finset.univ.filter fun I : Fin 8 ↦ f I = true).card

private def flipZero8 (f : Fin 8 → Bool) : Fin 8 → Bool :=
  fun I ↦ if I = 0 then !f 0 else f I

private theorem flipZero8_involutive (f : Fin 8 → Bool) : flipZero8 (flipZero8 f) = f := by
  funext I
  by_cases h : I = 0 <;> simp [flipZero8, h]

private theorem card_filter_flipZero8 (f : Fin 8 → Bool) :
    (Finset.univ.filter fun I : Fin 8 ↦ flipZero8 f I = true).card +
      (if f 0 = true then 1 else 0) =
      (Finset.univ.filter fun I : Fin 8 ↦ f I = true).card +
        (if f 0 = true then 0 else 1) := by
  simp only [Finset.card_filter]
  conv_lhs => rw [Fin.sum_univ_succ]
  conv_rhs => rw [Fin.sum_univ_succ]
  have htail : ∑ i : Fin 7, (if flipZero8 f i.succ = true then 1 else 0) =
      ∑ i : Fin 7, (if f i.succ = true then 1 else 0) :=
    Finset.sum_congr rfl fun i _ ↦ by simp [flipZero8, Fin.succ_ne_zero]
  rw [htail]
  simp only [flipZero8]
  cases f 0 <;> simp <;> omega

private theorem card_e8SpinorBools : e8SpinorBools.card = 128 := by
  have hbij : e8SpinorBools.card = e8OddBools.card := by
    refine Finset.card_bij (fun f _ ↦ flipZero8 f) ?_ ?_ ?_
    · intro f hf
      rw [e8SpinorBools, Finset.mem_filter] at hf
      rw [e8OddBools, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hc := card_filter_flipZero8 f
      rw [Nat.even_iff] at hf
      rw [Nat.odd_iff]
      cases h0 : f 0 <;> simp [h0] at hc <;> omega
    · intro f₁ _ f₂ _ h
      have := congrArg flipZero8 h
      simpa [flipZero8_involutive] using this
    · intro g hg
      rw [e8OddBools, Finset.mem_filter] at hg
      refine ⟨flipZero8 g, ?_, flipZero8_involutive g⟩
      rw [e8SpinorBools, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have hc := card_filter_flipZero8 (flipZero8 g)
      rw [flipZero8_involutive] at hc
      rw [Nat.odd_iff] at hg
      rw [Nat.even_iff]
      cases h0 : flipZero8 g 0 <;> simp [h0] at hc <;> omega
  have hunion : e8SpinorBools ∪ e8OddBools = Finset.univ := by
    ext f
    simp only [Finset.mem_union, e8SpinorBools, e8OddBools, Finset.mem_filter, Finset.mem_univ,
      true_and, Nat.even_or_odd]
  have hdisj : Disjoint e8SpinorBools e8OddBools := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    rw [e8SpinorBools, Finset.mem_filter] at hf1
    rw [e8OddBools, Finset.mem_filter] at hf2
    exact (Nat.not_odd_iff_even.mpr hf1.2) hf2.2
  have hsum := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hsum
  omega

private def e8SpinorRootsFinset : Finset (Fin 8 → ℚ) :=
  e8SpinorBools.image (halfSignVec (n := 8))

private theorem card_e8SpinorRootsFinset : e8SpinorRootsFinset.card = 128 := by
  rw [e8SpinorRootsFinset, Finset.card_image_of_injective _ halfSignVec_injective,
    card_e8SpinorBools]

/-- Explicit finite set of the `240` roots of the `E_8` root lattice, uniting the `112`
integer-type roots `(±e_I ± e_J)` (`I < J`) and the `128` spinor-type roots `(±1/2)^8` with an
even number of `+1/2` coordinates. -/
def e8RootsFinset : Finset (Fin 8 → ℚ) :=
  dnRootsFinset 8 ∪ e8SpinorRootsFinset

private theorem mem_e8SpinorRootsFinset_iff (η : Fin 8 → ℚ) :
    η ∈ e8SpinorRootsFinset ↔
      (∀ I : Fin 8, η I = 1 / 2 ∨ η I = -(1 / 2)) ∧
        Even (Finset.univ.filter fun I : Fin 8 ↦ η I = 1 / 2).card := by
  constructor
  · intro h
    rw [e8SpinorRootsFinset, Finset.mem_image] at h
    rcases h with ⟨f, hf, rfl⟩
    rw [e8SpinorBools, Finset.mem_filter] at hf
    refine ⟨fun I ↦ by cases hI : f I <;> simp [halfSignVec, hI], ?_⟩
    convert hf.2 using 2
    ext I
    cases hI : f I <;> simp [halfSignVec, hI]; norm_num
  · rintro ⟨hvals, heven⟩
    rw [e8SpinorRootsFinset, Finset.mem_image]
    refine ⟨fun I ↦ decide (η I = 1 / 2), ?_, ?_⟩
    · rw [e8SpinorBools, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      convert heven using 2
      ext I
      simp
    · funext I
      rcases hvals I with h | h <;> simp [halfSignVec, h]; norm_num

private theorem disjoint_dnRoots_e8SpinorRoots :
    Disjoint (dnRootsFinset 8) e8SpinorRootsFinset := by
  rw [Finset.disjoint_left]
  intro η h1 h2
  obtain ⟨hcar, -⟩ := (mem_dnRootsFinset_iff η).mp h1
  obtain ⟨z, hz⟩ := ((mem_checkerboardLattice_carrier_iff η).mp hcar).1 0
  obtain ⟨hvals, -⟩ := (mem_e8SpinorRootsFinset_iff η).mp h2
  rcases hvals 0 with h | h
  · have hq : (2 * z : ℤ) = 1 := by exact_mod_cast (by linarith : (2 * z : ℚ) = 1)
    omega
  · have hq : (2 * z : ℤ) = -1 := by exact_mod_cast (by linarith : (2 * z : ℚ) = -1)
    omega

private theorem even_pos_iff_even_neg_eight {η : Fin 8 → ℚ}
    (hvals : ∀ I : Fin 8, η I = 1 / 2 ∨ η I = -(1 / 2)) :
    Even (Finset.univ.filter fun I : Fin 8 ↦ η I = 1 / 2).card ↔
      Even (Finset.univ.filter fun I : Fin 8 ↦ η I = -(1 / 2)).card := by
  have hpart : (Finset.univ.filter fun I : Fin 8 ↦ η I = 1 / 2) ∪
      (Finset.univ.filter fun I : Fin 8 ↦ η I = -(1 / 2)) = Finset.univ := by
    ext I; simpa using hvals I
  have hdisj : Disjoint (Finset.univ.filter fun I : Fin 8 ↦ η I = 1 / 2)
      (Finset.univ.filter fun I : Fin 8 ↦ η I = -(1 / 2)) := by
    rw [Finset.disjoint_left]
    intro I ha hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    linarith
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hpart, Finset.card_univ, Fintype.card_fin] at hcard
  rw [Nat.even_iff, Nat.even_iff]
  omega

/-- **Characterization of `E_8` roots**: `η ∈ e8RootsFinset` if and only if
`η ∈ e8Lattice.carrier` and `e8Lattice.norm η = 2`. -/
theorem mem_e8RootsFinset_iff (η : Fin 8 → ℚ) :
    η ∈ e8RootsFinset ↔ η ∈ e8Lattice.carrier ∧ e8Lattice.norm η = 2 := by
  have hnorm_eq : e8Lattice.norm η = (checkerboardLattice 8).norm η := by
    rw [norm_apply, norm_apply, e8Lattice_form_apply, checkerboardLattice_form_apply]
  rw [e8RootsFinset, Finset.mem_union, hnorm_eq, e8Lattice_def, checkerboardPlusLattice_carrier,
    mem_checkerboardPlusCarrier_iff 8 (by decide), mem_dnRootsFinset_iff]
  constructor
  · rintro (h | h)
    · exact ⟨Or.inl h.1, h.2⟩
    · obtain ⟨hvals, heven⟩ := (mem_e8SpinorRootsFinset_iff η).mp h
      have hsub := (sub_checkerboardSpinor_mem_and_form_self_eq_iff η).mpr
        ⟨hvals, (even_pos_iff_even_neg_eight hvals).mp heven⟩
      rw [checkerboardLattice_carrier]
      refine ⟨Or.inr hsub.1, ?_⟩
      rw [norm_apply]
      linarith [hsub.2]
  · rintro ⟨h | h, hn⟩
    · exact Or.inl ⟨h, hn⟩
    · right
      rw [checkerboardLattice_carrier] at h
      rw [norm_apply] at hn
      obtain ⟨hvals, hneg_even⟩ := (sub_checkerboardSpinor_mem_and_form_self_eq_iff η).mp
        ⟨h, by rw [hn]; norm_num⟩
      exact (mem_e8SpinorRootsFinset_iff η).mpr
        ⟨hvals, (even_pos_iff_even_neg_eight hvals).mpr hneg_even⟩

/-- **Root count of `E_8`**: `e8RootsFinset` has `240` elements (`112 + 128`). -/
theorem card_e8RootsFinset : e8RootsFinset.card = 240 := by
  rw [e8RootsFinset, Finset.card_union_of_disjoint disjoint_dnRoots_e8SpinorRoots,
    card_dnRootsFinset, card_e8SpinorRootsFinset]
  have h28 : Fintype.card {p : Fin 8 × Fin 8 // p.1 < p.2} = 28 := by decide
  rw [h28]

/-- Every `E_8` root gives a weight-`1` gauge-torus contribution `rightGaugeWeight η 0 = 1`. -/
theorem rightGaugeWeight_e8Root {η : Fin 8 → ℚ} (hη : η ∈ e8RootsFinset) :
    rightGaugeWeight η 0 = 1 := by
  have h := ((mem_e8RootsFinset_iff η).mp hη).2
  rw [norm_apply, e8Lattice_form_apply] at h
  simp [rightGaugeWeight_def, h]

/-- Explicit finite set of the `40` roots `(±e_α ± e_β)` (`α < β`) of `SO(10) = D_5`. -/
def d5RootsFinset : Finset (Fin 5 → ℚ) :=
  dnRootsFinset 5

/-- **Characterization of `SO(10)` roots**: `ρ ∈ d5RootsFinset` if and only if
`ρ ∈ (checkerboardLattice 5).carrier` and `(checkerboardLattice 5).norm ρ = 2`. -/
theorem mem_d5RootsFinset_iff (ρ : Fin 5 → ℚ) :
    ρ ∈ d5RootsFinset ↔
      ρ ∈ (checkerboardLattice 5).carrier ∧ (checkerboardLattice 5).norm ρ = 2 :=
  mem_dnRootsFinset_iff ρ

/-- **Root count of `SO(10)`**: `d5RootsFinset` has `40` elements. -/
theorem card_d5RootsFinset : d5RootsFinset.card = 40 := by
  rw [d5RootsFinset, card_dnRootsFinset]
  have h10 : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10 := by decide
  rw [h10]

/-- Every `D_5` root gives a weight-`1` gauge-torus contribution `rightGaugeWeight 0 ρ = 1`. -/
theorem rightGaugeWeight_d5Root {ρ : Fin 5 → ℚ} (hρ : ρ ∈ d5RootsFinset) :
    rightGaugeWeight 0 ρ = 1 := by
  have h := ((mem_d5RootsFinset_iff ρ).mp hρ).2
  rw [norm_apply, checkerboardLattice_form_apply] at h
  simp [rightGaugeWeight_def, h]

end RootLattices

/-! ### 2. `U(1)^4` Orthogonal Currents and `E_6` Simple Roots -/

section U1FourAndE6

/-- Coefficient vector of the internal `U(1)` current `\bar{J}_{int}`. -/
noncomputable def jBarIntVec (k : Fin 5 → ℕ) (i : Fin 5) : ℝ :=
  Real.sqrt ((k i : ℝ) / ((k i : ℝ) + 2))

/-- Definitional formula for `jBarIntVec`. -/
theorem jBarIntVec_def (k : Fin 5 → ℕ) :
    jBarIntVec k = fun i ↦ Real.sqrt ((k i : ℝ) / ((k i : ℝ) + 2)) := by rfl

/-- Evaluation of `jBarIntVec` at coordinate `i`. -/
@[simp]
theorem jBarIntVec_apply (k : Fin 5 → ℕ) (i : Fin 5) :
    jBarIntVec k i = Real.sqrt ((k i : ℝ) / ((k i : ℝ) + 2)) := by rfl

/-- Coefficient vector of the sixth Cartan boson `\bar{\partial}\bar{H}_6`. -/
noncomputable def hBarSixVec (k : Fin 5 → ℕ) (i : Fin 5) : ℝ :=
  Real.sqrt ((k i : ℝ) / (3 * ((k i : ℝ) + 2)))

/-- Definitional formula for `hBarSixVec`. -/
theorem hBarSixVec_def (k : Fin 5 → ℕ) :
    hBarSixVec k = fun i ↦ Real.sqrt ((k i : ℝ) / (3 * ((k i : ℝ) + 2))) := by rfl

/-- Evaluation of `hBarSixVec` at coordinate `i`. -/
@[simp]
theorem hBarSixVec_apply (k : Fin 5 → ℕ) (i : Fin 5) :
    hBarSixVec k i = Real.sqrt ((k i : ℝ) / (3 * ((k i : ℝ) + 2))) := by rfl

/-- Normalization relation `\bar{\partial}\bar{H}_6 = \bar{J}_{int} / \sqrt{3}`. -/
theorem hBarSixVec_eq_sqrt_inv_three_mul (k : Fin 5 → ℕ) (i : Fin 5) :
    hBarSixVec k i = Real.sqrt (1 / 3) * jBarIntVec k i := by
  rw [hBarSixVec_apply, jBarIntVec_apply, ← Real.sqrt_mul (by norm_num)]
  congr 1
  have hne : (k i : ℝ) + 2 ≠ 0 := by positivity
  field_simp

/-- Coefficient vector of the `j`-th `U(1)^4` current `I_j` (`j : Fin 4`). -/
noncomputable def u1FourCurrentVec (k : Fin 5 → ℕ) (j : Fin 4) (i : Fin 5) : ℝ :=
  (if i.1 = j.1 then Real.sqrt ((k i : ℝ) / ((k i : ℝ) + 2)) else 0) -
    ((k j.castSucc : ℝ) / (3 * ((k j.castSucc : ℝ) + 2))) * jBarIntVec k i

/-- Definitional formula for `u1FourCurrentVec`. -/
theorem u1FourCurrentVec_def (k : Fin 5 → ℕ) (j : Fin 4) :
    u1FourCurrentVec k j = fun i ↦
      (if i.1 = j.1 then Real.sqrt ((k i : ℝ) / ((k i : ℝ) + 2)) else 0) -
        ((k j.castSucc : ℝ) / (3 * ((k j.castSucc : ℝ) + 2))) * jBarIntVec k i := by rfl

/-- Evaluation of `u1FourCurrentVec` at coordinate `i`. -/
@[simp]
theorem u1FourCurrentVec_apply (k : Fin 5 → ℕ) (j : Fin 4) (i : Fin 5) :
    u1FourCurrentVec k j i =
      (if i.1 = j.1 then Real.sqrt ((k i : ℝ) / ((k i : ℝ) + 2)) else 0) -
        ((k j.castSucc : ℝ) / (3 * ((k j.castSucc : ℝ) + 2))) * jBarIntVec k i := by rfl

private theorem sum_div_real_eq_three {k : Fin 5 → ℕ} (hk : IsCriticalModel k) :
    ∑ i : Fin 5, (k i : ℝ) / ((k i : ℝ) + 2) = 3 := by
  have hr : ((∑ i : Fin 5, (k i : ℚ) / ((k i : ℚ) + 2) : ℚ) : ℝ) = (3 : ℝ) := by
    exact_mod_cast (isCriticalModel_iff_sum_div k).mp hk
  push_cast at hr
  exact hr

/-- In any critical compact factor, `∑_i (\bar{J}_{int, i})^2 = 3`. -/
theorem sum_sq_jBarIntVec_eq_three {k : Fin 5 → ℕ} (hk : IsCriticalModel k) :
    ∑ i : Fin 5, jBarIntVec k i ^ 2 = 3 := by
  have hterm : ∀ i : Fin 5, jBarIntVec k i ^ 2 = (k i : ℝ) / ((k i : ℝ) + 2) := fun i ↦ by
    rw [jBarIntVec_apply, Real.sq_sqrt (by positivity)]
  simp_rw [hterm]
  exact sum_div_real_eq_three hk

/-- In any critical compact factor, `∑_i (\bar{\partial}\bar{H}_{6, i})^2 = 1`. -/
theorem sum_sq_hBarSixVec_eq_one {k : Fin 5 → ℕ} (hk : IsCriticalModel k) :
    ∑ i : Fin 5, hBarSixVec k i ^ 2 = 1 := by
  have hterm : ∀ i : Fin 5, hBarSixVec k i ^ 2 = (1 / 3 : ℝ) * ((k i : ℝ) / ((k i : ℝ) + 2)) :=
    fun i ↦ by
      rw [hBarSixVec_apply, Real.sq_sqrt (by positivity)]
      have hne : (k i : ℝ) + 2 ≠ 0 := by positivity
      field_simp
  simp_rw [hterm, ← Finset.mul_sum, sum_div_real_eq_three hk]
  norm_num

/-- **Orthogonality `I_j ⊥ \bar{J}_{int}`**: each `U(1)^4` current is orthogonal to
`\bar{J}_{int}` in a critical compact factor. -/
theorem sum_u1FourCurrentVec_mul_jBarIntVec_eq_zero {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (j : Fin 4) : ∑ i : Fin 5, u1FourCurrentVec k j i * jBarIntVec k i = 0 := by
  have hterm : ∀ i : Fin 5, u1FourCurrentVec k j i * jBarIntVec k i =
      (if i = j.castSucc then (k i : ℝ) / ((k i : ℝ) + 2) else 0) -
        ((k j.castSucc : ℝ) / (3 * ((k j.castSucc : ℝ) + 2))) * jBarIntVec k i ^ 2 := by
    intro i
    have hif : (i.1 = j.1) ↔ (i = j.castSucc) := by simp [Fin.ext_iff]
    rw [u1FourCurrentVec_apply]
    simp only [hif, sub_mul, ite_mul, zero_mul]
    congr 1
    · split_ifs
      · rw [jBarIntVec_apply, Real.mul_self_sqrt (by positivity)]
      · rfl
    · rw [sq]; ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum,
    sum_sq_jBarIntVec_eq_three hk]
  have hne : (k j.castSucc : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

/-- **Orthogonality `I_j ⊥ \bar{\partial}\bar{H}_6`**: each `U(1)^4` current is orthogonal to the
sixth `E_6` Cartan direction `\bar{\partial}\bar{H}_6`. -/
theorem sum_u1FourCurrentVec_mul_hBarSixVec_eq_zero {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (j : Fin 4) : ∑ i : Fin 5, u1FourCurrentVec k j i * hBarSixVec k i = 0 := by
  have hterm : ∀ i : Fin 5, u1FourCurrentVec k j i * hBarSixVec k i =
      Real.sqrt (1 / 3) * (u1FourCurrentVec k j i * jBarIntVec k i) := fun i ↦ by
    rw [hBarSixVec_eq_sqrt_inv_three_mul]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_u1FourCurrentVec_mul_jBarIntVec_eq_zero hk j, mul_zero]

/-- Six simple roots `α₁..α₆` of `E_6` in `ℝ^6`: `α₁..α₄ = e_i - e_{i+1}`, `α₅ = e_4 + e_5`,
and `α₆ = -(1/2)(e_1 + ... + e_5) + (√3 / 2) e_6` (zero-indexed on `Fin 6`). -/
noncomputable def e6SimpleRootReal (i : Fin 6) : Fin 6 → ℝ :=
  match i with
  | 0 => fun m ↦ if m = 0 then 1 else if m = 1 then -1 else 0
  | 1 => fun m ↦ if m = 1 then 1 else if m = 2 then -1 else 0
  | 2 => fun m ↦ if m = 2 then 1 else if m = 3 then -1 else 0
  | 3 => fun m ↦ if m = 3 then 1 else if m = 4 then -1 else 0
  | 4 => fun m ↦ if m = 3 then 1 else if m = 4 then 1 else 0
  | 5 => fun m ↦ if m = 5 then Real.sqrt 3 / 2 else -(1 / 2)

@[simp] theorem e6SimpleRootReal_zero (m : Fin 6) :
    e6SimpleRootReal 0 m = if m = 0 then 1 else if m = 1 then -1 else 0 := by rfl
@[simp] theorem e6SimpleRootReal_one (m : Fin 6) :
    e6SimpleRootReal 1 m = if m = 1 then 1 else if m = 2 then -1 else 0 := by rfl
@[simp] theorem e6SimpleRootReal_two (m : Fin 6) :
    e6SimpleRootReal 2 m = if m = 2 then 1 else if m = 3 then -1 else 0 := by rfl
@[simp] theorem e6SimpleRootReal_three (m : Fin 6) :
    e6SimpleRootReal 3 m = if m = 3 then 1 else if m = 4 then -1 else 0 := by rfl
@[simp] theorem e6SimpleRootReal_four (m : Fin 6) :
    e6SimpleRootReal 4 m = if m = 3 then 1 else if m = 4 then 1 else 0 := by rfl
@[simp] theorem e6SimpleRootReal_five (m : Fin 6) :
    e6SimpleRootReal 5 m = if m = 5 then Real.sqrt 3 / 2 else -(1 / 2) := by rfl

/-- Explicit permutation aligning Bourbaki's `CartanMatrix.E 6` vertices `(0, 1, 2, 3, 4, 5)`
(with branch vertex `3` and short-arm leaf `1`) to `e6SimpleRootReal` `(0, 3, 1, 2, 4, 5)`. -/
def e6RootPerm : Equiv.Perm (Fin 6) where
  toFun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 5
  invFun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 5
  left_inv := by decide
  right_inv := by decide

private theorem sq_sqrt_three : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

/-- **Gram matrix of `e6SimpleRootReal`**: up to `e6RootPerm`, the Euclidean inner products of the
six real `E_6` simple roots equal `CartanMatrix.E 6`. -/
theorem e6SimpleRootReal_gram (i j : Fin 6) :
    ∑ m : Fin 6, e6SimpleRootReal (e6RootPerm i) m * e6SimpleRootReal (e6RootPerm j) m =
      (((CartanMatrix.E 6) i j : ℤ) : ℝ) := by
  have hsqrt : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) = 3 / 4 := by nlinarith [sq_sqrt_three]
  rw [Fin.sum_univ_six]
  fin_cases i <;> fin_cases j <;>
    simp [e6RootPerm, CartanMatrix.E_six_eq] <;> norm_num [hsqrt]

/-- Embedding of `(Fin 5 → ℚ) × ℚ` into `Fin 6 → ℝ` sending `(Λ, x) ↦ (Λ, 2 √3 x)`, under
which `(Λ, Q_R / 6)` maps to `(Λ, Q_R / √3)`. -/
noncomputable def e6GluedRealEmbed (v : (Fin 5 → ℚ) × ℚ) (m : Fin 6) : ℝ :=
  if h : m.1 < 5 then (v.1 ⟨m.1, h⟩ : ℝ) else 2 * Real.sqrt 3 * (v.2 : ℝ)

@[simp]
theorem e6GluedRealEmbed_castSucc (v : (Fin 5 → ℚ) × ℚ) (i : Fin 5) :
    e6GluedRealEmbed v i.castSucc = (v.1 i : ℝ) := by
  dsimp only [e6GluedRealEmbed]
  split_ifs with h
  · rfl
  · exact absurd i.2 h

@[simp]
theorem e6GluedRealEmbed_five (v : (Fin 5 → ℚ) × ℚ) :
    e6GluedRealEmbed v 5 = 2 * Real.sqrt 3 * (v.2 : ℝ) := by
  dsimp only [e6GluedRealEmbed]
  split_ifs with h
  · exact absurd h (by decide)
  · rfl

/-- On `(Λ, Q_R / 6)`, the sixth coordinate of `e6GluedRealEmbed` is `Q_R / √3`. -/
theorem e6GluedRealEmbed_five_div_six (Λ : Fin 5 → ℚ) (qR : ℚ) :
    e6GluedRealEmbed (Λ, qR / 6) 5 = (qR : ℝ) / Real.sqrt 3 := by
  rw [e6GluedRealEmbed_five]
  push_cast
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp
  rw [sq, sq_sqrt_three]
  ring

/-- `e6GluedRealEmbed` carries the bilinear form of `typeE₆GluedLattice` to the standard Euclidean
inner product on `ℝ^6`. -/
theorem sum_e6GluedRealEmbed_mul (v w : (Fin 5 → ℚ) × ℚ) :
    ∑ m : Fin 6, e6GluedRealEmbed v m * e6GluedRealEmbed w m =
      (typeE₆GluedLattice.form v w : ℝ) := by
  rw [Fin.sum_univ_castSucc, typeE₆GluedLattice_form_apply]
  change (∑ x : Fin 5, e6GluedRealEmbed v x.castSucc * e6GluedRealEmbed w x.castSucc) +
      e6GluedRealEmbed v 5 * e6GluedRealEmbed w 5 = _
  simp only [e6GluedRealEmbed_castSucc, e6GluedRealEmbed_five]
  push_cast
  have h12 : (2 * Real.sqrt 3 * (v.2 : ℝ)) * (2 * Real.sqrt 3 * (w.2 : ℝ)) =
      12 * (v.2 : ℝ) * (w.2 : ℝ) := by
    calc (2 * Real.sqrt 3 * (v.2 : ℝ)) * (2 * Real.sqrt 3 * (w.2 : ℝ))
        = 4 * (Real.sqrt 3 * Real.sqrt 3) * (v.2 : ℝ) * (w.2 : ℝ) := by ring
      _ = 12 * (v.2 : ℝ) * (w.2 : ℝ) := by rw [sq_sqrt_three]; ring
  rw [h12]

end U1FourAndE6

/-! ### 3. Right Spinor Currents `Σ^±_ω`, `Σ^±_{ω̇}` and Mutual Locality -/

section RightSpinors

/-- Predicate characterizing the `16` `SO(10)` spinor weights `ω ∈ {±1/2}^5` with
`∑ α, ω α ≡ 1/2 (mod 2ℤ)`. -/
def IsD5SpinorSign (ω : Fin 5 → ℚ) : Prop :=
  (∀ α : Fin 5, ω α = 1 / 2 ∨ ω α = -(1 / 2)) ∧ ∃ m : ℤ, ∑ α : Fin 5, ω α = 2 * m + 1 / 2

/-- Definitional expansion of `IsD5SpinorSign`. -/
theorem isD5SpinorSign_def (ω : Fin 5 → ℚ) :
    IsD5SpinorSign ω =
      ((∀ α : Fin 5, ω α = 1 / 2 ∨ ω α = -(1 / 2)) ∧
        ∃ m : ℤ, ∑ α : Fin 5, ω α = 2 * m + 1 / 2) := by rfl

/-- Predicate characterizing the `16` `SO(10)` cospinor weights `ω̇ ∈ {±1/2}^5` with
`∑ α, ω̇ α ≡ -1/2 (mod 2ℤ)`. -/
def IsD5CospinorSign (ωd : Fin 5 → ℚ) : Prop :=
  (∀ α : Fin 5, ωd α = 1 / 2 ∨ ωd α = -(1 / 2)) ∧ ∃ m : ℤ, ∑ α : Fin 5, ωd α = 2 * m - 1 / 2

/-- Definitional expansion of `IsD5CospinorSign`. -/
theorem isD5CospinorSign_def (ωd : Fin 5 → ℚ) :
    IsD5CospinorSign ωd =
      ((∀ α : Fin 5, ωd α = 1 / 2 ∨ ωd α = -(1 / 2)) ∧
        ∃ m : ℤ, ∑ α : Fin 5, ωd α = 2 * m - 1 / 2) := by rfl

/-- The canonical representative `checkerboardSpinor 5` satisfies `IsD5SpinorSign`. -/
theorem isD5SpinorSign_checkerboardSpinor : IsD5SpinorSign (checkerboardSpinor 5) := by
  refine ⟨fun α ↦ Or.inl (checkerboardSpinor_apply α), 1, ?_⟩
  rw [sum_checkerboardSpinor]; norm_num

/-- The canonical representative `checkerboardCospinor 5` satisfies `IsD5CospinorSign`. -/
theorem isD5CospinorSign_checkerboardCospinor : IsD5CospinorSign (checkerboardCospinor 5) := by
  refine ⟨fun α ↦ ?_, 1, ?_⟩
  · rw [checkerboardCospinor_apply]; split_ifs <;> norm_num
  · rw [sum_checkerboardCospinor]; norm_num

/-- Negation maps `IsD5SpinorSign` bijectively onto `IsD5CospinorSign`. -/
theorem isD5CospinorSign_neg_iff (ω : Fin 5 → ℚ) :
    IsD5CospinorSign (-ω) ↔ IsD5SpinorSign ω := by
  simp only [IsD5CospinorSign, IsD5SpinorSign, Pi.neg_apply, Finset.sum_neg_distrib]
  constructor <;> rintro ⟨hvals, m, hm⟩
  · refine ⟨fun α ↦ ?_, -m, by push_cast; linarith⟩
    rcases hvals α with h | h <;> [right; left] <;> linarith
  · refine ⟨fun α ↦ ?_, -m, by push_cast; linarith⟩
    rcases hvals α with h | h <;> [right; left] <;> linarith

/-- Negation maps `IsD5CospinorSign` bijectively onto `IsD5SpinorSign`. -/
theorem isD5SpinorSign_neg_iff (ωd : Fin 5 → ℚ) :
    IsD5SpinorSign (-ωd) ↔ IsD5CospinorSign ωd := by
  rw [← isD5CospinorSign_neg_iff, neg_neg]

private def d5SpinorBools : Finset (Fin 5 → Bool) :=
  Finset.univ.filter fun f : Fin 5 → Bool ↦
    Odd (Finset.univ.filter fun α : Fin 5 ↦ f α = true).card

private def d5CospinorBools : Finset (Fin 5 → Bool) :=
  Finset.univ.filter fun f : Fin 5 → Bool ↦
    Even (Finset.univ.filter fun α : Fin 5 ↦ f α = true).card

private theorem card_d5SpinorBools : d5SpinorBools.card = 16 := by decide
private theorem card_d5CospinorBools : d5CospinorBools.card = 16 := by decide

/-- Explicit `Finset` of the `16` `SO(10)` spinor weights satisfying `IsD5SpinorSign`. -/
def d5SpinorSignFinset : Finset (Fin 5 → ℚ) :=
  d5SpinorBools.image (halfSignVec (n := 5))

/-- Explicit `Finset` of the `16` `SO(10)` cospinor weights satisfying `IsD5CospinorSign`. -/
def d5CospinorSignFinset : Finset (Fin 5 → ℚ) :=
  d5CospinorBools.image (halfSignVec (n := 5))

private theorem sum_halfSignVec5 (f : Fin 5 → Bool) :
    ∑ α : Fin 5, halfSignVec f α =
      ((Finset.univ.filter fun α : Fin 5 ↦ f α = true).card : ℚ) - 5 / 2 := by
  have hterm : ∀ α : Fin 5, halfSignVec f α = (if f α = true then (1 : ℚ) else 0) - 1 / 2 :=
    fun α ↦ by cases h : f α <;> simp [halfSignVec, h]; norm_num
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Membership in `d5SpinorSignFinset` coincides with `IsD5SpinorSign`. -/
theorem mem_d5SpinorSignFinset_iff (ω : Fin 5 → ℚ) :
    ω ∈ d5SpinorSignFinset ↔ IsD5SpinorSign ω := by
  constructor
  · intro h
    rw [d5SpinorSignFinset, Finset.mem_image] at h
    rcases h with ⟨f, hf, rfl⟩
    rw [d5SpinorBools, Finset.mem_filter] at hf
    obtain ⟨k, hk⟩ := hf.2
    refine ⟨fun α ↦ by cases hα : f α <;> simp [halfSignVec, hα], (k : ℤ) - 1, ?_⟩
    rw [sum_halfSignVec5, hk]; push_cast; ring
  · rintro ⟨hvals, m, hm⟩
    rw [d5SpinorSignFinset, Finset.mem_image]
    let f : Fin 5 → Bool := fun α ↦ decide (ω α = 1 / 2)
    have hω : halfSignVec f = ω := funext fun α ↦ by
      rcases hvals α with h | h <;> simp [f, halfSignVec, h]; norm_num
    refine ⟨f, ?_, hω⟩
    rw [d5SpinorBools, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hz : ((Finset.univ.filter fun α : Fin 5 ↦ f α = true).card : ℤ) = 2 * (m + 1) + 1 := by
      have hs := sum_halfSignVec5 f
      rw [hω, hm] at hs
      exact_mod_cast (by linarith :
        ((Finset.univ.filter fun α : Fin 5 ↦ f α = true).card : ℚ) = 2 * ((m : ℚ) + 1) + 1)
    exact Nat.odd_iff.mpr (by omega)

/-- `d5SpinorSignFinset` has cardinality `16`. -/
theorem card_d5SpinorSignFinset : d5SpinorSignFinset.card = 16 := by
  rw [d5SpinorSignFinset, Finset.card_image_of_injective _ halfSignVec_injective,
    card_d5SpinorBools]

/-- Membership in `d5CospinorSignFinset` coincides with `IsD5CospinorSign`. -/
theorem mem_d5CospinorSignFinset_iff (ωd : Fin 5 → ℚ) :
    ωd ∈ d5CospinorSignFinset ↔ IsD5CospinorSign ωd := by
  constructor
  · intro h
    rw [d5CospinorSignFinset, Finset.mem_image] at h
    rcases h with ⟨f, hf, rfl⟩
    rw [d5CospinorBools, Finset.mem_filter] at hf
    obtain ⟨k, hk⟩ := hf.2
    refine ⟨fun α ↦ by cases hα : f α <;> simp [halfSignVec, hα], (k : ℤ) - 1, ?_⟩
    rw [sum_halfSignVec5, hk]; push_cast; ring
  · rintro ⟨hvals, m, hm⟩
    rw [d5CospinorSignFinset, Finset.mem_image]
    let f : Fin 5 → Bool := fun α ↦ decide (ωd α = 1 / 2)
    have hω : halfSignVec f = ωd := funext fun α ↦ by
      rcases hvals α with h | h <;> simp [f, halfSignVec, h]; norm_num
    refine ⟨f, ?_, hω⟩
    rw [d5CospinorBools, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hz : ((Finset.univ.filter fun α : Fin 5 ↦ f α = true).card : ℤ) = 2 * (m + 1) := by
      have hs := sum_halfSignVec5 f
      rw [hω, hm] at hs
      exact_mod_cast (by linarith :
        ((Finset.univ.filter fun α : Fin 5 ↦ f α = true).card : ℚ) = 2 * ((m : ℚ) + 1))
    exact Nat.even_iff.mpr (by omega)

/-- `d5CospinorSignFinset` has cardinality `16`. -/
theorem card_d5CospinorSignFinset : d5CospinorSignFinset.card = 16 := by
  rw [d5CospinorSignFinset, Finset.card_image_of_injective _ halfSignVec_injective,
    card_d5CospinorBools]

/-- Every weight satisfying `IsD5SpinorSign` lies in the `SO(10)` spinor class `[S]`. -/
theorem isD5Spinor_of_isD5SpinorSign {ω : Fin 5 → ℚ} (h : IsD5SpinorSign ω) : IsD5Spinor ω := by
  obtain ⟨hvals, m, hm⟩ := h
  rw [isD5Spinor_def, checkerboardLattice_carrier]
  refine mem_checkerboardCarrier_of_even_sum (fun α ↦ if ω α = 1 / 2 then 0 else -1)
    (fun α ↦ ?_) ?_
  · rw [Pi.sub_apply, checkerboardSpinor_apply]
    rcases hvals α with ha | ha <;> simp [ha]; norm_num
  · have hsum : ((∑ α : Fin 5, if ω α = 1 / 2 then (0 : ℤ) else -1 : ℤ) : ℚ) =
        ((2 * (m - 1) : ℤ) : ℚ) := by
      push_cast
      have hcoord : ∑ α : Fin 5, (if ω α = 1 / 2 then (0 : ℚ) else -1) =
          ∑ α : Fin 5, (ω α - 1 / 2) := Finset.sum_congr rfl fun α _ ↦ by
        rcases hvals α with ha | ha <;> simp [ha]; norm_num
      rw [hcoord, Finset.sum_sub_distrib, hm, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin]
      ring
    have hz : ∑ α : Fin 5, (if ω α = 1 / 2 then (0 : ℤ) else -1) = 2 * (m - 1) := by
      exact_mod_cast hsum
    exact ⟨m - 1, by omega⟩

/-- Every weight satisfying `IsD5CospinorSign` lies in the `SO(10)` cospinor class `[C]`. -/
theorem isD5Cospinor_of_isD5CospinorSign {ωd : Fin 5 → ℚ} (h : IsD5CospinorSign ωd) :
    IsD5Cospinor ωd := by
  obtain ⟨hvals, m, hm⟩ := h
  rw [isD5Cospinor_def, checkerboardLattice_carrier]
  let w : Fin 5 → ℤ := fun α ↦
    (if ωd α = 1 / 2 then 0 else -1) + (if α = ⊤ then 1 else 0)
  refine mem_checkerboardCarrier_of_even_sum w (fun α ↦ ?_) ?_
  · rw [Pi.sub_apply, checkerboardCospinor_apply]
    dsimp [w]; push_cast
    rcases hvals α with ha | ha <;> rw [ha] <;> split_ifs <;> norm_num at *
  · have hsum : ((∑ α : Fin 5, w α : ℤ) : ℚ) = ((2 * (m - 1) : ℤ) : ℚ) := by
      push_cast
      have hcoord : ∑ α : Fin 5, ((w α : ℤ) : ℚ) =
          ∑ α : Fin 5, (ωd α - checkerboardCospinor 5 α) := Finset.sum_congr rfl fun α _ ↦ by
        rw [checkerboardCospinor_apply]
        dsimp [w]; push_cast
        rcases hvals α with ha | ha <;> rw [ha] <;> split_ifs <;> norm_num at *
      rw [hcoord, Finset.sum_sub_distrib, hm, sum_checkerboardCospinor]
      norm_num; ring
    have hz : ∑ α : Fin 5, w α = 2 * (m - 1) := by exact_mod_cast hsum
    exact ⟨m - 1, by omega⟩

/-- Right-moving `E_6` spinor current label `Σ^±_ω` (`pos = true` for `+`, `false` for `-`). -/
def rightSpinorVec (pos : Bool) (ω : Fin 5 → ℚ) : RightVec :=
  ⟨0, ω, fun _ ↦ if pos then -1 else 1, fun _ ↦ if pos then -1 else 1⟩

@[simp] theorem rightSpinorVec_eta (pos : Bool) (ω : Fin 5 → ℚ) :
    (rightSpinorVec pos ω).eta = 0 := by rfl
@[simp] theorem rightSpinorVec_lamR (pos : Bool) (ω : Fin 5 → ℚ) :
    (rightSpinorVec pos ω).lamR = ω := by rfl
@[simp] theorem rightSpinorVec_qR (pos : Bool) (ω : Fin 5 → ℚ) (i : Fin 5) :
    (rightSpinorVec pos ω).qR i = if pos then -1 else 1 := by rfl
@[simp] theorem rightSpinorVec_sR (pos : Bool) (ω : Fin 5 → ℚ) (i : Fin 5) :
    (rightSpinorVec pos ω).sR i = if pos then -1 else 1 := by rfl

/-- Negation reverses both the `SO(10)` weight `ω` and the `U(1)` sign of `rightSpinorVec`. -/
theorem neg_rightSpinorVec (pos : Bool) (ω : Fin 5 → ℚ) :
    -rightSpinorVec pos ω = rightSpinorVec (!pos) (-ω) := by
  ext <;> cases pos <;> simp

/-- Minimal-model internal label `(0, ∓1, ∓1)` underlying the spinor current `Σ^±_ω`. -/
def rightSpinorInternalLabel (k : ℕ) (pos : Bool) : N2MinimalModelLabel k :=
  if pos then N2MinimalModelLabel.ramondGroundNeg k else N2MinimalModelLabel.ramondGroundPos k

@[simp] theorem rightSpinorInternalLabel_l (k : ℕ) (pos : Bool) :
    (rightSpinorInternalLabel k pos).l = 0 := by
  cases pos <;> simp [rightSpinorInternalLabel]

@[simp] theorem rightSpinorInternalLabel_q (k : ℕ) (pos : Bool) :
    (rightSpinorInternalLabel k pos).q = if pos then -1 else 1 := by
  cases pos <;> simp [rightSpinorInternalLabel]

@[simp] theorem rightSpinorInternalLabel_s (k : ℕ) (pos : Bool) :
    (rightSpinorInternalLabel k pos).s = if pos then -1 else 1 := by
  cases pos <;> simp [rightSpinorInternalLabel]

@[simp] theorem rightSpinorInternalLabel_weight (k : ℕ) (pos : Bool) :
    (rightSpinorInternalLabel k pos).weight = n2MinimalCentralCharge k / 24 := by
  cases pos <;> simp [rightSpinorInternalLabel, N2MinimalModelLabel.weight_ramondGroundNeg,
    N2MinimalModelLabel.weight_ramondGroundPos]

@[simp] theorem rightSpinorInternalLabel_charge (k : ℕ) (pos : Bool) :
    (rightSpinorInternalLabel k pos).charge =
      if pos then n2MinimalCentralCharge k / 6 else -(n2MinimalCentralCharge k / 6) := by
  cases pos <;> simp [rightSpinorInternalLabel, N2MinimalModelLabel.charge_ramondGroundNeg,
    N2MinimalModelLabel.charge_ramondGroundPos]

/-- Constructing `rightSpinorVec` via `RightVec.ofLabels` recovers `rightSpinorVec`. -/
theorem ofLabels_rightSpinorInternalLabel (k : Fin 5 → ℕ) (pos : Bool) (ω : Fin 5 → ℚ) :
    RightVec.ofLabels k 0 ω (fun i ↦ rightSpinorInternalLabel (k i) pos) =
      rightSpinorVec pos ω := by
  ext i <;> simp

/-- Every `SO(10)` spinor current `Σ^±_ω` is massless (total conformal weight `1`) in any critical
compact model. -/
theorem rightWeight_rightSpinorVec_eq_one {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (pos : Bool) {ω : Fin 5 → ℚ} (hω : ∀ α : Fin 5, ω α = 1 / 2 ∨ ω α = -(1 / 2)) :
    rightWeight 0 ω (∑ i : Fin 5, (rightSpinorInternalLabel (k i) pos).weight) = 1 := by
  have hlam : ∑ α : Fin 5, ω α * ω α = 5 / 4 := by
    have hsq : ∀ α : Fin 5, ω α * ω α = 1 / 4 := fun α ↦ by
      rcases hω α with h | h <;> rw [h] <;> norm_num
    simp [hsq]; norm_num
  have hint : ∑ i : Fin 5, (rightSpinorInternalLabel (k i) pos).weight = 3 / 8 := by
    simp only [rightSpinorInternalLabel_weight, ← Finset.sum_div, ← totalN2CentralCharge_def,
      (isCriticalModel_def k).mp hk]
    norm_num
  rw [rightWeight_def, rightGaugeWeight_def, hint]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, hlam]
  norm_num

/-- Explicit monodromy pairing of `Σ^+_ω` (`pos = true`) with an arbitrary `RightVec`. -/
theorem rightInner_rightSpinorVec_true (k : Fin 5 → ℕ) (ω : Fin 5 → ℚ) (μ : RightVec) :
    RightVec.rightInner k (rightSpinorVec true ω) μ =
      (∑ α : Fin 5, ω α * μ.lamR α) + μ.rightQ k / 2 := by
  rw [RightVec.rightInner_def, RightVec.rightQ_def]
  simp only [rightSpinorVec_eta, rightSpinorVec_lamR, rightSpinorVec_qR, rightSpinorVec_sR,
    ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, Int.cast_neg,
    Int.cast_one]
  have hsum : ∑ i : Fin 5,
      ((-1 : ℚ) * (μ.qR i : ℚ) / ((k i : ℚ) + 2) - (-1 : ℚ) * (μ.sR i : ℚ) / 2) =
      -∑ i : Fin 5, ((μ.qR i : ℚ) / ((k i : ℚ) + 2) - (μ.sR i : ℚ) / 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  ring

/-- Explicit monodromy pairing of `Σ^-_ω` (`pos = false`) with an arbitrary `RightVec`. -/
theorem rightInner_rightSpinorVec_false (k : Fin 5 → ℕ) (ω : Fin 5 → ℚ) (μ : RightVec) :
    RightVec.rightInner k (rightSpinorVec false ω) μ =
      (∑ α : Fin 5, ω α * μ.lamR α) - μ.rightQ k / 2 := by
  have hneg : rightSpinorVec false ω = -rightSpinorVec true (-ω) := by
    rw [neg_rightSpinorVec, Bool.not_true, neg_neg]
  rw [hneg, RightVec.rightInner_neg_left, rightInner_rightSpinorVec_true]
  simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
  ring

private theorem sum_half_signs_eq {ω₁ ω₂ : Fin 5 → ℚ}
    (h₁ : ∀ α, ω₁ α = 1 / 2 ∨ ω₁ α = -(1 / 2)) (h₂ : ∀ α, ω₂ α = 1 / 2 ∨ ω₂ α = -(1 / 2)) :
    ∃ z : ℤ, ∑ α : Fin 5, ω₁ α * ω₂ α =
      (z : ℚ) + (∑ α : Fin 5, ω₁ α) / 2 + (∑ α : Fin 5, ω₂ α) / 2 - 5 / 4 := by
  have hint : ∀ α : Fin 5, ∃ t : ℤ, (ω₁ α - 1 / 2) * (ω₂ α - 1 / 2) = t := fun α ↦ by
    rcases h₁ α with ha | ha <;> rcases h₂ α with hb | hb <;> rw [ha, hb]
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  choose t ht using hint
  refine ⟨∑ α : Fin 5, t α, ?_⟩
  have hterm : ∀ α : Fin 5,
      ω₁ α * ω₂ α = (t α : ℚ) + ω₁ α / 2 + ω₂ α / 2 - 1 / 4 := fun α ↦ by
    rw [← ht α]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Finset.sum_div]
  push_cast
  ring

private theorem rightInner_rightSpinorVec_eq {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    (p₁ p₂ : Bool) (ω₁ ω₂ : Fin 5 → ℚ) :
    RightVec.rightInner k (rightSpinorVec p₁ ω₁) (rightSpinorVec p₂ ω₂) =
      (∑ α : Fin 5, ω₁ α * ω₂ α) + if p₁ = p₂ then (3 / 4 : ℚ) else -(3 / 4) := by
  have hq : (rightSpinorVec p₂ ω₂).rightQ k = if p₂ then 3 / 2 else -(3 / 2) := by
    rw [← ofLabels_rightSpinorInternalLabel k p₂ ω₂, RightVec.rightQ_ofLabels]
    have hsum : ∑ x : Fin 5, n2MinimalCentralCharge (k x) / 6 = 3 / 2 := by
      rw [← Finset.sum_div, ← totalN2CentralCharge_def, (isCriticalModel_def k).mp hk]
      norm_num
    cases p₂
    · simp only [rightSpinorInternalLabel_charge, Bool.false_eq_true, ↓reduceIte,
        Finset.sum_neg_distrib, hsum]
    · simp only [rightSpinorInternalLabel_charge, ↓reduceIte, hsum]
  cases p₁
  · rw [rightInner_rightSpinorVec_false, rightSpinorVec_lamR, hq]
    cases p₂ <;> norm_num; ring
  · rw [rightInner_rightSpinorVec_true, rightSpinorVec_lamR, hq]
    cases p₂ <;> norm_num

private theorem not_exists_int_add_half (a : ℤ) : ¬∃ z : ℤ, (a : ℚ) + 1 / 2 = z := by
  rintro ⟨z, hz⟩
  have h : (2 * a + 1 : ℤ) = 2 * z := by
    exact_mod_cast (by linarith : (2 * (a : ℚ) + 1 : ℚ) = 2 * z)
  omega

/-- **`Σ^+_ω` is mutually local with `Σ^-_{ω̇}`** in any critical compact model. -/
theorem mutuallyLocal_rightSpinorVec_pos_neg_dot {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    {ω ωd : Fin 5 → ℚ} (hω : IsD5SpinorSign ω) (hωd : IsD5CospinorSign ωd) :
    RightVec.MutuallyLocal k (rightSpinorVec true ω) (rightSpinorVec false ωd) := by
  obtain ⟨h1, m₁, hm₁⟩ := hω
  obtain ⟨h2, m₂, hm₂⟩ := hωd
  obtain ⟨z, hz⟩ := sum_half_signs_eq h1 h2
  rw [RightVec.mutuallyLocal_def]
  refine ⟨z + m₁ + m₂ - 2, ?_⟩
  rw [rightInner_rightSpinorVec_eq hk, hz, hm₁, hm₂]
  push_cast; norm_num; ring

/-- **`Σ^-_ω` is mutually local with `Σ^+_{ω̇}`** in any critical compact model. -/
theorem mutuallyLocal_rightSpinorVec_neg_pos_dot {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    {ω ωd : Fin 5 → ℚ} (hω : IsD5SpinorSign ω) (hωd : IsD5CospinorSign ωd) :
    RightVec.MutuallyLocal k (rightSpinorVec false ω) (rightSpinorVec true ωd) := by
  obtain ⟨h1, m₁, hm₁⟩ := hω
  obtain ⟨h2, m₂, hm₂⟩ := hωd
  obtain ⟨z, hz⟩ := sum_half_signs_eq h1 h2
  rw [RightVec.mutuallyLocal_def]
  refine ⟨z + m₁ + m₂ - 2, ?_⟩
  rw [rightInner_rightSpinorVec_eq hk, hz, hm₁, hm₂]
  push_cast; norm_num; ring

/-- **`Σ^+_{ω₁}` is NOT mutually local with `Σ^-_{ω₂}`** for any two spinor weights of the same
chirality (`IsD5SpinorSign`). -/
theorem not_mutuallyLocal_rightSpinorVec_pos_neg_same {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    {ω₁ ω₂ : Fin 5 → ℚ} (h₁ : IsD5SpinorSign ω₁) (h₂ : IsD5SpinorSign ω₂) :
    ¬RightVec.MutuallyLocal k (rightSpinorVec true ω₁) (rightSpinorVec false ω₂) := by
  obtain ⟨h1, m₁, hm₁⟩ := h₁
  obtain ⟨h2, m₂, hm₂⟩ := h₂
  obtain ⟨z, hz⟩ := sum_half_signs_eq h1 h2
  rw [RightVec.mutuallyLocal_def]
  rintro ⟨w, hw⟩
  rw [rightInner_rightSpinorVec_eq hk, hz, hm₁, hm₂] at hw
  apply not_exists_int_add_half (z + m₁ + m₂ - 2)
  refine ⟨w, ?_⟩
  simp only [Bool.true_eq_false, ↓reduceIte] at hw
  push_cast; linarith

/-- **`Σ^+_ω` is NOT mutually local with `Σ^+_{ω̇}`** for opposite-chirality spinor/cospinor
weights of the same `U(1)` sign. -/
theorem not_mutuallyLocal_rightSpinorVec_pos_pos_dot {k : Fin 5 → ℕ} (hk : IsCriticalModel k)
    {ω ωd : Fin 5 → ℚ} (hω : IsD5SpinorSign ω) (hωd : IsD5CospinorSign ωd) :
    ¬RightVec.MutuallyLocal k (rightSpinorVec true ω) (rightSpinorVec true ωd) := by
  obtain ⟨h1, m₁, hm₁⟩ := hω
  obtain ⟨h2, m₂, hm₂⟩ := hωd
  obtain ⟨z, hz⟩ := sum_half_signs_eq h1 h2
  rw [RightVec.mutuallyLocal_def]
  rintro ⟨w, hw⟩
  rw [rightInner_rightSpinorVec_eq hk, hz, hm₁, hm₂] at hw
  apply not_exists_int_add_half (z + m₁ + m₂ - 1)
  refine ⟨w, ?_⟩
  simp only [↓reduceIte] at hw
  push_cast; linarith

end RightSpinors

/-! ### 4. Right Gauge Consistency, Right `"GSO"` Equations, and `E_6` Dual Lattice -/

section RightGSOAndE6

/-- Gauge consistency of a right-moving vertex vector `μ`: `μ.eta` lies in the `E_8` root lattice
and `μ.lamR` lies in the `SO(10)` weight lattice `D_5^∨`. -/
def SatisfiesRightGaugeConsistency (μ : RightVec) : Prop :=
  μ.eta ∈ e8Lattice.carrier ∧ μ.lamR ∈ (checkerboardLattice 5).dualCarrier

/-- Definitional expansion of `SatisfiesRightGaugeConsistency`. -/
theorem satisfiesRightGaugeConsistency_def (μ : RightVec) :
    SatisfiesRightGaugeConsistency μ =
      (μ.eta ∈ e8Lattice.carrier ∧ μ.lamR ∈ (checkerboardLattice 5).dualCarrier) := by rfl

private theorem checkerboardDual_iff_forall_mem_dnRoots {n : ℕ} (hn : 2 ≤ n) (y : Fin n → ℚ) :
    y ∈ (checkerboardLattice n).dualCarrier ↔
      ∀ ρ ∈ dnRootsFinset n, ∃ z : ℤ, ∑ i : Fin n, y i * ρ i = z := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro hy ρ hρ
    obtain ⟨hcar, -⟩ := (mem_dnRootsFinset_iff ρ).mp hρ
    rw [dualCarrier, LinearMap.BilinForm.mem_dualSubmodule] at hy
    obtain ⟨z, hz⟩ := Submodule.mem_one.mp (hy ρ hcar)
    rw [checkerboardLattice_form_apply, eq_intCast] at hz
    exact ⟨z, hz.symm⟩
  · intro hpair
    rw [mem_checkerboardLattice_dualCarrier_iff]
    have hsum : ∀ {I J : Fin n} (hIJ : I < J) (s₁ s₂ : Bool),
        ∃ z : ℤ, y I * signBool s₁ + y J * signBool s₂ = z := by
      intro I J hIJ s₁ s₂
      obtain ⟨z, hz⟩ :=
        hpair _ (Finset.mem_image_of_mem _ (Finset.mem_univ ⟨⟨(I, J), hIJ⟩, s₁, s₂⟩))
      refine ⟨z, ?_⟩
      rw [← hz]
      have hterm : ∀ k : Fin n, y k * intRootVec ⟨⟨(I, J), hIJ⟩, s₁, s₂⟩ k =
          (if k = I then y I * signBool s₁ else 0) +
            (if k = J then y J * signBool s₂ else 0) := fun k ↦ by
        rw [intRootVec_apply]
        rcases eq_or_ne k I with rfl | h1 <;> rcases eq_or_ne k J with rfl | h2
        · exact absurd rfl (ne_of_lt hIJ)
        · simp [h2]
        · simp [h1]
        · simp [h1, h2]
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hdiff : ∀ i : Fin n, ∃ z : ℤ, y i - y ⊤ = z := fun i ↦ by
      rcases lt_trichotomy i ⊤ with hlt | heq | hgt
      · obtain ⟨z, hz⟩ := hsum hlt true false
        exact ⟨z, by simpa [signBool, sub_eq_add_neg] using hz⟩
      · exact ⟨0, by simp [heq]⟩
      · exact absurd hgt (not_lt_of_ge le_top)
    refine ⟨hdiff, ?_⟩
    have hlt0 : (0 : Fin n) < ⊤ :=
      (show (0 : Fin n) < ⟨1, by omega⟩ by
        rw [Fin.lt_def, Fin.val_zero]; exact Nat.zero_lt_one).trans_le le_top
    obtain ⟨z₁, hz₁⟩ := hsum hlt0 true true
    obtain ⟨z₂, hz₂⟩ := hsum hlt0 false true
    refine ⟨z₁ + z₂, ?_⟩
    simp [signBool] at hz₁ hz₂
    push_cast; linarith

/-- Integrality against all `D_5` roots characterizes the `SO(10)` weight lattice `D_5^∨`. -/
theorem mem_d5DualCarrier_iff_forall_mem_d5RootsFinset (Λ : Fin 5 → ℚ) :
    Λ ∈ (checkerboardLattice 5).dualCarrier ↔
      ∀ ρ ∈ d5RootsFinset, ∃ z : ℤ, ∑ α : Fin 5, Λ α * ρ α = z :=
  checkerboardDual_iff_forall_mem_dnRoots (by decide) Λ

/-- The spinor vector `checkerboardSpinor 8` belongs to `e8RootsFinset`. -/
theorem checkerboardSpinor_eight_mem_e8RootsFinset : checkerboardSpinor 8 ∈ e8RootsFinset := by
  rw [e8RootsFinset, Finset.mem_union]
  right
  rw [mem_e8SpinorRootsFinset_iff]
  refine ⟨fun _ ↦ Or.inl (checkerboardSpinor_apply _), ?_⟩
  rw [show (Finset.univ.filter fun I : Fin 8 ↦ checkerboardSpinor 8 I = 1 / 2).card = 8 by
    simp [checkerboardSpinor_apply]]
  exact ⟨4, rfl⟩

/-- An element of `D_8^∨` lies in `E_8` if and only if it pairs integrally with
`checkerboardSpinor 8`. -/
theorem mem_e8Lattice_carrier_iff_dual_and_spinor (η : Fin 8 → ℚ) :
    η ∈ e8Lattice.carrier ↔
      η ∈ (checkerboardLattice 8).dualCarrier ∧
        ∃ z : ℤ, ∑ I : Fin 8, η I * checkerboardSpinor 8 I = z := by
  constructor
  · intro hη
    refine ⟨?_, ?_⟩
    · rw [e8Lattice_def, checkerboardPlusLattice_carrier,
        mem_checkerboardPlusCarrier_iff 8 (by decide)] at hη
      rcases hη with h | h
      · exact (checkerboardLattice 8).le_dual h
      · have h1 := (checkerboardLattice 8).le_dual h
        simpa using
          (checkerboardLattice 8).dualCarrier.add_mem h1 checkerboardSpinor_mem_dualCarrier
    · have hs : checkerboardSpinor 8 ∈ e8Lattice.carrier := by
        rw [e8Lattice_def, checkerboardPlusLattice_carrier,
          mem_checkerboardPlusCarrier_iff 8 (by decide), sub_self]
        exact Or.inr (zero_mem _)
      exact e8Lattice_pair_int hη hs
  · rintro ⟨hdual, z, hz⟩
    rw [e8Lattice_def, checkerboardPlusLattice_carrier,
      mem_checkerboardPlusCarrier_iff 8 (by decide)]
    rcases checkerboardDiscriminantGroup_eq_zero_or_vectorClass_or_spinorClass_or_cospinorClass
        (Submodule.Quotient.mk ⟨η, hdual⟩ : (checkerboardLattice 8).DiscriminantGroup) with
        hc | hc | hc | hc
    · exact Or.inl (((checkerboardLattice 8).discriminantGroup_mk_eq_zero_iff ⟨η, hdual⟩).mp hc)
    · exfalso
      have hmem : η - checkerboardVector 8 ∈ (checkerboardLattice 8).carrier := by
        rw [checkerboardLattice_carrier]
        exact (mk_eq_checkerboardVectorClass_iff ⟨η, hdual⟩).mp hc
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp (checkerboardSpinor_mem_dualCarrier _ hmem)
      rw [(checkerboardLattice 8).isSymm.eq, eq_intCast, map_sub, LinearMap.sub_apply,
        checkerboardLattice_form_checkerboardVector_checkerboardSpinor,
        checkerboardLattice_form_apply] at hm
      exact not_exists_int_add_half m ⟨z, by linarith⟩
    · exact Or.inr (by
        rw [checkerboardLattice_carrier]
        exact (mk_eq_checkerboardSpinorClass_iff ⟨η, hdual⟩).mp hc)
    · exfalso
      have hmem : η - checkerboardCospinor 8 ∈ (checkerboardLattice 8).carrier := by
        rw [checkerboardLattice_carrier]
        exact (mk_eq_checkerboardCospinorClass_iff ⟨η, hdual⟩).mp hc
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp (checkerboardSpinor_mem_dualCarrier _ hmem)
      have hcs : (checkerboardLattice 8).form (checkerboardCospinor 8) (checkerboardSpinor 8) =
          3 / 2 := by
        rw [(checkerboardLattice 8).isSymm.eq,
          checkerboardLattice_form_checkerboardSpinor_checkerboardCospinor]
        norm_num
      rw [(checkerboardLattice 8).isSymm.eq, eq_intCast, map_sub, LinearMap.sub_apply, hcs,
        checkerboardLattice_form_apply] at hm
      exact not_exists_int_add_half (m + 1) ⟨z, by push_cast; linarith⟩

/-- Integrality against all `240` `E_8` roots characterizes `e8Lattice.carrier`. -/
theorem mem_e8Lattice_carrier_iff_forall_mem_e8RootsFinset (η : Fin 8 → ℚ) :
    η ∈ e8Lattice.carrier ↔
      ∀ ε ∈ e8RootsFinset, ∃ z : ℤ, ∑ I : Fin 8, η I * ε I = z := by
  constructor
  · intro hη ε hε
    exact e8Lattice_pair_int hη ((mem_e8RootsFinset_iff ε).mp hε).1
  · intro hpair
    refine (mem_e8Lattice_carrier_iff_dual_and_spinor η).mpr ⟨?_, ?_⟩
    · refine (checkerboardDual_iff_forall_mem_dnRoots (by decide) η).mpr fun ρ hρ ↦ hpair ρ ?_
      rw [e8RootsFinset, Finset.mem_union]
      exact Or.inl hρ
    · exact hpair _ checkerboardSpinor_eight_mem_e8RootsFinset

/-- **Root-integrality characterization of right gauge consistency**: `μ` satisfies
`SatisfiesRightGaugeConsistency` if and only if it pairs integrally with all `240` `E_8` roots and
all `40` `SO(10)` roots. -/
theorem satisfiesRightGaugeConsistency_iff_roots (μ : RightVec) :
    SatisfiesRightGaugeConsistency μ ↔
      (∀ ε ∈ e8RootsFinset, ∃ z : ℤ, ∑ I : Fin 8, μ.eta I * ε I = z) ∧
        (∀ ρ ∈ d5RootsFinset, ∃ z : ℤ, ∑ α : Fin 5, μ.lamR α * ρ α = z) := by
  rw [satisfiesRightGaugeConsistency_def, mem_e8Lattice_carrier_iff_forall_mem_e8RootsFinset,
    mem_d5DualCarrier_iff_forall_mem_d5RootsFinset]

/-- Mutual-locality formulation of `SatisfiesRightGaugeConsistency` against `E_8` and `SO(10)`
root current vectors. -/
theorem satisfiesRightGaugeConsistency_iff_mutuallyLocal_roots (k : Fin 5 → ℕ) (μ : RightVec) :
    SatisfiesRightGaugeConsistency μ ↔
      (∀ ε ∈ e8RootsFinset, RightVec.MutuallyLocal k ⟨ε, 0, 0, 0⟩ μ) ∧
        (∀ ρ ∈ d5RootsFinset, RightVec.MutuallyLocal k ⟨0, ρ, 0, 0⟩ μ) := by
  rw [satisfiesRightGaugeConsistency_iff_roots]
  have h1 : ∀ ε : Fin 8 → ℚ,
      RightVec.MutuallyLocal k ⟨ε, 0, 0, 0⟩ μ ↔ ∃ z : ℤ, ∑ I : Fin 8, μ.eta I * ε I = z := by
    intro ε
    rw [RightVec.mutuallyLocal_def, RightVec.rightInner_def]
    simp [mul_comm]
  have h2 : ∀ ρ : Fin 5 → ℚ,
      RightVec.MutuallyLocal k ⟨0, ρ, 0, 0⟩ μ ↔ ∃ z : ℤ, ∑ α : Fin 5, μ.lamR α * ρ α = z := by
    intro ρ
    rw [RightVec.mutuallyLocal_def, RightVec.rightInner_def]
    simp [mul_comm]
  simp_rw [h1, h2]

/-- Right `"GSO"` projection equation: mutual locality of `μ` with the canonical `E_6` spinor
current `Σ^+_s` (`s = checkerboardSpinor 5`). -/
def RightGSO (k : Fin 5 → ℕ) (μ : RightVec) : Prop :=
  RightVec.MutuallyLocal k (rightSpinorVec true (checkerboardSpinor 5)) μ

/-- Definitional expansion of `RightGSO`. -/
theorem rightGSO_def (k : Fin 5 → ℕ) (μ : RightVec) :
    RightGSO k μ =
      RightVec.MutuallyLocal k (rightSpinorVec true (checkerboardSpinor 5)) μ := by rfl

/-- Explicit rational-pairing form of `RightGSO`: `⟨Λ, s⟩ + Q_R / 2 ∈ ℤ`. -/
theorem rightGSO_iff (k : Fin 5 → ℕ) (μ : RightVec) :
    RightGSO k μ ↔
      ∃ z : ℤ,
        (checkerboardLattice 5).form μ.lamR (checkerboardSpinor 5) + μ.rightQ k / 2 = z := by
  rw [rightGSO_def, RightVec.mutuallyLocal_def, rightInner_rightSpinorVec_true,
    checkerboardLattice_form_apply]
  simp_rw [mul_comm (checkerboardSpinor 5 _)]

/-- The zero vector satisfies `RightGSO`. -/
theorem rightGSO_zero (k : Fin 5 → ℕ) : RightGSO k 0 := by
  rw [rightGSO_def, RightVec.mutuallyLocal_def]
  exact ⟨0, by simp [RightVec.rightInner_zero_right]⟩

/-- `RightGSO` is closed under addition. -/
theorem rightGSO_add {k : Fin 5 → ℕ} {μ₁ μ₂ : RightVec}
    (h₁ : RightGSO k μ₁) (h₂ : RightGSO k μ₂) : RightGSO k (μ₁ + μ₂) :=
  RightVec.mutuallyLocal_symm
    (RightVec.mutuallyLocal_add_left (RightVec.mutuallyLocal_symm h₁)
      (RightVec.mutuallyLocal_symm h₂))

/-- `RightGSO` is closed under negation. -/
theorem rightGSO_neg {k : Fin 5 → ℕ} {μ : RightVec} (h : RightGSO k μ) : RightGSO k (-μ) :=
  RightVec.mutuallyLocal_symm (RightVec.mutuallyLocal_neg_left (RightVec.mutuallyLocal_symm h))

/-- `RightGSO` is closed under subtraction. -/
theorem rightGSO_sub {k : Fin 5 → ℕ} {μ₁ μ₂ : RightVec}
    (h₁ : RightGSO k μ₁) (h₂ : RightGSO k μ₂) : RightGSO k (μ₁ - μ₂) := by
  rw [sub_eq_add_neg]
  exact rightGSO_add h₁ (rightGSO_neg h₂)

/-- `RightGSO` is closed under `ℤ`-scalar multiplication. -/
theorem rightGSO_zsmul {k : Fin 5 → ℕ} (z : ℤ) {μ : RightVec} (h : RightGSO k μ) :
    RightGSO k (z • μ) :=
  RightVec.mutuallyLocal_symm
    (RightVec.mutuallyLocal_zsmul_left z (RightVec.mutuallyLocal_symm h))

/-- **Universality over all `16` spinor weights**: for `Λ ∈ D_5^∨`, `RightGSO k μ` holds if and
only if `μ` is mutually local with `Σ^+_ω` for every `ω` satisfying `IsD5SpinorSign`. -/
theorem rightGSO_iff_forall_spinorSign {k : Fin 5 → ℕ} {μ : RightVec}
    (hlam : μ.lamR ∈ (checkerboardLattice 5).dualCarrier) :
    RightGSO k μ ↔
      ∀ ω, IsD5SpinorSign ω → RightVec.MutuallyLocal k (rightSpinorVec true ω) μ := by
  constructor
  · intro hgso ω hω
    obtain ⟨n, hn⟩ := (rightGSO_iff k μ).mp hgso
    have hdiff : ω - checkerboardSpinor 5 ∈ (checkerboardLattice 5).carrier :=
      (isD5Spinor_def ω).mp (isD5Spinor_of_isD5SpinorSign hω)
    rw [dualCarrier, LinearMap.BilinForm.mem_dualSubmodule] at hlam
    obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hlam _ hdiff)
    rw [checkerboardLattice_form_apply, eq_intCast] at hm
    rw [RightVec.mutuallyLocal_def]
    refine ⟨m + n, ?_⟩
    rw [rightInner_rightSpinorVec_true]
    have hsum : ∑ α : Fin 5, ω α * μ.lamR α =
        (∑ α : Fin 5, μ.lamR α * (ω α - checkerboardSpinor 5 α)) +
          (checkerboardLattice 5).form μ.lamR (checkerboardSpinor 5) := by
      rw [checkerboardLattice_form_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ ↦ by ring
    simp only [Pi.sub_apply] at hm
    rw [hsum, ← hm]; push_cast; linarith
  · exact fun hall ↦ hall (checkerboardSpinor 5) isD5SpinorSign_checkerboardSpinor

/-- **Universality over all `16` cospinor weights**: for `Λ ∈ D_5^∨`, `RightGSO k μ` holds if and
only if `μ` is mutually local with `Σ^-_{ω̇}` for every `ω̇` satisfying `IsD5CospinorSign`. -/
theorem rightGSO_iff_forall_cospinorSign {k : Fin 5 → ℕ} {μ : RightVec}
    (hlam : μ.lamR ∈ (checkerboardLattice 5).dualCarrier) :
    RightGSO k μ ↔
      ∀ ωd, IsD5CospinorSign ωd → RightVec.MutuallyLocal k (rightSpinorVec false ωd) μ := by
  rw [rightGSO_iff_forall_spinorSign hlam]
  have hiff : ∀ ωd : Fin 5 → ℚ,
      RightVec.MutuallyLocal k (rightSpinorVec false ωd) μ ↔
        RightVec.MutuallyLocal k (rightSpinorVec true (-ωd)) μ := fun ωd ↦ by
    have hneg : rightSpinorVec false ωd = -rightSpinorVec true (-ωd) := by
      rw [neg_rightSpinorVec, Bool.not_true, neg_neg]
    rw [hneg]
    exact ⟨fun h ↦ by simpa using RightVec.mutuallyLocal_neg_left h,
      RightVec.mutuallyLocal_neg_left⟩
  constructor
  · exact fun h ωd hωd ↦ (hiff ωd).mpr (h (-ωd) ((isD5SpinorSign_neg_iff ωd).mpr hωd))
  · exact fun h ω hω ↦ by
      simpa using (hiff (-ω)).mp (h (-ω) ((isD5CospinorSign_neg_iff ω).mpr hω))

/-- **`E_6` dual lattice characterization of `RightGSO`**: under `Λ ∈ D_5^∨`, `RightGSO k μ`
holds if and only if `(Λ, Q_R / 6)` lies in `(D_5 ⊥_γ ⟨12⟩)ᵛ`. -/
theorem rightGSO_iff_mem_typeE₆GluedLattice_dual {k : Fin 5 → ℕ} {μ : RightVec}
    (hlam : μ.lamR ∈ (checkerboardLattice 5).dualCarrier) :
    RightGSO k μ ↔ (μ.lamR, μ.rightQ k / 6) ∈ typeE₆GluedLattice.dualCarrier := by
  constructor
  · intro hgso
    obtain ⟨n, hn⟩ := (rightGSO_iff k μ).mp hgso
    have h4 : ∃ z : ℤ, 4 * (checkerboardLattice 5).form μ.lamR (checkerboardSpinor 5) = z := by
      obtain ⟨w, t, ht⟩ := (mem_checkerboardLattice_dualCarrier_iff μ.lamR).mp hlam
      choose d hd using w
      refine ⟨(∑ α : Fin 5, 2 * d α) + 5 * t, ?_⟩
      rw [checkerboardLattice_form_apply]
      have hsplit : ∑ α : Fin 5, μ.lamR α * checkerboardSpinor 5 α =
          ∑ α : Fin 5, ((d α : ℚ) / 2 + (t : ℚ) / 4) := Finset.sum_congr rfl fun α _ ↦ by
        rw [checkerboardSpinor_apply]; have hα := hd α; linarith
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hmul2 : ∑ x : Fin 5, 2 * (d x : ℚ) = 2 * ∑ x : Fin 5, (d x : ℚ) := by
        rw [Finset.mul_sum]
      push_cast
      rw [← Finset.sum_div, nsmul_eq_mul, hmul2]
      ring
    obtain ⟨z, hz⟩ := h4
    rw [mem_typeE₆GluedLattice_dualCarrier_iff]
    refine ⟨hlam, (mem_rankOne_dualCarrier_iff 12 _).mpr ⟨4 * n - z, ?_⟩, n, ?_⟩
    · push_cast; linarith
    · linarith
  · intro hmem
    obtain ⟨-, -, n, hn⟩ := (mem_typeE₆GluedLattice_dualCarrier_iff _).mp hmem
    exact (rightGSO_iff k μ).mpr ⟨n, by linarith⟩

/-- Any right vector with `Λ ∈ D_5^∨` satisfying `RightGSO k μ` satisfies
`(Λ, Q_R / 6) ∈ typeE₆GluedLattice.dualCarrier`. -/
theorem mem_typeE₆GluedLattice_dualCarrier_of_rightGSO {k : Fin 5 → ℕ} {μ : RightVec}
    (hlam : μ.lamR ∈ (checkerboardLattice 5).dualCarrier) (hgso : RightGSO k μ) :
    (μ.lamR, μ.rightQ k / 6) ∈ typeE₆GluedLattice.dualCarrier :=
  (rightGSO_iff_mem_typeE₆GluedLattice_dual hlam).mp hgso

private theorem rightGSO_glue_cond {k : Fin 5 → ℕ} {μ : RightVec} (hgso : RightGSO k μ) :
    ∃ n : ℤ, (checkerboardLattice 5).form μ.lamR (checkerboardSpinor 5) + 3 * (μ.rightQ k / 6) =
      n := by
  obtain ⟨n, hn⟩ := (rightGSO_iff k μ).mp hgso
  exact ⟨n, by linarith⟩

/-- **Right projection solution for class `[0]`**: for `Λ ∈ D_5^∨` satisfying `RightGSO`,
`Λ ∈ [0]` if and only if `Q_R ∈ 2ℤ`. -/
theorem isD5Zero_iff_rightQ_of_rightGSO {k : Fin 5 → ℕ} {μ : RightVec}
    (hlam : μ.lamR ∈ (checkerboardLattice 5).dualCarrier) (hgso : RightGSO k μ) :
    IsD5Zero μ.lamR ↔ ∃ z : ℤ, μ.rightQ k = 2 * z := by
  rw [isD5Zero_def, ← (checkerboardLattice 5).discriminantGroup_mk_eq_zero_iff ⟨μ.lamR, hlam⟩,
    checkerboard_mk_eq_zero_iff_of_gluing hlam (rightGSO_glue_cond hgso)]
  simp_rw [show 6 * (μ.rightQ k / 6) = μ.rightQ k by ring]

/-- **Right projection solution for class `[V]`**: for `Λ ∈ D_5^∨` satisfying `RightGSO`,
`Λ ∈ [V]` if and only if `Q_R ∈ 2ℤ + 1`. -/
theorem isD5Vector_iff_rightQ_of_rightGSO {k : Fin 5 → ℕ} {μ : RightVec}
    (hlam : μ.lamR ∈ (checkerboardLattice 5).dualCarrier) (hgso : RightGSO k μ) :
    IsD5Vector μ.lamR ↔ ∃ z : ℤ, μ.rightQ k = 2 * z + 1 := by
  rw [isD5Vector_def, checkerboardLattice_carrier,
    ← mk_eq_checkerboardVectorClass_iff ⟨μ.lamR, hlam⟩,
    checkerboard_mk_eq_checkerboardVectorClass_iff_of_gluing hlam (rightGSO_glue_cond hgso)]
  simp_rw [show 6 * (μ.rightQ k / 6) = μ.rightQ k by ring]

/-- **Right projection solution for class `[S]`**: for `Λ ∈ D_5^∨` satisfying `RightGSO`,
`Λ ∈ [S]` if and only if `Q_R ∈ 2ℤ - 1/2`. -/
theorem isD5Spinor_iff_rightQ_of_rightGSO {k : Fin 5 → ℕ} {μ : RightVec}
    (hlam : μ.lamR ∈ (checkerboardLattice 5).dualCarrier) (hgso : RightGSO k μ) :
    IsD5Spinor μ.lamR ↔ ∃ z : ℤ, μ.rightQ k = 2 * z - 1 / 2 := by
  rw [isD5Spinor_def, checkerboardLattice_carrier,
    ← mk_eq_checkerboardSpinorClass_iff ⟨μ.lamR, hlam⟩,
    checkerboard_mk_eq_checkerboardSpinorClass_iff_of_gluing hlam (rightGSO_glue_cond hgso)]
  simp_rw [show 6 * (μ.rightQ k / 6) = μ.rightQ k by ring]

/-- **Right projection solution for class `[C]`**: for `Λ ∈ D_5^∨` satisfying `RightGSO`,
`Λ ∈ [C]` if and only if `Q_R ∈ 2ℤ + 1/2`. -/
theorem isD5Cospinor_iff_rightQ_of_rightGSO {k : Fin 5 → ℕ} {μ : RightVec}
    (hlam : μ.lamR ∈ (checkerboardLattice 5).dualCarrier) (hgso : RightGSO k μ) :
    IsD5Cospinor μ.lamR ↔ ∃ z : ℤ, μ.rightQ k = 2 * z + 1 / 2 := by
  rw [isD5Cospinor_def, checkerboardLattice_carrier,
    ← mk_eq_checkerboardCospinorClass_iff ⟨μ.lamR, hlam⟩,
    checkerboard_mk_eq_checkerboardCospinorClass_iff_of_gluing hlam (rightGSO_glue_cond hgso)]
  simp_rw [show 6 * (μ.rightQ k / 6) = μ.rightQ k by ring]

end RightGSOAndE6

end Papers.arxiv_2406_15144
